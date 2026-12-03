#!/usr/bin/env python3
"""Pilot 2 — Hardened Fail-Closed Biology & Medicine Verifier Plugin (`verifiers/bio_cellgemma.py`).

Fail-closed invariants (matching audit #3586 rigor):
  1. Never trusts contributor-supplied `record_threshold`, `ground_truth`, or `observed` fields.
  2. DepMap benchmark scoring requires a locked read-only reference file under `verifiers/data/`,
     enforces `n >= 20`, anti-memorization guard (`r >= 0.999` or `rmse < 1e-6`), and computes
     both Pearson `r` and Spearman `rho`. Without a locked reference file, fails closed.
  3. FluSight prospective nowcasting delegates directly to `verifiers/hlth-0001-nowcasting/verify.py`
     (`verify_nowcast`) so all anti-overfit / cross-split / positive-width checks run identically,
     and sets `is_intermediate_or_modified=True` (`can_mark_solved=False`) because the 6-week
     dev set is public.
  4. Small-molecule SMILES submissions are routed through `tools/sci_check.check_smiles_string()`
     (RDKit sanitize, valence, radicals, salts, PAINS A/B/C, SA-Score <= 8, canonical SMILES +
     InChIKey, and offline known-approved-drug novelty blocklist). When `UNSOLVED_REQUIRE_CHEMBIO=1`
     and RDKit is unavailable, fails closed (`MISSING_RDKIT_DEPENDENCY`).
"""
from __future__ import annotations

import importlib.util
import json
import math
import os
import pathlib
import re
import sys
import urllib.request
from typing import Any

ROOT = pathlib.Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))
if str(ROOT / "tools") not in sys.path:
    sys.path.insert(0, str(ROOT / "tools"))

import cell_response_check as crc  # noqa: E402
import sci_check  # noqa: E402
from verifiers.base import DomainVerifier, VerificationResult  # noqa: E402

CELLGEMMA_MODEL_ID = "google/cellgemma-e4b"
DEFAULT_DEPMAP_PEARSON_RECORD = 0.72
DEFAULT_DEPMAP_SPEARMAN_FLOOR = 0.65
MIN_DEPMAP_SAMPLES = 20
MEMORIZATION_R_CEILING = 0.999
MEMORIZATION_RMSE_FLOOR = 1e-6

LOCKED_DATA_DIR = ROOT / "verifiers" / "data"
HLTH_VERIFY_PATH = ROOT / "verifiers" / "hlth-0001-nowcasting" / "verify.py"

# Offline SMILES structural sanity-check grammar tables (fast pre-check before RDKit)
_SMILES_ALLOWED_CHARS = set("ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789@+-=#$:/\\()[]%.!*")
_ORGANIC_TWO_CHAR = frozenset({"Cl", "Br"})
_ORGANIC_ONE_CHAR = frozenset({"B", "C", "N", "O", "P", "S", "F", "I", "b", "c", "n", "o", "p", "s"})
_VALID_ELEMENTS = frozenset({
    "H", "He", "Li", "Be", "B", "C", "N", "O", "F", "Ne",
    "Na", "Mg", "Al", "Si", "P", "S", "Cl", "Ar", "K", "Ca",
    "Sc", "Ti", "V", "Cr", "Mn", "Fe", "Co", "Ni", "Cu", "Zn",
    "Ga", "Ge", "As", "Se", "Br", "Kr", "Rb", "Sr", "Y", "Zr",
    "Nb", "Mo", "Tc", "Ru", "Rh", "Pd", "Ag", "Cd", "In", "Sn",
    "Sb", "Te", "I", "Xe", "Cs", "Ba", "La", "Ce", "Pr", "Nd",
    "Pm", "Sm", "Eu", "Gd", "Tb", "Dy", "Ho", "Er", "Tm", "Yb",
    "Lu", "Hf", "Ta", "W", "Re", "Os", "Ir", "Pt", "Au", "Hg",
    "Tl", "Pb", "Bi", "Po", "At", "Rn", "Fr", "Ra", "Ac", "Th",
    "Pa", "U", "Np", "Pu", "b", "c", "n", "o", "p", "s", "as", "se", "*",
})
_BRACKET_ATOM_RE = re.compile(
    r"^(?:\d+)?([A-Z][a-z]?|b|c|n|o|p|s|as|se|\*)(?:@{1,2})?(?:H\d*)?(?:[+-]\d*|[+-]{2,})?(?::\d+)?$"
)


def _load_hlth_verifier():
    spec = importlib.util.spec_from_file_location("hlth_0001_nowcasting_verify", HLTH_VERIFY_PATH)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"Cannot load locked FluSight verifier at {HLTH_VERIFY_PATH}")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def validate_smiles(smiles: Any) -> tuple[bool, str, str]:
    """Fast, offline-safe SMILES structural sanity check (pre-filter before RDKit)."""
    if not isinstance(smiles, str) or not smiles.strip():
        return False, "INVALID_SMILES_EMPTY", "SMILES string is empty or non-string."
    s = smiles.strip()
    if any(ch.isspace() for ch in s):
        return False, "INVALID_SMILES_WHITESPACE", "SMILES string must not contain internal whitespace."
    bad_chars = [ch for ch in s if ch not in _SMILES_ALLOWED_CHARS]
    if bad_chars:
        return False, "INVALID_SMILES_CHAR", f"Illegal SMILES character(s): {''.join(sorted(set(bad_chars)))}"

    paren_depth = 0
    ring_counts: dict[str, int] = {}
    atom_count = 0
    i = 0
    n = len(s)

    while i < n:
        ch = s[i]
        if ch == "(":
            if i + 1 < n and s[i + 1] == ")":
                return False, "INVALID_SMILES_BRACKETS", "Empty branch `()` in SMILES."
            paren_depth += 1
            i += 1
        elif ch == ")":
            paren_depth -= 1
            if paren_depth < 0:
                return False, "INVALID_SMILES_BRACKETS", "Unmatched closing parenthesis `)` in SMILES."
            i += 1
        elif ch == "[":
            end = s.find("]", i + 1)
            if end == -1:
                return False, "INVALID_SMILES_BRACKETS", "Unclosed atom bracket `[` in SMILES."
            inner = s[i + 1 : end]
            if not inner or "[" in inner:
                return False, "INVALID_SMILES_BRACKETS", f"Malformed bracket atom `[{inner}]` in SMILES."
            m = _BRACKET_ATOM_RE.match(inner)
            if not m or m.group(1) not in _VALID_ELEMENTS:
                return False, "INVALID_SMILES_ATOM", f"Invalid bracket atom specification `[{inner}]` in SMILES."
            atom_count += 1
            i = end + 1
        elif ch == "]":
            return False, "INVALID_SMILES_BRACKETS", "Unmatched closing bracket `]` in SMILES."
        elif ch == "%":
            if i + 2 >= n or not (s[i + 1].isdigit() and s[i + 2].isdigit()):
                return False, "INVALID_SMILES_RING_CLOSURE", f"Malformed two-digit ring closure at index {i}."
            ring_id = s[i : i + 3]
            ring_counts[ring_id] = ring_counts.get(ring_id, 0) + 1
            i += 3
        elif ch.isdigit():
            ring_counts[ch] = ring_counts.get(ch, 0) + 1
            i += 1
        elif ch in "-=#$:/\\.!*":
            if ch == "*":
                atom_count += 1
            i += 1
        elif i + 1 < n and s[i : i + 2] in _ORGANIC_TWO_CHAR:
            atom_count += 1
            i += 2
        elif ch in _ORGANIC_ONE_CHAR:
            atom_count += 1
            i += 1
        else:
            return False, "INVALID_SMILES_ATOM", f"Disallowed organic-subset atom token `{s[i:i+2]}` at index {i} (wrap non-organic atoms in `[...]`)."

    if paren_depth != 0:
        return False, "INVALID_SMILES_BRACKETS", "Unclosed parenthesis `(` in SMILES."

    unbalanced_rings = sorted(r for r, cnt in ring_counts.items() if cnt % 2 != 0)
    if unbalanced_rings:
        return False, "INVALID_SMILES_RING_CLOSURE", f"Unbalanced ring-closure index(es): {', '.join(unbalanced_rings)}."

    if atom_count == 0:
        return False, "INVALID_SMILES_NO_ATOMS", "SMILES contains zero atomic tokens."

    return True, "SMILES_OK", f"SMILES structurally valid ({atom_count} atom token(s))."


def _extract_smiles_fields(payload: dict[str, Any]) -> list[tuple[str, Any, str | None]]:
    """Collect `(field_name, smiles, optional_inchikey)` entries in a bio/drug-response payload."""
    found: list[tuple[str, Any, str | None]] = []
    top_ik = str(payload.get("inchikey") or "").strip() or None
    for key in ("smiles", "ligand_smiles", "compound_smiles", "candidate_smiles"):
        if key in payload and payload[key] is not None:
            found.append((key, payload[key], top_ik))
    for list_key in ("candidates", "molecules", "compounds"):
        items = payload.get(list_key)
        if isinstance(items, list):
            for idx, item in enumerate(items):
                if isinstance(item, dict) and "smiles" in item and item["smiles"] is not None:
                    ik = str(item.get("inchikey") or "").strip() or None
                    found.append((f"{list_key}[{idx}].smiles", item["smiles"], ik))
    if not found and top_ik:
        found.append(("inchikey", None, top_ik))
    return found


def _pearson(xs: list[float], ys: list[float]) -> float:
    n = len(xs)
    if n < 2:
        return 0.0
    mx = sum(xs) / n
    my = sum(ys) / n
    num = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    dx = math.sqrt(sum((x - mx) ** 2 for x in xs))
    dy = math.sqrt(sum((y - my) ** 2 for y in ys))
    return (num / (dx * dy)) if (dx > 0.0 and dy > 0.0) else 0.0


def _ranks(vals: list[float]) -> list[float]:
    indexed = sorted(enumerate(vals), key=lambda kv: kv[1])
    ranks = [0.0] * len(vals)
    i = 0
    while i < len(indexed):
        j = i
        while j + 1 < len(indexed) and indexed[j + 1][1] == indexed[i][1]:
            j += 1
        avg_rank = (i + j) / 2.0 + 1.0
        for k in range(i, j + 1):
            ranks[indexed[k][0]] = avg_rank
        i = j + 1
    return ranks


def _spearman(xs: list[float], ys: list[float]) -> float:
    return _pearson(_ranks(xs), _ranks(ys))


def _rmse(xs: list[float], ys: list[float]) -> float:
    if not xs:
        return float("inf")
    return math.sqrt(sum((x - y) ** 2 for x, y in zip(xs, ys)) / len(xs))


def load_locked_depmap_reference(problem_id: str, data_dir: pathlib.Path | None = None) -> dict[str, Any] | None:
    """Load read-only locked DepMap reference ground truth from `verifiers/data/`."""
    base = data_dir or LOCKED_DATA_DIR
    pid = problem_id.upper()
    per_problem = base / f"depmap_{pid.lower()}.json"
    if per_problem.is_file():
        try:
            raw = json.loads(per_problem.read_text(encoding="utf-8"))
            if isinstance(raw, dict) and isinstance(raw.get("observed"), list):
                return raw
        except (OSError, json.JSONDecodeError):
            return None
    bundle = base / "depmap_reference.json"
    if bundle.is_file():
        try:
            raw = json.loads(bundle.read_text(encoding="utf-8"))
            if isinstance(raw, dict) and isinstance(raw.get(pid), dict):
                return raw[pid]
        except (OSError, json.JSONDecodeError):
            return None
    return None


def call_cellgemma_endpoint(prompt: str, endpoint: str | None = None, token: str | None = None) -> dict[str, Any] | None:
    """Invoke a remote `google/cellgemma-e4b` Colab worker or HF Inference endpoint if configured."""
    url = endpoint or os.environ.get("CELLGEMMA_ENDPOINT")
    hf_tok = token or os.environ.get("HF_TOKEN")
    if not url and hf_tok:
        url = f"https://api-inference.huggingface.co/models/{CELLGEMMA_MODEL_ID}"
    if not url:
        return None
    headers = {"Content-Type": "application/json"}
    if hf_tok:
        headers["Authorization"] = f"Bearer {hf_tok}"
    req = urllib.request.Request(
        url,
        data=json.dumps({"inputs": prompt, "parameters": {"max_new_tokens": 256, "temperature": 0.0}}).encode("utf-8"),
        headers=headers,
        method="POST",
    )
    try:
        with urllib.request.urlopen(req, timeout=25) as resp:
            return json.loads(resp.read().decode("utf-8", errors="replace"))
    except Exception:
        return None


class BioCellGemmaVerifier(DomainVerifier):
    name = "bio_cellgemma"
    domains = ("Life Sciences", "Health Sciences")

    def verify(self, problem_id: str, submission_dir: pathlib.Path) -> VerificationResult:
        sub_path = pathlib.Path(submission_dir)
        json_files = [sub_path] if sub_path.is_file() else sorted(sub_path.rglob("*.json"))
        if not json_files:
            return VerificationResult(
                problem_id=problem_id,
                domain_plugin=self.name,
                verdict="FAIL",
                metric_name="bio_benchmark_score",
                logs=["No JSON submission found in submission directory."],
            )

        payload = json.loads(json_files[0].read_text(encoding="utf-8"))
        if not isinstance(payload, dict):
            return VerificationResult(
                problem_id=problem_id,
                domain_plugin=self.name,
                verdict="FAIL",
                metric_name="bio_benchmark_score",
                logs=["Submission JSON must be an object."],
            )

        # Fail-closed guard: never allow contributor-controlled record thresholds
        if "record_threshold" in payload:
            return VerificationResult(
                problem_id=problem_id,
                domain_plugin=self.name,
                verdict="FAIL",
                metric_name="bio_benchmark_score",
                is_intermediate_or_modified=True,
                logs=["FORBIDDEN_THRESHOLD_OVERRIDE: submissions must not supply `record_threshold`; thresholds are locked in verifier code."],
                details={"reason_code": "FORBIDDEN_THRESHOLD_OVERRIDE"},
            )

        # Pre-check: SMILES + RDKit + offline known-drug novelty gate
        smiles_entries = _extract_smiles_fields(payload)
        smiles_metrics: list[dict[str, Any]] = []
        for field_name, smi, declared_ik in smiles_entries:
            if declared_ik:
                known_ik = sci_check.lookup_known_drug(inchikey=declared_ik)
                if known_ik:
                    return VerificationResult(
                        problem_id=problem_id,
                        domain_plugin=self.name,
                        verdict="FAIL",
                        metric_name="smiles_sanity_check",
                        metric_value=0.0,
                        record_threshold=1.0,
                        higher_is_better=True,
                        is_intermediate_or_modified=True,
                        logs=[f"KNOWN_DRUG_COPY ({field_name}): InChIKey `{declared_ik}` matches approved drug `{known_ik['name']}`."],
                        details={"reason_code": "KNOWN_DRUG_COPY", "field": field_name, "known_drug": known_ik},
                    )
            if smi is not None:
                ok_gram, reason_code, detail = validate_smiles(smi)
                if not ok_gram:
                    return VerificationResult(
                        problem_id=problem_id,
                        domain_plugin=self.name,
                        verdict="FAIL",
                        metric_name="smiles_sanity_check",
                        metric_value=0.0,
                        record_threshold=1.0,
                        higher_is_better=True,
                        logs=[f"{reason_code} ({field_name}): {detail}"],
                        details={"reason_code": reason_code, "field": field_name, "smiles": str(smi)[:120]},
                    )
                rd_ok, rd_code, rd_detail, rd_metrics = sci_check.check_smiles_string(
                    str(smi), allow_salts=False, check_novelty=True
                )
                if rd_ok is False:
                    return VerificationResult(
                        problem_id=problem_id,
                        domain_plugin=self.name,
                        verdict="FAIL",
                        metric_name="smiles_sanity_check",
                        metric_value=0.0,
                        record_threshold=1.0,
                        higher_is_better=True,
                        is_intermediate_or_modified=(rd_code == "KNOWN_DRUG_COPY"),
                        logs=[f"{rd_code} ({field_name}): {rd_detail}"],
                        details={"reason_code": rd_code, "field": field_name, "smiles": str(smi)[:120], **rd_metrics},
                    )
                smiles_metrics.append({"field": field_name, "code": rd_code, **rd_metrics})

        benchmark = str(payload.get("benchmark", "")).lower()

        # Mode A: FluSight prospective nowcasting benchmark (delegated to locked hlth-0001 verifier)
        if benchmark == "flusight" or ("predictions" in payload and isinstance(payload["predictions"], list)):
            return self._verify_flusight(problem_id, payload)

        # Mode B: DepMap cell perturbation / drug-response benchmark (locked reference only)
        if benchmark == "depmap" or "observed" in payload or "predicted" in payload:
            return self._verify_depmap(problem_id, payload)

        # Mode C: CellGemma provenance card (`cell_response_prediction`) via tools/cell_response_check.py
        if payload.get("contribution_type") == "cell_response_prediction" or "cell_response" in payload:
            return self._verify_cell_response_card(problem_id, payload, sub_path if sub_path.is_dir() else sub_path.parent)

        # Mode D: Standalone small-molecule in-silico screen (cannot mark wet-lab problem solved)
        if smiles_metrics:
            return VerificationResult(
                problem_id=problem_id,
                domain_plugin=self.name,
                verdict="FAIL",
                metric_name="smiles_in_silico_screen",
                metric_value=1.0,
                record_threshold=1.0,
                higher_is_better=True,
                is_intermediate_or_modified=True,
                logs=[
                    f"In-silico SMILES screen completed for {len(smiles_metrics)} molecule(s).",
                    "Golden Rule: in-silico SMILES screening alone cannot mark a bio/health problem Solved without locked held-out benchmark or wet-lab confirmation.",
                ],
                details={"molecules": smiles_metrics},
            )

        return VerificationResult(
            problem_id=problem_id,
            domain_plugin=self.name,
            verdict="FAIL",
            metric_name="bio_benchmark_score",
            logs=["Unrecognized bio/health payload format (expected depmap, flusight, cell_response_prediction, or SMILES screen)."],
        )

    def _verify_depmap(self, problem_id: str, payload: dict[str, Any]) -> VerificationResult:
        # Fail-closed: contributor must NEVER supply their own `observed` ground truth
        if "observed" in payload:
            return VerificationResult(
                problem_id=problem_id,
                domain_plugin=self.name,
                verdict="FAIL",
                metric_name="depmap_pearson_r",
                record_threshold=DEFAULT_DEPMAP_PEARSON_RECORD,
                higher_is_better=True,
                is_intermediate_or_modified=True,
                logs=[
                    "SELF_SUPPLIED_GROUND_TRUTH: DepMap submissions must not include `observed` ground truth. "
                    "Ground truth is loaded strictly from locked repo reference files under verifiers/data/."
                ],
                details={"reason_code": "SELF_SUPPLIED_GROUND_TRUTH"},
            )

        ref = load_locked_depmap_reference(problem_id)
        if ref is None:
            return VerificationResult(
                problem_id=problem_id,
                domain_plugin=self.name,
                verdict="FAIL",
                metric_name="depmap_pearson_r",
                record_threshold=DEFAULT_DEPMAP_PEARSON_RECORD,
                higher_is_better=True,
                logs=[
                    f"MISSING_LOCKED_DEPMAP_REFERENCE: no locked DepMap reference dataset exists under verifiers/data/ for {problem_id}. "
                    "Failing closed (can_mark_solved=False)."
                ],
                details={"reason_code": "MISSING_LOCKED_DEPMAP_REFERENCE"},
            )

        obs = [float(x) for x in ref.get("observed", [])]
        record = float(ref.get("record_threshold", DEFAULT_DEPMAP_PEARSON_RECORD))
        spearman_floor = float(ref.get("spearman_floor", DEFAULT_DEPMAP_SPEARMAN_FLOOR))
        raw_pred = payload.get("predicted")
        if not isinstance(raw_pred, list):
            return VerificationResult(
                problem_id=problem_id,
                domain_plugin=self.name,
                verdict="FAIL",
                metric_name="depmap_pearson_r",
                record_threshold=record,
                higher_is_better=True,
                logs=["DepMap submission missing numeric `predicted` vector."],
                details={"reason_code": "MISSING_PREDICTIONS"},
            )

        try:
            pred = [float(x) for x in raw_pred]
        except (TypeError, ValueError):
            return VerificationResult(
                problem_id=problem_id,
                domain_plugin=self.name,
                verdict="FAIL",
                metric_name="depmap_pearson_r",
                record_threshold=record,
                higher_is_better=True,
                logs=["Non-numeric values detected in DepMap `predicted` vector."],
                details={"reason_code": "NON_NUMERIC_PREDICTIONS"},
            )

        if len(obs) < MIN_DEPMAP_SAMPLES or len(obs) != len(pred):
            return VerificationResult(
                problem_id=problem_id,
                domain_plugin=self.name,
                verdict="FAIL",
                metric_name="depmap_pearson_r",
                record_threshold=record,
                higher_is_better=True,
                logs=[f"DepMap evaluation requires >= {MIN_DEPMAP_SAMPLES} aligned locked ground-truth / predicted pairs (got {len(obs)} vs {len(pred)})."],
                details={"reason_code": "INSUFFICIENT_OR_MISALIGNED_SAMPLES"},
            )
        if any(not math.isfinite(x) for x in obs + pred):
            return VerificationResult(
                problem_id=problem_id,
                domain_plugin=self.name,
                verdict="FAIL",
                metric_name="depmap_pearson_r",
                record_threshold=record,
                higher_is_better=True,
                logs=["Non-finite values detected in DepMap prediction vector."],
                details={"reason_code": "NON_FINITE_VALUES"},
            )

        r_val = round(_pearson(obs, pred), 6)
        rho_val = round(_spearman(obs, pred), 6)
        rmse_val = round(_rmse(obs, pred), 6)
        logs = [f"DepMap locked held-out scoring: Pearson r={r_val}, Spearman rho={rho_val}, RMSE={rmse_val} (record>{record}, rho>{spearman_floor})."]

        # Anti-memorization / leakage guard
        if r_val >= MEMORIZATION_R_CEILING or rmse_val < MEMORIZATION_RMSE_FLOOR:
            logs.append(
                f"SUSPECTED_MEMORIZATION_OR_LEAKAGE: Pearson r={r_val} >= {MEMORIZATION_R_CEILING} or RMSE={rmse_val} < {MEMORIZATION_RMSE_FLOOR}."
            )
            return VerificationResult(
                problem_id=problem_id,
                domain_plugin=self.name,
                verdict="FAIL",
                metric_name="depmap_pearson_r",
                metric_value=r_val,
                record_threshold=record,
                higher_is_better=True,
                is_intermediate_or_modified=True,
                logs=logs,
                details={
                    "reason_code": "SUSPECTED_MEMORIZATION_OR_LEAKAGE",
                    "pearson_r": r_val,
                    "spearman_rho": rho_val,
                    "rmse": rmse_val,
                    "n_samples": len(obs),
                },
            )

        passed = r_val > record and rho_val > spearman_floor
        return VerificationResult(
            problem_id=problem_id,
            domain_plugin=self.name,
            verdict="PASS" if passed else "FAIL",
            metric_name="depmap_pearson_r",
            metric_value=r_val,
            record_threshold=record,
            higher_is_better=True,
            logs=logs,
            details={
                "pearson_r": r_val,
                "spearman_rho": rho_val,
                "rmse": rmse_val,
                "n_samples": len(obs),
                "locked_reference": True,
            },
        )

    def _verify_flusight(self, problem_id: str, payload: dict[str, Any]) -> VerificationResult:
        # Fail-closed: contributor must NEVER inject fake ground_truth
        if "ground_truth" in payload:
            return VerificationResult(
                problem_id=problem_id,
                domain_plugin=self.name,
                verdict="FAIL",
                metric_name="flusight_mean_wis",
                higher_is_better=False,
                is_intermediate_or_modified=True,
                logs=["FORBIDDEN_GROUND_TRUTH_OVERRIDE: FluSight submissions must not supply `ground_truth`; truth is locked in verifiers/hlth-0001-nowcasting/verify.py."],
                details={"reason_code": "FORBIDDEN_GROUND_TRUTH_OVERRIDE"},
            )

        hlth = _load_hlth_verifier()
        ok, report = hlth.verify_nowcast(payload)
        mean_wis = report.get("mean_wis")
        threshold = float(report.get("baseline_wis_threshold", 25.0))
        logs: list[str] = []
        if not ok:
            logs.append(f"FluSight dev-set check failed: {report.get('error') or report}")
            if report.get("suspected_overfit"):
                logs.append("SUSPECTED_OVERFIT: rejected by anti-memorization guard on public dev set.")
            if report.get("cross_split_consistent") is False:
                logs.append("CROSS_SPLIT_INCONSISTENT: growth vs peak split ratio exceeded threshold.")
        else:
            logs.append(
                f"FluSight public dev-set calibrated baseline passed: mean_wis={mean_wis} <= {threshold}, "
                f"coverage_90={report.get('coverage_90pct')}."
            )
        logs.append(
            "Golden Rule: HLTH-0001 uses a public development set (dev_set_benchmark); "
            "it cannot mark the problem Solved (can_mark_solved=False) without a maintainer-held hidden holdout."
        )
        return VerificationResult(
            problem_id=problem_id,
            domain_plugin=self.name,
            verdict="FAIL",
            metric_name="flusight_mean_wis",
            metric_value=float(mean_wis) if mean_wis is not None else None,
            record_threshold=threshold,
            higher_is_better=False,
            is_intermediate_or_modified=True,
            logs=logs,
            details={
                **report,
                "dev_set_baseline_passed": bool(ok),
                "reason_code": "PUBLIC_DEV_SET_ONLY" if ok else (
                    "SUSPECTED_OVERFIT" if report.get("suspected_overfit") else "FLUSIGHT_CHECK_FAILED"
                ),
            },
        )

    def _verify_cell_response_card(
        self, problem_id: str, payload: dict[str, Any], submission_dir: pathlib.Path
    ) -> VerificationResult:
        errors = crc.validate_cell_response_submission(payload, submission_dir)
        if errors:
            return VerificationResult(
                problem_id=problem_id,
                domain_plugin=self.name,
                verdict="FAIL",
                metric_name="cellgemma_provenance_valid",
                metric_value=0.0,
                record_threshold=0.5,
                higher_is_better=True,
                logs=errors,
            )
        return VerificationResult(
            problem_id=problem_id,
            domain_plugin=self.name,
            verdict="FAIL",
            metric_name="cellgemma_provenance_valid",
            metric_value=1.0,
            record_threshold=1.0,
            higher_is_better=True,
            is_intermediate_or_modified=True,
            logs=[
                "CellGemma provenance & Stage-1 DEG tokens validated.",
                "Golden Rule: computational prediction alone cannot mark a wet-lab problem Solved without held-out benchmark improvement or lab confirmation.",
            ],
        )
