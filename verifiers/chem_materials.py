#!/usr/bin/env python3
"""Hardened Fail-Closed Chemistry & Materials Verifier Plugin (`verifiers/chem_materials.py`).

Fail-closed invariants:
  1. Exact analytical Lennard-Jones 12-6 cluster potential energy verifier with HARD-LOCKED
     reduced units (`sigma = 1.0`, `epsilon = 1.0`) and locked Cambridge Cluster Database
     reference global minima (including N=75 at -397.492331 for Fast-Track CHEM-0001).
     Any attempt to override `sigma`, `epsilon`, or `record_threshold`, or submit an unlisted
     cluster size N, FAILS CLOSED.
  2. Small-molecule SMILES / SDF / MOL verification delegating directly to `tools/sci_check.py`
     (RDKit sanitize, valence, radicals, salts, PAINS A/B/C, SA-Score <= 8, canonical SMILES +
     InChIKey, and offline known-approved-drug novelty blocklist). Fails closed when
     `UNSOLVED_REQUIRE_CHEMBIO=1` and RDKit is unavailable.
"""
from __future__ import annotations

import json
import math
import pathlib
import sys
from typing import Any

ROOT = pathlib.Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))
if str(ROOT / "tools") not in sys.path:
    sys.path.insert(0, str(ROOT / "tools"))

import sci_check  # noqa: E402
from verifiers.base import DomainVerifier, VerificationResult  # noqa: E402

LOCKED_SIGMA = 1.0
LOCKED_EPSILON = 1.0
STRICT_BEAT_EPS = 1e-6

# Locked reduced-unit (sigma=1, eps=1) Lennard-Jones benchmark minima (Cambridge Cluster DB)
LJ_REFERENCE_MINIMA: dict[int, float] = {
    3: -3.000000,
    4: -6.000000,
    13: -44.326801,
    38: -173.928427,
    55: -279.248470,
    75: -397.492331,
}

CHEM_ARTIFACT_EXTS = {".smi", ".smiles", ".sdf", ".mol"}


def compute_lennard_jones_energy(
    coords: list[list[float]],
    sigma: float = LOCKED_SIGMA,
    epsilon: float = LOCKED_EPSILON,
    min_dist_guard: float = 0.5,
) -> tuple[float | None, list[str]]:
    n = len(coords)
    if n < 2:
        return None, ["At least 2 atoms are required for Lennard-Jones energy calculation."]
    energy = 0.0
    for i in range(n):
        if not isinstance(coords[i], (list, tuple)) or len(coords[i]) != 3 or any(not math.isfinite(float(v)) for v in coords[i]):
            return None, [f"Invalid 3D coordinate at atom {i}."]
        xi, yi, zi = float(coords[i][0]), float(coords[i][1]), float(coords[i][2])
        for j in range(i + 1, n):
            xj, yj, zj = float(coords[j][0]), float(coords[j][1]), float(coords[j][2])
            r2 = (xi - xj) ** 2 + (yi - yj) ** 2 + (zi - zj) ** 2
            r = math.sqrt(r2)
            if r < min_dist_guard * sigma:
                return None, [f"Steric clash detected between atoms {i} and {j} (r={r:.4f} < {min_dist_guard * sigma:.4f})."]
            sr2 = (sigma * sigma) / r2
            sr6 = sr2 * sr2 * sr2
            energy += 4.0 * epsilon * (sr6 * sr6 - sr6)
    return round(energy, 8), []


def _extract_chem_smiles(payload: dict[str, Any]) -> list[tuple[str, str, str | None]]:
    found: list[tuple[str, str, str | None]] = []
    top_ik = str(payload.get("inchikey") or "").strip() or None
    for key in ("smiles", "ligand_smiles", "compound_smiles", "candidate_smiles"):
        if key in payload and payload[key] is not None:
            found.append((key, str(payload[key]), top_ik))
    for list_key in ("candidates", "molecules", "compounds"):
        items = payload.get(list_key)
        if isinstance(items, list):
            for idx, item in enumerate(items):
                if isinstance(item, str) and item.strip():
                    found.append((f"{list_key}[{idx}]", item, None))
                elif isinstance(item, dict) and item.get("smiles") is not None:
                    ik = str(item.get("inchikey") or "").strip() or None
                    found.append((f"{list_key}[{idx}].smiles", str(item["smiles"]), ik))
    return found


class ChemMaterialsVerifier(DomainVerifier):
    name = "chem_materials"
    domains = ("Physical Sciences",)

    def verify(self, problem_id: str, submission_dir: pathlib.Path) -> VerificationResult:
        sub_path = pathlib.Path(submission_dir)

        # Mode A: Direct chemistry artifact file(s) (.smi, .smiles, .sdf, .mol)
        if sub_path.is_file() and sub_path.suffix.lower() in CHEM_ARTIFACT_EXTS:
            return self._verify_chem_file(problem_id, sub_path)
        if sub_path.is_dir():
            chem_files = sorted(p for p in sub_path.rglob("*") if p.is_file() and p.suffix.lower() in CHEM_ARTIFACT_EXTS)
            json_files = sorted(sub_path.rglob("*.json"))
            if chem_files and not json_files:
                return self._verify_chem_file(problem_id, chem_files[0])
        else:
            json_files = [sub_path] if sub_path.suffix.lower() == ".json" else []

        if not json_files:
            return VerificationResult(
                problem_id=problem_id,
                domain_plugin=self.name,
                verdict="FAIL",
                metric_name="lennard_jones_energy",
                higher_is_better=False,
                logs=["No JSON or SMILES/SDF/MOL submission found for chemistry/materials verifier."],
            )

        payload: dict[str, Any] = json.loads(json_files[0].read_text(encoding="utf-8"))
        if not isinstance(payload, dict):
            return VerificationResult(
                problem_id=problem_id,
                domain_plugin=self.name,
                verdict="FAIL",
                metric_name="lennard_jones_energy",
                higher_is_better=False,
                logs=["Submission JSON must be an object."],
            )

        # Fail-closed guard: never allow contributor-controlled record thresholds
        if "record_threshold" in payload:
            return VerificationResult(
                problem_id=problem_id,
                domain_plugin=self.name,
                verdict="FAIL",
                metric_name="lennard_jones_energy",
                higher_is_better=False,
                is_intermediate_or_modified=True,
                logs=["FORBIDDEN_THRESHOLD_OVERRIDE: submissions must not supply `record_threshold`; reference minima are locked in verifier code."],
                details={"reason_code": "FORBIDDEN_THRESHOLD_OVERRIDE"},
            )

        # Mode B: Small-molecule SMILES JSON payload
        smiles_items = _extract_chem_smiles(payload)
        if smiles_items and "coordinates" not in payload and "coords" not in payload:
            return self._verify_smiles_list(problem_id, smiles_items)

        # Mode C: Exact analytical Lennard-Jones 12-6 cluster potential energy
        # Hard-lock sigma=1.0 and epsilon=1.0: reject any attempt to alter the potential
        if "sigma" in payload:
            try:
                if abs(float(payload["sigma"]) - LOCKED_SIGMA) > 1e-12:
                    raise ValueError("sigma override")
            except (TypeError, ValueError):
                return VerificationResult(
                    problem_id=problem_id,
                    domain_plugin=self.name,
                    verdict="FAIL",
                    metric_name="lennard_jones_energy",
                    higher_is_better=False,
                    is_intermediate_or_modified=True,
                    logs=[f"FORBIDDEN_POTENTIAL_OVERRIDE: `sigma` is hard-locked to {LOCKED_SIGMA}; overriding potential parameters is prohibited."],
                    details={"reason_code": "FORBIDDEN_POTENTIAL_OVERRIDE", "field": "sigma"},
                )
        if "epsilon" in payload:
            try:
                if abs(float(payload["epsilon"]) - LOCKED_EPSILON) > 1e-12:
                    raise ValueError("epsilon override")
            except (TypeError, ValueError):
                return VerificationResult(
                    problem_id=problem_id,
                    domain_plugin=self.name,
                    verdict="FAIL",
                    metric_name="lennard_jones_energy",
                    higher_is_better=False,
                    is_intermediate_or_modified=True,
                    logs=[f"FORBIDDEN_POTENTIAL_OVERRIDE: `epsilon` is hard-locked to {LOCKED_EPSILON}; overriding potential parameters is prohibited."],
                    details={"reason_code": "FORBIDDEN_POTENTIAL_OVERRIDE", "field": "epsilon"},
                )

        coords = payload.get("coordinates") if "coordinates" in payload else payload.get("coords")
        if not isinstance(coords, list):
            return VerificationResult(
                problem_id=problem_id,
                domain_plugin=self.name,
                verdict="FAIL",
                metric_name="lennard_jones_energy",
                higher_is_better=False,
                logs=["Missing `coordinates` array (N x 3) or small-molecule SMILES payload for chemistry/materials verifier."],
            )

        n_atoms = len(coords)
        if n_atoms not in LJ_REFERENCE_MINIMA:
            return VerificationResult(
                problem_id=problem_id,
                domain_plugin=self.name,
                verdict="FAIL",
                metric_name="lennard_jones_energy",
                higher_is_better=False,
                logs=[
                    f"UNSUPPORTED_LJ_CLUSTER_SIZE: N={n_atoms} is not in locked LJ_REFERENCE_MINIMA "
                    f"({sorted(LJ_REFERENCE_MINIMA.keys())}). Failing closed."
                ],
                details={"reason_code": "UNSUPPORTED_LJ_CLUSTER_SIZE", "n_atoms": n_atoms},
            )

        energy, errs = compute_lennard_jones_energy(coords, sigma=LOCKED_SIGMA, epsilon=LOCKED_EPSILON)
        if errs or energy is None:
            return VerificationResult(
                problem_id=problem_id,
                domain_plugin=self.name,
                verdict="FAIL",
                metric_name="lennard_jones_energy",
                higher_is_better=False,
                logs=errs,
            )

        record = LJ_REFERENCE_MINIMA[n_atoms]
        beats = energy < (record - STRICT_BEAT_EPS)
        logs = [
            f"Exact Lennard-Jones 12-6 analytical energy (locked sigma=1.0, eps=1.0) for N={n_atoms}: "
            f"E={energy} (locked Cambridge record={record}).",
        ]
        if not beats:
            logs.append(f"Does not strictly beat locked Cambridge Cluster Database minimum {record}.")
        return VerificationResult(
            problem_id=problem_id,
            domain_plugin=self.name,
            verdict="PASS" if beats else "FAIL",
            metric_name="lennard_jones_energy",
            metric_value=energy,
            record_threshold=record,
            higher_is_better=False,
            logs=logs,
            details={"n_atoms": n_atoms, "sigma": LOCKED_SIGMA, "epsilon": LOCKED_EPSILON, "mlip_backend": "analytical_lj12_6"},
        )

    def _verify_smiles_list(self, problem_id: str, items: list[tuple[str, str, str | None]]) -> VerificationResult:
        checked: list[dict[str, Any]] = []
        for field_name, smi, declared_ik in items:
            if declared_ik:
                known_ik = sci_check.lookup_known_drug(inchikey=declared_ik)
                if known_ik:
                    return VerificationResult(
                        problem_id=problem_id,
                        domain_plugin=self.name,
                        verdict="FAIL",
                        metric_name="chem_smiles_check",
                        metric_value=0.0,
                        record_threshold=1.0,
                        higher_is_better=True,
                        is_intermediate_or_modified=True,
                        logs=[f"KNOWN_DRUG_COPY ({field_name}): InChIKey `{declared_ik}` matches approved drug `{known_ik['name']}`."],
                        details={"reason_code": "KNOWN_DRUG_COPY", "field": field_name, "known_drug": known_ik},
                    )
            rd_ok, rd_code, rd_detail, rd_metrics = sci_check.check_smiles_string(
                smi, allow_salts=False, check_novelty=True
            )
            if rd_ok is False:
                return VerificationResult(
                    problem_id=problem_id,
                    domain_plugin=self.name,
                    verdict="FAIL",
                    metric_name="chem_smiles_check",
                    metric_value=0.0,
                    record_threshold=1.0,
                    higher_is_better=True,
                    is_intermediate_or_modified=(rd_code == "KNOWN_DRUG_COPY"),
                    logs=[f"{rd_code} ({field_name}): {rd_detail}"],
                    details={"reason_code": rd_code, "field": field_name, "smiles": smi[:120], **rd_metrics},
                )
            if rd_ok is None:
                return VerificationResult(
                    problem_id=problem_id,
                    domain_plugin=self.name,
                    verdict="FAIL",
                    metric_name="chem_smiles_check",
                    metric_value=0.0,
                    record_threshold=1.0,
                    higher_is_better=True,
                    logs=[f"MISSING_RDKIT_DEPENDENCY ({field_name}): RDKit is required to validate SMILES in chem_materials.py."],
                    details={"reason_code": "MISSING_RDKIT_DEPENDENCY", "field": field_name},
                )
            checked.append({"field": field_name, **rd_metrics})

        # Valid RDKit screen alone cannot mark a benchmark problem solved without beating a quantitative record
        return VerificationResult(
            problem_id=problem_id,
            domain_plugin=self.name,
            verdict="FAIL",
            metric_name="chem_smiles_check",
            metric_value=1.0,
            record_threshold=1.0,
            higher_is_better=True,
            is_intermediate_or_modified=True,
            logs=[
                f"RDKit validation & novelty check passed for {len(checked)} molecule(s).",
                "Golden Rule: in-silico SMILES validation alone cannot mark a chemistry problem Solved without beating a locked benchmark target.",
            ],
            details={"molecules": checked},
        )

    def _verify_chem_file(self, problem_id: str, path: pathlib.Path) -> VerificationResult:
        try:
            res = sci_check.SciResult(path=sci_check.rel(path))
            sci_check.check_chem(path, res, allow_salts=False)
        except sci_check.MissingDependency as exc:
            return VerificationResult(
                problem_id=problem_id,
                domain_plugin=self.name,
                verdict="FAIL",
                metric_name="chem_smiles_check",
                metric_value=0.0,
                record_threshold=1.0,
                higher_is_better=True,
                logs=[f"MISSING_RDKIT_DEPENDENCY: {exc}"],
                details={"reason_code": "MISSING_RDKIT_DEPENDENCY"},
            )

        # Enforce offline novelty blocklist on every parsed record
        for rec in res.records:
            if rec.get("known_drug_match"):
                km = rec["known_drug_match"]
                return VerificationResult(
                    problem_id=problem_id,
                    domain_plugin=self.name,
                    verdict="FAIL",
                    metric_name="chem_smiles_check",
                    metric_value=0.0,
                    record_threshold=1.0,
                    higher_is_better=True,
                    is_intermediate_or_modified=True,
                    logs=[f"KNOWN_DRUG_COPY ({rec.get('name')}): matches approved drug `{km['name']}` ({km['inchikey']})."],
                    details={"reason_code": "KNOWN_DRUG_COPY", "known_drug": km},
                )

        if not res.ok:
            return VerificationResult(
                problem_id=problem_id,
                domain_plugin=self.name,
                verdict="FAIL",
                metric_name="chem_smiles_check",
                metric_value=0.0,
                record_threshold=1.0,
                higher_is_better=True,
                logs=res.errors,
                details={"reason_code": "RDKIT_VALIDATION_FAILED", "summary": res.summary},
            )

        return VerificationResult(
            problem_id=problem_id,
            domain_plugin=self.name,
            verdict="FAIL",
            metric_name="chem_smiles_check",
            metric_value=1.0,
            record_threshold=1.0,
            higher_is_better=True,
            is_intermediate_or_modified=True,
            logs=[
                f"RDKit artifact check passed for {res.path} ({res.summary.get('passed', 0)} molecule(s)).",
                "Golden Rule: chemical validity alone cannot mark a chemistry problem Solved without beating a locked benchmark target.",
            ],
            details={"summary": res.summary, "records": res.records[:10]},
        )
