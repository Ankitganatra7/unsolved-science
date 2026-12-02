#!/usr/bin/env python3
"""Pass/fail checker for Lean 4 proof files (used locally and by .github/workflows/lean-verify.yml).

A file PASSES only if all of these hold:
  1. static scan (comments and string literals stripped): no `sorry`, no `admit`, no `axiom`
     or `opaque` declarations, no `unsafe` / `implemented_by` / `extern` / `debug.skipKernelTC` /
     `#exit` escape hatches, no elaboration-time execution or metaprogramming (`run_cmd`, `#eval`,
     `initialize`, `builtin_initialize`, `macro`, `elab`, `syntax`, `IO.Process`, `IO.FS`,
     `open ... IO`, or check-disabling `set_option`), no syntactically vacuous or tautological
     statements (`True`, `¬False`, `False → ...`, `P → P`, `x = x`, `0 = 0`, or a `False` / `¬True` /
     `0 = 1` binder *inside a theorem/lemma statement* — the same text is a legitimate type
     ascription in a proof body), at least one `theorem`/`lemma` declaration, and imports limited to Lean
     core, Std, Batteries, Mathlib, Aesop, Qq, Plausible;
  2. Lean compiles it with the pinned toolchain and exports its declarations and dependencies
     as NDJSON. With `--sandbox` (CI), both steps run in network-isolated Docker;
  3. `lake check` replays the export through an independent kernel check and allows only
     propext, Classical.choice and Quot.sound. If a problem has a pinned challenge,
     `lake comparator` also compares the type and statement dependencies of `solution`.

Usage
  python tools/lean_check.py Proof.lean [more.lean ...]     check files (full compile when Lean is installed)
  python tools/lean_check.py --static-only Proof.lean        no toolchain needed (what verify-pr.yml runs)
  python tools/lean_check.py --changed origin/main           every .lean added/changed vs a git ref
  python tools/lean_check.py --all                           every .lean under submissions/ and formal/ (except formal/selftest)
  python tools/lean_check.py --expect-fail formal/selftest/should_fail/*.lean
                                                             self-test: each file MUST be rejected

Exit code 0 = every file passed (or, with --expect-fail, every file was rejected).
Install Lean: https://lean-lang.org/install  (elan; the toolchain is pinned in formal/lean-toolchain)
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile
from dataclasses import dataclass, field

ROOT = pathlib.Path(__file__).resolve().parent.parent
PROJECT = ROOT / "formal"
EXPORTER = PROJECT / "ExportSubmission.lean"
ALLOWED_AXIOMS = ("propext", "Classical.choice", "Quot.sound")
ALLOWED_IMPORT_ROOTS = {"Init", "Lean", "Std", "Batteries", "Mathlib", "Aesop", "Qq", "Plausible", "ProofWidgets", "ImportGraph", "LeanSearchClient"}
MATHLIB_ROOTS = {"Mathlib", "Batteries", "Aesop", "Qq", "Plausible", "ProofWidgets", "ImportGraph", "LeanSearchClient"}
SCAN_ROOTS = ("submissions", "formal")
SKIP_PARTS = {"selftest", ".lake"}
COMPILE_TIMEOUT_S = int(os.environ.get("UNSOLVED_LEAN_TIMEOUT", "1500"))
MAX_BYTES = 2 * 1024 * 1024
SANDBOX_IMAGE = os.environ.get("UNSOLVED_LEAN_SANDBOX_IMAGE", "unsolved-science-lean:local")
SANDBOX_MEMORY = os.environ.get("UNSOLVED_LEAN_SANDBOX_MEMORY", "6g")
SANDBOX_PIDS = os.environ.get("UNSOLVED_LEAN_SANDBOX_PIDS", "256")

# Legacy submission predating the `macro` ban: its two local tactic macros (`evalf`, `evalg`)
# only expand `unfold`/`generalize`/`revert`/`split`/`omega`. Keyed by LF-normalized SHA-256
# so any edit immediately removes the exemption; no new file may use `macro`.
GRANDFATHERED_MACRO_SHA256 = frozenset({
    "6d3a82fbd67c89a00a7b7bdc5c07ac8fc56470daa8dd7ee2222c9640507cf43d",
})

SORRY = re.compile(r"(?<![\w.'])sorry(?![\w'])")
FORBIDDEN = [
    (SORRY, "`sorry` (unfinished proof)"),
    (re.compile(r"(?<![\w.'])admit(?![\w'])"), "`admit` (unfinished proof)"),
    (re.compile(r"(?m)^[ \t]*(?:@\[[^\]]*\][ \t]*)?(?:(?:private|protected|noncomputable|unsafe|partial|scoped)[ \t]+)*axiom(?![\w'])"),
     "custom `axiom` declaration (only propext, Classical.choice, Quot.sound are allowed)"),
    (re.compile(r"(?<![\w.'])unsafe(?![\w'])"), "`unsafe` code"),
    (re.compile(r"(?<![\w.'])implemented_by(?![\w'])"), "`implemented_by` attribute"),
    (re.compile(r"(?<![\w.'])extern(?![\w'])"), "`extern` attribute"),
    (re.compile(r"debug\.skipKernelTC"), "`debug.skipKernelTC` (skips the kernel check)"),
    (re.compile(r"(?<![\w.'])#exit(?![\w'])"), "`#exit` (stops checking early)"),
    (re.compile(r"(?m)^[ \t]*prelude(?![\w'])"), "`prelude` (files must build on Lean core)"),
    (re.compile(r"(?<![\w.'])native_decide(?![\w'])"), "`native_decide` (trusts compiled code: adds the Lean.ofReduceBool axiom)"),
    (re.compile(r"(?<![\w.'])run_cmd(?![\w'])"), "`run_cmd` (elaboration-time code execution)"),
    (re.compile(r"(?<![\w.'])#eval(?![\w'])"), "`#eval` (elaboration-time code execution)"),
    (re.compile(r"(?m)(?:^[ \t]*|[ \t]+in[ \t]+)(?:@\[[^\]]*\][ \t]*)?(?:(?:private|protected|unsafe|scoped|local|noncomputable)[ \t]+)*initialize(?![\w'])"),
     "`initialize` (elaboration-time IO hook)"),
    (re.compile(r"(?<![\w.'])builtin_initialize(?![\w'])"), "`builtin_initialize` (elaboration-time IO hook)"),
    (re.compile(r"(?m)(?:^[ \t]*|[ \t]+in[ \t]+)(?:@\[[^\]]*\][ \t]*)?(?:(?:private|protected|scoped|local)[ \t]+)*(?:macro|macro_rules)(?![\w'])"),
     "`macro` / `macro_rules` (untrusted metaprogramming)"),
    (re.compile(r"(?m)(?:^[ \t]*|[ \t]+in[ \t]+)(?:@\[[^\]]*\][ \t]*)?(?:(?:private|protected|scoped|local)[ \t]+)*(?:elab|elab_rules|elab_without_expected_type)(?![\w'])"),
     "`elab` (custom elaborator execution)"),
    (re.compile(r"(?m)(?:^[ \t]*|[ \t]+in[ \t]+)(?:@\[[^\]]*\][ \t]*)?(?:(?:private|protected|scoped|local)[ \t]+)*(?:syntax|declare_syntax_cat)(?![\w'])"),
     "`syntax` (custom syntax extension)"),
    (re.compile(r"(?<![\w.'])IO\.Process(?![\w'])"), "`IO.Process` (subprocess execution)"),
    (re.compile(r"(?<![\w.'])IO\.FS(?![\w'])"), "`IO.FS` (filesystem access)"),
    (re.compile(r"(?<![\w.'])open[ \t]+[^\n;]*(?<![\w.'])(?:_root_\.)?IO(?:\.[\w.]+)?(?![\w'])"),
     "`open ... IO` (IO namespace import)"),
    (re.compile(r"(?<![\w.'])set_option[ \t]+(?:debug\.[\w.]+|warn\.sorry\b|sorryAsError\b|warningAsError[ \t]+false\b|kernel\.[\w.]+|compiler\.[\w.]+|checkBinderAnnotations\b|tactic\.skipAssignedInstances\b|[Ee]lab\.async\b|linter\.all[ \t]+false\b)"),
     "check-disabling `set_option`"),
    (re.compile(r"(?m)^[ \t]*(?:@\[[^\]]*\][ \t]*)?(?:(?:private|protected|noncomputable|unsafe|partial|scoped)[ \t]+)*opaque(?![\w'])"),
     "`opaque` declaration (hides the definition: a theorem about an opaque constant says nothing checkable)"),
]

# Unified opaque/vacuity/tautology gate (merged with PR #2439 rather than duplicating it).
# Rejects syntactically vacuous hypotheses, bare `True` conclusions (including
# `theorem audit_trivial : True := trivial`), and trivial syntactic tautologies.
_FALSE_PROP = r"(?:False|¬[ \t]*True|0[ \t]*=[ \t]*1|1[ \t]*=[ \t]*0|\([ \t]*0[ \t]*:[ \t]*\w+[ \t]*\)[ \t]*=[ \t]*1)"
_THM_HDR = (
    r"(?m)^[ \t]*(?:@\[[^\]]*\][ \t]*)?(?:(?:private|protected|noncomputable)[ \t]+)*"
    r"(?:theorem|lemma)[ \t]+[^\s:({\[]+(?:\s*[({\[][^(){}\[\]]*[)}\]])*\s*:"
)
_THEOREM_DECL_RE = re.compile(
    r"(?m)^[ \t]*(?:@\[[^\]]*\][ \t]*)?(?:(?:private|protected|noncomputable)[ \t]+)*(?:theorem|lemma)[ \t]+([^\s:({\[]+)"
)
# A vacuous-hypothesis binder only disqualifies a proof when it appears inside a
# theorem/lemma *statement*. The same text is a legitimate type ascription in a
# proof body, e.g. `exact absurd (hN : (0 : I) = 1) zero_ne_one` (FORM-20305 / Linz15):
# there `(hN : (0 : I) = 1)` *uses* an already proven hypothesis at a specialised
# type instead of assuming a false one.
_VACUOUS_HYPOTHESIS_RE = re.compile(
    r"[(\[{][ \t]*(?:[^():\[\]{}\n]+:)?[ \t]*(?:Fact[ \t]+)?\(?" + _FALSE_PROP + r"\)?[ \t]*[)\]}]"
)
_ASSIGN_RE = re.compile(r":=")


def _statement_spans(code: str) -> list[tuple[int, int]]:
    """(start, end) span of every theorem/lemma statement: declaration to the proof's `:=`."""
    spans: list[tuple[int, int]] = []
    for m in _THEOREM_DECL_RE.finditer(code):
        assign = _ASSIGN_RE.search(code, m.end())
        end = assign.start() if assign else code.find("\n", m.end())
        spans.append((m.start(), end if end > m.start() else len(code)))
    return spans


def _vacuous_hypothesis_hits(code: str) -> list[int]:
    """Line numbers of vacuous-hypothesis binders inside theorem/lemma statements only."""
    hits: list[int] = []
    for start, end in _statement_spans(code):
        for m in _VACUOUS_HYPOTHESIS_RE.finditer(code, start, end):
            hits.append(code.count("\n", 0, m.start()) + 1)
    return sorted(set(hits))


VACUOUS = [
    (re.compile(_THM_HDR + r"\s*(?:(?:∀[^\n:=]*,|[^\n:=]+→)\s*)*\(?True(?:\s*∧\s*True)*\)?\s*:="),
     "vacuous conclusion (a theorem whose statement is `True` proves nothing)"),
    (re.compile(_THM_HDR + r"\s*(?:¬|Not\s+)\s*\(?False\)?\s*:="),
     "tautological conclusion (`¬ False` proves nothing)"),
    (re.compile(_THM_HDR + r"\s*\(?False\)?\s*→"),
     "vacuous implication (`False → ...` proves anything trivially)"),
    (re.compile(_THM_HDR + r"\s*([A-Za-z_][\w']*)\s*(?:→|↔|=)\s*\1\s*:="),
     "tautological identity (`P → P`, `P ↔ P`, or `x = x` proves nothing)"),
    (re.compile(_THM_HDR + r"\s*(\d+)\s*=\s*\1\s*:="),
     "tautological numeric identity (`n = n` proves nothing)"),
]

@dataclass
class LeanResult:
    path: str
    ok: bool = True
    compiled: bool | None = None
    kernel_rechecked: bool | None = None
    sandboxed: bool = False
    errors: list[str] = field(default_factory=list)
    notes: list[str] = field(default_factory=list)
    declarations: int | None = None

    def fail(self, msg: str) -> None:
        self.ok = False
        self.errors.append(msg)


def strip_comments_and_strings(src: str) -> str:
    """Remove Lean comments (`--`, nested `/- -/`) and string/char literals, keeping newlines."""
    out: list[str] = []
    i, n, depth = 0, len(src), 0
    while i < n:
        two = src[i:i + 2]
        if depth:
            if two == "/-":
                depth += 1; i += 2; continue
            if two == "-/":
                depth -= 1; i += 2; continue
            out.append("\n" if src[i] == "\n" else " "); i += 1; continue
        if two == "/-":
            depth = 1; i += 2; continue
        if two == "--":
            j = src.find("\n", i)
            i = n if j < 0 else j
            continue
        if src[i] == '"':
            i += 1
            while i < n and src[i] != '"':
                i += 2 if src[i] == "\\" else 1
            i += 1
            out.append('""')
            continue
        if src[i] == "'" and i + 2 < n and (src[i + 2] == "'" or (src[i + 1] == "\\" and i + 3 < n and src[i + 3] == "'")):
            # char literal like 'a' or '\n' (identifiers such as h' are untouched)
            prev = src[i - 1] if i else " "
            if not (prev.isalnum() or prev in "_'."):
                i += 4 if src[i + 1] == "\\" else 3
                out.append("' '")
                continue
        out.append(src[i]); i += 1
    return "".join(out)


def imports_of(code: str) -> list[str]:
    mods: list[str] = []
    for m in re.finditer(r"(?m)^[ \t]*import[ \t]+([^\n]+)", code):
        mods += m.group(1).split()
    return mods


def static_scan(path: pathlib.Path, res: LeanResult, audit_only: bool = False,
                *, allow_sorry: bool = False) -> str | None:
    if not path.is_file():
        res.fail("file not found")
        return None
    if path.suffix != ".lean":
        res.fail("not a .lean file")
        return None
    if path.stat().st_size > MAX_BYTES:
        res.fail("file larger than 2 MB")
        return None
    try:
        src = path.read_text(encoding="utf-8")
    except UnicodeDecodeError:
        res.fail("file is not UTF-8 text")
        return None
    code = strip_comments_and_strings(src)
    src_sha256 = hashlib.sha256(src.replace("\r\n", "\n").encode("utf-8")).hexdigest()
    for rx, label in ([] if audit_only else FORBIDDEN + VACUOUS):
        if allow_sorry and rx is SORRY:
            continue
        if "`macro`" in label and src_sha256 in GRANDFATHERED_MACRO_SHA256:
            continue
        hits = [code.count("\n", 0, m.start()) + 1 for m in rx.finditer(code)]
        if hits:
            res.fail(f"forbidden {label} at line(s) {', '.join(map(str, hits[:8]))}")
    if not audit_only:
        hyp_hits = _vacuous_hypothesis_hits(code)
        if hyp_hits:
            res.fail("forbidden vacuous hypothesis (a binder of type `False`, `¬True` or `0 = 1` "
                     f"makes any statement provable) at line(s) {', '.join(map(str, hyp_hits[:8]))}")
    if not audit_only and not _THEOREM_DECL_RE.search(code):
        res.fail("Lean proof contains no `theorem` or `lemma` declaration")
    for mod in imports_of(code):
        if mod.split(".")[0] not in ALLOWED_IMPORT_ROOTS:
            res.fail(f"import `{mod}` not allowed (allowed roots: {', '.join(sorted(ALLOWED_IMPORT_ROOTS))})")
    return src


def lean_bin() -> str | None:
    for cand in (shutil.which("lake"), str(pathlib.Path.home() / ".elan" / "bin" / "lake")):
        if cand and pathlib.Path(cand).exists():
            return cand
    return None


def mathlib_ready() -> bool:
    return (PROJECT / ".lake" / "packages" / "mathlib" / ".lake" / "build").is_dir()


def needs_mathlib_src(src: str) -> bool:
    return any(m.split(".")[0] in MATHLIB_ROOTS for m in imports_of(strip_comments_and_strings(src)))


def lean_toolchain_prefix(lake: str) -> pathlib.Path | None:
    """Resolve the active Lean toolchain prefix directory (e.g. ~/.elan/toolchains/<tc>)."""
    lean = str(pathlib.Path(lake).with_name("lean"))
    try:
        proc = subprocess.run([lean, "--print-prefix"], cwd=PROJECT, capture_output=True, text=True, timeout=30, check=False)
    except (OSError, subprocess.TimeoutExpired):
        return None
    if proc.returncode != 0 or not proc.stdout.strip():
        return None
    return pathlib.Path(proc.stdout.strip()).resolve()


def formal_lean_path(lake: str, needs_mathlib: bool) -> str:
    """Resolve LEAN_PATH from the trusted formal/ workspace before touching any submission."""
    if not needs_mathlib:
        return ""
    proc = subprocess.run([lake, "env", "printenv", "LEAN_PATH"], cwd=PROJECT, capture_output=True, text=True, timeout=60, check=False)
    if proc.returncode != 0:
        return ""
    return proc.stdout.strip()


def build_docker_sandbox_cmd(
    *,
    toolchain_dir: pathlib.Path,
    work_dir: pathlib.Path,
    lean_exe: str,
    lean_args: list[str],
    lean_path: str,
    formal_dir: pathlib.Path | None = None,
    image: str = SANDBOX_IMAGE,
    uid_gid: str | None = None,
    work_writable: bool = True,
) -> list[str]:
    """Build a network-isolated, read-only Docker invocation with no host secrets.

    The toolchain and formal/.lake cache are mounted read-only at their host paths so
    LEAN_PATH entries and symlinks resolve identically while preventing cache poisoning.
    The work directory is writable only for compilation.
    """
    cmd = [
        "docker", "run", "--rm",
        "--network=none",
        "--pull=never",
        "--read-only",
        "--cap-drop=ALL",
        "--security-opt=no-new-privileges",
        f"--pids-limit={SANDBOX_PIDS}",
        f"--memory={SANDBOX_MEMORY}",
        "--tmpfs", "/tmp:rw,nosuid,size=512m",
    ]
    if uid_gid:
        cmd += ["-u", uid_gid]
    tc = str(toolchain_dir)
    wd = str(work_dir)
    cmd += ["-v", f"{tc}:{tc}:ro"]
    if formal_dir is not None:
        fd = str(formal_dir)
        cmd += ["-v", f"{fd}:{fd}:ro"]
    work_mode = "rw" if work_writable else "ro"
    cmd += ["-v", f"{wd}:{wd}:{work_mode}", "-w", wd]
    cmd += ["-e", f"PATH={toolchain_dir / 'bin'}:/usr/bin:/bin"]
    cmd += ["-e", "HOME=/tmp", "-e", "LEAN_ABORT_ON_PANIC=1"]
    if lean_path:
        cmd += ["-e", f"LEAN_PATH={lean_path}"]
    cmd += [image, "timeout", "--kill-after=5s", f"{COMPILE_TIMEOUT_S}s", lean_exe, *lean_args]
    return cmd


def _clean_host_env(lean_path: str, toolchain_dir: pathlib.Path | None = None) -> dict[str, str]:
    """Minimal environment for host-side Lean steps (strips CI tokens and secrets)."""
    keep = ("PATH", "HOME", "USERPROFILE", "SYSTEMROOT", "TEMP", "TMP", "ELAN_HOME", "LANG", "LC_ALL")
    env = {k: v for k, v in os.environ.items() if k in keep}
    if toolchain_dir is not None:
        tc_bin = str(toolchain_dir / "bin")
        env["PATH"] = f"{tc_bin}{os.pathsep}{env.get('PATH', '')}" if env.get("PATH") else tc_bin
        env["LEAN_SYSROOT"] = str(toolchain_dir)
    env["LEAN_ABORT_ON_PANIC"] = "1"
    if lean_path:
        env["LEAN_PATH"] = lean_path
    else:
        env.pop("LEAN_PATH", None)
    return env


def reference_path(shown: str) -> pathlib.PurePosixPath | None:
    parts = pathlib.PurePosixPath(shown).parts
    if len(parts) == 3 and parts[:2] == ("formal", "challenges"):
        return pathlib.PurePosixPath(shown)
    if len(parts) >= 4 and parts[:2] == ("submissions", "solutions"):
        return pathlib.PurePosixPath("formal", "challenges", parts[2] + ".lean")
    return None


def read_reference(ref: pathlib.PurePosixPath, base: str | None) -> str | None:
    if base is None:
        path = ROOT / ref
        return path.read_text(encoding="utf-8") if path.is_file() else None

    git = ["git", "-C", str(ROOT)]
    entry = subprocess.check_output([*git, "ls-tree", base, "--", ref.as_posix()], text=True)
    if not entry:
        return None
    if not entry.startswith("100"):
        raise ValueError(f"{ref} in {base} must be a tracked regular file")
    return subprocess.check_output([*git, "show", f"{base}:{ref}"], encoding="utf-8")


def compile_and_audit(
    path: pathlib.Path,
    src: str,
    res: LeanResult,
    lake: str,
    soft_missing_mathlib: bool = False,
    sandbox: bool = False,
    reference: str | None = None,
    is_reference: bool = False,
) -> None:
    needs_mathlib = needs_mathlib_src(src) or (reference is not None and needs_mathlib_src(reference))
    if needs_mathlib and not mathlib_ready():
        msg = "this file or its reference imports Mathlib: run `cd formal && lake exe cache get`, then re-run"
        if soft_missing_mathlib:
            res.notes.append(msg + "; full check runs in lean-verify CI")
        else:
            res.fail(msg)
        return

    tc_dir = lean_toolchain_prefix(lake)
    if tc_dir is None:
        res.fail("could not resolve Lean toolchain prefix")
        return
    if sandbox and not shutil.which("docker"):
        res.fail("--sandbox requested but `docker` is not installed")
        return
    base_lean_path = formal_lean_path(lake, needs_mathlib)
    if needs_mathlib and not base_lean_path:
        res.fail("could not resolve Mathlib LEAN_PATH from formal/")
        return

    def run(tool, args, cwd, lean_path="", *, writable=False, formal=False, stdout=None):
        executable = tc_dir / "bin" / (tool + (".exe" if os.name == "nt" else ""))
        cmd = [str(executable), *args]
        env = _clean_host_env(lean_path, tc_dir)
        if sandbox:
            res.sandboxed = True
            cmd = build_docker_sandbox_cmd(
                toolchain_dir=tc_dir, work_dir=cwd, lean_exe=str(executable),
                lean_args=args, lean_path=lean_path,
                formal_dir=PROJECT.resolve() if formal else None,
                uid_gid=f"{os.getuid()}:{os.getgid()}" if hasattr(os, "getuid") else None,
                work_writable=writable,
            )
            env = None
        proc = subprocess.run(
            cmd, cwd=cwd, env=env, stdout=stdout or subprocess.PIPE, stderr=subprocess.PIPE,
            encoding="utf-8", errors="replace", timeout=COMPILE_TIMEOUT_S + (15 if sandbox else 0), check=False,
        )
        return proc.returncode, (proc.stdout or "") + proc.stderr

    def export(source: str, module: str, targets: str, root: pathlib.Path) -> int | None:
        # Only this module's compilation directory is writable. The export and the
        # other module live outside it and are never mounted into this invocation.
        work = root / module
        work.mkdir()
        lean_file = work / f"{module}.lean"
        lean_file.write_text(source, encoding="utf-8")
        rc, out = run(
            "lean", [f"--root={work}", "-o", f"{module}.olean", lean_file.name],
            work, base_lean_path, writable=True, formal=needs_mathlib,
        )
        if module == "Submission" or is_reference:
            res.compiled = rc == 0
        if rc or not (work / f"{module}.olean").is_file():
            res.fail(f"{module} compilation failed (exit {rc}): {out[-1500:]}")
            return None
        if module == "Submission" and "declaration uses 'sorry'" in out:
            res.fail("Lean reports: declaration uses 'sorry'")
            return None
        with (root / f"{module}.ndjson").open("w+b") as output:
            rc, out = run("lean", ["--run", str(EXPORTER), module, targets, str(work)],
                          work, base_lean_path, formal=True, stdout=output)
            if rc and not out:
                output.seek(max(0, output.tell() - 1500))
                out = output.read().decode("utf-8", errors="replace")
        count = re.search(r"(?m)^Exported (\d+) declarations$", out)
        if rc or count is None:
            res.fail(f"{module} export failed (exit {rc}): {out[-1500:]}")
            return None
        return int(count.group(1))

    try:
        with tempfile.TemporaryDirectory(prefix="unsolved-lean-") as td:
            root = pathlib.Path(td).resolve()
            if is_reference:
                export(src, "Challenge", "challenge", root)
                return
            if reference is not None and export(reference, "Challenge", "challenge", root) is None:
                return
            declarations = export(src, "Submission", "compare" if reference is not None else "audit", root)
            if declarations is None:
                return

            # CI uses Docker instead of bwrap. Local checks without --sandbox run on the host.
            isolation = ["--inadvisably-no-sandbox"]
            rc, out = run("lake", ["check", *isolation, "--from-export=Submission.ndjson"], root)
            res.kernel_rechecked = rc == 0
            if rc:
                res.fail(f"lake check failed (exit {rc}): {out[-1500:]}")
                return
            res.declarations = declarations
            res.notes.append(f"lake check passed on {declarations} declarations: only {', '.join(ALLOWED_AXIOMS)}")

            if reference is not None:
                (root / "comparator.json").write_text(json.dumps({
                    "challenge_module": "Challenge",
                    "solution_module": "Submission",
                    "theorem_names": ["solution"],
                    "permitted_axioms": ALLOWED_AXIOMS,
                }), encoding="utf-8")
                rc, out = run(
                    "lake", ["comparator", *isolation, "--challenge-from-export=Challenge.ndjson",
                             "--solution-from-export=Submission.ndjson"], root,
                )
                if rc:
                    res.fail(f"lake comparator failed (exit {rc}): {out[-1500:]}")
                else:
                    res.notes.append("lake comparator matched the pinned solution statement")
    except subprocess.TimeoutExpired as exc:
        res.fail(f"{path.name}: Lean verification timed out after {exc.timeout}s")
    except OSError as exc:
        res.fail(f"{path.name}: Lean verification could not run: {exc}")


def check_file(
    path: pathlib.Path,
    static_only: bool = False,
    audit_only: bool = False,
    soft_missing_mathlib: bool = False,
    sandbox: bool = False,
    require_kernel_recheck: bool = False,
    *,
    base: str | None = None,
) -> LeanResult:
    try:
        shown = pathlib.Path(os.path.abspath(path)).relative_to(ROOT).as_posix()
    except ValueError:
        shown = str(path)
    res = LeanResult(path=shown)
    ref = reference_path(shown)
    is_reference = ref is not None and ref.as_posix() == shown
    if ref is not None and (ROOT / shown).resolve() != ROOT / shown:
        res.fail("Lean proofs and reference statements must use regular paths without symlinks")
        return res
    src = static_scan(path, res, audit_only, allow_sorry=is_reference)
    if src is None or not res.ok:
        return res
    if static_only:
        res.notes.append("static scan only: full compile + axiom audit runs in lean-verify CI")
        return res
    lake = lean_bin()
    if not lake:
        res.notes.append("Lean toolchain not installed: static scan passed, full compile + axiom audit runs in lean-verify CI "
                         "(install elan: https://lean-lang.org/install)")
        res.compiled = None
        return res
    try:
        reference = read_reference(ref, base) if ref is not None and not is_reference else None
    except (OSError, ValueError, subprocess.CalledProcessError) as exc:
        res.fail(f"could not read pinned reference {ref}: {exc}")
        return res
    compile_and_audit(
        path, src, res, lake,
        soft_missing_mathlib=soft_missing_mathlib,
        sandbox=sandbox,
        reference=reference,
        is_reference=is_reference,
    )
    if require_kernel_recheck and not is_reference and res.ok and res.kernel_rechecked is not True:
        res.fail("independent kernel recheck did not run")
    return res


def changed_lean(base: str) -> list[pathlib.Path]:
    def run(*a: str) -> str:
        return subprocess.run(["git", *a], cwd=ROOT, capture_output=True, text=True, check=True).stdout
    try:
        out = run("diff", "--name-only", "-z", "--diff-filter=AMRT", f"{base}...HEAD")
    except subprocess.CalledProcessError:
        out = run("diff", "--name-only", "-z", "--diff-filter=AMRT", base, "HEAD")
    return [ROOT / p for p in out.split("\0") if p.endswith(".lean") and p.startswith(("submissions/", "formal/"))
            and ROOT / p != EXPORTER
            and not SKIP_PARTS.intersection(pathlib.PurePosixPath(p).parts)]


def all_lean() -> list[pathlib.Path]:
    files: list[pathlib.Path] = []
    for r in SCAN_ROOTS:
        files += [p for p in (ROOT / r).rglob("*.lean") if p != EXPORTER and not SKIP_PARTS.intersection(p.relative_to(ROOT).parts)]
    return sorted(files)


def print_result(r: LeanResult, expect_fail: bool = False) -> None:
    tag = ("REJECTED (expected)" if not r.ok else "PASSED (should have failed)") if expect_fail else ("PASS" if r.ok else "FAIL")
    print(f"[{tag}] {r.path}")
    for e in r.errors:
        print(f"   x {e}")
    for nte in r.notes:
        print(f"   - {nte}")


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("files", nargs="*")
    ap.add_argument("--changed", metavar="REF", help="check .lean files added/changed vs REF")
    ap.add_argument("--all", action="store_true", help="check every .lean under submissions/ and formal/")
    ap.add_argument("--static-only", action="store_true")
    ap.add_argument("--expect-fail", action="store_true", help="self-test: every file must be rejected")
    ap.add_argument("--require-compile", action="store_true", help="fail if the Lean toolchain is missing (CI)")
    ap.add_argument("--sandbox", action="store_true",
                    help="compile submission inside a network-isolated, read-only Docker container with no secrets")
    ap.add_argument("--require-kernel-recheck", action="store_true",
                    help="fail if independent kernel replay does not run on a proof")
    ap.add_argument("--audit-only", action="store_true",
                    help="skip the keyword scan and self-test compilation, export and kernel checks")
    ap.add_argument("--plan", metavar="GITHUB_OUTPUT", help="CI: write files=<n> and mathlib=true|false to this file, then exit")
    ap.add_argument("--json", action="store_true")
    a = ap.parse_args(argv)
    base = None
    if a.changed:
        base = subprocess.check_output(
            ["git", "-C", str(ROOT), "rev-parse", "--verify", f"{a.changed}^{{commit}}"], text=True,
        ).strip()
    paths = [pathlib.Path(os.path.abspath(f)) for f in a.files]
    if a.changed:
        paths += changed_lean(base)
    if a.all:
        paths += all_lean()
    paths = sorted(set(paths))
    if a.plan:
        def needs_mathlib(path: pathlib.Path) -> bool:
            if path.is_relative_to(ROOT) and path.resolve() != path:
                return False
            if path.is_file() and needs_mathlib_src(path.read_text(encoding="utf-8", errors="replace")):
                return True
            ref = reference_path(path.relative_to(ROOT).as_posix()) if path.is_relative_to(ROOT) else None
            return ref is not None and needs_mathlib_src(read_reference(ref, base) or "")

        mathlib = any(needs_mathlib(p) for p in paths)
        with open(a.plan, "a", encoding="utf-8") as fh:
            fh.write(f"files={len(paths)}\nmathlib={'true' if mathlib else 'false'}\n")
        print(f"plan: {len(paths)} .lean file(s), Mathlib needed: {mathlib}")
        for p in paths:
            print("  " + (p.relative_to(ROOT).as_posix() if p.is_relative_to(ROOT) else str(p)))
        return 0
    if not paths:
        print("No .lean files to check.")
        return 0
    if a.require_compile and not a.static_only and not lean_bin():
        print("Lean toolchain (lake) not found but --require-compile was given", file=sys.stderr)
        return 2
    results = [
        check_file(
            p,
            static_only=a.static_only,
            audit_only=a.audit_only,
            sandbox=a.sandbox,
            require_kernel_recheck=a.require_kernel_recheck,
            base=base,
        )
        for p in paths
    ]
    if a.json:
        print(json.dumps([r.__dict__ for r in results], indent=2))
    else:
        for r in results:
            print_result(r, a.expect_fail)
    if a.expect_fail:
        ok = all(not r.ok for r in results)
        print(f"\nSelf-test: {sum(not r.ok for r in results)}/{len(results)} bad files rejected.")
        return 0 if ok else 1
    if a.require_compile and any(r.ok and r.compiled is not True for r in results):
        print("Some files were not compiled.", file=sys.stderr)
        return 1
    n_ok = sum(r.ok for r in results)
    print(f"\n{n_ok}/{len(results)} Lean file(s) passed.")
    return 0 if n_ok == len(results) else 1


if __name__ == "__main__":
    sys.exit(main())
