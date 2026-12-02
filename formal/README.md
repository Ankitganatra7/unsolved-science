# formal/ · Lean 4 verification for Unsolved Science

This folder pins the Lean toolchain and Mathlib used to check every `.lean` proof in the repository.

- `lean-toolchain`: `leanprover/lean4:v4.36.0`
- `lakefile.toml` / `lake-manifest.json`: Mathlib `v4.36.0`
- `examples/`: proofs that must pass (Lean core only, and with Mathlib)
- `selftest/should_fail/`, `selftest/audit_must_fail/`: proofs that must be rejected (CI self-test of the checker)

## The rule (same as Physics in Lean and Left to Solve)

A proof passes only if:

1. Lean compiles it with exit code 0;
2. it contains no `sorry`, `admit` or `axiom` declarations, and no escape hatches
   (`unsafe`, `implemented_by`, `extern`, `native_decide`, `debug.skipKernelTC`, `#exit`, `prelude`);
3. every declaration it adds depends only on `propext`, `Classical.choice` and `Quot.sound`.
   the checker exports the file's declarations and their dependencies as NDJSON.
   `lake check` replays that export and checks the axiom allowlist;
4. imports stay within Lean core, Std, Batteries, Mathlib, Aesop, Qq and Plausible.

## Check locally

```bash
curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
python tools/lean_check.py ./Proof.lean                 # core-only proofs: works right away
(cd formal && lake exe cache get)                        # once, if your proof imports Mathlib
python tools/lean_check.py ./Proof.lean
python tools/unsolved.py verify PHYS-0002 ./Proof.lean   # same check + the Lean libraries matched to the problem
```

## Submit

```bash
python tools/unsolved.py submit PHYS-0002 --code ./Proof.lean --summary "What the theorem proves" --author <github-handle> --open-pr
```

The proof lands in `submissions/solutions/<ID>/artifacts/<name>/`. On the pull request,
`.github/workflows/lean-verify.yml` installs Lean with elan, fetches prebuilt Mathlib when needed, runs the
self-tests, then runs `tools/lean_check.py --require-compile` on every added or changed `.lean` file. A maintainer
still confirms that the theorem states the open problem: a clean proof of a weaker statement is not a solution.

## Pinned challenges

`challenges/<ID>.lean` gives the reference statement for a catalog problem. Declare its
target as a top-level `theorem solution` with a `sorry` proof. Lean proofs under `submissions/solutions/<ID>/`
must prove `theorem solution` with the same type and definitions. Comparator checks this
after the usual kernel replay and axiom check. Review the reference against the catalog
before merging it. MATH-10329 (even Goldbach) is the pilot.

Pull-request checks take each reference from the base revision. When a new reference is
added, CI checks that it compiles and exports `solution`; it governs submissions once merged.
CI builds, exports, and checks proofs in network-isolated Docker containers. To use that
path locally on Linux with Docker and the pinned toolchain:

```bash
docker build -t unsolved-science-lean:local - < formal/Dockerfile
python tools/lean_check.py --sandbox --require-compile formal/examples/CoreExample.lean
UNSOLVED_LEAN_TEST_SANDBOX=1 python tests/test_lean_comparator.py
```

## Which library to build on

`python tools/unsolved.py lean-libs <ID>` or the "Formal Verification · Lean 4" box on each problem page.
The full list lives in `web/data/lean-libraries.json` (built by `scripts/build_lean_libraries.py`).

## Credits

Physics libraries: [Physics in Lean](https://github.com/richardsondx/physics-in-lean) by Richardson Dackam (MIT).
Mathlib, Physlib and Batteries by the leanprover-community; CSLib by the Lean FRO and contributors; every other
library by its listed authors. Unsolved Science links to these projects and does not host or relicense them.
