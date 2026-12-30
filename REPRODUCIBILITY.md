# From source to the theorem

The source distribution has 406 Lean modules, including three independent review modules. Start in a fresh checkout, preferably with a short path. Use Git, Python 3.10+, Elan and Lean 4.37.0-rc1. No earlier project, private file or external proof certificate is needed. The project uses the Mathlib revision in `lake-manifest.json`. Preparing its nine dependencies requires network access or a matching cache. Avoid `lake update`. If necessary build the specified revision of Mathlib locally. The first scan can be run before dependency setup.

## Linux shell

```sh
set -eu
python3 -BS tools/scan.py
elan toolchain install leanprover/lean4:v4.37.0-rc1
lake exe cache get
bin="$(lean --print-prefix)/bin"
python3 -BS tools/scan.py --consumer .
python3 -BS tools/build.py Validation --bin "$bin" --jobs 2 --fresh --out work/recheck --log logs/recheck.txt --replay
python3 -BS tools/scan.py --consumer . --objects work/recheck
python3 -BS tools/inspect_run.py logs/recheck.txt
```

## Windows PowerShell

Use a new directory and check each native command's exit code. The verification scripts use the Python standard library.

```powershell
$ErrorActionPreference = 'Stop'
$env:PYTHONUTF8 = '1'
$env:PYTHONIOENCODING = 'utf-8'
function Assert-LeanCommand {
    if ($LASTEXITCODE -ne 0) { throw "Exit code $LASTEXITCODE" }
}
py -BS tools/scan.py
Assert-LeanCommand
elan toolchain install leanprover/lean4:v4.37.0-rc1
Assert-LeanCommand
lake exe cache get
Assert-LeanCommand
$bin = Join-Path (lean --print-prefix) bin
py -BS tools/scan.py --consumer .
Assert-LeanCommand
py -BS tools/build.py Validation --bin "$bin" --jobs 2 --fresh --out work/recheck --log logs/recheck.txt --replay
Assert-LeanCommand
py -BS tools/scan.py --consumer . --objects work/recheck
Assert-LeanCommand
py -BS tools/inspect_run.py logs/recheck.txt
Assert-LeanCommand
```

The driver compiles every local dependency from source in topological order with the pinned external package paths. `--fresh` refuses an output directory containing project objects. Use new output and log names for subsequent runs. Allow several GB of free memory, reduce to one job if necessary and check disk space for Mathlib. There are deprecation and style warnings. A valid run must include all compilations and `Fresh replay OK Validation`. The audit enumerates the original imported modules and checks transitive axioms. Validation prints the additional reference and bridge dependencies. Check the quantifiers in [Literature](Literature.lean), [the bridge](Bridge.lean) and [the original statements](IndependentSemanticAudit.lean).

## Independent verification of proof terms

The following commands assume that the executables are in the same toolchain bin directory. They fail if a requested checker is absent. The mathematical proofs do not run these programs. On PowerShell use `py -BS` in place of `python3 -BS` and check the exit codes.

```sh
python3 -BS tools/export_check.py --bin "$bin" --objects work/recheck --label ten export nanoda con-ron con-leche paranoid lean4lean
python3 -BS tools/inspect_export.py work/ten.ndjson
python3 -BS tools/check_claim.py --bin "$bin" --objects work/recheck --label ten
```

The export contains proofs and dependencies of ten named roots. The inspection script checks that each occurs as a theorem with a proof expression and lists the axiom records. It cannot replace type checking. The separate comparison script elaborates [an explicit Boolean statement](reference/Claim.txt), applies the actual theorem at that type and compares exported expressions after resolving one compiler-generated proof of a numeral side condition. The set formulation in Literature is a different statement with a proved bridge.

## Existing dependency cache

For a separate checkout with the same nine external packages already built, replace the value of `--consumer .` by that checkout's directory. Pass the same `--consumer` argument to build.py, export_check.py and check_claim.py. The directory must contain `.lake/packages`. Use the pinned compiler and a new project output directory. The source-only scan can run without the cache.

## Reading the results

The [verification record](VERIFICATION.md) explains the checks performed on Windows. The manual Actions workflow is optional. The Linux commands are provided for replication. A positive result requires a successful process exit. A scan or a partial compilation cannot certify the proof.

To check project names outside the main audit, copy [ExtraAudit.txt](reference/ExtraAudit.txt) and [Duplicates.txt](reference/Duplicates.txt) to files with extension `.lean` under `work/`. Set `LEAN_PATH` to the absolute path of `work/recheck` followed by the nine absolute package paths ending in `.lake/build/lib/lean`. Use the system path separator, and run `lean work/ExtraAudit.lean` and `lean work/Duplicates.lean`. Expect 28 entries in the additional audit and six matching pairs of generated constants. These commands inspect the elaborated environment. They contribute no proof terms.
