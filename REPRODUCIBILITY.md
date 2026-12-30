# Reproducing the Lean proof

I use Lean 4.37.0-rc1 and the nine package revisions pinned in [lake-manifest.json](lake-manifest.json). A fresh checkout contains all 406 project modules. To build them, install Git, Python 3.10 or later and Elan. A short checkout path is preferable on Windows.

Run the commands below from the repository root. The first scan checks the source files, import graph and checksums offline. Preparing the dependencies requires network access or a [matching cache](#using-an-existing-dependency-cache). If a binary cache is unavailable, build the pinned Mathlib revision locally. Avoid `lake update`, which can change the dependency revisions.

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

The scripts use only the Python standard library. The PowerShell function below checks each native command's exit code.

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

## Interpreting the build

The driver compiles the local modules in dependency order. The `--fresh` option requires an output directory free of project objects. For a second run, choose new output and log paths. Allow several gigabytes of memory and enough disk space for Mathlib. Set `--jobs 1` if memory is limited.

Check that every compilation succeeds and the log contains `Fresh replay OK Validation`. The [version 1.0.0 build](VERIFICATION.md) produced deprecation and style warnings. A successful source scan alone establishes neither compilation nor kernel replay.

To inspect the quantifiers, compare [the Mathlib formulation](Literature.lean), [the proof relating the formulations](Bridge.lean) and [the statements for the numbered problems](IndependentSemanticAudit.lean).

## Checking the exported proofs

To repeat the additional checks, put the exporter and the five checker executables in the toolchain's `bin` directory. The commands fail if a requested executable is absent. These tools are optional for building the Lean proof. In PowerShell, replace `python3 -BS` with `py -BS` and run `Assert-LeanCommand` after each command.

```sh
python3 -BS tools/export_check.py --bin "$bin" --objects work/recheck --label ten export nanoda con-ron con-leche paranoid lean4lean
python3 -BS tools/inspect_export.py work/ten.ndjson
python3 -BS tools/check_claim.py --bin "$bin" --objects work/recheck --label ten
```

The export includes ten theorems and their dependencies. The inspector checks for proof expressions and lists the axioms. The checkers validate the proof terms. The final command elaborates a [separate Boolean statement](reference/Claim.txt), applies `Independent.simultaneous` at that type and compares the exported expressions after expanding a compiler-generated proof of a numeral side condition. [Bridge.lean](Bridge.lean) handles the set formulation.

## Using an existing dependency cache

If another checkout already has all nine packages built at the pinned revisions, use its directory in place of `.` in `--consumer .`. Pass the same `--consumer` argument to `build.py`, `export_check.py` and `check_claim.py`. That directory must contain `.lake/packages`. Use the pinned compiler and a fresh output directory for the local modules.

## Checking the remaining declarations

To inspect declarations outside [Audit.lean](Audit.lean), copy [ExtraAudit.txt](reference/ExtraAudit.txt) and [Duplicates.txt](reference/Duplicates.txt) into `work/` with the extension `.lean`. Set `LEAN_PATH` to the absolute path of `work/recheck` followed by the nine absolute package paths ending in `.lake/build/lib/lean`. Separate the entries with the system path separator.

Run `lean work/ExtraAudit.lean` and `lean work/Duplicates.lean`. Expect 28 additional entries and six matching pairs of generated constants. These commands inspect the elaborated environment without adding proof terms.

The [verification record](VERIFICATION.md) describes the Windows run. The Linux commands and the optional [manual workflow](.github/workflows/verify.yml) are provided for replication.
