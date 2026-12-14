# Selective Verification CLI Design

## Goal

Allow `verify_all.py` to run a chosen verification stage or a chosen Lean module
without compiling and running every check. Preserve the current full-suite
behavior when invoked without options.

## Interface

- Repeatable `--stage NAME` selects an existing suite stage: `lean`,
  `witnesses`, `sat-farkas`, `lattices`, `algebra`, or `calibration`.
- Repeatable `--lean-file FILE` selects one or more Lean module basenames from
  `LEAN_MODULES`. It runs the Lean source scan, compiles only the selected
  modules, and audits any registered theorem axiom probes for those modules.
- With no selectors, run all stages exactly as today.
- `--stage lean` means all Lean modules, unless `--lean-file` is also supplied;
  in that case the file list restricts the Lean stage. Stage selectors and
  Lean-file selectors can be combined, with duplicate work run once.
- Unknown stages and unknown Lean filenames produce a concise argparse error
  containing valid choices; missing selector values use argparse's standard
  usage error.

## Compatibility and checks

Keep each existing stage function intact and dispatch through a small CLI
selection layer. Full-suite mode must call every stage in its current order.
Selected Lean mode must retain the `axiom`/`sorry`/`native_decide` scan and
standard-axiom audit, while avoiding all unrelated modules and test stages.
The existing all-module axiom probes remain active in full Lean-stage mode;
individual modules use a module-to-probe mapping where a probe exists.

## Examples

```text
python verify_all.py
python verify_all.py --stage witnesses
python verify_all.py --lean-file ConditionedLowerBoundArithmetic.lean
python verify_all.py --lean-file ThresholdsStandalone.lean --lean-file WitnessesStandalone.lean
python verify_all.py --stage witnesses --stage algebra --lean-file ConditionedLowerBoundArithmetic.lean
```

## Acceptance criteria

1. No arguments retain the existing six-stage full-suite behavior.
2. A single `--lean-file` compiles only that module and runs its registered
   axiom probes, with no C++, SAT, or unrelated Lean modules invoked.
3. Multiple file/stage selectors compose without duplicate checks.
4. Invalid selector names fail before running subprocesses and list valid
   choices.
5. Python syntax validation and targeted CLI smoke tests pass.
