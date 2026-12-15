# R3-A — Integration proposal: `Sub570ChangGeneral` (proposal only, NOT applied)

Date: 2026-12-15. Track folder:
`experiments/next-2026-12-15/round3-chang-integrate/`.
**No canonical file was edited in this track.** At delivery,
`git status --porcelain` in the repo root showed no modified tracked
files (only untracked `round3-*` experiment folders); the sole
Round-3-A writes are inside this folder.

## 1. Candidate file

| Item | Value |
|---|---|
| Candidate (this folder) | `integration-candidate/Sub570ChangGeneral.lean` |
| Proposed canonical path | `proofs/analytic/Erdos787Analytic/Sub570ChangGeneral.lean` |
| Proposed module name | `Erdos787Analytic.Sub570ChangGeneral` |
| Source | `experiments/next-2026-12-15/round2-chang-formalize/ChangGeneral.lean` (Round 2 R2-A, Theorem A proved zero-`sorry`) |
| Source SHA-256 (recomputed 2026-12-15) | `60641902FB1B0144834250DAA07E36328180E21D48B8B8A5686CB27004E05B5C` |
| Candidate SHA-256 | `3E47AD7D245D2E839FC12F18C674018CECC0D3D0FE2DEE1662A96245159733A4` |
| Name collisions | none: grep of `proofs/` for `sum_norm_sq_fourierCoeff_measure`, `card_mul_sq_le_two_mul_log_measure`, `exp_weighted_avg_le_avg_exp_general`, `Sub570ChangGeneral` — no matches |

The candidate is a byte copy of the Round 2 file with **header-only**
changes (verified with `fc /N`: exactly two hunks, both in the module
doc comment; no import, statement, or proof text differs):

```diff
-# General-measure Chang bound (Track 1 Theorem A / Track 4 Theorem G)
+# Sub570: general-measure Chang bound (Track 1 Theorem A / Track 4 Theorem G)
+
+Canonical module (proposed integration, Round 3 R3-A):
+`Erdos787Analytic.Sub570ChangGeneral`. This is the Round 2
+`ChangGeneral.lean` proof (`experiments/next-2026-12-15/round2-chang-formalize/`)
+promoted verbatim except for this header: the namespace stays
+`Erdos787Analytic`, as in the frozen `BernsteinChang`/`ChangDissociated`
+core modules it imports, so all theorem names (and Round 2 axiom probes)
+are unchanged. No statement is weakened.
```
```diff
-No frozen file is modified; this file only imports it.
+This file only imports the frozen `BernsteinChang` module.
```

## 2. Namespace decision (checked against repo conventions)

Three conventions coexist in `proofs/analytic/Erdos787Analytic/`:

| Convention | Examples | Namespace vs module `Erdos787Analytic.<File>` |
|---|---|---|
| Root short name | `Sub569Terminal.lean:6` `namespace RootTerminal569`; likewise `RootIter569`, `RootCarrier569`, … (all `Sub569*` files) | unrelated to module path |
| Nested module name | `Sub441GraphInd.lean:19` `namespace Erdos787Analytic.Sub441GraphInd`; `Sub445G2k`, `Sub457Iter` likewise | namespace = module name |
| Plain core namespace | `BernsteinChang.lean:15`, `ChangDissociated.lean:12`, `TuranConflict.lean:73`: `namespace Erdos787Analytic` | namespace is a strict prefix of module name |

The Round 2 source already uses the third convention
(`namespace Erdos787Analytic`, candidate line 31 after the header
insertion), matching the frozen core modules it depends on
(`BernsteinChang.sum_exp_bern_le`, `fourierCoeff`, `DissociatedSet`
are referenced unqualified inside that namespace).

**Decision: preserve `namespace Erdos787Analytic` verbatim** (minimal
adaptation). Consequences:

1. Zero proof/statement edits; the candidate compiles exactly as the
   Round 2 file did (§4).
2. Fully qualified theorem names are unchanged from Round 2, so the
   axiom probes in §3.3 are the exact names already axiom-checked in
   Round 2 (`FORMALIZE.md` §4 there).
3. Downstream users inside `Erdos787Analytic` (or opening it) refer to
   e.g. `sum_norm_sq_fourierCoeff_measure_le_two_mul_log_general`
   unqualified, parallel to the frozen uniform-measure names.

Rejected alternatives (would change every fully qualified name and
force probe/downstream renames for no gain): `RootChangGeneral570`
(Sub569 root style) and `Erdos787Analytic.Sub570ChangGeneral`
(nested-module style). Either is a two-line mechanical rename
(`namespace`/`end` + an `open Erdos787Analytic` if the root style is
chosen) if the integrator prefers it; §3.3 probe names would then
need the same prefix change.

## 3. Registration patch (exact diffs — DO NOT APPLY yet; for the integrator)

### 3.1 Aggregator: `proofs/analytic/Erdos787Analytic.lean`

Insert one import line immediately after the frozen `BernsteinChang`
import (line 37), grouping the new module with the core Chang block
(lines 31–37) it extends:

```diff
 import Erdos787Analytic.ChangEntropyIncrement
 import Erdos787Analytic.BernsteinChang
+import Erdos787Analytic.Sub570ChangGeneral
 import Erdos787Analytic.TuranConflict
```

### 3.2 Module registry: `verify_all.py`, `MATHLIB_LEAN_MODULES`

Insert after the `BernsteinChang` entry (line 473), before
`OneThirteenthCumulative` (line 474):

```diff
     "analytic/Erdos787Analytic/BernsteinChang.lean": "Erdos787Analytic.BernsteinChang",
+    "analytic/Erdos787Analytic/Sub570ChangGeneral.lean": "Erdos787Analytic.Sub570ChangGeneral",
     "analytic/Erdos787Analytic/OneThirteenthCumulative.lean": "Erdos787Analytic.OneThirteenthCumulative",
```

No `lakefile.lean` change is needed: `lean_lib Erdos787Analytic`
(the lakefile's only target) globs the module directory, and the
module name is determined by the file path.

### 3.3 Axiom probes: `verify_all.py`, `LEAN_AXIOM_PROBES`

Insert a new entry after the `BernsteinChang` probe block (ends line
2668), before the `OneThirteenthCumulative` entry (line 2669).
Main theorem + all three corollaries from `ChangGeneral.lean`
(Round 2 `FORMALIZE.md` §4 checked exactly these four names):

```diff
         "Erdos787Analytic.exists_dissociated_span_largeSpectrum_card_le",
     ],
+    "analytic/Erdos787Analytic/Sub570ChangGeneral.lean": [
+        "Erdos787Analytic.sum_norm_sq_fourierCoeff_measure_le_two_mul_log_general",
+        "Erdos787Analytic.card_mul_sq_le_two_mul_log_measure_general",
+        "Erdos787Analytic.sum_norm_sq_fourierCoeff_measure_le_two_mul_log_two_add_general",
+        "Erdos787Analytic.sum_norm_sq_fourierCoeff_measure_zmod_le_two_mul_log_general",
+    ],
     "analytic/Erdos787Analytic/OneThirteenthCumulative.lean": [
```

`verify_all.py`'s Mathlib path (`check_mathlib_lean`, lines
2798–2822) will then `lake build Erdos787Analytic.Sub570ChangGeneral`
and audit a probe file containing `import Erdos787Analytic.Sub570ChangGeneral`
plus `#print axioms` for the four names above — exactly the probe
run reproduced in §4 (modulo the probe being against the candidate
file instead of the built module).

## 4. Compile and axiom evidence (candidate, this track)

Single-file compiles only; no `lake build` was run. Fresh `lean`
processes reusing canonical staged oleans (pinned toolchain
`leanprover/lean4:v4.36.0` from `proofs/analytic/lean-toolchain`),
cwd = canonical `proofs/analytic`:

```
lake env lean C:\Users\skaya\Desktop\math\erdos-787-progress\experiments\next-2026-12-15\round3-chang-integrate\integration-candidate\Sub570ChangGeneral.lean
```
**Exit 0, no errors, no warnings.**

Axiom probe (byte copy of the candidate with the four
`#print axioms` lines appended, at `C:\Temp\opencode\Sub570AxiomCheck.lean`
during the run; the candidate itself contains no `#print` commands),
same invocation: **exit 0**, output:

```
'Erdos787Analytic.sum_norm_sq_fourierCoeff_measure_le_two_mul_log_general' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos787Analytic.card_mul_sq_le_two_mul_log_measure_general' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos787Analytic.sum_norm_sq_fourierCoeff_measure_le_two_mul_log_two_add_general' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos787Analytic.sum_norm_sq_fourierCoeff_measure_zmod_le_two_mul_log_general' depends on axioms: [propext, Classical.choice, Quot.sound]
```

(Line wrapping in the raw output is terminal display only.) Standard
axioms only, per `AGENTS.md`. `sorry`/`admit`/`native_decide` scan of
the candidate: no matches.

## 5. Import-graph impact

- New module imports exactly one canonical module:
  `Erdos787Analytic.BernsteinChang` (unchanged line 1). Transitive
  imports are whatever the frozen Bernstein module already pulls in;
  nothing new is added upstream, and BernsteinChang does not import
  the new module, so there is no cycle.
- After §3.1, the aggregator `Erdos787Analytic` gains the new module
  transitively. No canonical file currently imports the aggregator
  root (`^import Erdos787Analytic$` grep over `proofs/`: no matches),
  so no downstream module is forced to rebuild beyond the aggregator
  itself; modules that want the Chang bound can import
  `Erdos787Analytic.Sub570ChangGeneral` directly.
- Registration order in `verify_all.py` (§3.2, after BernsteinChang)
  is also a valid build order: `lake build` resolves the
  BernsteinChang dependency regardless of registry order.

## 6. Integrator checklist (for the main agent, after review)

1. Copy `integration-candidate/Sub570ChangGeneral.lean` to
   `proofs/analytic/Erdos787Analytic/Sub570ChangGeneral.lean`.
2. Apply the three snippets in §3.1–§3.3 verbatim.
3. `lake build Erdos787Analytic.Sub570ChangGeneral` from
   `proofs/analytic` (single module; not run here), then the
   `#print axioms` probe of §4 against the built module.
4. Optionally run the full `verify_all.py` Lean stage in a fresh
   staged run (not run here, per task scope "no full builds").
5. Register this experiment in `experiments/INDEX.md` per
   `AGENTS.md` (left to the integrator; unspecified write scope here).
