# R3-A — Integration plan for general-p Chang + W1 formalization status

Date: 2026-12-15. Track folder:
`experiments/next-2026-12-15/round3-chang-integrate/`.
Inputs read: repo `AGENTS.md`;
`round2-chang-formalize/ChangGeneral.lean` + `FORMALIZE.md` (Theorem A
proved, zero `sorry`, imports `Erdos787Analytic.BernsteinChang`);
`track1-chang/CHANG.md` §5 (proposed statement, realised by Round 2);
`phase2-capacity/CAPACITY.md` §1 (W1 Motzkin–Straus proof);
canonical `Sub569Terminal`/`Sub457Iter`/`Sub445G2k` graph API and
`Sub441GraphInd`, `TuranConflict`, `Sub200Close` (see §3.2).
**No canonical `proofs/` file was modified** (proposal only).

## Verdict summary

| Deliverable | Status |
|---|---|
| `Sub570ChangGeneral` integration candidate | **Complete, Lean-checked exit 0, zero `sorry`, standard axioms.** Header-only adaptation of the Round 2 file; namespace preserved. Registration diffs proposed in `INTEGRATE.md`, not applied. |
| W1 (`W1Formalize.lean`) | **Complete full proof, Lean-checked exit 0, zero warnings, zero `sorry`, standard axioms** — not partial: generic ordered Motzkin–Straus by finite mass transfer (§2), both sum-target and midpoint forms of W1 proved (§3). |
| W2, W3 | Not in scope (task was W1 only); untouched. |

## 1. Integration plan (Chang-General)

Full detail, exact diffs and evidence: `INTEGRATE.md`. Summary:

- **File:** copy `integration-candidate/Sub570ChangGeneral.lean` →
  `proofs/analytic/Erdos787Analytic/Sub570ChangGeneral.lean`
  (module `Erdos787Analytic.Sub570ChangGeneral`). Diff vs the Round 2
  source is two doc-comment hunks only (`fc /N` verified).
- **Namespace:** keep `Erdos787Analytic` (the Round 2 file's namespace
  and the frozen core convention of `BernsteinChang`/
  `ChangDissociated`/`TuranConflict`). The `Sub569*` root-style
  (`RootTerminal569` etc.) and nested-module style
  (`Erdos787Analytic.Sub441GraphInd`) were both considered and
  rejected as unnecessary renames; rationale in `INTEGRATE.md` §2.
- **Registration (3 snippets, `INTEGRATE.md` §3):** aggregator import
  after `BernsteinChang` in `proofs/analytic/Erdos787Analytic.lean:37`;
  `MATHLIB_LEAN_MODULES` entry in `verify_all.py` after line 473;
  `LEAN_AXIOM_PROBES` entry (main theorem + 3 corollaries) after the
  BernsteinChang probe block (line 2668). No `lakefile.lean` change
  (`lean_lib` globs the directory).
- **Import-graph impact:** the new module's only canonical import is
  the frozen `Erdos787Analytic.BernsteinChang`; no cycle, no upstream
  change, no name collisions (grep-verified). No canonical file
  imports the aggregator root, so §3.1 affects only the aggregator
  olean.

Compile evidence (cwd canonical `proofs/analytic`, fresh `lean`
process reusing canonical oleans, single-file, no `lake build`):

```
lake env lean …\round3-chang-integrate\integration-candidate\Sub570ChangGeneral.lean
```
Exit **0**, no errors/warnings. Axiom probe (byte copy +
`#print axioms` ×4, `C:\Temp\opencode\Sub570AxiomCheck.lean`): exit 0,
each of the main theorem and corollaries depends only on
`[propext, Classical.choice, Quot.sound]` (quoted in `INTEGRATE.md` §4).

## 2. W1: setting chosen, and why

CAPACITY.md §1 works over a torsion-free ambient group (`ℝ`, `ℤ`, …)
with the **midpoint** convention: `G(X,Y)` edges distinct `x ≠ x'` iff
`x + x' ∈ 2Y`, conclusion `∑ p² + ∑ y∈Y (p*p)(2y) ≥ 1/A` (its
Correction C1 notes the literal sum-convention variant). The frozen
graph API instead uses the **sum** predicate on subtypes:
`Sub445G2k.Edge442 W Xi Xj x y := (x:G) + (y:G) ∈ W`
(`Sub445G2k.lean:160-161`, variables `{G} [AddCommGroup G] [Fintype G]
[DecidableEq G]`), used in `Sub569Terminal` at `G = ZMod N`.

`W1Formalize.lean` therefore formalizes, for arbitrary
`{G} [AddCommGroup G] [DecidableEq G]` and `X T Y : Finset G`:

- the **sum-target form** (`w1_bound_target`, target `T := W` is
  exactly the `Edge442 T X X` graph): `alphaTarget X T ≤ A ⇒
  ∀ p : ↥X → ℝ` probability, `1/A ≤ ∑ p² + ∑ s∈T, convAt p s`;
- the **midpoint form** (`w1_bound`): `alphaMid X Y ≤ A ⇒
  1/A ≤ ∑ p² + ∑ y∈Y, convAt p (y+y)`, where `alphaMid X Y :=
  alphaTarget X (doubleFinset Y)`, `doubleFinset Y = Y.image (·+·)`.

Key generality point: the midpoint inequality needs **no**
injectivity of `y ↦ y+y`. CAPACITY's equality
`∑ y∈Y (p*p)(2y) = ∑_{s∈2Y} (p*p)(s)` uses torsion-freeness, but the
needed direction is `∑_{s∈2Y} (p*p) s ≤ ∑ y∈Y (p*p)(2y)`, proved here
for nonnegative `p*p` in any abelian group by grouping over fibres
(each fibre over the image is nonempty; multiplicity only increases
the right side). The diagonal `(u,u)` terms in the convolution sums
are dropped as nonnegative, exactly the CAPACITY §1.2 accounting.
So the Lean statement is *stronger* (all abelian groups, incl.
`ZMod N` as in `Sub569Terminal`) than the paper's, with the same
constant `1/A`. The subtype vertex type `↥X` matches `Edge442`'s
`x : ↥Xi` convention; probability `p` is on `↥X` (support in `X` by
construction). `Edge442` itself is not imported: its section variable
`[Fintype G]` would exclude the `ℤ` host cases (e.g. the
`hostMaxOfHost200` special case below), while its predicate is
reproduced definitionally by `adjG`.

`alphaTarget`/`alphaMid` are defined as `Finset.max'` of the cards of
the independent-set family (filter of `X.powerset`), generalizing the
frozen `hostMaxOfHost200` pattern (`Sub200Close.lean:294-315`, the
`T = X ⊆ ℤ` sum-convention special case) to arbitrary `X, T ⊆ G`.
`card_le_alphaTarget`/`card_le_alphaMid` are the analogues of the
frozen `card_le_hostMaxOfHost200`. An identification lemma
`alphaTarget X X = hostMaxOfHost200 X` for `X : Finset ℤ` is **not**
proved (the defining families agree after unfolding `SumFreeWrt`,
but the glue is out of scope and unneeded: nothing here consumes
`hostMaxOfHost200`).

## 3. W1: proof structure vs CAPACITY.md, lemma by lemma

Formalization replaces CAPACITY's compactness maximizer with a
**finite termination** argument: strong induction on `|supp p|`. If
the support is not a clique, an endpoint mass transfer to a
nonadjacent support point does not decrease the quadratic form and
strictly shrinks the support; the induction hypothesis then reaches
a clique-supported `q` with `quad q ≥ quad p`. This is CAPACITY
§1.1's shifting step iterated without analysis (no existence-of-
maximizer appeal), which is also what makes it Lean-tractable.

Generic ordered Motzkin–Straus (`GenericMS` section, `V` an arbitrary
finite type, `c : V → V → ℝ` symmetric, zero-diagonal, `{0,1}`-valued
off-diagonal; `quad c p = ∑∑ c u v * p u * p v` is twice the unordered
edge sum):

| Line | Declaration | Content | Status |
|---|---|---|---|
| 44/49/53/57 | `bil`, `quad`, `lin`, `supp` (defs) | ordered bilinear/quadratic forms, row potential, support finset | proved (defs) |
| 65 | `bil_comm` | symmetry of `bil` | proved |
| 74 | `quad_add_smul` | `quad (p + εe) = quad p + 2ε·bil p e + ε²·quad e` | proved |
| 97 | `lin_indicator_sub` | `lin (δv−δu) a = c a v − c a u` | proved |
| 119 | `bil_indicator_sub` | `bil p (δv−δu) = lin p v − lin p u` | proved |
| 148 | `quad_indicator_sub` | `quad (δv−δu) = 0` when `c u v = 0`, diag `0` (isotropy; the `ε²` term vanishes — CAPACITY's "affine in ε") | proved |
| 164–183 | `shiftMass` + apply lemmas | endpoint transfer `u → v` (all mass) | proved |
| 197/215 | `shiftMass_nonneg`, `sum_shiftMass` | transfer preserves feasibility | proved |
| 224 | `quad_shiftMass` | **exact shifting identity**: `quad (shift u→v) = quad p + 2·p u·(lin p v − lin p u)` | proved |
| 235 | `supp_shiftMass_subset_erase` | support shrinks (no new support point at `v`, since `v ∈ supp p`) | proved |
| 256 | `exists_ne_zero_of_sum_eq_one` | probability has nonempty support | proved |
| 267 | `exists_clique_quad_ge` | **mass-transfer core**: `∃ q` clique-supported probability, `quad p ≤ quad q` (strong induction on support card) | proved |
| 321 | `quad_eq_one_sub_sum_sq_of_clique_support` | clique case identity `quad = 1 − ∑p²` | proved |
| 363 | `quad_le_of_clique_support` | clique bound `quad ≤ 1 − 1/A` via Mathlib `sq_sum_le_card_mul_sum_sq` (`∑_{supp} p² ≥ 1/|supp| ≥ 1/A`) | proved |
| 402 | `motzkin_straus_ordered` | **ordered Motzkin–Straus**: `quad p ≤ 1 − 1/A` for every probability `p` | proved |

Specialization (`W1Spec` section):

| Line | Declaration | Content | Status |
|---|---|---|---|
| 422 | `doubleFinset` | `2Y = Y.image (·+·)` | def |
| 434/449/462 | `targetIndepFamily`, `alphaTarget`, `alphaMid` (+ `card_le_*` at 453/465) | independence numbers, `hostMaxOfHost200` pattern generalized | proved |
| 472 | `sum_doubleFinset_le_sum_comp` | `∑ s∈2Y, F s ≤ ∑ y∈Y, F (y+y)` for `F ≥ 0` (fibre grouping) | proved |
| 502/507 | `adjH`, `adjG` | complementary/sum adjacencies on `↥X` for target `T` | defs |
| 510/521/532/536 | `adjH_symm`, `adjG_symm`, `adjH_diag`, `adjH01` | hypotheses of the generic MS lemma | proved |
| 544 | `card_le_of_adjH_clique` | `adjH`-cliques in `↥X` bound by `alphaTarget` (image under `Subtype.val`) | proved |
| 567/570 | `convAt`, `convAt_nonneg` | ordered convolution `(p*p) s` on `↥X` | proved |
| 583 | `sum_sq_add_quad_adjG_add_quad_adjH` | assembly identity `∑p² + quad(adjG) + quad(adjH) = 1` (diagonal separated) | proved |
| 627 | `quad_adjG_le_sum_conv_target` | `quad(adjG) ≤ ∑ s∈T, (p*p) s` (convolution diagonal dropped, pointwise) | proved |
| 678 | `w1_bound_target` | sum-target W1: `alphaTarget X T ≤ A ⇒ 1/A ≤ ∑p² + ∑_{s∈T}(p*p)s` | proved |
| 693 | `w1_bound` | **midpoint W1 (CAPACITY §1)**: `alphaMid X Y ≤ A ⇒ 1/A ≤ ∑p² + ∑_{y∈Y}(p*p)(y+y)` | proved |
| 704 | `w1_bound_of_alpha_le_real` | real-bound variant `Ar ≥ α`, `1/Ar ≤ …` (via `A := α`, needs `∃x, p x ≠ 0` for `α ≥ 1`) | proved |

Compile evidence for `W1Formalize.lean` (726 lines; cwd canonical
`proofs/analytic`, `import Mathlib` only, fresh `lean` process
reusing canonical/Mathlib oleans, single-file, no `lake build`):

```
lake env lean …\round3-chang-integrate\W1Formalize.lean
```
**Exit 0, no errors, no warnings** (final run; unused-section-variable
warnings removed with `omit … in`, cf. Round 2 practice).
`sorry`/`admit`/`native_decide` scan: no matches.
Axiom probe (byte copy + `#print axioms`, `C:\Temp\opencode\W1AxiomCheck.lean`):
exit 0; each of
`Erdos787Analytic.W1Formalize.motzkin_straus_ordered`,
`.w1_bound_target`, `.w1_bound`, `.w1_bound_of_alpha_le_real`
depends only on `[propext, Classical.choice, Quot.sound]`.

### 3.2 Frozen-tree reuse search (negative result, recorded honestly)

- `grep Motzkin|Straus` over all of `proofs/`: **no matches** — no
  frozen weighted Motzkin–Straus lemma exists to reuse.
- `TuranConflict.lean` uses Mathlib's `SimpleGraph.mul_turanNumber_le`
  (unweighted edge-count Turan bound, lines 56–57, 209 ff.): it bounds
  edge counts, not the weighted sum `∑ p_u p_v`, and deriving the
  weighted bound from it would still need the shifting argument.
  Not used.
- `Sub441GraphInd.lean`: graph *induction* for grid moments
  (`uniformGridRawMoment`, pivot transport), no independence-number
  weighted bound. Not applicable.
- `Sub200Close.hostMaxOfHost200` (`Sub200Close.lean:294-322`): the
  `X = T ⊆ ℤ` special case; its max-of-cards pattern and
  `card_le_hostMaxOfHost200` lemma shape are generalized by
  `alphaTarget`/`card_le_alphaTarget` above (pattern reuse, no import).
- `Sub445G2k.Edge442` (`Sub445G2k.lean:160-161`): predicate reproduced
  definitionally as `adjG` (see §2 for why it is not imported).

## 4. What is NOT proved here (honest scope)

- **W2 and W3** (CAPACITY §§2–3): out of task scope; not formalized.
- The **equality case** of CAPACITY §1.2 under injectivity of doubling
  (torsion-free) is not stated: only the `≥ 1/A` inequality is claimed,
  in greater generality (any abelian group). Tightness examples of
  CAPACITY §1 (constant check) are not formalized.
- No identification of `alphaTarget X X` with the frozen
  `hostMaxOfHost200 X` on `ℤ` (see §2); no Phase-4 assembly, no
  `{-1,0,1}` spanning glue for Chang (Round 2 `FORMALIZE.md` §5 items
  remain open successors).
- `W1Formalize.lean` is a **scratch file in this round3 folder only**
  (`import Mathlib`, namespace `Erdos787Analytic.W1Formalize`), per
  task scope. If the integrator adopts it, a canonical module name
  (next free `SubNNN` number) and the same three registrations as
  `INTEGRATE.md` §3 would be needed; that decision is left to the
  main agent.
- Integration of `Sub570ChangGeneral` itself is **proposed, not
  applied** (`INTEGRATE.md` §6 checklist).

## 5. Blockers encountered (all resolved; none remaining)

1. `convAt` binder inference: `∑ x, if (x : G) + …` elaborated `x : G`
   instead of `x : ↥X`; fixed by annotating `∑ x : ↥X`.
2. `subst` eliminating the variable `v` (replaced by `w`/`y`) made
   later references to `v` unknown identifiers in the indicator
   lemmas; fixed by rewriting with the equation instead of subst.
3. A `simp [h, eq_comm]` indicator-flip proof hit max-recursion in
   one branch; replaced by explicit `ite_eq_left`/`ite_eq_right`.
4. `Finset.sum_subset` named arguments (`s₁/s₂`, not `s/t`) and a
   `∑ x ∈ X.attach` vs `∑ x` atom mismatch after `simp` in the
   assembly identity; fixed by expected-type ascription and
   `simp only [one_pow]`.
5. Unused-section-variable linter warnings (instances included by
   section-variable shape): removed declaration-by-declaration with
   `omit … in`, as in Round 2. Final file: exit 0, zero warnings.

No lemma was left conditional and no goal is isolated: the full W1
proof (both forms) compiled before any fallback to a partial
"core lemma only" deliverable was needed.
