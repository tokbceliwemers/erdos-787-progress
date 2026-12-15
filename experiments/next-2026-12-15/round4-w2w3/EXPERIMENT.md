# Erdős #787 experiment record

- **ID / date / investigator / track:** 2026-12-15-round4-w2w3-01 /
  2026-12-15 / Round 4 track R4-C subagent / Lean formalization of
  capacity lemmas W2 (ceiling) and W3 (variational certificate),
  completing W1–W3 after canonical `Sub571W1`.
- **Exact claim, quantifiers and hypotheses:** Arbitrary
  `[AddCommGroup G] [DecidableEq G]`, finsets `X Y : Finset G`
  (nonempty where stated), probabilities `p : ↥X → ℝ` (`p ≥ 0`,
  `∑p = 1`). W2(a): `(∑p²)² ≤ E(p)`, `∑p² ≤ √E(p)` for all `p ≥ 0`.
  W2(b): if `0 < A`, `alphaMid X Y ≤ A` (W1's midpoint independence
  number), `X` nonempty, and doubling is injective on `Y`
  (`∀ a∈Y, ∀ b∈Y, a+a=b+b → a=b`), then
  `W(X) ≤ A²(1+√|Y|)²`, and `W(X) ≤ 4A²|Y|` if also `Y` nonempty,
  where `W(X) = (inf_p E(p))⁻¹`. W2(c): `|X| ≤ W(X) ≤ |X+X|` for
  `X` nonempty, no further hypotheses. W3: for nonempty `X` a
  minimizer `p` of `E` exists and its
  `ψ = (p*p*p̃)/E(p)` satisfies `ψ ≥ 0` ambiently, `ψ ≥ 1` on `X`,
  `ψ = 1` on `supp p`, `∑_{t∈X+X-X} ψ(t) = W(X)`, `ψ = 0` off
  `X+X-X` (Correction C2 form). Full statement map:
  `FORMALIZE-W2W3.md`.
- **Method and reason for testing:** Transfer CAPACITY.md §2/§3
  paper proofs to Lean against the canonical W1 olean, matching W1
  conventions (subtype mass, `convAt`, midpoint `alphaMid`).
  Finite-sum algebra throughout: quadruple expansion for Identity I
  and the W2(a) subfamily; quartic polynomial expansion along
  perturbation segments plus an explicit small-ε coefficient lemma
  for W3 (no calculus/KKT); compactness only for minimizer
  existence. `W` via `sInf` over the energy set, with attainment
  proved separately.
- **Reproduce:** fresh `lake env lean` processes, cwd
  `C:\Users\skaya\Desktop\math\erdos-787-progress\proofs\analytic`,
  reusing canonical oleans (Mathlib v4.36.0 per `lean-toolchain`;
  `Sub571W1.olean` 1,120,080 bytes). No `lake build`; no canonical
  file modified (git status shows only the new
  `experiments/next-2026-12-15/round4-w2w3/` directory).
  Commands:
  `lake env lean …\round4-w2w3\W2W3Formalize.lean` → exit 0, no
  errors/warnings, **31.5 s** (final timed run, single-file reused
  oleans); `lake env lean …\round4-w2w3\AxiomCheck.lean` → exit 0.
  `sorry`/`admit`/`native_decide` rg scan: no matches. No
  full-context `nlinarith` used (only `linarith` with explicit
  hypotheses).
- **Verdict:** **Lean checked** — W2(a), W2(b) (conditional on the
  explicit doubling-injectivity hypothesis on `Y`, which is
  necessary and matches CAPACITY's torsion-free setting), W2(c),
  and W3 (perturbation certificate, §3.1–3.2 of CAPACITY) are all
  proved with the exact constants of CAPACITY.md. Not formalized:
  the §3.3 dual-sufficiency `c⁴` corollary, §3.4 Sidon values, and
  §2.3 invariance consequences (out of task scope, not claimed).
- **Evidence:** `W2W3Formalize.lean` (1264 lines, SHA-256
  `2F844D6AF58AE24D3FB706A034D3C6745B0D2A82D3B530009950B33AB1054FEC`);
  `AxiomCheck.lean` (byte copy + 16 `#print axioms`, SHA-256
  `2D0240B87D805AD9F30CFB074D9CC7D0C040C972FD6E8669A3725FAD41C5A26B`):
  all 16 probed theorems (listed in `FORMALIZE-W2W3.md` §5) depend
  only on `[propext, Classical.choice, Quot.sound]`. Independent
  check: the axiom probe is a fresh compile of the full file, not a
  reuse of the main run's olean (single-file runs produce no olean).
  Assumptions: imported `Sub571W1` olean as built in the canonical
  tree (its own axiom status is the canonical tree's, verified in
  round 3); downstream integration must re-verify after copying
  (see `FORMALIZE-W2W3.md` §6).
- **What failed, and why:** No lemma was left unproved. Notable
  dead ends resolved during development: (i) `Finset.sum_eq_single`
  does not unify when the target value needs an `ite` reduction —
  fixed by proving the single-value equality as a `have` and
  rewriting; (ii) `continuous_finset_sum` does not exist under that
  name in this Mathlib — replaced by a local induction helper
  `continuous_finset_sum_local`; (iii) `simp`/`ring` cannot move a
  scalar constant across a `Finset.sum` atom — fixed with explicit
  `Finset.mul_sum`/`Finset.sum_mul` rewrites; (iv) the
  doubling-injectivity hypothesis for W2(b) was identified as
  necessary (counterexample `ZMod 2`, `Y={0,1}`, `X={0}` in
  `FORMALIZE-W2W3.md` §3) rather than being hidden.
- **Retention:** Unique evidence is `W2W3Formalize.lean` in this
  folder (candidate for canonical `Sub572W2W3`). `AxiomCheck.lean`
  is a deterministic generated copy (regenerate by copying the main
  file and appending the 16 `#print axioms` lines listed in
  `FORMALIZE-W2W3.md` §5). `.lake` build outputs untouched. This
  note does not replace the Lean files.
- **Next experiment or stopping reason:** Integration by the main
  agent per `FORMALIZE-W2W3.md` §6 (copy as `Sub572W2W3`, three
  registration snippets, re-verify single-file + axioms in-tree).
  Optional successors, not started: CAPACITY §3.3 dual sufficiency
  (`E(q) ≥ c⁴E(p)`), which would let the certificate bound `W`
  from approximate minimizers.
