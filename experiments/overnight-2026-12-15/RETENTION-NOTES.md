# Overnight 2026-12-15 — Phase 3 retention: coordinator's analysis

Status: WORK IN PROGRESS (tracks running in parallel subdirectories).
Frozen 1/13 releases untouched. No Lean formalization of unverified ideas.

## The exact quantitative target

Restricted class: actual midpoint layers F_0,...,F_t, N=|F_0|,
A = Cλ³ (λ=log(2N)), n_i/4 ≤ n_{i+1} ≤ n_i/2, a_i ≤ A.
Conjectural retention (R): W(F_t) > N/(8A²) for t = ⌈4 log_2(2A)⌉,
where W(F) = 1/min_p E(p), E(p)=Σ_s (p*p)(s)².

Ceiling (W2, Phase 2 track): if a further cheap step F_t → F_{t+1} exists,
W(F_t) ≤ 4A²·n_{t+1} ≤ 4A²·N/2^{t+1} ≤ N/(8A²) for t as above
(2^{t+1} ≥ 2·(2A)^4 = 32A⁴ → 4A²N/2^{t+1} ≤ N/(8A²)). ∎ (arithmetic checked)

So (R) ⇒ no cheap step from F_t ⇒ restricted chains have
T = O(log A) = O(log log N) steps. Flexible form: W(F_t) ≥ N/A^{C0}
for t = C1 log_2 A with C1 > C0 + 2 suffices by the same ceiling comparison.

## Why (R) is strong: the trivial bound is far below it

W(F) ≥ |F| always (W2 lower bound), and n_t ≈ N·2^{-t}·(1/2..1)^t is only
≥ N/4^t. At t = 4log_2(2A): n_t ≲ N/(2A)^4 = N/(16A⁴), while (R) demands
W(F_t) > N/(8A²) — a factor ≳ 2A² above the trivial |F_t| bound.
Retention therefore asserts the minimizer energy E(p*) stays
≲ A²/N even though |F_t| ≪ N/A²: i.e. *some* distribution on F_t has
additively flat convolution (energy = max over probabilities essentially
concentrated on a structured piece of size ~A²·(something)).

Equivalently: E_min(F_t) < 8A²/N. Since E(p) ≥ max_s (p*p)(s)² ≥ ... and
E(p) ≤ max_s (p*p)(s) (as Σ(p*p)=1), this needs a probability p on F_t with
Σ_s(p*p)(s)² ≲ A²/N, i.e. (p*p) spread over ≳ N/A² sums with near-uniform mass.
Candidate p: uniform on a dense substructure of F_t of size ~N/A²
(e.g. an interval block), OR spread over the whole F_t with flat convolution.

## Backward-recurrence loss accounting (why naive Bohr counting fails)

Phase 4 recurrence (to be verified by that track): n_i(Q) ≤ 2^d A(1+n_{i+1}(Q)).
Iterating t steps: n_0(Q) ≤ Σ_{j≤t} (2^d A)^j · (1 + n_t(Q)) roughly.
Loss factor per step 2^d A; over t ≍ log A steps total (2^d A)^t
= exp(t·(d log 2 + log A)) = A^{Θ(log A)} (superpolynomial in A),
whereas retention slack is only polynomial (A²–A⁶).
**Conclusion (coordinator's computation):** plain box-counting backward
propagation cannot prove (R) for d ≥ 1; any successful argument must use
ψ-weighted propagation where empty/low-ψ boxes are charged to ψ, not to
the counting bound. The loss budget that a successful argument must beat:
effective per-step factor must be ≤ A^{1+o(1)} with o(1)·t·logA = O(log A),
i.e. per-step overhead beyond A must be exp(O(1)) amortized — 2^d with
d = O(1) is acceptable only if t = O(log A) counts once:
(2^d A)^t with t=C1 log_2 A gives A^{C1(1+d/log_2 A)} = A^{C1+o(1)} —
compatible with flexible retention W ≥ N/A^{C0} iff C1 > C0+2 is chosen
*with d fixed absolute* (d=O(1) as N→∞). If d grows (e.g. d ~ log A),
loss explodes. So Phase 4 must deliver: **d = O(1)** spectrum dimension
with explicit constant, or retention is dead by counting alone.

## Attempted proof skeleton (where it breaks)

1. Take p* minimizer on F_t, ψ from W3. Σψ = W(F_t), ψ ≥ 1 on F_t.
2. Want: Σ_{F_0} ψ ≳ N/A^{O(1)} while Σ_{F_0}ψ ≤ (max ratio)·W(F_t)·(backward loss)…
   actually need lower bound on W(F_t) = Σψ ≥ Σ_{F_0} ψ · (something)? ψ is a
   function on all of ℤ (support F_t+F_t−F_t), defined independently of layers.
   Backward step must relate ψ-mass on F_t to n_0 = N via box recurrence:
   for each box Q, n_0(Q) ≤ (2^dA)^t · n_t(Q) + Σ_{j<t}(2^dA)^j.
   Summing with weights ψ_min(Q) := min_{Q} ψ:
   Σ_Q ψ_min(Q)·n_0(Q) ≤ Σ_Q ψ(Q̄)·[stuff]. If ψ ≈ const on boxes,
   LHS ≈ c·N, RHS ≈ (2^dA)^t · Σ_Q ψ_min(Q)n_t(Q) + (2^dA)^t·Σ_Qψ_min(Q).
   Σ_Q ψ_min(Q)n_t(Q) ≤ Σ_{x∈F_t}ψ(x) = W(F_t) (ψ≥1 on F_t, ψ_min≤ψ(x) for x∈Q∩F_t…).
   Error term: (2^dA)^t · Σ_Q ψ_min(Q) over ALL boxes — ψ_min could be ~1
   only on F_t boxes; on empty boxes ψ_min ≥ 0 arbitrary. **Break point:**
   controlling Σ over empty boxes requires ψ small outside F_t neighborhoods
   (Fourier decay) — exactly Phase 4's truncation problem. If ψ decays:
   Σ_{Q: n_t(Q)=0} ψ_min(Q) ≤ Σ_{x∉F_t} ψ(x)·(box width factor)…
   Σ_{all}ψ = W(F_t) is what we're trying to lower-bound — circular unless
   decay gives Σ_{empty} ≪ W. Fourier side: ψ̂ = |p̂|²p̂/E; L¹ of tail bounds
   pointwise smallness off support only via spectrum structure (Chang).
3. Low-D regime (D = Σp²/E(p) = O(1)): spectrum of p concentrated →
   ψ is essentially a Bohr-smooth function, ≈constant on cells of dimension
   d = O(log(1/ρ)) — this is the case Phase 4 must make rigorous with
   constants. High-D regime (Sidon-like p): p spread thin, ψ peaked;
   retention mechanism unclear — Phase 5 constructions live here.

## Counterexample direction (what would refute (R))

Need genuine cheap chain of length t ≍ log A with W(F_t) ≪ N/A².
Since W(F_t) ≥ n_t ≥ N/4^t, need t not too large vs A:
W(F_t) ≈ Θ(n_t) (optimizer on densest structured piece) suffices if
4^t ≫ A²·(const) i.e. t ≫ 2log_2 A — but t_target = 4log_2(2A) gives
n_t ≈ N/A⁴·2^{-O(1)} ≪ N/A² ✓. So ANY chain reaching t_target with
W(F_t) = Θ(n_t) refutes (R). The hybrid family (Phase 5 track) has
W(F_i) ≈ 1.5·(block length) ≈ Θ(n_i) — retention fails for it *if* it
reached t_target; Phase 1's family reaches only h ≈ 0.23·log λ ≪ t_target
≈ 17·ln λ·(1/ln2 scale) — quantitatively short by a constant factor in
log λ (h/t_target → const ≈ (logλ/(4log3)) / (4log_2(2Cλ³)) ≈
0.228/(4·(3/ln2+o(1))) ≈ 0.013). Extending hybrid-like families to
t_target steps while keeping α_i ≤ A is exactly the Phase 5 challenge:
backbone density q must not decay below λ^{-1/2}-scale hitting threshold
(t_i²·p_{i+1} ≳ λ with t_i ≈ λ/p_{i+1} gives p_{i+1} ≳ λ^{-1/2} from
α-side), while block shrinkage 3^{-i} forces i ≤ O(log λ) at that density —
the tension is quantitative, see Phase 1/5 tracks.

## Corrections from Phase 2 (capacity track, 2026-12-15)

- **C2 (W3):** Σψ = W(F) holds over the **ambient group**, not over F
  (Σ_F ψ ≤ W, ratio can → 0). Line 68 skeleton above corrected accordingly;
  Phase 4's formulation (ψ_min restricted to F_0∩Q / finite boxes) is the
  correct one.
- **Loss algebra (lines 49–55 above):** (2^d A)^t at t=C1·log₂A is
  A^{Θ(log A)}, not A^{C1+o(1)} — the skeleton's budget was wrong.
  Plain (2^dA)/step propagation is refuted as a proof method
  (log-loss ≈0.684(lnλ)² already at i=h vs O(lnλ) slack).
  Phase 4's additive ψ-form (W(F_t) ≥ c₀(N − |𝒬_bad|·S_t)₊) is the
  surviving version.
- **Minimizer behaviour:** does NOT concentrate on a dense block
  (equal blocks split 50/50; hybrid literal regime backbone dominates,
  D ≈ (3/2)√λ — intermediate-D, outside Phase 4's low-D*≤D₀ case).
  W tracks |F+F| (ratio ∈ [0.618, 0.990] over 39 calibration cases),
  not |F|.

## Coordinator verdict to be updated as tracks report
(placeholder — filled in morning STATUS)
