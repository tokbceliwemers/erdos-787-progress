# Round 3 Track R3-C — Collective pivot lemma with weakened Z-target

Date: 2026-12-15. Folder: `experiments/next-2026-12-15/round3-pivot/`.
Scripts: `scripts/families.py`, `scripts/sym_terms.py`; log `results/run_log.txt`.

**Status labels.** [Lean-checked] = statement read verbatim in canonical tree
`erdos-787-progress/proofs/analytic/Erdos787Analytic/` (no build run).
[Paper proof] = complete argument in this note. [Numerical] = `results/run_log.txt`.
[Conditional] = stands only under a named missing lemma (Lemma M, §4.4).
No Lean was built or modified; frozen releases untouched.

**Sources read.** Canonical `AGENTS.md`; `round2-threshold/THRESHOLD.md` in full;
frozen Lean `Sub435Gram435.lean` (full), `Sub441GraphInd.lean` (defs §159–219,
`pivot_term_abs_le438` 770–839, `two_sided438` 855–1060), `Sub457Iter.lean`
(`terminal_Z455` 380–424, `Z438_eq_Zval455` 322–345), `Sub440Config.lean`
(`Z438/gammaProd438/Dom438` 27–62, `expect_edges438` 292–322,
`config438_of_count` 337–438), `Sub569Terminal.lean` (full, 95 lines),
`Sub569Step.lean` (`hcarrier` 466–498, `mmin/hsize_term` 507–566,
`hγprod_lb/hdom_term` 591–670), `GraphCount.lean` (`uniformGridRawMoment`
572–578, `uniformRowGram(Moment)` 765–774).

---

## 0. Verdict

**Blocked at the exact step Lemma M (§4.4); E=13 is intrinsic to the frozen
*termwise* argument, but no collective barrier was found.** The weakened-Z
target `Z ≥ exp(-O(k²/d + k))` with `d=k^a`, `a>0`, is consistent with every
extremal family we could construct (spike §5.1 saturates `Λ=Θ(k²/d)` exactly;
collision §5.2 gives only `Λ=Θ(min(k,k³/d²))`; rank-1 families §5.3 either fail
G2k for `a<2` or have actual terms `O(δ²)`, not `O(δ)`). Two new proved
ingredients are isolated below: grid-norm monotonicity giving
`τ²=E[(F-1)²]≤2^{1/k}-1=O(1/k)` from G2k alone (§4.1, [Paper proof]) and the
uniform product lemma (§4.3, [Paper proof]). The proof breaks precisely at
transferring the product lemma from uniform product measure to the tilted
measure `μ_A` (pinned/marginal Lemma M): the pointwise version is **false**
(spike-row counterexample §4.4, [Paper proof]), and the averaged version is
equivalent in difficulty to PIVOT′ itself. Conditional on Lemma M, any
`a>0` works, and even `a=0` with `d₀≥2` constant, giving `E=2a+9→9` (the G2k
fresh-rank floor). Unconditionally, no `a<2` is proved here.

---

## 1. Exact frozen pivot ledger [Lean-checked]

Notation: `Fij i j : X i → X j → ℝ`, `0≤Fij≤B` for `i<j`,
`Zval438 Fij I = E_w ∏_{i<j∈I} Fij` (`Sub441GraphInd.lean:164–170`),
`U_{r,s}(K)=uniformGridRawMoment r s K` (`GraphCount.lean:572–578`:
expectation of `∏_{a<r,b<s}K(x_a,y_b)`), row Gram
`G_K(x,x')=E_yK(x,y)K(x',y)`, `U_{2,p}(K)=E_{x,x'}G_K(x,x')^p`
(`GraphCount.lean:765–774`).

### 1.1 `gram_shortcut` — where `12/√d` comes from (not Frobenius/trace)

`Sub435Gram435.lean:61–66`: for even `p>0`, `d>0`, `F≥0`,
`∀x E_yF(x,y)≥1-1/d`, `U_{2,d(p+1)}(F)≤2^{p+1}` ⟹
`U_{2,p}(F-1)≤(144/d)^p`.

Proof structure (`:16–112`, [Lean-checked]): scalar lemma (`:16–40`)
`t≤2+d(w-1) ⟹ t^p+t^{p+1}≤3^{p+1}(1+w^{d(p+1)})` for even `p`, `w≥0`,
proved by Bernoulli `1+d(w-1)≤w^d` (`one_add_mul_le_pow`, `:20`) giving
`|t|≤2+w^d`, then `(2+w^d)^{p+1}≤3^{p+1}(1+w^{d(p+1)})` by casing `w^d≤1`
vs `≥1`. Applied pointwise to Gram entries `t=G_{F-1}(x,x')`,
`w=G_F(x,x')` using `gram_id` (`:43–52`:
`G_{F-1}=G_F-r_x-r_{x'}+1`) and Row `r_x,r_{x'}≥1-1/d` to get
`t≤2+d(w-1)` (`:69–86`). Averaging over `(x,x')` and using
`U_{2,d(p+1)}(F)=U^{Gram}_{d(p+1)}(F)` (`raw_eq :54–57`):
`d^pU_p(J)+d^{p+1}U_{p+1}(J)≤3^{p+1}(1+U_{d(p+1)}(F))` (`:87–96`).
Dropping the nonnegative second term (`:97–99`) and
`3^{p+1}(1+2^{p+1})≤3^{p+1}·4^{p+1}=12^{2p}` (`:102–110`) gives
`d^pU_p(J)≤144^p`. **The constant 12 is `3·4` from the scalar bound and
`1+2^{p+1}≤4^{p+1}/3^{p+1}`; no trace/Frobenius argument is used.**
Sharp form (THRESHOLD §2.2): `3^{p+1}(1+2^{p+1})≲12·6^p`, so
`C≤√(6/d)·12^{1/(2p)}`.

`gram_k` (`:116–128`): `d=9216k²` gives `(144/d)^p=(1/(8k))^{2p}`, i.e.
centred norm `C:=U_{2,p}(F-1)^{1/(2p)}≤1/(8k)`.

### 1.2 `weighted_pivot` / `one_pivot` / `tilt`

`one_pivot` (`Sub435Gram435.lean:172–218`): `m≤k`, `K_i≥0`,
`U_{2,p}(J)≤C^{2p}`, `U_{2k,kp}(K_i)≤G^{2k·kp}` ⟹
`E_z[(E_x(term Z J K x z)^p)^k]≤(C·G^m)^{kp}`, where
`term=E_y[J(x,y)∏_iK_i(z_i,y)]`. Proof: factorisation identity
(`:183–197`, via `conditionedPair_mixed_moment_factorized`) writes LHS as
`E[a·∏b_i]` with `‖a‖₂²≤(C^{kp})²` (centred block moment `=U_{2,p}(J)^k`)
and `‖b_i‖_{2k}^{2k}≤(G^{kp})^{2k}` (shared-factor moment `=U_{2k,kp}(K_i)`),
then `power_holder` (`:132–164`: Hölder `1/2+m/(2k)≤1`).

`tilt` (`:250–322`): weights `q₀≤A`, `q₁≤B`, `Eq₀≤R`, normalisation
`E[q₀E_xq₁]=1`, cost `B^kR^{k-1}A≤2^{kp}`, mixed moment `≤H^{kp}` ⟹
`|E[q₀E_x(q₁T)]|≤2H`. Proof: weighted Jensen twice (`mass_pow :223–246`),
cost `2^{kp}` root gives factor `2^{1/2}·…≤2` (`:313–322`).

`weighted_pivot` (`:326–360`): hypotheses exactly:
`0<k`, `m≤k`, `0<p` even, `1≤G`, `G^k≤2`, `1≤L`, `L³≤2^p`, `F,K≥0`,
`hrow` at `d=9216k²`, `hraw:U_{2,9216k²(p+1)}(F)≤2^{p+1}`,
`hgrid:U_{2k,kp}(K_i)≤G^{(2k)(kp)}`, `q₀≤L^k`, `q₁≤L`, `Eq₀≤L`,
`E[q₀E_xq₁]=1`. Conclusion:
`|E_z[q₀E_x(q₁·term(F-1))]≤1/(2k)|`. Proof: `gram_k` gives `C=1/(8k)`,
`one_pivot` gives `H=C·G^m`, `tilt` cost from `L^{3k}≤2^{kp}` (`:343–351`),
final `2·(1/(8k))·2=1/(2k)` (`:356–360`, using crude `G^m≤G^k≤2`;
in `pivot_term_abs_le438` the sharper `G=2^{1/(2k)}`, `G^m≤√2` is used).

### 1.3 `two_sided438` usage of Z

`pivot_term_abs_le438` (`Sub441GraphInd.lean:772–835`): relative term
`|E[(pairProd_A/M)·(prefix)·(F_{lj₀}-1)]|≤1/(2k)` under
`M=Z_A`, `2^{-|A|}≤M`, `2^{-|A∖l|}≤Z_{A∖l}≤2^{|A∖l|}`, with
`G=2^{1/(2k)}`, `L=(4B)^k`, `hpL:((4B)^k)³≤2^p`.

`two_sided438` (`:865–881`): Row/C2/G2k at `d=9216k²` ⟹
`∀I, 2^{-|I|}≤Z_I≤2^{|I|}`. Induction (`:882–1055`): add max vertex `j₀`,
telescope `∏_{l∈A}F_{lj₀}-1=Σ_l(prefix)(F_{lj₀}-1)` (`:949–962`),
each term `≤Z_A/(2k)` (`:971–1016`), sum `≤Z_A/2` since `|A|≤k`
(`hdiff :1017–1042`), hence `Z_I∈[Z_A/2,3Z_A/2]` and induction closes
(`:1043–1054`). **Z enters only through this relative `1/2` slack per
insertion; the `2^{-|I|}` lower bound is the product of `k` halvings.**

`terminal_Z455` (`Sub457Iter.lean:390–417`): tests for `kernel455` ⟹
`2^{-k}≤Z438 X' W γ`, via `two_sided438` at `I=univ` and bridge
`Z438_eq_Zval455` (`:322–345`).

### 1.4 Terminal / collision interface

`Z438` (`Sub440Config.lean:43–45`): `E[∏_{p:CollisionPair}kernel438]`,
`gammaProd438 γ=∏_pγ_{p.j}` (`:33–34`),
`Dom438` (`:51–53`): `|CollisionPair|/m < 2^{-k}·gammaProd`.
`expect_edges438` (`:295–322`): `P(all edges)=gammaProd·Z438`.
`config438_of_count` (`:344–438`): hypotheses `2^{-k}≤Z438` (`hZ:350`)
and `Dom438` (`hDom:351`) ⟹ injective tuple. Proof uses only:
`E[indAll]=gammaProd·Z≥2^{-k}gammaProd` (`:363–378`),
`E[indBad]≤|pairs|/m` (`:379–382`, `collision438`), strict
`E[indBad]<E[indAll]` from `hDom` (`:390–396`). **Any weakened pair
`(Z≥z₀, |pairs|/m < z₀·gammaProd)` works verbatim.**

`terminal569` (`Sub569Terminal.lean:36–80`): `hdom` (`:45–46`) is exactly
`Dom438` with `2^{-k}`; `hz:2^{-k}≤Z438` from `terminal_Z455` (`:64–70`);
`config438_of_count` applied at `:78–79`.

---

## 2. PIVOT′ statement (target, unproved)

Replace `d=9216k²` by a general integer `d≥2`, keep `B,p` with
`1≤B`, `2≤p` even, `((4B)^k)³≤2^p`. Tests per edge `i<j`
(Row_d, C2_d, G2k_dfree):
```
Row_d : ∀x, E_y F_ij(x,y) ≥ 1-1/d
C2_d  : U_{2,d(p+1)}(F_ij) ≤ 2^{p+1}
G2k   : U_{2k,kp}(F_ij) ≤ 2^{kp}          (unchanged, d-free)
0≤F_ij≤B
```
**PIVOT′ (lower bound only).** There is an absolute `C₀` (any `C₀≥1` will
do for §3) such that for all finite nonempty `X_i` and all such `Fij`,
for all `I⊆[k]`:
```
Z_I ≥ exp(-Λ_|I|),   Λ_m := C₀·(m²/d).
```
Equivalently per insertion `Z_{A∪j}/Z_A ≥ exp(-C₀·(2|A|+1)/d)` on average.
For `d=k^a`: `log(1/Z_[k])≤C₀k^{2-a}`. The `+k` term from the collision
family (§5.2) is absorbed since `k²/d≥k` iff `d≤k`; for `d>k` the stated
`k²/d` bound is *stronger* than the collision lower bound `k³/d²<k²/d`,
so no `+k` is needed in the target. [Conditional: §4.4]

Remarks. (i) Upper bound `Z_I≤exp(O(m²/d))` is *not* claimed and not needed
downstream (§1.4 uses only lower Z). (ii) `d=1` is excluded: PIVOT′ is
**false** at `d=1` (spike counterexample §5.1 with
`log(1/Z)≈Θ(k³L²)`). (iii) G2k is d-free, so PIVOT′ at `d=k^a` keeps the
569 G2k fresh charge `k⁸` and radius `k¹` unchanged; THRESHOLD arithmetic
`E=2a+9` (steps `k^a`, fresh `max(3a+2,8)=8`, radius `k^{a+1}`) is taken as
given. (iv) The frozen proof is the case `a=2` with the stronger conclusion
`Z≥2^{-k}` (i.e. `Λ=k·log2`, which is `≪k²/d=k²/9216k²`… consistent).

---

## 3. Downstream tolerance computation [Paper proof from Lean-checked]

569 parameters at the terminal step (`Sub569Step.lean`):
`mmin=⌈exp(4k²L)⌉` (`:507`), `Lterm=e^L` (`:501`),
`∀j γ_j≥exp(-2L)` (`hγlb:593–607`) hence
`gammaProd≥exp(-2Lk²)` (`hγprod_lb:591–620`, using
`|CollisionPair|≤k²:584–590`),
`hdom_term` (`:621–670`) proves
`|pairs|/mmin < 2^{-k}·gammaProd` via
`|pairs|/mmin ≤ k²exp(-4k²L)` (`:628–632`),
`2^{-k}gammaProd ≥ exp(-2Lk²)2^{-k}` (`:633–636`), and
`k²2^k≤exp(3k)<exp(2Lk²)` (`:640–669`), i.e. margin `exp(2Lk²-3k)`.

`terminal569` needs (weakened form, §1.4):
```
|pairs|/m  <  z₀ · gammaProd,   z₀ ≤ Z (PIVOT′ lower bound).
```
With `m=mmin` unchanged, `|pairs|≤k²`, `mmin≥exp(4k²L)`,
`gammaProd≥exp(-2Lk²)`, suffices
```
z₀ > k²·exp(-4k²L)/exp(-2Lk²) = exp(-2Lk²+2log k),
i.e.  Λ_k < 2Lk²-2log k.   (★)
```
PIVOT′ gives `Λ_k=C₀k²/d≤C₀k²` (for `d≥1`). With `k≥9216`
(`Sub569Step` `hk` via `hk1:502` and `hK9216:544`) and
`L=4000H`, `H=1+log(2k)≥11` (`Sub569Num:27–29`, THRESHOLD §1), so
`L≥4·10⁴` and `2Lk²-2logk ≥ 8·10⁴k²-… ≫ C₀k²` for any fixed `C₀≤10⁴`.
**No increase of `mmin` is needed.** Even if `Λ` were as large as
`k²L`, (★) holds with margin `Lk²`.

Carrier slack check (if one wanted to raise `mmin`): carriers satisfy
`|Bf i|≥exp(6k²L)` (`hcarrier:466–498`), and
`hsize_term` (`:517–566`) shows kept parts `|Y|≥mmin` via
`(dens/4)exp(6k²L)≥2exp(4k²L)`, i.e. `dens·exp(2k²L)≥8` (`:543–552`,
using `dens≥exp(-L)`). Raising `mmin` to `exp(4k²L+Λ')` needs
`dens·exp(2k²L-Λ')≥8`; with `dens≥e^{-L}` this holds for
`Λ'≤(2k²-1)L-3 ≤ k²L` (say). So the `exp(6k²L)` carrier budget tolerates
an `mmin` increase by `exp(Λ')` for `Λ'≲k²L` as well — double slack.
PIVOT′ needs neither: `mmin`, `Lterm`, `p569`, `hpow569` all unchanged.

Surgery downstream is therefore: replace `2^{-k}` by `exp(-Λ_k)` in
`Dom438` (`Sub440Config:51`), `hZ` (`:350`), `hdom` (`Sub569Terminal:45`),
`hz` (`:64`), and `hdom_term` discharge (`Sub569Step:621`) — the proof of
`config438_of_count` (`Sub440:375–395`) is verbatim. Trim (`trim569`,
`Sub569Trim:13–24`) is valid for every `d>0` (THRESHOLD §2.1): Bad fraction
`1/(10000dk)` *improves* as `d` decreases. **The sole blocker for `a<2` is
the pivot (§1.1–1.3), as THRESHOLD §2.4 states.**

---

## 4. Proof attempt for PIVOT′

Write `J_ij=F_ij-1`, `ρ_ij(x)=E_yJ_ij(x,y)` (row-mean deviation,
`ρ≥-1/d`), `γ_ij(y)=E_xJ_ij(x,y)`, `τ_ij²=E_{x,y}J_ij²`,
singular values `σ_1≥σ_2≥…` of `J_ij` as operator `L²_x→L²_y`
(`Σσ_t²=τ²`, `Σσ_t⁴=E_{x,x'}G_J(x,x')²=:‖G_J‖₂²`, `σ₁≤τ`).

### 4.1 Grid monotonicity and `τ²=O(1/k)` from G2k alone [Paper proof]

**Lemma (monotonicity).** For `K≥0`, `‖K‖_{r,s}:=U_{r,s}(K)^{1/(rs)}` is
nondecreasing in each argument. *Proof.* `U_{r,s}=E_{x^r}[h(x^r)^s]` with
`h(x^r)=E_y∏_{a<r}K(x_a,y)` (factorise over `y_b`). Lyapunov on the
probability space of `x^r` gives `(Eh^s)^{1/s}` nondecreasing in `s`;
symmetrically via `y^s`. ∎

Consequences under G2k (`U_{2k,kp}≤2^{kp}`, i.e. `‖F‖_{2k,kp}≤2^{1/(2k)}`):
`E_{x,y}F^{2k}=U_{1,2k}≤2` (monotonicity `1≤2k`, `2k≤kp` for `p≥2`),
hence by Lyapunov `E F²≤(EF^{2k})^{1/k}≤2^{1/k}` and
```
τ² = EF²-2EF+1 ≤ 2^{1/k}-1,   E_xρ(x)²≤τ²,  E_yγ(y)²≤τ²,  σ₁²≤τ².
```
More precisely `Eρ²≤τ²` by Jensen (`ρ(x)=E_yJ(x,y)`), similarly `γ`.
Numerically `2^{1/k}-1≤(2ln2)/k` for `k≥1`. **This bound is d-free and
`|X|`-free.** It already improves the frozen `C≤12/√d` route for the
*Frobenius* norm when `d≪k²`, but gives only `σ₁=O(k^{-1/2})`, not
`O(1/k)` — see §4.2. [Paper proof; monotonicity is the representation
`U_{r,s}=E h^s`, cf. `uniformGridRawMoment_eq_source_block`
`GraphCount:647–664`.]

### 4.2 Centred `Σσ⁴` bound; the centering gap

In the exactly centred case `ρ=γ=0` (`J₀` row/col centred,
`Gram_F=1+G_{J₀}`): `E_{x,x'}G_{J₀}^m=Σ_{t_1..t_m}∏σ_{t_i}²
(E_x∏u_{t_i})²≥0` for all `m` (Mercer/second-moment factorisation), so
`U_{2,2k}(F)=E[(1+G)^{2k}]≥1+C(2k,2)Σσ_t⁴`. Monotonicity
`‖F‖_{2,2k}≤‖F‖_{2k,kp}≤2^{1/(2k)}` gives `U_{2,2k}≤4`, hence
`Σσ⁴≤3/C(2k,2)≤3/(2k²-k)`, `σ₁≤(3/(2k²))^{1/4}=O(k^{-1/2})`.
[Paper proof, centred case only.]

With general `ρ,γ≠0`: write `F(x,y)=1+ρ(x)+γ(y)+J₀(x,y)` (orthogonal in
`L²(dxdy)`), `Gram_F(x,x')=(1+ρ_x)(1+ρ_{x'})+‖γ‖²+h(x)+h(x')+G_{J₀}(x,x')`
with `h(x)=⟨J₀(x,·),γ⟩_y`. L² triangle gives only
`‖G_{J₀}‖₂≤‖Gram_F-1‖₂+O(‖ρ‖₂+‖γ‖₂+‖h‖₂)=O(√(1/k+1/d))`, i.e.
`Σσ⁴=O(1/k+1/d)` — a factor `k` weaker than the centred `O(1/k²)`.
L^{2k} triangle is worse: `‖ρ‖_{2k}` can be `Θ(1)` (spike row
`r=B` on a set of measure `2/B^{2k}` has `Er^{2k}≤2` but
`‖ρ‖_{2k}≈1`; such rows are however rare, and the algebraic cancellation
`Gram_F(x₀,x₀)=B²=(1+ρ_{x₀})²+G_{J₀}(x₀,x₀)+…` with `G_{J₀}(x₀,x₀)≈0`
is lost by any triangle inequality). **Exact gap:** bound
`‖Gram_{F₀}‖_{2k}≤1+o(1)` for `F₀=1+J₀` from `‖Gram_F‖_{2k}≤1+o(1)`
without losing the cancellation above. This is the first precise
obstruction; §5.1 shows it is genuinely sharp (spike rows saturate it).

### 4.3 Uniform product lemma [Paper proof]

**Lemma (uniform product).** Let `C_1..C_m≥0` on a probability space,
`EC_i≥1-δ`, `E(C_i-1)²≤σ²`, `EC_i^{2k}≤2` (so
`Prob(C_i<1/2)≤q≤(ln2)/k·(1+o(1))` by Jensen on `C·1_{C≥1/2}` as in the
analysis below; in fact `Prob(C<1/2)≤2σ` by Chebyshev suffices when
`mσ²≤1/8`). If `m≤k` and `mσ²≤1/8`, `mδ≤1/8`, then
`E∏C_i ≥ exp(-O(mδ+mσ²))` with absolute constant.

*Proof sketch (complete modulo the stated Prob bound).* Truncate
`φ(c)=max(log c,-log2)`. For `c≥1/2`, `log c≥(c-1)-2(c-1)²`
(Taylor, `ξ∈[1/2,1]` resp. `[1,c]`); for `c<1/2`, `φ(c)=-log2≥
(c-1)-2(c-1)²-2·1_{c<1/2}` check. Let `Good={∀i C_i≥1/2}`,
`P(Good)≥1-mq≥1/2`. On Good, `∏C_i=exp(ΣlogC_i)`;
`E[∏C_i]≥P(Good)·exp(E[ΣlogC_i|Good])` (Jensen conditional).
`E[(C_i-1)1_{Good}]≥-δ-E[|C_i-1|1_{C_i<1/2}]≥-δ-2σ²` (Cauchy–Schwarz
with Chebyshev `Prob≤4σ²`), `E[(C_i-1)²1_{Good}]≤σ²`. Hence
`E[ΣlogC_i·1_{Good}]≥-m(δ+4σ²)`, divide by `P(Good)≥1/2`, absorb
`P(Good)≥exp(-2mq)` into exponent. ∎

Applied with `C_i(y)=F_{ij}(w_i,y)` for fixed `w` (uniform `y`):
`EC_i=rowmean≥1-1/d` (`δ=1/d`), `Var≤E_yF(w_i,y)²≤max_x Gram_F(x,x)`
(pointwise row norm — **not** controlled by §4.1, which controls only
averages). Under the *extra pointwise hypothesis*
`∀x E_yF(x,y)²≤1+K/d` and `∀x E_yF(x,y)^{2k}≤2`, the lemma gives pinned
ratio `H(w):=E_y∏_{i∈A}F_{ij}(w_i,y)≥exp(-O(m/d+mσ²))` with
`σ²=O(1/d)`, i.e. `≥exp(-O(k/d))` for `a>1` (`mσ²=k/d<1`), and
`Z_I≥Z_A·exp(-O(k/d))`, telescoping to PIVOT′ with `Λ=O(k²/d)`.
**The extra pointwise hypothesis is false in general** (§4.4).

### 4.4 Lemma M — the exact blocked step

What is needed is the averaged version over `w∼μ_A`
(`μ_A`=tilted by internal edges, §1.3):
```
Lemma M (missing).  E_{w∼μ_A}E_yF_ij(w_i,y)^{2k} ≤ O(1),
  ‖d_i^{(A)}‖_{L²(unif)} ≤ O(1)   for all A,i,
where d_i is the μ_A-marginal density at coordinate i.
```
Given Lemma M, §4.3 applied on the joint space `(w,Y)` with
`C_i=F_ij(w_i,Y)` (`EC_i≥1-1/d` pointwise in `w_i` by Row,
`Var_joint(C_i)≤E_{μ_A}g_i+Var_{μ_A}(r_i)=O(1/k+1/d)` by Lemma M +
§4.1) gives per-insertion ratio `≥exp(-O(m/d+1))`, hence PIVOT′ with
`Λ=O(k²/d+k)` — and `O(k²/d)` for `d≤k`, `O(k)`-absorbed otherwise.
[Conditional on Lemma M.]

**Pointwise Lemma M is false.** Spike-row counterexample: §5.1 family
with `logM≳pL·max(d,k)`: row `x₀` has `E_yF^{2k}=B^{2k}` (not `O(1)`),
`‖ρ‖_{2k}≈1`, and pinned `H(w)=0` is possible for `w` containing bad
rows with covering zero-sets (partition `Y` into `E_i`, `F_i(w_i,·)=0`
on `E_i` for bad `w_i`, `=1/(1-q)` else: `EC_i=1`, `Var=q/(1-q)`,
`E∏C_i=0` when `mq≥1`). The averaged Lemma M asserts such bad `w`
have `μ_A`-mass `O(1)`-controlled; §5.1 shows internal G2k forces
`logM≳kpL` precisely to suppress this, but a proof must bound
`E_{μ_A}g_i` via internal-edge grid moments without circularity
(`μ_A` density involves `Z_A`, whose upper bound is part of the
induction). **This is the exact step where the proof attempt fails.**
No counterexample to averaged Lemma M was found (§5 families all
satisfy it with `‖d_i‖₂=O(1)`), so the failure is a proof gap, not a
refutation of PIVOT′.

---

## 5. Saturation / extremal families

All families below are per-edge test-satisfying (with stated parameter
ranges); `Λ=log(1/Z_[k])` for the minimising sign/choice. Numerics:
`results/run_log.txt` [Numerical].

### 5.1 Spike family — saturates `Λ=Θ(k²/d)`; refutes `d=1` [Paper proof]

`X_i=[M]` all `i`, `f_i(x)=B` if `x=x₀`, else `c:=1-1/d` (`d≥2`; `c=0` if `d=1`),
`F_ij(x,y)=f_i(x)` (independent of `y`).
Row: `=f_i(x)≥1-1/d` ✓. `U_{2,s}=(E_xf^s)²`: with `logM≥sL`
(`s=d(p+1)`, `B=e^L`) get `E_xf^s≤2`, `U≤4≤2^{p+1}` (`p≥2`) ✓ C2_d.
`U_{2k,kp}=(E_xf^{kp})^{2k}`: with `logM≥kpL` get `E_xf^{kp}≤2`,
`U≤2^{2k}≤2^{kp}` (`p≥2`) ✓ G2k. Take `logM=max(sL,kpL)=pL·max(d,k)+dL`.
`Z` factorises (depends only on left endpoint):
`Z=∏_{e=0}^{k-1}(B^e+(M-1)c^e)/M`.
For `d≥2`: `B^e/M≤exp(kL-logM)≪c^e≥exp(-2k/d)`, so
`logZ=(k(k-1)/2)log(1-1/d)+o(1)`, i.e.
```
Λ = (k²/2d)(1+o(1))   (large d),   Λ≥k(k-1)/(2d)-o(1) in general.
```
**PIVOT′ exponent `k²/d` is sharp.** For `d=1` (`c=0`):
`logZ=Lk²/2-k·logM≈-Θ(k³L²)` (using `logM≈kpL≈k²L²`), violating any
`Λ=O(k²)` — hence `d≥2` in PIVOT′ is necessary. Marginals:
`d_i(x₀)=B^{m-1}/(M c^{m-1})≪1`, `‖d_i‖₂≈1`: averaged Lemma M holds,
pointwise fails (`E_yF(x₀,y)^{2k}=B^{2k}`).

### 5.2 Collision/label family — `Λ=Θ(k³/M²)` [Paper proof + Numerical]

`X_i=[M]`, `F=0` if `x=y`, else `b=M/(M-1)` (all edges).
Row mean `=1` ✓. `Gram_F`: diag `b`, off-diag `M(M-2)/(M-1)²`;
`U_{2,s}=(1/M)b^s+(1-1/M)Go^s≈exp(s/M)/M` ⟹ C2_d needs
`M≳d/ln2` (`s=d(p+1)`). `U_{2k,kp}`: collapsed rows (all rows equal,
cols avoid) give `logU≈(2k-1)kp/M-(2k-1)logM` ⟹ G2k needs
`M≳2k/ln2≈2.88k` (numerically verified threshold, §5 of script).
`Z=P(distinct)b^{C(k,2)}=exp(-k³/(6M²)+O(k²/M²+k⁴/M³))`
(`M≥k`; `Z=0` if `M<k`, excluded by G2k). At minimal allowed
`M*≈max(1.44d,2.88k)`: `Λ≈Θ(k³/M*²)=Θ(min(k,k³/d²))`.
For `a>0`: `min(k,k³/d²)≤k²/d` (check: `k≤k²/d` iff `d≤k`;
`k³/d²≤k²/d` iff `k≤d`), so collision never beats the spike bound
`k²/d`, and `Λ_collision≤k≤2Lk²` always within tolerance (★).
Multi-coordinate version (`[M]^R`, forbid any equal coordinate):
`Λ≈Rk³/M²` capped by G2k (`Rk²/M²=O(1)`) to `O(k)`. [Paper proof.]

### 5.3 Rank-1 families — termwise sharpness does not transfer [Paper proof + Numerical]

`F_ij=1+δu_{x_i}v_{x_j}` (oriented) or `1+δ ε_iε_j` (symmetric),
`u,v,ε=±1`, `δ²=c/d`. Row `=1` ✓, C2_d ✓ for `c≤(ln2)/2`
(`U_{2,s}=((1+δ²)^s+(1-δ²)^s)/2≤exp(sδ²)`), `C=δ` saturates
`gram_shortcut` (`U_{2,p}(J)=δ^{2p}`).
**But G2k fails for `a<2`:** collapsed rows (all `x_a` equal) give
`U_{2k,kp}≥2^{1-2k}·(((1+δ)^{2k}+(1-δ)^{2k})/2)^{kp}`; G2k needs
`logcosh(2k·atanhδ)≤ln2`, i.e. `δ≤0.66/k` [Numerical §4: ratio
`log_collapsed/(kp·log2)≈1.9` even at `a=2,δ=1/k` with `p=6k`].
Hence rank-1 with `δ=k^{-a/2}`, `a<2`, is *outside* the PIVOT′
hypothesis class — gram_shortcut sharpness (THRESHOLD §2.3, C2+Row
only) does **not** imply PIVOT′ sharpness.

Actual terms (vs frozen bound `O(δ)`): symmetric reused signs,
`F=1-δε_iε_j` (minimising sign): `T_l/Z_A` are negative, increasing in
`l`, `max|T_l/Z_A|≈0.014–0.036` at `k=6–12,a=1.5` (vs `δ≈0.16–0.26`),
sum `≈-0.08`, `Z_k/Z_{k-1}≈0.92` [Numerical, `sym_terms.py`].
Independent signs per edge: `Z=1` exactly, all `T_l=0`.
Oriented reused (`u_i≠v_i`): `T_l/Z_A=O(δ²)` (`max≈0.02` at
`k=8,a=1.5`), `Z>1` [Numerical §3]. Symmetric `+δ`: `Z` huge
(large-deviation, `logZ≈+44` at `k=64,a=1.5`).
Symmetric `-δ` exact: `Z≤1`, `logZ=-Θ(k²δ²)` with coefficient
`≈0.15–0.20` (`k=64`: `a=1.5`, `logZ=-1.23`, `k²δ²=8`;
`a=1`, `logZ=-12.96`, `k²δ²=64`) [Numerical §1]. I.e. even this family,
*if* it passed G2k, would satisfy PIVOT′ with `Λ=O(k²/d)` — the frozen
termwise bound loses a full factor `δ` (Holder treats `q₀,q₁` as
adversaries; graph-generated `q₀` from internal edges is `1+O(δ)`,
not extremal). Reused `(u,v)` vs independent: reused gives
`Λ=Θ(k²δ²)`, independent gives `Λ=0`; reuse is worse but still
`O(k²/d)`, and G2k caps `δ≤0.66/k` giving `Λ=O(1)` for rank-1.

---

## 6. Best achievable `a` and resulting `E`

- **Necessary (saturation):** spike family (§5.1) forces
  `Λ≥k²/(2d)-o(1)` for every `d≥2` passing all tests. Hence no
  collective argument can give `Λ=o(k²/d)`; with `d=k^a` the exponent
  `2-a` in `Λ` is optimal. Tolerance (★) `Λ<2Lk²` is satisfied for
  all `a≥0` (`d≥2`) since `k²/(2d)≤k²/4≪2Lk²` (`L≥4·10⁴`).
  Collision (§5.2) forces additionally `Λ≥c·min(k,k³/d²)`, weaker.
- **Sufficient conditional on Lemma M (§4.4):** PIVOT′ with
  `Λ=C₀k²/d` for any fixed `a>0` (and `a=0,d₀≥2` const, `Λ=O(k²)`).
  THRESHOLD arithmetic `E=2a+9` then gives: `a=3/2⇒E=12` (`13/12`),
  `a→1⁺⇒E→11`, `a→0⁺⇒E→9`. `E=9` is the floor imposed by the
  unaffected G2k fresh charge `k⁸` + radius `k¹` (THRESHOLD §3.3, §4);
  no pivot improvement can go below it within 569.
- **Unconditional:** frozen `a=2`, `E=13`. The uniform product lemma
  (§4.3) would give `a>1` under the false pointwise hypothesis;
  removing it is Lemma M.

**Verdict: blocked at Lemma M (averaged pinned product/marginal bound
under `μ_A`), exact step §4.4. E=13 is *not* intrinsic collectively —
no extremal family blocks the weakened target for `a>0` — but the
`E<13` route is not proved. If Lemma M is proved with
`Λ=O(k²/d)`, the route is open with `E=2a+9` for any `a>0`
(infimum `E=9` at `a→0`, `d₀≥2`); `E=12` already at `a=3/2`.**

## 7. Experiment record

- **ID/date/track:** 2026-12-15-round3-pivot-01 / R3-C.
- **Claim:** PIVOT′ (§2) with `d=k^a`, `Λ=O(k²/d)`, downstream tolerance
  (★) with `mmin` unchanged.
- **Method:** verbatim Lean ledger; paper proof attempt (§4.1–4.3 proved,
  §4.4 Lemma M isolated with counterexamples); extremal families §5.
- **Reproduce:** `python scripts/families.py`, `python scripts/sym_terms.py`
  (stdlib only, deterministic enumeration; `results/run_log.txt`).
- **Verdict:** conditional / blocked at Lemma M (§4.4); numerics support
  saturation claims, not a proof of PIVOT′.
- **Evidence:** this file; scripts SHA-256 in `EXPERIMENT.md`.
- **What failed:** pointwise pinned bound (spike §5.1: `E_yF(x₀,y)^{2k}=B^{2k}`,
  `H(w)=0` possible); L^{2k} triangle for centred `Σσ⁴` (spike-row
  cancellation §4.2); per-insertion ratio via `Z_A` upper bound
  (internal-spike concentration, suppressed only by G2k `logM≳kpL`).
- **Next step:** prove Lemma M via induction on `|A|` with invariant
  `‖d_i^{(A)}-1‖₂≤C√(|A|/k)` using §4.1 (`τ²≤2^{1/k}-1`) and internal
  G2k grid moments for `‖q₀‖_{2k/(2k-1)}`; or find a family with
  `‖d_i‖₂→∞` under all tests (would refute PIVOT′ and give a
  collective barrier with best `a` from `Λ_spike` saturation above).
