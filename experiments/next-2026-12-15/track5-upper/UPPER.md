# Track 5 — adversarial upper-bound constructions (2026-12-15)

Work only in `experiments/next-2026-12-15/track5-upper/`. No Lean builds.
Python numerics are labelled heuristic/numerical wherever they appear;
**no numerical `α_lb` is ever used as an upper bound on `α`.**

## 0. Models, notation, and what would count as a win

Definitions are exactly those of construction STATUS §1 / audit STATUS §A.
For finite `X,Y`, `G(X,Y)` joins distinct `x,x'∈X` iff `(x+x')/2∈Y`;
`a(X,Y)=α(G(X,Y))`. A **chain** is `F_0,…,F_{L-1}`, `F_L=∅`, with
`F_{i+1}` a subset of the distinct-pair midpoints of `F_i`;
`n_i=|F_i|`, `a_i=a(F_i,F_{i+1})`, `K=Σa_i`. The terminal cost
`a_{L-1}=n_{L-1}` is compulsory (`G(F_{L-1},∅)` is edgeless).
A **host** `A` has `k(A)=α(G_A)`, the largest `B⊆A` with `x+y∉A` for
distinct `x,y∈B`. `g(n)=min_{|A|=n} k(A)`.

Two different milestones must not be conflated:

- **Chain milestone:** a completed family with
  `log N / log²(2K) → ∞`, `N=n_0`, `K` including terminal cost.
  By the guarded realisation (audit §A: points `(2^i,2^i x)`, then a
  generic functional), a completed chain of cost `K` gives a host of
  size `Σn_i≥N` with `k(A)=K` exactly. So a chain win would give hosts
  with `log|A|/log²(2k(A))→∞` on a subsequence.
- **Host milestone:** hosts `A` with `log|A|/log²(2k(A))→∞`, i.e.
  `k(A)=exp(o(√log|A|))`, beating Ruzsa's `exp(O(√log n))` scale.

Labels: **[PROVED]** = complete proof below (standard quoted inputs named);
**[PROVED modulo quoted]** = uses a named standard theorem/lemma quoted
exactly; **[NUMERICAL]** = finite computation (exact CP-SAT status printed
where used); **[HEURISTIC]** = extrapolation/float.

### Verdict table (four achievements distinguished)

| Achievement | Earned? |
|---|---|
| Refuting capacity retention (R) | **No.** Not attempted as such here; no family attests it. |
| Beating `O(loglog N)` halving steps | **No.** No partial chain with proved `α_i` bounds beats it. |
| Completing a cheap chain (`logN/log²(2K)→∞`) | **No.** Independent thinning is *proved* to pay `K≳√N/logN` (§4.3). Greedy numerics show no win. |
| Improving the `g(n)` upper bound | **No.** Three new *barriers* proved: product hosts (§2), overlap dyadic constant-radius towers (§3), random integer hosts / cyclic lifts / independent thinning (§4). None of these classes beats `exp(Θ(√log n))`; the first and third are far worse. |

New proved barriers (the positive content of this track):

- **T1 (§2).** Carry-free product hosts with ≥2 nontrivial factors:
  `k(A)≥√|A|`. Ratio `→0`. Far worse than Ruzsa.
- **T2 (§3).** Overlap dyadic towers, constant radius, `c_1/R∈[3/2,2]`
  (historical proofs cover `c_1>2R` separated/changing-body regimes):
  axis counts `R/δ_{i,j}≤68(k+1)`, hence `log|A|=O(log²(2k))`.
  The one-step historical ray argument *does* break here (explicit
  exceptional congruence case), but the break is local: bad steps force
  mesh oscillation, and a terminal segment anchors the bound.
- **T3 (§4).** Random integer hosts in `[N]`: `k(A)≥|A∩(N/2,N]|`.
  Cyclic (`ZMod N`) hosts do not transfer: canonical lift has the same
  top-half obstruction. Completed *independent-thinning* chains:
  `K≥c√N/log N` whp over the layer randomness (any next layer of size
  `≤20√N` pays at the crossing step).

Gaps that remain open are listed in §5 (overlap with shrinking radii,
`θ=c_1/R∈(1,4/3]`, non-diagonal lattices, varying centres/scales,
carry-coupled (small-radix) products beyond guarded schedules).

Sources read first (per brief): canonical `AGENTS.md`, `CURRENT_STATUS.md`,
`experiments/INDEX.md`, `experiments/construction/STATUS.md` (families
CON-00…CON-10 — not repeated identical experiments; extensions are flagged),
historical tower notes `luna_unrestricted_lattice_tower.md`,
`lp_ball_tower_obstruction.md`, `luna_variable_ball_tower.md`,
`luna_changing_overlap_bodies.md`, `luna_overlap_tower.md`,
`luna_actual_ball_tower.md`, `luna_mixed_radix_upper.md`, and overnight
`STATUS.md` + Phase 5 `CONSTRUCTIONS.md`. Attribution: Uyar PR #67851
(Apache-2.0), Beker, Sanders, Kelley–Meka, Zhi, as in the canonical repo.

---

## 1. Where the historical tower proof loses the `log²` (localisation)

For every historical tower class the bound has the shape

```
log|A|  ≤  (log ray-cap) × (log dimension)  +  O(log k).
```

- Separated variable-ball (`luna_variable_ball_tower.md`): axis recurrence
  `N_{i,j}≤N_{i+1,j}+1` + terminal `2N_{T,j}+1≤b_T` gives `N_{0,j}≤C_T`,
  i.e. `log R≤log C_T`; box count `b_i≤(2C_T+1)^d` and `R≥e^{ad}` gives
  `d=O(log C_T)`. Product: `log n=O((log C_T)²)`. **Loss 1** = ray-length
  bound (`log C_T`), **Loss 2** = dimension bound (`log C_T` again).
  Radius shrinkage `R_i²=R²-i` is *not* the loss (it costs `O(log R)`).
- Unrestricted separated lattices (`luna_unrestricted_lattice_tower.md`):
  ray cap `N_i(ℓ)≤4k²` by backward induction (`T+1≤k`, terminal `≤k`,
  `p>1` case `≤4k`, `p=1` case `≤N_{i+1}+k`), then dimension-free finish:
  Turán+BSG+weak PFR gives a large subset in an `r`-flat with
  `r=O(log k)`, packing gives `(18k²)^r`. Same product:
  `log(18k²)·O(log k)=O(log²k)`.
- Overlap `c_1>2R` (`luna_changing_overlap_bodies.md`): truncated rays
  (opposite orientation, `H_ℓ=(c_1-R)/(4|e_1|)`) restore the unique
  successor layer `i+1`; ray cap `O(k⁴)` (`T+1≤k³` centres), PFR finish.

To beat `√log n` a tower must therefore do one of:
(a) make ray caps `exp(o(log k))` (subpolynomial in `k`) — ruled out in
separated regimes by the `p=1` recurrence + terminal bound, and in the
overlap dyadic class of §3 by the terminal-segment anchor;
(b) make the PFR dimension of large-energy subsets `o(log k)` —
impossible in general (weak PFR is sharp up to constants for doubling
sets), but a tower's largest layer need not have large energy if
`α` is small for a non-energy reason (e.g. many witnesses per pair);
(c) break the ray/terminal/PFR interfaces themselves: `c_1≤2R` (extra
target layers `i, i+2`), non-symmetric/non-convex bodies (packing),
varying centres/scalings (no common slab), carry-coupled projections.
§3 attacks (c) in the cleanest subcase `c_1/R∈[3/2,2]` and proves the
barrier survives; §5 lists what remains.

---

## 2. Attack A — product / blow-up hosts **[PROVED barrier T1]**

*Prompt attack 2. Phase 5 tested product *thinning chains* (CON-09 slice
lemma for target sets `Y`); here product *hosts* `A=A_1×…×A_d` — different
object, diagonal-slice obstruction.*

**Construction tested.** Carry-free (large-base) product: finite
`A_j⊆ℕ`, `j=1..d`, base `B>2max_j max A_j`, host
`A={Σ_j x_jB^{j-1} : x_j∈A_j}`.

**Theorem T1 [PROVED].** Let `S={j:|A_j|≥2}`, `r=|S|≥2`, `n=|A|=∏|A_j|`,
`m=min_{j∈S}|A_j|`. Then `k(A)≥n/m≥n^{1-1/r}≥√n`. Hence
`log n/log²(2k(A))≤4/log n→0` (`k(A)≥2` once `n≥4`).

*Proof.* Base-`B` digits: `x_j+y_j≤2max A_j<B`, so
`φ(x)+φ(y)=φ(z)` (`z` in the product) iff `x_j+y_j=z_j` for all `j`
(digit uniqueness in `[0,B)`). Thus integer-host sums correspond
exactly to coordinatewise sums in `∏A_j`.
Pick `j_0∈S` minimising `|A_j|` and `a*=max A_{j_0}>0`. Then
`2a*>a*`, so `2a*∉A_{j_0}`. The slice
`B*={x∈∏A_j : x_{j_0}=a*}` has `|B*|=n/m`, and for distinct
`x,y∈B*`, `(x+y)_{j_0}=2a*∉A_{j_0}`, so `x+y` is not in the product:
`B*` is independent. Hence `k(A)≥n/m`. Since `n≥m^r`, `m≤n^{1/r}`. ∎

Remarks / escape routes (each is a different construction, not a counterexample):
1. `r≤1`: essentially a single host, no product gain to analyse.
2. **Carry-coupled** bases `B≤2max`: digit argument fails; `2a*` can carry
   into the next digit and land in `A` via a different tuple. This is a
   mixed-radix host (§3/§5); guarded mixed-radix schedules are already
   proved not to beat the Ruzsa constant (`luna_mixed_radix_upper.md`).
3. `ℤ^d` products `∏A_j`, `A_j⊆ℤ`: same proof with `a*` = max (if some
   element `>0`) or min (if some `<0`); a nontrivial factor has such an
   extremum with `2a*` outside. Transfer to a `ℤ` host by a generic
   linear functional preserves pair sums exactly; sign-part reduction
   (audit §A) changes `n` by a factor 2. Asymptotics unchanged.
4. Non-product subsets (graphs of functions, unions of slices, towers):
   slice need not be contained in the host. §3 towers are exactly this escape.

**α upper bounds:** none claimed (this is a lower bound on `k(A)`, i.e. an
obstruction to upper-bound constructions). **K computation:** in chain
terms the product host has no cheap chain realisation with
`K=o(√n)` because `k(A)≥√n` is itself the relevant quantity;
`log n/log²(2k)≤4/log n`.

**Numerics [NUMERICAL, exact CP-SAT OPTIMAL, `scripts/explore.py` → `results/explore.txt`]:**

| host | `n` | `k(A)` exact | slice bound `n/m` |
|---|---|---|---|
| `[1,4]×[1,4]` base 40 | 16 | 12 | 4 |
| `[1,6]×[1,6]` | 36 | 24 | 6 |
| `[1,8]×[1,8]` | 64 | 40 | 8 |
| `{1,2,4,8}×{1,3,5,7,9}` | 20 | 20 (edgeless: odd+odd∉odds in coord 2) | 5 |

Tiny sizes only; the theorem, not the table, carries the asymptotics.
The edgeless example shows the obstruction can be total: one factor
contained in the odd residues makes the whole product graph edgeless
(each pair is blocked in that coordinate).

**Verdict A:** product hosts (carry-free) are catastrophically bad
upper-bound candidates. Attack closed for this class.

---

## 3. Attack B — overlap towers `c_1≤2R`, anisotropic/coarsening meshes **[PROVED barrier T2, scoped]**

*Prompt attack 1 (Ruzsa tower variants). Historical notes prove
`log|A|=O(log²(2k))` for: separated `c_1>8R` arbitrary lattices/bodies;
`c_1>2R` arbitrary changing symmetric convex bodies; fixed/variable
`ℓ_p` balls (separated, nonincreasing radii, refining meshes
`a_{i+1}-a_{i,j}∈{0,1}`, full midpoint closure for the certificate cost).
The unproved regime attacked here: **overlap `c_1/R∈[3/2,2]`** (same-layer
sums can be witnessed in layers `i,i+1,i+2`), **coarsening meshes allowed**
(`δ_{i+1}/δ_i∈{1/2,1,2}`), at the cost of **constant radius** `R_i=R`.
Anisotropic schedules are allowed per-coordinate (`δ_{i,j}` arbitrary
dyadic-step sequences). Mixed radix in the projection is *not* needed:
the host is the vector host `A_i=2^i(c+B_i)`; a generic Freiman-2
projection to positive integers preserves `k(A)` and the centres
`2^ic↦2^iC_0` (first coordinate `≥2^i(c_1-R)≥2^iR/2>0`; argument as in
`luna_unrestricted_lattice_tower.md` §Theorem), and `T+1≤k³` by the
magnitude-bin lemma quoted there (`luna_overlap_tower.md` §Layer count).

### 3.1 The exact step that breaks

Historical truncated-ray proof (`c_1>2R`): on the opposite ray
(`e_1<0`) truncated to `mδ≤H_ℓ`, pair sums can only land in layer
`i+1`. Then mesh ratio `p/q` with `p>1` gives a sum-congruence graph
(`m+m'≡0 mod t`, `t≥3`) with independent set `≥N/4`, forcing `N≤4k`;
`p=1` gives the recurrence `N_i≤N_{i+1}+k`.

For `c_1≤2R` this fails at exactly one point: the `i+2` target offset
`-c/2+(u+v)/4` has first coordinate `-c_1/2≥-R`, so it is no longer
excluded by the slab. With `δ_{i+1}=2δ_i` (t₁ condition `s≡0 mod4`)
and `δ_{i+2}=δ_i`, `c_1/δ_i` odd (t₂ condition `s≡2 mod4`), the two
congruences cover all even `s`: the ray segment graph has `α≤2`
(one even + one odd index). This is the historical hard-ray gadget
(`luna_changing_overlap_bodies.md` §"An exact local collapse"), now on
the *opposite* ray as well. **Numerically [NUMERICAL, exact, `scripts/ray_search.py`]:**
constant-mesh overlap rays (`δ≡1`, `R=100`, `c_1=150`) have
`α_ray=2` at every internal layer (`t_1` covers even `s`, `t_0` covers
`s≥c_1-R`); alternating meshes `1,2,1,2` have `α_ray=9` at `N=100`
(segment residue class, §3.2). So the one-step ray cap is false in
overlap. Theorem T2 shows the *global* cap survives for constant radius.

### 3.2 Theorem T2 (axis barrier, overlap + coarsening) [PROVED]

**Setup.** `θ=c_1/R∈[3/2,2]`, `c=(c_1,0,…,0)`, `B_i=Λ_i∩{x:|x|≤R}`
(Euclidean ball, constant radius), `Λ_i=diag(δ_{i,1},…,δ_{i,d})ℤ^d`,
`δ_{i,j}=2^{-a_{i,j}}`, `a_{i,j}∈ℤ`, `|a_{i+1,j}-a_{i,j}|≤1`,
`A_i=2^i(c+B_i)`, `A=∪_{i=0}^T A_i`, `k=α(A)` (vector model).
Write `N_{i,j}=⌊R/δ_{i,j}⌋` (axis points `mδ_{i,j}e_j`, `1≤m≤N_{i,j}`),
`M_{i,j}=R/δ_{i,j}`.

**Claim.** For every `i,j`: `M_{i,j}≤68(k+1)` (for `j>1` in fact
`≤5(k+1)`). Consequently if `δ_{0,j}=1` ∀j and `R≥e^{ad}` (`a>0` fixed),
`log|A|=O_a(log²(2k))` for `k≥2`: this class cannot achieve
`log|A|/log²(2k)→∞`.

It suffices to prove the suffix lemma per coordinate: fix `j`, fix a
starting index `i_0`, dyadic `δ_i:=δ_{i,j}` with steps `≤1` in exponent;
then `M_{i_0}≤68(k+1)` (`j=1`) resp. `≤5(k+1)` (`j>1`). Apply with
`i_0=i` for each `i`. Independent sets found inside one axis ray are
independent in `A`, hence `≤k`. Throughout, "target `t`" means layer
`i+t`; pair of ray points in layer `i` with offsets `u,v` needs
`w=2^{-t}(u+v)+(2^{1-t}-1)c∈Λ_{i+t}∩Ball_R` for a witness in layer `i+t`.

*Preliminary exclusions.* For `j=1` use the **segment**
`S_i={m≥1:2mδ_i<c_1-R}`, `L_i=|S_i|≥(c_1-R)/(2δ_i)-1=(θ-1)M_i/2-1`
(points `x=2^i(c-mδ_ie_1)∈A_i` since `mδ_i<R/2`). For a pair in `S_i`,
`s=m+m'`, `sδ_i<c_1-R`:
- `t≥3`: normalised sum first coordinate `2c_1-sδ_i≤2c_1<8(c_1-R)≤2^t(c_1-R)`
  (`8(c_1-R)>2c_1⇔6c_1>8R⇔θ>4/3`, true since `θ≥3/2`),
  below layer `i+t`'s slab. Impossible.
- `t<0`: normalised sum `>c_1+R>2^t(c_1+R)` (upper slab endpoint). Impossible.
- `t=0`: offset `c_1-sδ_i>R`, outside ball. Impossible.
Only `t=1,2` can witness. For `j>1` use the **whole ray** `1..N_i`:
`t=0` offset has first coordinate `c_1>R` (outside ball);
`t≥3`/`t<0` excluded by the same slab inequalities (normalised first
coordinate `2c_1`). Only `t=1,2` can witness. ∎ (preliminary)

*Terminal bounds.* `j=1`: `S_T` is independent (only `t=0` remains, excluded),
so `L_T≤k`, `M_T≤2(k+1)/(θ-1)≤4(k+1)`.
`j>1`: whole terminal ray independent, `N_T≤k`, `M_T<k+1`. ∎

*Direct bound at a coarsening step* (`δ_{i+1}=2δ_i`, `i<T`), `j>1`:
`t=1` needs `sδ_i/2∈δ_{i+1}ℤ`, i.e. `4|s`. `t=2` (if present) needs
in particular `sδ_i/4∈δ_{i+2,j}ℤ`; `δ_{i+2,j}/δ_{i,j}∈{1,2,4}`, so needs
`4r|s` (`r∈{1,2,4}`), in particular `4|s`. Indices `m≡1 (mod 4)` have
pair sums `s≡2 (mod 4)`: no witness. Count `≥N_i/4-1≤k`, so
`N_i≤4k+4`, `M_i≤4k+5≤5(k+1)`. (If the first-coordinate lattice
condition `-c_1/2∈δ_{i+2,1}ℤ` fails, `t=2` is absent entirely — only better.) ∎

*Direct bound at a coarsening step, `j=1`, non-bad case.*
`t=1` needs `4|s` (as above). `t=2` needs (multiplying by `-4/δ_i`)
`s+2c_1/δ_i∈4rℤ`, `r=δ_{i+2}/δ_i∈{1,2,4}`; if `2c_1/δ_i∉ℤ` this is
impossible (`t=2` absent). Call step `i` **bad** if `i+2≤T`, `r=1`, and
`c_1/δ_i` is an odd integer (equivalently `2c_1/δ_i≡2 (mod 4)`, i.e.
`t=2` condition is `s≡2 (mod 4)` — exactly complementary to `t=1`).
Bad ⇒ `δ_{i+2}=δ_i` (exponent returns: `a_{i+2}=a_i`).
If `i` is not bad:
- `i+1=T` (no `t=2`): indices `≡1 (mod 4)` in `S_i` are independent,
  count `≥L_i/4-1≤k`, `L_i≤4k+4`.
- `r≥2`: choose odd `ρ∈{1,3}` with `2ρ≠-2c_1/δ_i (mod 4r)` (values
  `2,6` distinct mod `4r≥8`; if `2c_1/δ_i∉ℤ`, either works). Indices
  `≡ρ (mod 4r)`: pair sums `≡2ρ (mod 4r)`, hence `≡2 (mod 4)` and
  `≠a_2 (mod 4r)`: no `t=1`, no `t=2`. Count `≥L_i/(4r)-1≥L_i/16-1≤k`.
- `r=1`, not bad: `t=2` absent or is `s≡a_2 (mod 4)` with `a_2≠2`.
  Indices `≡1 (mod 4)`: pair sums `2 (mod 4)`, excluded by both. `L_i≤4k+4`.
Hence non-bad coarsening ⇒ `L_i≤16(k+1)`, and
`(θ-1)M_i/2-1≤L_i` gives `M_i≤68(k+1)` (θ≥3/2; arithmetic in §3.2 note). ∎

*Global induction, `j>1`.* Suppose `M_{i_0}>5(k+1)`. A coarsening step at
level `≥i_0` would have `M_i≥M_{i_0}` contradicting the direct bound, so
exponents never decrease: `a_i≥a_{i_0}` ∀i, `M_T≥M_{i_0}>5(k+1)`,
contradicting terminal. Hence `M_{i_0}≤5(k+1)`. ∎

*Global induction, `j=1`.* Suppose `M_{i_0}>max(68(k+1),\,2·4(k+1))`
(setup: suffix renamed `0`, exponent `a_0`). Claim invariant: for all
`i`, `a_i≥a_0-1`; and if `a_i=a_0-1` (`i≥1`) then step `i-1` was bad.
Induction (steps are `-1,0,+1`): if `a_i≥a_0`, next exponent `≥a_0-1`; equality
`a_{i+1}=a_0-1` forces `a_i=a_0` and a coarsening step at `i` with
`M_i=M_0>68(k+1)`, which by the direct bound must be bad (in particular `i+2≤T`).
If `a_i=a_0-1`, IH gives step `i-1` bad (hence coarsening, so
`a_{i-1}=a_0`), so (bad ⇒) `a_{i+1}=a_{i-1}=a_0`
(if `i=T` there is no next step; then `M_T=M_0/2>4(k+1)` contradicts
terminal directly). Thus `a_i≥a_0-1` ∀i. Also `a_T=a_0-1` is impossible:
the step into it is at `T-1` with no `t=2` layer, hence non-bad,
giving `M_{T-1}=M_0≤68(k+1)`, contrary to assumption. So `a_T≥a_0`,
`M_T≥M_0>8(k+1)`, contradicting terminal `M_T≤4(k+1)`. Hence
`M_{i_0}≤68(k+1)`. ∎

*Constant check.* Non-bad: `L_i≤16(k+1)`. `(θ-1)M_i/2≤L_i+1≤16k+17≤17(k+1)`,
`M_i≤34(k+1)/(θ-1)≤68(k+1)` as `θ-1≥1/2`. Terminal: `M_T≤2(k+1)/(θ-1)≤4(k+1)`. ∎ (T2 axis claim)

*Corollary.* `|B_i|≤∏_j(2⌊M_{i,j}⌋+1)≤(136(k+1)+1)^d`,
`|A|≤Σ_i|B_i|≤(T+1)(136(k+1)+1)^d`, `T+1≤k³` (centres, §3 head).
With `δ_{0,j}=1`: `R=M_{0,j}≤68(k+1)` and `R≥e^{ad}` give
`d≤log(68(k+1))/a`. Hence
`log|A|≤3log k+d·log(136(k+1)+1)=O_a(log²(2k))` (`k≥2`). ∎

**α upper bounds:** T2 is a lower bound on `k(A)` (obstruction), proved via
explicit independent sets (terminal segment, residue classes) — every
step's exclusion (`t∉{1,2}`, `t=1` congruence, `t=2` congruence) is proved
above. No `α_i` upper-bound claim is made for a construction; the
construction *fails* to be cheap, with the exact failure step identified
(bad steps exist, but they force `a_{i+2}=a_i`, preventing net drift).

**Numerics [NUMERICAL, exact CP-SAT, `scripts/explore.py`, `scripts/ray_search.py`]:**
1-D overlap towers (`R=12`, `c_1=18`, 4 layers): const mesh `n=70,k=19`;
alternating `1,2` mesh `n=56,k=18`; coarsening `1,2,4,8` `n=40,k=14`
(all OPTIMAL; separated `c_1=100` counterparts `k=31,30,20`).
2-D ball towers (`R²≈50`, 4 layers): separated `n=600,k=157`;
overlap `c_1=10` `n=512,k=106`. Ratios `log n/log²(2k)≈0.18–0.33`,
no growth trend. Ray graphs (`R=100`): const mesh `α_ray=2` internal
layers, `25–45` terminal (≈ segment length `(c_1-R)/2δ`, the T2 anchor;
our proved segment is the conservative `2mδ<c_1-R`); alternating even
layers `α_ray=6–14` (`≈L/16` residue scale).
Feasible sizes have `loglog`≈2; these are consistency checks, not asymptotics.

**Verdict B:** In the scoped class (constant radius, diagonal dyadic,
common centre, `θ∈[3/2,2]`) overlap does **not** beat the `√log` scale.
Open sub-regimes (exact failure points): shrinking radii `ρ_i↓` in
overlap (segment length `(c_1-ρ_i)/2δ_i` then depends on `ρ_i`, bad-step
definition gains a range condition `S_2≥2L_i`); `θ∈(1,4/3]`
(`t=3` target survives the slab: `8(c_1-R)≤2c_1`); non-dyadic mesh ratios
(`h_1,h_2` arbitrary — residue choice needs `2ρ` to avoid two classes
mod `lcm`, possible except when moduli are compatible powers of two,
which is precisely a bad-step analysis with more cases); non-diagonal
lattices / varying centres `c_i` / scalings `λ_i≠2^i` (no common slab;
centres' magnitude bound needs `2^ic_i` images to lie in few bins).

---

## 4. Attack C — probabilistic hosts and thinning chains

*Prompt attack 3. Two proved barriers (random integer host; completed
independent thinning) and one numerical greedy study. The cyclic-model
question (towers over Bohr sets in `ZMod N`) is answered by the transfer
barrier below.*

### 4.1 Random integer hosts: top-half obstruction [PROVED]

**Theorem.** Let `A⊆[N]`. Then `A∩(N/2,N]` is independent in `G_A`
(distinct `x,y>N/2` have `x+y>N≥max A`), so `k(A)≥|A∩(N/2,N]|`.
For `A` random with density `p` (`pN→∞`), whp `k(A)≥pN/4`
(Chernoff). Ratio `log N/log²(2k)→0`. ∎

Escapes: hosts concentrated below `N/2` (then rescale `N`), dyadic-scale
hosts (towers: top layer must itself be `≤k`), cyclic hosts — next.

### 4.2 Cyclic hosts do not transfer [PROVED transfer barrier; α_cyc asymptotics NOT proved]

For odd prime `P`, random `A⊆Z_P` density `1/2` has (numerically, exact
at tested sizes) tiny cyclic independence: `scripts/explore.py`,
`P=61`: `α_cyc=5–6`; `P=101`: `α_cyc=7–9` (CP-SAT OPTIMAL), while the
canonical lift to `[0,P)` has `α_int=18–29`, dominated by the top half
(`|A∩top|=16–28`). **[NUMERICAL]**

**Transfer barrier [PROVED].** For any `A⊆Z_N`, its canonical lift
`Ã=A∩[0,N)` (representatives) satisfies `α_int(Ã)≥|A∩{⌊N/2⌋+1,…,N-1}|`
by §4.1. Hence a cyclic host with small `α_cyc` built from residues
spread over the circle lifts to an integer host with large `α_int`.
The only way to avoid the top half is `A⊆[0,N/2)` as residues; then for
`x,y∈Ã`, `x+y<N`, so cyclic sums = integer sums and `α_cyc=α_int`:
no cyclic advantage (it is already an integer host in `[0,N/2)`).
Guarded 2-coordinate realisation of a *cyclic* midpoint chain fails for
the same reason: lift equality `x+y=2z+mN` with `m≠0` loses edges unless
all layers lie in an interval of length `<N/2`, where cyclic = integer.

**Exact failure point for `α_cyc=O(log P)`:** the naive union bound over
`B⊆Z_P`, `|B|=k`, gives `E[#indep]≤C(P,k)·2^{-k-|S|}`, `S` = distinct
pair sums outside `B`. Stratifying by `D=|B+B|` needs a counting bound
for small-doubling `B` *with distinct sums disjoint from `B`*; crude
Freiman counting (`≲P²(eCK)^k` sets in an AP of length `Kk`) has entropy
`k·log(eK)` beating the probability `2^{-Kk}` for the relevant `K≈2–3`
at `p=1/2` (`f(K)=log p+Klog(1-p)+KH(1/K)` is negative but only barely,
`f(3)≈-0.02`, and the `P²` factor plus `S∩B=∅` restriction are not
captured). **[HEURISTIC]** random-graph heuristics suggest
`α_cyc=O(log P)`; **not proved here**, and irrelevant to `g` by the
transfer barrier. Bohr-set towers in `ZMod N` inherit the same barrier
unless supported in a half-circle (then they are integer towers).

### 4.3 Completed independent-thinning chains [PROVED barrier T3]

**Theorem [PROVED modulo standard Bernstein/Chernoff].**
Fix a predetermined nonincreasing schedule `p_0=1≥p_1≥…` and independent
`F_i~Bernoulli(p_i)` subsets of `[N]` (integer labels; ≤2N labels with
half-integers identical). Let `i*` be the last index with
`p_{i*}≥N^{-1/2}`. With probability `1-O(1/N)` over `F_{i*},F_{i*+1}`:
for **every** `Y⊆[N]` with `|Y|≤20√N`,
`α(F_{i*},Y)≥c√N/log(8N)` (absolute `c>0`; `c=1/(480·C_1)` with `C_1`
from the max-representation bound, `C_1≤10` by the Bernstein computation
briefly tracked below). In particular any *genuine completed* chain with
these Bernoulli layers has, with probability `1-O(1/N)` over the layers,
`K≥c√N/log(8N)` (the event `genuine ∧ K<bound` has probability `O(1/N)`),
so `log N/log²(2K)→0`. If the chain instead terminates at `i*`
(`Y=∅`), terminal cost `n_{i*}≥√N/2` pays even more.

*Proof sketch (constants tracked loosely, all steps standard).*
Labels `y` (≤2N): `rep_{F}(y)` for fixed `y` is a sum of independent
indicators over disjoint point pairs, dominated by
`Bin(⌊N/2⌋,p²)`, mean `μ≤Np²/2`. Bernstein
(`P(X≥μ+t)≤exp(-t²/(2μ+2t/3))`) with `t=4(μ+log(8N))` gives exponent
`≥3log(8N)`; union over labels: whp `maxrep≤5μ+4log(8N)≤C_1(Np²+log(8N))`.
Size: `n_{i*}∈[Np/2,3Np/2]` whp (lower Chernoff, `Np≥√N`).
Average degree in `G(F_{i*},Y)`: `d̄≤2|Y|·maxrep/n ≤80C_1(√N p+log(8N))`
for `|Y|≤20√N` (using `√N/(Np)≤1`). Turán/greedy `α≥n/(d̄+1)` and
`n≥Np/2`, `Np≥√N` give, by splitting the denominator into its three
terms, `α≥√N/(480C_1log(8N))`. For Bernoulli `F_{i*+1}` whp
`|F_{i*+1}|≤20√N` (upper Chernoff, mean `<√N`). ∎

This extends RANDOM-THINNING §C (halving steps at `p∈[λ^{-4},…]`) to
*completed* chains and *arbitrary* schedules (slow/fast/jumping):
the crossing step at `p≈N^{-1/2}` always pays `≳√N/logN`. Correlated
layers escape only by violating the max-representation bound
(structured `F_i`, e.g. intervals — which then fail by slab/gap, §3 and
construction STATUS §4). **α upper bounds:** none — T3 is a lower bound
on `a_{i*}` for every admissible `Y`, which is the required exact failure
for independent thinning. **Milestone asymptotics:** `log(2K)≥(1/2)logN-O(loglogN)`,
ratio `≤(4+o(1))/logN→0`.

### 4.4 Greedy α-descent numerics (correlated choices) [NUMERICAL only]

Question (prompt): does greedy descent on `α_i` (exact-α feedback at
small sizes) beat random thinning's `K`? Implementations in
`scripts/greedy_fill.py` (fill-greedy, CON-07-like, **corrected**:
distinct pool sums; held-out final search with fresh seed) and
`scripts/greedy_swap.py` / `scripts/greedy_chain.py` (top-rep variants;
uniform control there samples the *duplicated* pair-sum list — disclosed
bug, biases in favour of uniform, see §6; step-0 exact comparisons remain
valid as sets).

Fill-greedy vs uniform (matched `|Y|=n/3`, distinct pool; `K_lb`=Σ`α_lb`
over recorded steps, true `K≥K_lb`, ratio reported is an *upper* bound
on the true ratio):

| `N₀` | uniform `K_lb` (ratio_lb) | fill-greedy `K_lb` (ratio_lb) |
|---|---|---|
| 120 | 48 (0.230) | 49 (0.228) |
| 500 | 119 (0.208) | 108 (0.215) |
| 2000 | 266 (0.193) | 222 (0.205) |
| 8000 | 560 (0.182) | 484 (0.190) |

Exact at `N₀=120` (CP-SAT OPTIMAL every step): uniform total `50`
(`21+20+9`), fill-greedy `52` (`20+22+10`) — step-0 gain (`20<21`) repaid
later. Fill-greedy gains ≤15% in `K_lb` at large `N₀`, ratio still
*decreasing* in `N₀` for both. Top-rep swap variant is catastrophic at
step 0 (exact `α=50` vs uniform `21` at `N₀=120`; held-out `α_lb=541`
vs `68` at `N₀=8000`): removing low-rep (edge) midpoints / adding
high-rep (central) midpoints recreates the popular-top slab
(CON-01 mechanism), and the internal searcher cannot see it — the
CON-07 false-success phenomenon, here with exact-`α` confirmation at
`N₀=120`. **No `α` upper bound is claimed for any greedy output**
(exact values at `N₀=120` are equalities for those instances only);
asymptotically `λ≤9.7` at `N₀=8000`, so no scaling claim is made.

**Verdict C:** random/cyclic/greedy routes do not beat the scale;
independent thinning is proved closed (completed), greedy gains are
constant-factor and step-0-only in exact tests.

---

## 5. Synthesis: what a genuine beat would require

Checklist (all must hold; no attack satisfies all):
1. Genuine chain/host (not just `α_lb` heuristic success).
2. **Proved `α_i` upper bounds at every step** (union/hitting bounds as in
   RANDOM-THINNING §B, or exact values), including terminal cost.
3. `logN/log²(2K)→∞` (chains) / `log|A|/log²(2k)→∞` (hosts) asymptotically,
   with constants.
4. Transfer to `g(n)`: hosts for all large `n` (not only a subsequence),
   or an explicit subsequence claim (audit §G: no monotonicity of `g`).

Open gaps where a beat could still hide (exact failure points found):
- Overlap towers with **shrinking radii** (`θ∈[3/2,2]`): T2's segment
  becomes `(c_1-ρ_i)/2δ_i`; bad steps acquire a range condition.
- `θ∈(1,4/3]`: `t=3` target enters; `θ≤1`: slabs contain 0 / overlap fully.
- Non-dyadic ratios, non-diagonal lattices, non-symmetric/non-convex bodies
  (packing step), varying centres `c_i` or scalings `λ_i≠2^i`
  (centres may occupy `≫k³` bins; no common slab).
- Carry-coupled mixed-radix products beyond guarded schedules
  (historical boundary-cloud results cover guarded classes; the
  unguarded small-radix case is the Ruzsa construction itself, whose
  `α` is *proved below* by parity transversals in the ball model —
  `lp_ball_tower_obstruction.md` gives ratio `≥√(8log2)` there).
- Correlated chains (not independent thinning) with proved hitting bounds
  beating the `q≳λ^{-1/2}` sufficient density floor (overnight Phase 5 §7/§9;
  intermediate-`D*` regime). T3 does not touch correlated layers.

## 6. Evidence, reproduction, limitations

- **Unique records:** this file; `scripts/{explore,ray_search,greedy_chain,greedy_swap,greedy_fill}.py`;
  experiment records in `records/`; `SHA256SUMS.txt`.
- **Deterministic regenerations:** `results/explore.txt`, `results/ray_search.txt`,
  `results/greedy_chain.json`, `results/greedy_swap.json`, `results/greedy_fill.json`
  (Python 3.11.9, NumPy 2.4.6, OR-Tools 9.15.6755; seeds in scripts:
  explore cyclic seed `20261215`; greedy_chain seed `20261215`;
  greedy_swap seeds `777`/held-out `999999+i`; greedy_fill seed `4242`/held-out `31337+i`).
  Reproduce (workdir = this folder): `python scripts\explore.py`,
  `python scripts\ray_search.py`, `python scripts\greedy_fill.py` (others as labelled).
- **Disclosed bug:** `greedy_chain.py`/`greedy_swap.py` sample the uniform
  control from the duplicated pair-sum list (effective `|Y|<m` after
  dedup). Step-0 graph comparisons are unaffected (graphs use `set(Y)`);
  completed-chain comparisons from those two scripts are biased *in
  favour of uniform* and are cited only for step-0 exact values and
  direction. `greedy_fill.py` (the cited comparison) is corrected to the
  distinct pool. (Second disclosed issue, caught in-session: an
  uncorrected fill-greedy run sampled duplicates for uniform only;
  rerun corrected — values in §4.4 are the corrected run.)
- **Limitations:** (i) T2 is scoped (constant radius, diagonal dyadic,
  common centre, `θ≥3/2`); it does not prove the general overlap barrier.
  (ii) `α_cyc=O(log P)` is heuristic/numerical, not proved (§4.2).
  (iii) Greedy numerics: `α_lb` lower bounds only (except labelled exact
  instances); feasible `λ` too small for asymptotics.
  (iv) T3's whp statement is over Bernoulli layer randomness
  (`P(genuine ∧ K<bound)=O(1/N)`); it rules out independent-thinning
  *constructions* in the usual whp sense, not a freak cherry-picked instance.
  (v) Product barrier T1 is for carry-free products (escapes in §2).
- **INDEX rows suggested** (INDEX.md not modified by this track):
  `2026-12-15-track5upper-product-01 | track5-upper | carry-free product hosts beat sqrt? | refuted (proved T1) | UPPER.md §2`;
  `2026-12-15-track5upper-overlap-01 | track5-upper | overlap dyadic towers c1/R in [3/2,2] beat sqrt? | barrier proved in scoped class (T2), gaps listed | UPPER.md §3`;
  `2026-12-15-track5upper-prob-01 | track5-upper | random/cyclic hosts + completed independent thinning + greedy alpha-descent | barriers proved (T3, transfer); greedy numerical only, no win | UPPER.md §4`.
