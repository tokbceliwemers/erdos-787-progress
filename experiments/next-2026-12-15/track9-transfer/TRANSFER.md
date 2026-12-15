# Track 9 — Endpoint transfer (Sub437Scaled435): where 14/13 comes from, and whether transfer losses can improve it

Date: 2026-12-15. Track folder: `experiments/next-2026-12-15/track9-transfer/`.
Companion record: `EXPERIMENT.md` (same folder). Script: `scripts/exponent_check.py`,
output `results/run_log.txt`.

**Status labels.** [Lean-checked] = statement read verbatim in the canonical Lean tree
(no build was run in this track; line numbers are canonical-tree lines).
[Paper proof] = complete mathematical argument in this note.
[Numerical] = finite computation in `results/run_log.txt`.
[Conditional] = explicitly named shape axioms (§3.1); not a claim about `g(n)` in general.

**Sources read.** `proofs/analytic/Erdos787Analytic/Sub437Scaled435.lean` (full),
`Sub203HostPrefix.lean`, `Sub206RationalProj.lean`, `Sub205Gdef.lean`,
`OneThirteenthScale.lean`, `Sub262AssemblyB.lean` (`exists_thresholdB257`),
`Sub233Assembly.lean` (`f_ratio233`), and the cited parts of `TuranConflict.lean`
(`Sub63QDChoice`, `stageCount_A1_refined`, `Sub69MdblBound`, prefix/greedy lemmas).
Release paper (read-only): `erdos-787-1-13-release-candidate/paper/paper.tex` §12, §14
(lines 717–891 in that candidate), §15 (893–911) — task estimate “~651–702” is shifted;
§14 in the candidate file starts at line 717.
`experiments/overnight-2026-12-15/phase4-fourier/FOURIER.md` was read: it contains **no**
Sub437 host-transfer notes (its §3 “transfer lemma”, lines 195–204, is a cyclic→integer
transfer for the Fourier certificate `ψ`, a different transfer). Nothing below uses it.

**Notation.** Lean `b` = paper/task `q`. Lean shifted constant `C+(loss+29)` = paper `C₁`
= task `C'`. `x = log|A|` for a positive integer host `A`; for the minimiser `|A|=n`,
`x=log n`, `log x=log log n`. `Φ_C(k) := oneThirteenthThreshold C k`.

---

## 0. One-paragraph answer

[Paper proof, §3] **14/13 is forced by the transfer shape, given the Config threshold
exponent 13.** The shape is: (i) a block of size `k` can trigger the Config/NoLarge
contradiction only if `Φ_{C'}(k) ≤ |A| = e^x`, forcing
`k = O(x^{1/13}(log x)^{-9/13})`; (ii) stages come from nested prefixes inside `A`
with geometric ratio at least 2 (in Lean at least `K^{29}(1+|S|)`), forcing
`t = O(x/log x)`. Hence the greedy output `kt` is
`O(x^{14/13}(log x)^{-22/13})` at best (Tier-2 bound, §3.2), and Lean achieves exactly
this order. **No choice of `q` (fixed or growing), `D63` constant, floor handling,
prefix order, stage schedule, or two-level blocking inside this shape beats 14/13.**
The only lever on the main exponent is upstream: a Config threshold
`exp(C k^E h^F)` with `E<13` would give `1+1/E` (§3.5). Every loss actually incurred
in Lean (`b>1024C'`, floors, `1/800`, `c/4` twice, `k^{29}` SSV retention, `Dd^4`
density) is **constant-level**: it changes the existential `c`, `X0`, or the shifted
constant `C'`, never the exponents `14/13`, `-22/13`.

---

## 1. Exponent genealogy

### 1.1 Genealogy table

| # | Step | Lean lemma (canonical line) | Mathematics | Exponent effect |
|---|---|---|---|---|
| 0 | Threshold exponent 13 (upstream, taken as hypothesis by transfer) | `Φ_C(k)=exp(C·k^13·(log(2k)+1)^9)`, `OneThirteenthScale.lean:40-41`; `Config`, `Sub437Scaled435.lean:19-24` | Paper §12: seeds `≤10^{80}k^{10}H^7` = steps `10^{13}k^2H` × fresh rank `Δmax=10^{62}k^8H^6` (paper:609-615); radius-log `≤10^{20}k^3H^2` = steps `k^2H` × per-step `10^6 kH` (paper:616, 667-675); volume loss seeds×log(3M): `k^{10}·k^3=k^{13}`, `H^7·H^2=H^9` (paper:685-694). **13 = 10 (seeds) + 3 (radius)** | **Exponent-level (upstream).** Sets denominator 13 and log-power 9. Transfer does not re-derive it. |
| 1 | Scale solve | `oneThirteenthScale x=(1/2)x^{1/13}(log x)^{-9/13}`, `OneThirteenthScale:46-47`; `thirteen_power_mul_le:80-102`; `oneThirteenthThreshold_le_sqrt:167-203` | Need `Φ_{1/1024}(K)≤e^{x/2}`. Since `log(2K)+1≤log x+2≤2log x` (`log_add_two_pow_nine:154-163`, factor `512=2^9`), suffices `K^{13}(log x)^9≤x`, i.e. `K≲x^{1/13}(log x)^{-9/13}`. `(1/1024)·512·x=x/2` (`:194-199`) | **Exponent-level.** `1/13` and `-9/13` are born here. `1/2` is the `√n` reserve (constant). |
| 2 | Outer/inner split + threshold comparison | `scale_pos:416-417` (`K:=⌊scale x⌋`, `k:=K/b`); `compare:334-356` | `Φ_{C'}(k)≤Φ_{1/1024}(K)≤D63(K)`: from `bk≤K`, `1024C'≤b` get `C'k^{13}≤(1/1024)(bk)^{13}≤(1/1024)K^{13}` (`:344-351`, using `b≤b^{13}`), log-factor monotone (`:355`), `Φ_{1/1024}(K)≤D63(K)=⌈Φ_{1/1024}(K)⌉` (`TuranConflict:18019-20, 18052-54`) | Constant-level. `b=q` fixed (§2a). Role: decouple Config constant `C'` from ambient-fit constant `1/1024`. |
| 3 | Prefixes at outer scale; stage count | `sub203_hhost_discharge_host`, `Sub203HostPrefix:909-994`; `host_A1_203:849-897`; `stageCount_A1_refined`, `TuranConflict:18378-18448`; `Q63/D63`, `TuranConflict:18014-20` | `Z_i`=largest `2·D63(K)·Q63(K,x)^i` elements (`hostZ203:134-135`), `Q63=⌈4K^{29}(K⌈x⌉+1)⌉`. Maximal `t`: `2D·Q^t≤e^x<2D·Q^{t+1}` (`exists_stageCount203_host:768-842`). `log(2D63)≤x/2+2` (`log_two_mul_D63_le:18075-18103`), `log Q63≤100 log x` (`log_Q63_le:18145-18225`). Hence `t>(x/2-2)/(100logx)-1≥x/(400logx)`, weakened to **`t>x/(800 logx)`** (`host_A1_203`, `c≤1/800`) | **Exponent-level in form** (`x/logx`: `+1` main, `-1` loglog). Coefficient 800 constant-level (§2e). |
| 4 | Greedy rerun at block `k`; failure contradiction | `smaller_greedy:363-397`; `no_large:285-331`; `ssv_retained:31-252`; `absorb:256-283` | Rerun greedy with block `k=K/b` on the **same** `K`-prefixes (docstring `:360-362`). Success: `S`, `|S|=kt`, sum-free ⇒ `kt≤M(A)` (`:378-379`). Failure: near-bound transfers `K^{-29}→k^{-29}` (`:389-392`), `ThresholdData k X (Z i) d` via Sub47 (`:394-396`), contradicting `NoLarge C' k` since `Φ_{C'}(k)≤D63(K)≤|X|` (`:397`). `no_large`: SSV retained set `|X|≤691200a₀²k^{29}|X'|` (`ssv_retained:39,207-242`), odd-modulus Freiman embedding `N≤8Dd(k)^4|X'|+1`, density `1/(17Dd^4)` (`:296-314`), absorb `loss·k^{29}Φ_C≤Φ_{C'}` (`absorb:257`), Config at `C` (`:328`), pullback contradiction (`:329-331`) | Constant-level. `k^{29}`, `Dd^4`, `691200a₀²` are polynomial in `k`; absorbed by shifting `C→C+(loss+29)` because `k≤k^{13}h^9` and `k^{29}≤e^{29k}` (`absorb:262-277`). |
| 5 | Assembly to `x^{14/13}(logx)^{-22/13}` | `scale_pos:399-454` (internal `c=1/(1600b):411`, contradiction `:433-451`); `sub3_scaled_lower_bound_of_at_floor`, `OneThirteenthScale:570-592` | Contradiction: `2b·M<(1/800)Kx/logx<Kt≤2b·kt≤2b·M` using `K≤2bk` (`hrev:424-428`) ⇒ `M≥(1/(1600b))·K·x/logx` (`hfloor:433`). Floor: `K≥scale/2` (`half_scale_le_floor:111-115`) `=(1/4)x^{1/13}(logx)^{-9/13}`. Product: `x^{1/13}·x=x^{14/13}`, `(logx)^{-9/13}·(logx)^{-1}=(logx)^{-22/13}` (rpow algebra `hid:274-297`, `sub3_lower_bound_of_single:451-489`). Output constant `c₊=c_b/4` (`scale_pos:413`) | **Exponent-level assembly:** `14/13=1+1/13`, `-22/13=-(1+9/13)`. `/4` constant. |
| 6 | Sign + rational projection | `exists_int_host_transfer_uncond206`, `Sub206RationalProj:832-843`; `scale_real`, `Sub437:459-525`; `f_ratio233`, `Sub233Assembly:759-829` | Larger sign class `P`, `|P|=max(|A⁺|,|A⁻|)≥(n-1)/2`, `n≤2|P|+1` (`:839-841`); rational functional cleared of denominators: positive integer `B`, `|B|=|P|`, `M(B)=M(P)` exactly (`:837`, via `exists_int_host206:645-648`). `n/3≤|B|` (`hm3:494-500`) ⇒ `F(log|B|)≥F(log n)/4` (`f_ratio233:515`). Output `(c₊/4)F(log n)` | Constant-only (§2f). Projection exact; sign loss `→1` asymptotically. |
| 7 | Endpoint / minimisers | `endpoint:529-577`; `g787`, `Sub205Gdef:79-80`; `g787Real:143-144` | `scale_pos` at `C'=C+(loss+29)` (`:539`), `scale_real` (`:555,574`), integer minimiser viewed in ℝ via `ℤ↪ℝ` image + `hostMaxGen_image_eq` (`:548-570`). Final existential `c=c₊/4` (`:541`, **no further quartering**) | Constant-only. |

### 1.2 Reading of the genealogy

The main exponent decomposes as

```
14/13  =  1        +  1/13
          stage    scale (threshold exponent, upstream)
-22/13 = -(1)      -(9/13)
          stage    scale log-power (upstream)
```

Everything the *transfer* contributes to the exponents is the single factor
`x/log x` (step 3→5): `t ≍ x/log x` stages, each contributing a disjoint block of
size `k`. Everything else in transfer — `b`, floors, `800`, `1600`, the two `/4`s,
`k^{29}`, `Dd`, `691200a₀²`, `1/1024`, `D63` ceilings — only rescales constants
or the threshold constant `C→C'`. [Lean-checked lines in table; classification argued in §2–§3.]

Two distinct “13”s must not be conflated. (i) The threshold exponent `13` in
`Φ_C(k)` (upstream seeds+radius). (ii) The SSV constant `a₀=2^{36}(3/2)^{13}`
(`TuranConflict:19648`, `C1`) and doubling factor `(3k/2)^{13}` — these feed only
`loss=1382400a₀²` (`Sub437:254`) and `Dd(k)=2^{30}C2(k)^6(3k/2)^{13}`
(`TuranConflict:19657-58`, `C2≍k^{28}` so `Dd≲k^{181}`), i.e. constants/polynomials
absorbed at step 4. The transfer exponent denominator is (i) alone.

---

## 2. Bottleneck audit

### (a) `q>1024C'` — scaling? **Verdict: fixed constant; pure constant loss (very wasteful, but constant).**

In Lean, `b` is obtained once by `exists_nat_gt (1024*C)`, `scale_pos:406`, *before*
`A`/`x` are quantified (`:400-414`), instantiated at `C'=C+(loss+29)` in
`endpoint:539`. It depends only on the fixed Config constant — never on `x,K,k,A`.
Necessity: compare needs `C'k^{13}h_k^9≤(1/1024)K^{13}h_K^9`, i.e. roughly
`(K/k)^{13}≥1024C'`. The sharp requirement is therefore
`b ≥ (1024C')^{1/13}(1+o(1))` (the `h`-ratio tends to 1), whereas Lean takes
`b>1024C'` via the crude `b≤b^{13}` in `compare:345-348`. Waste factor in `b`
(and hence inverse factor in final `c`): `(1024C')^{12/13}`.
For the release values `C≈10^{110}`, `C'≈10^{110}` (loss `≈2.47×10^{32}`,
[Numerical] `results/run_log.txt`): needed `b≈4.9×10^8`, Lean `b>1.0×10^{113}`.
Enormous, but a constant. `b≥1`: `scale_pos:407-408`.

### (b) Block `k=⌊K/q⌋` floor loss. **Verdict: factor ≤2 in Lean, `1+o(1)` in truth; constant.**

`k=K/b` is Nat division (`:417`). Lean uses `kb≤K` (`hkb:423`) and
`K≤2bk` (`hrev:424-428`, via `K<(k+1)b` and `b≤bk`). Truth: `K=bk+r`, `0≤r<b`, so
`K/(bk)=1+r/(bk)≤1+1/k→1`. The factor 2 propagates only into `1600=2·800`.
Small-`k` pathology is excluded by enlarging `X0` so that
`(1+j+k₀)≤k` (`hk:420`, via `exists_thresholdB257` at `K₀=(1+j+k₀)b`, `:410`,
`Sub262AssemblyB:87-102`), which also gives `Big k` (`hbig:429`, def `:358`).

### (c) Threshold comparison slack. **Verdict: super-polynomial slack; harmless; convertible only into the constant factor in (a).**

[Paper proof] `log Φ_{C'}(k)/log Φ_{1/1024}(K) = 1024C'(k/K)^{13}(h_k/h_K)^9
≤1024C'/b^{13}` (using `bk≤K`, `h_k≤h_K`). With Lean `b>1024C'` this is
`<(1024C')^{-12}` — i.e. `Φ_{C'}(k)` is below `D63(K)` by a double-exponential-scale
margin in the exponent. Lean’s proof wastes: `C'≤(1/1024)b≤(1/1024)b^{13}`
(`compare:345-351`, factor `b^{12}`) and `h_k≤h_K` (`:355`; true ratio `→1`).
Ceiling slack `Φ_{1/1024}(K)≤D63(K)<Φ+1` (`Nat.le_ceil`) is additive 1.
None of this can be banked as exponent: the comparison is a one-sided inequality
feeding `NoLarge`; enlarging `k` until tight is exactly reducing `b` to
`b_min` in (a) — a constant factor `≈b/b_min` in `k` and in `c`.

### (d) `D63(K)=⌈Φ_{1/1024}(K)⌉` — is `1/1024` arbitrary? **Verdict: matched to the crude `512` bound; any fixed constant works; exponent-invariant by a cancellation.**

`D63` (`TuranConflict:18019-20`) is used three ways: (i) initial prefix size
`2·D63(K)` must fit in `A`; (ii) A2 needs `D63(K)≤|stageCandidate|`
(`Sub203:948-950`); (iii) compare’s RHS. The specific `1/1024` is forced *by Lean’s
crude estimate* `h_K^9≤512(logx)^9` (`log_two_mul_add_one_le`+
`log_add_two_pow_nine`), so that `(1/1024)·512·x=x/2` exactly in
`oneThirteenthThreshold_le_sqrt:194-199`, matching the `1/2` reserve in
`oneThirteenthScale:46-47` and giving `log(2D63(K))≤x/2+2`
(`log_two_mul_D63_le`, needed for the stage numerator in step 3).
True asymptotics at Lean’s scale: `h_K/logx→1/13` [Numerical], so
`log Φ_{1/1024}(K)/x → (1/1024)·2^{-13}·13^{-9} ≈1.1×10^{-17}` — the `x/2` bound is
loose by ~17 orders of magnitude in the *ratio* (a constant-factor looseness in
`logD`, hence in `t`’s numerator: factor ~2).
General `C₀`: fit needs `C₀K^{13}h_K^9≲x`; compare needs `q^{13}≳C'/C₀`.
Hence `K_max∝C₀^{-1/13}` and `q_min∝(C'/C₀)^{1/13}` cancel:
`k_max=K_max/q_min∝(C')^{-1/13}` independent of `C₀` (§3.3). Changing `1/1024`
redistributes constant between outer scale and ratio; exponent unchanged.

### (e) Stage count `t`: where `log log n` enters; can prefixes give more stages? **Verdict: `t=Θ(x/logx)` is the maximum for this shape; order forced by upward closure; only constants improvable.**

Origin. `x=log|A|`, so `logx=loglogn` for a minimiser. `t` is maximal with
`2·D63(K)·Q63(K,x)^t≤|A|=e^x`. Taking logs,
`t≈(x-log(2D63))/logQ63`. Lean bounds: numerator `≥x/2-2`
(`log_two_mul_D63_le`), denominator `logQ63≤100·logx` (`log_Q63_le`), giving
`(x/2-2)/(100logx)-1≥x/(400logx)` under `x≥400logx+8`
(`stageCount_A1_refined:18397-18428`), then weakened `400→800` in
`host_A1_203:888-897` (discharge hypothesis `c≤1/800`, `Sub203:916`; in
`scale_pos` supplied as `le_refl`, `:443`). **The `loglogn` denominator is
`logQ63`**: `Q63=⌈4K^{29}(Kx+1)⌉` is polynomial in `x` (since `K≤x`,
`oneThirteenthScale_le_x:118-135`), so `logQ63=Θ(logx)`.

Why `Q` must be that large (A2). The near-ambient requirement is
`|Z_i|≤(1+K^{-29})|X_{i,S}|` (`Sub203:941-944`), where the removed part satisfies
`|removed|≤(1+|S|)|Z_{i-1}|` (union bound over translates, `card_removed_le_mul203:530-534`,
cover `:673-687`). Writing `r=1+|S|`, `Q=|Z_i|/|Z_{i-1}|`, the needed inequality
`Q≤(1+K^{-29})(Q-r)` (`hkey:720-730`) is equivalent to
`Q≥r(K^{29}+1)=(1+|S|)(K^{29}+1)` (`hrK:649-672`; Lean ensures it via
`|S|<Kx` (`hSlt:636-648`, from the contradiction bound `|S|<cKx/logx`, `c≤1`)
and `Q63≥4K^{29}(Kx+1)` (`:587-602`)). So `logQ≳29logK+log(1+|S|)≥29logK`.
True size: `logQ63/logx→29/13+14/13=43/13≈3.31` [Numerical] (Lean bound 100:
factor ~30 of proof looseness, constant only).

Different prefix choice?
- *Decreasing (largest elements)* — forced. `PrefixFamily` requires upward closure
  (`TuranConflict:13251-13254`); a nested upward-closed family in a finite chain is
  uniquely the top-`m` sets (`hostZ203`, `Sub203:132-135`). Safety
  (`sumFreeWrt_union_of_stage:13333-13376`) uses exactly this: cross-sum `s+b>s`
  with `b>0`, so `s+b∈A` ⇒ `s+b∈Z_{i-1}` ⇒ `b∈Z_{i-1}-S` excluded.
- *Increasing (smallest elements)* — satisfies the opposite (downward) closure;
  both cross cases in `sumFreeWrt_union_of_stage` (`:13348-13368`) fail.
- *Random prefixes* — fail upward closure (a.s. for nontrivial sizes), hence fail
  the same safety lemma: some `s∈S`, `b∈candidate` can have `s+b∈A∖Z_{i-1}`
  undetected. Repairing by excluding all of `A-S` instead of `Z_{i-1}-S` inflates
  the removed bound from `(1+|S|)|Z_{i-1}|` to `~|S||Z_i|`, destroying A2.
  No exponent gain is available here; the order is dictated by the lemma, not a choice.
- *Schedule (sizes)* — the only freedom. Stage-dependent `Q_i` (see §3.4) has the
  same log-budget `ΣlogQ_i≤x-log(2D)` and the same order `t=Θ(x/logx)`; Lean’s
  uniform `Q63` already has the optimal asymptotic coefficient `43/13` (its
  *lower-bound proof* uses 100). **Answer to “is `t~x/logx` max?”: yes, in form,
  under axiom (S2′) `Q_i≥(1+|S_i|)(K^{29}+1)` (§3.1); unconditionally in shape,
  `Q_i≥2` already caps `t≤x/log2`.**

### (f) Sign-transfer `c₊/4`. **Verdict: constant-only, confirmed; asymptotically loss-free.**

`scale_real` (`Sub437:459-525`): rational projection is exact
(`hostMaxInt B=hostMaxReal P`, `Sub206:837`); only loss is `|B|=|P|≥(n-1)/2`
(`:840-841`), quantified as `n/3≤|B|` (`hm3:494-500`, using `|B|≥1`).
`f_ratio233` (`Sub233:759-829`) bounds `F(log|B|)≥F(logn)/4` via
`log|B|≥(logn)/2` (`log3≤2`, `:773-784`) and the crude `1/4≤(1/2)^{14/13}`
(`:806-812`; true value `0.474`). But `log|B|=logn-O(1)`, and
`F(y)=y^{14/13}(logy)^{-22/13}` is slowly varying, so the true ratio `→1`
([Numerical]: `0.998` already at `logn=400`). No exponent effect: `log|B|/logn→1`.

*Additional constant-only losses (for completeness).* SSV polynomial `k^{29}`
(`ssv_retained:39`) and density `Dd(k)^4` (`Config:21`, `Dd≲k^{181}`) are absorbed
by `absorb`’s shift `C→C+(loss+29)` (`:256-283`): any loss `exp(O(k))` would do.
`Big k` (`:358`) and the `640000≤x` threshold (`exists_thresholdB257`) only enlarge
`X0`. Final Lean constant (for the `b` chosen at `:406`):
`c_final = ((1/(1600b))/4)/4 = 1/(25600b)` — `scale_pos:411,413` then
`endpoint:541` applying `scale_real`’s `/4` exactly once. Existential, unspecified.

---

## 3. Improvements: quantified proposals and barrier

### 3.1 Shape axioms for the barrier [Conditional]

A transfer of *this shape* is one satisfying:

- **(S1) Config trigger.** A failure at block size `k` is contradictory only via
  `Φ_{C'}(k)=exp(C'k^{13}h_k^9)≤|X|≤|A|=e^x`, `C'>0` fixed, `h_k=log(2k)+1`.
  (Lean: `smaller_greedy:397` + `no_large`; `|X|≤|Z_i|≤|A|`.)
- **(S2) Prefix log-budget.** Nested `Z_0⊂…⊂Z_t⊆A`, `|Z_i|=Q_i|Z_{i-1}|`,
  `Q_i≥2`, `|Z_t|≤e^x`. (Lean: `Q63≥2`, `TuranConflict:18128-18135`.)
- **(S3) Greedy output.** Blocks of sizes `k_j` over a partition of the `t` stages
  give `M(A)≥Σ_j k_j t_j` on success (`smaller_greedy:378-379`,
  `greedy_or_stageFailure:13396-13400`); each `k_j` must satisfy (S1) for its
  failure branch to close.
- **(S2′) A2 strengthening (Lean’s proof).** `Q_i≥(1+|S_i|)(K^{29}+1)` where `K`
  is the outer (prefix) scale, `k_j≤K`. (Lean: `hrK/hkey`, §2e.)

### 3.2 Barrier theorem [Paper proof]

**Tier 1 (main exponent).** Under (S1)–(S3), `kt=O(x^{14/13}(logx)^{-9/13})`;
in particular `kt/x^{14/13+ε}→0` for every `ε>0`. So this shape cannot exceed
main exponent `14/13`.

*Proof.* (S1) gives `C'k^{13}h_k^9≤x`. The function
`k↦13logk+9logh_k` is increasing (`k>1`), and the constraint solves to
`logk≤(1/13)logx-(9/13)loglogx+O(1)`, i.e.
`k≤k*:=Θ(x^{1/13}(logx)^{-9/13})` (any `k≥ωk*`, `ω→∞`, violates (S1) eventually
since `h_k=(1/13)logx(1-o(1))` at the boundary). By (S2),
`2^t≤|Z_t|/|Z_0|≤e^x`, so `t≤x/log2`. By (S3) multi-block,
`Σk_jt_j≤k*Σt_j≤k*t`. ∎

**Tier 2 (loglog exponent).** Under (S1),(S2′),(S3),
`kt=O(x^{14/13}(logx)^{-22/13})`, matching Lean’s achieved order.

*Proof.* `x≥ΣlogQ_i≥t·29logK≥29t·logk` (using `K≥k`), so
`t≤x/(29logk)`. Maximise `k/logk` subject to `k≤k*`: increasing for `k>e`,
max at `k*` where `logk*=(1/13)logx(1-o(1))`. Hence
`t≤(13/29)(x/logx)(1+o(1))` and `kt≤O(x^{14/13}(logx)^{-22/13})`. ∎

**Sharpness.** Lean achieves `kt≥(K/(2b))·x/(800logx)` with
`K≥(1/4)x^{1/13}(logx)^{-9/13}` (§1, steps 3–5): same order as Tier 2, differing
only in constants. Hence both exponents are sharp *for this shape*.

### 3.3 Variable `q=q(K)`, `D63` constant, outer-scale `α` — all constant-level [Paper proof]

- **Growing `q=(logK)^β`:** `k=K/q`, `K≤K*≈x^{1/13}(logx)^{-9/13}` by the fit
  constraint on `D63(K)` (same calculation as (S1) with `1/1024` in place of `C'`).
  Output `(K/q)·t(K)`: main exponent stays `14/13`, loglog exponent worsens to
  `-22/13-β`. **Worse.**
- **Growing `q=x^γ`:** main exponent `14/13-γ`. **Worse.**
- **Minimal feasible `q`:** compare needs `q^{13}≥1024C'(h_k/h_K)^9→1024C'`,
  a constant `q_min=(1024C')^{1/13}(1+o(1))`. Any `q≥q_min` works; smallest is best.
  Lean’s `q>1024C'` (§2a) is safe overkill.
- **`D63` constant `C₀` varied:** §2d cancellation — `k_max` invariant.
- **`α=logD63(K)/x` optimisation:** `K∝α^{1/13}x^{1/13}(logx)^{-9/13}`,
  `t∝(1-α)x/logQ`, product `∝α^{1/13}(1-α)`, maximised at `α=1/14`
  (value `0.758` vs `0.474` at Lean’s crude `α=1/2`: factor `1.60`)
  [Numerical]. Against Lean’s *true* `α≈1.12×10^{-17}` at its `K`, enlarging `K`
  by `≈16×` reaches `α=1/14` — a constant gain requiring a sharper
  `h_K≲(1/13)logx` estimate in place of `h_K≤2logx` in
  `oneThirteenthThreshold_le_sqrt`. Constant only; Lean rework noted, not needed
  for exponents.

### 3.4 Stage-dependent `Q_i`, two-level blocks, restarts [Paper proof]

- **Stage-dependent `Q_i≈(1+k(i-1))(k^{29}+1)`** (only greedy `S_i`, `|S_i|=k(i-1)`,
  instead of all `S`): budget
  `ΣlogQ_i≈t·29logk+Σlog(1+k(i-1))≈t[29logk+log(kt)-1]≤x`.
  At optimum `29logk+log(kt)≈(29/13+14/13)logx=(43/13)logx` — identical to uniform
  `Q63`’s true coefficient. Gain: proof constant (`100→43/13`, factor ~30 in `t`’s
  lower-bound coefficient), **no form change**. Even dropping the `K^{29}` factor
  (`r=0` near-precision) leaves `logQ_i≥log(1+|S_i|)`, and `|S_i|` grows to `kt`,
  so `t≈x/log(kt)=Θ(x/logx)` still. Relaxing the near-precision `29→r(x)→0` would
  require reworking SSV (`C2~k^{28}`, retention `k^{29}`, `hdle`) and at best
  improves the loglog power `−22/13→−9/13`, never the main exponent.
- **Two-level blocks `k₁≫k₂`:** by (S3), `k₁t₁+k₂t₂≤k_max(t₁+t₂)≤k_max·t_max`.
  Optimum is single-level at `k_max`. Any `k_j>k*` fails (S1): its failure branch
  is not contradictory, so those stages contribute nothing provable.
- **Multi-scale restarts:** if restarts keep candidates disjoint and adjoinable
  (the two properties `sumFreeWrt_union_of_stage` needs), they merge into one
  nested family and Tier 1/2 apply to the total stage count. If they don’t, a new
  safety lemma is needed (open; not a quantified improvement). Geometric scale
  sequences are anyway dominated by their largest term.

### 3.5 The only main-exponent lever: upstream threshold exponent [Paper proof]

For a threshold `exp(Ck^Eh^F)` in place of `Φ`, the same transfer gives
`x^{1+1/E}(logx)^{-(1+F/E)}` (scale `x^{1/E}(logx)^{-F/E}` times stage factor
`x/logx`). With `F=9`:

| `E` | 13 (now) | 12 | 11 | 10 | 6 | 3 |
|---|---|---|---|---|---|---|
| main exponent `1+1/E` | 14/13≈1.077 | 13/12≈1.083 | 12/11≈1.091 | 1.100 | 7/6≈1.167 | 4/3≈1.333 |
| loglog power `-(1+9/E)` | -22/13 | -7/4 | -20/11 | -19/10 | -5/2 | -4 |

15/13 would require `E=13/2`. Improving `E` means improving the 569 accounting
(seeds `k^{10}` = steps `k²`×fresh-rank `k⁸`; radius `k³`), i.e. work inside the
Config proof — outside transfer. (Cf. paper refs: Beker `1/68`, Zhi `1/36` are
different threshold exponents by different Config inputs, paper:931-943.)

**Conclusion (§3).** Within the Sub437 transfer shape, 14/13 (and `-22/13`) are
forced. All identified improvements are constant-factor (the largest being the
`b`-choice in §2a). A better main exponent requires a better Config threshold
exponent `E<13`.

---

## 4. Cross-check: release paper §14 vs Lean

Method: every quantitative claim in paper §14 (candidate lines 717–891) checked
against canonical Lean lines. Paper §14 line citations to Lean were themselves
spot-checked (all exact in canonical tree, including `TuranConflict:9802, 13251,
13258, 13333, 13381, 13396`).

| Paper claim (candidate line) | Lean | Verdict |
|---|---|---|
| `a₀=2^{36}(3/2)^{13}`, `ℓ=1382400a₀²` (`loss`) :729-730 | `Sub69MdblBound.C1`, `TuranConflict:19648`; `loss`, `Sub437:254` | ✓ exact |
| `NoLarge` at `C₁=C+(ℓ+29)`, `Φ_{C₁}(k)≤|X|` impossible :731-735 | `NoLarge:26-28`; `no_large:285`; `absorb:257-258` | ✓ |
| `q>1024C₁` fixed, Lean `b` at `:406` applied at `C₁` :736-737 | `scale_pos:406`; instantiated `endpoint:539` | ✓ |
| `K=⌊½x^{1/13}(logx)^{-9/13}⌋` :738-740; `k=⌊K/q⌋` :741 | `oneThirteenthScale:46-47`; `scale_pos:416-417` | ✓ |
| `Big k`: `115200a₀²≤k` via `exists_thresholdB257` :742-745 | `Big:358`; `hbig:429`; `Sub262:87-102` at `scale_pos:410` | ✓ |
| `qk≤K≤2qk` :746 | `hkb:423`, `hrev:424-428` | ✓ |
| `compare`: `Φ_{C₁}(k)≤Φ_{1/1024}(K)≤D63(K)` :748-752 | `compare:334-356`; `threshold_le_D63`, `TuranConflict:18052-54`; `D63:18019-20` | ✓ |
| Prefixes `hostZ203(K,A)`, upward-closed top sets; `Kt>(1/800)Kx/logx` :754-765 | `hostZ203:134-135`; `PrefixFamily`, `TuranConflict:13251-54`; A1 `Sub203:935-937` at `c=1/800` | ✓ |
| Near bound `(1+K^{-29})`, `D63(K)≤|X_{i,S}|` :767-770 | discharge `:941-950`; `stageCandidate`, `TuranConflict:13258-59` | ✓ |
| Safety via positivity/upward closure :773-780 | `sumFreeWrt_union_of_stage`, `TuranConflict:13333-13376` | ✓ exact |
| Greedy rerun at `k≠K`; `kt≤M(A)`; `k`-near bound; `ThresholdData` via Sub47 :782-796 | `smaller_greedy:360-397` (docstring `:360-362`); `greedy_or_stageFailure:13396`; near transfer `:389-392`; Sub47 `:394-396`; conflict pair `exists_conflict_pair...:13381-13390` (paper paraphrase “every `k`-subset has a pair” matches `:13384-85`) | ✓ |
| SSV retained: `|X|≤691200a₀²k^{29}|X'|`, `|X'+X'|≤Dd|X'|`, diagonal `2z∉Y` :799-804 | `ssv_retained:31-40` (factor: `115200·6=691200`, `:217-242`) | ✓ exact |
| Embedding: `|X''|≥|X'|/2`, `N≤8Dd^4|X'|+1`, density `1/(17Dd^4)` :805-811 | `exists_odd_N_and_embedding`, `TuranConflict:9802-9807`; `no_large:296-314`; `Config:21` | ✓ |
| Absorb chain `ℓk^{29}Φ_C≤Φ_{C₁}≤|X|≤ℓk^{29}N`, `ℓ=2·691200a₀²` :811-815 | `absorb:256-283`; `|X'|≤2N` via `:323` (`hcard`, `hX''card` :9806) | ✓ |
| `2qM<(1/800)Kx/logx<Kt≤2qkt≤2qM` ⇒ `M≥(1/(1600q))Kx/logx` :825-831 | `hlt':435-438`, `ha1:448`, `hbad/nlinarith:448-451`; `c=1/(1600b):411` | ✓ |
| Floor `K≥¼x^{1/13}(logx)^{-9/13}`; conversion to `(c_b/4)x^{14/13}(logx)^{-22/13}` :832-837 | `half_scale_le_floor:111-115`; `sub3_scaled_lower_bound_of_at_floor:570-574`, applied `scale_pos:453-454` | ✓ |
| `c₊` = `scale_pos` output (`⟨c/4,…⟩:413`), first `/4` :838-843 | `scale_pos:413` | ✓ |
| Sign/projection: `|P|≥(n-1)/2`, `M(P)≤M(A)`, exact integer `B` :847-856 | `Sub206:832-843` (`:837-841`), `exists_int_host206:645-648` | ✓ |
| `n/3≤m`, `logn-2≤logm`, `F(logm)≥F(logn)/4`, second `/4` :857-864 | `hm3:494-500`; `hlogm_ge:507-512`; `f_ratio233:515` (`Sub233:759-829`); `scale_real:465-467` | ✓ |
| Final `c=c₊/4`, **no `c₊/16`**; cast `ℤ→ℝ`; `N₀=⌈exp(X₀+2)⌉` :866-882 | `endpoint:539-543,548-577` (`refine ⟨c/4,…⟩:541` with `c` from `scale_pos`) | ✓ (Phase-4 fix verified present; no other quartering) |
| §15: `14/13=1+1/13`, `-22/13=-(1+9/13)`, bare `(logn)^{14/13}` not claimed :894-911 | §1 above | ✓ |

**Mismatches found: none material.** Notes (non-issues / bookkeeping):
1. Paper’s §14 begins at candidate line 717, not ~651 as estimated in the task
   (lines 651–702 are §12/§13, Config accounting — checked above for the
   `13=10+3` genealogy, which matches paper:609-694 and the “heart of the
   exponent” remark at paper:92-96).
2. Paper cites `Independent787.every_host` (`Audit787.lean:12`, paper:885-889):
   that file exists only in the release candidate (`source/Audit787.lean:12-45`,
   verified) and is absent from the canonical progress tree — a release-only
   wrapper, not a §14 transfer discrepancy. `endpoint_unconditional569`
   (`Sub569Step:1877`, cited paper:884) verified in canonical tree.
3. Naming only: paper `q`/`C₁`/`a₀`/`ℓ` = Lean `b`/`C+(loss+29)`/`C1`/`loss`;
   paper explicitly flags the `b` identification (:737).

---

## 5. Summary verdicts

| Question | Verdict |
|---|---|
| Where does 14/13 come from? | `1` (stage factor `x/logx`, transfer) `+1/13` (scale from threshold exponent 13 = seeds 10 + radius 3, upstream). `-22/13=-(1+9/13)` likewise. (§1) |
| Exponent-level vs constant-level losses | Exponent-level: threshold `(13,9)` (upstream), stage factor `x/logx`. Everything else constant-level, incl. `q`, floors, `1/800`, SSV `k^{29}`/`Dd^4`, both `/4`s. (§1-2) |
| Can variable `q`, `D63`, floors, prefix order/schedule, two-level blocks improve main exponent? | **No** — barrier Tier 1/2 (§3.2); each variant quantified in §3.3-3.4, all constant or worse. |
| Concrete improvement path? | Constants only: `b→(1024C')^{1/13}` (factor `(1024C')^{12/13}` in `c`), `logQ` proof 100→43/13, `α→1/14` scale enlargement ~16×, `400→800` undo, `f_ratio` 1/4→~1. Main exponent improves only via Config threshold `E<13` upstream (§3.5). |
| Paper §14 vs Lean | No material mismatch; constants `ℓ, 691200, C₁=C+loss+29, D63` and `c₊/4` (no `/16`) all verified (§4). |

Label: genealogy + bottleneck audit = [Lean-checked] (source reading) +
[Paper proof] (§3 barrier/optimisation); numerics = [Numerical]. No Lean build
was run (per instructions); no new Lean claim is asserted.
