# Round 2 Track R2-B — Attacking the Config threshold exponent E=13

Date: 2026-12-15. Folder: `experiments/next-2026-12-15/round2-threshold/`.
Companion: `EXPERIMENT.md` (same folder). Script: `scripts/constants_check.py`,
output `results/run_log.txt` (exit 0).

**Status labels.** [Lean-checked] = statement read verbatim in the canonical
tree `erdos-787-progress/proofs/analytic/Erdos787Analytic/` (no build run;
line numbers are canonical-tree lines). [Paper proof] = complete mathematical
argument in this note. [Numerical] = `results/run_log.txt`. [Conditional] =
stands only under the named architecture (§5.1). No Lean was built or modified
(per instructions); frozen releases and canonical proofs untouched.

**Sources read.** Canonical `AGENTS.md`, `CURRENT_STATUS.md`;
release-candidate paper `paper.md` §§12, 15 (read-only, lines 575–655, 822–838);
overnight `STATUS.md` §§5, 8 (checked: they concern the restricted-chain
Fourier/Capacity programme and Chang/intermediate-D* inputs — no Config-threshold
lever; see §7.4); Track 9 `TRANSFER.md` (read in full; its §3.5 is the premise of
this track: `exp(Ck^E h^F)` ⇒ `g`-exponent `1+1/E`, only upstream lever);
frozen Lean `Sub569Num.lean`, `Sub569Step.lean`, `Sub569Carrier.lean` (full
relevant parts) plus the upstream lemmas they call (`Sub435Gram435`,
`Sub441GraphInd`, `Sub457Iter`, `Sub440Config`, `Sub562Rowcarrier`,
`Sub569Trim/Select/Grid/Row/Cost/Increment/Iter/Terminal/Orbit` via Carrier,
`Sub569UyarWindows`, and the cited parts of `Sub569UyarLocal`,
`Sub565Weighteddef`, `Sub446Cor`).

---

## 0. Verdict (one paragraph)

**E=13 is intrinsic to the frozen 569 proof architecture.** No parameter
revision *within the named frozen lemmas* reduces E below 13 [Conditional
barrier, §5]. The exponent decomposes as

```
E = (steps + fresh) + (steps + per-step-radius) = (2+8) + (2+1) = 13,
```

and each component is forced by a named lemma: steps `k²` by `d₀=9216k²`
(`gram_k`/`weighted_pivot`, §2 — exponent-sharp by a Rademacher example) feeding
`δ_min`/`η` through the lift premise; fresh `k⁸` saturated by *all three*
branches (C2: `s²/ε`; G2k: `s²·L₂·r²/ε` with `R=2k` forced by Hölder; Row:
`(r/ε)²p'²` — reroutable to `k⁶` via `increment569`, §3.5, but the maximum is
unchanged); per-step radius `k¹` by `2k` separated scales (`graph_scale_family`)
and by the G2k `−log ν` term (`R=2k`). Every attack suggested in the brief was
quantified: most are **constant-only** (sharper `hpow`/p coefficient, gram
constant `144→~6`, scales `2k→(1+o(1))k`, smoothing `10⁵→~3·10⁴`, `η` constant,
volume `C=10¹¹⁰`); arithmetically `d₀~k^a` would give `E=2a+9` (so `a=3/2`
⇒ `E=12` ⇒ `13/12`), but `a<2` breaks the pivot term bound `1/(2k)` and no
replacement argument is proved here. The *only* conceivable opening is a new
collective pivot lemma with a weakened `Z` target (§6) — outside this
architecture, unproved, and not a parameter revision.

---

## 1. Genealogy ledger — every factor, with Lean refs

Notation: `k≥9216` [Lean-checked: `one_step569` hypothesis `hk`,
`Sub569Step.lean:129`; `k0:=9216`, `Sub569Carrier.lean:25`],
`H=H569 k=1+log(2k)` (`Sub569Num.lean:27`), `L=L569 k=4000H` (`:29`),
`d₀=d0569 k=9216k²` (`:31`, `rfl`-equal to `d497`, `Sub562Rowcarrier.lean:123`),
`p=p569 k=2⌈500000·k·L⌉₊` (`Sub569Num.lean:33`),
`Δmax=10⁶²k⁸H⁶` (`:35`), `α₀=1/(17(Dd k)⁴)` (`:38`),
`log(2/α₀)≤L` (`log_alpha0_le:136`, via `log_Dd_le181_498`,
`Sub565Weighteddef.lean:507`: `log Dd≤181log k+710`).
Config: odd `N`, `|S|/N≥α₀`, `N≥exp(10¹¹⁰k¹³H⁹)` ⇒ k-configuration
(`Sub569Step.lean:138` threshold hypothesis; `Sub569Carrier.lean:371,422`).

### 1.1 One-step parameters [Lean-checked]

| Parameter | Frozen value | Where | k-exp | H-exp |
|---|---|---|---|---|
| scale `λ` (`lam569`) | `dens/(10⁹·d₀·Rp)`, `Rp=max(rank paired,1)` | `Sub569Step.lean:32–35,325` | — (log only) | `log(2/λ)≤3900H` (`:340`) |
| slack `η` | `dens/(100000·d₀)` | `Sub569Step.lean:156` | `δ=η/dens~k⁻²` | 0 |
| `ε_C` (C2) | `1/(32d₀)` | `Sub569Num.lean:40` | `k⁻²` | 0 |
| `s_C` | `d₀(p+1)` (nat `9216k²·(p+1)`) | `:42,474` | `k³` | `H¹` |
| `ε_G` (G2k) | `1/(32k)` | `:44` | `k⁻¹` | 0 |
| `s_G` | `kp` | `:46,495` | `k²` | `H¹` |
| `ε_row` (Row eff.) | `1/(16d₀)` (=`eps497/16`) | `:48`; Step `:862` | `k⁻²` | 0 |
| `p` | `2⌈500000kL⌉₊` | `:33`; `p569_ge:227` (`≥10⁶kL`), `p569_le:235` (`≤10¹⁰kH`) | `k¹` | `H¹` |
| smoothing `r` | `smoothingLength ν=⌈log₂(2/ν)⌉₊` | `Sub569UyarLocal.lean:8483` | C2/Row `H`; G2k `kH` | (§3.6) |
| `R` (grid rows) | C2 `R=2`; G2k `R=2k` | `Sub569Terminal.lean:30–31` | G2k `k¹` | 0 |

### 1.2 Per-branch fresh-rank charges [Lean-checked; arithmetic in `results/run_log.txt` §1]

`newRank(L₁,L₂,ε,s,r)=⌈10¹⁰s²L₁L₂r²/ε⌉₊+1` (`Sub569Cost.lean:10`), charged by
`rank_le:35` via `sift_log:13`; used by `increment569`
(`Sub569Increment.lean:94–109`, hypotheses `8log(32/ε)≤sε:103`, shifted moment
`htest:104`) and `grid_gain569` (`Sub569Grid.lean:95–116`, `hs':105`,
`hcost:106`, `L₂=L+RL:113`).

- **C2** `(R,s,ε)=(2,d₀(p+1),1/(32d₀))`, `L₂≤3L`, `r≤10⁵H`:
  `s²:k⁶H² · L₁L₂:H² · r²:H² · 1/ε:k²` = **`k⁸H⁶`**, interior `576·10⁵⁹=5.76·10⁶¹`
  vs `Δmax=10⁶²` (margin ×1.74) [Lean: `newRank_C2_le_smooth`,
  `Sub569Num.lean:522`, bound at `:550`; `smooth_C2:732`].
- **G2k** `(R,s,ε)=(2k,kp,1/(32k))`, `L₂≤(2k+1)L`, `r≤10⁵kH`:
  `s²:k⁴H² · L₂:k¹H¹ · r²:k²H² · 1/ε:k¹ · L₁:H¹` = **`k⁸H⁶`**, interior
  `1536·10⁴⁶` [Lean: `newRank_G2k_le_smooth:573`, bound `:605`; `smooth_G2k:753`].
- **Row (frozen)** `momentRankBudget≤10⁹(r/ε)²p'²L²`
  (`momentRankBudget_le`, `Sub569UyarWindows.lean:141–146`; Step application
  `Sub569Step.lean:1053–1082`): `(r/ε)²:k⁴H² · p'²:k⁴H² · L²:H²` = **`k⁸H⁶`**,
  interior `256·10⁵³`. Here `p'≤2·10⁹k²H` (`Sub569Step.lean:1016`, `hp'le2`, via
  `log(2|D|/|C|)≤4100H:923`) and `r/ε≤2·10¹⁰k²H` (`:1019`).
  *(Paper §9 warning, verified: Num's `rowRank_le_smooth`
  `Sub569Num.lean:680` assumes the stronger `p'≤10⁶k²H` and is non-load-bearing;
  Step proves its own `p'` bound. See §3.5 for a reroute giving Row `k⁶H⁶`.)*

### 1.3 Iteration, radius, volume [Lean-checked]

- Gain floor `δ_min=1/(100000d₀)` (Step conclusion `:142`; `StepHyp569`,
  `Sub569Iter.lean:43–57`). Branch gains: immediate `1+θ` (`θ=1/(100000d₀)`),
  Row `1+1/(64d₀)`, C2 `1+1/(128d₀)`, G2k `1+1/(128k)` (Step `:1125,1364,1687`;
  lift `1+ε/4`, `Sub569Row.lean:96`).
- Steps `t≤(2/δ_min)·log(1/α₀)≤200000d₀·4000H=7.3728·10¹²k²H≤10¹³k²H`
  (`Sub569Iter.lean:146–167` `numeric569`/`t_le_stepcap569`; margin ×1.356,
  tightest frozen margin). ⇒ **steps `k²H¹`** (S=2).
- Seeds `≤1+t⌈Δmax⌉≤10⁸⁰k¹⁰H⁷` (`Sub569Iter.lean:191`): **seeds `k¹⁰H⁷`** (S+F).
- Per-step `−log` radius `≤10⁶kH` (Step conclusions `:143–144`): dominant
  `−log r_i≤2k·log(2/λ)≤9000kH` (`Sub569Step.lean:351–375`, `hlogri`, from
  `graph_scale_family` at `2k` scales `:349`); G2k `−logν≤(2k+2)·log(2/dens)+…`
  (`:1690–1742`); mixing `2log(400Rp)`, lift denominator `log(1.6·10⁸rRp³(2d+1))`
  (`:1134–1221` Row, `:1743–1813` Grid, `:1843–1853` immediate). Total
  `−log r≤10²⁰k³H²` (`Sub569Iter.lean:223`): **radius-log `k³H²`** (S+P, P=1).
- Volume loss `seeds·log(3M)≤10¹⁰²k¹³H⁹` (stated `10¹⁰⁵`)
  (`volume_loss_bound`, `Sub569Carrier.lean:205–246`, product at `:234`;
  `log(3M)≤10²²k³H²:153`). Threshold `10¹¹⁰` ⇒ `|carrier|≥exp(6k²L)`
  (`carrier_large569:362`). **E=10+3=13, H-exp=7+2=9. Coefficient only.**

---

## 2. Seeds side I — provenance of `d₀=9216k²` (the `k²` in steps and C2/Row)

### 2.1 Where `9216k²` is *defined* vs *used*

`discNorm442` itself (`Sub446Cor.lean:334`) contains no `ε`. The tolerance
`eps497 k=1/d497 k`, `d497 k=9216k²` is an abbrev (`Sub562Rowcarrier.lean:123–126`)
described there as “the Row tolerance denominator of `two_sided438`”. It enters
the 569 route at exactly three places:

1. **Trim.** `trim_dichotomy497` (`Sub562Rowcarrier.lean:295–403`): kept mass
   `≥(1−1/(10000d))|X'_i|` or bad carrier `≥|X'_i|/(10000dk)`, rows
   `<1−eps497`. **The proof uses only `η:=1/(10000d)>0` and the `≤k` pigeonhole
   over `j>i` (`:384–403`) — it is valid for every `d>0`, in particular for
   `d'=k^a·const` with any `a≥0`.** Carried into 569 as `Kept`/`Bad`/`trim569`
   (`Sub569Trim.lean:13–24`).
2. **Terminal Row test.** Kept rows give `discNorm442≥1−eps497`
   (`disc_eq_weighted497:230`, `kept_row497:410`), i.e. in kernel form
   `hrow` of `terminal_Z455` (`Sub457Iter.lean:398`) and `two_sided438`
   (`Sub441GraphInd.lean:871–873`):
   `1−1/(9216k²)≤E_y F_ij(x,y)`.
3. **Pivot.** `pivot_term_abs_le438` (`Sub441GraphInd.lean:772–795`) →
   `weighted_pivot` (`Sub435Gram435.lean:326–360`) → `gram_k:116–128` →
   `gram_shortcut:61–66` (general `d`).

Downstream of (1), *nothing* forces `a=2`: if `d₀` were replaced by `d'=k^a`
in a new proof, the Bad carrier fraction `1/(10000d'k)` *grows* (better for the
Row log-ratio `log(2|D|/|C|)≤log(40000d'K/dens)=O(H)`, Step `:923–957`, for any
polynomial `d'`), the Kept factor `1−1/(10000d')` stays `≥1/2` for `d'≥1`
(Step `hfac_half:460`), and the collision margin `hdom` (`Sub569Terminal.lean:45`,
discharged in Step `:621–670` from `m_min=⌈exp(4k²L)⌉:507` and
`gammaProd438≥exp(−2Lk²):591`) does not mention `d₀` at all. **The sole blocker
is (2)+(3).**

### 2.2 The pivot chain and why `9216=(12·8)²` [Paper proof from Lean-checked statements]

`gram_shortcut` (any `0<d`, even `p`): row means `≥1−1/d` and
`U₂,_{d(p+1)}(F)≤2^{p+1}` ⇒ `U₂,p(F−1)≤(144/d)^p` (`Sub435Gram435.lean:61–112`;
scalar core `:16–40`, constant from `3^{p+1}·(1+2^{p+1})≤12^{2p}` at `:102–110`).
`gram_k` specialises `d=9216k²`: `(144/d)^p=(1/(64k²))^p=(1/(8k))^{2p}` (`:114–128`),
i.e. centred norm `C:=U^{1/(2p)}≤1/(8k)`.
`weighted_pivot`|`tilt` (`:250–322`) + `one_pivot:172–218` then give each
telescoping term `≤2·C·G^m≤2·(1/(8k))·2=1/(2k)` (`:358–360`), exactly the bound
`pivot_term_abs_le438` needs (`≤1/(2k)`, `Sub441GraphInd.lean:795`), so that the
sum over `|A|≤k` terms is `≤Z_A/2` and `Z_I≥Z_A/2≥2^{−|I|}`
(`:1017–1054`, `hdiff`). Hence, *within these lemmas*:

```
need  12/sqrt(d)  ≤  1/(8k)    ⟹    d ≥ 9216 k².        (★)
```

Sharpening constants (large `p`): `3^{p+1}(1+2^{p+1})≤12·6^p` [Numerical §4],
so `C≤12^{1/(2p)}·sqrt(6/d)`; with the sharp `G=2^{1/(2k)}` already chosen in
`pivot_term_abs_le438` (`G^m≤√2`, `Sub441GraphInd.lean:804–828`) instead of
`G^k≤2`, (★) improves to `d≳192–404·k²` depending on `p` [Numerical §4].
**Exponent `2` unchanged.**

### 2.3 Sharpness: `C≳c/√d` is best possible for `gram_shortcut` [Paper proof]

Let `X=Y={±1}` uniform, `u,v` the coordinate signs, `F(x,y)=1+δu_xv_y`,
`δ²=c/d` with `c=(log2)/2` (`δ<1` for `d≥1`, so `F∈[0,2]`, `B=2`).
Row mean `E_yF=1≥1−1/d` ✓. `Gram_F(x,x')=1+δ²u_xu_x'`, so
`U_{2,s}(F)=((1+δ²)^s+(1−δ²)^s)/2≤exp(sδ²)=exp((p+1)c)=2^{(p+1)/2}≤2^{p+1}`
for `s=d(p+1)` ✓ (the C2 hypothesis at parameter `d`).
Centred: `J=δu_xv_y`, `Gram_J=δ²u_xu_x'`, `U_{2,p}(J)=δ^{2p}` (`p` even), so
`C=δ=sqrt(c/d)≈0.589/√d` [Numerical §5]. Thus *no* implication of
`gram_shortcut`'s shape can give `C=o(d^{−1/2})`: the `d^{−1/2}` is attained.
Combined with the pivot's need `C≲1/k`, `d≳k²` is forced **for any proof that
bounds the centred moment via (Row + uncentred high moment) and then applies
`weighted_pivot` termwise**. (A collective bound avoiding `U_p(J)` altogether is
§6 — a new lemma, not a parameter change.)

### 2.4 Consequence for steps (`δ~k^{−3/2}` etc.)

With `d₀~k^a`: `ε_C~1/d₀` (§3.3), lift premise `(1−ε_C/8)dens≤|E|/|B|`
(`Sub569Row.lean:91`, used Step `:1095,1675`) vs selected density
`≥dens(1−8θ−1/(10000d₀))` forces `θ=η/dens≲1/d₀` [Numerical §8: sharp
`θ≤1/(2102d₀)`, frozen `1/(100000d₀)`]. Hence `δ_min≍1/d₀`, steps `~k^aH`,
and arithmetically [Numerical §2]

```
F = max(3a+2 [C2], 4a [Row old] / 3a+2 [Row new], 8 [G2k]) = 8  (a≤2),
E = (a+F)+(a+1) = 2a+9:   a=3/2 ⇒ E=12 (13/12),  a=1 ⇒ E=11,  a→0 ⇒ E=9,
```

with H-exponent `9` unchanged. **But every `a<2` violates (★):** the pivot
term bound becomes `θ_term~k^{−a/2}`, the `≤k`-term sum `~k^{1−a/2}→∞`, and
`two_sided438`'s conclusion `2^{−|I|}≤Z_I` is not delivered by the frozen
lemmas. This is the precise breaking point; no downstream trim/collision
obstruction exists (§2.1).

---

## 3. Seeds side II — fresh rank `k⁸` per branch

### 3.1 `p` and `hpow`: coefficient attack, exponent forced

`hpow569` (`Sub569Num.lean:249–281`) proves `((4e^L)^k)^3≤2^p` from
`p≥10⁶kL` using `log4≤2`, `log2≥0.69`. Sharp need:
`p≥3k(L+log4)/log2`, coefficient `3/log2≈4.328` per `kL` [Numerical §9] —
a `2.3·10⁵`× constant improvement is available (plus `p569_le`'s `10¹⁰` vs the
definitional `4·10⁹kH`). **Exponent `p~k¹H¹` is forced** by `hpL`
(`((4B)^k)^3≤2^p`: `Sub569Terminal.lean:42`, `Sub441GraphInd.lean:776,869`),
which comes from the tilt cost `L^{3k}≤2^{kp}` with `L=(4B)^k`
(`Sub435Gram435.lean:343–351`): `B=γ⁻¹` can be `e^L` in the worst case
(`γ≥dens/2≥e^{−L}/2`, Step `:574–581`), so `p=Ω(kL)=Ω(kH)`. Reducing the
`log4` crudity changes nothing exponent-wise. `p` enters `s_C,s_G`
*quadratically* in `newRank`, so all `p`-coefficient savings are squared in
`Δmax`'s coefficient — still coefficient-only.

### 3.2 C2: `s_C=d₀(p+1)`, `ε_C=1/(32d₀)`

`s_C` is not a free gain parameter: it is the order of the terminal C2 test
(`Sub569Terminal.lean:61`, `Sub457Iter.lean:401`), fixed by `gram_shortcut`'s
hypothesis `U_{2,d(p+1)}` (§2.2). In the gain, `grid_gain569` requires
`sifting: 8log(32/ε)≤sε` (`Sub569Grid.lean:105` via `increment569:103`) and
`cost: 2|D|(1+ε)^s≤|X|(2^{p/2}−1)` (`:106`, discharged Step `:1442–1513` using
`|D|/|X|≤8e^L` and `(1+ε)^s≤exp(sε)`, `sε≤p/16`). Hence
`ε_C≤(0.347p)/s_C≈0.347/d₀` [Numerical §12] (frozen `1/(32d₀)`, ×11 slack):
`1/ε_C≳d₀~k²` is forced *given* `s_C`. Charge: `s_C²·(1/ε_C)~k⁶·k²=k⁸` (§1.2).
A smaller `s_C` in the gain alone is useless: the terminal failure only
supplies the moment at order `s_C` (downgrading the order loses
`exp(−L(s−s'))≫2^{p/2}`, §6.2 remark), and a smaller terminal `s_C` is exactly
`a<2` in §2.4.

### 3.3 G2k: `(R,s)=(2k,kp)` — Hölder barrier [Paper proof]

`one_pivot` (`Sub435Gram435.lean:172–218`) applies `power_holder:132–164` to
`a` (centred pivot block) in `L²` and `b_i` (`i< m≤k` non-pivot edges) in
`L^{2k}`: `1/2+m/(2k)≤1`. The shared-factor moment identity
(`ConditionedGraphPair.lean:788–807`, used `one_pivot:211–215`) turns
`E|b_i|^{2k}` into `U_{2k,kp}(K_i)` — `R=2k` rows, `s=kp` columns (`k` outer
blocks × `p` inner). `tilt:250–322` then needs the outer exponent `k`
(mass_pow at `p`, then at `k`), giving cost `2^{kp}` matched by `hpL`
(§3.1). `pivot_term_abs_le438` packages this as `G=2^{1/(2k)}`
(`Sub441GraphInd.lean:804–835`); `terminal569`'s G2k test is exactly `≤2^{kp}`
(`Sub569Terminal.lean:62`).

**Barrier.** Any Hölder allocation `a∈L^{r_a}`, `b_i∈L^R` (`m≤k` factors)
needs `1/r_a+k/R≤1`, so `R>k` for finite `r_a`, and `R≥2k` for the frozen
`r_a=2`. Sharpness: on a two-point space with `P(1)=q`, `a=b_i=t·1_{1}` gives
`E[a∏b_i]/ (‖a‖_{r_a}∏‖b_i‖_R)=q^{1−1/r_a−m/R}→∞` as `q→0` whenever
`1/r_a+m/R>1` [Paper proof]. So `R=k^a, a<1` is impossible for *any* such
factoring, and even an `r_a>2` redesign keeps `R=Θ(k)`, `s=kp`, `ε_G=Θ(1/k)`
(cost `sε_G=O(p)`), `L₂=(R+1)L=Θ(kH)`, `r=Θ(kH)` — fresh charge still
`k^{4+1+2+1}=k⁸`. No exponent gain; surgery would be a new `one_pivot` lemma.

### 3.4 Row: a genuine `k⁸→k⁶` reroute that does not move E [Paper proof]

Frozen Row uses `local_increment_of_discrepancy`
(`Sub569UyarLocal.lean:9565`), whose gain is `density_increment_of_shifted_
difference_moment:8947` with charge `momentRankBudget~10⁹(r/ε)²p²L₁L₂`.
But `increment569` (`Sub569Increment.lean:94`) is the *same* shifted-moment
gain with the relative-sampler charge `newRank~s²L₁L₂r²/ε` (paper §5:
`ε⁻¹` not `ε⁻²`). The Row data supplies exactly `increment569`'s hypotheses:
`local_discrepancy_to_difference:9448` gives `A∈[A₁,A₂]`, even `q` with
`q≤4(2+log(2|D|/|C|)/log(5/4))/ε` (`:9462`) and the shifted moment at order
`q` with level `(1+ε/16)m`; `raise_window_moment:9417` raises it to order
`P` with `8log(32/e)/e ≤ P ≤ 8log(32/e)/e+2q` (`e=ε/16`) — precisely
`increment569`'s `hp'` (`8log(32/e)≤Pe`) and `htest`. Feeding this to
`increment569` (instead of `density_increment…`) yields `Gain` with
`d=newRank(L,L,e,P,r)`, `P≲k²H` (Step's `hp'le2:1016` bounds both terms),
`r≤10⁵H` (`smooth_Row`, `Sub569Num.lean:781`), charge
`P²L²r²/e ~ k⁴H²·H²·H²·k² = ` **`k⁶H⁶`**, coefficient `9.4·10⁵⁰` [Numerical §3].
Costs: `Gain`'s `r`-parameter becomes `smoothingLength ν` (not `1`), so
`lift569`'s radius denominator gains a factor `r≤10⁵H` (`+O(H)` log-loss,
absorbed by the `10⁶kH` per-step budget); density gain unchanged
(`1+e/4`, `e=epsRow`). **New E still 13** (C2/G2k saturate `k⁸`). Surgery:
medium (rewrite `row_gain569`, `Sub569Row.lean:48–79`, + Step Row `dnn`
bound `:853–1084`, + one Num lemma). Worth doing only for margin, not exponent.

### 3.5 Smoothing `r≤10⁵·`

`r=⌈log₂(2/ν)⌉₊` *by definition* (`Sub569UyarLocal.lean:8483`), and
`graph_smoothing_cost` (`Sub569UyarWindows.lean:437–470`) gives
`r≤16+2(log ε⁻¹+log a⁻¹+log b⁻¹)`. Sharp frozen-input bounds:
C2 `16+32040H`, Row `16+16040H`, G2k `16+(16040+16000k)H` [Numerical §10] vs
frozen `10⁵H`/`10⁵kH` (`smooth_C2/G2k/Row`, `Sub569Num.lean:732/753/781`) —
constant-only. Worst-case `r=Θ(log(1/ν))`: `ν=ε√(ab)/64` with
`log b⁻¹≤L+RL` (G2k: `(2k+1)L`) saturates at `Θ(kH)` on allowed inputs
(`grid_gain569`'s `hl:113`, Step `haT_lb:1531`); C2/Row `Θ(H)` from `ε≪1`.

---

## 4. Radius side — per-step loss `kH` (P=1)

### 4.1 Scales and separation

`graph_scale_family` (`Sub569UyarWindows.lean:291–313`, from
`regular_scale_sequence`, `Sub569UyarLocal.lean:9229–9254`, via
`exists_regular_dilate:3098` with factor `1/2`) gives, for `m` scales,
`(λ/2)^m≤r_i≤λ`, regular dilates, `r_i≤λr_j (i<j)`. Step calls it with
`m=2k`, `λ=lam569` (`Sub569Step.lean:349`), using `(λ/2)^{2k}≤r_{a(i)}` for
`hlogri` (`:351–375`) and separation `r_{a(i)}≤λr_{a(j)}` for
`Dsrc⊆(Btgt.dilate λ)` (`hDB:800–807`, feeding Row `hDB` and Grid `2δ≤…`).
Constraints on `λ` (Step `:377–406`): `λ≤1/(100Rp)` (`hτNN`, for
`mean_translatedDensity`, `Sub569UyarLocal.lean:9269`, error `200·rank·τ`)
and `200·Rp·λ≤η` (`hηsel`) — the latter gives `log(2/λ)≤3900H` (`:340`).
Hence worst-case `−log r_{a(0)}≤2k·log(2/λ)=Θ(kH)`, and the bound is attained
up to constants on geometric scale sequences saturating the lemma's
conclusion [Paper proof, §5.2]. Sharpening `exists_regular_dilate`'s `[1/2,1]`
to `[c,1]` changes `log(2/λ)` by a constant factor in `H`, not the `k`-factor.

### 4.2 `half_pairs`: `2k→ck` is constant-only; `m<k` impossible

`half_pairs` (`Sub569Select.lean:20–50`): total deficit `Σd≤8kη` over
`2k` scales × `Bool`; bad scales (pair deficit `>8η`) number `≤k`; pick `k`
good ones. General threshold `Cη`: `#bad≤4m/C`, good `≥m(1−4/C)`;
need `≥k` ⇒ `m≥k/(1−4/C)` [Numerical §7]: `C=8⇒2k` (frozen), `C=16⇒4k/3`,
`C=32⇒8k/7`, `C→∞⇒k`. Even `m=2k−1` works at frozen `C=8` by integrality.
Larger `C` is absorbed by enlarging `η`'s constant (`100000→` larger,
`δ_min` constant worsens, §2.4 allows `×47` slack before the lift premise
binds). **But `m≥k` is forced** by the ordered embedding
`a:Fin k↪oFin m` (`select_windows:92–102`): `k` windows need `k` distinct
scales. Reusing a scale breaks `hDB` separation (§4.1) — the source window
would not lie in the target's `λ`-dilate, and Row/Grid gains fail
(`row_gain569` hypothesis `hDB:53`; `grid_gain569` via `push_window`).
Per-step radius loss `Θ(m·log(1/λ))=Θ(kH)` for every `m=Θ(k)`. **P=1 stands.**

### 4.3 Per-step decomposition (Step, all branches)

`−logρ` (with `ρ=(δm/2)²r_{a(i)}r_s`): scale term `Θ(kH)` (§4.1) + mixing
`2log(800Rp)=O(H)`; `−logν`: Row/C2 `O(H)` (`log(1/ε)+log(1/dens)`,
Step `:1155–1175`), G2k `Θ(kH)` (`(R+2)log(2/dens)`, `:1690–1742`, via
`a_T≥(dens/2)^{R+1}`, `:1531`); lift denominator `O(H)` (`log Rp≤284H:290`,
`logΔmax≤188H:298`). Total `≤10⁶kH` claimed, dominant terms are exactly the
two `kH` terms above, both traced to `m=2k` scales / `R=2k`. No `o(k)` term
is available without removing distinct scales or the G2k branch (§3.3).

---

## 5. Barrier theorem (conditional on the frozen architecture)

### 5.1 Architecture A569 (definition)

A569 = the following named lemmas used with their stated hypotheses/conclusions
(no new analytic lemma): `trim569`+`terminal569`/`two_sided438` via
`gram_shortcut`+`weighted_pivot`+`one_pivot/power_holder/tilt` (tests Row/C2/G2k
as in §1.1); `select_windows`+`graph_scale_family`; gains `immediate_window_gain`,
`row_gain569` (either frozen or §3.4 reroute), `grid_gain569→increment569`,
`lift569`; iteration `iterate569` with single density and uniform `δ_min`;
volume via `RootOrbit569.volume`+`carrier_large569`. Parameters may be re-chosen
(constants, thresholds `C` in §4.2, `p` coefficient, etc.) subject to every
hypothesis of these lemmas.

### 5.2 Theorem [Paper proof, conditional]

*Any instantiation of A569 needs (worst-case over each lemma's hypothesis
class) steps-exponent `S≥2`, fresh-exponent `F≥8`, per-step-radius-exponent
`P≥1`; hence `E=S+F+S+P≥13` (k-exponents; H-exponents `1,6,1` resp., total
`H⁹`). The frozen proof attains equality.*

*Proof sketch (each step is §2–§4 above).*
- `S≥2`: `δ_min≤θ` (immediate branch is the minimum gain, §2.4) and
  `θ≲ε_C≲1/d₀` (lift premise + cost `s_Cε_C=O(p)`, `s_C=d₀(p+1)`), and
  `d₀≳k²` by (★) with exponent-sharp `C≳1/√d₀` (§2.3). Steps
  `≳δ_min⁻¹≳k²` (times `log(1/α₀)=Θ(H)` worst-case, `α₀` polynomial).
- `F≥8`: C2 and G2k charges `newRank` are monotone in `(s,1/ε,L₂,r)`; worst-case
  values forced above (`s_C~k³H,1/ε_C≳k²`; `s_G~k²H,L₂~kH,r~kH,1/ε_G≳k`) give
  `k⁸H⁶` each (§1.2, §3.2–3.3, §3.5). Row-old also `k⁸`; Row-new `k⁶` does not
  lower the max.
- `P≥1`: `m≥k` distinct separated scales (§4.2) with `λ≤η/(200Rp)` give
  worst-case scale loss `Ω(k·log(1/λ))`, `log(1/λ)=Θ(H)` (Step `hlog2lam`
  lower/upper: `λ≤η/(200Rp)`, `η≤dens`, `Rp≥1`, `dens≤1` ⇒ `log(1/λ)≥log(200Rp/dens)`;
  on allowed inputs `dens~e^{−L}`, `Rp~k^{O(1)}` this is `Θ(H)`); independently
  G2k `−logν=Θ(R·L)=Θ(kH)` with `R>k` (§3.3). ∎

*Scope honesty.* This is **not** an absolute impossibility for `E<13` in
mathematics: Beker (`1/68`) and Zhi (`1/36`, paper §§3,16) use different Config
inputs/architectures with worse `E`. The theorem says the *frozen lemma graph*
cannot be re-parameterised to `E<13`; escaping it requires a new lemma at one
of the three named bottlenecks in §6.

---

## 6. The only opening outside A569 (unproved — not claimed)

**Collective pivot / weakened Z.** The terminal only needs
`Z≫|pairs|/(m_min·γProd)`: with `m_min=e^{4k²L}`, `γProd≥e^{−2Lk²}`, the
collision margin tolerates `log(1/Z)` up to `~2Lk²≈7·10¹²` at `k=9216`
[Numerical §11] — vastly weaker than frozen `Z≥2^{−k}`. What *would* give
`E<13` (e.g. `a=3/2⇒E=12`) is a new two-sided lemma proving, from
Row(`1−k^{−a}`)+C2(`s=d(p+1)`)+G2k tests with `a<2`, a bound like
`Z_I≥Z_A·exp(−O(|A|²/d))` collectively — bypassing `gram_shortcut`'s
`U_p(J)` norm (which §2.3 shows is `Θ(d^{−p/2})`-sharp) and the termwise
`1/(2k)` budget. Naive substitutes fail: termwise summation gives
`k^{1−a/2}→∞` (§2.4); downgrading the grid moment order `s→s'` loses
`exp(−Θ(Ls))≫2^{p/2}` (§3.2); `R<k` violates Hölder (§3.3 spike).
On paper, Rademacher-type families `F_ij=1+δu_iv_j` (`δ²=1/d`) satisfy the
tests with `Z≥exp(−O(k²δ²))` (Eulerian expansion has nonnegative terms for
`+δ`; for `−δ` the first negative contribution is `Θ(k³δ³)`), which is
consistent with — but does not prove — a collective bound for `1<a<2`.
**Status: open research problem, precisely the bottleneck to attack next;
no `E<13` claim is made in this track.**

---

## 7. Proposals: quantified disposition of every attack in the brief

| # | Proposal | New E / H-exp | Frozen lemmas broken | Surgery | Verdict |
|---|---|---|---|---|---|
| P1 | Sharper `hpow`: `p=⌈3k(L+log4)/log2⌉` (coeff `4.33` vs `10⁶`) | 13 / 9 | `p569`,`p569_ge/le`,`hpow569` (`Sub569Num:33,227,235,249`) constants only | small (1 file) | Valid, constant-only |
| P2 | Sharper gram `144→12·6^p` + sharp `G^m≤√2`: `d≳192k²` | 13 / 9 | `gram_k`,`weighted_pivot` (`Sub435:116,326`), `pivot_term` calc (`Sub441:795`) | small–medium | Valid, constant-only; exponent-sharp (§2.3) |
| P3 | `d₀~k^a, a<2` (`δ~k^{−3/2}` etc.) | arith. `E=2a+9` (12 at `a=3/2`) / 9 | `two_sided438` pivot (§2.4); `epsC/sC/epsRow/η/λ` (`Sub569Num:40–48`, Step `:32,156`) | large + **blocked** | **Invalid in A569**; needs §6 new lemma |
| P4 | Scales `m=2k→(1+o(1))k` via slack threshold `Cη`, `C→∞` | 13 / 9 | `half_pairs/select_*` (`Sub569Select:20,52,92`), Step `η`/`hlogri` constants | small–medium | Valid, constant-only (§4.2) |
| P5 | Reuse scales / `m=o(k)` | — | `hDB` separation, `select_windows` ordering | — | **Invalid**: `m≥k`, separation essential (§4.2) |
| P6 | G2k `R<2k` (any Hölder allocation) | 13 / 9 even if done | `one_pivot/power_holder/tilt` (`Sub435:132,172,250`), `pivot_term` (`Sub441:772`), G2k test | large (new lemma) | No exponent gain (`R>k` forced, §3.3) |
| P7 | Row via `increment569` (§3.4) | 13 / 9 (Row `k⁸→k⁶`) | `row_gain569` (`Sub569Row:48`), Step Row bound (`:853–1084`) | medium (~300 lines) | **Valid, no E gain** (max still C2/G2k) |
| P8 | Smoothing `10⁵→16+32040H` etc. | 13 / 9 | `smooth_*` (`Sub569Num:732,753,781`) constants | small | Valid, constant-only (§3.5) |
| P9 | `ε_C,ε_G` ×11 larger (cost bound) | 13 / 9 | `epsC/ep569` defs + Step `hεgain/hε8` (`:1343–1382`) | small | Valid, constant-only (§3.2) |
| P10 | Volume `C=10¹¹⁰→10¹⁰³`-scale via P1+P2+P8+P9 | 13 / 9 | `DeltaMax569` (`Sub569Num:35`), `volume_loss_bound` (`Sub569Carrier:205`) constants | small (consequence) | Valid, coefficient-only (task premise confirmed) |
| P11 | Weakened-Z collective pivot (§6) | would give `E=2a+9<13` | `two_sided438` conclusion + `terminal569`/`config438` interface | new proof (large) | **Open, unproved** — the only route |

### 7.4 Overnight §5/§8 check

Overnight `STATUS.md` §5 (Fourier/Bohr losses, Chang dimension quoted-unverified)
and §8 (Chang bound, intermediate-D* realizability, Lemma M successor) concern
the *restricted-chain* programme (AUD/CON tracks), not the 569 Config
machinery. No lemma there supplies a Config threshold with `E<13`, and none is
used above. Track 9's conclusion (transfer shape forces `14/13` given `E=13`;
only upstream `E` matters) is taken as the premise and is consistent with §5–§6
here at the `E` level: `E=12⇒13/12`, `E=11⇒12/11`, `E=9⇒10/9` [Numerical §2].

---

## 8. Bottom line for the coordinator

- **Do not attempt** P3/P5/P6 as parameter tweaks: each is blocked by a named
  lemma above (pivot term bound, scale separation, Hölder). Repeating them
  without a new lemma is a known dead end under A569.
- **Cheap wins available** (coefficient-only, no exponent): P1+P2+P8+P9+P4
  shrink `Δmax`/`C` by many orders and widen the tight margins (steps ×1.356,
  C2 ×1.74) — useful robustness, zero exponent effect. P7 (Row reroute) is the
  cleanest structural simplification and removes the only
  `momentRankBudget`-based branch.
- **The real next problem** is §6: a collective two-sided graph-counting lemma
  with `d₀=k^a (1<a<2)` and weakened `Z≥exp(−o(k²L))`, compatible with the
  (very slack) collision margin. That is a new-proof project in the
  `Sub435/Sub441` layer, not surgery on parameters.

Label: ledger + provenance = [Lean-checked] (source reading); barrier and
sharpness examples = [Paper proof] conditional on A569 (§5.1); Row reroute =
[Paper proof] (hypotheses verified against Lean statements, not formalised);
all numerics = [Numerical]. No new Lean claim is asserted.
