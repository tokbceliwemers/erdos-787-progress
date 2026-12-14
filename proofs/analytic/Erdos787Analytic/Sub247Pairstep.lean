import Erdos787Analytic.Sub241bRatioKM
import Erdos787Analytic.Sub241cPairstep
import Erdos787Analytic.Sub237HFNum
import Erdos787Analytic.Sub235CliqueKM
import Erdos787Analytic.Sub230KMHp1
import Erdos787Analytic.Sub214OffDiag

/-!
# Sub247: PairStep241b sign settled — false for random-like S; proved for
produced S modulo the named fibre-pair equidistribution input (gap form);
`hBig237` proved modulo the named first-moment input.

Scratch only: `C:\Temp\opencode\sub247_pairstep.lean` (+ `sub247_numeric.py`).
No edits to `proofs/`, `verify_all.py`, `README`. No `lake build`, no
`sorry`/`native_decide`. Verify with
`lake env lean C:\Temp\opencode\sub247_pairstep.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once on olean errors).
Numerics: `sub247_numeric.py` (exact mask-DP / mask-merging DP, sections
`small sparse mainterm sampled exhaustive greedy scaled`); key outputs
reproduced below. Imports Sub241b/Sub241c/Sub237/Sub235/Sub230/Sub214
(oleans in tree).

## Definitions (verbatim)

`PairStep241b` (Sub241b:393): `∀p∈(S×ˢS).filter(a+b∈2S), ∀1≤k<kf,
midRep(Tfin_p)·F_k(Tfin_p) ≤ |S|·F_{k+1}(Tfin_p)`, `Tfin_p=Tfin225 S a b=E_a∩E_b`,
`Fmass231 S r U = Σ_{y∈(goodTuples (midpointGoodPred S) r).filter(∀j,y j∈U)}|E_y|`
(Sub231). `HF235` (Sub235:497), `HNum235` (Sub235:510),
`midRep_ge_KM235` (Sub235:124: `KMInput230 C ⇒ |U|²exp(−C(log(2N/|U|))¹²) ≤ midRepSum44 U`),
`pairSet241c S U = #{(a,b)∈U²:a+b∈2S}` (Sub241c:127).
`KMInput230 C` (Sub230:85): `∀M T⊆Icc 0 M, 0<T.card ⇒
|T|²exp(−(C(log(2M/|T|))¹²)) ≤ midRepInt T` (integer form).

Sub233 remaining hypotheses for `g787_lower_bound233` (Sub233:997,
`∃N0, ∀n≥N0, (1/204800)(log n)^{14/13}(log log n)^{−22/13} ≤ g787 n`),
verbatim (Sub233:105-109 and 414-449):
```
def KMInput233 (C230 : ℝ) : Prop :=
  ∀ (M : ℕ) (T : Finset ℤ), T ⊆ Finset.Icc (0 : ℤ) (M : ℤ) → 0 < T.card →
    (T.card : ℝ) ^ 2
      * Real.exp (-(C230 * (Real.log (2 * (M : ℝ) / (T.card : ℝ))) ^ 12))
    ≤ midRepInt233 T
def WeightedFibreBound233 : Prop :=
  ∀ (kf : ℕ) (X Y : Finset ℤ) (d : ℕ),
    Sub39FinalAssembly.ThresholdData kf X Y d →
    oneThirteenthThreshold (1 / 1024) kf ≤ (X.card : ℝ) →
    ∀ (Y0 Xp : Finset ℤ),
      Y0 ⊆ Y →
      (∀ y ∈ Y0, y + y ∉ Y) →
      Xp ⊆ Y0 ∩ X →
      ((Xp + Xp).card : ℝ) ≤ Sub69MdblBound.Dd kf * (Xp.card : ℝ) →
      (∀ a ∈ Xp, a + a ∉ Y) →
      Xp.Nonempty →
      oneThirteenthThreshold (1 / 1024) kf
        ≤ 691200 * (((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2) * (kf : ℝ) ^ 29
          * (Xp.card : ℝ) →
      ∀ (N : ℕ) [NeZero N] (X'' : Finset ℤ) (f : ℤ → ZMod N),
        X'' ⊆ Xp →
        ((Xp.card : ℝ) / 2 ≤ (X''.card : ℝ)) →
        IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f →
        4 * (2 • Xp - 2 • Xp).card < N →
        N ≤ 8 * (2 • Xp - 2 • Xp).card + 1 →
        ((N : ℝ) ≤ 8 * (Sub69MdblBound.Dd kf) ^ 4 * (Xp.card : ℝ) + 1) →
        Odd N →
        ∀ r : ℕ, 1 ≤ r → r < kf →
          (2 * Sub44Propagation.tau44
              (Sub57FinalAssembly.tau1Canon (X''.image f))
              (8 * Real.exp (363 * (kf : ℝ))) (r + 1))
            * ((goodPrefixes (X''.image f)
                (Sub44Propagation.tau44
                  (Sub57FinalAssembly.tau1Canon (X''.image f))
                  (8 * Real.exp (363 * (kf : ℝ)))) r).card : ℝ)
          ≤ ∑ y ∈ goodPrefixes (X''.image f)
              (Sub44Propagation.tau44
                (Sub57FinalAssembly.tau1Canon (X''.image f))
                (8 * Real.exp (363 * (kf : ℝ)))) r,
              ((Sub38ExtensionEnergy.pairEnergy38 (X''.image f) r y : ℕ) : ℝ)
                / ((Sub38ExtensionEnergy.extSet38 (X''.image f) r y).card : ℝ)
```
(`WeightedFibreBound233` is exactly `AvgPairWeak231` at produced tuples;
our §1/§3 inputs below are the `S`-level inputs that produce `HF235`
resp. `Scale236` for it via Sub241b/Sub237, packaging bridge unchanged.)

`hBig237` exact statement (hypothesis of Sub237 `Scale236_of_big237`:1335,
used by `Scale236_produced_of_big237`:1625; `B237 kf = 1000·log kf + 3000`,
Sub237:688; `Λ₁ = B237 kf + C·(B237 kf)^12 + 2`; `t0 = |S|·exp(−C·(B237 kf)^12)/2`):
```
(S.card : ℝ) ^ 4 * (Real.exp (-(C * (B237 kf) ^ 12))) ^ 4
      * Real.exp (-(2 * (C * (B237 kf + C * (B237 kf) ^ 12 + 2) ^ 12))) / 8
    ≤ ∑ p ∈ ((S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S)).filter
        (fun p => ((S.card : ℝ) * Real.exp (-(C * (B237 kf) ^ 12)) / 2)
          ≤ ((Tfin225 S p.1 p.2).card : ℝ)),
        (((Tfin225 S p.1 p.2).card : ℝ)) ^ 2
```

## Produced scale relations (exact, in-tree)

* `kf ≥ 2^88` and `2 ≤ kf`: Sub215 `hk88_of_threshold215` (from
  `ThresholdData.hkbig`).
* `log|S| ≥ kf^13/2048` at produced tuples: Sub227 `log_card_ge_produced227`
  (from `oneThirteenthThreshold (1/1024) kf ≤ …·|Xp|`, halving, `2^88 ≤ kf`).
* Density floor `α=|S|/N ≥ 1/(34·(Mdbl kf)^4) = 1/(544·(Dd kf)^4)`
  (`Mdbl = 2·Dd` by `rfl`): Sub230 `density34_min230`.
* `0 ≤ log(2N/|S|) ≤ 1000·log kf + 3000 = B237 kf`: Sub230
  `log_two_mul_div_le230`; hence `log(1/α) ≤ B237 kf` (since `2N/|S|=2/α` up to the factor 2).
* `181·log kf ≤ log(Mdbl kf) ≤ 250·log kf + 700` (`kf^181 < Mdbl kf`):
  Sub166 `log_Mdbl_ge_166` / `log_Mdbl_le_166` (= TuranConflict
  `log_Mdbl_le_sharp`). So `Dd kf` is between `kf^181/2`-scale and `kf^250`-scale.
* Level-0 pair bound `|S|²/(8·exp(363kf)) ≤ midRepSum44 S` modulo
  `KMInput230 C` + budget `C·(1000 log kf+3000)^12+3 ≤ 363kf`: Sub230
  `hp1_prod209_km` (Sub233 `hp1_prod209_km233`).
* Main-term regime at produced scale: `k·log(1/α) ≤ kf·B237 kf` while
  `log|S| ≥ kf^13/2048`; ratio `kf·B237/(kf^13/2048) = 2048·B237·kf^{-12} → 0`.

Downstream (statements only, read): Sub238 `cum238`/`G238` monotonicity and
`HF235_of_cum238`; Sub239 `RatioStep239` (global `B`) + `cum238_of_RatioStep239`;
Sub240 `HF235_produced_of_TraceAlt_Ratio240`. PairStep241b (§1 here) is the
per-pair analogue that the direct snoc expansion produces (Sub241b §4).

## Q1 verdict: PairStep241b is FALSE for random-like S (Sub241b doubt correct)

**Correction of the “`2S≈univ`” shortcut.** For odd `N`, doubling is a
bijection, so `|2S|=|S|` *exactly*: density of `2S` is `α=|S|/N`, not `≈1`.
`α²N≫1` gives `S+S≈univ`, a different set; fibres `E_y={s∈S:∀j,y_j+s∈2S}`
test membership in `2S`. The model `R≈α^{-3}` from “`E_y≈S`, `F_{k+1}/F_k≈|T|`”
is therefore wrong for random `S`. Finite numerics with `Rmin>1`
(interval50 `3.99`, subgroup105 `1` tight, random60/80 `≥3.2`, Sub241b) are
outside the main-term regime (see crossover below) and do not extrapolate.

**Random-model asymptotics (corrected).** `s=|S|`, `α=s/N`, `a=log(1/α)`,
`U=Tfin_p`, `u=log|U|`. For a tuple `y` with `d` *distinct* values,
`|E_y|≈s·α^d` (only distinct values matter), and ordered `d`-tuples of
distinct values pairwise good (`y_i+y_j∈2S`, prob `≈α` per pair) number
`≈|U|^d·α^{d(d-1)/2}`. Hence, with `S(k,d)` Stirling numbers,
`F_k(U) ≈ Σ_d S(k,d)·|U|^d·α^{d(d-1)/2}·s·α^d`,
`log term_d = log S(k,d) + d·u − (d(d+1)/2)·a + log s`.
Dominant `d*_k`: `u − (d+½)a + k/d ≈ 0`, i.e.
`d*_k ≈ min(k, (u+√(u²+4ak))/(2a))` (heuristic from `log S(k,d)≈k log d−log d!`
at fixed `d`); distinct regime `d*_k=k` iff `u ≳ (k+½)a`.
* Repetition regime (`d*<k`): `F_{k+1}/F_k ≈ S(k+1,d*)/S(k,d*) ≈ d*`, so
  `R_k ≈ s·d*_k/midRep(U)`; random `midRep(U)≈α_U|U|²` (`α_U=|U|/N`):
  diag `α_U≈α²`, `R≈d*/(α⁴s)`.
* Distinct regime (`d*=k`): `F_k≈|U|^k α^{k(k-1)/2} sα^k`,
  `F_{k+1}/F_k≈|U|α^{k+1}`, `R_k≈s|U|α^{k+1}/midRep(U)`:
  diag (`|U|≈αs`, `midRep≈α⁴s²`): **`R≈α^{k-2}`**;
  off-diag (`|U|≈α²s`, `midRep≈α⁷s²`): **`R≈α^{k-4}`**.
At produced scale for `α=kf^{-100}`: `u_diag=log(αs)≥kf^13/2048−100log kf`
vs `(k+½)a≤(kf+½)·100log kf`: `u−(k+½)a ≥ kf^13/2048 − O(kf log kf) ≫ 0`
(`kf≥2^88`), so distinct regime holds and `R_diag≈kf^{-100(k-2)}<1` (`k≥3`),
`R_off≈kf^{-100(k-4)}<1` (`k≥5`). This random-like model *passes* the listed
produced properties: density `α=kf^{-100} ≫ 1/(544(Dd kf)^4)`;
doubling `|S+S|/|S|≈1/α=kf^{100} ≤ Dd kf` (`Dd` between `kf^181`- and
`kf^250`-scale); level-0 pair `pair(S)≈αs²=kf^{-100}s² ≫ s²/(8e^{363kf})`;
`log|S|` by construction. So listed numerical properties do **not** imply
PairStep241b; produced Freiman/Bohr structure (density in a GAP/Bohr set,
`E_y≈S`, `GT≈all tuples`, `midRep(U)≈θ_U|U|²` with `θ_U≫α_U`) must enter.
For Bohr/interval/subgroup: `E_y≈S`, `F_{k+1}/F_k≈|U|`, `R≈s|U|/midRep(U)≥s/|U|≥1`.

**Exact finite evidence** (`sub247_numeric.py`; `R=|S|F_{k+1}/(midRep·F_k)`,
`D1`=fibre-midRep route `s·ΣmidRep(E_y∩U)/(midRep·F_k)`,
`D2`=fibre-pairSet route `s·ΣpairSet(E_y∩U)/(midRep·F_k)`):
* Tiny counterexamples (PairStep false in general, already at `k=4`):
  `S={0,1,2,4}⊂ZMod 7`, `p=(0,0)`: `|T|=4`, `midRep=10`, `F₄=94`, `F₅=190`,
  `R₄=0.809` (brute-force verified; `D2₄=0.809`, `D1₄=0.426`, `D2₁=0.88`).
  Exhaustive: `ZMod 9`, `S=(0,1,2,3,4,6,7)`, `p=(2,2)`, `k=4`: `R=0.731`
  (`midRep=37,F₄=2587,F₅=9997,|T|=7`); `ZMod 11`, `S=(0,…,9)`, `p=(0,0)`, `k=4`:
  `R=0.905`. Greedy `N=31`: `S=[2,5,8,9,16,19,21,26,27,30]`, `p=(2,2)`, `k=5`: `R=0.836`.
* Structured (`R≥1`, worst at diagonal): interval50 `Rmin=3.994`
  (`D2min=Rmin`, `D1min=2`); subgroup105 `Rmin=1` tight (`D1=D2=1`);
  two-intervals `Rmin≈3.59–3.78`; Bohr2003 (`γ=37,ρ=0.08,s=321`) `Rmin=3.987`
  (`D1=1.994`). Pointwise equidistribution min `|E_y∩E_a|·s/(|E_y||E_a|)` at `k=1`:
  interval `2`, subgroup `1`, Bohr `1.99`, two-intervals `1.93` — but random60 `0.286`
  (`|E_y∩E_a|=1` vs expected `3.5`): pointwise equidistribution with `c=1/2` is false
  for random sets; our input (§1) is the *averaged* `D2` form.
* Random finite, outside main-term regime: random60 (`N=301,s=60,α=0.199`)
  `Rmin=3.72→4.43` (`k=1..6`, diag `(99,99)`), `D1min(k=1)=0.947<1`, `D2min=2.74→4.33`;
  random80 `Rmin=7.7→12.5`, `D1min≥1.93`, `D2min≥4.78`.
* Random `α=0.1,s=10000,N=100003`, exact mask-DP, diag `(25,25)`:
  `|U|=970`, `midRep=10156`, `pairSet=95632`,
  `F=[970642,10687180,45852814,185714188,784910902,3495899620]` (`k=1..6`),
  `#GT=[970,95632,1441870,11946928,77975950,452961712]`,
  `R=[10.84,4.22,3.99,4.16,4.39]`, `D1=[0.119,0.138,0.260,0.416,0.570]`,
  `D2=[1.463,1.101,1.674,2.402,3.103]`. Here `log|U|/log(1/α)=6.88/2.30≈3.0<k`:
  repetition regime, `R≈s·d*/midRep≈10000·4/10156≈3.9` ✓ (not `α^{k-2}`).
  Off-diag `(25,136)`: `|U|=92`, `midRep=104`, `R≈219→342`.
* Random `α=0.5,s=3000,N=6007`, distinct regime (`log|U|/log(1/α)≈10.5`),
  importance sampling (`10⁵` samples, batch `±≤0.003`): diag `|U|=1504`,
  `midRep=567752`, `R=[1.99,1.009,0.528,0.296,0.187]` vs `α^{k-2}=[2,1,0.5,0.25,0.125]`:
  **`R<1` for `k≥3`**. Off-diag `|U|=766`: `R=[7.70,3.98,2.19,1.35,0.959]` vs
  `α^{k-4}=[8,4,2,1,0.5]`: `R<1` at `k=5`.
* Sparse regime `α²N≪1`: `N=10007,s=100` (`α²N=1.0`): `Rmin=40`;
  `N=30011,s=30` (`α²N=0.03`): `Rmin=30=s` (all `|T_p|=1`; mechanism: `|U|` tiny
  `⇒ midRep(U)≤|U|²≤|S|`, the unconditional mono case of §2).
* First moment (`α=0.1,s=10000`): `#good=10007380`, `Σ|T_p|=1028888290`
  (avg `102.8≈α²s`), `Σ|T_p|²=114831419180`.

## Q2 verdict: what is proved here, and the exact remaining gap

* §1 (`sum_pairSet_le_Fmass_succ247`): `Σ_{y∈GT_k∩U^k}pairSet(E_y∩U) ≤ F_{k+1}(U)`
  (Sub241b snoc expansion + `pairSet_le_sum_ext_snoc241b`; stronger than the
  fibre-midRep bound `sum_midRep_le_Fmass_succ241b`, cf. `D2≥D1` numerics:
  random60 `k=1` `D1=0.947<1≤D2=2.74`; `α=0.1` diag `D1<0.6<D2`).
* §1 (`FibrePairEquid247`, `PairStep241b_of_FibrePairEquid247`,
  `HF235_produced_of_247`): PairStep241b (hence `HF235` at produced tuples,
  via Sub241b `HF235_produced_of_PairStep241b`) modulo the named averaged
  fibre-pair equidistribution input `D2`:
  `midRep(T_p)F_k(T_p) ≤ |S|·Σ_{y∈GT_k∩T_p^k}pairSet(E_y∩T_p)`.
  `D2` is *false* for random-like `S` in the distinct regime
  (`D2_diag∼α^{k-1}` by the same term analysis; tiny counterexample above
  `D2₁=0.88`) and *true* in all structured finite tests (interval/subgroup/
  Bohr/two-intervals `D2min=Rmin≥1`; random60/80 outside main-term regime
  `D2min>1`). It is strictly weaker than PairStep (loss is exactly
  `F_{k+1}` vs `Σ pairSet`), and encodes produced Bohr/GAP density.
* §2 (`GapFibre247`, `PairStep241b_of_gap247`): the input is needed only on
  the exact gap: pairs with `midRep(T_p)>|S|` (hence `|T_p|>|S|^{1/2}` since
  `midRep(U)≤|U|²`, Sub237 `midRep_le_sq236`, odd `N`); all other pairs by
  monotonicity (Sub241b `PairStep_of_midRep_le_card241b`). All `1≤k<kf`
  (tiny counterexample: gap pair, fails at `k=4`, `D2` fails at `k=1`).
* §4 (KM attempt, proved bound + obstruction): KM gives
  `Σ_{a∈U}pairSet(E_a∩U) ≥ exp(−CΛ_t^{12})·pairSet(U)²/(2|U|)`
  (`sum_pairSet_fibre_ge_KM247`; `t=pairSet(U)/(2|U|)`, `Λ_t=log(2N/t)`),
  but PairStep at `k=1` via `D2` (`PairStep_one_of_KMnumeric247`) needs
  additionally `2·midRep(U)|U|² ≤ exp(−CΛ_t^{12})·pairSet(U)²` (`hnum`), i.e.
  `exp(−CΛ_t^{12}) ≥ 2(midRep/pairSet)/θ_U` (`θ_U=pairSet/|U|²≤1`).
  At produced scale `Λ_t ≥ log(4/(α_Uθ_U)) ≫ 1` and in every model tested
  the RHS is `≳1` (interval/subgroup/Bohr/random-diag all `≈2`) while
  `exp(−CΛ_t^{12})≪α^{O(1)}`: KM precision `exp(−(log1/α)^{12})` is far below
  the `α^{O(1)}` precision PairStep needs. (Contrast Sub237 level-1 hybrid
  `avgPairWeak_level1_hybrid237`, which works because it only needs
  `L(τ₁)≥2/K` with `K=8e^{363kf}`: budget `C·B^{12}≪kf` absorbs `(log kf)^{144}`.
  PairStep needs polynomial precision; KM cannot supply it in *any* `|U|` range
  with `|U|≤|S|=αN`, `α≪1`. The diagonal chain (Sub241c) likewise loses `|S|`:
  univ tight case `F_{k+1}=p^{k+2}` vs diagonal bound `p^{k+1}`.)
* §3 (`FirstMoment247`, `hBig237_of_firstMoment247`,
  `Scale236_produced_of_247`): `hBig237` is **proved** modulo
  `KMInput230 C` (density floor + `2≤kf` + odd `N`) and the named
  first-moment input `Σ_{p good}|T_p| ≥ 2t0·#good` (`t0=|S|e^{−C·B237^{12}}/2`),
  via Engel/Cauchy over the big-pair filter (`Σ_{≥t0}|T|²≥t0²·#good`) and
  `#good ≥ |S|²e^{−C·B237^{12}}` (KM at `S` + `log(2N/|S|)≤B237` + `pairSet≥midRep`).
  Composed with Sub237 `Scale236_produced_of_big237` (+ budget from
  `exists_kf0_scale237`). The `Q₁²/#P` route *without* first-moment fails
  (prompt's suspicion correct): Markov subtraction `t0·#good` vs
  `Σ|T_p|=Σ_s pairSet(E_s)` needs `Σ|T_p|≥2t0#good`, but KM-only first moment
  `Σ_s pairSet(E_s) ≥ e^{−CΛ₁^{12}}(pair(S)/2)²/|S|` (Sub237
  `sum_good1_E_ge237` + KM at `E_s`, `log≤Λ₁`) is `≪2t0#good≤|S|³L`
  (ratio `≳L·e^{−CΛ₁^{12}}/4≪1`); `t0'`-variants (`|S|L³/2`) fail the same way.
  FirstMoment is *true* in scaled models with huge margin:
  random `Σ|T|/(2t0#good)≈α²/L` (`log≈B237^{12}−200log kf`);
  subgroup `2/L`; finite vs `t0_alt=sα²/2`: interval `203`, subgroup `81`,
  Bohr `19.5`, two-intervals `193`, random60 `2.02`, random80 `6.21`,
  `α=0.1/s=10000` avg`|T|/t0_alt≈2.06`. `hBig` log-margin in scaled models
  (`log10` of ratio `≈691/742/916` at `kf=10^26/10^60/10^1000`, `C=1`).

Exact remaining: `FibrePairEquid247` on gap pairs (`midRep(T_p)>|S|`,
`|T_p|>|S|^{1/2}`, all `1≤k<kf`) at produced `S`, plus `FirstMoment247` at
produced `S`, plus `KMInput230` (Sub229 scope) and the `exists_kf0_scale237`
budget. No `sorry`; `#print axioms` standard only.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub239CumRatio
open Erdos787Analytic.Sub238HF235
open Erdos787Analytic.Sub237HFNum
open Erdos787Analytic.Sub235CliqueKM
open Erdos787Analytic.Sub231WeakFibre
open Erdos787Analytic.Sub225Q1Clique
open Erdos787Analytic.Sub224CloseAvg
open Erdos787Analytic.Sub223AvgPairEighth
open Erdos787Analytic.Sub241bRatioKM
open Erdos787Analytic.Sub241cPairstep
open scoped Pointwise
open Classical

namespace Erdos787Analytic.Sub247Pairstep

set_option maxRecDepth 8192

/-! ## §1. Fibre-pair bound for `F_{k+1}` and PairStep modulo `D2` -/

/-- **Fibre-pair bound**: `Σ_{y∈GT_k∩U^k}pairSet(E_y∩U) ≤ F_{k+1}(U)`
(snoc expansion Sub241b §1 + pair-set bound `pairSet_le_sum_ext_snoc241b`;
stronger than the fibre-midRep bound, cf. numerics `D2≥D1`). -/
theorem sum_pairSet_le_Fmass_succ247 {N : ℕ} [NeZero N] (S U : Finset (ZMod N)) (k : ℕ) :
    (∑ y ∈ (goodTuples (Sub31ZModConfig.midpointGoodPred S) k).filter
        (fun y => ∀ j, y j ∈ U),
        pairSet241c S (Sub38ExtensionEnergy.extSet38 S k y ∩ U))
      ≤ Fmass231 S (k + 1) U := by
  classical
  rw [Fmass_succ_eq241b S U k]
  apply Finset.sum_le_sum
  intro y _
  exact pairSet_le_sum_ext_snoc241b S U y

/-- **Fibre-pair equidistribution input (`FibrePairEquid247`, the `D2`
averaged form)**: at every good pair `p` and `1≤k<kf`,
`midRep(T_p)·F_k(T_p) ≤ |S|·Σ_{y∈GT_k∩T_p^k}pairSet(E_y∩T_p)`.
False for random-like `S` in the main-term regime (`D2_diag∼α^{k-1}`),
true in structured finite tests (header). Encodes produced Bohr/GAP density. -/
def FibrePairEquid247 {kf N : ℕ} [NeZero N] (S : Finset (ZMod N)) : Prop :=
  ∀ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
    ∀ k : ℕ, 1 ≤ k → k < kf →
      Sub44Propagation.midRepSum44 (Tfin225 S p.1 p.2)
          * Fmass231 S k (Tfin225 S p.1 p.2)
        ≤ (S.card : ℝ)
          * ∑ y ∈ (goodTuples (Sub31ZModConfig.midpointGoodPred S) k).filter
              (fun y => ∀ j, y j ∈ Tfin225 S p.1 p.2),
              pairSet241c S
                (Sub38ExtensionEnergy.extSet38 S k y ∩ Tfin225 S p.1 p.2)

/-- PairStep at `U` from the `D2` bound at `U` (fibre-pair bound §1). -/
theorem PairStep_at_U_of_pairSet247 {N : ℕ} [NeZero N] {S U : Finset (ZMod N)} {k : ℕ}
    (h : Sub44Propagation.midRepSum44 U * Fmass231 S k U
      ≤ (S.card : ℝ)
        * ∑ y ∈ (goodTuples (Sub31ZModConfig.midpointGoodPred S) k).filter
            (fun y => ∀ j, y j ∈ U),
            pairSet241c S (Sub38ExtensionEnergy.extSet38 S k y ∩ U)) :
    Sub44Propagation.midRepSum44 U * Fmass231 S k U
      ≤ (S.card : ℝ) * Fmass231 S (k + 1) U :=
  le_trans h (mul_le_mul_of_nonneg_left
    (sum_pairSet_le_Fmass_succ247 S U k) (Nat.cast_nonneg _))

/-- **PairStep241b modulo `FibrePairEquid247`**. -/
theorem PairStep241b_of_FibrePairEquid247 {kf N : ℕ} [NeZero N] {S : Finset (ZMod N)}
    (hEq : FibrePairEquid247 (kf := kf) S) :
    PairStep241b (kf := kf) S :=
  fun p hp k hk hkf => PairStep_at_U_of_pairSet247 (hEq p hp k hk hkf)

/-- **HF235 at produced tuples modulo `FibrePairEquid247`** (odd `N` from the
produced tuple; composed via Sub241b `HF235_produced_of_PairStep241b`). -/
theorem HF235_produced_of_247
    {kf N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f)
    (hEq : FibrePairEquid247 (kf := kf) (X''.image f)) :
    HF235 (kf := kf) (X''.image f) :=
  HF235_produced_of_PairStep241b hprod (PairStep241b_of_FibrePairEquid247 hEq)

/-! ## §2. Gap form: input only where `midRep(T_p) > |S|` -/

/-- **Gap fibre-pair input (`GapFibre247`)**: `D2` only at pairs with
`midRep(T_p) > |S|`. -/
def GapFibre247 {kf N : ℕ} [NeZero N] (S : Finset (ZMod N)) : Prop :=
  ∀ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
    ∀ k : ℕ, 1 ≤ k → k < kf →
      (S.card : ℝ) < Sub44Propagation.midRepSum44 (Tfin225 S p.1 p.2) →
      Sub44Propagation.midRepSum44 (Tfin225 S p.1 p.2)
          * Fmass231 S k (Tfin225 S p.1 p.2)
        ≤ (S.card : ℝ)
          * ∑ y ∈ (goodTuples (Sub31ZModConfig.midpointGoodPred S) k).filter
              (fun y => ∀ j, y j ∈ Tfin225 S p.1 p.2),
              pairSet241c S
                (Sub38ExtensionEnergy.extSet38 S k y ∩ Tfin225 S p.1 p.2)

/-- Gap pairs are large: `midRep(U) > |S| ⇒ |U|² > |S|` (`midRep(U) ≤ |U|²`,
Sub237 `midRep_le_sq236`, odd `N`). -/
theorem card_sq_gt_of_midRep_gt247 {N : ℕ} [NeZero N] (hNodd : Odd N)
    {S U : Finset (ZMod N)}
    (hgap : (S.card : ℝ) < Sub44Propagation.midRepSum44 U) :
    (S.card : ℝ) < (U.card : ℝ) ^ 2 :=
  lt_of_lt_of_le hgap (midRep_le_sq236 hNodd U)

/-- **PairStep241b modulo `GapFibre247`**: monotonicity case
`midRep(T_p) ≤ |S|` (Sub241b) + `D2` on the gap. -/
theorem PairStep241b_of_gap247 {kf N : ℕ} [NeZero N] {S : Finset (ZMod N)}
    (hGap : GapFibre247 (kf := kf) S) :
    PairStep241b (kf := kf) S := by
  intro p hp k hk hkf
  by_cases hle : Sub44Propagation.midRepSum44 (Tfin225 S p.1 p.2) ≤ (S.card : ℝ)
  · exact PairStep_of_midRep_le_card241b S (Tfin225 S p.1 p.2) hle hk
  · exact PairStep_at_U_of_pairSet247 (hGap p hp k hk hkf (lt_of_not_ge hle))

/-- **HF235 at produced tuples modulo `GapFibre247`**. -/
theorem HF235_produced_of_gap247
    {kf N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f)
    (hGap : GapFibre247 (kf := kf) (X''.image f)) :
    HF235 (kf := kf) (X''.image f) :=
  HF235_produced_of_PairStep241b hprod (PairStep241b_of_gap247 hGap)

/-! ## §3. First moment, `hBig237`, and `Scale236` at produced tuples -/

/-- **First-moment input (`FirstMoment247`)**: `Σ_{p good}|T_p| ≥ 2·t0·#good`
with `t0 = |S|·exp(−C·(B237 kf)^12)/2`. The exact missing input in the
`Q₁²/#P` route to `hBig237` (KM-only first moment is `≪2t0·#good`, header);
true in scaled/finite models with large margin. -/
def FirstMoment247 {C : ℝ} {kf N : ℕ} [NeZero N] (S : Finset (ZMod N)) : Prop :=
  2 * ((S.card : ℝ) * Real.exp (-(C * (B237 kf) ^ 12)) / 2)
      * (((S ×ˢ S).filter
          (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S)).card : ℝ)
    ≤ ∑ p ∈ (S ×ˢ S).filter
        (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
        ((Tfin225 S p.1 p.2).card : ℝ)

/-- Engel step 1: `Σ_{p:|T_p|≥t0}|T_p| ≥ t0·#good` from `FirstMoment247`
(Markov subtraction over the small filter). -/
theorem sum_Tfin_card_ge_t0247 {C : ℝ} {kf N : ℕ} [NeZero N] {S : Finset (ZMod N)}
    (hFirst : FirstMoment247 (C := C) (kf := kf) S) :
    ((S.card : ℝ) * Real.exp (-(C * (B237 kf) ^ 12)) / 2)
        * (((S ×ˢ S).filter
            (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S)).card : ℝ)
      ≤ ∑ p ∈ ((S ×ˢ S).filter
            (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S)).filter
            (fun p => ((S.card : ℝ) * Real.exp (-(C * (B237 kf) ^ 12)) / 2)
              ≤ ((Tfin225 S p.1 p.2).card : ℝ)),
          ((Tfin225 S p.1 p.2).card : ℝ) := by
  classical
  set G := (S ×ˢ S).filter
    (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S) with hGdef
  set t0 := (S.card : ℝ) * Real.exp (-(C * (B237 kf) ^ 12)) / 2 with ht0def
  have ht0nn : (0 : ℝ) ≤ t0 := by
    rw [ht0def]
    positivity
  have hFirst' : 2 * t0 * (G.card : ℝ)
      ≤ ∑ p ∈ G, ((Tfin225 S p.1 p.2).card : ℝ) := by
    rw [ht0def, hGdef]
    exact hFirst
  have hsplit := Finset.sum_filter_add_sum_filter_not G
    (fun p => t0 ≤ ((Tfin225 S p.1 p.2).card : ℝ))
    (fun p => ((Tfin225 S p.1 p.2).card : ℝ))
  have hsmall : (∑ p ∈ G.filter
        (fun p => ¬ t0 ≤ ((Tfin225 S p.1 p.2).card : ℝ)),
        ((Tfin225 S p.1 p.2).card : ℝ)) ≤ t0 * (G.card : ℝ) := by
    calc (∑ p ∈ G.filter (fun p => ¬ t0 ≤ ((Tfin225 S p.1 p.2).card : ℝ)),
          ((Tfin225 S p.1 p.2).card : ℝ))
        ≤ ∑ _p ∈ G.filter (fun p => ¬ t0 ≤ ((Tfin225 S p.1 p.2).card : ℝ)), t0 :=
          Finset.sum_le_sum (fun p hp =>
            le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hp).2))
      _ = ((G.filter (fun p => ¬ t0 ≤ ((Tfin225 S p.1 p.2).card : ℝ))).card : ℝ) * t0 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (G.card : ℝ) * t0 :=
          mul_le_mul_of_nonneg_right
            (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) ht0nn
      _ = t0 * (G.card : ℝ) := by ring
  linarith [hsplit, hsmall, hFirst']

/-- Engel step 2: `t0²·#good ≤ Σ_{p:|T_p|≥t0}|T_p|²` from `FirstMoment247`
(Cauchy over the big filter, Sub214 `pow_sum_le_card_pow_mul_sum_pow214`). -/
theorem sum_Tfin_sq_ge247 {C : ℝ} {kf N : ℕ} [NeZero N] {S : Finset (ZMod N)}
    (hFirst : FirstMoment247 (C := C) (kf := kf) S) :
    (((S.card : ℝ) * Real.exp (-(C * (B237 kf) ^ 12)) / 2) ^ 2)
        * (((S ×ˢ S).filter
            (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S)).card : ℝ)
      ≤ ∑ p ∈ ((S ×ˢ S).filter
            (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S)).filter
            (fun p => ((S.card : ℝ) * Real.exp (-(C * (B237 kf) ^ 12)) / 2)
              ≤ ((Tfin225 S p.1 p.2).card : ℝ)),
          (((Tfin225 S p.1 p.2).card : ℝ)) ^ 2 := by
  classical
  set G := (S ×ˢ S).filter
    (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S) with hGdef
  set t0 := (S.card : ℝ) * Real.exp (-(C * (B237 kf) ^ 12)) / 2 with ht0def
  have ht0nn : (0 : ℝ) ≤ t0 := by
    rw [ht0def]
    positivity
  by_cases hG0 : G.card = 0
  · have h0 : t0 ^ 2 * (G.card : ℝ) = 0 := by simp [hG0]
    rw [h0]
    exact Finset.sum_nonneg (fun p _ => pow_nonneg (Nat.cast_nonneg _) _)
  · have hGposR : (0 : ℝ) < (G.card : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hG0
    set G' := G.filter (fun p => t0 ≤ ((Tfin225 S p.1 p.2).card : ℝ)) with hG'def
    have hSumbig : t0 * (G.card : ℝ)
        ≤ ∑ p ∈ G', ((Tfin225 S p.1 p.2).card : ℝ) := by
      have h := sum_Tfin_card_ge_t0247 hFirst
      rwa [← ht0def, ← hGdef, ← hG'def] at h
    have hC := Erdos787Analytic.Sub214OffDiag.pow_sum_le_card_pow_mul_sum_pow214 G'
      (fun p => ((Tfin225 S p.1 p.2).card : ℝ)) (fun p _ => Nat.cast_nonneg _) 1
    have hC2 : (∑ p ∈ G', ((Tfin225 S p.1 p.2).card : ℝ)) ^ 2
        ≤ (G'.card : ℝ) * ∑ p ∈ G', (((Tfin225 S p.1 p.2).card : ℝ)) ^ 2 := by
      simpa using hC
    have hcardle : (G'.card : ℝ) ≤ (G.card : ℝ) := by
      rw [hG'def]
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    have hnn2 : (0 : ℝ) ≤ ∑ p ∈ G', (((Tfin225 S p.1 p.2).card : ℝ)) ^ 2 :=
      Finset.sum_nonneg (fun p _ => pow_nonneg (Nat.cast_nonneg _) _)
    have hchain : (t0 * (G.card : ℝ)) ^ 2
        ≤ (G.card : ℝ) * ∑ p ∈ G', (((Tfin225 S p.1 p.2).card : ℝ)) ^ 2 :=
      le_trans (pow_le_pow_left₀ (mul_nonneg ht0nn (Nat.cast_nonneg _)) hSumbig 2)
        (le_trans hC2 (mul_le_mul_of_nonneg_right hcardle hnn2))
    have hle : (t0 ^ 2 * (G.card : ℝ)) * (G.card : ℝ)
        ≤ (∑ p ∈ G', (((Tfin225 S p.1 p.2).card : ℝ)) ^ 2) * (G.card : ℝ) := by
      have e1 : (t0 * (G.card : ℝ)) ^ 2 = (t0 ^ 2 * (G.card : ℝ)) * (G.card : ℝ) := by ring
      have e2 : (G.card : ℝ) * (∑ p ∈ G', (((Tfin225 S p.1 p.2).card : ℝ)) ^ 2)
          = (∑ p ∈ G', (((Tfin225 S p.1 p.2).card : ℝ)) ^ 2) * (G.card : ℝ) := by ring
      linarith [hchain, e1, e2]
    exact le_of_mul_le_mul_right hle hGposR

/-- `#good ≥ |S|²·exp(−C·(B237 kf)^12)` (KM at `S` + `pairSet ≥ midRep` +
log budget `log(2N/|S|) ≤ B237 kf` from the density floor). -/
theorem card_good_ge247 {C : ℝ} (hCnn : 0 ≤ C)
    (hKM : Erdos787Analytic.Sub230KMHp1.KMInput230 C)
    {kf N : ℕ} [NeZero N] (hNodd : Odd N) (hkf2 : 2 ≤ kf) {S : Finset (ZMod N)}
    (hdens : (1 / (34 * (Sub69MdblBound.Mdbl kf) ^ 4)) * (N : ℝ) ≤ (S.card : ℝ)) :
    (S.card : ℝ) ^ 2 * Real.exp (-(C * (B237 kf) ^ 12))
      ≤ (((S ×ˢ S).filter
          (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S)).card : ℝ) := by
  classical
  obtain ⟨hℓnn, hℓle⟩ :=
    Erdos787Analytic.Sub230KMHp1.log_two_mul_div_le230 hkf2 hdens
  have hlogB : Real.log (2 * (N : ℝ) / (S.card : ℝ)) ≤ B237 kf := hℓle
  have hBnn : (0 : ℝ) ≤ B237 kf := B237_nonneg237 (by omega)
  have hexp : Real.exp (-(C * (B237 kf) ^ 12))
      ≤ Real.exp (-(C * (Real.log (2 * (N : ℝ) / (S.card : ℝ))) ^ 12)) := by
    apply Real.exp_le_exp.mpr
    have hpowle : (Real.log (2 * (N : ℝ) / (S.card : ℝ))) ^ 12 ≤ (B237 kf) ^ 12 :=
      pow_le_pow_left₀ hℓnn hlogB 12
    have hmul := mul_le_mul_of_nonneg_left hpowle hCnn
    linarith [hmul]
  have h1 : (S.card : ℝ) ^ 2 * Real.exp (-(C * (B237 kf) ^ 12))
      ≤ Sub44Propagation.midRepSum44 S :=
    le_trans (mul_le_mul_of_nonneg_left hexp (sq_nonneg _)) (midRep_ge_KM235 hKM S)
  have h2 := midRep_le_pairSet241b hNodd (S := S) (V := S) (Finset.Subset.refl S)
  exact le_trans h1 h2

/-- **`hBig237` modulo `FirstMoment247` + `KMInput230`** (density floor,
`2≤kf`, odd `N`): Engel (§3) + `#good` lower bound + `L·e^{−2CΛ₁^{12}} ≤ 2`. -/
theorem hBig237_of_firstMoment247 {C : ℝ} (hCnn : 0 ≤ C)
    (hKM : Erdos787Analytic.Sub230KMHp1.KMInput230 C)
    {kf N : ℕ} [NeZero N] (hNodd : Odd N) (hkf2 : 2 ≤ kf) {S : Finset (ZMod N)}
    (hdens : (1 / (34 * (Sub69MdblBound.Mdbl kf) ^ 4)) * (N : ℝ) ≤ (S.card : ℝ))
    (hFirst : FirstMoment247 (C := C) (kf := kf) S) :
    (S.card : ℝ) ^ 4 * (Real.exp (-(C * (B237 kf) ^ 12))) ^ 4
        * Real.exp (-(2 * (C * (B237 kf + C * (B237 kf) ^ 12 + 2) ^ 12))) / 8
      ≤ ∑ p ∈ ((S ×ˢ S).filter
            (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S)).filter
            (fun p => ((S.card : ℝ) * Real.exp (-(C * (B237 kf) ^ 12)) / 2)
              ≤ ((Tfin225 S p.1 p.2).card : ℝ)),
          (((Tfin225 S p.1 p.2).card : ℝ)) ^ 2 := by
  classical
  set L := Real.exp (-(C * (B237 kf) ^ 12)) with hLdef
  set Λ₁ := B237 kf + C * (B237 kf) ^ 12 + 2 with hΛdef
  set t0 := (S.card : ℝ) * L / 2 with ht0def
  have hBnn : (0 : ℝ) ≤ B237 kf := B237_nonneg237 (by omega)
  have hCBnn : (0 : ℝ) ≤ C * (B237 kf) ^ 12 :=
    mul_nonneg hCnn (pow_nonneg hBnn 12)
  have hLpos : (0 : ℝ) < L := by rw [hLdef]; exact Real.exp_pos _
  have ht0nn : (0 : ℝ) ≤ t0 := by
    rw [ht0def]
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hLpos.le) (by norm_num)
  have hLle1 : L ≤ 1 := by
    rw [hLdef]
    have h := Real.exp_le_exp.mpr (show (-(C * (B237 kf) ^ 12) : ℝ) ≤ 0 by linarith [hCBnn])
    simpa using h
  have hΛnn : (0 : ℝ) ≤ Λ₁ := by rw [hΛdef]; linarith [hBnn, hCBnn]
  have hEle1 : Real.exp (-(2 * (C * Λ₁ ^ 12))) ≤ 1 := by
    have hnn : (0 : ℝ) ≤ 2 * (C * Λ₁ ^ 12) :=
      mul_nonneg (by norm_num) (mul_nonneg hCnn (pow_nonneg hΛnn 12))
    have h := Real.exp_le_exp.mpr (show (-(2 * (C * Λ₁ ^ 12)) : ℝ) ≤ 0 by linarith [hnn])
    simpa using h
  have hLE2 : L * Real.exp (-(2 * (C * Λ₁ ^ 12))) ≤ 2 := by
    have h := mul_le_mul hLle1 hEle1 (Real.exp_pos _).le (by norm_num)
    simp at h
    linarith [h]
  have hA := sum_Tfin_sq_ge247 hFirst
  rw [← hLdef, ← ht0def] at hA
  have hB := card_good_ge247 hCnn hKM hNodd hkf2 hdens
  rw [← hLdef] at hB
  have hsnn : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
  have hstep2 : (S.card : ℝ) ^ 4 * L ^ 3 / 4
      ≤ t0 ^ 2 * (((S ×ˢ S).filter
          (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S)).card : ℝ) := by
    have h1 : t0 ^ 2 * ((S.card : ℝ) ^ 2 * L)
        ≤ t0 ^ 2 * (((S ×ˢ S).filter
            (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S)).card : ℝ) :=
      mul_le_mul_of_nonneg_left hB (pow_nonneg ht0nn 2)
    have heq : t0 ^ 2 * ((S.card : ℝ) ^ 2 * L) = (S.card : ℝ) ^ 4 * L ^ 3 / 4 := by
      rw [ht0def]
      ring
    linarith [h1, heq]
  have hs4L3nn : (0 : ℝ) ≤ (S.card : ℝ) ^ 4 * L ^ 3 :=
    mul_nonneg (pow_nonneg hsnn 4) (pow_nonneg hLpos.le 3)
  have hstep3 : (S.card : ℝ) ^ 4 * L ^ 4 * Real.exp (-(2 * (C * Λ₁ ^ 12))) / 8
      ≤ (S.card : ℝ) ^ 4 * L ^ 3 / 4 := by
    have hmul := mul_le_mul_of_nonneg_left hLE2 hs4L3nn
    have e1 : (S.card : ℝ) ^ 4 * L ^ 4 * Real.exp (-(2 * (C * Λ₁ ^ 12)))
        = ((S.card : ℝ) ^ 4 * L ^ 3) * (L * Real.exp (-(2 * (C * Λ₁ ^ 12)))) := by ring
    rw [e1]
    linarith [hmul]
  exact le_trans hstep3 (le_trans hstep2 hA)

/-- **`Scale236` at produced tuples modulo `FirstMoment247` + `KMInput230`**
(budget `hkfBig` from Sub237 `exists_kf0_scale237`; composed via Sub237
`Scale236_produced_of_big237`). -/
theorem Scale236_produced_of_247 {C : ℝ} (hC : 0 < C)
    {kf N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hkfBig : C * (B237 kf + C * (B237 kf) ^ 12 + 2) ^ 12 ≤ (kf : ℝ))
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f)
    (hKM : Erdos787Analytic.Sub230KMHp1.KMInput230 C)
    (hFirst : FirstMoment247 (C := C) (kf := kf) (X''.image f)) :
    Scale236 (kf := kf) (X''.image f)
      (Sub57FinalAssembly.tau1Canon (X''.image f))
      (8 * Real.exp (363 * (kf : ℝ))) C := by
  classical
  have hprod0 := hprod
  obtain ⟨hdata, _hthrX, _hY0Y, _hY0diag, _hXpsub, _hdouble, _hXpdiag, hXpne,
    _hthrXp, _hXsub, hhalf, hf, _hNgt, _hNle, hNbound, hNodd⟩ := hprod
  have hk2 : 2 ≤ kf :=
    (Erdos787Analytic.Sub215FourierPair.hk88_of_threshold215 hdata).2
  have hdens34 := Erdos787Analytic.Sub230KMHp1.density34_min230 hk2 hXpne hhalf hf hNbound
  have hBig := hBig237_of_firstMoment247 hC.le hKM hNodd hk2 hdens34 hFirst
  exact Scale236_produced_of_big237 hC hkfBig hprod0 hBig

/-! ## §4. KM fibre bound at level 1, and its exact shortfall -/

/-- `GT₁∩U¹` is the const-tuple image of `U` (`U⊆S`). -/
theorem GT1_filter_eq247 {N : ℕ} [NeZero N] {S U : Finset (ZMod N)} (hUS : U ⊆ S) :
    (goodTuples (Sub31ZModConfig.midpointGoodPred S) 1).filter
        (fun y => ∀ j, y j ∈ U)
      = U.image (fun a => (fun _ : Fin 1 => a)) := by
  classical
  rw [goodTuples_one_eq_image235 S]
  ext y
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨a, _haS, rfl⟩, hyU⟩
    exact ⟨a, hyU 0, rfl⟩
  · rintro ⟨a, haU, rfl⟩
    exact ⟨⟨a, hUS haU, rfl⟩, fun _ => haU⟩

/-- Sums over `GT₁∩U¹` as sums over `a∈U` of the constant tuple. -/
theorem sum_GT1_eq_sum_U247 {N : ℕ} [NeZero N] {S U : Finset (ZMod N)} (hUS : U ⊆ S)
    (f : (Fin 1 → ZMod N) → ℝ) :
    (∑ y ∈ (goodTuples (Sub31ZModConfig.midpointGoodPred S) 1).filter
        (fun y => ∀ j, y j ∈ U), f y)
      = ∑ a ∈ U, f (fun _ : Fin 1 => a) := by
  classical
  rw [GT1_filter_eq247 hUS]
  exact Finset.sum_image (fun x _ y _ hxy => by
    have h0 := congrFun hxy (0 : Fin 1)
    simpa using h0)

/-- **KM fibre bound** (level 1): `Σ_{a∈U}pairSet(E_a∩U) ≥
exp(−CΛ_t^{12})·pairSet(U)²/(2|U|)` with `t=pairSet(U)/(2|U|)`,
`Λ_t=log(2N/t)` (per-fibre KM `pairSet≥midRep≥|W|²e^{−C(log(2N/|W|))^{12}}`
for `|W|≥t`, Cauchy `Σ|W_a|²≥pairSet(U)²/|U|`, split at `t`). This is the
best the `KMInput230` route gives at level 1; PairStep needs the extra
numeric hypothesis of `PairStep_one_of_KMnumeric247`, which fails at
produced scale (header: `Λ_t≫1`, RHS `≳1`). -/
theorem sum_pairSet_fibre_ge_KM247 {C : ℝ} (hCnn : 0 ≤ C)
    (hKM : Erdos787Analytic.Sub230KMHp1.KMInput230 C)
    {N : ℕ} [NeZero N] (hNodd : Odd N) {S U : Finset (ZMod N)} (hUS : U ⊆ S)
    (hUpos : 0 < U.card) :
    Real.exp (-(C * (Real.log (2 * (N : ℝ)
        / ((pairSet241c S U) / (2 * (U.card : ℝ)))) ^ 12)))
        * ((pairSet241c S U) ^ 2 / (2 * (U.card : ℝ)))
      ≤ ∑ a ∈ U, pairSet241c S (Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a) ∩ U) := by
  classical
  set P := pairSet241c S U with hPdef
  set t := P / (2 * (U.card : ℝ)) with htdef
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hUposR : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast hUpos
  have hPge : (U.card : ℝ) ≤ P := by
    rw [hPdef]
    exact card_le_pairSet241c hUS
  have hPpos : (0 : ℝ) < P := lt_of_lt_of_le hUposR hPge
  have htpos : (0 : ℝ) < t := by
    rw [htdef]
    exact div_pos hPpos (mul_pos (by norm_num) hUposR)
  have hper : ∀ a ∈ U,
      t ≤ (((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a) ∩ U).card : ℝ)) →
      (((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a) ∩ U).card : ℝ)) ^ 2
          * Real.exp (-(C * (Real.log (2 * (N : ℝ) / t)) ^ 12))
        ≤ pairSet241c S (Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a) ∩ U) := by
    intro a _haU hat
    set W := Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a) ∩ U with hWdef
    have hWS : W ⊆ S := by
      rw [hWdef]
      exact Finset.Subset.trans Finset.inter_subset_left
        (Sub38ExtensionEnergy.extSet38_subset S 1 _)
    have hWposR : (0 : ℝ) < (W.card : ℝ) := lt_of_lt_of_le htpos hat
    have hWleN : (W.card : ℝ) ≤ (N : ℝ) := by
      have h := Finset.card_le_univ W
      rw [ZMod.card N] at h
      exact_mod_cast h
    have hlognn : (0 : ℝ) ≤ Real.log (2 * (N : ℝ) / (W.card : ℝ)) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ hWposR]
      linarith [hWleN, hNposR]
    have hlogle : Real.log (2 * (N : ℝ) / (W.card : ℝ))
        ≤ Real.log (2 * (N : ℝ) / t) :=
      Real.log_le_log (div_pos (mul_pos (by norm_num) hNposR) hWposR)
        (div_le_div_of_nonneg_left (by linarith [hNposR]) htpos hat)
    have hexp : Real.exp (-(C * (Real.log (2 * (N : ℝ) / t)) ^ 12))
        ≤ Real.exp (-(C * (Real.log (2 * (N : ℝ) / (W.card : ℝ))) ^ 12)) := by
      apply Real.exp_le_exp.mpr
      have hpowle : (Real.log (2 * (N : ℝ) / (W.card : ℝ))) ^ 12
          ≤ (Real.log (2 * (N : ℝ) / t)) ^ 12 :=
        pow_le_pow_left₀ hlognn hlogle 12
      have hmul := mul_le_mul_of_nonneg_left hpowle hCnn
      linarith [hmul]
    have hKMW := midRep_ge_KM235 hKM W
    have hmidle := midRep_le_pairSet241b hNodd hWS
    exact le_trans (mul_le_mul_of_nonneg_left hexp
      (pow_nonneg (Nat.cast_nonneg _) 2)) (le_trans hKMW hmidle)
  have hsumW : (∑ a ∈ U,
        (((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a) ∩ U).card : ℝ))) = P := by
    rw [hPdef, ← sum_inter_Ecard_eq_pairSet241c hUS]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.inter_comm]
  have hCauchy : P ^ 2 ≤ (U.card : ℝ)
      * ∑ a ∈ U, (((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a) ∩ U).card : ℝ)) ^ 2 := by
    have h := Erdos787Analytic.Sub214OffDiag.pow_sum_le_card_pow_mul_sum_pow214 U
      (fun a => (((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a) ∩ U).card : ℝ)))
      (fun a _ => Nat.cast_nonneg _) 1
    rw [hsumW] at h
    simpa using h
  have hsplit := Finset.sum_filter_add_sum_filter_not U
    (fun a => t ≤ (((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a) ∩ U).card : ℝ)))
    (fun a => (((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a) ∩ U).card : ℝ)) ^ 2)
  have hsmall : (∑ a ∈ U.filter
        (fun a => ¬ t ≤ (((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a) ∩ U).card : ℝ))),
        (((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a) ∩ U).card : ℝ)) ^ 2)
      ≤ t * P := by
    calc (∑ a ∈ U.filter
          (fun a => ¬ t ≤ (((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a) ∩ U).card : ℝ))),
          (((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a) ∩ U).card : ℝ)) ^ 2)
        ≤ ∑ a ∈ U.filter
            (fun a => ¬ t ≤ (((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a) ∩ U).card : ℝ))),
            t * (((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a) ∩ U).card : ℝ)) := by
          apply Finset.sum_le_sum
          intro a ha
          have hlt : (((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a) ∩ U).card : ℝ)) < t :=
            lt_of_not_ge (Finset.mem_filter.mp ha).2
          rw [pow_two]
          exact mul_le_mul_of_nonneg_right hlt.le (Nat.cast_nonneg _)
      _ ≤ t * ∑ a ∈ U,
            (((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a) ∩ U).card : ℝ)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun a _ _ => mul_nonneg htpos.le (Nat.cast_nonneg _))
      _ = t * P := by rw [hsumW]
  have hbigge : P ^ 2 / (2 * (U.card : ℝ))
      ≤ ∑ a ∈ U.filter
          (fun a => t ≤ (((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a) ∩ U).card : ℝ))),
          (((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a) ∩ U).card : ℝ)) ^ 2 := by
    have htP : t * P = P ^ 2 / (2 * (U.card : ℝ)) := by
      rw [htdef]
      field_simp
    have hle : P ^ 2 / (U.card : ℝ)
        ≤ ∑ a ∈ U, (((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a) ∩ U).card : ℝ)) ^ 2 :=
      (div_le_iff₀ hUposR).mpr (by linarith [hCauchy])
    have e2u : P ^ 2 / (U.card : ℝ) = 2 * (P ^ 2 / (2 * (U.card : ℝ))) := by
      field_simp
    linarith [hsplit, hsmall, hle, htP, e2u]
  calc Real.exp (-(C * (Real.log (2 * (N : ℝ) / t)) ^ 12)) * (P ^ 2 / (2 * (U.card : ℝ)))
      ≤ Real.exp (-(C * (Real.log (2 * (N : ℝ) / t)) ^ 12))
          * ∑ a ∈ U.filter
              (fun a => t ≤ (((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a) ∩ U).card : ℝ))),
              (((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a) ∩ U).card : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left hbigge (Real.exp_pos _).le
    _ = ∑ a ∈ U.filter
          (fun a => t ≤ (((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a) ∩ U).card : ℝ))),
          ((((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a) ∩ U).card : ℝ)) ^ 2
            * Real.exp (-(C * (Real.log (2 * (N : ℝ) / t)) ^ 12))) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        ring
    _ ≤ ∑ a ∈ U.filter
          (fun a => t ≤ (((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a) ∩ U).card : ℝ))),
          pairSet241c S (Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a) ∩ U) :=
        Finset.sum_le_sum (fun a ha =>
          hper a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2)
    _ ≤ ∑ a ∈ U, pairSet241c S
          (Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a) ∩ U) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun a _ _ => Nat.cast_nonneg _)

/-- **PairStep at `k=1` modulo `KMInput230` + the explicit numeric
hypothesis `hnum247`** (`2·midRep(U)|U|² ≤ e^{−CΛ_t^{12}}·pairSet(U)²`):
`F₂(U) ≥ Σ_{a∈U}pairSet(E_a∩U)` (§1 at `k=1` + `GT₁` identification),
KM fibre bound (§4), crude `F₁(U) ≤ |U||S|`. Header: `hnum247` is
essentially unsatisfiable at produced scale (`Λ_t≫1`, RHS `≳1` in all
models) — KM cannot prove PairStep; `D2` input (§1/§2) is the route. -/
theorem PairStep_one_of_KMnumeric247 {C : ℝ} (hCnn : 0 ≤ C)
    (hKM : Erdos787Analytic.Sub230KMHp1.KMInput230 C)
    {N : ℕ} [NeZero N] (hNodd : Odd N) {S U : Finset (ZMod N)} (hUS : U ⊆ S)
    (hUpos : 0 < U.card)
    (hnum : 2 * Sub44Propagation.midRepSum44 U * (U.card : ℝ) ^ 2
      ≤ Real.exp (-(C * (Real.log (2 * (N : ℝ)
          / ((pairSet241c S U) / (2 * (U.card : ℝ)))) ^ 12)))
        * (pairSet241c S U) ^ 2) :
    Sub44Propagation.midRepSum44 U * Fmass231 S 1 U
      ≤ (S.card : ℝ) * Fmass231 S (1 + 1) U := by
  classical
  have hUposR : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast hUpos
  have hF2ge : (∑ a ∈ U, pairSet241c S
        (Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a) ∩ U))
      ≤ Fmass231 S (1 + 1) U := by
    have h1 := sum_pairSet_le_Fmass_succ247 S U 1
    rw [sum_GT1_eq_sum_U247 hUS
      (fun y => pairSet241c S (Sub38ExtensionEnergy.extSet38 S 1 y ∩ U))] at h1
    exact h1
  have hF1le : Fmass231 S 1 U ≤ (U.card : ℝ) * (S.card : ℝ) := by
    have h1 : Fmass231 S 1 U
        = ∑ a ∈ U, ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a)).card : ℝ) := by
      show (∑ y ∈ (goodTuples (Sub31ZModConfig.midpointGoodPred S) 1).filter
          (fun y => ∀ j, y j ∈ U),
          ((Sub38ExtensionEnergy.extSet38 S 1 y).card : ℝ)) = _
      rw [sum_GT1_eq_sum_U247 hUS
        (fun y => ((Sub38ExtensionEnergy.extSet38 S 1 y).card : ℝ))]
    rw [h1]
    calc (∑ a ∈ U, ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a)).card : ℝ))
        ≤ ∑ _a ∈ U, (S.card : ℝ) :=
          Finset.sum_le_sum (fun a _ => by
            exact_mod_cast Finset.card_le_card
              (Sub38ExtensionEnergy.extSet38_subset S 1 _))
      _ = (U.card : ℝ) * (S.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hKMle := sum_pairSet_fibre_ge_KM247 hCnn hKM hNodd hUS hUpos
  have hmidnn : (0 : ℝ) ≤ Sub44Propagation.midRepSum44 U := midRepSum44_nonneg235 U
  have hB : Sub44Propagation.midRepSum44 U * (U.card : ℝ)
      ≤ Real.exp (-(C * (Real.log (2 * (N : ℝ)
          / ((pairSet241c S U) / (2 * (U.card : ℝ)))) ^ 12)))
        * ((pairSet241c S U) ^ 2 / (2 * (U.card : ℝ))) := by
    have e : Real.exp (-(C * (Real.log (2 * (N : ℝ)
          / ((pairSet241c S U) / (2 * (U.card : ℝ)))) ^ 12)))
        * ((pairSet241c S U) ^ 2 / (2 * (U.card : ℝ)))
      = (Real.exp (-(C * (Real.log (2 * (N : ℝ)
          / ((pairSet241c S U) / (2 * (U.card : ℝ)))) ^ 12)))
        * (pairSet241c S U) ^ 2) / (2 * (U.card : ℝ)) := by ring
    rw [e, le_div_iff₀ (mul_pos (by norm_num) hUposR)]
    linarith [hnum]
  have hA : Sub44Propagation.midRepSum44 U * Fmass231 S 1 U
      ≤ Sub44Propagation.midRepSum44 U * ((U.card : ℝ) * (S.card : ℝ)) :=
    mul_le_mul_of_nonneg_left hF1le hmidnn
  have hC : Sub44Propagation.midRepSum44 U * ((U.card : ℝ) * (S.card : ℝ))
      = (S.card : ℝ) * (Sub44Propagation.midRepSum44 U * (U.card : ℝ)) := by ring
  have hD : (S.card : ℝ) * (Sub44Propagation.midRepSum44 U * (U.card : ℝ))
      ≤ (S.card : ℝ) * (Real.exp (-(C * (Real.log (2 * (N : ℝ)
          / ((pairSet241c S U) / (2 * (U.card : ℝ)))) ^ 12)))
        * ((pairSet241c S U) ^ 2 / (2 * (U.card : ℝ)))) :=
    mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg _)
  have hE : (S.card : ℝ) * (Real.exp (-(C * (Real.log (2 * (N : ℝ)
          / ((pairSet241c S U) / (2 * (U.card : ℝ)))) ^ 12)))
        * ((pairSet241c S U) ^ 2 / (2 * (U.card : ℝ))))
      ≤ (S.card : ℝ) * ∑ a ∈ U, pairSet241c S
          (Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a) ∩ U) :=
    mul_le_mul_of_nonneg_left hKMle (Nat.cast_nonneg _)
  have hstep : Sub44Propagation.midRepSum44 U * Fmass231 S 1 U
      ≤ (S.card : ℝ) * ∑ a ∈ U, pairSet241c S
          (Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a) ∩ U) := by
    linarith [hA, hC, hD, hE]
  exact le_trans hstep (mul_le_mul_of_nonneg_left hF2ge (Nat.cast_nonneg _))

end Erdos787Analytic.Sub247Pairstep

#print axioms Erdos787Analytic.Sub247Pairstep.sum_pairSet_le_Fmass_succ247
#print axioms Erdos787Analytic.Sub247Pairstep.PairStep_at_U_of_pairSet247
#print axioms Erdos787Analytic.Sub247Pairstep.PairStep241b_of_FibrePairEquid247
#print axioms Erdos787Analytic.Sub247Pairstep.HF235_produced_of_247
#print axioms Erdos787Analytic.Sub247Pairstep.card_sq_gt_of_midRep_gt247
#print axioms Erdos787Analytic.Sub247Pairstep.PairStep241b_of_gap247
#print axioms Erdos787Analytic.Sub247Pairstep.HF235_produced_of_gap247
#print axioms Erdos787Analytic.Sub247Pairstep.sum_Tfin_card_ge_t0247
#print axioms Erdos787Analytic.Sub247Pairstep.sum_Tfin_sq_ge247
#print axioms Erdos787Analytic.Sub247Pairstep.card_good_ge247
#print axioms Erdos787Analytic.Sub247Pairstep.hBig237_of_firstMoment247
#print axioms Erdos787Analytic.Sub247Pairstep.Scale236_produced_of_247
#print axioms Erdos787Analytic.Sub247Pairstep.GT1_filter_eq247
#print axioms Erdos787Analytic.Sub247Pairstep.sum_GT1_eq_sum_U247
#print axioms Erdos787Analytic.Sub247Pairstep.sum_pairSet_fibre_ge_KM247
#print axioms Erdos787Analytic.Sub247Pairstep.PairStep_one_of_KMnumeric247
