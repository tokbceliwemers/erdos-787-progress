# Proof status — 1/13 lower bound

_Last updated: when Sub228 was integrated. This file is status info only;
no Lean module was renamed, moved, or deleted to produce it._

> **STANDING INSTRUCTION (user, 2026-12-12): use 5 subagents in parallel**
> on independent scratch tasks; the main agent integrates their results.
> Subagents write only scratch files under `C:\Temp\opencode\` and must
> never edit `proofs/`, `verify_all.py`, `README.md`, or this file.
> On every resume/compact: relaunch up to five `general`/`explore`
> subagents (verify scratch Lean with `lake env lean <scratch>` from
> `proofs\analytic`, retry once on olean sharing errors) covering:
> (1) pending scratch verification/integration prep, (2) verdict audits
> of the latest Sub-scratches, (3) the greedy-residual paper step,
> (4) `YTransfer253`/`UniformInt252`-at-produced-tuples, (5) minimal
> remaining named inputs to close `Sub248AssemblyTA` /
> the user's `UniformInt252 X'' K` shortcut. Do not forget this.

## 0. Independent audit through Sub364 (2026-12-12) — READ FIRST

Source: `C:\Temp\Erdos787Handoff364.md`. All four scratch files
(`Erdos787Audit364/Bridge364/Eta364/RankSplit364.lean`) independently
re-verified by main agent: `lake env lean` EXIT 0 each, standard
axioms only. **These findings supersede optimistic readings of the
Sub361 capstone below.**

1. **`KmInputs277` is formally REFUTED for every choice of constants**
   (`RootAudit364.not_dblEta`, `no_KmInputs277`): the literal
   `DblEtaRepaired277` field admits a singleton `Stage2Shape269`
   counterexample (large prime `p>17·2^2100`, `d0=0`, `|A₂|=⌈p/2⌉`,
   `X=Y=Bδ=C={0}`, `d=0`, `k'=1`: fourth-power budget forces
   `Dpar≤2100` but `|-F|≥p/17>2^2100`). **Stop trying to discharge
   this field verbatim.** This is a formulation failure (dropped
   quantifier witnesses), not a counterexample to the bound.
   Repair: preserve actual Bohr identities/densities/stage witnesses
   through Sub321:515–579 and Sub312:857–913 (don't drop defining
   equalities); at `ε₀=1/4` the needed `2·(2^{−1/32})^{k'}≤1/128`
   holds with `k'=max(k,256)`; keep `_hrank/_hfloor/_hfloorU/_hrankK63`
   at Sub361:2461–2467 instead of discarding them.
2. **Eta obstruction persists after narrowing scope**
   (`RootEta364.eta_fit_rank_cap`): under scaled-cube hypotheses
   `11r' ≤ Dpar+4` is forced (`b=11` for `0≤δ≤1/1024`, `δNᵢ≥3`).
   With `Dpar+2≤525(d0+2)²` this forces `r'=O((d0+2)²)` — current
   general rank bound does not give that. Options: prove stronger
   rank restriction for actual nonterminal outputs, terminate at
   high rank by another argument, or replace global `|-F|`
   comparison by a genuinely local sampling estimate (denominator
   change alone is not a proof — re-derive invariance + budget).
3. **Correct endpoint (Lean-checked, `Erdos787Bridge364`)**:
   arbitrary-host bound follows from (1) `KMInput230le265 C`
   (corrected form; literal `KMInput230`/`KMInput233` refuted at
   `M=1,T={0,1}` — Sub361:4212–4216 already returns the `le` form)
   **plus** (2) eventual `WeightedAt kf` (`∃W, ∀kf≥W, WeightedAt kf`,
   the Sub233 weighted inequality at large produced scales only).
   KM formalization alone does **not** discharge WeightedAt —
   separate research objective. Simpler endpoint also checked:
   `∀kf≥K0, CountingInputProd233 kf`.
4. **Rank-one shortcut (Lean-checked, `Erdos787RankSplit364`)**:
   split interval into two rectangularly encodable intervals,
   retain denser (no density loss, `4|A'|≥|A|`, Freiman2, no
   midpoint-count increase), lift rank 1→2. Suggested use:
   `R=max(r,2)`, `B=⌈1024·R·T271Strong273(R)⌉`, invoke
   `Reduced810Form273` directly at reduced rank 2 instead of
   solving prime-gap + arbitrary-Bohr packaging; absorb factor 4
   (size) / 16 (many-triples) in terminal constants; effective-rank
   costs to recheck. Adjusted-cube repair: choose regular adjusted
   cube after prime sides but *before* μ₂ averaging (Sub347 route);
   Sub360's free centre alone insufficient.

**Orders:** verify audits (done) → update status (this section) →
repair actual-stage eta obstruction → integrate rank-two reduction →
attack eventual WeightedAt independently → only then assemble another
capstone, with remaining assumptions audited for consistency first.
A proof of an implication with an empty antecedent is not progress.

### 0b. Independent review 403 (2026-12-12) — KmInputs283 ABANDONED

`RootRho403.no_legacy_record` (now
`Sub405Local403.Rho.no_legacy_record`, integrated+verified):
**¬Nonempty KmInputs283** — universal `RhoLog283` false
(`d0=max 30 (Lb272 K63)`, `ρ=2^{-((d0+2)^2+1)}`). Do not inhabit
Sub399's record (also its `kmInput230le286` takes `hmany` as input).
Replacement route (scratch reproduced EXIT 0, integrated as
Sub404/405/406, builds + selected verify PASS each; scratch
originals in `C:\Temp\Erdos787*403.lean` preserved):
`Sub404Adjusted403` (regular cube chosen BEFORE translate;
no Ratio286/WideRatio), `Sub405Local403` (padded local density
increment charging produced pair), `Sub406Step403.reduced_step`
+ `.rank_one_step` (genuine `(1+1/1024)` gain, `m(T)≤m(A)`,
terminal `2^{-62}` rank-1). Remaining: `arbitrary_box_step`
simultaneous small-coordinate slicing (handoff §2, proposed
`B=2a(50+41b)+a(38+2b)b+Lc(K+a+1)+140`), finite-increment
induction (§3, no frozen seqCfg), target
`∃C>0, KMInput230le265 C` with NO hidden terminal assumption,
and WeightedAt via subfamily average-energy target (§4:
`H⊆G`, `Σ_H|E_y|≥τ|G|/2`, `e_y≥2|E_y|²/F` on `H` — unproved).
- **KM input UNCONDITIONAL** (`Sub411ArbitraryBox` +
  `Sub412KMFinal.exists_KMInput412`, builds + selected verify
  PASS): `arbitrary_box_step407` at handoff B unchanged;
  `kmInput_uncond407` (Sub410, finite-increment induction,
  no `hmany`/record) instantiated at `B407`. Also integrated:
  Sub407WeightedSub (WeightedAt ⇔ small-fibre mass `hsmall`,
  CS-on-`pairEnergy38` refuted — it is first-power restricted
  sum over `2S={z+z}`, diagonal `e_y≥|E_y|` proved),
  Sub408Constants (B/J/C log arithmetic), Sub409Slicing,
  Sub410Iteration. **Only remaining input to Sub401 endpoint:
  eventual `WeightedAt`** (Sub407's `hsmall`/`hbad` fibre-mass
  statement at produced tuples).
- **WeightedAt routes adjudicated** (`Sub413HsmallTest`/
  `Sub414WeightedRge2`/`Sub415WeightedFourier`, integrated+
  verified): `hsmall` FALSE at AP scale (all fibres `>F/2`);
  diagonal/`τ(r)≤F` FALSE at produced tuples
  (`2F²<exp(kf¹³/2048)≤|Xp|`, pointwise ratio≥1 sharp);
  pairing CS false for first-power `pairEnergy38`.
  Fourier main term needs `Hfourier413`
  (`‖Ŝ(ψ+ψ)‖≤α|E|/(2N)`) — does NOT follow from Sub317
  sampling/Chang (subgroup-coset counterexample to hoped
  contradiction); `2N≤F|S|` unconditional (Sub216 αF≥8).
  Viable remaining input: `SignedMainInput257(D219)`
  ≡ `TripleTau218(D219)` (Sub370; tail gain Sub219:962 proved).
  Refined (`Sub416WeightedCheck`/`Sub417SignedMain`/
  `Sub418TripleTau`): chain is TripleTau219(produced,∃D)⇒
  PartLower257⇒AvgPairWeak231⇒WeightedAt (`TripleTauAtProduced416`
  sole hyp, all side conditions discharged); SignedMain257
  (Sub263 def) ⇒ modulo one core `CoreS416`; AvgPairEighth220
  ⇒ WeightedAt proved; counting identity over goodTuples only
  (threshold split = remaining gap; aggregate-density alone
  insufficient — 100-fibre counterexample). Round-419 launched:
  r=1 averaged Fourier, general-r propagation/heredity,
  CoreS416 Spec split.
- **Round-419 integrated** (`Sub419CoreS`/`Sub420Propagate`/
  `Sub421AvgPair1`, verified): CoreS416 = inside term only;
  outside via Sub219 norm bound (not positivity); sole input
  `Inside419` (`InsideAbs419≤(1/4)ατ#good`; crude exceeds by
  `4N/τ(r)`). Propagation loses `4·Mdbl⁴` (fatal, proved);
  r=1 pointwise Fourier bound false (truncation counterexample);
  `SpecCard419` false for subgroups. Remaining: `Inside419`/
  `MainSigned419` genuine signed cancellation in `M_D`.
- **Decay + kernel integrated** (`Sub423Decay`/`Sub424Kernel`):
  B-decay vacuous (deviation `Θ(|S|³)`); Sub215 form is
  `Ŝ(ψ+ψ)·conj(Ê)²` (coset-verified); `closure(D)` =
  AddSubgroup.closure ⇒ kernel `K_D=|M_D|·1[ann]≥0`;
  `η≤τ/(8N)` for `r≥3` via `η²≤term219`. Remaining gap exactly
  `Inside424`: annihilator-density
  `(|M_D|/N)·weightedTriple218 ≥ main0 − (1/4)ατ#good`.
  Round-425 launched: ann⊆Bohr(Spec_η,ρ) + sampling
  equidistribution with free radius.
- **Two-coordinate deletion round** (`Sub432WFamily`/
  `Sub433AntiW`/`Sub434Parallelogram` integrated+verified;
  first Sub434 rewrite was broken, replaced by verified
  42,002-byte version): rich2 mass `Σ_{|V|T≥δP²}P≥δq_t` does NOT
  follow from counting+face (explicit two-type obstruction
  model δ=1/2,M=64 and δ=1/16,M=16000, rich mass <δq_t);
  del²(joint)⊆anti-W roots, anti-W mass∈(q_t/2,(1−δ)q_t]
  window — additive input must exclude anti-W mass
  >(1−δ)q_t. Parallelogram verdict (verified): centres don't
  determine cycles (shift fibre), corrected `ΣC4≤Par·q_{m+1}`,
  valid necessary `ν²M≤Par(S)`, drop-direction flaw formalized,
  deficit regime consistent — insufficient anyway.
  Remaining genuinely new inequality: rich2-mass lower bound
  at critical drop (fibre-correlated, cf. CRT warning).
- **435 direct route integrated** (`Sub435Gram435`
  weighted_pivot, `Sub436Prefix435` grid_to_set,
  `Sub437Scaled435.endpoint`: arbitrary-C Config ⇒ 1/13 bound
  both hosts, no WeightedAt/KM needed; verified). Rich2 parked.
  Remaining: (1) two-sided induced-counting induction from
  weighted_pivot, (2) C2 positive-moment density increment
  audit (main risk; improved sampler needed, published
  Prop 3.4 rank ε^-2 insufficient), (3) reverse trimming +
  Cor 3.5, (4) Config C k assembly (collision bound, ledger).
  Round-438 done (`Sub438Trim` trim438 unconditional;
  `Sub439C2Audit`: Sub317 free-ε but ε^-2 cost proved, ε^-1
  needs relative Bernstein sampler, `c2_gain438` modulo
  `Sampler438`, rank totals k^10H^7 improved vs k^12H^7
  published; `Sub440Config`: collision436 + Dom438 arith
  `C438=C1+20000` + ledger modulo Gain438/Vol438;
  `Sub441GraphInd.two_sided438` UNCONDITIONAL — all verified).
  Remaining: Cor438 (carrier⇒Fourier τ_E, εδc≤τE²), Sampler438
  transfer (A.5 pairing⇒density, ε^-1 rank), Gain438/Vol438
  instantiation (nested paired scales, γ_j≥α²/2 doubling,
  regular Bohr choice, width/orbit ledger), G2k gain.
  Round-442 (`Sub443Sampler`/`Sub444Assembly`/`Sub445G2k`/
  `Sub446Cor`/`Sub447Scales`, all verified): Gain438 verbatim
  unprovable (successor spec missing) → corrected `gain442`
  modulo Cor438+Sampler438; Cor438 verbatim FALSE (ZMod2
  counterexample) → `cor442_proved`:
  `min(ε²αδB,1/16)≤τE²` under out-of-span deviation;
  Sampler: `Pair442` proved in-tree (ε^-1 rank
  `m≤24000000·p·r²/ε+2`), `sampler442` modulo Pair442 spectral
  extraction + centre mismatch; G2k gain modulo Sampler438,
  width O(k²H²); scales: `gamma442` γ≥exp(-5000H),
  `vol442` modulo RankStep442 (Sub439 perstep k^8H^6 ⇒
  k^18H^13 ✗ vs needed k^5H²/step — verify `r` meaning in
  sampler rank: if r=O(H) ambient, k³H³/step ✓).
  Remaining: Pair442 extraction, out-of-span deviation from
  trimmed discrepancy, RankStep442 verification, centre
  recentring, final Config assembly.
- **Round-452/455/458 integrated** (`Sub452Sampler438`/
  `Sub453Coset`/`Sub454Final`/`Sub455Init`/`Sub456OutSpan`/
  `Sub457Iter`/`Sub458OutSpan`/`Sub459Width`): Sampler438
  verbatim FALSE (singleton) → centred form via KM85 (Sub452,
  ε^-2 rank); transversal ν̂=0 on span∖0 proved (Sub453),
  smoothing defect uncontrolled; `config452_final` modulo
  OutSpanDev/PairCap/SamplerTransfer/Init/VolStep/Iter;
  Init452 discharged (trivial whole-group + Nα≤|S|);
  OutSpanDev452 modulo SamplerDefect455 (b)(c)(d) — (b)⇏(c),
  (b)+(c)⇏(d) counterexamples; RankStep442 DISCHARGED
  (r=depth≈11000H); width: paper W=log(2/ρ_t)=O(k³H²) scalar,
  U·W budget, floor265 cumulation deficit ≈k/H⁷ formalized.
  Iter452 construction + Z-bridge proved (Sub457).
  Remaining closers: layer-cake Row gain (τE²≳ε²·(|G|/|B|)
  α-independent via 1_T≤(1-g)_+/ε + coset-gain dichotomy),
  Terminal455 production, VolStep with literal floor265
  (ρ'≈ρ·τ²/(10⁶|Γ|²(1+T)) cumulative vs threshold).
- **Round-448/452 integrated** (`Sub448Recentre`/
  `Sub449OutSpan`/`Sub450RankStep`/`Sub451Pair442`/
  `Sub452Sampler438`/`Sub453Coset`/`Sub454Final`, verified):
  RankStep442 DISCHARGED (r=depth≈11000H, explicit C,
  vol448 k^12H^5 ✓); Pair442 FALSE as quantified →
  `pair442448_of_outspan448` modulo out-span+cap;
  `config452_final`: ∃C452>0∃k0∀k≥k0 Config C452 k modulo
  OutSpanDev452/PairCap452(dischargeable in-file)/
  SamplerTransfer452/Init452/VolStep452/Iter452.
  Sampler438 verbatim FALSE (singleton) → centred form proved
  via KM85 (Sub452, ε^-2 rank via Ss51 route — ε^-1 needs
  A.5 direct); transversal ν̂=0 on span∖0 proved (Sub453),
  smoothing defect uncontrolled. Remaining closers:
  Iter452 construction (+width-compressed volume vs floor265
  cumulative shrinking — CRITICAL ledger check), Init452
  paired scales, OutSpanDev452 (in-span coset sum + hDev).
- **Round-448** (`Sub448Recentre`/`Sub449OutSpan`/
  `Sub450RankStep`/`Sub451Pair442`, verified): RankStep442
  DISCHARGED (`r`=convolution depth ≈11000H, not |Γ|; rank
  `24000000·70000·11000²·9216+2`, vol448 k^12H^5 ✓);
  Pair442 FALSE as quantified (in-span mass counterexample)
  → corrected `pair442448_of_outspan448` modulo out-span +
  cap; OutSpan core proved modulo SamplerDefect448 (Fourier
  conjunct false for χ=γᵢ; usable input = in-span SUM bound);
  recentring definitional fix (`gain442c448`), sampler442⇏
  Sampler438c (gain≠rowAvg-transfer). Remaining closers:
  Sampler438 rowAvg transfer (Sub317/Sub299 convolution),
  out-of-span deviation via transversal smoothing (ν̂=0 on
  span∖0), final Config assembly (two-phase Row ledger).
- **Round-460 integrated** (`Sub460Terminal`/`Sub461Iter`/
  `Sub462Final`/`Sub463LayerCake`, verified):
  `terminal455_production458` modulo OutSpanDev458+Init452+
  VolStep458+StepSpec458; `iter460_construction` modulo
  OutSpanDev460/SamplerDefectCD460/hDev460/SamplerTransfer460/
  RowGain460/VolStep460; `config460_final`: ∃C460≈1.4e38∃k0=2
  Config modulo TauE460+VolStep460+Terminal460 (SamplerTransfer
  DISCHARGED centred, Init460 DISCHARGED, PairCap DISCHARGED);
  layer-cake: `tauE460` modulo InSum460+hDevS, sharp transfer
  false (ZMod2), bound `min(ε²αδB/4,1/16)` (unscaled).
  Accounting closes: Row steps ≤C·k⁴H (TauE460 form) /
  exp(O(H²))k⁸H (Sub463 weaker gain) — both fit exp(Ck¹³H⁹)
  threshold (log-cost O(H²)+O(logk·poly) ≪ k¹³H⁹).
  Remaining: TauE463 (smoothed layer-cake, ν̂≤ε on Spec),
  Terminal463+Vol463 (literal floor265, |Γ|=0 case),
  Config463 assembly modulo TauE463+VolStep463+Terminal463.
- **Round-455/458 integrated** (`Sub455Init`/`Sub456OutSpan`/
  `Sub457Iter`/`Sub458OutSpan`/`Sub459Width`, verified):
  Init452 discharged (verbatim false w/o `Nα≤|S|`; trivial
  whole-group form at call site); OutSpanDev452 modulo
  SamplerDefect455 (b)(c)(d) — (b)⇏(c),(d) counterexamples,
  trim⇏hDev; Iter452 from Terminal455 + Z-bridge (Sub457);
  width: paper `W=log(2/ρ_t)=O(k³H²)` scalar, `U·W` budget,
  floor265 cumulation deficit `≈k/H⁷` formalized (Sub459).
  Round-460 launched: layer-cake Row gain
  (`τE²≳ε²α_X'(|G|/|B|)/γ`, steps `k⁵H`, `U·W≈k¹³H⁵` fits),
  Terminal455+Vol460 (literal floor265), final Config
  assembly modulo TauE460/SamplerTransfer460/Terminal460.
- **Round-460 integrated** (`Sub460Terminal`/`Sub461Iter`/
  `Sub462Final`/`Sub463LayerCake`/`Sub464Final`, verified):
  `config460_final` modulo TauE460+VolStep460+Terminal460
  (SamplerTransfer+Init+PairCap DISCHARGED in-file);
  `config464_final` modulo TauE464(Sub463 unscaled)+
  VolStep464+Terminal464 — with only `exp(-5000H)` α-floor the
  cumulative volume exceeds `Ck¹³H⁹` (fatality formalized:
  `row_count464_exp`), TauE460's α-independent form essential
  (`α_{X'}/α_W≥1/2` via `|W|≤2|X'|`). Round-464 launched:
  dichotomy Row gain (out-of-span τE via layer-cake ghat ∨
  coset gain), Terminal464+VolStep464 (literal floor265,
  `|Γ|=0` case), Config464 assembly modulo those three.
- **Round-471 integrated** (`Sub471Sampler`/`Sub472Stepspec`/
  `Sub473Coset`/`Sub474Vol`/`Sub475TauE`, all verified):
  `TauE460` FALSE as stated (ZMod 4, `not_tauE471`; comparability
  does not save it — missing out-of-span domination);
  `VolStep460` `/10` FALSE (ratio exactly 1/2), corrected
  active-χ `/2` shrink PROVED (`volStep471_proved`, ledger
  closes with `/2`); `SamplerDefect455` (c)(d) FALSE ∀s
  (ZMod 2), `NuHat464` false for transversal, minimal input
  = direct `InSumBound471`; `InSpanCoset464` /
  `InSumLargeImpliesCoset464` FALSE as stated (`W=B`
  counterexample, `γd` unlinked, dens127 probes `2c`); StepSpec
  assembly obstructions O1–O6 formalized (`Inv458` carries no
  `0<|Γ|`, no upper comparability, γ-freeze conflicts),
  positive form `shadow_coherence471`; dichotomy gain NOT
  α-independent (CS sharpness: sampler saturation
  `chiSq+1≥1/α_B`, `αXδB` factor necessary) — α-independent
  Row gain now rests entirely on produced-data equidistribution
  (H-out/H-α/H-coset) or the corrected B-centred coset gain
  `α_B·E` modulo `ParsevalCentred471`. Round-475 launched:
  ParsevalCentred471 proof, produced-data sharpness search,
  sampler equidistribution ⇒ gain, honest k^1452-ledger
  impossibility formalization, KM-direct Terminal460 attempt.
- **Round-476 integrated** (`Sub477Equip`/`Sub478Parseval`/
  `Sub479KM`/`Sub480Sharp`/`Sub481Ledger`, all verified):
  `ParsevalCentred471` PROVED with `W⊆B` added
  (`parsevalCentred476`); α-independent Row gain FALSE even
  with inSum small (Paley (19,9,4) product counterexample on
  ZMod 95, CS ratio 0.706 saturated,
  `not_alphaIndependent476` in both Sub477/Sub480) and no
  equip rescue in tree (Sub317 physical only; price
  `θ²≤α_X'^B/(4|B|)` unproduced; Chang insufficient);
  KM-direct collapses to WeightedAt/FibreUniform
  (`weightedAt_of_km_fibreLoss476`); honest ledger:
  `Dd≈k^181`, `α≥k^-724`, available gains e=731/1452/1455/
  superpoly vs `e_max=13` (`config_not_reachable476`) —
  **435 iterator cannot reach Config at k^13H^9 with available
  gains**. Both counterexamples violate produced trim-carrier
  conditions (`T⊆W`, `|T|≥(η/k)|W|`, pointwise rowMean<1−1/d).
  Round-482 launched: produced-condition gain search,
  row-condition L² extraction, sampler mass-control conversion,
  endpoint density (Dd exponent) improvement audit,
  FibreLoss-from-KM+trim attempt.
- **Round-482 integrated** (`Sub483Dd`/`Sub484Mass`/
  `Sub485Prodcond`/`Sub486Fibre`/`Sub487Rowl2`, verified):
  Dd exponent `a≥12` always (chain `a=13a₁+12`), required
  `a≤1` — no density fix; sampler conversion impossible in
  tree (Lp weights vanish off-span, θ-price `log|B|=O(H)`);
  prompt-form α-independent gain FALSE under full produced
  conditions incl. row condition (Paley (23,11,5) on ZMod 253,
  `T=W`, formalized `not_prodCond482`) BUT fails only the
  UNSHARP inSum bound — centred inSum `=0` there, sharp-bound
  search found no violations (margin ×34); row condition
  cannot improve CS gain (bent family, `no_improved482`;
  its `T={0}` needs carrier-size level-set repair check);
  FibreLoss476 universal FALSE, r≥1 KM budget obstructed via
  τ_r — WeightedAt missing input isolated as kept-branch disc
  lower bound on fibres (`weightedAt_of_disc482`).
  Round-483 launched: Paley centred-sharp repair (cyclic),
  bent level-set repair, iterator reachability of Paley
  datum, WeightedAt/HF235 chain audit, Sub201 proof-structure
  trace for a WeightedAt-free arbitrary-host variant.
- **Round-483 integrated** (`Sub488Sub201`/`Sub489Paley`/
  `Sub490Weighted`/`Sub491Reach`, verified; bent = Sub492
  pending timeout fix): Sub201 vacuous via interval-only
  inconsistency of `ProducedTuple184` — WeightedAt intrinsic;
  skeleton modulo eventual WeightedAt alone now proves full
  bound (`g787_lower_bound483`, KM unconditional).
  Tree in-span currency is UNCENtred `inSum452=inSum448`;
  Paley fails sharp bound (`10 ≰ 52/11`), `OutSpanDev452`
  false at Paley, coset gain false there; Paley datum
  initial-form admissible (diagonal doubles, `2Q=Q`) but not
  reachable by proved iterator steps (`Γ=∅` floor265=0
  obstruction, no coset mode in StepSpec458); q→∞ Paley
  kills bare αδB gain from `q≥47`. Bent family cannot be
  repaired (g|_W∈{0,1}: bad rows singleton, upper deviation
  unsatisfiable; sharp OutSpanDev fails via rel_B part=1) —
  refutes only abs-deviation/prompt-bound weakening (t=6..13).
  WeightedAt: KM level-0 does NOT close G_sq induction
  (Glower eventually false); exact remaining input
  `GapFibre247+FirstMoment247+HNum1_483`
  (`exists_C_kf0_weightedAt483`). Round-484 launched:
  GapFibre247 from hno (×2 angles), FirstMoment247 from KM,
  α-independent gain under exact η-form (Paley p,q scan),
  r=0-only greedy trace.
- **Round-484 integrated** (`Sub492Bent` fix synced,
  `Sub493First`/`Sub494R0`/`Sub495Gain`/`Sub496Gap`/
  `Sub497Hno`, verified): α-independent Row gain FALSE under
  exact η-form too (Singer slab ZMod7×ZMod273,
  `not_prodCond484`) — **435 route dead** (all gain variants
  refuted; αδB exponent 731≫13). r=0-only greedy refuted
  (all levels consumed). FirstMoment247 proved modulo
  `UniformInt252 ((Dd kf)^C0)`; HNum1 disposed (level-1
  hybrid). GapFibre247 verbatim false (ZMod7 non-liftable);
  corrected `GapFibre250loss` sufficient (Sub496). hno
  contrapositive dead (Y-pairs never good pairs); single-input
  form proved: **`YTransfer253 ((Dd kf)^198)` ⇒ WeightedAt**
  (`exists_kf0_weightedAt484`, Sub497, no KM needed).
  Round-485 launched: YTransfer253 attacks — digit-box
  half-density parity generalization, produced-tuple
  counterexample search, FibreUniform via GAP modelling,
  Inside424 annihilator via KM, sampler-averaged transfer.
- **Round-485 integrated** (`Sub498Fibreuni`/`Sub499Sampler`/
  `Sub500Inside`/`Sub501Ytransfer`/`Sub502Ysearch`, verified):
  FibreUniform modulo named `GAPContain485` (δ=1/2⇒d≤11 route
  INVALID, δ=|S|/N tiny); sampler conversion over budget
  (`logDexp≥394log(Ddkf)+2logN`); Inside424 numerically true
  but KM-impossible (spectral hyp false at produced scale);
  Freiman-containment discharge proved impossible at kf floor
  (gap worse: `ln ell≳10^420` needed vs `ell≤ell0` available);
  NO YTransfer counterexample under full produced constraints
  (sphere-avoidance family killed by hno; toy instance
  formalized). **Remaining single route: Sanders/Bohr
  modelling ⇒ UniformInt252 ⇒ YTransfer.** Round-486
  launched: Chang dissociated basis extraction, Bohr⊇GAP in
  ZMod N, sampler L² equidistribution conversion, ZMod
  UniformInt from Bohr model, ℤ-transfer audit.
- **Round-486 integrated** (`Sub503Transfer`/`Sub504Equi`/
  `Sub505Basis`/`Sub506Gap`/`Sub507Uniform`, verified):
  ℤ↔ZMod transfer exact/lossless, density ≥1/(17Dd⁴);
  exact fibre identities (`rel_Bohr=0` out-of-span, weights
  =2, smoothing const on fibres) + conditional
  `DefectAvg486` (whole-Bohr average defect, NOT supplied by
  Sub317 thin sample; Bohr-L weighted sum ≡0 sharpness);
  Chang basis PROVED general-G (`exists_basis486`, disjoint
  ±1 covering, |Γ|≤8log(1/α)); Bohr⊇proper GAP PROVED
  (`bohr_sup_gap486`, successive minima + primitivity fix);
  **full conditional chain**: Equip486 ⇒ UniformInt ⇒
  YTransfer ⇒ WeightedAt (`uniformZMod486` Lam=4/α+16θN) —
  but (ii) L² θ≤(Dd)^198/(32N) is false-strength (random S:
  Σ_out≈1/α); correct (ii′) is max_out≤1/2, free from basis
  since rel_{2S}(ψ)=rel_S(2ψ) (doubles image, N odd);
  (i) fibre equidistribution needs support restriction.
  Round-487 launched: uniform reproof with (ii′)+(i′),
  fibre equidistribution from DefectAvg/sampler,
  max_out|rel_{2S}|≤1/2 from basis, DefectAvg486 from
  Sub317/Bogolyubov, end-to-end assembly.
- **Round-487 integrated** (`Sub508Maxrel`/`Sub509Assemble`/
  `Sub510Fibre`/`Sub511Defect`/`Sub512Uniform2`, verified):
  (ii′) max_out|rel_{2S}|≤1/2 PROVED from basis;
  end-to-end assembly modulo Equip487 package PROVED
  (`bound_of_equip487`); pointwise (i′) FALSE (ZMod8),
  DefectAvg486 vacuous alone (ρ→kerΦ), sampler gives no
  fibre control; averaged (i′)_avg is exact needed input,
  Transfer487 (smoothed⇒avg) missing; DefectAvg over
  prescribed Γ not from Sub317 (spectral route gives
  Γ₀∪Spec_{epsp/4} enlarged span); **(i′)+(ii′)⇒Uniform
  FALSE** (Stanley/hole counterexample ∀kf,
  `exists_equip487_not_uniform487_dd198`) — extra produced
  structure (SSV maximality/hno/GAP) essential.
  Round-488 launched: Freiman ℤ GAP theorem from doubling,
  Stanley-vs-produced-fields audit (which of UniformInt/
  YTransfer/WeightedAt survive), Dom438 via Bohr pieces +
  sampler shifts, SSV maximality equidistribution,
  propagation-budget recheck (Sub420 vs Sub237 margin).
- **Round-488 integrated** (`Sub513Prop`/`Sub514Freiman`/
  `Sub515Dom`/`Sub516Ssv`/`Sub517Stanley`, verified):
  propagation loss = ONE total factor `4Mdbl⁴` (fits log
  budget; needs global all-sets level-1 input, hybrid
  produced-only insufficient); Freiman-ℤ conditional on
  `FreimanDimLemma488` (d≤20logK, |P|≤K⁵⁰|X|; loss fits
  (Dd)^198 & 8exp(363kf); EquidPiece488 sole other gap);
  Dom438 fields PROVED directly via Bohr pieces (good shifts
  ≥Nα/2 by first moment, γ_j=|W_j|/|B|, vol floors) modulo
  Row488/Moment488 (far-shift support obstruction; same-centre
  fix identified); SSV exports NO maximality/equidistribution
  (finite UniformInt-false/YTransfer-true separation);
  Stanley NOT realizable at produced tuples (hno evens
  obstruction) — **YTransfer253 truth at produced tuples
  remains exactly open**. Round-489 launched: evens-obstruction
  generalization ⇒ YTransfer, FreimanDimLemma formalization,
  same-centre Dom438, GAPContain assembly, sampler
  same-centre equidistribution derivation.
- **Round-489 integrated** (`Sub518Evens`/`Sub519Dom2`/
  `Sub520Equi2`/`Sub521Gapcon`/`Sub522Freiman2`, verified):
  evens lemma generalized; YTransfer reduced modulo Freiman
  to equidistribution disjunct; **FreimanDimLemma488 FALSE**
  (powers-of-2 kills all constants); same-centre Dom438 modulo
  Row489/Moment489 (Dens489⇒Row via double counting);
  sampler pointwise Dens489 vacuous-cost (√N loss);
  GAPContain assembly modulo FreimanDimLemma+EquidAtProduced.
  Round-490 launched: Sanders covering-form Freiman in ZMod,
  EquidPiece489 finite violator search vs evens/hno-Markov,
  Row489 via fibre energy CS, Dens489 correlation clause,
  GAPContain via covering+equid assembly.
- **Round-490 integrated** (`Sub523Cover`/`Sub524Equidpiece`/
  `Sub525Dens`/`Sub526Equid`/`Sub527Row`, verified):
  Sanders covering-form PROVED unconditional in ZMod (Ruzsa
  cover, budget ≤5kf), assembly modulo EquidZMod490 only;
  EquidAtProduced literal false (unbudgeted R), budgeted
  Stanley violator killed by evens + top-block obstruction;
  Dens490Avg false from densities alone (fat-Cantor digit
  model), sampler L² route violated; Row489+MOM489 proved
  from Dens490. Janson paradox identified: Suen/Janson lower
  tail + hno ⇒ stage failure impossible at produced scale ⇒
  greedy always succeeds ⇒ bound via success branch (Sub203),
  bypassing WeightedAt/YTransfer/Dens490 entirely if correct.
  Round-491 launched: Suen/Janson correct statement +
  formalization, stage-failure-impossible, greedy-success
  ⇒1/13 bound trace, Dens490/EquidZMod via hno-Janson.
- **Round-491 integrated** (`Sub528Equid491`/`Sub529Dens490`/
  `Sub532Suen`/`Sub533Stage`/`Sub534Suen2`, verified):
  EquidZMod490 modulo stated Janson491 (Δ form wrong,
  flagged); kept-mass package (avg+upper⇒trim kept branch);
  FKG + Bernoulli bound proved Δ-free; **fixed-size
  Janson/Suen lower bound FALSE** (complete-graph + parity
  counterexamples; transfer dominance fails at dens≈1/2-1);
  stage-failure-impossible conditional only. Janson route
  DEAD. Meshalkin AP-avoidance route to Dens490-average
  pending.
- **Round-492 integrated** (`Sub535Dens490km`/`Sub536Moment`,
  verified): Meshalkin counting (`exists_AP_avoid492`, generic
  group, `holes·L<|P0|` form) + ZMod→ℤ AP transfer + evens ⇒
  dense pieces impossible at produced tuples
  (`false_of_densePiece492`); Row489 kept-mass proved modulo
  named interface `KM492` (bad mass ⇒ dense piece — equivalent
  to kept mass given Meshalkin+evens, NOT discharged; gaps:
  Sub410/Sub406 box pieces forget Freiman pullback, many-triples
  averaging needs dyadic descent + γ0 upper bound). Moment489
  proved modulo averaged Gram interface `MomentKM492avg`
  (`mom489_of_MomentKM492avg`, `boxAvg`=discNorm442 identity,
  doubles dense-piece exclusion by halving). **Pointwise
  Gram ≤1+εeq FALSE for γ0≪1** (`gram492_const_two`:
  Gram₂(x,x)=rowMean(x)/γ0; Row489+pointwise ⇒
  γ0(1+εeq)≥1-1/(9216k²), `not_momentKM492_of_small_gamma0`):
  Sub527 Dens490 tuple clause is inconsistent unless γ0≈1,
  and γ0≈1 is a dense Bohr piece, impossible at produced
  tuples ⇒ **Dens490 route (Sub527 sameCentre) DEAD as stated**
  (formal refutation being assembled, sub493_dens489). KM
  many-triples gives only weak lower bound δ_KM/γ0≪1, wrong
  direction for Mom489 upper bounds (Sub536 G2). Round-493
  launched (5 agents): KM492 discharge (running, steered to
  ℤ-native form — dense ℤ piece suffices, no ZMod Bohr
  needed), Sub406/Sub410 pullback strengthening
  (`sub493_pull`), MomentKM492avg truth (`sub493_moment2`),
  Dens490-impossible + Dens489 audit (`sub493_dens489`),
  EquidZMod490 violator via KM (`sub493_equid`).
- **Round-493 partial** (`Sub537Km492`/`Sub538Dens489`,
  verified): KM492 discharged modulo L² variance budget
  `V≤1/(20000(9216k²)³)` (Chebyshev kept-mass, no order-1
  upper needed) + pullback interfaces `NiceToBox492`/
  `DenseBoxAP492`; KM many-triples coefficient **proved
  insufficient** for bad-mass counting (`kmCoeff_le_half492`);
  dyadic density-doubling corrected (density preserved).
  **Dens490 IMPOSSIBLE at produced tuples**
  (`not_dens490_produced493`: γ0≥1-2/(9216k²) ⇒ dense Bohr
  piece ⇒ Meshalkin+evens contra) — Sub527 route closed.
  Dens489 marg ∀c **refuted** (would force |C2|≤|B|/(1-ε));
  averaged good-shift form proved instead; corr needs
  `MargUpper493`/`RowCountGe493` interfaces (Sub317/Sub511
  L² defect insufficient as stated). `Sub539Equid`
  (verified): EquidZMod490 reduced to named `Pullback493`
  (`equidZMod490_of_pullback493`); many-triples branch
  **proved numerically insufficient** in range
  (J407·B407≥10^83 ⇒ coefficient log ≥10^86 ≫ 363kf budget
  for kf≤10^80). `Sub540Moment2` (verified): diagonal
  refutation of MomentKM492avg **fails at genuine scale**
  (`diagLB_lt493`: diagonal <1 ≤ budgets at Mom exponents,
  kf≥2^88); literal ∀p′ form false only under unproved
  γ0 upper bound. `Sub541Pull` (verified):
  `nice_to_box_pull`/`reduced_step_pull` PROVED with forward
  `PullData` (same constants; iff midpoint-reflection form
  **FALSE**, counterexample `no_iff493`, needs sumInj datum);
  `iter407_pull`/`km_AP_dichotomy_pull492` modulo named
  `UniformStepPull407 B407` (Sub411 conversion not re-run
  with φ-plumbing); thin-box third disjunct open.
  Round-494 launched: UniformStepPull407 discharge,
  Row489 variance budget, Dom438 assembly from
  kept+avg interfaces, Equid via Sub541 pullback composition,
  MargUpper493 truth (∀c vs averaged).
- **Round-494 partial** (`Sub542Marg`/`Sub543Pullstep`,
  verified): MargUpper493 ∀c **FALSE**
  (`not_margUpper_fullPiece494`), Row489 pointwise ∀x false
  (isolated-row obstruction); averaged replacements proved
  (Markov centres, `corr_of_margUpperAvg494` on kept rows)
  but first-moment kept-mass vacuous at produced scale
  without L² input. **`UniformStepPull407 B407` DISCHARGED**
  (`uniformStepPull412`): KM iteration with forward pullback
  unconditional (`km_AP_dichotomy_pull492_uncond`); thin-box
  case not eliminated by accounting alone
  (`thin_accounting_counterexample494`). `Sub544Equid2`
  (verified): Pullback493 provenance discharged via Sub541
  (`pullback493_provenance494`); `pairCount(t+Q,V)=|V|²`
  exactly, GAP-thin/j=0 cases close; BUT EquidZMod490 via KM
  counting **budget-incompatible for kf≤10^80**
  (`manyBound_ER494_false494`, `thinBound_incompat494`:
  exponents ≥10^83 vs 363kf budget) — needs non-KM argument
  (spectral fibre equidistribution) or kf≫10^83 regime split.
  `Sub545Dom` (verified): `sameCentre_dom494` +
  `config494_of_sameCentre` — Config-ready Dom438 modulo
  exactly `RowKept494` (trimmed-target Row form two_sided438
  consumes; full-target kept mass does NOT imply it) +
  MomentKM492avg at the two specific exponents only.
  Pending: variance budget verdict (Sub537 route), trimmed
  variance budgets for RowKept494, MomentKM492avg proof.
- **Round-494 complete** (`Sub546Variance`, verified):
  Sub537 variance budget does NOT follow from Fourier data
  (Sub505/508/511): correct covariance form derived
  (double-sum kernel, not diagonal Parseval);
  `interval_countermodel494` (γ0=1, disc≤9/10, satisfies all
  Sub505 conclusions ∀kf≥2) refutes DiscClose under
  FourierCompat; budget holds modulo `DiscClose494`+
  `CovBound494` (`budget_of_interfaces494`). PieceMaxRel
  ≤1/2 wrong scale (Θ(1)). Round-495 launched: θ-terminal
  equidistribution extraction (knorm≤1+θ ⇒ discNorm/CovBound
  ℤ form), RowKept494 truth (trimmed-target loss η/γ0 vs
  ℤ-scale equidistribution), MomentKM492avg via θ/prefix,
  spectral enlarged-span fibre equidistribution with dim
  budget, thin-box elimination by volume+rank numerics.
- **Round-495 partial** (`Sub547Rowkept`/`Sub548Moment495`,
  verified): **RowKept494 TRUE** modulo `ThetaInt495`
  (nesting X′i=S_{k−1−i}, Row only i<j consumed by
  two_sided438; k−1 steps, θ=η/(k·d²) explicit). Moment489
  proved modulo `ThetaEquid495` (tuple-box discNorm+Var) at
  the two exponents, with refined prefix induction; θ must be
  at Poisson scale exp(−k¹³/8192), polynomial θ=kf⁻⁶
  insufficient (tail term). No in-tree γ_ℤ=kf⁻³¹ floor (earlier
  summary claim wrong; γ0∈[α/2,1], logα⁻¹≤724logk+2961).
  `Sub549Spectral` (verified): enlarged-span spectral route
  budget-refuted as priced in-tree (√N loss ⇒ dim≥16N ≫363kf;
  span inclusion + fibre-union transfer OK). Fibre
  equidistribution not needed for Sub545 Dom route.
  `Sub550Moment546` (verified, duplicate-agent verdict):
  ∀p′ `MomentKM492avg` ≡ pointwise Gram ⇒ **FALSE** under
  Row489+small γ0 (`not_avg_of_row495`) — Sub536 interface
  must be read at the two consumed exponents only; additive
  `PrefixAdd495` ⇒ MomentSpec495 ⇒ Mom489 proved; ratio form
  refuted at θ=0 (knorm star-density loses N/|X0|).
  `Sub551Theta` (verified): naive discNorm∈[1-δ,1+δ] from
  knorm≤1+θ **FALSE** (centred at β=|B|/|G|, ZMod12
  counterexample knorm≈1.168, disc=39/25); correct
  |disc−β|≤√(3/4)/γ at θ=1/4; CovBound ℤ form proved
  V=8√(2θ+θ²)/γ² (γ=carrier dens |2X0|/|B0|); θ-general
  density increment proved only upstream — Sub405 discharge
  hard-coded θ=1/4 (k′=257 fails at θ=1/8);
  `km_equid_dichotomy495` modulo new `UniformStep495`
  (knorm-terminal branch empty at AdjustedNice pieces —
  in-tree terminal is many-triples). `Sub552Thin`
  (verified): thin disjunct ELIMINATED at genuine scale
  (kf≥2⁸⁸, dens≥kf⁻⁸⁰⁰, |A0|≥exp(kf¹³/4096)):
  km dichotomy = many-triples ∨ AP_{2k} in A0, via
  volume+rank numerics with upper bounds on in-tree
  constants (margin ~37 orders at floor).
  Round-496 launched: Gain438 via direct KM increments
  (RowFail/C2Fail/G2kFail ⇒ (1+1/32) γ-gain, superseding
  Sub463 weak αδB form whose ledger death (Sub481) was
  gain-form-specific), ThetaInt495 two-cluster countermodel
  verdict, general-θ Sub405 reprove verdict, 435 ledger
  recheck with (1+1/32) gains (steps ~23530·logkf, rank
  budget k¹⁰H⁷ at large k0).
- **Round-496 partial** (`Sub553Ledger`, verified): 435
  ledger RECHECKED with (1+1/32) gains — **closed** modulo
  `GainKM496` (C1=10¹³⁰, k0=9216; G2k conversion needs
  k≥9216). Sub481 death was gain-form-specific (Sub463 weak
  form only). Remaining: GainKM496 (Row/C2/G2kFail ⇒ KM
  increment), Iter452 geometric package construction.
  `Sub554Thetafalse` (verified): ThetaInt495 (Sub547
  interface) **FALSE** as stated (digit-cube AP4-free model,
  Var≥1/8 both normalisations, relative form too); RowKept494
  itself survives in two-block idealisation (rows clear
  1−1/d) — Dom route needs dyadic bad-mass proof, not
  universal variance interface. 435 revival preferred.
  `Sub555Rowgain` (verified): RowFail⇒(1+1/32) KM gain
  **NOT reachable** — discNorm442 centred at β (RowFail⇏
  deviation, `rowFail_not_deviation496`); converse knorm
  bound ε⁴γ²δB²/4≪1/4 trigger (Sub405 θ=1/4 hard-coded);
  specified-successor gain = min((εdev/2)²αδB,1/16)/2
  (weak αδB form, ledger k⁷³¹ fatal). ZMod-native increment
  at single N (not ∏primes/ℤ^s) remains missing theorem.
  `Sub556C2gain` (verified): **C2/G2k Gain438 factors
  PROVED** via Sub436 extraction (c=log2/16, steps ≤2.13×10⁹k³H,
  ledger ≪k¹³H⁹); KM routes mismatch formalised
  (`theta_ge_of_dev496`). Remaining Iter452 gap isolated:
  successor piece P=x₀+T not regular Bohr (centred
  recentring for pair (T,x₀) open). Pending: general-θ
  verdict (Row gain revival condition).
- **Round-496 complete** (`Sub557ThetaKM`, verified):
  general-θ Sub405: in-tree constants θ=1/4 ONLY (k′=257 cap,
  ε85=1/512, cap1/17 all tight); enlarged constants prove
  θ∈[1/256,1/4], gain (1+θ/16) (`density_increment_theta496`).
  RowKept-direct at θ_J≈kf⁻⁴k⁻⁸ dead (k′≳θ⁻¹logθ⁻¹ forces
  constants ≳kf²⁴). Round-497 launched: Row gain via
  carrier dichotomy+translate averaging, regular-Bohr
  recentring of thin successor pieces, StepSpec458 audit,
  Iter452 assembly, maximal-shift RowKept backup.
- **Round-497 partial** (`Sub558Recentre`, verified):
  regular-Bohr recentring **FALSE** (`recentre497_false`);
  successor piece is thin P itself (`Inv497Core` arbitrary-
  piece spec, rank growth 0, C2/G2k successors proved,
  ledger497 closes at C1=10¹³⁰ unchanged). Row-mode
  extraction still needs Bohr Γ (flagged). `Sub559Iter`
  (verified): **Config assembly complete** modulo
  `RowGain497` only (`config497_of_gains`, k≥9216,
  C1=10¹³⁰ unchanged; δR≥3.24×10⁻¹²²k⁻⁸H⁻⁵ suffices,
  k⁻⁸-scale gain enough). `Sub560Maxshift` (verified):
  maximal-shift Dom backup **DEAD** (CarrierAvg false ∀c,
  RowKept494 refuted finite model, chain shortfall ≈dk);
  salvage: high-row translate-gain lemma
  (`exists_densPiece_gain_of_disc497`, disc≥1⇒piece
  x₀+T dens_W≥γ(1+|C|/(d(|U|−|C|)))) — the disc-dichotomy
  core for RowGain497. `Sub561Stepspec` (verified):
  Successor497 package (thin successors accounted, Bohr-free
  consumption audited; universal GainKM496 false, specified-
  successor form matched). `Sub562Rowcarrier` (verified):
  same-Γ carrier gain **FALSE in general** (ZMod2×ZMod4
  countermodel, gain only at rank+1); partition-form gain
  under partition package (α-form). RowGain497 remains the
  critical interface; disc-dichotomy (disc≥1 high-row ✓ /
  disc<1 complement-piece) is the remaining candidate.
  Round-498 launched: WeightedAt via KM dichotomy at huge
  eventual threshold (Sub488 endpoint), RowGain497 falsity
  verdict, WeightedAt exact-def audit, dyadic-equidistribution
  intPair support, Sub488 assembly audit.
- **Round-498 partial** (`Sub563Endpoint`, verified):
  endpoint plug-in ready — `g787_lower_bound483` has
  eventual WeightedAt as ONLY hypothesis (KM discharged
  internally via Sub412); either ∃W-form or fixed
  W498=⌈exp(10^90)⌉₊ plugs in; all four host forms bundled.
  Sole remaining input for unconditional bound:
  ∀kf≥W498, WeightedAt kf (sibling KM-dichotomy agent).
  `Sub564Rowgainfalse` (verified): **RowGain497 FALSE**
  (γ≡1 saturated state admits no successor; B''=W trick
  freezes X′ into a non-terminating loop) — 435 iterator
  Row branch formally dead, Sub559 assembly vacuous.
  WeightedAt route (Sub488+Sub563) is now sole path.
  `Sub565Weighteddef`/`Sub566Weighted498`/`Sub567Dyadic`
  (verified): WeightedAt is the averaged fibre bound
  (K=8exp(363kf), no per-subset quantifier); dense-piece
  branch PROVED (`dense_piece498`, logkf≥10^110); stall
  branch refuted as stated (greedy descent insufficient,
  Stanley γ_lb false); dyadic_intPair498 modulo MidEquid498.
  Remaining sole input: pointwise rowCount lower bound
  (single-scale dyadic decomposition, γz⁴|X̃''|/512) ⇒
  UniformInt498 ⇒ WeightedAt. Round stopped per user
  instruction 2026-12-13; no unconditional theorem yet,
  no fresh full verify_all.py run.
- **568 handoff round** (`Sub568Greedy`, verified; Filter/Boundary
  scratch checks reproduced): `RootFilter568.ResidualRows` attacked via
  greedy bad-clique (`exists_badClique_fibre`: rowShare≤1/2 ⇒ bad clique
  size≥k in `E_y`), `no_goodTuple_k` (no distinct good k-tuple at produced
  tuples), ℤ transfer, `shift_loss` periodic-fibre exclusion. **Bad-clique
  route shown insufficient**: finite countermodel (`badClique_consistent568`,
  X''={3,5,9}) — bad clique + diag + hno consistent; shift_loss excludes only
  exact periodicity (thinned tiles escape). Precise missing estimate isolated
  as `SparseScoreLower` (per-sparse-prefix `score ≥ ρ²/4` at first unresolved
  level; averaged form is the true target — per-prefix likely false on
  minimal fibres); `residualRows_of_sparseScoreLower` proved. ResidualRows
  itself NOT proved; no unconditional theorem yet.
- **425 modules integrated; Rescue/Escape route VACUOUS**
  (`Sub426Window425` fixed_window: levels `1≤r≤R` eventually in
  `k`, quantifier order essential; `Sub427Drop425`;
  `Sub428Delete425`; `Sub429Obstruction425` + CRT425 numerics
  PASS — α-scale AvgPair/TripleTau/SignedMain fail under
  geometry+tail alone, example lacks no-k-set, not a refutation
  of produced theorem): my "Rescue/Escape FALSE" claim was
  **wrong** — Sub203:1003–1015 needs `hMboundReal`+`hlt`
  (hypothetical bad host), so produced tuples are not known to
  exist. Corrected (`Sub430Logic429`): under KM(C), for large
  `k`: Rescue ↔ Escape ↔ NoProduced ↔ WeightedAt (all
  equivalent contradiction targets keeping facts at SAME `r`
  via `ExcludeDrop`); `critical_exists`/`prevalence` are
  necessary conditions on a counterexample, not refutations.
  Isolated Pattern attack dead (Pattern429 ternary/petal
  construction: single clique, no prevalence). New structure
  (`Sub431Faces429.joint_majority`): >half of `Q_t` satisfy
  Pattern AND sharp face inequalities `A_yD_y<δB_y²` for EVERY
  proper subset simultaneously. Open target: two-coordinate
  deletion family `W` with `Σ_WP_y≥δq_t`, `|V_y|T_y≥δP_y²`
  (`light_roots` ⇒ contradicts drop). KM fibre-wise too weak
  by `ℓ^12` wall. CRT425: stop α-scale spectral route.

## 1. Folders

| Folder | Status |
|---|---|
| `C:\Users\skaya\Desktop\temp\` | **Current working tree (repo root).** Active Lean tree: `proofs\analytic\Erdos787Analytic\`, currently through `Sub228CosetIneq.lean`. This is the only tree to continue development in. |
| `C:\Users\skaya\Desktop\temp\1-13bound\` | **Older snapshot.** Copied when the proof reached Sub201. Contains `Sub201FinalG.lean` and the interval-host proof bundle, but **not** Sub202–Sub228. Do not develop in it. |
| accidental nested copy (`proof of 1\13 lower bound\proof of 1\...`) | **Deleted and intentionally excluded.** It was created by a recursive copy into a destination inside the source; verified absent. It is not part of the proof bundle and should not be recreated. |

No clean release folder for the arbitrary-host theorem exists yet. One will be
made only after that theorem is proved and passes a fresh check (see §4).

## 2. Fully checked theorem (interval host only)

**Theorem:** `Erdos787Analytic.Sub201FinalG.final_lower_bound201`
(`proofs\analytic\Erdos787Analytic\Sub201FinalG.lean:132`; explicit form
`final_lower_bound201_explicit`, line 118):

```lean
∃ N0 : ℕ, ∀ n ≥ N0,
  (1 / 204800 : ℝ) * (Real.log n) ^ (14 / 13 : ℝ)
      * (Real.log (Real.log n)) ^ (-(22 / 13) : ℝ)
    ≤ ↑(hostMaxOfHost200 (Finset.Icc 1 ↑n))
```

with `N0 = ⌈exp (exp 4000)⌉₊`, plus attainment form
`exists_large_sumFree201_explicit` (a sum-free `S ⊆ [1,n]` of that size).

**What it actually proves — and its limits:**

- The host is fixed to the single interval `[1, n] ⊆ ℤ`. `hostMaxOfHost200`
  is *defined* for arbitrary finite hosts, but this theorem only bounds it at
  the interval host.
- Sum-free is the tree's distinct-pair convention `SumFreeWrt S A`
  (`∀ a ∈ S, ∀ b ∈ S, a ≠ b → a + b ∉ A`, TuranConflict:13244). Pairs with
  `a = b` are allowed (`a + a ∈ A` is permitted). This is the condition in
  Erdős problem #787 as used throughout this tree; equivalence to any
  convention that also forbids `x + x = z` is **not** proved.
- Therefore it proves `M([1,n]) ≫ (log n)^{14/13}/(log log n)^{22/13}` for
  the interval host. It does **not** by itself prove
  `g(n) = min_{|A|=n} M(A)` lower-bounded, because a lower bound at one host
  gives no lower bound on the minimum over hosts.

**Check evidence:** at the Sub201 stage, the full `python verify_all.py`
passed with EXIT 0 (all Lean modules including the 376-conjunct cumulative,
axiom probes standard-only `[propext, Classical.choice, Quot.sound]`, plus
the dual-verifier/Farkas/C++ sections). No full-tree re-run has been done
since Sub202–Sub228 were added; those modules passed individual selected
checks (below).

## 3. Arbitrary-host proof: where it starts, what's open, what's checked

Target (`problems\asymptotic_problem.md:15,27`):
`g(n) = min_{A⊂ℝ, |A|=n} M(A)`, reduced to integer hosts at line 27.

### Built and checked (selected `verify_all.py` PASS per module)

- `Sub205Gdef`: `g787 n := sInf {hostMaxOfHost200 A | A.card = n}` (integer
  hosts) and real analogue; bridge `le_g787_of_forall`
  (∀ host bound ⇒ bound on `g787`) and `le_g787Real_of_forall_int_of_proj`
  modulo a projection hypothesis `hProj`.
- `Sub203HostPrefix` (Part 5): arbitrary positive host `A` — cardinality
  prefixes `hostZ203`, `PrefixFamily A Z` (in-tree def is already
  host-generic), A1/A2 via the `(1+|S|)` removed bound + `Mr` bound (no
  circularity, Sub207 audit), package `exists_thresholdData203_host`.
- `Sub208NearAmbient` / `Sub212HrepDown`: near-ambient assembly over
  arbitrary `A`; downstream needs only the *averaged* form `AvgRep212`
  (per-fibre `MidAvgExtRep44` is not needed), packaged as `nearAmbient212`.
- `Sub209Hp1Prod`: hP1 at produced tuples modulo `InitFirstOrWeak196`
  (prime chosen by `|2•X''−2•X''|`, avoiding the diameter obstruction).
- `Sub206RationalProj`: real→integer hosts **unconditionally**
  (sign-class reduction + rational functional via Mathlib + clearing
  denominators): `exists_int_host_uncond206`,
  `bound_le_hostMaxReal_uncond206`.
- `Sub219ModelSq`: TailGain closed at produced scale via tiny adaptive
  Chang threshold `η219` and snoc recursion (`tailGain217_at_produced219`).
- Refutations on record (do not retry): ∀-`Mid167Hyp`, ∀-`KHyp176`,
  ∀-tuple `hP1_171`/`hRep171` (Mdbl² forms), `Hp1ForSubsets210`,
  per-fibre Triple bound, `MonoBudget198`/`σ163 ≤ v163` at constant blocks,
  pure coset inequality `F ≥ (Σn)³/(2|Q|)` (Sub228 digit counterexample,
  ratio `(3/4)^k → 0`).

### Still open (exact remaining assumptions)

1. **`AvgPairEighth220`** (Sub220 `D=univ` route): at produced tuples,
   levels `1 ≤ r < kf`,
   `(1/8)·α·τ(r)·#good_r ≤ Σ_{y∈good_r} pair(E_y)/|E_y|`.
   The pure coset route is dead (Sub228); any proof must use the produced
   embedding scale `|S−S|_{ZMod N} < N/4` (from `4|2Xp−2Xp| < N`) to exclude
   digit-type distributions, plus clique counts `N_r(T_{a,b})` at `r ≥ 2`
   (Sub225/Sub226 reductions proved; the inequalities themselves open).
2. **`InitFirstOrWeak196`** subthreshold case (`α|M| < 4`), needed by
   `hp1_prod209` for the hP1 component of the counting input
   (Sub196 left exactly this case open).
3. **Defeq glue** between Sub205's `hostMaxReal` and Sub206's generic
   `hostMaxGen`/`hostMaxReal` definitions (small bridge lemma, not yet added).
4. **Final assembly**: no theorem yet states `∀ integer hosts A, |A|=n →
   bound ≤ hostMaxOfHost200 A` (that is what `le_g787_of_forall` consumes),
   and no fresh full-tree check has been run on the current tree.

### Checks passed

- Full `verify_all.py`: **EXIT 0** at the Sub201 stage (all modules +
  cumulative + non-Lean sections).
- Selected `verify_all.py` (module builds + axiom probes, standard axioms
  only): PASS for each of Sub203, Sub204, Sub205, Sub206, Sub208, Sub209,
  Sub210, Sub211, Sub212, Sub213, Sub214, Sub215, Sub216, Sub217, Sub218,
  Sub219, Sub220, Sub221, Sub222, Sub223, Sub224, Sub225, Sub226, Sub227,
  Sub228 at its integration time.
- No fresh full-tree `verify_all.py` run since Sub228 integration.

## 4. Release-folder policy

No release folder will be created until the arbitrary-host theorem
(`∀ A, |A| = n → bound ≤ M(A)`, hence `bound ≤ g787 n`, and the real-host
form via Sub206) is proved **and** passes a fresh full check. At that point
one clean release folder will be made containing exactly the files needed to
reproduce it (Lean sources through the final theorem, lakefile/toolchain,
`verify_all.py` and its referenced data/code), and this file will be updated
to point at it. Until then, `1-13bound\` remains the older Sub201 snapshot
and the working tree above is the current version.

## 5. Resume plan (recorded 2026-12-11, not yet executed)

When resumed, take these two steps first. Neither is claimed proved.

### Step 1 — bypass `InitFirstOrWeak196` via Kelley–Meka

- Apply Kelley–Meka Theorem 1.2 (arXiv:2302.05537) to integer representatives
  of `T ⊆ ZMod p`: every integer midpoint triple is a modular one, so
  `P40(T) ≥ #{integer midpoint triples}`.
- The density floor actually stated in Lean is
  `α ≥ 1/(34·(Mdbl kf)^4) = 1/(544·(Dd kf)^4)` (correction, 2026-12-11;
  `Mdbl = 2·Dd`), hence `log(2/α) = O(log kf)` still, so KM yields
  `P40(T) ≥ |T|²·exp[-O((log kf)^12)] ≥ |T|²/(8·exp(363·kf))` for
  sufficiently large `kf`. This feeds the `hp1_prod209` conclusion shape
  without `InitFirstOrWeak196`.
- Carry the larger eventual threshold (whatever `kf0` the formalized KM
  constants require) through the assembly: hx61-type cutoffs change;
  do not claim the old explicit cutoff.
- **Caveat:** Kelley–Meka is **not** Lean-checked in this tree. No
  unconditional claim until that input itself is formalized.

### Step 2 — do not rescue the coset inequality from `|S−S| < N/4` alone

Verified counterexample (brute force, 2026-12-11): ternary digit set
`S = {Σ εᵢ3ⁱ : ε ∈ {0,1}^12}` in `ZMod N`, `N = 8·3^12+1 = 4251529`:
`|S| = 4096`, `|S−S| = 3^12 = 531441 < N/4`, all 4096 midpoint triples
diagonal (no wraparound/carry), `|μ̂_S(primitive)| ≈ 0.9904 > 0.92`.
The cutoff `η ≤ 1/2` forces the Fourier subgroup to be full
(`ann = {0}`), and the coset estimate would require
`|S|³/(2N) ≈ 8081.7` triples — but only 4096 exist. So `hCoset` in its
pure coset form is false even under `|S−S| < N/4`, density, and embedding
scale. (Sub228: pure inequality `F ≥ (Σn)³/(2|Q|)` false in general,
ratio `(3/4)^k → 0`.)

This does **not** refute `AvgPairEighth220` on actual produced tuples.
Correction (2026-12-11): `0 ∉ Y` + diagonal exports alone do **not**
exclude the obstruction — take `Xp = X'' = Y0 = Y = N+T` in ℤ: then
`0 ∉ Y`, every double/pair-sum exceeds `max Y` (diag holds vacuously),
embedding scale and mod-`N` reduction give exactly `T`. What excludes it
is the no-large-independent-subset condition: ThresholdData's hno field /
stage failure `¬StageBlockExists` (every `kf`-subset of `X` has a distinct
pair summing into `Y`) — here the whole of `Y` is sum-free wrt `Y`, so
hno/stage-failure fails; equivalently the `Mr(A) < thr` hypothesis in
`exists_thresholdData...` fails (`M(Y)=|Y|`). Also `3kf ≤ |X|` fails at
produced `kf` scale. Any viable proof must feed in hno/stage-failure
(and `#good`/`τ` hypotheses), or bypass the coset estimate entirely.

**Prioritized weaker estimate:** downstream (`nearAmbient212` via
Sub212/Sub214) only needs, at levels `r < kf`,

`(2·tau44 τ₁ K (r+1)) · #good_r ≤ Σ_{y∈good_r} pair(E_y)/|E_y|`

i.e. `AvgPair214` with RHS `2τ(r+1)#good_r = τ(r)#good_r/K` — weaker
than `AvgPairEighth220`'s `(1/8)ατ(r)#good_r` by the factor `αK/8 ≥ 1`.
Prove this weighted fibre bound directly (levels `r ≥ 1`), rather than
the stronger eighth-form. Note the ternary example satisfies this weaker
form trivially (diagonal per-fibre contribution `1 ≥ 2τ(r+1)` there).

**Outcomes of the resume steps (Sub229–Sub233, all PASS selected checks):**

- Step 1 (Kelley–Meka): exact Thm 1.2 extracted (Sub229KMExtract);
  supersaturation form confirmed as derived corollary, `C` existential
  in paper. `hp1_prod209_km` proved modulo named `KMInput230 C230`
  (Sub230KMHp1), with eventual threshold `kf0(C230)`; KM itself is
  **not** Lean-checked (formalization needs §§4–8: sifting, spectral
  positivity/decoupling, nice configurations — mapped in Sub229 report).
- Step 2 (ternary exclusion): general-`k` digit facts proved;
  `N_k+T_k` satisfies all package components except `ThresholdData`
  (hno fails: all pair sums exceed `max Y`; also `3kf ≤ |X|` fails at
  produced scale) — Sub232TernaryExcl. Exclusion is via
  hno/stage-failure (`¬StageBlockExists`), not `0∉Y`/diag alone.
- Assembly: `g787_lower_bound233` and real-host form proved modulo
  exactly `KMInput233 C230` + `WeightedFibreBound233`
  (Sub233Assembly). Weighted fibre bound reduced to clique-mass
  inequality (Sub231WeakFibre, `CliqueMassWeak231`).
- Σ|E|² clique route (Sub234CliqueSq): **dead** — `S^r`-subtraction is
  false (good_r is pairwise-filtered; numerics 1344 < 1625) and
  `|E|²/|S|²` loses `|S|/|E|` per fibre (numeric condition false at
  produced scale). Proved instead: KM level-0 bounds
  (`midRep_ge_KM234`), sufficiency of `CliqueSqWeak234`.
- Direct clique route (Sub235CliqueKM): AvgPairWeak231 reduced to
  `HF235 ∧ HNum235` at produced tuples (`avgPairWeak235_produced_of_HF_HNum`);
  per-pair KM on `Tfin` proved; HF235 at r=1 proved.
- HF/HNum outcomes (Sub237HFNum): `HNum235(1)` is **false** at produced
  scale (per-pair KM loss); hybrid level-1 AvgPairWeak proved instead
  (`avgPairWeak_level1_hybrid237`, astronomically large kf0).
  Scale236 discharged modulo explicit big-pair bound `hBig237`
  (`Scale236_produced_of_big237`); crude Engel routes disproved.
- HF235 outcomes (Sub238HF235): exact reduction to cumulative ratio bound
  `B·G238_k ≤ |S|·G238_{k+1}` (`HF235_of_cum238`); unconditional case
  `M ≤ |S|` proved (`HF235_of_M_le_card238`); corrected KM-weighted form
  `HFKM238` proved sufficient (`avgPairWeak238_produced_of_HFKM_Scale`).
  HF235 numerics hold on all structured families (subgroup tight equality);
  strengthenings HF'/HF'' false on random (excluded by doubling).
- Cumulative ratio (Sub239CumRatio): snoc decomposition + inner CS proved
  (`G_succ_eq239`, `inner_CS239`); assembled `G_k² ≤ pair(S)·|S|^{k+3}·G_{k+1}`
  (`G_sq_le239`, lossy `|S|·2^k` per Sub239 numerics); exact remaining
  per-step ingredient isolated as `RatioStep239`
  (`avgPairWeak239_produced_of_RatioStep` modulo it + `hBig237`).
- RatioStep outcomes (Sub240RatioStep): proposed Titu/Jensen closing chain
  **refuted** (inner-CS loses `avg|E_y|`; subgroup tight case fails;
  exponent error in assembled ratio — correct ratio
  `pair^{4k-1}/(4|S|^{8k}) = (αL_KM)^{4k-1}/(4|S|²) ≪ 1` always).
  `hBig237` `#big` route also refuted (reverse Markov false; CS
  subtraction kills `Q₁²/#P` bound). Valid pieces: `G_sq_le239` retained,
  assembly `avgPairWeak239_produced_of_RatioStep` modulo
  `RatioStep239` + `hBig237`.
- InitFirst outcomes (Sub242InitFirst): `InitFirstOrWeak196` **not**
  discharged — Alt1b bracket direction reversed (`bracket ≤ α_T/8`,
  can be ≤0) and fuel threshold is `α₀|M|≥4` not `α_T|M|≥4`.
  Proved instead: `hp1_prime169_of_traceAlt242` — hp1 from the weaker
  existential `TraceAlt242` (first-form ∨ trace-weak at some reachable
  trace), no `InitFirstOrWeak196`, no KM. Trace-weak transfer budgets
  proved (`hp1_of_trace_weak242`, `budget_trace242`).
- KM audit (Sub244KMAudit): hp1 sites replaceable via TraceAlt242
  (`hp1_prod209_of_TraceAlt244`, `pair0_ge_hp1_244`:
  `pair(S) ≥ |S|²/(8exp(363kf))` modulo TraceAlt242, no KM);
  per-pair/per-fibre KM sites (Sub235/237) not replaceable as stated.
- PairStep (Sub241bRatioKM): exact snoc expansion proved
  (`Fmass_succ_eq241b`); RatioStep239 whenever `B ≤ |S|` proved
  (`RatioStep_of_B_le_card241b`, covers random-like `S`); fibre bound
  `midRep(E_y∩U) ≤ Σ_a|E_{y,a}|` proved. Sharper per-pair form
  `PairStep241b` isolated with sufficiency to HF235
  (`HF235_produced_of_PairStep241b`). Numerics: PairStep margins ≥1
  everywhere tested (subgroup tight); strengthenings HF'/HF'' false.
- Diagonal PairStep chain (Sub241cPairstep): valid steps proved
  (`sum_card_inter_le_Fmass_succ241c`: `Σ_{GT_k∩U^k}|E_y∩U| ≤ F_{k+1}`),
  but chain **refuted** by univ tight case
  (`univ_diag_insufficient241c`): step 1 loses exactly `|S|`
  (replacing `|E_{snoc y a}|` by 1); closure
  `pair(U)^k ≥ |U|^{2k-1}(midRep(U)+2τ₁)` false at univ.
- Dense case (Sub245Dense): β≤1/2 in `sector_trichotomy159` genuinely
  unused — β-free strengthened trichotomy reproved
  (`sector_trichotomy159_strengthened245` in Sub159 namespace).
  Key redundancy: trace⇒first
  (`two_s_add_logDalt_le245`, margin ≥1.3·10⁸;
  `first_of_trace245`, `traceAlt242_iff_first245`:
  `TraceAlt242 ↔` first-form at every init tuple). Alt1(α_T) at init
  ⇒ TraceAlt (`traceAlt_of_alt1_init245`), but iteration blocked:
  `α_T|M|≤64/49<4` at aligned traces, half-characters force successors
  (Sub148 dyadic chain). Exact remaining shape: init tuple with
  ¬first (`log|T0|>E162ℓ+log8`, midpoint-poor, `ℓ≪(log|T0|)^{1/4}` —
  beyond Behrend; needs `log p > 2.72·10⁸` at `ℓ=log 4`, no finite
  counterexample search possible). Dense numerics (`d=1`, `β>1/2`):
  min ratio `P40/(|T|²β/Dalt196(1)) ≥ 586`.
- Inv161-only genuine weak **false** (Sub246DenseWeak, Lean-checked
  counterexample `S29` in `ZMod 29`, depth 0, ratio `32/43`;
  `Inv161` does not imply `hBge`). Not reachable (B=Tr digit set ≠
  filtered Bohr set; init maximality fails), so reachable-trace dense
  weak remains the exact open shape. Full TraceAlt assembly variant
  built in-tree: `Sub248AssemblyTA.g787_lower_boundTA248`
  (hp1 from `TraceAlt242` via Sub244, no KM input) — checks PASS.
- PairStep241b **false** for random-like `S` (Sub247Pairstep, Lean +
  exact numerics: tiny counterexample `S={0,1,2,4}⊂ZMod 7`, `R=0.809`;
  distinct-regime `R≈α^{k-2}` at produced scale — `2S` is the dilate,
  `|2S|=|S|`, not `S+S`). Produced tuples exclude random-like `S` via
  `Mr<thr`/hno. Proved instead: fibre-pairSet step
  (`Σ_{GT}|pairSet(E_y∩U)|≤F_{k+1}`), gap form (PairStep needed only
  where `midRep(T_p)>|S|`), `hBig237` modulo `KMInput230` +
  `FirstMoment247` (`Σ|T_p|≥2t0·#good`). KM cannot close the gap
  (precision `exp(−(log1/α)^12)≪α^{O(1)}`).
- Reachable dense weak reduced (Sub249ReachDense, PASS): `Reach249`
  inductive characterization (per-character centres/radii, half-step
  side data), corrected principal lemma (`theta_midpoint249`: signed-rep
  invariant `q=(k·val−u)/p mod 2` + `val mod 2`, `4^d` classes),
  unconditional `P40(B) ≥ |B|²/4^d`, and dense/threshold weak modulo
  named `Equidist249` (per-class `P40(Tr_C) ≥ |Tr_C|²/8`). Numerics:
  no counterexample (min ratio ≥742 at `d=1`). `Equidist249` as stated
  is too strong for large `d` (full-class ratio ~`2^{-(d+1)}`); summed
  version `Σ_C P40(Tr_C) ≥ c·β·|Tr|²·8^{-d}` is the right target
  (`Dalt(d) ≫ 8^d`).
- Weighted-fibre chain with losses complete (Sub250GapFibre, PASS):
  `GapFibre250loss` (D2 with factor `lam` on gap pairs) ⇒ HF-loss ⇒
  `AvgPairWeak231` modulo `KMInput230` + `MainTerm250 lam1` +
  `FibrePair250 lam2` + budgets (`hlogJ`: `(r−1)log lam ≤` Sub237 margin
  `kf(360r−367)`, holds for `lam=Dd^{O(1)}`). `FirstMoment247` from hp1
  alone is quantitatively insufficient (needs `MainTerm250` with
  `lam1=Dd^{O(1)}`, i.e. main-term precision `pairSet(S) ≥ α|S|²/lam1`;
  hp1 gives only `lam1=8αe^{363kf}`). Exact remaining: `KMInput230`
  + equidistribution triple (`MainTerm250`/`FibrePair250`/
  `GapFibre250loss`, `Dd^{O(1)}` losses) at produced `S`.
- Dense weak: no counterexample at large `p` (Sub251SummedEquid,
  PASS: `R≥926` at `p=10000019`, `d=1`, diagonal ratio `0.25`), exact
  reduction `Σ_C P40(Tr_C) = Σ_C IntMid(Tr_C)` (integer AP3), conditional
  weak modulo named `SummedIntMid251`
  (`Σ_C IntMid(Tr_C) ≥ (1/256)β|Tr|²8^{-d}`). Per-class θ-sign balance
  is false at `k=1` (`f^B=(1,1,0,0)`); `s=0` Reach counterexamples would
  not be init tuples (maximality (3) fails).
- Uniform subset lemma from doubling alone is **false**
  (Sub252MainTerm, PASS: Behrend sphere `uniform_doubling_false252`),
  but Behrend is excluded at produced tuples by `Mr<thr`/hno.
  Transfer (`pairSet` image = ℤ `intPairCount`, Freiman-2) and
  `MainTerm250`/`FibrePair250` from `UniformInt252 X'' (Dd kf)^C`
  proved; budgets at produced tuples hold for `C≤200`.
- `SummedIntMid251` partial (`Sub254SummedIntMid.lean`, integrated,
  selected verify PASS): diagonal regime + single-interval
  density-≥3/4 regime (`c=1/18`) + conditional crossover
  (`c ≥ β/(256·2^d)`) proved unconditionally; Sub92/E162 in-tree Roth
  constants provably insufficient in remaining regime (`d≤18000` /
  `ℓ₀≤182`); numerics margin ×94.8, no counterexample. Full statement
  still needs per-class/summed Roth `c ≥ β/(256·2^d)` (interval Roth at
  density ≥1/2 alone insufficient for fragmented classes) — not in-tree.
- `UniformInt252` via hno (`Sub253UniformHno.lean`, integrated,
  selected verify PASS): Step-1 hno averaging proved; Step-2 isolated
  as named `YTransfer253`; composition `produced253_of_yTransfer`
  modulo `YTransfer253 + KMInput230 + hBad252-shape + hlogJ(lamGap253)`
  (the `hlogJ` at huge `lamGap253` is size-incompatible as stated —
  open). Behrend/digit tuple does **not** falsify `YTransfer253` at
  produced tuples (excluded by near/hraw/stage parity/doubling-vs-thr;
  trimmed variant fails hno by Turán) — scratch report
  `C:\Temp\opencode\sub255_ytransfer_behrend.md`. Sphere abstract
  exclusion still needs a lower doubling bound.
- **Route B shortcut verified** (`Sub255FibreUniform.lean`, integrated,
  selected verify PASS): `FibreUniformInt255` (only `A=X''` and fibre
  preimages `A_y` need `|A|² ≤ K·intPairCount`, `K=8exp(363kf)`) ⇒
  `CountingInputProd233` directly — no KM, TraceAlt, or Sub250 budgets
  (`K` provably does not fit `hbud0`/`hlogJ`; direct implication only).
  Remaining single input: fibre-uniformity at produced tuples.
- **Greedy step formalized, residual NOT ruled out by near/stage**
  (`Sub256GreedyStep.lean`, integrated, selected verify PASS): one-step
  greedy lemma + strengthened hno + stage cross-sums-avoid-host proved.
  Translated AP-free candidate excluded by `near`+`hraw` unconditionally
  (`|Y\X|≥m−3` vs allowed `≤m/k²⁹`), but sparse residual `B` survives
  all listed near/stage inequalities — exact energy/Turán gap factor
  `F·k'²·ρ` (`F=691200·C₁²kf²⁹`, `ρ=|Xp|/|B|≤2(2K)^r`); closing needs a
  Freiman-model midpoint lower bound for `B` itself (KM/hp1-type), not
  in ThresholdData fields. Reports:
  `C:\Temp\opencode\sub255_greedy_residual.md`,
  `sub255_closure_map.md`, `sub255_ytransfer_behrend.md`.
- **KM/hp1 budget-impossible for fibres `r≥1`**
  (`Sub257FibreBudget.lean`, integrated, selected verify PASS):
  `km_budget_fail_rge1_256` (`C·L^12+log8 > 363kf` whenever
  `L ≥ 363kf`, all `kf≥2`) and `e162_budget_fail_256`. Density-only
  KM/hp1/GAP routes cannot give `FibreUniformInt255` at `r≥1`
  (feasible only at level-0 `r=0`, `kf≥kf0(C)`). Correction noted:
  in-tree `Dd(kf)≈kf^181` in log terms (`log Dd = 181 log kf + O(1)`).
- **Per-fibre iteration162 blocked**
  (`Sub259PerFibreIter162.lean`, integrated, selected verify PASS):
  no in-tree `ZMod N→ZMod p` lift from `|S-S|<N/4`; goodness gives only
  `τ(r)≤|E_y|` (no `ℓ_y` control: need `E162(ℓ_y)≤363kf`); per-fibre
  spectral inheritance false (only averaged, Sub215–219). Diagonal
  regime + budget obstructions formalized.
- **KM Lemma 4.2 (`k=2`) formalized** (`Sub258KmBlock.lean`, integrated,
  selected verify PASS): median/sifting bound
  `exists_sift_median256` + cross form — genuine KM §4 feeder ingredient
  (discharges no `KMInput230` conjunct; full KM still ~4k–7k lines:
  §4 general-k, §5 spectral, §6 ℤ^r framework, §7 safe sets, §8 nice
  configurations). Reports: `C:\Temp\opencode\sub256_*.md`.
- **Carry-LP cannot close SummedIntMid; B-level core proved**
  (`Sub260CarryLP.lean`, integrated, selected verify PASS): sign/class
  LP optimum mono `=0` (explicit Farkas point discarding the mod-4
  midpoint rule); fiber/profile bounds negative at `β=0.75`. Proved:
  `|B|²/16^|Γ| ≤ Σ_C P40(B_C)` under Reach249 (B-level only) and repair
  of Sub254 single-interval theorem for empty classes
  (`summedIntMid_of_single_interval256`). Remaining regime needs genuine
  density-↓1/2 interval-Roth supersaturation with mod-4 retention.
- **Sub250/Sub253 bookkeeping corrected; per-level route removes
  `hBad`/`lamGap253`/`hlogJ`** (`Sub261GapFibreFix.lean`, integrated,
  selected verify PASS): `hlogJ256_of_Dd` true at `(Dd kf)^C0` (C0≤200);
  `not_hlogJ256_lamGap253` false at every produced tuple (`r=2`:
  `log lamGap253 ≥ kf^14/1024`); `hBad252` false in general
  (GAP-density models, BadSq/AllSq→0.98). Corrected:
  `avgPairWeak256_of_perLevel` (termwise from per-level fibre-pair,
  budget `(Dd)^C0 ≤ K`) and `produced256_of_yTransfer` — modulo
  `YTransfer253 ((Dd kf)^C1)`, `C1+2≤200`, + `KMInput230` (included,
  unused) + `hkfBig` only. Supersedes `produced253_of_yTransfer`.
  **Sole remaining input on this route: `YTransfer253` at produced
  tuples** (equidistribution of `Y`-sums vs `2X''`-sums, loss `(Dd)^C1`).
- **Route-B assembly complete modulo FibreUniform**
  (`Sub262AssemblyB.lean`, integrated, selected verify PASS):
  `g787_lower_boundB257` / `g787Real_lower_boundB257` — sole hypothesis
  `∃K0, ∀kf≥K0, ∀ produced tuples, FibreUniformInt255 X'' f
  (8exp(363kf))`; conclusion `∃N0 ∀n≥N0, (1/204800)(log n)^{14/13}
  (log log n)^{-22/13} ≤ g787 n` (+ real form). No `KMInput`,
  `TraceAlt242`, `WeightedFibreBound233`, budgets, `hBad`, `hlogJ`.
  **The whole arbitrary-host theorem now reduces to this one
  fibre-uniform input at produced tuples** (or `YTransfer253`
  `(Dd)^C1` ⇒ `UniformInt252 (Dd)^{C1+2}` ⇒ per-level route above).
- **SignedMain not closable from hp1/orthogonality**
  (`Sub263SignedMain.lean`, integrated, selected verify PASS): hp1 gives
  only full-cancellation bound at `r=0`; univ^r orthogonality wrong
  direction. Minimal weakening isolated and implication proved:
  `SignedMainInput257 ⇒ PartLower257 ⇒ AvgPairWeak231` at produced
  tuples (via `D219` tail). This is an alternative named input on the
  Sub215–219 route, not needed if FibreUniform/YTransfer lands.
- **Main-term split does not close; tail half per-fibre proved**
  (`Sub264MainTermBudget.lean`, integrated, selected verify PASS):
  per-fibre tail `≤(α/2)|E_y|²` via `2Nη219≤τ/2`; signed main triangle
  needs `|V|≥2N` (impossible), per-fibre signed main false (Sub221),
  diagonal regime empty on `good_r`. Exact gap `TripleTau218(D219)`.
- **YTransfer holds in digit-box model at `C1=2`** (scratch report
  `C:\Temp\opencode\sub257_ytransfer_digitbox.md`): parity bound
  `intPairCount ≥ |A|²/2^m` for full box, ratio `<2^m≤Dd^{1.71}`;
  sphere subsets harmless (midpoints land in box). Caveat: produced
  `X''` is only `≥|Xp|/2` in doubling `Xp`, not a full box — transfer
  needs the Freiman-model/parity argument generalized to density-≥1/2
  subsets of doubling sets (next target).
- **Blockwise YTransfer fails; transfer is global**
  (`Sub265YTransferBlocks.lean`, integrated, selected verify PASS):
  Lean powers-of-3 counterexample to same-`L` blockwise induction
  (`blockwise_counterexample257`, `not_YTransfer257`); digit-box ratio
  `2^m−1` is global (parity classes). Produced `YTransfer253`
  `(Dd)^C1` remains open; any proof must use doubling/near/scale
  globally (midpoint-class partition into `(Dd)^{O(1)}` classes), and
  is equivalent in strength to `UniformInt252` modulo `4kf`.
- **KM Lemma 4.2 at general `k` proved**
  (`Sub266KmSpectral.lean`, integrated, selected verify PASS):
  `exists_sift_median_gen258` + cross form + regression to `k=2`.
  Remaining KM ~3.7k–6.7k lines (next: Lem 4.4 density form,
  Prop 4.1(iv), §5 Prop 5.1/Lem 5.2).
- **UniformInt stress-test: no counterexample in digit-box model**
  (scratch `C:\Temp\opencode\sub258_uniform_stress.md`): loss `≤2^m`
  for every `A⊆S`, exponent `e=log2/log(2-1/t)≤1.71` vs budget 200;
  fibres `E_y` are parity classes with loss exactly 1. Caveat: produced
  `X''` is half-density in doubling `Xp`, not a full box.
- **Energy proof of YTransfer fails; middle gap enormous**
  (`Sub267YTransferEnergy.lean`, integrated, selected verify PASS):
  sketched `R2 ≥ E(A)/Δ` is false (binary cube: `E/Δ=3^m > R2=2^m`);
  correct partial-energy factor `α=E2/E` leaves middle regime
  `(Dd^198, P·Dd^{-98.75}α^{-1/2})` wide open at produced scale.
  True ratio in models `≈Dd^1.7` — statement unfalsified, energy
  method insufficient. Clean lemmas proved (`R1²≤|X|E(A)`,
  `E(A)≥|A|⁴/(Dd|Xp|)`, small-regime diagonal closings).
- **Freiman-parity route refuted as stated**
  (`Sub268UniformParity.lean`, integrated, selected verify PASS):
  in-tree containment (`freiman_containment_unconditional`,
  TuranConflict:30336) has no `ell` lower bound (class count blows
  `(Dd)^200` budget by `≳10^337` exponent); per-class loss sharp-trivial
  (`R(B,W)≥|B|`, AP-free piece + padding) at any density `δ<1`.
  Proved core only: partition bound, Cauchy combination, full-interval
  parity `|B|²≤2·intPairCount`. `UniformInt252` itself not refuted —
  proof must use hno/diag/cross-piece structure globally.
- **Greedy residual not rule-out-able by Turán+energy in any
  coordinates** (`Sub269ResidualModel.lean`, integrated, selected
  verify PASS): sharp criterion impossible (`false_of_card_lt258`:
  Turán forces `Δ_Y≥n/k'`, needed `<n/k'²`); model bounds weaker than
  retained `F̃ρn` bound. Sole exception `r=0` conditional on KMInput
  past budget threshold. Missing input is exactly a uniform relative
  midpoint bound for the residual itself.
- **KM Lemma 4.4 + Prop 4.8(iv) proved**
  (`Sub270Km44.lean`, integrated, selected verify PASS): density layer
  (§3.1–3.2 `⋆`, `‖·‖_k`), `lemma44_density259`, weighted pigeonhole.
  Remaining KM ~3.5k–6.3k lines (next: Cor 4.5, §5 Prop 5.1/Lem 5.2,
  Lem 4.7).
- **SignedMain snoc recursion does not close target**
  (`Sub271SignedMainRec.lean`, integrated, selected verify PASS): exact
  univ recursion (`crossUniv259_succ259_exact259`, normalised factor 1,
  `‖cross_r‖≤α²|S|^r`) but weighted-good budget decays `(2K)^{-r}` vs
  univ totals `|S|^r`; `1/|E|` breaks snoc orthogonality. Statement
  holds numerically with margin; route insufficient.
- **Sanders audit: conditional GAP route only**
  (`Sub272SandersAudit.lean`, integrated, selected verify PASS): no GAP
  modelling in-tree; Ruzsa covering (`exists_cover_of_doubling_int259`)
  inert alone; GAP box bound `|A|²≤2^d·pairCount_Box` proved, but
  density transfer needs explicit `hEquid` (false from `|Box|≤R|X''|`
  alone — counterexamples). Conditional: GAP+`hEquid` ⇒
  `UniformInt252 (2^d·R)` ⇒ `FibreUniformInt255`. Sanders loss
  `exp(O((log Dd)²))` exceeds `(Dd)^200` but fits `K=8exp(363kf)`.
- **FibreUniform falsification test: false at `kf=1`, safe at scale**
  (scratch `C:\Temp\opencode\sub259_fibreuniform_falsify.md`): explicit
  digit-product counterexample under listed constraints at `kf=1`
  (violation `e^86.9`, hp1/doubling/α/size hold); at genuine produced
  floor `kf ≥ 115200·C₁² ≈ 2^104` (from `hkbig`, in `ProducedTuple209`)
  the family is infeasible by ~400 orders of magnitude. Any proof must
  use the `kf` floor / produced fields essentially — density/doubling
  alone at small `kf` does not imply FibreUniform.
- **Retention not derivable from Reach249 alone; conditional theorem**
  (`Sub273Retention.lean`, integrated, selected verify PASS):
  `Tr=T0∩B` verbatim; per-class uniformity FALSE (class-emptying
  Reach-realizable); LP optimum still 0 even with mod-4 rule (missing
  input = Tr-level refined-pair frequency). Proved: exact identity
  `Σ_C P40(B_C)=Σ_D|B_D|²`, fibre bound, conditional
  `summedIntMid_of_uniform259` (uniform per-class density β′ with
  `β³2^d/256≤β'²−4^d(1−β')`). Closing β↓1/2 needs init-maximality data
  Reach249 discards (next target).
- **Bogolyubov/GAP audit: sharp dimension bound absent in-tree**
  (`Sub274BogolyubovGap.lean`, integrated, selected verify PASS):
  certified `d≤8log(1/δ)/δ` (the `1/δ` is genuine — no
  `d≤C·log(1/α)` Bogolyubov in-tree); unconditional Bohr-translate
  cover + conditional transfer (`hEquidPiece` + properness ⇒
  `FibreUniformInt255` with loss `#T·2^d·R`) formalized. Missing:
  M1 sharp Bogolyubov–Ruzsa dimension, M2 multi-dim GAP-in-Bohr,
  M3 Sanders modelling in ℤ/ZMod, M4 Bohr→ℤ transfer, M5 `hEquid`,
  M6 certified `ell≥1`.
- **Init-maximality does not close SummedIntMid**
  (`Sub275InitMaxEquid.lean`, integrated, selected verify PASS):
  universal cap `β'≤β` makes uniform-density route impossible for
  `β<β*_d` (`β*_1≈0.829`); maximality (verbatim `init160`) allows
  empty refined classes (`β'_min=0`, Lean counterexample). Salvage
  would need maximising-`z0` property not in `init160` conclusion.
- **KM §5 Prop 5.1 + Lem 5.2 proved completely**
  (`Sub276Km5.lean`, integrated, selected verify PASS): Fourier
  expansion for `𝔼f^k`, decoupling `‖f*g‖_k≤‖f⋆f‖_k^{1/2}‖g⋆g‖_k^{1/2}`.
  Remaining §5 (Prop 5.4, Cor 5.5/5.6, Prop 5.7, Lem 5.8/5.9 local)
  ~850–1570 lines; global Lem 5.2 feeds Thm 2.11 branch.
- **`hEquid` density form false even on fibres**
  (`Sub277FibreEquid.lean`, integrated, selected verify PASS):
  `pairCount_Box(A_y)≤2^d·R₂·C·intPairCount` refuted for every fixed
  `C` (doubled Behrend sphere family, Lean); conditional core
  `fibreUniform_of_fibreEquid260` proved. Sanders-scale
  `exp(O((log Dd)²))` bound remains open (fits `K`).
- **KM Cor 4.5 proved; §4.1 now complete**
  (`Sub278Km45.lean`, integrated, selected verify PASS): robust
  witness `cor45_paper260`/`cor45_robust260` from Lemma 4.4 (one
  paper constant adaptation: unified enlarged `k'`, numeric
  justification in report). Remaining KM (for `KMInput230`):
  §4.2 Lem 4.7 + Cor 4.13, §5 Prop 5.4/Cor 5.5-5.6/Prop 5.7/Lem 5.8-5.9
  (local), §6 ℤ^r framework, §7 safe sets, §8 nice configurations —
  est. ~3k–6k lines remaining.
- **KM §5.2 Prop 5.4/Cor 5.5/Cor 5.6 proved**
  (`Sub279Km54.lean`, integrated, selected verify PASS): spectral
  positivity `{f ⪰ 0}` closed under multiplication/centering;
  `𝔼[f₁⋯f_k]≥∏𝔼[f_i]`; `𝔼(D−1)^k≥0` for spec-positive density `D`.
  Remaining §5: Prop 5.7, Lem 5.8/5.9 (local) ~650–1050 lines.
- **KM Lem 4.7 + Lem 4.9 proved; Cor 4.13 premise corrected**
  (`Sub280Km47.lean`, integrated, selected verify PASS): cross-sifting
  `lemma47_counting261`, density form `lemma49_density261`. Cor 4.13
  is §4.3 (from Lem 4.11 local sifting, not Lem 4.7) — chain
  Cor4.13 → Lem8.4 (via Cor7.10 + Lem8.5 Schoen–Sisask) → Lem6.6.
- **KM §6 framework started** (`Sub281Km6.lean`, integrated, selected
  verify PASS): boxes/local density + partition averaging
  (`exists_localDensity_ge261`), `midCount_image_le261`, Def 6.3
  good-increment/spread, Prop 6.4 iteration bounds. §6 numbering:
  Thm 6.1 many-3-progs, Lem 6.6 dichotomy (content in §8 proof),
  §7 Prop 7.17 safe sets. Remaining integer route ~2.8k–3.4k lines
  (§4.3, §5.2–5.3, §7, §8 incl. Schoen–Sisask 8.5, Lem 6.5/6.6).
- **KM Lem 5.8/5.9 + Prop 5.7 (local) proved**
  (`Sub282Km58.lean`, integrated, selected verify PASS): local norms
  (§4.3 weighted), local decoupling
  `lemma58_local_decoupling261`, local lower bound
  `lemma59_local_lower261` (explicit `k'≤11k/ε`). §5 complete except
  Prop 5.7 paper threshold constant (local form with
  `4(k₀+3)≤εk'`). Next KM: §4.3 Lem 4.11/Cor 4.13, §7, §8.
- **Maximising-`z0` salvage fails as proposed**
  (`Sub283Z0Max.lean`, integrated, selected verify PASS): `init160`
  `z0` is existential averaging, not a maximiser; linear-max ≠
  cubic-max (rigorous separation); cubic averaging identity exact
  (`cubic_average_identity261`) but no closed form. Conditional
  `summedIntMid_of_cubic_max261` proved. Remaining: Roth-type bound
  `Σ_u A(u)R_T(u)≥Σ_z Need(z)` from spec — genuine open input.
- **KM §4.3 Lem 4.11 + Cor 4.13 proved**
  (`Sub284Km411.lean`, integrated, selected verify PASS): local sifting
  counting/density forms, local witness corollary (paper slips
  corrected: missing `ΣΦ₁>0`, `2^{-2dk'}` exponent).
- **KM §7 safe sets: Prop 7.17 unconditional**
  (`Sub285Km7.lean`, integrated, selected verify PASS): `t`-safe boxes
  coordinatewise (`prop717_safe262`), Cor 7.10 counting form (KM-form
  regular dilate `KMRegularDilate262` isolated as missing statement;
  in-tree gives `100d` analogue), Prop 7.7 modulo `DirichletSteps77`
  (~600–1200 lines, hardest §7 item).
- **Sharp Bogolyubov: conditional on fourth-mass domination**
  (`Sub286BogSharp.lean`, integrated, selected verify PASS):
  `bogolyubov_sharp_quarter262` (dim `≤32log(2/α)`, `ρ≥(α/2)^10`)
  under `compFourth<½specFourth`; abstract spectrum counterexample
  shows domination ≠ Parseval consequence — missing step is
  Sanders iteration / realizability input. Budget: `2^d≤K` already
  at `kf≥65536` (conditional).
- **KM Lem 8.5 (Schoen–Sisask translation invariance) forms proved;
  budget caveat** (`Sub287Km85.lean`, integrated, selected verify
  PASS): actual Lem 8.5 is translation-invariance on regular Bohr
  sets (not `δ|B'|` form); L²/L∞ almost-periodicity + KM-shaped
  `exists_km85_bohr262` via Sanders-clean proved. BUT in-tree routes
  give rank `2^{O(d⁹log d)}` at KM §8 scale — blows `O(d¹²)` budget;
  Schoen–Sisask μ_B-relative dyadic argument missing in-tree.
- **KM §8 core: unconditional Freiman/count + transport**
  (`Sub288Km8.lean`, integrated, selected verify PASS): sublevel +
  translate extraction, Freiman-2 safety/count preservation,
  Prop 8.9 transport via Lem 5.8/5.9 (`prop89_transport262`), Lem 8.4
  assembled modulo named stage inputs (`lemma84_of_inputs262`):
  stage1 Cor 7.10 package, stage2 Cor 4.13 (now Sub284), stage3
  Lem 8.5 + Prop 7.7 package. Remaining §8: Prop 8.9 derivation
  (averaging bound + Bohr/regularity/safety assembly), Prop 8.10.
- **KM Prop 7.7 induction complete; Minkowski step isolated**
  (`Sub289Km77.lean`, integrated, selected verify PASS): product-form
  Dirichlet induction (`prodDirichlet_succ263`, rank-2 case) from
  one-step input; paper cites Tao–Vu/Minkowski (no proof in KM).
  Remaining: `OneStep263` successive-minima construction.
- **KM Cor 7.10 `hsize` discharged**
  (`Sub290Km710.lean`, integrated, selected verify PASS):
  `exists_km_hsize_dilate263` (η-dependent dilate, paper `12r` form),
  `cor710_kmForm263`. Uniform two-sided Prop 7.6 isolated open.
- **Prop 8.9 stages 1–2 discharged**
  (`Sub291Km89Stage.lean`, integrated, selected verify PASS):
  doubled-cube safety, stage1 package (explicit `hsize`; in-tree
  `100r` needs `η=ε₀/(400r)`), stage2 via Sub284. Lem 8.4 now needs
  only stage3 (Lem 8.5 + Prop 7.7) upstream.
- **Schoen–Sisask dyadic assembly budget-fixed modulo Croot–Sisask**
  (`Sub292Km85Dyadic.lean`, integrated, selected verify PASS):
  faithful SS Thm 5.4 two-way split (not KM dyadic shells):
  `exists_km85_budget_fixed263` rank `≤r+4D`, radius floor explicit,
  assuming only `hcs263` (Croot–Sisask Thm 5.1/5.2 + tuple averaging).
  Budget at §8 scale: `O(d⁸)`/increment ✓.
- **Sanders iteration step proved; Bohr-relative step missing**
  (`Sub293SandersIter.lean`, integrated, selected verify PASS):
  dichotomy `sanders_dichotomy263` (density gain `(1+c)` on Bohr
  dilate or domination), abstract termination. Missing: Bohr-relative
  fourth-mass dichotomy with entropy transfer (conditional-mean gain
  under `μ_S`) — exact in-tree gap for sharp Bogolyubov.
- **Fresh full-tree `verify_all.py` PASSED (EXIT 0)** through Sub373
  (all 6 stages incl. cumulative + dual-verifier/Farkas; log
  `C:\Temp\opencode\full_verify_sub373.log`).
- **Round-10 drafts integrated**
  (`Sub294Km810/Sub295Km89Avg/Sub296SandersRel/Sub297OneStep/
  Sub298CrootSisask`, each selected verify PASS `lake env lean`
  EXIT 0, OneStep `sorry` theorem excised):
  Prop 8.10 iteration skeleton (`exists_terminal810`, γ=2⁻¹⁰,
  stage-3 isolated verbatim); Prop 8.9 `havg` from niceness (3)(4)
  (`havg_of_niceness34_264`; gaps: `hvmid` false at paper constants,
  Ex.7.3 identification); Bohr-relative Sanders dichotomy modulo
  `RelTransfer264 c₀ c₁`; one-step successive-minima downstream
  complete modulo `SuccMinData264` existence (Minkowski/HNF missing;
  primitivity caveat); Croot–Sisask assembly modulo `Ss51Output264`
  (Sub292 packaging flaw corrected: `X=T−z` need not ⊆B).
- **`Ss51Output264` proved modulo `L2Sampling265`** (SS Thm 2.1 at
  `p=2`, tree-normalised): `Sub299Ss51.lean` integrated, selected
  verify PASS (`ss51Output264_of_L2Sampling265`). Unconditional form
  false (empty-Bohr edge case, Lean-proved); spectrum route
  budget-insufficient at KM scale — general-`p` sampling at
  `p≍3log(2/η)` is the remaining form.
- **`FibreConditionalMeanLemma265` FALSE as stated**
  (`Sub306FibreLemma.lean`, integrated, selected verify PASS):
  counterexample `G=(ZMod 4)^18`, `X={0,1}^18`, `ρ=3/2` regular,
  `¬dom^B`, but `coordKer γ={0}` ⇒ no active character —
  `not_fibreConditionalMeanLemma265` (all `c₀c₁`), and
  `RelTransfer264` likewise false there. Missing hypotheses:
  nontrivial `coordKer γ` + intended link `X=(S∩(x₀+B))−x₀`.
- **Prop 8.10 proved modulo three named inputs**
  (`Sub307Prop810.lean`, integrated, selected verify PASS):
  `prop810810` in Sub294's `Prop810Outcome810` form (corrected to
  `2≤r` — Sub294 outcome false at `r=1`, counterexample in-tree).
  Remaining inputs: `PrimeSupply810` (distinct odd primes,
  PNT-strength), `SmoothingInput810`, `AlignmentInput810`.
- **Minkowski II (Henk counting) compiled**
  (`Sub308Mink2.lean`, integrated, selected verify PASS):
  `exists_succMinData264C266` with `∏λ≤2^(d-1)·N^(d-1)` (not exact
  `hprod`); downstream Prop 7.7 factor loses `2^(d-1)`.
- **`PrimeSupply810` discharged at large scale**
  (`Sub309PrimeSupply.lean`, integrated, selected verify PASS):
  `exists_primeSupply810_threshold` from Mathlib PNT
  (`Nat.isEquivalent_primeCounting`) + Hall; unrestricted form
  false at small scales (`primeSupply810_false_small`) — small
  coordinates need slice-fixing/rank-drop or threshold hypothesis.
- **Corrected fibre lemma proved modulo `(iii-V)`**
  (`Sub310FibreLemma2.lean`, integrated, selected verify PASS):
  `fibreConditionalMeanLemma267_proved` (active-χ given, fibre link
  `X=(S∩(x₀+B))−x₀`, `Q`-clause genuinely derived, density via
  diagonal Parseval + centre transfer). Remaining input `(iii-V)`
  relative second-moment bound (span-Γ mass) — the modelling step;
  `RelTransfer267` + corrected dichotomy restated per-step.
- **General-`p` SS lift proved modulo `LpSampling267`**
  (`Sub311SsP.lean`, integrated, selected verify PASS):
  `ssSampling267` ⇒ `Ss51Output264` at `p=3log(2/η)` with explicit
  `Dexp267`, feeding Sub298/Sub292 budget chain. Corrected spectrum
  route shown budget-insufficient (`dcorrCrude267_gt_allowed267`).
  Remaining exactly: Croot–Sisask probabilistic sampling argument.
- **KM assembly bridges: B4 corrected+proved, B3 core proved**
  (`Sub312Bridges.lean`, integrated, selected verify PASS): literal
  `hNextPack` field false (`not_b4Field267`, missing `A'⊆A`);
  corrected `nextPack267` proved. B3: CRT, GAP→proper progression,
  stage-2 ratios, rank budget, `stage3_prog267` core proved;
  remaining mismatches M1–M6 (translate clause, sbound domination,
  parameter selection, uniformity). B2 remains hypothesis
  `hProp810` (Sub307 signature mismatch: `2≤r`, per-instance
  constants, PrimeSupply/Smoothing/Alignment inputs).
- **B2 reconciliation: Sub302 record currently EMPTY**
  (`Sub313B2.lean`, integrated, selected verify PASS):
  `kmInputs265_false` (outcome false at `r=1`, all constants) and
  `step265_false_at_r1` (chain conclusion false at rank 1).
  Bridge conditional on explicit-constants form of Sub307
  (`hProp810'_of_explicit`; at assembly `ε=1/512`: Cp=28,
  Cs=33+log₂24; uniform-over-ε false). Amendments needed in
  Sub302: expose constants, `2≤r` + rank-1 branch (κ=½ form),
  prime-scale decision — patch list in `sub268_b2.md` §6.
- **`(iii-V)` refuted; corrected v2 dichotomy proved**
  (`Sub314Iiiv.lean`, integrated, selected verify PASS): span
  closeness false (`ZMod 100` counterexample); span Parseval/mass
  `spanMass_ge268` proved; `FibreConditionalMeanLemma267_v2`
  proved (density gain ∨ weighted-bound terminal case).
- **Smoothing/alignment discharged (with largeness)**
  (`Sub315SmoothAlign.lean`, integrated, selected verify PASS):
  `smoothing810_268` under `(pᵢ+1)≤δNᵢ` (counterexample otherwise);
  alignment at paper constants for relative sub-box;
  `prop810810268_discharged`.
- **B3 mismatches mostly discharged**
  (`Sub316B3.lean`, integrated, selected verify PASS): M1b translate
  averaging proved, M2 record amendment (`KmInputs268` with
  `1≤C10,Cd2,Cr`), M3 parameter selection, `stage3_core268`
  centerpiece; M1a conditional (normalization bridge), M4 one step,
  M5 ∀-gap exact (trigger monotonicity false).
- **`LpSampling267` PROVED at explicit absolute constant**
  (`Sub317Sampling.lean`, integrated, selected verify PASS):
  `lpSampling267_proved268` with `C0=4096001`, all real `p≥2`
  (Bloom–Sisask §6/App. B route: binomial moments + Markov tuples +
  double counting + even-integer interpolation);
  `ss51_unconditional268` feeds Sub311 giving `Ss51Output264`
  **unconditionally** at `p=3log(2/η)`. (Small-`C0` form false,
  Sub305.) **KM §8 stage-3 input via Ss51 now closed.**
- **Strong prime threshold + `D^12` accounting**
  (`Sub338PrimeStrong.lean` + `Sub341D12.lean`, integrated, selected
  verify PASS): `log T271Strong ≤ 40·log(r+2)` (`C_T=40`);
  `kmExponent12_272` with `C=CtotalS272 K63 C_T` under strong
  `hTboundS`. Sub337's crude threshold fails strong form (only
  `D^21`); Sub331's `T271` alignment needs the Strong redefinition.
- **`hProp77C269` discharged verbatim**
  (`Sub339H77Field.lean`, integrated, selected verify PASS):
  demanded size `D=2^(R-#Γc)·F(4π)` from Sub319 frozen-loss form;
  patch-ready record update proved. Remaining: enlarged constants
  (`2K63≤C10`, `2≤Cd2`) + `hlog` in sbound chain.
- **Rank-1 `μ>1/2` companion (modulo normalized `(iii-W270)`)**
  (`Sub340Rank1High.lean`, integrated, selected verify PASS):
  `μ≥3/4` unconditional via Sub254 (`κ=1/18`); `(1/2,3/4]` modulo
  normalized `(iii-W270)` + realization package. `IntervalGain273`
  universal form false (periodic obstruction, formalized).
- **Capstone2: most record fields discharged in-copy**
  (`Sub342Capstone2.lean`, integrated, selected verify PASS):
  `kmInput230le_unconditional272` modulo remaining explicit fields:
  record-choice inequalities, `hCpDom270/hCsDom270` (∀d0 form
  unsatisfiable — needs `hTboundS` reformulation per Sub341),
  `hRed272`, `hRank1Form272`, `hRank1Needed270` (RothInput271),
  `hRank1High270` (κ mismatch vs Sub340), `hEx73_270`, `hWidth270`,
  `hRepair`, `hDblEta270` (η-fit + strong-Pof/hlog).
- **`hRed273` discharged (variant constants)**
  (`Sub348Red273.lean`, integrated, selected verify PASS):
  `hRed273_of_variant` + domination vs `Cp271/Cs271` (Cs correction
  via `T≥16385(R+1)`); consumption to `Outcome270` at
  `Cprog274/Csize274`. Remaining: Sub331 factor lemmas at variant
  constants (patched `step270` still needed).
- **Ex73 adjusted field integrated**
  (`Sub349Ex73Adj.lean`, integrated, selected verify PASS):
  `hEx73_273` discharge + downstream transfers at adjusted cube;
  `hRepairAdjusted275` stated (niceness(3) at `m'` not monotone —
  needs amended repair input).
- **`hDblEta270` discharge (repaired clause 1)**
  (`Sub350DblEta.lean`, integrated, selected verify PASS): verbatim
  `(Dpar:ℝ)≤d0` undischargable (refuted); repaired form with
  `((Dpar)+2)^4≤525⁴(d0+2)^8` proved. Remaining: `|Bδ|≤|G|/17`
  (no absolute Bohr upper bound in-tree), `hlog` ρ-lower-bound.
- **Rank-1 form assembled (weak successor)**
  (`Sub351Rank1Form.lean`, integrated, selected verify PASS):
  `hRank1Form275` modulo record signs only — density clause
  weakened to `(1/4)μ` successor (Sub345 weak successor upgraded
  1/8→1/4). WARNING: one-step field; global `StepProps275` swap in
  iteration unjustified alone (needs successor facts + diagonal
  termination, or strong route modulo `RothInput271`+(iii-W270)).
- **Capstone3: `hCpDom`→`hTboundS` patch + final-arith rerun**
  (`Sub352Capstone3.lean`, integrated, selected verify PASS):
  `KmInputs275` with discharged `hTboundS270` (C_T=40);
  `step275`/`final_arith275` rerun at `d0`-dependent constants;
  `C0total275 = CtotalS272 K63 40 + stage-3 terms` (pure
  `CtotalS272` coefficient would be false — flagged).
- **Capstone5: Ex73-adjusted patch integrated**
  (`Sub353Capstone5.lean`, integrated, selected verify PASS):
  `hEx73_270`+`hWidth270` fields deleted (discharged internally via
  Sub349 at `δ_nice=(1/512)/(2r)`, no scale hypothesis needed);
  `hRepair` replaced by `hRepairAdjusted275` (remaining field:
  niceness (3) at adjusted cube `m'` via μ₂-averaging).
- **`hRed273` consumption patched**
  (`Sub354Capstone4.lean`, integrated, selected verify PASS):
  record field→variant discharged (`hRed273_discharged276`);
  factor lemmas generalised (direction correction: transfer valid
  for `Cprog ≤ Cp272_512`, opposite of assignment sketch).
- **`hDblEta270` remaining conjuncts discharged (repaired form)**
  (`Sub355DblEta2.lean`, integrated, selected verify PASS):
  `aC`/`aB` exponents clean (`Dpar276=⌈2dk'+1+2#Γ·logb₂(10/(ηρ))⌉₊`);
  Bohr upper bound needs spacing hypothesis (unconditional false);
  `hlog` correct form `268(d0+2)²` (verbatim `(d0+2)²` false);
  ρ-invariant `logb₂(1/ρ)≤(d0+2)²` NOT preserved by floor chain.
- **Round-29 discharges integrated**
  (`Sub382SmallRoth283`/`Sub383Repair278`/`Sub384Hfit283`/
  `Sub390Capstone11`, selected verify PASS each): SmallRoth283
  amended three-way discharge (verbatim open in middle regime);
  Repair283 clauses (1)–(9) at paper centre + (10) at averaging
  centre (`hzero` ratio hyp false at site — retained);
  `hfit283` local exponent bound proved; `hpof283` via
  `hlog268_total283` (remaining `hρlog`/`hRlog` inputs).
  Capstone11: `KmInputs281` remaining 5 fields/4 open groups
  (`hDomConv283`→`hPackaging284`, `hSmallRoth283`, `hRepair283`,
  `hfit283`+`hpof283`, constants witnessed explicit).
- **Round-29 discharges integrated**
  (`Sub392Repair283`/`Sub393Hfit283`/`Sub394SmallRoth283`/
  `Sub395Capstone12`, selected verify PASS each): Repair283
  split-centre discharge (clauses (1)–(9) paper centre, (10)
  averaging centre; ratio hyp retained); Hfit283 local exponent
  bound + hpof at produced pair (remaining `hρlog`/`hRlog` inputs);
  SmallRoth283 amended three-way discharge (verbatim open in
  middle regime); DomConv283 genuine modulo `DomPackaging283`.
  Capstone12: `KmInputs282` remaining fields exactly 3 —
  `hPackaging285`, `hRatio285`, `hThresh285` (+ constants witnessed).
- **Round-30 discharges integrated**
  (`Sub396Repair283Full`/`Sub397SmallRoth283Full`/
  `Sub398DomPackaging285`, builds + selected verify PASS each):
  Repair283 single-centre (1)–(10) modulo exactly `Ratio286`
  (weak `/2^(r+2)` form `Ratio286Weak` false in general under
  IsNice810+bounds — site discharge/counterexample open);
  SmallRoth286 trichotomy modulo Packaging286Amended +
  RothInput271286 (prime supply discharged; verbatim field fails
  at `μ>1/2` + genuine-vs-growth clauses); DomPackaging285 sharp
  clause OPEN for nonempty Sanders pieces (compression refuted,
  empty piece proved); amended growth-clause `Packaging286`
  proved, but crude `lossMid285=2log₂(p+1)` absorption FALSE in
  dense regime (`logb₂(p+1)≤ℓ+d0+3` refuted) — density-loss
  original-box successor (round-31 task) is the replacement route.
  Hfit283full + Capstone13 integrated (next bullets).
  **Round-31 launched:** DomPack287 density-loss successor,
  RothInput271 via Bertrand (drop `N₀`), WeightedAt via
  UniformInt252-at-produced, Ratio286Weak at site, endpoint glue
  (done, next bullet).
- **Capstone13 + HfitFull + endpoint integrated**
  (`Sub399Capstone13`/`Sub400Hfit283Full`/`Sub401Endpoint`,
  builds + selected verify PASS each): Capstone13 `KmInputs283`
  (deleted: sharp packaging via amended growth theorem,
  SmallRoth via sibling discharge, fit/progression, repair body;
  remaining 4 fields: `hFloc283` (Eta), `hRho283` (bundled logs),
  `hRoth283` (Roth + ∀-piece packaging), `hRatio283` (=`Ratio286`);
  Sub400's amended produced-pair hpof NOT yet consumed there);
  Hfit283 verbatim modulo Eta `|Y|≤|−F|`, window `hW` discharged,
  local amended fit modulo `hFloc286`+`htrans286`+`hh.n≤257`,
  hpof286 all-`d0` at produced pair (remaining: Eta,
  `#Γ≤Rmax272`, `hPofWeak`, sandwich bundle); **endpoint glue
  complete**: `g787_of_KM_and_weighted287` (Sub401) — arbitrary
  integer+real host bound
  `(1/204800)(log n)^{14/13}(loglog n)^{-22/13}` from ONLY
  `∃C>0, KMInput230le265 C` + eventual `WeightedAt` (distinct-pair
  convention; bound shape exactly Sub201's, no loss).
- **`RothInput271` discharged in amended form**
  (`Sub357RothInput.lean`, integrated, selected verify PASS):
  dom⇒many(1/4) FALSE (digit AP-free family, dom persists,
  ratio→0 — no fixed κ); ¬dom⇒Step275 successor via Sub293 gain.
  Amended `hRank1Needed276` proved (many branch vacuous).
- **Bohr upper bound via one coordinate**
  (`Sub358BohrUpper.lean`, integrated, selected verify PASS):
  product formula false under in-tree DissociatedSet (`{χ,2χ}`
  counterexample); correct route: single-coordinate injection —
  `bohr_card_le_div277` at `t≤1/25`, `p≥100`.
- **Rank-1 iteration lemma**
  (`Sub359Rank1Iter.lean`, integrated, selected verify PASS):
  successor facts (`p≤4N`, `|A'|=|A|`, `μ/4≤μ'≤μ/2`), iteration to
  diagonal terminal. Exponent absorption needs `j≤ℓ+d0` input —
  FALSE at `μ∈(1/2,3/4)`, `|A|≈0.6M` (strong route required there).
- **`hRepairAdjusted275` niceness-(3) discharged**
  (`Sub360RepairAdj.lean`, integrated, selected verify PASS):
  μ₂-averaging at general `mm` gives centre `v` with niceness(3)
  at adjusted cube (no `δN≥96` needed); full field with single
  `(v,M,δ')` for clauses 7–8 still open (isolated).
- **Capstone6 compiled**
  (`Sub361Capstone6.lean`, integrated, selected verify PASS):
  `KmInputs277` + `step277` + `kmInput230le_unconditional277`;
  Ex73 discharged in-copy, `hRed273` discharged, `hTboundS270`
  discharged. Remaining fields: 13 constants/record-choice +
  `hRank1FormStrong277`, `hRothInput277`, `hW270Norm277`,
  `hRank1Realize277`, `hRepairAdjusted275`, `hDblEta277`.
- **`hW270Norm277` augmented form discharged**
  (`Sub362W270Norm.lean`, integrated, selected verify PASS):
  verbatim field false (needs `(iii-Q)`; `τ₀²≥1/16` from it via
  `|X|≤|S|`); `W270Span271Q278` proved from Sub334 at every
  regular floor radius (no radius mismatch).
- **`hDblEta277` discharged modulo `hfit278`/`hpof278`**
  (`Sub363DblEta3.lean`, integrated, selected verify PASS):
  per-pair discharge at `Dpar277=⌈2dk'+1+2aB⌉₊`; `(Eta)` ratio
  route corrected (needs `|Bδ|≤|G|/17`, supplied for `ZMod p` by
  Sub358); `hlog` correct form `268(d0+2)²` via degree-3 chain;
  `hρ0` remains open.
- **`hRothInput277` neither discharged nor refuted; amended proved**
  (`Sub364Roth277.lean`, integrated, selected verify PASS): dom-case
  `Many(1/4)` route refuted (Sub357 family satisfies field via
  successor branch at zero constants); ¬dom gain audits show
  τ-step always insufficient, off-spectrum needs `p≤(5/2)N`
  (Mathlib PNT gives prime in `(2N,(5/2)N]` for `N≥N₀`
  nonconstructive + `N≤50` explicit; mid-range open); packaging
  gap decisive (`|box tt|=|B'|` needed). Amended `RothInput278`
  (StepProps275 at `(1/4)μ`) proved modulo record signs.
- **DomInput281 amended form proved**
  (`Sub377DomInput.lean`, integrated, selected verify PASS):
  verbatim route dead in middle regime (sharp endpoint lemma);
  `DomInput281_amended281` (Many(1/4) ∨ StepProps275 successor)
  proved, packaging hypothesis genuinely unused in dom case.
  (Audit: Sub361 already contains the Sub353 Ex73Adj merge —
  no duplicate Sub362 needed.)
- **SmallRoth279 dichotomy + Repair278 + Hfit discharges**
  (`Sub382SmallRoth`/`Sub383Repair278`/`Sub384Hfit`, integrated,
  selected verify PASS): three-way rank-1 discharge modulo
  `PackagingInput281`+`DomInput281` genuine-scale inputs;
  repair clauses (1)–(9) at paper centre + (10) at averaging
  centre (`hRepair278_discharge283` modulo ratio hyp);
  `hfit279` local exponent bound proved, `hpof279` via
  `hlog268_total283` (remaining: `hρlog`/`hRlog` inputs).
- **Capstone10 compiled: 5 fields / 4 open groups remain**
  (`Sub385Capstone10.lean`, integrated, selected verify PASS):
  `KmInputs280` with DomConv/SmallRoth/Repair283/Hfit283 fields
  restated to discharged forms; `hKM278` deleted (unconsumed);
  `final_arith280` at κ=2⁻⁶² form. Remaining: `hDomConv283`,
  `hSmallRoth283`, `hRepair283`, `hfit283`+`hpof283`.
- **Rank-1 iteration terminal predicate proved**
  (`Sub378Rank1Term.lean`, integrated, selected verify PASS):
  `rank1_iter_terminal282` — absorb case (diagonal⇒KM form)
  needs `Absorb282: μ|A|≤2^{C(ℓ+2)^12}` (FALSE dense:
  `absorb282_false_dense`); large case ⇒ strong StepProps270
  successor modulo `Large282` (RothInput271+W270+RealizePack).
- **Capstone9 compiled: 6 fields / 8 atomic inputs remain**
  (`Sub379Capstone9.lean`, integrated, selected verify PASS):
  `KmInputs279` with W270/Roth/Realize/Repair/DblEta fields
  restated to discharged forms (`hW270Norm278` discharged in-copy,
  `hB3stage3_279` preserved-witness rewiring, κ=2⁻⁶² final arith).
  Remaining: `hRothInputs279` conjunction (PackagingInput281 ∧
  DomInput281 ∧ SmallRoth279), `hRank1Realize278` (β-scale),
  `hRepair278` (clauses 5/7/10 theorems; clause 8 in-field),
  `hDblEta278` (`hfit278`/`hpof278`), constants (7 witness values).
- **PackagingInput281 verbatim false; amended proved**
  (`Sub380Packaging.lean`, integrated, selected verify PASS):
  zero-constant counterexample (empty Bohr, `(1/2)·3≤0`);
  amended `amended281` via order-compression representative
  (`packaging282_of_any`, density exact by cardinality);
  caveat: compression can increase midCount (decide example) —
  successor is `StepProps270NoMid282` form.
- **`hRank1Realize278` discharged (amended β-scale form)**
  (`Sub374Realize278.lean`, integrated, selected verify PASS):
  `β=μ` false (`β≤μ/4`, `mismatch281` proved); amended pack with
  `μ/8≤β≤μ/4`, `τ₀=1/4` tight, both successor conjuncts proved.
- **Capstone8 sibling audit: sibling draft is cleaner base**
  (scratch `sub281_capstone8audit.md`): 4493-line sibling has
  0 sorries (canonical has 7); Ex73 merge present, `hRed273`/
  `hTboundS270` discharged in-copy, constants exact; defects:
  `hRepair→hRepair278` rename incomplete at 4 consumer sites,
  `final_arith` κ mismatch (uses 1/18 D+5, not 2⁻⁶²/D+62).
- **Capstone8 (sibling) fixed to compiling**
  (`Sub375Capstone8.lean`, integrated, selected verify PASS):
  EXIT 0 sorry-free; deviation flagged — 278 field types restored
  to strong forms (`RothInput271`, `Rank1RealizePack273`, Sub349
  `hRepairAdjusted275`, `DblEtaStrong278`) since weak forms cannot
  feed unchanged `step277`. Remaining fields (6):
  `hRank1FormStrong278`, `hRothInput278`, `hRank1Realize278`,
  `hRepair278`, `hDblEta278`, `hKM278`.
- **`hRothInput278` discharge modulo 3 inputs**
  (`Sub376RothDichotomy.lean`, integrated, selected verify PASS):
  verbatim field NOT discharged: τ-step always insufficient,
  off-spectrum needs `p≤(5/2)N` (PNT: prime there for `N≥N₀`
  nonconstructive + `N≤50`; mid-range open), packaging needs
  `|B'|≥(1025/3072)p` (Sub293 gives `≤p/40`). Amended
  StepProps275 form proved (`amended_discharge281`).
- **Rank-2 reduction integrated (large-`N` unconditional)**
  (`Sub369Rank2Red.lean`, integrated, selected verify PASS):
  `large279` via Sub368 split + Sub348 at `(2,2)` (Cp=28);
  honest many-coefficient `2⁻⁶²` (not `1/64` — factor 16 from
  card retention × `2⁻⁵⁶` from `Outcome270`); small-`N` case
  modulo `RothInput271` (Sub329 form, diagonal unconditional).
- **`WeightedAt` ⇔ signed-main identification; KM route refuted**
  (`Sub370WeightedAt.lean`, integrated, selected verify PASS):
  `weightedAt_of_signedMain279` (W=0 given SignedMainInput257);
  absolute/triangle bound exceeds allowance by `≥4|S|`
  (`dcorrCrude267`-type, growing in `kf` — no threshold repairs);
  KM in-tree content at produced tuples is level-0 hp1 only.
  Remaining: genuine signed cancellation in `M_{D219}` or
  Sub261 UniformInt per-level input. Separate workstream (E).
- **Preserved-witness Stage2Shape proved**
  (`Sub371Stage2Preserved.lean`, integrated, selected verify PASS):
  `Stage2Preserved279` structure (Bohr identities, `d`, `k'=max k n`
  retained); actual outputs satisfy it; singleton counterexample
  excluded (`k'≥257` at `ε₀=1/4`, budget cap); η-fit at preserved
  witnesses proved modulo explicit exponent bound `522(d0+2)²`.
- **Eta rank-cap: (i)/(ii) refuted, (iii) local sampling wins**
  (`Sub372RankCap.lean`, integrated, selected verify PASS):
  stronger rank restriction not entailed (`rank_cap_not_entailed279`);
  diagonal high-rank termination refuted at large prime;
  local route proved end-to-end (`local279`): window `X+Y+B_η`,
  SS triple `(Y,X,L_loc)`, `η_loc=|X|/|L_loc|≥2^{-s}`, no `#Γ`
  condition. Remaining inputs: `hWcard/hYgrow`, `hFloc`, `hXleL`.
- **Consistency audit F: `KmInputs277` empty for three reasons**
  (scratch `C:\Temp\opencode\sub279_consistency.md`, 82/82 python
  checks PASS, Lean `sub279_repair.lean` exit 0 — NOT yet integrated):
  (1) `hDblEta277` refuted (Sub365); (2) `hW270Norm277` verbatim
  **refuted new** (`G=(ZMod 2)⁴, τ₀=1/15`: 226/225 < 65/64);
  (3) `hRepairAdjusted275` **refuted new** (empty `A₀` nice at
  `δ=10`, prescribed `m'=2` impossible). Repair record proposed
  in report §7 (Q-augmented W270 proved Sub362, preserved-witness
  DblEta, Repair with `δ≤1/2, 3≤δNᵢ, rδ≤3/8`, `57≤C` for KMInput).
- **Registration audit clean** (scratch `sub276_coverage.md`):
  Sub294–352 all registered/probed/lib-imported (0 bad of 1095
  probes); cumulative coverage actually ends at Sub183-era
  (376 conjuncts) — extension deferred (minimal-11 plan in report).
- **Strong `hTboundS` instantiation: `D^12` unconditional form**
  (`Sub343D12Uncond.lean`, integrated, selected verify PASS):
  `kmExponent12_uncond274` at `C_T=40` via Sub341 generic theorem;
  `KmInputs274` record clone with discharged `hTboundS270` field
  replacing unsatisfiable `hCpDom270/hCsDom270`. Caveat: no
  `T271Strong↔T271` comparison (conditional monotonicity only);
  `step270`/`final_arith270` rerun still pending.
- **η-fit audit: `Θ(d0²)` actual, `^4` budget repair fits**
  (`Sub344EtaFit.lean`, integrated, selected verify PASS):
  `2dk₃+1≤⌊d0⌋` refuted (counterexample + parametric); repaired
  `dexp_bound274` (`^4` form, `M=525⁴`, `K63≥8·525⁴·Css271+16`)
  with downstream exponents unchanged. Flagged: `η₂=|Y|/|F|` and
  doubling-for-`X` in `hDblEta270` route unbounded by `O(d0²)`
  from current hypotheses (patch P9).
- **Rank-1 realization: literal pack false, corrected pack proved**
  (`Sub345Rank1Realize.lean`, integrated, selected verify PASS):
  prime embedding `p∈(2N,4N]` all `N≥1`, order-2 Freiman iff,
  `β≤μ/4<μ` (`beta_ne_mu274` — exact β-identification false);
  `rank1RealizePack274_proved` corrected pack + weak successor
  (`rank1_weak_successor274`, density `≥(μ/8)(1+c₀)`).
- **`hWidth270` field false; adjusted-cube replacement proved**
  (`Sub346Width.lean`, integrated, selected verify PASS): width at
  `i=j` forces `mᵢ<50r` (scale-free obstruction,
  `not_hWidth270_shape274`); multiplicative shrink also fails.
  Correct: dilate at `H/2`, `m'ᵢ=⌊(Nᵢ/π)arcsin(ρ'/2)⌋₊`
  (`exists_regular_bohr_eq_shrunkAdjusted274`, product loss
  `≥(1/9)^r`); amended field `Ex73Adjusted274` proved.
- **`Reduced810Form272` verbatim not discharged; variant proved**
  (`Sub347Red810.lean`, integrated, selected verify PASS): fixed
  constants fail at 4 sites (formal counter-inequalities);
  enlarged-constant variant `reduced810Form272_variant`
  (`Cp272_512 R r' = 28+2log₂(R/r')`) proved. Filling `hRed272`
  needs field→variant constants + Sub331 enlargement recheck.
- **`hB1ss51` field proved modulo `(Dbl)`/`(Eta)`**
  (`Sub318Ss51Forall.lean`, integrated, selected verify PASS):
  `Css269=49152013`, budget fits at `d0≥142`
  (`budget_threshold269`); verbatim field omits doubling/`|M|≤|L|`
  hypotheses Sub317 needs — must be supplied upstream.
- **SuccMinC→Prop 7.7: 4π-field proved, 2π-field blocked**
  (`Sub319SuccMinC.lean`, integrated, selected verify PASS):
  `prop77Field4π269`; verbatim Sub302 field demands exact
  `(ρ0/2πR)^R` (loss strict, `c_bound_not_exact269`) — three
  exact-`h77` sites need lockstep weakening to 4π-form.
- **M1a bridge proved** (`Sub320M1a.lean`, integrated, selected
  verify PASS): correct triple `(X,Y,−F)`, pairing invariance of
  `subInd` with error `4ε85` (`stage3_translate_of_h85_16` at
  `δ0=1/128`); Markov-on-level-set route false (sublevel, not
  superlevel — corrected complement form).
- **M4 doubling iteration + M5 uniformity-as-needed**
  (`Sub321M45.lean`, integrated, selected verify PASS): factor-2
  doubling at regular dilates (chain-conditional + covering forms);
  `step265` consumes stage-3 at exactly one specific trigger pair —
  ∀-form unnecessary (`lemma84_of_stage2_specific269`).
- **Amended record `KmInputs269` compiles**
  (`Sub322KmRecord2.lean`, integrated, selected verify PASS):
  B4+`A'⊆A`, B2 `2≤r`+explicit constants, per-step `hRel269`
  (proved from Sub310 v2), C-form SuccMin field.
  **Undischarged fields remain:** `hRank1Needed269` (rank-1 branch;
  pure κ=½ count false by Behrend), `hProp77C269` (sibling:
  4π-consumption), `hPrimeSupply269` (false at small scales —
  needs threshold/small-box branch), `hSmooth269/hAlign269`
  (now Sub315, signature-match pending).
- **4π lockstep weakening discharged**
  (`Sub323H77Weak.lean`, integrated, selected verify PASS):
  `Prop77Field4π810` from Sub319, product transport, sbound
  reproof with enlarged constants (`exists_kmInputs268_strong270`);
  structural ∀-GAP form remains false (as in Sub294/297).
- **PrimeSupply small scales: amended field proved**
  (`Sub324PrimeSmall.lean`, integrated, selected verify PASS):
  verbatim field false (`not_hPrimeSupply269_shape`); threshold +
  simultaneous slice-fixing proved. Remaining: `hProp810_v3`
  small-branch discharger in step269.
- **`(iii-V)` weighted bound modulo `(iii-W270)`**
  (`Sub325Iiiv2.lean`, integrated, selected verify PASS):
  `weighted_ge270` (1/64 form, `(iii-β)` explicit necessary);
  `β>64/65` ⇒ domination forced (`dom_of_beta_gt270`).
  Exact remaining modelling input: `(iii-W270)` weighted span-Γ bound.
- **`(Dbl)`/`(Eta)` upstream supplied**
  (`Sub326DblEta.lean`, integrated, selected verify PASS):
  density route `Dbl269` at `Dpar:=⌈d0⌉₊+1` (necessary: `Dpar≤d0`
  false in general); `(Eta)` explicit at stage-2 discharge
  (wrong-way inclusions flagged); `hB1ss51_discharge269` combined.
- **Explicit-constants Prop 8.10 integrated**
  (`Sub328Prop810Exp.lean`, selected verify PASS): proof-preserving
  restatement `prop810810_explicit271_at512` (Cp=28,
  Cs=33+log₂24 at ε=1/512); Sub307 left untouched (callers to switch).
- **Rank-1 repaired field proved modulo `RothInput271`**
  (`Sub329Rank1Fix.lean`, integrated, selected verify PASS):
  `μ≤1/2`, `κ=1/4` amended field; diagonal regime unconditional;
  `(iii-W270)` segment ⇒ density gain proved; remaining:
  iterate gain to `StepProps269` successor + Bohr→box packaging
  (prefix case proved). `μ>1/2` needs companion branch.
- **M1a `Dpar` tension resolved (dichotomy closed)**
  (`Sub330M1aResid.lean`, integrated, selected verify PASS):
  `m1a_closed271` at `(X,Y,−F)` with fixed `ε85=1/512`
  (`Css271=78643200·C0268+1` absorbing `1/ε²`), no `Dpar` threshold;
  remaining inputs: (Dbl), (Eta), η-fit, trigger, Prop-7.7 progression.
- **`hProp810_v3` discharger (modulo 3 interfaces)**
  (`Sub331Prop810V3.lean`, integrated, selected verify PASS):
  dropped-coordinate transfer proved; constants must enlarge
  (`Cp271 r T` with `log₂(1024rT)` term — slice loss sharp);
  `Reduced810Form270` + δ-decoupled inputs isolated; rank-1 form
  at original rank (truth open, cf. Sub329).
- **`(iii-W270)` proved at floor radii**
  (`Sub332Iiiw.lean`, integrated, selected verify PASS): fibre
  identity `span_weighted_eq271`, dilate bound, regular form with
  `u≤τ₀²/(10000|Γ|)`; `iiiW270_proved` with
  `c₀=τ₀²|B|/(4|G|)−τ₀²/(10000|Γ|)`. Exact `u=0` form false
  (numeric `S/R=0.9192`); positivity needs `R≤1250|Γ|`-type.
- **Rank-1 successor packaging proved**
  (`Sub333Rank1Succ.lean`, integrated, selected verify PASS):
  `hRank1Needed272` modulo normalized `(iii-W270)` at `c₀=1/64` +
  realization package `hRealize` (prime embedding, β-identification,
  Bohr→ℤ-box packaging). Interval-translate case unconditional;
  diagonal case unconditional (Sub329).
- **`(iii-V)` normalisation repaired: `c₀=τ₀²/2`**
  (`Sub334IiivFix.lean`, integrated, selected verify PASS):
  χ-coset fibre identity (`coset_weighted_eq272`),
  `iiiV270_proved_c0` with `(iii-β)` derived; `τ₀²≥1/32` gives
  the 1/64 form. Single-χ term alone correctly diagnosed useless.
- **Exponent accounting: `D^12` needs strong prime threshold**
  (`Sub335Exponent.lean`, integrated, selected verify PASS): weak
  `log T=O(r log r)` gives total loss `D^21` (sharp `D^19`, not
  `O(D^12)` — proved); strong `log T=O(log r)` gives `D^12`
  (`final_arith271_strong12`). Fixed record constants incompatible
  with unbounded `Cp271` — `d0`-dependent UBs required.
- **Capstone record `KmInputs270` compiles**
  (`Sub336Capstone.lean`, integrated, selected verify PASS):
  amended fields (strong prime threshold flag, rank-1 companion
  `hRank1High270` for `μ>1/2` open, `Reduced810Form270` interface,
  B3 specific-pairs). Patch list for Sub322 in `sub272_capstone.md`.
- **Effective prime supply: `log X₀(r)=O(r log r)` explicit**
  (`Sub337PrimeEff.lean`, integrated, selected verify PASS):
  Erdős central-binomial Chebyshev argument,
  `exists_primeSupply810_threshold_explicit272`,
  `log₂T271272 r ≤ 8000(r+2)log(r+2)` — weak `hTbound` form
  (total loss `D^21` per Sub335; strong `O(log r)` form false).
- **`hRank1Needed269` FALSE as stated**
  (`Sub327Rank1.lean`, integrated, selected verify PASS): dense
  hole-family `A=[1,4k+1]∖{centre}` (`μ→1`): many-branch fails
  (`mid/(μ|A|²)→1/2⁻`) and step branch impossible by density alone
  for `k>256` — `KmInputs269` empty until amended (weaken κ,
  density-regime split, or μ-dependent increment; diagonal regime
  `μ|A|≤2` proved in scratch).
- **`RelTransfer264` proved modulo `FibreConditionalMeanLemma265`**
  (`Sub300RelTransfer.lean`, integrated, selected verify PASS) at
  `c₀=1/64, c₁=1/32`: floor/regularity/closeness conjuncts proved;
  remaining lemma = active-χ extraction + fibre conditional-mean
  gain (the Sub264 §5 obstructions, exactly).
- **`hvmid` repaired by shrinking cube; Ex.7.3 sandwich proved**
  (`Sub301Ex73.lean`, integrated, selected verify PASS): paper
  constants formally violate `hvmid` (`not_hvmid_paper265`);
  `havg_of_niceness34_shrunk265` at `mᵢ'=⌊δNᵢ/12⌋` with discharged
  `hvmid`; `exists_regular_bohr_sandwich265` (same-`ρ'` sandwich +
  regularity). Caveat: sandwich ≠ exact `hB_eq` rewrite — exact
  equality + regularity simultaneously remains the issue.
- **`KMInput230` assembly complete modulo named inputs; literal form
  false** (`Sub302KmAssembly.lean`, integrated, selected verify PASS):
  `not_kmInput230265` (edge case `M=1,T={0,1}` refutes every `C`);
  corrected `KMInput230le265` (adds `T.card≤M`, true in Sub230's
  application) proved from record `KmInputs265` (N1 SuccMin, N2/B1
  Ss51 ∀-form, N3 RelTransfer ∃c₀c₁, N4 Ex73 exact, N5 hvmid-repair;
  bridges B2 Prop8.10, B3 stage3, B4 labelling) with explicit
  `Cexpl265 = C0total·531441/(log2)^11`.
- **Successive minima: weak product bound proved, exact is Minkowski II**
  (`Sub303SuccMin.lean`, integrated, selected verify PASS): lattice
  index `[ℤ^Γ:Λ]=N^(d-1)` exact under primitivity; Blichfeldt small
  vector; `exists_succMinData264weak265` with `∏λ≤2·N^(d-1+(d-1)/d)`
  (ratio `2·N^((d-1)/d)`, HNF counterexample for exact bound).
  Downstream corrected Prop 7.7 loses factor `2^d·N^{1/d}`-type —
  Davenport's Minkowski II proof is the remaining formalization.
- **Minkowski II draft (Henk counting) UNCOMPILED — error sites
  recorded**: scratch `C:\Temp\opencode\sub266_mink2.lean` (~1600
  lines, Henk finite counting proof, constant `2^(d-1)·det`).
  `lake env lean` errors (after main-agent partial fixes):
  187 (`hcoeγ` exact defeq), 362 (`hcomp` snoc motive),
  504 (`h1` exact), 978 (mod_cast type), 1023 (no goals),
  1044/1048/1058/1090/1127/1181/1321/1345/1361/1434/1503/1569/1587
  (rewrite/apply cascades from the three roots). Round-13 subagent
  owns the fix; do not integrate until EXIT 0.
- **Ex. 7.3 exact equality + regularity (conditional width)**
  (`Sub304Ex73Exact.lean`, integrated, selected verify PASS): slice
  iff (`bohrSet_gamma265_eq_doubledCube_iff266`), nonempty slice
  intersection for shrunk cube unconditional; regular point exists
  under explicit width hypothesis
  `∀ij, ((100r+1)/(100r−1))·sliceLoᵢ<sliceHiⱼ` (unconditional form
  false — endpoint-irregularity + Diophantine gaps).
- **`L2Sampling265` as stated in Sub299 is FALSE for small `C0`**
  (`Sub305L2Sampling.lean`, integrated, selected verify PASS):
  subgroup product counterexample forces `2C0≥1`
  (`not_l2Sampling265_product_counterexample266`). Corrected-budget
  spectrum sampling proved (`l2Sampling266_corrected_budget266`,
  `Dcorr` explicit) but does not fit Sub292 `D263` budget at KM
  scale — general-`p` Croot–Sisask sampling is the remaining form.
  (fibre equidistribution) from produced structure (Ruzsa covering,
  `Dd^{O(k)}` losses vs `K=8exp(363kf)`), targeting
  `WeightedFibreBound233` modulo `TraceAlt242`.
  Neither remaining input (`KMInput230` formalization via Sub241 scope
  or dense-terminal weak bound; weighted fibre bound) is discharged;
  no unconditional arbitrary-host claim is made.

## Sub569 chain — unconditional arbitrary-host 1/13 bound (integrated, full verify PASS)

- **Result** (`proofs/analytic/Erdos787Analytic/Sub569Step.lean`,
  `RootStep569.endpoint_unconditional569`, axioms
  `[propext, Classical.choice, Quot.sound]`): there is an absolute
  `c > 0` and `N0` such that for every `n ≥ N0`,
  `c·(log n)^{14/13}·(log log n)^{-22/13} ≤ g787 n` and the same bound
  for `g787Real n` — unconditionally, for arbitrary hosts, via eventual
  `Sub437Scaled435.Config` at `C = 10^110`, `k ≥ 9216`
  (`RootIter569.config_eventual569`, conditional interface discharged by
  `RootStep569.stepHyp569_of_one_step569` from `one_step569`, plus
  `RootNum569.log_alpha0_le`).
- **Modules** (all registered in `verify_all.py` `MATHLIB_LEAN_MODULES`,
  aggregator imports added; namespaces and Apache-2.0 Uyar attribution
  headers preserved verbatim, flat `import Xxx569` rewritten to
  `Erdos787Analytic.Sub569Xxx`, Smoke569 dropped from Num/Carrier/Iter
  chains in favour of direct imports): Sub569UyarLocal, Sub569UyarWindows,
  Sub569Relative, Sub569Cost, Sub569Transfer, Sub569Increment, Sub569Grid,
  Sub569Row, Sub569Trim, Sub569Terminal, Sub569Select, Sub569Orbit,
  Sub569Num, Sub569Carrier, Sub569Iter, Sub569Step.
- **Verification**: `lake build Erdos787Analytic.Sub569Step` EXIT 0;
  selected `python verify_all.py --lean-file
  analytic/Erdos787Analytic/Sub569Step.lean` PASS (axiom probes incl.
  `endpoint_unconditional569`); full `python verify_all.py` **ALL PUBLISH
  PACKAGE VERIFICATIONS PASSED (EXIT 0)**, all 16 Sub569 modules PASS.
  Scratch `Step569.lean` compile fixes (statement/constants unchanged):
  hanging `positivity`/`field_simp` sites replaced by term proofs and
  standalone field lemmas, `linarith only` sweep, explicit calc chains at
  the 9 remaining `nlinarith only` sites, and repair of scratch bugs
  (`haEub`, Grid `s` shadowing, `grid_finish (2 * k)` parens, gcongr
  rank-bound steps, `hcast_rad` coe transport) — full Step569 compile
  117s (was >80 min killed), zero sorry.
