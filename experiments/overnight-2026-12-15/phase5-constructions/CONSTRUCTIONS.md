# Phase 5 (overnight 2026-12-15): adversarial constructions vs capacity retention

- **ID / date / track:** `2026-12-15-overnight-phase5cap-01` / 2026-12-15 /
  adversarial-construction track (capacity). Work only in
  `experiments/overnight-2026-12-15/phase5-constructions/`.
- **Question.** Retention (R) (coordinator `../RETENTION-NOTES.md`, Phase 2
  `../phase2-capacity/CAPACITY.md`): for guarded midpoint chains
  $F_0,\dots$ with $N=|F_0|$, $\lambda=\log(2N)$, $A=C\lambda^3$,
  $n_i/4\le n_{i+1}\le n_i/2$, $a_i=\alpha(G(F_i,F_{i+1}))\le A$, one has
  $W(F_t)>N/(8A^2)$ at $t_R=\lceil4\log_2(2A)\rceil$, where
  $W(F)=1/\min_p E(p)$, $E(p)=\sum_s(p*p)(s)^2$ (ordered pairs, midpoint
  convention $x+x'\in2Y$; Phase 2 Correction C1). By Phase 2 W2
  ($W(X)\le4A^2|Y|$ for a cheap step $X\to Y$), (R) forbids a further cheap
  step from $F_t$, i.e. $T=O(\log A)=O(\log\log N)$.
  **This track tries to defeat (R) constructively:** genuine chains
  ($F_{i+1}\subseteq$ distinct-pair midpoints of $F_i$) with cheap steps and
  $W(F_t)\le N/(8A^2)$ at $t\approx t_R$, or proves the attempted mechanisms
  cannot.
- **Labels.** [Proved] = complete argument here or quoted verbatim from a
  sibling track that proves it; [Proved modulo quoted] = uses a named quoted
  lemma (RANDOM-THINNING §C max-representation bound, audit-verified AUD-06,
  or Phase 1 §5); [Numerical] = finite computation (exact-rational/convolution
  where stated (E)); [Heuristic] = float optimizer / scaling estimate.
  $\alpha_{lb}$ is always a **found** independent-set size: a rigorous
  *lower* bound on $\alpha$, never an upper bound. No Lean was run.

## Headline verdict

**Capacity retention is NOT defeated by any family constructed here.**
No family simultaneously (i) is a genuine chain to $t\approx t_R$,
(ii) has *proved* $\alpha_i\le A$ transitions, and (iii) has
$W(F_t)\le N/(8A^2)$. Precisely, the four achievements are distinguished:

1. **Refuting the capacity lemma / retention (R): NOT achieved.**
   For the Phase-1 hybrid (the only family here with proved cheap
   transitions, Phase 1 `REFUTATION.md` §5.D), retention *holds with huge
   slack* at every reachable step: $W(F_i)=\Theta(N)$ (Theorem in §2,
   [Proved modulo quoted] whp + [Numerical] exact brackets), while
   $N/(8A^2)=N/(8C^2\lambda^6)$. The coordinator's earlier estimate
   "$W(F_i)\approx1.5\times$ block length" is **false under the stated
   definition** (§2.1): it is refuted by an exhibited distribution
   (uniform on the backbone) and by Phase 2 §6 (backbone dominates; the
   minimiser spreads, blocks' collective mass $\to0$; $W/|F+F|\in[0.618,0.990]$
   across 39 calibration cases). Pure collapsing families (interval, AP)
   do have $W=\Theta(n_i)$, but their first transition is *proved* not
   cheap ($\alpha_1\ge n_0/3$ slab / residue counts, §3–§4), so they are
   not counterexamples to (R) as a statement about cheap chains.
2. **Beating $O(\log\log N)$ steps: NOT achieved.** Every mechanism caps
   at $O(\log\log N)$ with quantified constants (§7 Tension Theorem):
   Phase-1 parameters reach $h/t_R\to0.0131$; even under necessary-condition
   optimisation ($\rho=2$ shrink, backbone density as low as the proved
   floor $q\gtrsim c/A$) the cap is $T\le3\log_2\lambda+O(1)$,
   $T/t_R\to\le1/4$.
3. **Completing a cheap chain: NOT achieved** (no completed chain anywhere;
   terminal cost $a_{L-1}=|F_{L-1}|$ unpaid in all partial chains here).
4. **Improving $g(n)$: no claim.**

Mechanism summary (why the new backbone does not inherit low cost — in fact
why low cost is incompatible with cheapness): $W(F)$ is driven by
$|F+F|$ and flatness of representations (Phase 2 §4.2), *not* by the densest
block. $W$ collapses ($W(F_t)\ll N/A^2$) only if $|F_t+F_t|$ is small
(sufficient, §1) or a $\psi$-dual certificate forces all $E(q)$ large —
in practice $F_t$ must be interval/AP-like (small sumset). But a
small-sumset target from a spread source creates a large independent set
(slab/gap/residue/transversal lemmas, §3–§6), and a spread (backbone)
source/target keeps $|F+F|=\Theta(N)$ hence $W=\Theta(N)$. The hybrid keeps
cheapness precisely by keeping the spread backbone, and the backbone is
exactly what keeps $W$ large. Quantified tension in §7.

**$D$-regime classification (Phase 4 `FOURIER.md` §5).** $D(p)=\sum p^2/E(p)$;
$D^*$ = value at a minimiser. Phase 4's low-$D$ retention theorem is
*conditional* (W-package + quoted general-measure Chang bound, flagged
unverified there) and requires $D^*\le D_0$ absolute. Our families:
interval/AP $D_{unif}=1.5$, $D_{cand}\approx3.4$ (low-$D$ regime, but chain
invalid: $\alpha$ fails at step 0); hybrid $D_{cand}\approx22$–$25$ at toy
scale, literal-regime $D\approx\frac32\sqrt\lambda\to\infty$
(Phase 2 §6.2; intermediate regime — Phase 4's low-$D$ theorem does **not**
apply, retention for hybrid holds instead by the trivial sumset/backbone
bound); random thinning $D_{unif}\approx1/p_i$ growing geometrically,
reaching only $D=O(A)$ at the $\alpha$-cap (§5) — it never reaches Phase 4's
named gap centre $D^*\approx A^3$, $R_t\approx n_t/A^3$, because for random
sources $D\approx1/p$ and $\alpha\ge c/p$ (RANDOM-THINNING §C [proved])
force $D=O(A)$ whenever $\alpha\le A$. **No tested family reaches the
intermediate-$D^*$ gap regime with cheap steps.** Finite instances have
$\lambda\approx9$–$11$, so $A^3$ etc. are not literally meaningful; regime
statements are by scaling formulas (§8 table).

---

## 1. $W$ toolbox (what is rigorous, and how $W$ was computed)

Definitions/conventions follow Phase 2 §0 (ordered pairs; $Y$ is the midpoint
target, edges iff $x+x'\in2Y$). Quoted proved results (Phase 2 `CAPACITY.md`):
**W1** ($\sum p^2+\sum_{y\in Y}(p*p)(2y)\ge1/A$, constant exactly $1/A$),
**W2** ($W(X)\le A^2(1+\sqrt{|Y|})^2\le4A^2|Y|$ if $Y\ne\varnothing$; and
$|X|\le W(X)\le|X+X|$), **W3** ($\psi=(p*p*\tilde p)/E(p^*)$ at a minimiser:
$\psi\ge1$ on $F$, $=1$ on $\mathrm{supp}\,p^*$, $\sum_{ambient}\psi=W(F)$ —
Correction C2: the sum is ambient, $\sum_F\psi$ can be $\ll W$), and the
**dual sufficiency** (Phase 2 §3.3): if $c=\min_F\psi_p>0$ for any candidate
$p$, then $E(q)\ge c^4E(p)$ for all $q$, i.e. $W(F)\le c^{-4}/E(p)$.

Used here [Proved, elementary]:
- **Bracket.** For any exhibited $p$: $W(F)\ge1/E(p)$ (lower bound).
  By Cauchy–Schwarz on $\mathrm{supp}(p*p)\subseteq F+F$: $W(F)\le|F+F|$
  (upper bound; this is W2's last clause). A sufficient condition to defeat
  (R) is therefore $|F_t+F_t|\le N/(8A^2)$ [proved].
- **Monotonicity.** $F'\subseteq F\Rightarrow W(F')\le W(F)$ (simplex
  inclusion; Phase 2 §2.3). Hence a spread subset (backbone) lower-bounds
  $W$ of the whole layer regardless of blocks.
- **Uniform $p$.** $E(p_u)=\sum_s r(s)^2/n^4$ ($r$ ordered pair counts),
  so $W(F)\ge n^4/\sum r^2$ [proved]. For an interval/AP of $\ell$ points:
  $r$ is $1,2,\dots,\ell,\dots,1$, $\sum r^2=(2\ell^3+\ell)/3$ (exact,
  self-tested), so $1.5\ell(1-o(1))\le W\le2\ell-1$: $W=\Theta(\ell)$
  [proved]. Dilation invariance: AP step does not change $W$.
- **$\psi$-dual (float).** $\psi_p(x)=\nabla E(p)_x/(4E(p))$ on $F$
  ($\nabla E=4(p*p*\tilde p)$). Our float candidates give
  $c=\min_F\psi_p$ and bracket $[1/E(p),\,\min(|F+F|,\,c^{-4}/E(p))]$.
  Labelled [Heuristic/float]: Phase 2 certifies brackets to $<1\%$ with
  exact-rational rounding; we did not repeat the rounding step, so our
  $\psi$ brackets are float estimates (ratios $1.003$–$1.045$ on the
  instances of §2; the *lower* end $1/E(p)$ and the $|F+F|$ end are exact
  convolution counts).

Computation (`scripts/capacity_core.py`, `scripts/run_experiments.py`,
`scripts/psi_check.py`): $E(p)$, $|F+F|$, pools by FFT convolution
(rounded, asserted against brute force in `scripts/self_test.py`);
$\min E$ by multi-start projected gradient + multiplicative weights on the
simplex (best $E$ found = upper bound on $\min E$ = lower bound on $W$;
KKT residual reported). $\alpha_{lb}$ by greedy maximal independent sets
(random orders + targeted windows/residues/gaps; best found set re-verified
independent by convolution) — lower bound only. Exact $\alpha$ on small
instances by OR-Tools CP-SAT (status reported verbatim). All chains here
use the **integer midpoint pool** (a subset of the full distinct-pair pool),
so genuineness in the full model is preserved; $\alpha$ upper-bound quotes
from Phase 1 are for this integer family as formulated there.

**Finite-instance caveat [Checked computation].** At every feasible $N$
($\lambda\approx10$–$12$, $A=C\lambda^3\gtrsim10^3$ for $C\ge1$),
$N/(8A^2)<1\le W(F)$: the literal threshold cannot be defeated at finite
size. Finite runs therefore test *scaling* ($W_i/N$ constant vs decaying
like $\rho^{-i}$) and prefactors; literal crossing times are computed from
formulas in §8. Any claim below of the form "$W$ collapses" means
$W_i=\Theta(n_i)$ in the finite data / formulas, i.e. crossing at
$t_{cross}$ in §8 — it is labelled as such and never as a finite defeat of (R).

---

## 2. Family HYB — Phase-1 hybrid (two shrinking blocks + shared Bernoulli backbone)

**Construction (Phase 1 literal form, `REFUTATION.md` §1).**
$N$ large, $\lambda=\log(2N)$, $q=\lambda^{-1/2}$, $B=\lceil10\lambda^2\rceil$,
$h=\lfloor\log\lambda/(4\log3)\rfloor$ ($3^h\le\lambda^{1/4}$),
$I_i=[1+iB,N-iB]$, one shared backbone $R$ (each label in $R$ independently
with probability $q$), blocks $J_i^k$ ($k=1,2$) concentric intervals of
length $\ell_i=\lfloor N/(2\cdot3^i)\rfloor$ at centres $N/4,3N/4$,
$F_0=[N]$, $F_i=(J_i^1\cup J_i^2)\cup(R\cap I_i)$, $1\le i\le h$.

**Transition verification.** [Proved, Phase 1 §5.A–D, quoted]
ratios $n_{i+1}/n_i\in[1/4,1/2]$ (backbone fraction $\le2q3^{i+1}\le2\lambda^{-1/4}$);
every $F_{i+1}$ point is a distinct-pair midpoint of $F_i$ whp
(blocks: $\ge B$ deterministic disjoint pairs by concentric nesting;
backbone: failure $\le e^{-Bq^2}\le(2N)^{-10}$ per label, union bound);
$\alpha_i\le C_\ast\lambda^3$, $C_\ast=1400$, whp simultaneously
(Phase 1 §5.D: hit probability is the backbone density $q$, **not** the
average density $p_{i+1}$ — using $p_{i+1}$ would be a genuine flaw;
$t=\lceil12\lambda/q\rceil$, $\alpha_i\le2B+8t^2$; §8 variant
$q'=\lambda^{-1/4}$ gives $\alpha_i=o(\lambda^3)$, any fixed $C>0$).
This refutes Lemma M as formulated (Phase 1) but, by Phase 1 §7 itself,
does **not** touch AUD-08: $h=\Theta(\log\log N)$ only, no completed chain.

**$W$ trajectory — retention holds trivially; coordinator estimate refuted.**

*Theorem (hybrid retention, this track).* [Proved modulo quoted §C-type
moment bound] In the literal regime, whp for all $i\le h$,
$W(F_i)\ge W(R\cap I_i)\gtrsim \tfrac32 N(1-o(1))$, in particular
$W(F_i)\gg N/(8A^2)$ with slack $\gtrsim\lambda^{5}$ (using $A=C\lambda^3$).

*Proof.* Monotonicity (backbone $\subseteq F_i$) reduces to $R\cap I_i$,
Bernoulli($q$) on $\asymp N$ points, $q=\lambda^{-1/2}$, $Nq^2=N/\lambda\to\infty$.
Uniform $p$ on the backbone: $\mathbb E\,E(p_u)=\frac{2}{3N}+O(\frac1{q^2N^2})$
(Phase 2 §6.2 computation: $\sum_s(\mathbb E r_s)^2\approx\frac23q^4N^3$
divided by $(qN)^4$, plus variance contribution $O(q^2N^2)/(qN)^4$);
per-label Chernoff for $\mu_s\gg\log N$ + union bound gives the whp bound
with an extra $O(\log\lambda)$-type loss at worst, still $\gg N/A^2$.
Blocks-only capacity is $\Theta(\ell_i)=\Theta(N3^{-i})$ (two intervals,
Phase 2 §4.2(4): $W\approx2.67\,W([\ell])$ for two equal separated blocks)
and is irrelevant: $W$ is monotone, the backbone alone forces
$W(F_i)=\Theta(N)$. ∎ (The whp refinement step is the standard one also
used in RANDOM-THINNING §B–C; Phase 2 §6.2 labels the same estimate.)

This already contradicts "$W(F_i)\approx1.5\ell_i$": that estimate picks
$p$ concentrated on one block, which *raises* $E$ locally but is nowhere
near the minimiser — $\min_p E$ spreads mass to flatten
$p*p$ over $\Theta(N)$ sums. Phase 2 §6 (numerical, bracket-certified
values): equal blocks split mass $50/50$; hybrid literal scan ($N=8192$):
backbone-only $1/E=11240$ vs blocks-only $592$, best mixture $\beta^*=0.90$
on backbone, $W\approx1.38N$; $\sum_F\psi/W\to0$ (Correction C2).

*Finite instances [Numerical, exact brackets + float $\psi$].*
Toy scaling of the Phase-1 design ($N=20000$, $q=0.08$ shared, $B=400$,
seed `20261215`; definitional layers $F_i$, realized chain
$F_{i+1}^{real}=F_{i+1}\cap\mathrm{pool}(F_i^{real})$):

| $i$ | $n_i$ | $\ell_i$ | $1.5\ell_i$ (coord. est.) | $W_{lb,unif}$ | $W_{lb,backbone}$ | $W$ $\psi$-bracket (float) | $D_{cand}$ |
|---|---|---|---|---|---|---|---|
| 0 | 20000 | — | — | 30000 | — | — | 3.41 |
| 1 | 7693 | 3333 | 5000 | 18851 | 28413 | [32350, 32446] | 22.68 |
| 2 | 3537 | 1111 | 1667 | 16769 | 27079 | [30641, 30645] | 24.97 |
| 3 | 2087 | 370 | 556 | 21552 | 25835 | — | — |

($W_{lb,backbone}$: uniform on $R\cap I_i$, incl. overlap with blocks,
$n_{bb}=1552,1480,1413$; $D_{unif,backbone}\approx18.3\approx\frac{3}{2q}$,
matching the literal formula $D\approx\frac32 q^{-1}=\frac32\sqrt\lambda$;
backbone-only-points uniform (excl. blocks) gives $W_{lb}=25494$ ($F_1$),
$26902$ ($F_2$), `results/psi_brackets.json`.)
Realization: uncovered points $0,1,1$ at steps $0,1,2$ (realized chain
genuine after trimming $\le1$ point); ratios $0.385,0.460,0.590$ — step 2
ratio $>1/2$ **fails** at toy scale because $q3^3=2.16$ is not small
(backbone dominates past crossover $3^i\approx1/q$; in the literal regime
this is exactly why $h$ stops at $3^h\le\lambda^{1/4}\ll q^{-1}$).
$\alpha_{lb}$ (lower bounds only): $410$ (exact gap, step 0), $114$, $106$.
No $\alpha$ upper bound is claimed for the toy instance ($\lambda\approx10.6$
makes $1400\lambda^3$ vacuous); the proved upper bound is the literal-regime
Phase 1 statement quoted above.

**Verdict vs retention.** Retention holds (slack $\sim\lambda^{23/4}$ even
by the trivial $|F_h|\approx N\lambda^{-1/4}$ bound, Phase 2 §6.3;
$\sim N$ vs $N/\lambda^6$ by the backbone argument). $h/t_R\to
\frac{1/(4\ln3)}{12/\ln2}=\frac{\ln2}{48\ln3}\approx0.0131$ [Checked
computation, §8]. Extending HYB toward $t_R$ is the subject of §7:
the backbone density floor and the halving ratios cap this mechanism at
$T\le3\log_2\lambda+O(1)$ ($T/t_R\to\le1/4$) under proved necessary
conditions, and at Phase-1's sufficient conditions $T=h$.
$D$-regime: intermediate ($D_{cand}$ finite-instance $\approx23$–$25$,
literal $\frac32\sqrt\lambda\to\infty$): neither Phase 4 low-$D$ theorem
nor a retention failure — retention here is trivial via $|F+F|$.

## 3. Family INT — pure central-interval chain (collapsing $W$, proved-expensive steps)

**Construction.** $F_0=[N]$, $F_{i+1}=$ central interval of
$\mathrm{Mid}_{int}(F_i)$ of size $n_i/3$ (genuine by construction;
finite $N=6000$ run below).

**$W$:** $W=\Theta(n_i)$ with exact bracket
$W_{lb,unif}= \frac{3\ell^4}{2\ell^3+\ell}\approx1.5\ell$,
$W\le2\ell-1$ [Proved, §1]; finite: $W_{lb,unif}=9000,3000,1000.5,333,\dots$
($=1.5n_i$), $D_{unif}=1.5$, $D_{cand}\approx3.4$ (low-$D$). So $W_i/N$
decays like $3^{-i}$ and would cross $N/(8A^2)$ at
$t_{cross}=\log(8A^2)/\log3$ (§8) — *if* the steps were cheap.

**$\alpha$ upper bound: none; proved lower bound (failure).**
Gap/slab lemma [Proved]: if interval $J$ contains no point of $Y$ then
$X\cap J$ is independent in $G(X,Y)$ (pair midpoints stay in $J$).
For $Y$ a central interval, the slabs below $\min Y$ and above $\max Y$
are independent, of sizes $\approx(N-m)/2$ each. Finite: slab lower
bounds $2000,667,223,74,25,9$ at steps $0$–$5$ ($\alpha_{lb}$ found,
exact by the lemma); exact $\alpha$ at $N=320$ (interval target)
$=108$ optimal (CP-SAT), cf. construction STATUS §4.1 ($168$ at $N=500$).
Hence $\alpha_i\ge n_i/3(1-o(1))\gg A$ for all $n_i\gg A$: **the chain is
not cheap from step 0.** This is CON-01 (popular-top/slab) restated in
capacity language: $W$ collapse $\Leftarrow$ concentration
$\Rightarrow$ slab $\alpha$ failure from a spread source.

**Verdict.** $W$ collapses but (R) is a statement about *cheap* chains:
no refutation. $D$-regime: low-$D$ ($D_{unif}=3/2$), so Phase 4's conditional
low-$D$ theorem would apply *if* a cheap chain through such layers existed
— it does not, by the slab bound, for $n_i\gg A$.

## 4. Families APSTEP and BLOCKAP — small-sumset targets (collapsing $W$, proved-expensive steps)

### 4.1 APSTEP: nested arithmetic progressions with growing step

**Construction.** $F_0=[N]$; $F_{i+1}$ a random subset of
$\{z\in\mathrm{pool}:\ z\equiv0\pmod{D_{i+1}}\}$, $D_{i+1}=3^{i+1}$
($3,9,27$ in the finite run $N=6000$; $\le1$ off-AP fill point per layer,
recorded — see artifact note below).

**$W$:** by dilation invariance a pure AP of $\ell$ points has the interval
bracket $W=\Theta(\ell)$ [Proved, §1]. Finite (with 1 fill point/layer):
$W_{lb,unif}=3004,1005,338$ at $n=2000,667,222$ ($D_{unif}\approx1.50$);
$|F+F|=5997,1998,663$ (the single off-AP point adds $\approx n$ cross sums —
capacity is sensitive to one sparse point, cf. Phase 2 §4.2(4): one isolated
point gets $14\%$ of minimiser mass and raises $W$ by $39\%$; here
$D_{cand}=15.3,10.7$ instead of the pure-AP $\approx3.4$). Pure AP (no fill)
would have $|F+F|\approx2\ell$, $W_{lb,unif}\approx1.5\ell$ exactly.

**$\alpha$:** Residue lemma [Proved]: $D$ odd, no $Y$-point $\equiv r\pmod D$
$\Rightarrow$ $X_r=\{x\in X:x\equiv r\}$ independent in $G(X,Y)$
(integral midpoints $\equiv r\pmod D$ since $2$ invertible mod $D$;
half-integral midpoints $\notin Y\subseteq\mathbb Z$).
Finite, verified by direct distinct-pair-sum check in code:
largest non-main residue class of $F_i$ mod $D_{i+1}$ has sizes
$2000,667,222$ at steps $0,1,2$ — all independent, so
$\alpha_i\ge2000,667,222$ [proved lower bounds; $\alpha_{lb}$ search agrees].
Exact $\alpha$ at $N=320$, $Y=$ AP-step-3 target: $109$ optimal (CP-SAT;
residue class size $107$).
General obstruction: if $F_{i+1}\subseteq a+D\mathbb Z$ ($D$ odd) and
$F_i$ is spread over residue classes mod $D$ (each class $\gg A$), then
$\alpha_i\ge$ (second-largest class size) $\gg A$. Escaping requires
$F_i$ already concentrated in one class mod $D$ — inductively, concentration
mod $D$ at layer $i$ with $n_i$ points in $[N]$ forces $D\le N/n_i$ (size),
while classes $r\ne a$ of $F_{i-1}$ force the previous step's concentration,
back to $F_0=[N]$ where class sizes $\approx N/D\le A$ needs $D\ge N/A$
but $n_1\ge N/4$ needs $D\le4$: contradiction for $A<N/4$ at step 0
[Proved for $F_0=[N]$; the inductive invariant is the scoped statement].

**Verdict.** $W$ collapses like INT, steps proved expensive. $D$-regime:
low-$D$ for pure AP (dilation of interval); fill-point artifact raises
$D_{cand}$ — a warning that $D_{cand}$ is not $D^*$.

### 4.2 BLOCKAP: periodic block pattern (mod 48, width 16)

**Construction.** $F_{i+1}=\{z\in\mathrm{pool}(F_i):z\bmod48<16\}$ trimmed/
filled to $n_i/3$ (finite fill $1,0,0$ — pattern is pool-realised).
This is CON-03/CON-04 territory (whole blocks / periodic), tested here
only as a capacity candidate, not as a new $\alpha$ idea.

**$W$:** finite $W_{lb,unif}=4496,4404,3688$ at $n=2000,667,222$
($W_{lb}/|F+F|=0.48,0.59,0.64$ — bracket ratio $>2$ from uniform alone;
optimizer $W_{lb,best}/|F+F|=0.68,0.74$); $D_{unif}=2.25,6.60,16.61$ growing,
$D_{cand}=16.4,13.6$ (intermediate). $W$ stays $\Theta(N)$-scale in this
finite range (pattern spread over $[N]$ $\Rightarrow$ $|F+F|$ large),
unlike APSTEP.

**$\alpha$:** $\alpha_{lb}=812$ at step 0 (found set, verified) —
periodic/block selection fails cheapness immediately (CON-03 gap
mechanism: large gaps with no $Y$ points give independent gap sets;
here a half-window set of size $812$ was found). Later steps
($\alpha_{lb}=47,83$) are moot: the chain already failed at step 0,
and $\alpha_{lb}$ is a lower bound in any case. No $\alpha$ upper bound
claimed or available.

**Verdict.** Neither cheap nor $W$-collapsing. $D$-regime: intermediate.

## 5. Family RAND — uniform thinning control (retention holds; $\alpha$ caps steps)

**Construction.** $F_0=[N]$, $F_{i+1}$ uniform fixed-size subset of
$\mathrm{pool}(F_i)$, $|F_{i+1}|=n_i/3$ (finite analogue of
RANDOM-THINNING §B; $N=6000$).

**Transition verification.** [Proved modulo quoted] RANDOM-THINNING §B
(Bernoulli form, audit-verified AUD-06): whp ratios in $(1/4,1/2)$,
realisation, and $\alpha_i=O(\lambda^3)$ for $i<h_B$,
$h_B=\lfloor\log\lambda/(2\log3)\rfloor$ ($p_i\ge\lambda^{-1/2}$).
§C [proved]: for independent thinning continued to
$p\in[1/(3\lambda^4),\lambda^{-4}]$, *every* halving target has
$\alpha\ge c/p\ge c\lambda^4$ — the mechanism stops.

**$W$:** finite $W_{lb,unif}=9006,8856,6847$ at $n=2000,667,222$
($\Theta(N)$, bracket ratio $W_{lb}/|F+F|\approx0.73$–$0.76$);
$D_{unif}=4.50,13.28,30.84$ ($\approx1/p_i$ scaling, §5 Phase-4 heuristic),
$D_{cand}=8.7,18.2,32.8$ (intermediate, growing). $\alpha_{lb}=36,75,115,87,33$
steps 0–4 (climbing, then saturating as $n$ becomes tiny).

**Verdict.** Retention holds while steps are (provably, in the Bernoulli
asymptotic form) cheap; steps stop being cheap at $p\sim\lambda^{-3}$
(necessary, §C) — i.e. $i\lesssim3\log_3\lambda$, $D\approx1/p\lesssim A/c$
there. RAND never enters Phase 4's gap centre ($D^*\approx A^3$):
for random sources $D\approx\alpha$ up to constants, so $\alpha\le A$
forces $D=O(A)$. $D$-regime: low $\to$ intermediate, capped at $O(A)$.

## 6. Families GREEDY and 2D — capacity-descent search and rotating strips

### 6.1 GREEDY: choose the layer minimising $W$ among $\alpha_{lb}$-acceptable candidates

**Construction.** $N=900$, steps of size $n/3$ from the integer pool.
Candidates per step: uniform, interval, AP-step-3, hybrid-blocks,
many-blocks ($\ell=6,18$), periodic-48. *Acceptable* := $\alpha_{lb}\le
\max(1.3\,\alpha_{lb}(\text{uniform}),\alpha_{lb}(\text{uniform})+5)$
(**proxy only — this does not prove $\alpha\le A$ for any candidate**);
among acceptable, choose minimum $W_{ub}=|Y+Y|$ (rigorous upper bound on
$W(Y)$), tie-break minimum optimizer $W_{lb,best}$ (heuristic).
Trajectories: always-uniform vs greedy-choice [Numerical].

Step 0 ($n_X=900$, $\alpha_{lb}$ uniform $=26$): eligible
$\{$uniform ($W$ bracket $[1518,1782]$), hybrid ($[1433,1708]$)$\}$;
interval/AP/periodic/many-blocks have $\alpha_{lb}=90$–$301$ (excluded).
Greedy picks hybrid ($W_{ub}$ $1708$ vs $1782$, $-4\%$); brackets overlap
$[1518,1708]$, so **even the finite $W$-ordering is not certified**.
Step 1: same pattern, hybrid $W_{ub}$ $-7\%$, brackets overlap.
Step 2 ($n_X=100$): all $\alpha_{lb}\in[35,50]$ ($\alpha_{lb}/n\approx0.4$:
no candidate is cheap in any asymptotic sense; eligibility is vacuous);
AP-step-3 bracket $[233,290]$ vs uniform $[401,460]$ *disjoint* — a
certified finite $W$ reduction, in a regime where every transition has
$\alpha$ comparable to $n$.

**Verdict.** Greedy capacity descent buys $\le7\%$ in $W_{ub}$ where
$\alpha_{lb}$ is even remotely controlled, with uncertified ordering;
the large $W$ reductions (interval/AP targets, $W_{ub}$ $599$/$897$ at
step 0) are exactly the candidates with proved-large $\alpha$
(slab/residue, $\alpha_{lb}=300,301$). $D_{unif}$ of chosen layers is
mildly below uniform ($3.85$ vs $4.56$; $7.35$ vs $10.39$) — intermediate
regime at toy scale. No proved cheap step is produced by this search;
this is the §4.6 solver-greedy lesson (CON-07) in capacity form:
minimising $W$ subject to an $\alpha_{lb}$ proxy inherits the proxy's
blind spots (true $\alpha$ is larger; construction STATUS calibration:
heuristics underestimate $\alpha$ by $\sim15$–$35\%$).

### 6.2 2D: strips, slab-unions, rotation (carry-free embedding $\mathbb Z^2\to\mathbb Z$)

**Construction.** $F_0=[48]\times[48]$ ($n_0=2304$) embedded by
$(a,b)\mapsto a+Mb$ ($M$ large; sums correspond to $\mathbb Z^2$ sums).
One-step candidates $F_1$ ($n_1=768$, from the exact integer-midpoint pool
in $\mathbb Z^2$): product-random, horizontal strip (16 rows),
vertical strip (rotation), slab-union ($9$ rows $\cup$ $9$ columns),
interval-$x$ slab. Plus one further random step from slab-union.

| candidate | $\alpha_{lb}$ | $W_{lb,unif}$ | $|F+F|$ | $D_{unif}$ |
|---|---|---|---|---|
| product-random | 55 | 5036 | 8763 | 6.56 |
| strip rows | 366 | 3958 | 6650 | 5.15 |
| strip cols (rotated) | 393 | 4352 | 7505 | 5.67 |
| slab-union | 193 | 4108 | 7849 | 5.35 |
| interval-$x$ slab | 723 | 1724 | 2945 | 2.25 |

($\alpha_{lb}$ sets verified independent by brute force except
interval-$x$, where the found set ($723$ points) exceeds the brute-force
cap — greedy construction guarantees independence; labelled accordingly.
Slab-union step 2: $\alpha_{lb}=93$, $W_{lb,unif}=3928$ at $n=256$.)

**Obstructions [Proved].** Slice lemma (construction STATUS §4.8):
product target $Y=Y_j\times\prod_{k\ne j}S_k$ with $s_0\in S_j\setminus Y_j$
$\Rightarrow$ the $s_0$-slice is independent, size $n/K_j$; rotating to a
thin coordinate is therefore expensive. For strip targets the found
$\alpha_{lb}$ ($366$–$393$, $\approx6$–$7\times$ product-random) is far
above the slice bound ($48$): random greedy finds much larger independent
sets (pairs whose midpoint-row avoids the 16 chosen rows are abundant).
Slab-union (the untested follow-up in construction STATUS §8) improves
on a pure strip ($193$ vs $366$) but is still $3.5\times$ product-random:
independent sets $A\times B$ with $A,B$ avoiding the slab coordinates
survive (pair midpoints need *both* coordinates to miss the slab).
Rotation rows$\leftrightarrow$cols is symmetric ($\alpha_{lb}$ $366$ vs
$393$): no gain. $W$ of row/column strips with *random* rows is still
$\Theta(N_0)$ ($D_{unif}\approx5$–$6$): the strip is spread in one
coordinate, so $|F+F|$ stays large (Phase 4 §6: $\mathbb Z_{61}^2$ strips
show the same mechanism in the group model — coordinate-box $\psi$
constancy fails, no $F_t$-level retention failure; those stress tests are
Phase 4's, not repeated here).

**Verdict.** Rotating strips / slab-unions do not defeat retention:
either $\alpha$ fails (all strip variants, $\alpha_{lb}$ rigorous lower
bounds $6$–$13\times$ product-random) or $W$ stays $\Theta(N_0)$
(product-random, slab-union). $D$-regime: intermediate ($5$–$7$ toy),
interval-$x$ low-$D$ ($2.25$) with catastrophic $\alpha_{lb}=723$.

## 7. Tension theorems (proved obstructions for the tested mechanisms)

### T1. Backbone-density floor (hybrid mechanism cannot reach $t_R$)

**Setup.** Chain in $[N]$ with $F_i\supseteq R_i$, $R_i$ a Bernoulli($q_i$)
spread component (independent coordinates), $Nq_i^2\gg\log N$ so that whp
$\max_s r_{R_i}(s)\le2Nq_i^2$ (ordered counts; RANDOM-THINNING §C
domination+Chernoff+union bound, audit-verified) and $|R_i|\ge q_iN/2$
(Chernoff). $\alpha_i\le A$, $n_{i+1}\le n_i/2$.

**(a) Global component bound.** $\alpha(F_i,F_{i+1})\ge\alpha(R_i,F_{i+1})
\ge|R_i|/(1+\bar d)$ (induced subgraph + Turán/greedy
$\alpha\ge n/(\bar d+1)$), with
$\bar d\le 2|F_{i+1}|\max_s r(s)/|R_i|\le4q_in_i$. Hence whp
$$A\ \ge\ \frac{q_iN/2}{1+4q_in_i}. \tag{$\star$}$$
If $q_in_i\ge1/4$ then $A\ge N/(16n_i)$, so $n_i\ge N/(16A)$; with halving
$n_i\le N2^{-i}$: $i\le4+\log_2A=3\log_2\lambda+O(1)$. [Proved modulo quoted]

**(b) Local gap bound (density floor for the next layer).**
Let $J\subseteq[N]$ be an interval of length $L$ containing no deterministic
blocks of $F_{i+1}$ (hybrid: middle gap, $L\approx N/3$ for all $i\ge1$),
so $F_{i+1}\cap J$ is backbone-only, density $q_{i+1}$. The same argument
on $R_i\cap J$ (max-representation $\le2Lq_i^2$ by §C restricted to $J$,
$|R_i\cap J|\ge q_iL/2$, $|F_{i+1}\cap J|\le2q_{i+1}L$ whp) gives
$A\ge\frac{q_iL/2}{1+16q_iq_{i+1}L}$, hence
$q_{i+1}\ge\frac1{32A}-\frac1{16q_iL}$.
If $q_iL\ge64A$ (true in the hybrid regime for large $N$:
$q_iL\gtrsim N/(33A)\gg A$), then $q_{i+1}\ge1/(33A)$ (constants generous,
not optimised). [Proved modulo quoted]

**(c) Step cap.** Combining (b) at every layer with
$n_i\ge|R_i|\ge q_iN/2\ge N/(66A)$ and halving $n_i\le N2^{-i}$:
$2^i\le66A$, i.e.
$$T\ \le\ \log_2(66A)\ =\ 3\log_2\lambda+O(1),\qquad T/t_R\to\le1/4.$$
Phase-1's *sufficient* conditions are stricter ($q=\lambda^{-1/2}$ for the
$\alpha\le2B+8t^2$ proof, backbone fraction $q3^i\to0$): $h/t_R\to0.0131$.
The gap between necessity ($q\gtrsim\lambda^{-3}$) and sufficiency
($q\gtrsim\lambda^{-1/2}$ in all known hitting proofs) is open ground,
but even the necessary-condition cap is $4\times$ short of $t_R$ in the
leading coefficient, and at $q\sim\lambda^{-3}$ one has
$D_{backbone}\approx\frac{3}{2q}\approx\lambda^3=O(A)$ — still far from
Phase 4's gap centre $D^*\approx A^3$. [Heuristic: at $q'\sim\lambda^{-3}$
the true $\alpha$ for backbone-to-backbone pairs is $\approx
\frac{2}{q'}\log(qq'N)$ (random-graph independence heuristic), exceeding
$A=C\lambda^3$ by a logarithmic factor for fixed $C$; not proved here.]

### T2. Span-collapse trim bound (random-in-interval mechanism)

[Proved modulo quoted §C] If $F_i$ is a density-$p_i$ random subset of an
interval of length $L_i$ and $F_{i+1}\subseteq$ a subinterval, the points of
$F_i$ left of $\min F_{i+1}$ (resp. right of $\max$) form an independent set
(gap lemma), so their count is $\le A$; by Chernoff the trim on each side
is $\le2A/p_i$ whp. §C gives $\alpha_i\ge c/p_i$ for random sources, so
$p_i\ge c/A$ and trim $=O(A^2)$ per step, $O(A^2\log A)$ over $t_R$ steps
$\ll N$. Span (hence the $|F+F|\le2\cdot\mathrm{span}$ route to small $W$)
cannot collapse to $N/(16A^2)$ within $t_R$ steps for this mechanism.
(Note: small $W$ does not require small span — APSTEP §4.1 collapses $W$
at full span — but that route is killed by residues.)

### T3. Periodic mesoscopic blocks: transversal obstruction

[Proved for the stated design] $F_i$ = blocks of length $\ell$ with period
$P$ (spacing $S$), $F_{i+1}$ = central intervals inside alternate blocks.
$U=\{$right-edge point of each odd block$\}$ is independent: odd–odd pair
midpoints land at the same offset in even blocks, outside the central
$F_{i+1}$ intervals. Hence $\alpha_i\ge k/2$ ($k$ = number of blocks).
Cheapness needs $k\le2A$, i.e. $n_i=k\ell\le2A\ell$: with $\ell\approx A$
(mesoscopic), $n_i=O(A^2)$ before the step is even attempted — the chain
cannot *pass through* $n_i\gg A^2$ periodically. For random-position blocks
the matching obstruction would be a max-representation bound
($\alpha_i\gtrsim n_i/(\ell_i+n_ip_i)$ by Turán in §7(a) form);
the concentration step for random block positions is **sketched, not
fully proved here** — mesoscopic-random is therefore an obstruction
sketch, not a theorem. The hybrid evades T3 only by adding the backbone,
which T1 then caps and §2 shows keeps $W=\Theta(N)$.

**Remark (Sidon backbones go the wrong way) [Proved via Phase 2 §3.4].**
A strong Sidon set $S$ has $W(S)=|S|^3/(2|S|-1)\approx|S|^2/2$: Sidon-like
thinning *maximises* $W/|S|$, it does not collapse it. Low $W$ requires
*small* $|F+F|$ (high additive energy), the opposite of Sidon. Any
"structured low-capacity backbone" must be AP/block-like, i.e. subject to
T2/T3/slab/residue obstructions above.

## 8. Analytic gap table ($h$ vs $t_R$, crossing times)

[Checked computation] (`scripts/run_experiments.py analytic`,
`results/results.json: analytic_table`; $C=1$, natural $\lambda$;
$t_R=\lceil4\log_2(2A)\rceil$, $A=\lambda^3$;
$h_B=\lfloor\log\lambda/(2\log3)\rfloor$ RANDOM §B;
$h_{P1}=\lfloor\log\lambda/(4\log3)\rfloor$ Phase 1;
$h_C=\lfloor3\log\lambda/\log3\rfloor$ §C-necessary $p\gtrsim\lambda^{-3}$;
$t_{cross}=\log(8A^2)/\log3$.)

| $\lambda$ | $t_R$ | $h_B$ | $h_{P1}$ | $h_C$ | $h_{P1}/t_R$ | $3\log_2\lambda/t_R$ | $t_{cross}$ |
|---|---|---|---|---|---|---|---|
| 12 | 48 | 1 | 0 | 6 | 0.000 | 0.224 | 15.5 |
| 200 | 96 | 2 | 1 | 14 | 0.010 | 0.239 | 30.8 |
| $10^4$ | 164 | 4 | 2 | 25 | 0.012 | 0.243 | 52.2 |
| $10^8$ | 323 | 8 | 4 | 50 | 0.012 | 0.247 | 102.5 |
| limit | — | — | — | — | $0.0131$ | $0.25$ | $t_{cross}/t_R\to0.315$ |

Reading: a pure interval chain *would* cross the retention threshold at
$t_{cross}\approx0.32\,t_R$ (its $W\approx N3^{-t}$), i.e. well before
$t_R$ — but §3 proves its transitions are not cheap at any $n_i\gg A$.
The hybrid reaches only $h_{P1}\approx1.3\%$ of $t_R$; T1's
necessary-condition cap is $25\%$. The factor-$\ge4$ shortfall is in the
*leading coefficient* ($3\log_2\lambda$ vs $12\log_2\lambda$), not in
constants that better parameters ($\rho=2$ shrink, $q\sim\lambda^{-3}$)
could fix: $\rho=2$ is already the slowest shrink compatible with ratios
$\le1/2$ once the backbone is negligible, and $q\sim\lambda^{-3}$ is
already T1's floor.

## 9. What a genuine defeat would require (checklist, none met)

A refutation of (R) needs *all* of: (1) a genuine chain
$F_{i+1}\subseteq\mathrm{Mid}_{distinct}(F_i)$ to $t\approx t_R$ with ratios
in $[1/4,1/2]$; (2) **proved upper bounds** $\alpha_i\le A$ at every step
(a found independent set proves nothing here — $\alpha_{lb}$ successes in
this track's greedy/2D searches are explicitly not cheapness proofs);
(3) $W(F_t)\le N/(8A^2)$ certified by a lower bound on $\min E$: e.g.
$|F_t+F_t|\le N/(8A^2)$ [sufficient, proved §1], or a $\psi$-dual
certificate $c^4E(p)\ge8A^2/N$ [Phase 2 §3.3 form] — note (ii) with
$p$ on one component needs $\psi_p\ge c>0$ on *all* of $F_t$, and
$\psi_p$ is small far from the component, which is precisely where
spread backbones live. The logical room left open (Phase 4 §5, agreed
here): intermediate-$D^*$ layers ($D^*\approx A^3$, $R_t\approx n_t/A^3$)
reached by a correlated construction whose hitting proof beats the
subset-sampling density floor $q\gtrsim\lambda^{-1/2}$ (sufficient) /
$\lambda^{-3}$ (necessary, T1). No tested family — hybrid, mesoscopic,
AP/Bohr strips, rotating 2D strips, greedy descent — occupies that room
with cheap steps. This track does **not** prove (R) in general (Phase 4's
low-$D$ theorem is conditional on a quoted Chang bound; intermediate $D^*$
is open, Lemma-M-related).

## 10. Evidence, reproduction, limitations

- **Unique records:** this file; `scripts/capacity_core.py`,
  `scripts/run_experiments.py`, `scripts/psi_check.py` (seed `20261215`
  throughout; Python 3.11.9, NumPy 2.4.6, SciPy 1.16.3, OR-Tools).
- **Deterministic regenerations:** `results/results.json` (all families +
  analytic table + exact-$\alpha$ small instances; full-suite runtime
  $\approx138$ s), `results/psi_brackets.json`,
  `scripts/self_test.py` output (all PASS; caught and fixed one
  CP-SAT edge-alignment bug — exact $\alpha$ values quoted are post-fix,
  cross-checked against construction STATUS §6 magnitudes),
  `scripts/posthoc_D.py`, `scripts/posthoc_greedy.py` (post-hoc $D$ tables
  quoted in §5–§6).
- **Reproduce:** `python scripts\self_test.py` then
  `python scripts\run_experiments.py all` then `python scripts\psi_check.py`
  (workdir = this folder).
- **Sibling sources used:** Phase 1 `REFUTATION.md` (hybrid transitions,
  $\alpha$ upper bound — quoted, not re-proved); Phase 2 `CAPACITY.md`
  (W1–W3, $\psi$-dual, calibration, §6 hybrid scan — quoted); Phase 4
  `FOURIER.md` ($D$-regime framework, low-$D$ conditional theorem — quoted;
  its §6 stress tests not duplicated); audit STATUS §H, construction
  STATUS §§2–8, RANDOM-THINNING §§B–C (quoted lemmas as labelled).
  Phase 1/2/4 folders were re-checked at start, at coordinator updates,
  and before finalising (no Phase 3 folder exists; `RETENTION-NOTES.md`
  is the coordinator note).
- **Limitations.** (i) Integer-pool restriction (genuine but possibly
  suboptimal vs full pool; CON §4.9 suggests integer pool already wins).
  (ii) $\psi$ brackets are float, not exact-rational certified (Phase 2
  method exists; our ratios $1.003$–$1.045$ suggest the values, the
  *rigorous* content used for verdicts is the exact bracket
  $[1/E(p),|F+F|]$ and monotonicity). (iii) $\alpha_{lb}$ search is
  heuristic — all $\alpha$ *failures* (large found sets) are rigorous
  lower bounds; no $\alpha$ success is claimed anywhere.
  (iv) Toy scales ($\lambda\approx10$) do not witness asymptotics;
  asymptotic claims rest on the quoted/proved formulas, finite runs test
  scaling prefactors only. (v) T3 for random-position mesoscopic blocks
  is a sketch (concentration step stated, not completed).
  (vi) $D_{cand}$ is $D$ at a candidate $p$, not proved $D^*$.
- **Suggested INDEX rows (`experiments/INDEX.md` was not modified by this
  track, per the work-only-in-phase5 instruction; coordinator to register):**
  `2026-12-15-phase5cap-hybridW-01 | phase5-constructions | hybrid W trajectory vs retention | verdict: retention holds, coord. estimate refuted (proved modulo quoted + numerical) | CONSTRUCTIONS.md §2 | extend hybrid past h (T1 cap)`;
  `2026-12-15-phase5cap-collapse-01 | phase5-constructions | collapsing-W families (INT/APSTEP/BLOCKAP/RAND) cheap? | refuted (proved slab/residue lower bounds) | CONSTRUCTIONS.md §§3–5 | —`;
  `2026-12-15-phase5cap-greedy2d-01 | phase5-constructions | greedy W-descent + rotating strips vs retention | inconclusive/no defeat (numerical) | CONSTRUCTIONS.md §6 | intermediate-D* constructions with proved hitting`.
