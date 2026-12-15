# Track 2 (next-2026-12-15): intermediate-D* realizability and extension of the hybrid family

- **ID / date / investigator / track:** `2026-12-15-track2-intermediateD-01` (main note;
  numerics records `-02`, `-03` in `records/`) / 2026-12-15 / Track-2 subagent /
  `experiments/next-2026-12-15/track2-intermediate-D/` (only place written).
- **Exact claim / scope:** Restricted integer-interval chains only:
  $F_0=[N]$, $F_1,F_2,\dots\subseteq\mathbb Z$ (hulls nested, sets not),
  $F_{i+1}\subseteq\mathrm{Mid}^{\mathrm{dist}}(F_i)$ (distinct-pair midpoints),
  $n_i=|F_i|$, $n_{i+1}/n_i\in[1/4,1/2]$, $a_i=\alpha(G(F_i,F_{i+1}))\le A=C\lambda^3$,
  $\lambda=\log(2N)$. Partial chains (terminal cost unpaid) unless stated.
  Question: can such a chain reach $t_R=\lceil4\log_2(2A)\rceil$ cheap steps with
  $W(F_{t_R})\le N/(8A^2)$ (defeating retention (R)), equivalently realise the
  Phase-4 gap regime $D^*\approx A^3$, $R_t\approx n_t/A^3$ along cheap transitions —
  or does a backbone-density tension cap all block+backbone families at
  $O(\log\log N)$ steps?
- **Method:** (A) schedule optimisation of the Phase-1 hybrid family;
  (B) candidate mechanisms (random backbone, Sidon, mesoscopic blocks, AP/CRT);
  (C) a general tension theorem with hypotheses audited assumption-by-assumption;
  (D) small-$N$ numerics (labelled; $\lambda\approx9.7$ caveat throughout).
- **Verdict:** **No family reaching $\omega(\log\log N)$ cheap steps with collapsing
  $W$ was found; retention (R) is not refuted.** Strengthened impossibility
  **[proved on paper modulo the quoted §C-type max-representation/Chernoff lemma]**
  for the precisely delimited class $\mathcal H_{\mathrm{gap}}$ (§2): every such
  chain has $T\le\log_2(32A)=3\log_2\lambda+O_C(1)$ steps, $T/t_R\to\le1/4$, and its
  backbone-uniform candidate has $D=O(A)$. Outside that class, aligned mesoscopic
  blocks are capped by a transversal dichotomy **[proved under stated alignment]**;
  the remaining corners (adversarial alignment at block length $\approx A$,
  multi-scale inhomogeneous backbones, $D^*$ vs $D_{\mathrm{unif}}$ for arbitrary
  layers) are isolated as named gaps (§6). Numerics: **numerical evidence only**.
- **Evidence:** this note; `scripts/analytic_table.py`, `scripts/run_hybrid_extended.py`,
  `scripts/run_candidates.py`, copied/adapted `scripts/capacity_core.py`;
  outputs in `results/`; records in `records/`; SHA-256 in `SHA256SUMS.txt`.
  No Lean was run; the frozen 1/13 releases are untouched.
- **What failed, and why:** every extension either (i) keeps $W=\Theta(N)$ via the
  backbone that makes $\alpha$ cheap, (ii) restores halving ratios by thinning the
  backbone below the Turán floor $q\gtrsim1/A$ (then $\alpha$ lower bounds explode),
  or (iii) removes the backbone and collapses $W$ but creates slab/gap/residue/
  transversal independent sets of size $\gg A$. Precise step per attempt in §§3–5.
- **Next experiment / stopping reason:** STOP for block+backbone families in
  $\mathcal H_{\mathrm{gap}}$ (Theorem, §2) and for the aligned mesoscopic regime
  (§4.1). Open: a proof/disproof for the $\ell\approx A$ adversarial-alignment corner,
  and any $D^*$-upper-bound dichotomy for arbitrary (non-block) layers.

Sources read first: repo `AGENTS.md`, `CURRENT_STATUS.md`, overnight `STATUS.md`,
`phase1-lemmaM/REFUTATION.md`, `phase2-capacity/CAPACITY.md` (§6),
`phase5-constructions/CONSTRUCTIONS.md` (§7 tension theorem, re-derived and
sharpened here), `phase4-fourier/FOURIER.md` (§5 gap regime), and
`historical/787-asymptotic-next/RANDOM-THINNING.md` (§B–C, quoted as Lemma RB).
Labels: **[Proved]** complete argument here; **[Proved modulo quoted]** uses Lemma RB /
standard Chernoff forms / Phase-1 §5 / Phase-2 W-package as named; **[Heuristic]**
scaling/random-graph estimate, not proved; **[Numerical]** finite computation.

---

## 0. Setup and three elementary lemmas

$E(p)=\sum_s(p*p)(s)^2$ (ordered pairs), $W(F)=1/\min_pE(p)$,
$D(p)=P_2/E(p)$, $P_2=\sum p^2$, $D^*$ at a minimiser,
$R_t=\max_s\#\{(x,y)\in F_t^2:x+y=s\}$ (ordered). Phase-2 W2 (quoted, proved):
$|F|\le W(F)\le|F+F|$, and a cheap step $X\to Y$ gives $W(X)\le4A^2|Y|$ — hence
(R) $W(F_{t_R})>N/(8A^2)$ would forbid a further cheap step. Retention is defeated
iff a cheap chain reaches $t_R$ with $W(F_{t_R})\le N/(8A^2)$.

**Lemma 0.1 (span-density decay) [Proved].** Let $L_i=\mathrm{span}(F_i)$ (interval
length in grid points), $\delta_i^{\mathrm{span}}=n_i/L_i$. Since midpoints lie in
the hull, $L_{i+1}\le L_i$; with $n_{i+1}\ge n_i/4$,
$\delta_{i+1}^{\mathrm{span}}\ge\delta_i^{\mathrm{span}}/4$.
In particular $\delta^{\mathrm{span}}\approx A^{-3}$ cannot be reached from
$\delta_0^{\mathrm{span}}=1$ in fewer than $\log_4(A^3)$ steps, and one step from a
layer with $\delta^{\mathrm{span}}\gtrsim1/A$ reaches only $\gtrsim1/(4A)$.

**Lemma 0.2 (necessary representations) [Proved].** If $a_i\le A$ and
$n_i\ge A$ then the average degree $\bar d$ of $G(F_i,F_{i+1})$ satisfies
$\bar d\ge n_i/A-1$ (Turán $\alpha\ge n_i/(\bar d+1)$, contrapositive), and the
unordered max-representation $R_i^{\mathrm{un}}$ of $F_i$ satisfies
$R_i^{\mathrm{un}}\ge\bar d\ge n_i/A-1$:
indeed $\sum_{y\in F_{i+1}}r_{F_i}(y)=n_i\bar d/2$ and $n_{i+1}\le n_i/2$.
So every *source* layer of a cheap chain has $R_i\gtrsim n_i/A$. (No condition on
$R_t$ for the final layer, which has no outgoing cheap step in (R).)

**Lemma 0.3 (universal $D_{\mathrm{unif}}$ bound) [Proved].**
For $F\subseteq\mathbb Z$, $n=|F|$, span $L$: $D_{\mathrm{unif}}(F)\le|F+F|/n\le2L/n
=2/\delta^{\mathrm{span}}$, since $E(p_u)\ge1/|F+F|$ (Cauchy–Schwarz on $p_u*p_u$)
and $P_2=1/n$. Also, for a union of $k$ intervals or $k$ APs,
$|F+F|\le\sum_{a,b}|F_a+F_b|\le\sum_{a,b}(|F_a|+|F_b|)=2kn$, hence
$D_{\mathrm{unif}}\le2k$.

**Lemma RB (quoted; RANDOM-THINNING §C form, audit-verified AUD-06).**
For $R$ Bernoulli($q$) on an interval of length $L$ with $Lq^2\gg\log L$,
whp $\max_z r_R^{\mathrm{un}}(z)\le Lq^2$ (fixed $z$: disjoint matching,
$\mathrm{Bin}(m_z,q^2)$, $m_z\le L/2$; Chernoff + union bound).
We use it with "≫" made quantitative by hypothesis (H3) below; constants are
generous and do not affect leading coefficients. Standard Chernoff forms
$|R|\ge qL/2$ and upper density tails over fixed intervals (resp. all intervals,
§2.3) are used the same way. **[Proved modulo quoted RB + Chernoff]**

Turán bound $\alpha(G)\ge|X|/(\bar d+1)$ (greedy colouring) is standard and used
throughout; $\alpha$ of an induced subgraph on $S\subseteq F_i$ is $\le a_i$.

---

## 1. What Phase 5 proved, and what this track sharpens

Phase 5 §7 (T1) proved, for a source containing a Bernoulli($q_i$) backbone on
$[N]$, the global bound $A\ge (q_iN/2)/(1+4q_in_{i+1})$ and, on a block-free gap
interval $J$ of length $L$, the local bound
$A\ge (q_iL/2)/(1+16q_iq_{i+1}L)$, giving $q_{i+1}\gtrsim1/(33A)$ when
$q_iL\gg A$. This track (i) re-derives both with the dichotomy stated directly in
terms of $|Y\cap J|$ (no $q_{i+1}$-size input needed), (ii) makes the induction
and the simultaneous good event explicit, (iii) isolates exactly which hypotheses
are load-bearing (gap length, span, homogeneity — §2.3), and (iv) extends the
argument to aligned mesoscopic blocks via transversals (§4.1), which Phase 5
left as a sketch (its T3).

---

## 2. The tension theorem for the gap class $\mathcal H_{\mathrm{gap}}$

### 2.1 Class definition (precise)

$\mathcal H_{\mathrm{gap}}(N,L_0)$: chains in $[N]\cap\mathbb Z$ with $F_0=[N]$ and,
for $1\le i\le T$,

- **(H1)** $F_i=B_i\cup R_i$, $B_i$ a union of intervals ("blocks", possibly empty,
  any number/lengths), $I_i$ an interval of length $\ell_i\ge N/2$ with
  $B_i\subseteq I_i$ and $R_i$ Bernoulli($q_i$) on $I_i$ (independent coordinates;
  $q_i\in(0,1]$ arbitrary schedule; coupling of $R_i$ across $i$ arbitrary —
  only marginals are used), $R_0:=I_0$, $q_0:=1$;
- **(H2)** $F_{i+1}\subseteq\mathrm{Mid}^{\mathrm{dist}}(F_i)$,
  $n_{i+1}/n_i\in[1/4,1/2]$, $a_i\le A=C\lambda^3$ for $i<T$;
- **(H3)** every layer $i\ge1$ leaves a **gap**: an interval
  $J_i\subseteq I_i\setminus B_i$ of length $L_i\ge L_0$ with
  $L_0\gg A^2\log N$ (take $L_0\ge C_0A^2\log N$, $C_0$ large absolute; $N$ large).
  Hence $F_i\cap J_i=R_i\cap J_i$.

Remarks: (a) $B_i$ may depend on the $R$'s: the good events below are taken
uniformly over *all* intervals of length $\ge L_0$ ($\le N^2$ of them); deviation
probabilities $\exp(-cL_0/A^2)$, $\exp(-cL_0/A)$ dominate $N^2$ under (H3), and
$T\le\log_2N+1$ so a union bound over $i$ is free. Predetermined blocks are *not*
needed. (b) The span condition $\ell_i\ge N/2$ can be replaced by the trim lemma
(§4.4) given the backbone floor; it is kept in (H1) for a clean statement.
(c) Few-block layers automatically satisfy (H3) when $\ell_i\asymp N$ and
$n_i\le N/2$: total gap $\ge\ell_i-|B_i|\ge N/4$ over $\le k_i+1$ gaps, so
$\max$ gap $\ge N/(4(k_i+1))\ge L_0$ unless $k_i\gtrsim N/L_0$. The only way to
violate (H3) is many blocks covering the span — §4.

### 2.2 Theorem and proof

**Theorem (gap-class tension) [Proved modulo quoted RB + Chernoff].**
For $N$ large, whp (over the marginals $R_i$) every chain in
$\mathcal H_{\mathrm{gap}}(N,L_0)$ satisfies, for all $i\le T$:
$q_i\ge1/(32A)$; $n_i\ge N/(32A)$ for $i\ge1$; and
$$T\ \le\ \log_2(32A)\ =\ 3\log_2\lambda+O_C(1),\qquad T/t_R\to\le\tfrac14.$$
Moreover $W(F_i)\ge W(R_i)\gtrsim\tfrac32\ell_i$ (backbone estimate below), so (R)
holds in this class with slack $\gtrsim A^2$ at every reachable layer, and the
backbone-uniform candidate has $D\approx3/(2q_i)=O(A)$.

*Proof.* Fix $i<T$, write $Y=F_{i+1}$, $J=J_{i+1}$, $L=|J|$, $y_J=|Y\cap J|$,
$S=R_i\cap J\subseteq F_i$. Pairs inside $J$ have midpoints in $J$, so edges of
$G[S]$ come only from labels in $Y\cap J$. On the good event:
$|S|\ge q_iL/2$ (Chernoff; valid since $q_iL\ge L_0/(32A)\gg\log N$ once the
induction hypothesis $q_i\ge1/(32A)$ is in hand; base $q_0=1$);
$\max_{z\in J}r_S(z)\le Lq_i^2$ (Lemma RB; needs $Lq_i^2\ge L_0/(1024A^2)\gg\log L$
by (H3)). Hence with $e$ edges in $G[S]$,
$\bar d=2e/|S|\le2y_JLq_i^2/(q_iL/2)=4q_iy_J$, and by Turán and $a_i\le A$:
$$\frac{q_iL}{2}\ \le\ |S|\ \le\ A(\bar d+1)\ \le\ A\bigl(1+4q_iy_J\bigr). \tag{$\star$}$$
**Dichotomy** (algebra checked in `analytic_table.py` on a $2\times10^5$-point grid):
either $q_iy_J\le1/4$, in which case ($\star$) gives $q_iL\le4A$; or
$q_iy_J\ge1/4$, in which case $1\le4q_iy_J$ in ($\star$) gives
$L\le16Ay_J$, i.e. $|Y\cap J|/L\ge1/(16A)$.

*Induction on the floor.* $q_0=1$: the first alternative at $i=0$ reads
$L_1\le4A$, impossible since $L_1\ge L_0\gg A^2\log N>4A$. So
$|R_1\cap J_1|=|Y\cap J_1|\ge L_1/(16A)$; upper Chernoff over all intervals
(H3 gives $L_1/A\gg\log N$) yields $q_1\ge1/(32A)$ on the good event.
Inductively, if $q_i\ge1/(32A)$ then $q_iL_{i+1}\ge L_0/(32A)>4A$ (as
$L_0\gg A^2$), ruling out alternative 1 at step $i$; hence
$q_{i+1}\ge1/(32A)$. Simultaneous good event over $i\le T\le\log_2N+1$ layers:
failure probabilities are $\exp(-cL_0/A^2)$ (max-rep) and $\exp(-cL_0/A)$
(density), times $N^2$ intervals and $T$ layers — $o(1)$ under (H3).

*Global size floor.* Apply the same argument with $S=R_i$ on $I_i$,
$Y=F_{i+1}$: $|S|\ge q_i\ell_i/2$, $\max r_S\le\ell_iq_i^2$
($\ell_iq_i^2\ge N/(2048A^2)\gg\log N$ for large $N$), $\bar d\le4q_in_{i+1}$.
Alternative 1 ($q_in_{i+1}\le1/4$) would give $q_i\ell_i\le4A$, contradicting
$q_i\ge1/(32A)$, $\ell_i\ge N/2\gg A^2$. Hence $n_{i+1}\ge\ell_i/(16A)\ge N/(32A)$.

*Step cap.* $n_T\le N2^{-T}$ (ratios $\le1/2$) and $n_T\ge N/(32A)$ give
$2^T\le32A$. With $t_R=\lceil4\log_2(2A)\rceil$ and $\log_2A=3\log_2\lambda+O_C(1)$,
$T/t_R\to3/12=1/4$. ∎

*Backbone $W$ and $D$.* For uniform $p$ on $R_i$ ($|R_i|\approx q_i\ell_i$):
$\mathbb E E(p_u)=2/(3\ell_i)+O(1/(q_i^2\ell_i^2))$ (Phase-2 §6.2 estimate:
$\sum_s(\mathbb E r_s)^2\approx\frac23q_i^4\ell_i^3$ over $(q_i\ell_i)^4$, plus
variance $O(q_i^2\ell_i^2)/(q_i\ell_i)^4$; whp refinement by Lemma RB-type
per-label Chernoff), so $W(F_i)\ge W(R_i)\gtrsim\frac32\ell_i$ by monotonicity,
and $D(p_u)=P_2/E\approx3/(2q_i)\le48A$. **[Proved modulo quoted §C-type moment
bound]** — the same estimate labelled in Phase 2 §6.2 / Phase 5 §2.

### 2.3 Exactly which assumptions are load-bearing

| Assumption | Used for | If dropped |
|---|---|---|
| Gap $L_0\gg A^2\log N$ in *every* layer | max-rep on $J$ ($L_0q_i^2\gg\log$) with $q_i$ as low as $1/(32A)$; density concentration | induction breaks at a gapless layer; §4 (mesoscopic) is the escape hatch, capped only under alignment |
| Span $\ell_i\asymp N$ | global floor $n_{i+1}\gtrsim N/A$ vs. $N$ | floor becomes $\ell_i/(16A)$; span-shrink is however limited by trim (§4.4) for backbone sources |
| Homogeneous Bernoulli marginals on $I_i$ | $|R_i\cap J|\approx q_i|J|$ and $\max r\le Lq_i^2$ for *every* location $J$ | inhomogeneous profile: floor weakened by $\kappa^2=\overline{q^2}/\bar q^2$ (§4.3) |
| $F_0=[N]$ ($q_0=1$) | base of induction | sparse host (span $\gg N$) needs a density hypothesis $\delta_0L_0>4A$; out of scope |
| Ratios in $[1/4,1/2]$, $a_i\le A$ | step cap; ($\star$) | — (premises of (R)) |

Not used: block count, block lengths, shrink rates, $q_i$ schedule, coupling
across layers, the $A^2$ block cap of Lemma M, any $D^*$ statement.

**Tightness.** The Theorem is a *necessary*-condition cap. The best sufficient
construction known (Phase-1 proof, optimised in §3.A2) reaches
$\approx\frac12\log_2\lambda$ steps ($1/24$ of $t_R$). The factor-6 coefficient
gap between sufficiency ($q\gtrsim\lambda^{-1/2}$ in all known hitting proofs)
and necessity ($q\gtrsim1/A$) is open; a heuristic random-graph floor
$q\gtrsim\lambda^{-2}$ (§3.A3) would narrow it to a factor 4. **Even at the
necessary optimum the class falls short of $t_R$ by a factor 4 in the leading
coefficient — no parameter tuning inside $\mathcal H_{\mathrm{gap}}$ reaches
$t_R$, let alone $\omega(\log\log N)$ steps.**

---

## 3. Attack A: extending the hybrid family

Phase-1 parameters (quoted): $q=\lambda^{-1/2}$ fixed, blocks $\ell_i=\lfloor
N/(2\cdot3^i)\rfloor$ (two concentric blocks), $B=\lceil10\lambda^2\rceil$,
$h=\lfloor\log\lambda/(4\log3)\rfloor$, $a_i\le1400\lambda^3$ whp
($o(\lambda^3)$ after the §8 tweak $q'=\lambda^{-1/4}$). The $\alpha$ proof
(Phase-1 §5.D, adapting RANDOM-THINNING §B) has hit probability $=$ backbone
density $q$ — *not* average density — and gives, for general hit density
$q_{i+1}$ and margin width $B$:
$$t_i=\lceil12\lambda/q_{i+1}\rceil,\qquad
a_i\le2B+8t_i^2\ \lesssim\ \lambda^2/q_{i+1}^2\ \ (\text{with }Bq_{i+1}^2\gtrsim\lambda). \tag{HIT}$$
Hence within this proof $a_i\le C\lambda^3$ forces $q_{i+1}\gtrsim\lambda^{-1/2}$.

### A1. Literal Phase-1 schedule — verdict: $\Theta(\log\log N)$, ratio $0.0131$
$h/t_R\to(\log2)/(48\log3)=0.0131$ [Checked computation, `analytic_table.py`].
Backbone fraction $\le2q3^{i+1}\le2\lambda^{-1/4}$ stops the family long before
the crossover $3^{i_*}\approx1/q$ ($i_*\approx\frac{\ln\lambda}{2\ln3}\approx2h$).

### A2. Optimised sufficient schedule ($\rho\to2^+$, $q=\lambda^{-1/2}$ fixed) — verdict: $(\tfrac12\log_2\lambda)(1+o(1))$ steps, still $\Theta(\log\log N)$
Replace shrink factor $3$ by $\rho\in(2,4]$, stop when backbone fraction
$f_i=qN/D_i\le f$ with $f\approx1/\log\lambda$. Ratios:
$n_{i+1}/n_i\approx(1/\rho+f_i)/(1+f_i)$ lies in $[1/4,1/2]$ iff $\rho\le4$ and
$f_i\le1-2/\rho$ (choose e.g. $\rho=2+4/\log\lambda$ and stop at
$\rho^i\le\lambda^{1/2}/(2\log\lambda)$, so $f\le1/(2\log\lambda)\le1-2/\rho$;
constants are adjustable).
Phase-1 items A–D adapt verbatim ($\rho^i\le\lambda^{1/2}/\log\lambda$ gives
$q\rho^i\le1/\log\lambda\to0$; concentric margins $\ge\ell_i(1-1/\rho)/2\gg B$;
(HIT) unchanged with $q$ fixed). Steps:
$T\approx\log_\rho(1/(qf))\approx\frac12\log_2\lambda+O(\log\log\lambda)$,
$T/t_R\to1/24$. **[Proved modulo Phase-1 adaptation sketch].**
Note the $\rho=2$ edge: with $\rho=2$ exactly and constant backbone,
ratio $=(D_i/2+qN)/(D_i+qN)>1/2$ — the premise fails (seen numerically,
HYB2-fixed ratios $0.538,0.563,\dots$); $\rho>2$ or $f\to0$ is essential.

### A3. Decaying backbone $q_i$ (thinning / backbone-only layers) — verdict: capped by (HIT) above, by Turán below
With ratio $\le1/2$, backbone-only layers need $q_{i+1}/q_i\in[1/4,1/2]$:
$q_i$ decays geometrically from $q_0\le1$. (HIT) allows decay only to
$q_i\gtrsim\lambda^{-1/2}$: at most $\frac12\log_2\lambda$ backbone-only steps
(factor 2) from $q_0=1$, and **zero** further steps from a hybrid layer already
at $q=\lambda^{-1/2}$ with ratio $\le1/2$. The Theorem (§2) allows decay to
$1/(32A)$: at most $\log_2(32A)$ steps. A **[Heuristic]** random-graph estimate
for backbone-to-backbone graphs ($n\approx qN$ vertices, edge probability
$\approx q'$, $\alpha\approx2\log(qq'N)/q'$) would require
$q'\gtrsim\lambda^{-2}$ (step cap $2\log_2\lambda$, ratio $1/6$) — not proved
here (Phase 5 §7(c) records the same heuristic); we label it heuristic because
midpoint-graph edges are correlated through shared labels.
*Numerics (toy):* restoring ratios by thinning (HYB3-thin2/thin3, §7) raised
$\alpha_{lb}$ at step 2 from $77$ (fixed $q$) to $159$/$222$, with $W_{lb}/N$
decaying only after the toy Sidon crossover $|R_i|\approx\sqrt N$ — an artefact
of $N=8000$ (literal $q_i\ge1/A$ gives $|R_i|\ge N/A\gg\sqrt N$ always).

### A4. "Blocks to $A^2$, then switch rate / backbone-only" — verdict: no rescue
After crossover ($D_i\lesssim qN$) with fixed $q$ and slow margin shrink,
$n_i=qN(1+o(1))$ and ratios $\to1$: fails $[1/4,1/2]$ regardless of block
shrink rate **[elementary size count]**. Switching $\rho:3\to2$ only changes
the crossover step by a constant factor ($\log_3$ vs $\log_2$). Backbone-only
continuation is A3. Span-shrink rescue (halving $I_i$ to restore ratios at
fixed $q$) is killed by the trim lemma (§4.4): source points outside
$\mathrm{span}(F_{i+1})$ are independent, so trim per side is
$O(A/q_i)$ points' worth — with $q_i\ge1/(32A)$, $O(A^2)$ length per step,
$O(A^2\log A)\ll N$ total. **[Proved modulo Chernoff]**

### A5. Joint optimisation — verdict: Theorem is the optimum for the class
Over all $(q_i,\rho_i)$ schedules in $\mathcal H_{\mathrm{gap}}$, $T\le\log_2(32A)$
(Theorem). No schedule reaches $\omega(\log\log N)$; reaching $t_R$ would need
$T/t_R\to1$, short by factor $\ge4$ even at the necessary optimum.

---

## 4. Attack C: tension beyond the gap class (mesoscopic / inhomogeneous)

### 4.1 Aligned mesoscopic blocks: transversal dichotomy [Proved under alignment]
**Setup.** Source $F_i$ contains $k$ blocks $\mathfrak B_a=aP+[0,\ell)$,
$a=0,\dots,k-1$. Target blocks are *uniformly nested*: inside each source block
the target block is the same subinterval $J_0\subsetneq[0,\ell)$ (e.g. central
third). Let $r_0\in[0,\ell)\setminus J_0$ (exists, $J_0$ proper) and
$\mathcal T=\{aP+r_0:a\ \mathrm{even}\}$, $k'\approx k/2$.
Pair midpoints of $\mathcal T$ are points $mP+r_0$ ($k$ distinct labels, offset
$r_0$ in blocks), where target $=$ backbone only (density $q_{i+1}$).
$\max r_{\mathcal T}\le k'/2$ (AP). Whp $|F_{i+1}\cap\mathrm{Mid}(\mathcal T)|
\le C(q_{i+1}k+\log k)$ (Binomial over $k$ labels, upper-tail form).
Turán on $\mathcal T$: $\bar d\le C'(q_{i+1}k'+\log k)$,
$\alpha\ge k'/(C'q_{i+1}k'+C'\log k+1)$. Cheapness gives the
dichotomy **[proved, constants/log factors loose]**:
$$k=O(A\log A)\qquad\text{or}\qquad q_{i+1}\gtrsim1/A.$$
In particular with no backbone ($q_{i+1}=0$), $\mathcal T$ itself is independent:
$\alpha_i\ge k'\approx k/2$. If $k=O(A\log A)$: $D_{\mathrm{unif}}\le2k=O(A\log A)$
by Lemma 0.3 (still $\ll A^3$).
If $q_{i+1}\gtrsim1/A$: the layer contains a homogeneous backbone of density
$\gtrsim1/A$ over span $\asymp kP$, so $D_{\mathrm{backbone}}=O(A)$ and, with the
§2 global argument applied at the next step, $n_{i+2}\gtrsim\mathrm{span}/A$.
The same proof with $\mathcal T=$ even blocks and *any* offset covers targets
whose blocks lie in the gaps between source blocks (midpoints land in source
blocks at offset $r_0$, backbone only there) **[proved, same argument]**.
*Assumption used:* uniform alignment (same $J_0$, or target-in-gaps).
Per-block adversarial alignment (different missing endpoint per block) breaks
the label count — see Gap G1 (§6). *Numerics:* periodic toy $k=125$:
$\alpha_{lb}=694$ nested-only vs $85$ with Bernoulli$(0.08)$ backbone added (§7).

### 4.2 Local segment lemma (source-block interiors) [Proved modulo RB]
If $J$ (length $L$) contains a contiguous source segment $S$ ($|S|=s$) and no
target blocks ($F_{i+1}\cap J$ backbone, density $q_{i+1}$), Turán on $S$
($\max r_S\le s$) gives $\alpha\ge s/(1+4q_{i+1}L)$ up to constants.
For $s=L$: dichotomy $L\le2A$ or $q_{i+1}\gtrsim1/A$ **[proved]**.
The corner $L\approx A$ (mesoscopic block length $\approx A$) evades this
lemma; §4.1 covers it only under alignment. Random-position blocks: taking
$\mathcal T$ = one random point per block, $\max r_{\mathcal T}\approx
Ck^2/\mathrm{span}$ (whp, sketch) and $|\mathrm{Mid}(\mathcal T)|\approx2\,\mathrm{span}$
with target hit-density $\delta_{i+1}$ gives $\delta_{i+1}\gtrsim1/A$ or
$k=O(A)$ **[Heuristic/conditional sketch — max-rep step not fully proved]**;
combined with $D_{\mathrm{unif}}\approx1.5/\delta$ for random-position blocks
(numerically supported, §5.B(iii)) this caps $D_{\mathrm{unif}}=O(A)$.

### 4.3 Inhomogeneous backbone density $q(x)$ [floor proved; $D$ scaling heuristic]
On $J$ of length $L$ with profile $q(\cdot)$, $\bar q=\fint q$,
$\overline{q^2}=\fint q^2$, $\kappa^2=\overline{q^2}/\bar q^2\ge1$:
$\max_z\mathbb E r_S(z)\le\sum_xq(x)^2=L\overline{q^2}$ (Cauchy–Schwarz;
heterogeneous Chernoff whp under $L\overline{q^2}\gg\log L$), $|S|\approx L\bar q$,
$\bar d\le2|Y\cap J|\overline{q^2}/\bar q$. Dichotomy **[proved modulo RB-type]**:
either $\bar qL\le4A$ or $|Y\cap J|/L\ge1/(8A\kappa^2)$.
Heuristic scaling $D_{\mathrm{backbone}}\approx c/(\bar q\kappa^2)$
($E(p_u)\approx\kappa^2/L$ generically): spikiness ($\kappa$ large) *lowers*
$D$ while weakening the floor — numerically $D_{\mathrm{unif}}$ collapsed
$24.6\to3.6$ at matched $n$ when $q$ was made inhomogeneous (§7).
A full multi-scale covering argument (a low-density macro-region with
$\kappa\approx1$ forces target density $\gtrsim1/A$ there; spiky regions have
small $D$) is **not** completed here — Gap G2.

### 4.4 Trim / span lemma [Proved]
Points of $F_i$ strictly left of $\min F_{i+1}$ (resp. right of $\max$) form an
independent set (pair midpoints stay left of the target), so their count is
$\le A$. For a backbone source of density $q_i$, trim length per side is
$\le2A/q_i$ whp (Chernoff), $O(A^2)$ per step once $q_i\gtrsim1/A$.
Hence span cannot collapse geometrically while a backbone floor holds —
justifying (H1)'s span condition a posteriori within $\mathcal H_{\mathrm{gap}}$,
and killing "shrink the interval instead of thinning $q$" (A4).

---

## 5. Attack B: intermediate-$D^*$ candidate mechanisms

Target parameters (Phase-4 gap): $D^*\approx A^3$, $R_t\approx n_t/A^3$ at
$t=t_R$, with $n_{t_R}\in[N4^{-t_R},N2^{-t_R}]\approx[N/(256A^8),\,N/(16A^4)]$
— note $n_{t_R}$ is still exponential in $\lambda$, dwarfing any
$\mathrm{poly}(\lambda)$ component size.

### B(i) Random backbone, uniform $p$ — refuted in class [Proved modulo RB]
$D_{\mathrm{unif}}\approx3/(2\delta)$ and $R\approx\delta n$ for Bernoulli($\delta$)
on its span (estimate of §2.2; numerically $D_{\mathrm{unif}}=2.98,5.94,13.35$ at
$\delta=0.5,0.25,0.1$ vs $1.5/\delta=3,6,15$, saturating only at the toy Sidon
crossover $\delta^2L\approx1$). Cheap *source* ⇒ $\delta\gtrsim1/A$ (§2 global
dichotomy; equivalently RANDOM-THINNING §C $\alpha\gtrsim c/\delta$), so
$D_{\mathrm{unif}}=O(A)$. *Target* layer: Lemma 0.1 gives
$\delta_t^{\mathrm{span}}\ge\delta_{t-1}^{\mathrm{span}}/4\gtrsim1/A$ for
random-like layers, hence $D_{\mathrm{unif}}(F_t)=O(A)$ by Lemma 0.3's
$2/\delta$ bound in the relevant direction ($D_{\mathrm{unif}}\approx1.5/\delta$).
$D^*=D_{\mathrm{unif}}$ for random-like sets is **[Heuristic]** (Phase-5
$D_{\mathrm{cand}}\approx D_{\mathrm{unif}}$ within factor $\approx2$);
the proved statement is about $D_{\mathrm{unif}}$/$D_{\mathrm{backbone}}$
and about $T$ (Theorem) — see Gap G3.

### B(ii) Sidon-structured backbone — refuted as a backbone [Proved]
For strong Sidon $S$, $|S|=s$: $D_{\mathrm{unif}}=s^2/(2s-1)\approx s/2$,
$R=2$, $W=s^3/(2s-1)\approx s^2/2$ (Phase-2 §3.4, quoted). Caps and obstructions:
(1) $s(s+1)/2\le2N+1$, so $s\lesssim2\sqrt N$, density $\lesssim2/\sqrt N
=e^{-\lambda/4}\ll\lambda^{-1/2}$ (hitting floor) and $\ll1/A$.
(2) As a *dominant source component* with $|Y|\le s/2$: Turán with
$\max r=2$ gives $\bar d\le4|Y|/s\le2$, $\alpha\ge s/3$ **[proved]** — cheap
forces $s=O(A)$. (Numerically $\alpha_{lb}=21$ of $s=46$ into a sparse target.)
(3) As *target decoration* (Sidon subset of the pool, size $s\approx A^3$ exists
sketchily when $\mathrm{span}\gg s^4$, random-subset collisions $s^4/\mathrm{span}$):
the gaps between decoration points have length $\approx\mathrm{span}/s$; a
backbone source has $\approx q_{\mathrm{src}}\cdot\mathrm{span}/s$ points in the
largest gap, independent by the gap lemma. Cheap needs
$s\gtrsim q_{\mathrm{src}}\,\mathrm{span}/A\gtrsim\mathrm{span}/A^2$, impossible
for $\mathrm{span}\approx N$ since $s\lesssim2\sqrt N\ll N/A^2$ **[proved given
backbone source]**. (4) Toy block+Sidon shows $D_{\mathrm{cand}}\approx s/2$
($28.6$ at $s=46$, $B=200$; **[Numerical, heuristic candidate]**) when the block
length is comparable to $s^2$; at $t_R$ scale the rest of the layer has
$n\gtrsim N/A^8\gg s^2$ for $s=\mathrm{poly}(\lambda)$, its sumset dominates,
and the decoration fraction $s/n_t\to0$. Sidon *maximises* $W/|S|$ — the wrong
direction for collapsing $W$ except as a tiny final layer, which ratio floors
($n_t\ge N4^{-t_R}$) exclude.

### B(iii) Multi-scale / mesoscopic block-unions — periodic refuted, random-position conditional
Abstractly (no transitions): *periodic* blocks (length $\ell$, period $P$,
duty $\delta=\ell/P$) have $|F+F|\le4n(1+o(1))$ (sums lie in $\approx2L/P$
intervals of length $2\ell$), so $D_{\mathrm{unif}}\le4$ **[proved]** — numerically
$2.25,2.18,1.50$ at duties $0.25,0.0625,0.0156$, with $R_{\max}/n=1.0$ (aligned
sums coincide): maximally far from $R\approx n/A^3$.
*Random-position* blocks behave like Bernoulli($\delta$): $D_{\mathrm{unif}}
\approx1.5/\delta$ numerically ($5.86$ at $\delta=0.25$; $19.68$ at $0.0625$),
so duty $A^{-3}$ would abstractly give $D_{\mathrm{unif}}\approx A^3$,
$R\approx n/A^3$. Transitions: §4.1 (aligned: $k=O(A\log A)$ ⇒ $D_{\mathrm{unif}}\le2k$,
or $q\gtrsim1/A$ ⇒ backbone dominates) and §4.2 sketch (random-position:
$\delta_{i+1}\gtrsim1/A$). Adding the backbone that fixes $\alpha$ makes the
layer density $\approx1/A$ and $D=O(A)$ — the intermediate regime is destroyed
by its own cure. Multi-scale (blocks at many scales): the densest scale
controls $R_{\max}$ and, per §4.3, spikiness lowers $D_{\mathrm{unif}}$;
no tested multi-scale profile escapes both horns. **Verdict: refuted for
periodic **[proved]**; conditional/sketch for random-position; multi-scale
inhomogeneous = Gap G2.**

### B(iv) APs with varying moduli (CRT/Bohr) — single AP refuted [Proved]; periodic reduces to B(iii)
Single AP: dilation of interval, $D_{\mathrm{unif}}=3/2$, $R\approx n$ **[proved]**.
Target $\subseteq a+s\mathbb Z$ ($s\ge3$) from a spread (interval/backbone) source:
residue lemma — source classes mod $s$ (resp. mod $2s$ for even $s$) other than
the target residue(s) are independent — gives $\alpha_i\gtrsim n_i/s$; cheap
forces $s\gtrsim n_i/A$, but $|F_{i+1}|\le\mathrm{span}/s$ and ratios force
$s\lesssim4\,\mathrm{span}/n_i$, i.e. $n_i^2\lesssim4A\cdot\mathrm{span}$
(Phase-5 §4.1 argument, reproved in §4 form). At $i\le t_R$,
$n_i\ge N4^{-t_R}\gg2\sqrt{AN}$ for large $N$: contradiction. Escaping requires
the source already concentrated in one residue class — inductively impossible
from $F_0=[N]$ **[proved for spread sources]**. Periodic unions of APs =
periodic patterns (B(iii) periodic case; toy mod-15 duty $0.2$: $D_{\mathrm{unif}}=2.13$).
CRT patterns with $\mathrm{lcm}>\mathrm{span}$ are unions of $k$ AP pieces:
$k=O(A)$ ⇒ $D_{\mathrm{unif}}\le2k$ (Lemma 0.3) **[proved]**; $k\gg A$ pieces
reduce to sparse-set/transversal analysis of §4.2 (sketch). Bohr sets with
$d$ frequencies behave as $d$-dimensional periodic patterns; the $\mathbb Z^2$
strip tests of Phase 5 §6.2 (slice lemma $\alpha\ge n/K_j$) already kill the
rotating-strip variant. **Verdict: refuted in the stated subcases; general
CRT/Bohr with $k\gg A$ pieces = Gap G1/G2 territory, no candidate tested
numerically escapes (toy AP $\alpha_{lb}=200$ = residue class exactly).**

---

## 6. Tension-theorem status and gaps

| Statement | Status | Class / assumptions |
|---|---|---|
| $q_i\ge1/(32A)$, $n_i\ge N/(32A)$, $T\le\log_2(32A)$ | **[Proved modulo RB]** | $\mathcal H_{\mathrm{gap}}$ (§2.1): homogeneous backbone, gap $\gg A^2\log N$ every layer, span $\asymp N$ |
| $D_{\mathrm{backbone}}=O(A)$, $W(R_i)\gtrsim\frac32\ell_i$ | **[Proved modulo §C-type estimate]** | same |
| Sufficient hybrid $T\approx\frac12\log_2\lambda$ | **[Proved modulo Phase-1 adaptation]** | $\rho\to2^+$, $q=\lambda^{-1/2}$ fixed (§3.A2) |
| Mesoscopic dichotomy $k=O(A\log A)$ or $q\gtrsim1/A$ | **[Proved]** | uniformly aligned nested blocks, or target-in-gaps (§4.1) |
| Few-blocks/few-APs $D_{\mathrm{unif}}\le2k$; periodic blocks $D_{\mathrm{unif}}\le4$; single-AP $D=3/2$ + residue | **[Proved]** | as stated |
| Span-density decay; $R_i\gtrsim n_i/A$ (sources); trim $O(A/q_i)$ | **[Proved]** | general restricted chains (trim modulo Chernoff for backbone source) |
| Random-position mesoscopic floor $\delta_{i+1}\gtrsim1/A$ | **[Heuristic sketch]** | max-rep of random transversal not fully proved (§4.2) |
| $q\gtrsim\lambda^{-2}$ random-graph floor | **[Heuristic]** | correlated midpoint graph (§3.A3) |
| $D^*\approx D_{\mathrm{unif}}$ for random-like layers | **[Heuristic/numerical]** | minimiser could a priori concentrate elsewhere |

**Gaps (precise).**
**G1.** No-gap layers with adversarial per-block alignment at block length
$\ell\approx A$, $k\gg A$: §4.1 needs uniform alignment, §4.2 needs
$\ell\gg A$. (Numerics test only uniform alignment: $\alpha_{lb}=694$.)
**G2.** Multi-scale inhomogeneous backbones: local floor is proved with
$\kappa^2$ loss (§4.3) and $D$ scaling is heuristic; a covering argument over
scales is missing (cf. audit §H.3 gap-recurrence weakness).
**G3.** $D^*$ vs $D_{\mathrm{unif}}$: this track caps $T$ and $D_{\mathrm{unif}}$/
$D_{\mathrm{backbone}}$, not $D^*$ for arbitrary layers. A layer in a cheap chain
could a priori have its minimiser concentrated on a Sidon-like component while
$R_t$ comes from a block; §5.B(ii)(3)–(4) argues this cannot be *reached*
cheaply at $t_R$ scale, but a general $D^*$-dichotomy is not proved.
**G4.** Sparse hosts $F_0$ with $\mathrm{span}\gg N$ (Phase-4 dense-hull issue).
**G5.** Sufficiency gap for hybrid $\alpha$ upper bounds at
$q\in[\lambda^{-2},\lambda^{-1/2}]$ (sharper hitting than subset-sampling (HIT)?).
Nothing here proves retention (R) for arbitrary chains, and nothing refutes it.

---

## 7. Numerics (small-$N$; all $\lambda\approx9.7$ caveats apply)

Finite instances have $A=\lambda^3\approx907$ comparable to layer sizes and
$N/(8A^2)\approx0.0012<1$: the literal threshold is meaningless at toy scale.
Runs test *scaling*: $W_{lb}/N$ constancy, $D$ values, $\alpha_{lb}$ growth,
ratios. $\alpha_{lb}$ = rigorous lower bound (found independent set,
re-verified by convolution in `capacity_core.py`, or exact gap count);
$W_{lb}=1/E(\text{candidate})$; $D_{\mathrm{cand}}$ from a heuristic optimiser
is labelled as such. Full tables: `results/hybrid_extended.md`,
`results/candidates.md`, `results/analytic_table.md`.

**Extended hybrid toys** ($N=8000$, $q_0=0.08$, seed `20261215`; definitional
layers trimmed to the realised pool, uncovered $\le24$):
fixed-$q$ schedules keep $W_{lb}^{\mathrm{mix}}/N\approx1.1$–$1.4$ over
$i\le5$ (value $1.13$–$1.14$ at $i=5$) but ratios $\to0.86$ (HYB3) / $>1/2$
throughout (HYB2, as predicted in A2); thinning the backbone restores ratios
$\approx0.37$ (HYB3-thin2) but
$\alpha_{lb}$ at step 2 jumps $77\to159$ (thin2) / $222$ (thin3), and
$W_{lb}/N$ decays only after the toy crossover $|R_i|\lesssim\sqrt N$
($90$ points) — flagged as a finite-size artefact absent in the literal regime.

**Candidates:** Bernoulli $D_{\mathrm{unif}}\approx1.5/\delta$ verified for
$\delta\ge0.1$; inhomogeneous collapse $24.6\to3.6$; periodic blocks
$D_{\mathrm{unif}}\le2.25$ vs random-position $19.68$ at matched duty;
mesoscopic transition $\alpha_{lb}$ $694\to85$ on adding backbone;
few-blocks $D_{\mathrm{unif}}\le2.23$ ($k\le8$, bound $2k$ loose);
Sidon $D_{\mathrm{unif}}=23.25\approx s/2$, source $\alpha_{lb}=21/46$,
block+Sidon $D_{\mathrm{cand}}\approx28$ (heuristic); AP $D_{\mathrm{unif}}=1.50$,
residue $\alpha_{lb}=200$ exact class size.

**Analytic table** ($C=1$): $T_{\mathrm{nec}}/t_R\to0.25$,
$h_{P1}/t_R\to0.0131$, $T_{\mathrm{suff}}/t_R\to1/24$,
$T_{\mathrm{heur}}/t_R\to1/6$ (`results/analytic_table.md`).

## 8. Evidence, reproduction, limitations

- **This note** is the unique proof record. **Scripts (unique):**
  `scripts/capacity_core.py` (copied/adapted from Phase-5 `capacity_core.py`
  with attribution header; originals not edited), `scripts/analytic_table.py`,
  `scripts/run_hybrid_extended.py`, `scripts/run_candidates.py`.
  **Deterministic regenerations:** `results/*.json`, `results/*.md`.
- **Reproduce** (workdir = this folder; Python 3.11.9, NumPy 2.4.6, SciPy 1.16.3):
  `python scripts\analytic_table.py` (seconds),
  `python scripts\run_hybrid_extended.py`,
  `python scripts\run_candidates.py`.
- **Limitations:** integer-pool restriction (genuine but possibly suboptimal);
  $\alpha$ upper bounds only asymptotic/quoted; $D_{\mathrm{cand}}$ heuristic;
  toy $\lambda\approx9.7$ (no literal threshold crossing possible);
  Lemma RB constants not optimised (leading coefficients are what matter).
- **Suggested INDEX rows** (index not modified by this track, per scope):
  `2026-12-15-track2-intermediateD-01 | track2-intermediate-D | intermediate-D* realizability / hybrid extension | verdict: impossibility for H_gap class (proved modulo RB), T/t_R<=1/4; aligned mesoscopic capped; gaps G1-G5 | INTERMEDIATE-D.md | G1 corner or D* dichotomy`;
  `...-02 | hybrid extension toys | numerical | run_hybrid_extended.py`;
  `...-03 | candidate mechanisms toys | numerical | run_candidates.py`.
