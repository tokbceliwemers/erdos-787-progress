# Round 2 Track R2-D: mesoscopic adversarial alignment (G1) and multi-scale covering (G2)

- **ID / date / investigator / track:** `2026-12-15-round2-mesoscopic-01` (main note;
  numerics `…-02` toys, `…-03` D* small families in `records/`) / 2026-12-15 /
  R2-D subagent / `experiments/next-2026-12-15/round2-mesoscopic/` (only place written).
- **Exact claim / scope:** Track 2 gaps G1/G2/G3 for the mesoscopic equal-block class
  defined in §0.2 (block length $\ell\approx A$, $k\gg A$ blocks, target again a block
  union), in chains $F_0=[N]$, $F_{i+1}\subseteq\mathrm{Mid}^{\rm dist}(F_i)$,
  $n_{i+1}/n_i\in[1/4,1/2]$, $a_i=\alpha(G(F_i,F_{i+1}))\le A=C\lambda^3$,
  $\lambda=\log(2N)$, for $i$ up to $t_R=\lceil4\log_2(2A)\rceil$, $N$ large
  (asymptotic regime of §0.3). Partial chains (terminal cost unpaid) unless stated.
  Question: can adversarial alignment / multi-scale structure realise
  $D^*\approx A^3$ along cheap steps with $W(F_{t_R})\le N/(8A^2)$ (refuting
  retention (R)), or is it impossible in the mesoscopic class?
- **Verdict (per gap):**

  | Gap | Verdict |
  |---|---|
  | G1 periodic aligned | **Impossible** (Track 2 §4.1, re-proved here as L5/L6a): $\alpha\ge k/2$ for uniform alignment; $D_{\rm unif}(Y)\le64$ for *any* $Y$ in a periodic pool. |
  | G1 jittered periodic (random jitter) | **Impossible** [proved modulo Chernoff]: $D_{\rm unif}(Y)=O(A^2)$ (Thm J). Adversarial (concentrated) jitter: **gap G1′** (reduces to few-AP unions). |
  | G1 random-position blocks | **Impossible** [proved modulo RB energy estimate]: cheap $\Rightarrow\delta_i\gtrsim A^{-2}\Rightarrow D_{\rm unif}(Y)=O(A^2)$ (Thm R). |
  | G1 dissociated clusters (equal spans, separated) | **Impossible in a chain** [proved]: $\alpha\ge C/2$ in one step, and gap+span force $C\le7$ at any layer $\le t_R$, so $D_{\rm unif}(Y)=O(1)$ (Thm C). Abstract one-step bound is only $D_{\rm unif}(Y)\le128\alpha^3$ (constant $>1$; see §2.3). |
  | G1 GAP$_d$ centres, balanced scales | **Impossible** [proved]: unreachable in $\le t_R$ steps (max-gap lemma L3 vs $P_2\gg A^{t_R}$). |
  | G1 GAP$_d$ centres, top-heavy scales | **OPEN (G1′′)** — the one remaining mesoscopic candidate. Proved: $D_{\rm unif}(Y)\le C A^{6}$ and $\alpha\le A\Rightarrow d\le4.31\log A+O(1)$ (Thm G). A candidate family with $D_{\rm unif}(Y)\approx A^3$–$A^6$ and *heuristic* $\alpha\approx\lambda^{2.6}\ll A$ is analysed in §2.5; the $\alpha$ upper bound is **not proved** (Sidon union bound loses $\lambda^{2}$), so retention is **not refuted**. |
  | G2 multi-scale, dominant dyadic scales, per-scale random centres (full span) | **Impossible** [proved modulo RB]: $D_{\rm unif}(Y)=O(A^2)$ (Thm MS-R). Periodic scales: diagonal pools give only $D_{\rm unif}(Y)=O(A^4)$ (**borderline gap G2′**, log/$A$ factors); equal-span separated scales are Thm C. Interleaved periodic scales / tiny scales ($n_j\ll n/{\rm polylog}$) / localized random + periodic mixes: **gap** (reduces to G1′′ / $\ell\ll A$). |
  | G3 $D^*$ vs $D_{\rm unif}$ via concentration | **Impossible at $t_R$ scale** [proved, two-component split Thm D*]: $D^*\approx A^3$ by minimiser concentration would need a Sidon component $s\approx A^3$ with block size $B\le s^2\approx A^6$, contradicting $B\approx n_{t_R}\gg A^6$; the split regime gives $D^*\approx(sB)^{1/3}\gg A^3$ (overshoot) unless $s<1$. Numerics confirm the $(sB)^{1/3}$ law (factor $\le2.2$). Uniform-minimiser route $D_{\rm unif}\approx A^3$ is exactly G1′′. |

  **Retention is not refuted. No family reaching $t_R$ with $W\le N/(8A^2)$ is proved;
  the GAP top-heavy candidate of §2.5 is the precise remaining obstruction.**
- **Method:** elementary subset/transversal/span lemmas (§1, all proved here);
  pool-covering energy bounds; cluster alteration; GAP energy + large-deviation
  top-label computation; two-component minimiser split; small/moderate numerics
  (§5, records `-02/-03`). Quoted inputs are named at each use (RB/Chernoff forms
  from Track 2 Lemma RB; standard Chernoff only — no BSG/Freiman is used in any
  theorem labelled proved; where Freiman-type input would be needed it is listed
  as a gap, not assumed).
- **Evidence:** this note; `scripts/run_toys.py`, `scripts/run_dstar.py`,
  `scripts/run_crossover.py`, `scripts/analytic_scaling.py`, copied
  `scripts/capacity_core.py` (Track 2 copy) and `scripts/capacity_phase2.py`
  (overnight Phase-2 `capacity.py` copy); outputs in `results/`; records in
  `records/`; SHA-256 in `SHA256SUMS.txt`. No Lean was run.

Sources read first: `AGENTS.md`; Track 2 `INTERMEDIATE-D.md` (esp. §§2,4–6);
overnight `STATUS.md`; audit `STATUS.md` §H.3 (mesoscopic evasion of Chernoff).
Labels: **[Proved]** complete here; **[Proved modulo quoted]** Chernoff/RB forms
as in Track 2; **[Heuristic]** scaling/random-graph estimate, not proved;
**[Numerical]** finite computation.

---

## 0. Setup, classes, asymptotic regime

### 0.1 Notation (Track 2 conventions)

$F_0=[N]$, $F_{i+1}\subseteq\mathrm{Mid}^{\rm dist}(F_i)\subseteq\mathbb Z$,
$n_i=|F_i|$, $a_i=\alpha(G(F_i,F_{i+1}))\le A=C\lambda^3$, $\lambda=\log(2N)$,
$t_R=\lceil4\log_2(2A)\rceil$. $E(p)=\sum_s(p*p)(s)^2$ (ordered),
$W(F)=1/\min_pE(p)$, $D(p)=P_2/E(p)$, $D^*$ at an $E$-minimiser,
$D_{\rm unif}=D(p_u)$, $R_t=\max_s\#\{(x,y)\in F_t^2:x+y=s\}$.
Phase-2 (quoted, proved): $|F|\le W(F)\le|F+F|$, $W(X)\le4A^2|Y|$ for a cheap
step $X\to Y$. Retention (R) is defeated iff a cheap chain reaches $t_R$ with
$W(F_{t_R})\le N/(8A^2)$.

### 0.2 The mesoscopic classes

**$\mathcal M_{\rm eq}(\ell,k)$ (G1).** Source $X=\bigsqcup_{a=0}^{k-1}[s_a,s_a+\ell)$,
integer starts $s_a$ strictly increasing, $s_{a+1}-s_a\ge\ell$ (disjoint blocks),
$n=k\ell$. Target $Y\subseteq\mathrm{Mid}^{\rm dist}(X)$ is a union of intervals
(blocks) of lengths in $[\ell/4,4\ell]$, $|Y|\in[n/4,n/2]$, no backbone term
(a Bernoulli backbone is Track 2's $\mathcal H_{\rm gap}$, excluded here).
Centre subclasses for $S=\{s_a\}$:

- **(P) jittered periodic:** $s_a=aP+\varepsilon_a$, $\varepsilon_a\in[0,J]$,
  $P\ge4\ell$, $J\le P-\ell$. *Random jitter* subcase: $\varepsilon_a$ iid
  uniform $[0,J]$. $J=0$ is periodic.
- **(C) clustered:** $S$ partitioned into $C$ clusters, cluster $\alpha$ a
  jittered AP (period $P$, block length $\ell$, span $\sigma_\alpha\in[\sigma,2\sigma]$,
  duty $\ge1/8$), offsets $o_\alpha$ with **dissociated pair regions**:
  the midpoint intervals $\mathrm{Mid}(X_\alpha,X_\beta)$ for distinct unordered
  pairs $\{\alpha,\beta\}$ are pairwise disjoint.
- **(G) GAP$_d$ separated:** $s=\sum_{i=1}^d c_iP_i$, $0\le c_i<k_i$,
  $\prod k_i=k$, $P_1\ge4\ell$, $P_{i+1}>4\,\mathrm{diam}_{\le i}$ where
  $\mathrm{diam}_{\le i}=\sum_{j\le i}(k_j-1)P_j$. *Balanced:* $\min_i k_i\ge k^{1/d}/2$.
  *Top-heavy:* $k_d$ huge, $\prod_{i<d}k_i\le A^{t_R}/\ell$ (the only subcase
  not ruled out below).

**$\mathcal M_{\rm ms}$ (G2).** $X$ is a disjoint union over dyadic scales
$\ell_j=2^j\ell_0$ of equal-block sub-unions $X_j$ ($k_j$ blocks, $n_j=k_j\ell_j$),
each scale's centres in one of the subclasses above; $Y$ is scale-matched
(blocks at scale $j$ have length $\asymp\ell_j$). *Dominant* scales:
$n_j\ge n/{\rm polylog}$ for all $j$ with $n_j>0$.

In all cases $X$ is a layer $F_i$, $i\le t_R$, of a chain from $F_0=[N]$
whenever reachability (L3) is invoked; abstract one-step statements say so.

### 0.3 Asymptotic regime

All impossibility theorems are for $N$ large in the sense: $\lambda$ large enough
that (a) $A^{t_R}\ll N$ (take $\lambda\ge\lambda_0$; $\lambda_0=5120$ suffices
numerically, `results/analytic.md`: $\log_{10}A^{t_R}=1691<2224=\log_{10}N$),
(b) $n_i\ge N4^{-t_R}\gg A^{14}$ for $i\le t_R$ (so $k=n/\ell\gg A^{100}$ when
$\ell\le4A$), (c) $t_R\log A\ll\lambda$. These hold eventually as $\lambda\to\infty$
since $t_R=O(\log\lambda)$, $\log A=3\log\lambda$. At moderate $\lambda$
(e.g. $\lambda\le1280$) several bounds are vacuous — this is the same
asymptotic stance as Track 2 and is flagged where it matters.

---

## 1. Elementary lemmas (all proved here)

**L1 (subset energy).** *Let $\alpha(G(X,Y))\le A$, $|Y|\le n/2$, $n=|X|$.
For every $S\subseteq X$ with $|S|\ge2A$,
$D_{\rm unif}(S)\le 2A^2n/|S|$. In particular $D_{\rm unif}(X)\le2A^2$, and
$\alpha(G(X,Y))\ge\sqrt{D_{\rm unif}(S)|S|/(2n)}$ for every $S$.*
*Proof.* Turán on $S$: $\bar d_S\ge|S|/A-1$, edges$_S\ge|S|(|S|-A)/2A$.
$\sum_{y\in Y}r_S^{\rm un}(y)={\rm edges}_S$; Cauchy over $|Y|\le n/2$ labels,
$\sum_s r_S^{\rm ord}(s)^2\ge4\sum_y r_S^{\rm un}(y)^2\ge 8\,{\rm edges}_S^2/n$.
$D_{\rm unif}(S)=|S|^3/\sum r_S^2\le A^2n|S|/(2(|S|-A)^2)\le2A^2n/|S|$. ∎
[Proved. This is the Tracking-2 Lemma 0.2 strengthened to all subsets;
it already forbids $D_{\rm unif}\approx A^3$ for any *source* layer.]

**L2 (transversal partition + window energy).** *Let $X\in\mathcal M_{\rm eq}(\ell,k)$,
$T_r=\{s_a+r:a\}$, $0\le r<\ell$ (so $X=\bigsqcup_rT_r$), and
$M_y=\#\{(a,b),a\ne b:s_a+s_b\in(2y-2\ell,2y]\}$ (ordered). If
$\alpha(G(X,Y))\le A$ then $\sum_{y\in Y}M_y\ge\ell k(k/A-1)$ (for $k>A$), and
$\sum_{y\in\mathbb Z}M_y^2\le32\,k^3\ell/D_{\rm unif}(X)$.*
*Proof.* $\alpha(T_r)\le A\Rightarrow$ edges$(T_r)\ge k(k/A-1)/2$ (Turán).
$\sum_r$edges$(T_r)=\sum_{a<b}|Y\cap((s_a+s_b)/2+[0,\ell))|\le\frac12\sum_YM_y$
(ordered count; odd sums only increase $M_y$). For the second bound, let
$r_X$ be ordered sum counts of $X$, $W_y^+=[2y-\ell,2y]$, $W_y^{++}=[2y,2y+\ell]$.
A pair with $\sigma=s_a+s_b\in(2y-2\ell,2y-\ell]$ contributes
$\sum_{s\in W_y^+}t_{ab}(s)\ge\ell^2/4$ (triangular profile, minimum at the
endpoints of the $\sigma$-range; $\ell\ge4$ assumed, constants generous),
and similarly for the right half with $W_y^{++}$. Hence
$M_y\le(4/\ell^2)(S_y+S'_y)$ with $S_y=\sum_{W_y^+}r_X$ etc.
Cauchy + each $s$ in $\le\ell/2+1$ windows gives
$\sum_yS_y^2\le\ell^2\sum_sr_X(s)^2=\ell^2n^3/D_{\rm unif}(X)$, and the claim
follows with constant $32$. ∎ [Proved; constants loose.]

**L3 (gap/span preservation in chains).** *Let $L_i$ be the maximum gap
(distance between consecutive points of $F_i$, including tails to the span
ends) in a cheap chain. Then $L_{i+1}\le(A+1)L_i$, $L_i\le(A+1)^i$, and
${\rm span}(F_i)\ge N-2A(A+1)^i$. Hence ${\rm span}(F_{t_R})\ge N/2$ in the
regime of §0.3.*
*Proof.* A gap $J$ of $F_{i+1}$ (no $F_{i+1}$ points) has $F_i\cap J$
independent (midpoints stay in $J$), so $|F_i\cap J|\le A$; points of $F_i$
are $\le L_i$-spaced, so $|J|\le(A+1)L_i$. Left/right trim: points of $F_i$
outside ${\rm span}(F_{i+1})$ on each side are independent (midpoints stay
outside), hence $\le A$ points, lying in a segment of length $\le AL_i$;
sum over $i\le t_R$. ∎ [Proved. Audit §H.3 net lemma in gap-length form.]

**L4 (cluster alteration).** *Let $X=\bigsqcup_{\alpha=1}^CX_\alpha$,
$|X_\alpha|=n_c$ all $\alpha$, with $\mathrm{Mid}(X_\alpha,X_\beta)$ pairwise
disjoint over unordered pairs (dissociated pair regions). For any $Y$ with
$|Y|\le n/2$, $\alpha(G(X,Y))\ge C/2$.*
*Proof.* Pick one uniform random point per cluster. For pair
$(\alpha,\beta)$ it is bad (midpoint in $Y$) with probability
$\le|Y_{\alpha\beta}|/n_c$ (each label $z$ has $\le n_c$ representing pairs).
$\mathbb E[\#\text{bad}]=\sum_{\alpha<\beta}|Y_{\alpha\beta}|/n_c\le|Y|/n_c\le C/2$
(disjoint regions). Delete one cluster per bad pair: $\ge C-\#\text{bad}$
clusters survive with no bad pair; expectation $\ge C/2$ gives a choice. ∎ [Proved.]

**L5 (free-interval transversal, periodic).** *Let $X$ be periodic
($s_a=aP$, length $\ell$ blocks), $F=|Y\cap(\bigcup_a[s_a,s_a+\ell))|/(k\ell)\le1/2$.
Then $\alpha(G(X,Y))\ge c/F$ with $c=1/2$ up to $O(1/k)$ terms; for uniformly
aligned nested $Y$ (same proper subinterval $J_0$ in every block)
$\alpha\ge k/2$.*
*Proof.* $M_r=\{m:mP+r\in Y\}$, $\sum_r|M_r|\le Fk\ell$; some $r$ has
$|M_r|\le Fk$ in $[0,2k]$. Its longest free run has length
$\ge(2k-Fk)/(Fk+1)\gtrsim2/F$; even indices in the run with offset $r$ have
all pair midpoints in block columns at offset $r\notin Y$ (parity restriction
keeps midpoints in columns, avoiding gap-$Y$). Uniform alignment is Track 2
§4.1. ∎ [Proved.]

**L6 (pool covering).** *(a) Periodic/jittered (P): $D_{\rm unif}(Y)\le16(1+(J+\ell_Y)/\ell)$
for any $Y\subseteq\mathrm{Mid}(X)$. In particular $J=0\Rightarrow D_{\rm unif}(Y)\le64$.*
*(b) Clustered (C), duty $\ge1/8$ per cluster: $D_{\rm unif}(Y)\le16C^3$.*
*(c) GAP$_d$ separated (G): $D_{\rm unif}(Y)\le40\cdot4^d$ (for
$\ell_Y\le4\ell$; in general $D_{\rm unif}(Y)=O(4^d\ell_Y/\ell)$).*
*Proof.* (a) $Y+Y$ is covered by intervals at index sums $0..4k$, length
$\le2J+2\ell_Y+2\ell$; $|Y+Y|\le4k(\cdots)$, divide by $|Y|\ge k\ell/4$.
(b) $Y+Y$ covered by $\approx C^4/8$ region-pair intervals of length
$\le4\sigma_{\max}\le32n_c$; $|Y+Y|\le4C^3n$, divide by $|Y|\ge n/4$.
(c) $Y$ is covered by $\le|2S|\le2^dk$ pool intervals of length $\le\ell_Y$;
$Y+Y$ by $\le|4S|\le4^dk$ intervals of length $\le2\ell_Y+2\ell\le10\ell$
($\ell_Y\le4\ell$); $|Y+Y|\le40\cdot4^dk\ell$, divide by $|Y|\ge k\ell/4$. ∎ [Proved.]

**L7 (duty bound, Track 2 Lemma 0.3).** $D_{\rm unif}(F)\le2\,{\rm span}(F)/|F|$. ∎

---

## 2. G1: adversarial alignment at $\ell\approx A$, $k\gg A$

### 2.1 Periodic and random-jitter (P)

**Thm J.** *In $\mathcal M_{\rm eq}$-(P) with random jitter,
$\varepsilon_a$ iid uniform $[0,J]$: $D_{\rm unif}(X)\ge c\min(J/\ell,k^{1/2})$
whp ($c$ absolute), hence $\alpha\le A\Rightarrow J/\ell=O(A^2)$ and
$D_{\rm unif}(Y)=O(A^2)$ for every admissible $Y$.*
*Proof sketch.* Whp $\max_yM_y\le C(k\ell/(J+\ell)+\log k)$ (Chernoff per
index-sum window + union bound; needs $k\ell/J\gg\log k$, true since
$J\le P$ and $k$ superpolynomial). Then
$\sum r_X^2\le2\ell^2\sum M_y^2\le2\ell^2\max M_y\sum M_y=O(k^3\ell^3/(J/\ell))$,
i.e. $D_{\rm unif}(X)\ge cJ/\ell$ for $J\gtrsim\ell$ (and $\ge c$ for $J\lesssim\ell$).
L1 gives $J/\ell=O(A^2)$; L6(a) gives $D_{\rm unif}(Y)=O(1+J/\ell_Y)=O(A^2)$. ∎
**[Proved modulo quoted Chernoff.]** Numerics: $D_{\rm unif}(X)=2.25,3.32,5.56$
at $J/\ell=0,1,3$ and $D_{\rm unif}(Y)$ growing likewise (§5) — consistent.

*Adversarial jitter (gap G1′).* If $\varepsilon_a$ takes only $q$ values,
$D_{\rm unif}(X)\approx q$ (energy heuristic: $\varepsilon$-sum collision
probability $\approx1/q$) and L6(a) with $J$ replaced by the $q$-value sumset
gives $D_{\rm unif}(Y)=O(q^3)$; $\alpha\le A$ only forces $q=O(A^2)$, i.e.
$D_{\rm unif}(Y)=O(A^6)$ — **not closed**. Concentrated jitter is a union of
$q$ interleaved APs; closing it needs the GAP analysis of §2.4 with
$d=\log_2q$ and non-separated scales (see G1′′).

### 2.2 Random-position centres

**Thm R.** *If centres are random (even spread over the span) at duty
$\delta$, then $D_{\rm unif}(X)\approx1.5/\delta$ [proved modulo RB energy
estimate, Track 2 §5.B(i)], so $\alpha\le A\Rightarrow\delta\gtrsim A^{-2}$ by
L1, and $D_{\rm unif}(Y)\le2/\delta_Y=O(A^2)$ by L7+L3 ($\delta_Y\asymp\delta$).* ∎
**[Proved modulo quoted RB.]** Toy: duty $1/16$ gives $D_{\rm unif}(X)=15.2$,
$\alpha_{lb}=189$ (§5).

### 2.3 Dissociated clusters (C)

Abstract one step: L4+L6(b) give $\alpha\ge C/2$ and $D_{\rm unif}(Y)\le16C^3$,
i.e. $D_{\rm unif}(Y)\le128\alpha^3$ — the constant $128$ does **not** exclude
$D_{\rm unif}(Y)\approx A^3$ at $\alpha\approx A$ (honest limitation of the
abstract argument).

**Thm C (in-chain).** *In $\mathcal M_{\rm eq}$-(C) with equal-ish cluster spans
$\sigma_\alpha\in[\sigma,2\sigma]$, occurring as a layer $F_i$, $i\le t_R$, of a
cheap chain: $C\le7$ for large $\lambda$, hence $D_{\rm unif}(Y)=O(1)$ for the
next layer.*
*Proof.* Sorted clusters: inter-cluster gaps are $F_i$-gaps, $\le L_i\le A^{t_R}$
(L3); $\sum\sigma_\alpha\ge{\rm span}-CL_i$ gives $\sigma\ge{\rm span}/(2C)-L_i/2$.
Dissociated pair regions (length $\ge\sigma$) with centres in an interval of
length ${\rm span}$: $C(C+1)/2\cdot\sigma\le{\rm span}+\sigma$, i.e.
$\sigma\le3\,{\rm span}/C^2$. Hence $C-C^2L_i/{\rm span}\le6$; with $C\le2A$ (L4)
and $A^{t_R+2}\ll N$ (§0.3), $C\le7$. L6(b) concludes. ∎ [Proved under the
equal-span assumption; unequal spans are gap G1′′′ in §6.]

### 2.4 GAP$_d$ separated centres (G): energy, top labels, balanced case

For (G), distinct centre sums $\sigma\in2S$ are $\ge2\ell$-separated
($P_1\ge4\ell$ + superincreasing scales), so sum intervals are disjoint and,
with $f(k)=k^3/(2\sum_{j<k}j^2+k^2)\in[4/3,3/2]$,
$D_{\rm unif}(X)=f(\ell)\prod_if(k_i)\le(3/2)^{d+1}$ and $\ge(4/3)^{d+1}$
(exact product computation as in §1 notes; triangular profiles coincide
per $\sigma$). Hence $\alpha\le A\Rightarrow(4/3)^{d+1}\le D_{\rm unif}(X)\le2A^2$
(L1), i.e. $d\le6.9\log A+O(1)$.

*Top-label necessary condition.* $M_y$ for $y$ in the pool interval of
$\sigma$ is $\asymp m_\sigma=\prod_i\mu_i(\sigma_i)$,
$\mu_i(t)=\min(t+1,2k_i-1-t)$. $\sum_{y\in Y}M_y$ is maximised by taking $Y$
on the largest $m_\sigma$ labels. Writing $m_\sigma=k\prod_i(1-x_i)$,
$x_i\in[0,1]$ uniform, $E_i=-\log(1-x_i)\sim\mathrm{Exp}(1)$:
the top $k/3$ values of $\sigma$ have $\sum E_i\le t^*$ with
$\Pr(\sum E_i\le t^*)\approx2^{-d}$, i.e. $t^*/d\to x^*$ with
$I(x^*)=\log2$, $x^*=0.2320$ (`results/analytic.md`), so
$\sum_{\rm top}M_y\asymp k^2\ell e^{-t^*}$. L2 requires
$\sum_YM_y\ge\ell k(k/A-1)$, hence $e^{-t^*}\gtrsim1/A$, $t^*\lesssim\log A$,
$$d\le4.31\log A+O(1)\qquad\text{(necessary for }\alpha\le A\text{).}$$
[Proved modulo standard Chernoff bound
$\Pr(\sum E_i\le t)\le\exp(-dI(t/d))$ via $\mathbb Ee^{-\theta E}=1/(1+\theta)$,
applied to the explicit $m_\sigma$; the matching lower bound for
$\sum_{\rm top}$ is a volume-integral estimate, constants absorbed in $O(1)$.]

**Thm G.** *For (G) with $\alpha\le A$: $d\le4.31\log A+O(1)$ and
$D_{\rm unif}(Y)\le40\cdot4^d\le C A^{6.0}$ ($k_i\ge8$) resp. $CA^{6.9}$ in
general (L6(c)). Balanced (G) ($\min k_i\ge k^{1/d}/2$) cannot occur as a
chain layer $i\le t_R$ at all: its maximum gap is $\ge\frac34P_2>3k_1P_1$
with $k_1\ge k^{1/d}/2=\exp(\lambda/(O(\log\lambda)))\gg A^{t_R}/\ell$,
contradicting L3.* [Proved as stated; $A^{6}$–$A^{6.9}$ does **not** exclude
$A^3$ — see §2.5.]

### 2.5 The remaining candidate: top-heavy GAP + fractal target (G1′′)

Take (G) top-heavy: $k_1,\dots,k_{d-1}\approx\exp(O((\log\lambda)^2))$
(gap-lemma legal: all $P_i\le A^{t_R}$), $k_d\approx k/\prod_{i<d}k_i$ huge,
$d\approx2.16\log A$ (so $4^d\approx A^3$) at the final step
($n_X\approx N/A^8$, ${\rm span}\approx N$ by taking $P_d\approx N/k_d$).
Target $Y$: density $\approx1/3$ on *top* pool labels
($m_\sigma\gtrsim kA^{-0.52}$) **plus** at every tile scale (partition of the
GAP box into sub-boxes) density $\gtrsim(\log\text{-factors})/A$ on the
top-within-tile labels (*fractal allocation*). Accounting [heuristic]:
top measure $\approx n_XA^{-0.47}$ at the coarsest scale, $\approx n_X/{\rm polylog}$
summed over scales — budget $|Y|\approx n_X/3$ is ample;
$D_{\rm unif}(Y)\approx3\cdot4^d\approx A^3$ (saturated sumset in the
$4S$ box); $W(Y)\approx n_YD_{\rm unif}(Y)\approx N/A^5\ll N/(8A^2)$.
Hit probability per pair midpoint (random-graph heuristic):
$p\approx A^{-0.52}/3$ from the top region plus $\gtrsim\lambda/A$ from
tile-scale allocations on concentrated subsets, giving
$\alpha\approx A^{0.52}\log k\approx\lambda^{2.6}\ll A$.

**Why this is not a refutation:** the $\alpha$ upper bound is heuristic.
The Sidon+union-bound proof (Track 2 (HIT) method) needs
$t\gg\lambda/q_{\rm eff}$ with $q_{\rm eff}\approx A^{-0.52}$, giving only
$\alpha\le O((\lambda/q_{\rm eff})^2)\approx\lambda^{5.1}\gg A$ — insufficient
by $\lambda^{2.1}$. A multiscale tile/Janson proof is sketched by the
allocation above but **not completed here**; corner sub-boxes at every
scale must be handled simultaneously, and the constants in $p\gtrsim\lambda/A$
vs $\alpha\approx(2/p)\log n$ are exactly borderline (factor $\approx2$).
Toy GAP$_2$ numerics (§5) show the tradeoff qualitatively: top-concentrated
$Y$ collapses $D_{\rm unif}(Y)$ to $3.19$ and $\alpha_{lb}$ jumps to $192$
via the gap lemma; pool-random $Y$ has $D_{\rm unif}(Y)=12.4$, $\alpha_{lb}=129$.

**G1′′ (precise open statement).** *Let $X$ be top-heavy GAP$_d$-separated,
$d=\lfloor2.16\log A\rfloor$, $\ell\approx A$, $k=n/\ell$ as in §0.3, span
$\approx N$. Either there exists $Y\subseteq\mathrm{Mid}(X)$,
$|Y|\in[n/4,n/2]$, block union with comparable blocks, with
$\alpha(G(X,Y))\le A$ and $D_{\rm unif}(Y)\ge cA^3$ (then retention is
refuted at the final step, subject to reachability of $X$), or every such
$Y$ has $\alpha>A$ or $D_{\rm unif}(Y)\ll A^3$. Reachability of $X$ itself
($d$ doubling per step via pools, gap-lemma legal top-heavy scales) is
plausible but also unproved.* This is the sharpest remaining form of G1.

### 2.6 Edge lengths $\ell\ll A$ and $\ell\gg A^2$

- $\ell\ll A$: L1/L2 are $\ell$-independent in their conclusions
  ($D_{\rm unif}(X)=O(A^2)$ for any cheap source, any $\ell$). Dissociated
  subfamilies of centres of size $k'$ give $\alpha\gtrsim k'^2/k$ (edges in
  the subfamily $\le|Y|\cdot O(\ell)$); greedy Sidon extraction gives
  $k'\ge k^{1/3}$, which only contradicts $\alpha\le A$ when
  $k^{2/3}\gg Ak$, i.e. never — closing $\ell\ll A$ needs a sharp
  energy$\Rightarrow$structure extraction (Freiman-type) not used here.
  **Gap G1′(ℓ≪A).**
- $\ell\gg A^2$ fixed: at layer $i$, duty $\delta_i\le2^{-i}$ and max gap
  $\le A^i$ (L3) force average gap $\ell/\delta_i\lesssim A^i$ on the
  relevant scales, i.e. effectively $\ell\lesssim(A/2)^i$; at $i\approx t_R$
  this is the same $\ell\approx A$ analysis with $A$ replaced by the
  layer scale. Fixed $\ell\gg A^2$ with $k\gg A$ and $i$ small violates
  L3+duty directly. No new phenomenon; stated for completeness.

---

## 3. G2: multi-scale inhomogeneous covering

**Thm MS-R (random scales, full span).** *In $\mathcal M_{\rm ms}$ with
dominant scales, suppose every scale with $n_j>0$ has random centres spread
over $\asymp{\rm span}$ (equivalently the union $X$ is random-like of duty
$\delta=n/{\rm span}$). Then $D_{\rm unif}(X)\asymp1/\delta$ [modulo RB
max-representation estimate: $\max_s r_X(s)\le C\delta n$ whp since
$\delta^2{\rm span}\gg\log{\rm span}$, and $|X+X|\le2\,{\rm span}$], so
$\alpha\le A\Rightarrow\delta\ge3/(4A^2)$ by L1, and
$D_{\rm unif}(Y)\le2\,{\rm span}_Y/|Y|=O(A^2)$ by L7+L3.*
*Proof.* As stated; the multi-scale structure only enters through
$\delta^2{\rm span}\gg\log{\rm span}$ for the RB estimate (true since
$\delta\ge4^{-t_R}$ and ${\rm span}\asymp N$ in the regime of §0.3) and
through cross-scale pair sums, whose total contribution is absorbed in
the max-representation bound. ∎ [Proved modulo quoted RB.]
*Variant with random mass $\ge n/2$ and random span $\ge{\rm span}/2$:*
apply the same argument to $R$ in place of $X$:
$D_{\rm unif}(R)\asymp1/\delta_R$, L1 gives $\delta_R\ge3n_R/(4A^2n)\ge3/(8A^2)$,
and $\delta\ge\delta_R\cdot({\rm span}_R/{\rm span})\cdot(n_R/n_R)\ge c/A^2$
since ${\rm span}_R\asymp{\rm span}$; conclude $D_{\rm unif}(Y)=O(A^2)$ as above.
Localized random scales (${\rm span}_R\ll{\rm span}$) with dominant periodic
remainder are **not** covered (cross pools, gap (i) below). ∎

**Periodic scales (diagonal pools).** *If scale $j$ is periodic+jitter,
L2 applied inside $X_j$ forces $|Y\cap\mathrm{Mid}(X_j,X_j)|\ge n_j/(2A)$,
and L6(a) applied to $Y_j:=Y\cap\mathrm{Mid}(X_j,X_j)$ gives
$D_{\rm unif}(Y_j)=O(1+J_j/\ell_j)$. Hence (pointwise $r_Y\ge r_{Y_j}$)*
$$\textstyle\sum_sr_Y(s)^2\ge\max_j |Y_j|^3/D_{\rm unif}(Y_j)
\;\Rightarrow\;D_{\rm unif}(Y)=O\!\big(A^3J^3\max_j(1+J_j/\ell_j)\big)$$
*using $\max_jn_j\ge n/J$ (dominant scales) and $J_j/\ell_j=O(A^2n/n_j)$ (L1).
With $J\le\lambda/\log2$ this is $O(A^3\lambda^3)=O(A^4)$ — **borderline,
not $\ll A^3$** (gap G2′: the diagonal-pool allocation bound loses the
factor $A$ in $|Y_j|\ge n_j/(2A)$; closing it needs cross-pool allocation
counting). Separated-span periodic scales with **equal** spans are Thm C
($C\le7$ in-chain, $D_{\rm unif}(Y)=O(1)$); dyadic spans $\sigma_j$ varying
by $2^j$ fall under the diagonal bound above, not Thm C.* [Proved as stated.]

**Convolution peaks (uniform mixture).** For scales $j$ with duties
$\delta_j$ and spans $S_j$: $\sum_sr_X(s)^2\ge\sum_j\sum_sr_{jj}(s)^2$
(pointwise $r_X\ge r_{jj}$), i.e.
$D_{\rm unif}(X)\le\big[\sum_j(n_j/n)^3/D_j\big]^{-1}$ weighted-harmonic —
the *densest* (largest $n_j^3/D_j$) scale controls the bound, as Track 2
§4.3 predicted. Cross-scale terms only increase $\sum r^2$ (decrease $D$).
Numerics: three periodic scales alone have $D_{\rm unif}=2.23,2.24,2.13$
but the union has $6.78$ (cross terms dilute, not concentrate, at toy
scale — §5); $\alpha_{lb}=227$ for nested target.

**Remaining G2 gaps:** (i) interleaved periodic scales over a common span
(= GAP-like, reduces to G1′′) and localized-random + periodic mixes
(cross pools); (i′) periodic scales in general: diagonal-pool bound
$O(A^4)$ does not exclude $D_{\rm unif}(Y)\approx A^3$ (gap G2′, factor
$A\,{\rm polylog}$); (ii) tiny scales $n_j\ll n/{\rm polylog}$
(= G1′(ℓ≪A) with $\ell_j$ the tiny block length: L1 per scale gives
$D_j\le2A^2n/n_j\gg A^2$, no contradiction; a tiny scale can be dissociated
only if $k_j=O(A^2n/n_j)$, i.e. $n_j=O(A^2\ell_j n/n_j)$ — circular, needs
the extraction lemma of G1′).

---

## 4. G3: $D^*$ vs $D_{\rm unif}$

**Lemma.** $D^*\ge D_{\rm unif}$ always. *Proof:* $E^*\le E(p_u)$ and
$P_2^*\ge1/n$. ∎ [Proved.] So intermediate $D^*$ with small $D_{\rm unif}$
requires a concentrated minimiser; with $D_{\rm unif}\approx A^3$ it
requires a uniform-like minimiser (G1′′ final layer).

**Thm D\* (two-component split).** *Let $F=B\sqcup S$ with $B$ an interval,
$|B|=B$, $S$ Sidon, $|S|=s$, sum regions of $B+B$, $B+S$, $S+S$ disjoint
(e.g. $\mathrm{dist}(B,S)\gg B+\mathrm{span}(S)$ with $S$ $2B$-separated).
Then $D^*(F)=\Theta(\min(s,(sB)^{1/3}))$ (absolute constants, factor $\le3$
in numerics).*
*Proof sketch.* Disjoint sum regions $\Rightarrow$
$E(w)=w^4E_S+(1-w)^4E_B+O(\text{cross})$ for mass $w$ on $S$ (uniform
within components is optimal up to $O(1)$ factors: $E_S=\Theta(s^{-2})$,
$E_B=\Theta(B^{-1})$). Minimising in $w$ gives
$E^*\asymp(E_S^{-1/3}+E_B^{-1/3})^{-3}$ and
$P_2^*\asymp w^2/s+(1-w)^2/B$; evaluating the two regimes
$B\lesssim s^2$ (mass on $S$, $D^*\asymp s$) and $B\gtrsim s^2$
($w\asymp(s^2/B)^{1/3}$, $D^*\asymp(sB)^{1/3}$) gives the claim. ∎
[Proved modulo disjointness + within-component uniformity up to $O(1)$;
cross-term assumption stated.]

**Corollary (concentration route impossible at $t_R$).** *$D^*\approx A^3$
via concentration at a layer with a dense component $B\asymp n_i$,
$i\le t_R$, is impossible:* regime 1 needs $s\approx A^3$ and
$B\lesssim s^2\approx A^6$, but $B\gtrsim N4^{-t_R}\ge N/(256A^8)\gg A^6$
for large $\lambda$ (`results/analytic.md`: $\log_{10}(B_{\min}/A^6)=2065$
at $\lambda=5120$); regime 2 needs $s\approx A^9/B\le A^{17}/N\ll1$.
Hence $D^*\approx A^3$ at $t_R$ forces $D_{\rm unif}\approx A^3$ with
uniform-like minimiser — exactly the G1′′ final-layer question. ∎

Numerics (§5, records `-03`): $D_{\rm cand}$ (Phase-2 optimizer,
$c_{\min}\ge0.978$, i.e. $E$ certified within factor $\le1.25$ of optimal
via $W_{\rm upper}=W_{\rm lower}/c^4$) gives
$D_{\rm cand}/D_{\rm unif}=1.34$–$1.71$ for periodic/random/clustered/GAP
families (minimiser spreads, effective support $60$–$80\%$ of $n$), but
$2.5$–$27$ for block+Sidon, tracking $\min(s,(sB)^{1/3})$:
$(B,s)=(800,25)$: predicted $(sB)^{1/3}=27.1$, observed $31.1$;
$(800,60)$: $36.3$ vs $50.8$; $(120,25)$: $14.4$ vs $21.8$;
$(30,25)$ (regime 1): $s/2=12.5$ vs $18.3$. All within factor $2.2$.

---

## 5. Numerics (scaling only; $\lambda\approx12$, literal $A\gg n$)

Full tables: `results/toys.md`, `results/dstar.md`, `results/crossover.json`,
`results/analytic.md`; records `-02/-03`. $\alpha_{lb}$ is a *found,
verified* independent set (rigorous lower bound), never an upper bound.

- **Periodic:** aligned nested $\alpha_{lb}=146$ (transversal $r=0$ alone:
  $48=k$, as L5 predicts); random-interval nested $\alpha_{lb}=50$
  (transversal $30$); micro random-subset $\alpha_{lb}=44$ (best case;
  still $\alpha_{lb}/\ell=2.75$). $D_{\rm unif}(Y)\in[2.2,7.1]$ throughout —
  periodic pools force small $D$ (L6a).
- **Jitter:** $D_{\rm unif}(X)=2.25\to3.32\to5.56$ and
  $D_{\rm unif}(Y)=5.59\to8.07\to13.23$ as $J/\ell=0,1,3$ (nested randint):
  $D\asymp1+J/\ell$ as Thm J predicts; $\alpha_{lb}\ge86$ in all jitter cases.
- **Random positions** (duty $1/16$): $D_{\rm unif}(X)=15.19\approx1.5/\delta$,
  $\alpha_{lb}=189$.
- **Clusters:** $C=4$, $\phi_{\rm intra}=0.15$: $\alpha_{lb}=269$,
  $D_{\rm unif}(Y)=26.6$; $\phi=0.5$: $\alpha_{lb}=127$, $D_{\rm unif}(Y)=33.4$.
  Less intra allocation $\Rightarrow$ larger $\alpha_{lb}$ (intra hitting
  is load-bearing, cf. L4/L5). $D_{\rm unif}(Y)$ grows with $C$ but far
  below $C^3$ at toy sizes ($C=2\to4$: $12.6\to33.4$ at $\phi=0.5$).
- **GAP$_2$ toy:** pool-TOP $Y$: $D_{\rm unif}(Y)=3.19$ (energy concentrated)
  but $\alpha_{lb}=192$ by the gap lemma (exact gap count) — the
  top-concentration tradeoff in one line. Pool-random: $D_{\rm unif}(Y)=12.38$,
  $\alpha_{lb}=129$. Nested randint: $7.33$, $\alpha_{lb}=79$.
- **Multi-scale toy** (scales $8/32/128$): $D_{\rm unif}(X)=6.78$ vs
  per-scale $2.23,2.24,2.13$; nested target $\alpha_{lb}=227$.
- **$D^*$ small families:** see §4 (ratios $1.34$–$1.71$ spread vs
  $2.5$–$27$ concentrated, $(sB)^{1/3}$ law verified).

No toy has $\alpha_{lb}$ small in units of $\ell$ (minimum $2.75\ell$);
no $D_{\rm unif}(Y)$ approaches toy-$A^3$ scaling. This is *evidence*,
not proof, and toy $\lambda$ is far from literal (§0.3).

---

## 6. Remaining gaps (precise)

- **G1′′ (main).** Top-heavy GAP$_d$-separated centres at $\ell\approx A$
  with fractal target $Y$ (§2.5): $\alpha$ upper bound unproved
  (Sidon union bound insufficient by $\lambda^{2.1}$; multiscale tile
  proof incomplete, constants borderline). Reachability of the top-heavy
  source in $\le t_R$ steps also unproved (dimension doubling + gap-lemma
  legal scales are consistent but no step-by-step $\alpha$ proof exists).
- **G1′(ℓ≪A).** Point-like blocks: needs sharp energy$\Rightarrow$structure
  extraction for centre sets (greedy Sidon $k^{1/3}$ insufficient).
- **G1′′′.** Unequal cluster spans in Thm C ($\sigma_\alpha$ varying
  wildly): dissociation counting then uses $\sigma_{\min}$ and the
  conclusion $C\le7$ can fail for mixed tiny/huge clusters (huge clusters
  are few by L4-type counting on the huge subfamily; tiny clusters are
  handled by L1 subset energy — the combination is not written out).
- **G2′/G2 tiny/interleaved/localized-mix scales:** as in §3 (periodic
  diagonal bound $O(A^4)$ borderline; interleaved/tiny/localized mixes open).
- **G4 (sparse hosts), G5 (sufficiency $q\in[\lambda^{-2},\lambda^{-1/2}]$):**
  unchanged from Track 2; out of scope here.

Nothing here proves retention (R) for arbitrary chains, and nothing
refutes it. The mesoscopic class is closed **except** G1′′ (and its
$\ell\ll A$ / tiny-scale variants).

## 7. Evidence, reproduction, limitations

- **Scripts (unique):** `scripts/run_toys.py`, `scripts/run_dstar.py`,
  `scripts/run_crossover.py`, `scripts/analytic_scaling.py`,
  `scripts/meso_families.py`, `scripts/alpha_search.py`; copied
  `scripts/capacity_core.py` (from Track 2, attribution header retained)
  and `scripts/capacity_phase2.py` (copy of overnight Phase-2
  `scripts/capacity.py`, unedited). Originals not modified.
- **Reproduce** (workdir = this folder; Python 3.11.9, NumPy 2.4.6,
  SciPy 1.16.3; seeds `20261215`):
  `python scripts\run_toys.py` (~2 min),
  `python scripts\run_dstar.py` (~3 min),
  `python scripts\run_crossover.py` (~1 min),
  `python scripts\analytic_scaling.py` (seconds).
- **Limitations:** integer-pool restriction; $\alpha$ upper bounds only
  via quoted RANDOM-type arguments in the candidate analysis (labelled
  heuristic there); $D_{\rm cand}$ heuristic except where $c_{\min}\approx1$
  certifies $E$ (Phase-2 exact bracket); toy $\lambda\approx12$ (no
  literal threshold); asymptotic regime §0.3 needs $\lambda$ large
  ($\gtrsim5000$ for the span bound as stated — the theorems are
  $\exists N_0$ statements as in Track 2).
- **Suggested INDEX rows** (index not modified — task scope is this folder;
  coordinator to register):
  `2026-12-15-round2-mesoscopic-01 | round2-mesoscopic | G1/G2 adversarial alignment + multiscale | verdict: impossibility for jittered/clustered/balanced-GAP/random classes (proved/modulo Chernoff-RB); top-heavy GAP candidate open G1'' | MESOSCOPIC.md | G1'' multiscale tile alpha proof or refutation`;
  `...-02 | mesoscopic toys | numerical | run_toys.py`;
  `...-03 | D* vs D_unif small + crossover | numerical | run_dstar.py, run_crossover.py`.
