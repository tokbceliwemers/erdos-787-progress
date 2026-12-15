# Round 3 Track R3-D: G1′′ (top-heavy GAP_d candidate) — α upper bound or impossibility

- **ID / date / investigator / track:** `2026-12-15-round3-g1pp-01` (main note;
  numerics `-02` toys v1, `-03` toys v2/W-bracket in `records/`) / 2026-12-15 /
  R3-D subagent / `experiments/next-2026-12-15/round3-g1pp/` (only place written).
- **Exact claim / scope:** One-step transition $X\to Y$ of MESOSCOPIC.md §2.5:
  $X$ top-heavy GAP$_d$-separated, $\ell\approx A$, $d=\lfloor2.16\log A\rfloor$
  ($\log$ natural; $A=C\lambda^3$, $\lambda=\log(2N)$), span $\approx N$,
  $n_X\approx N/A^8$ at the final step ($t_R=\lceil4\log_2(2A)\rceil$);
  $Y\subseteq\mathrm{Mid}^{\rm dist}(X)$, $|Y|\in[n/4,n/2]$, block union with
  block lengths in $[\ell/4,4\ell]$ (MESOSCOPIC §0.2). Question: is there such
  $Y$ with $\alpha(G(X,Y))\le A$ and $D_{\rm unif}(Y)\ge cA^3$ (then
  $W(Y)\approx N/A^5\ll N/(8A^2)$, retention (R) refuted at the final step,
  subject to reachability of $X$), or is $\alpha>A$ forced for every such $Y$?
  Reachability of $X$ in $\le t_R$ cheap steps from $[N]$ is separate and
  remains open (§6); this note is the one-step $\alpha$/$D$/$W$ question.
- **Verdict:**

  | Object | Verdict |
  |---|---|
  | Literal MESO §2.5 allocation (global top + *cube*-tile fractal + uniform base) | **Impossible** [Proved §3]: corner AP column has only base density, $\alpha\ge c\,2^{d}\approx cA^{3/2}\gg A$; top-only tail $\alpha\ge n/4$. |
  | Uniform-over-all-rectangular-scales fractal (same $\varepsilon$ per dyadic scale) | **Impossible** [Proved §3.3]: budget $\sum_{\rm scales}\varepsilon\le1/2$ dilutes corner-column density to $\exp(-O((\log\lambda)^2))\ll1/A$. |
  | Improved candidate (block-hitting + prioritised column scales + top scales + base; §4) | **OPEN at exact step §5.2**: all *proved* necessary conditions (gap/block-hit, column Turán, alteration, parity) are budget-compatible, so no contradiction from them; the missing lemma is a top-density lower bound for intermediate-support tiles (equivalently a multiscale union bound beating the shape-count blow-up). Heuristic union-bound budget overflows by $\exp(O((\log\lambda)^2))$ (§5.3, labelled heuristic, not a proof). |
  | Retention (R) | **Not refuted, not proved by this track.** No $Y$ with $\alpha\le A$ and $D_{\rm unif}\ge cA^3$ is exhibited; the literal candidate is refuted, the improved candidate is open. |

  Single-modulus methods do not close this either way (coordinator update,
  R3-B): ML3-extract′ is refuted by the static $k$-prime-AP union family
  (`round3-ml3-extract/ML3-EXTRACT.md` §5: $k=\lceil A^{2/5}\rceil$,
  density $\asymp A^{-6}$, $W\ll{\rm thr}$, $D_{\rm low}\gtrsim k^2/C_1\to\infty$,
  yet $B_s\gg2n$ for all $s\le n/(4A)$ and combined-class
  $B^{\rm comb}_s\ge(A/8k)n\gg2n$; two-AP $B_{s_1s_2}\approx n+2sA$ exact,
  factor-2 corrected §3). That family is static (reachability open, §6.3
  there: simultaneous multi-modulus capacity is the exact remaining step).
  The lemmas in §2 here are therefore stated simultaneously over all
  directions/scales/offsets, not for one modulus; the parity lemma (§2.4)
  is explicitly only a one-modulus obstruction (even-supported $Y$) and is
  not used beyond that.

- **Method:** elementary gap/column/tile/parity lemmas (§2, proved);
  direct computation of the literal allocation (§3); budget allocation
  attempt for the improved candidate (§4); dyadic-tree/minimal-tile
  analysis identifying the exact failing step (§5); small GAP$_2$/GAP$_3$
  numerics (§7). Quoted: Turán, Chernoff (standard forms), Phase-2
  W1–W3 (CAPACITY.md), MESOSCOPIC L1–L7. No BSG/Freiman is assumed in any
  statement labelled proved; where Freiman-type structure would be needed
  it is named as the gap.
- **Evidence:** this note; `scripts/g1pp_families.py`, `scripts/g1pp_alpha.py`,
  `scripts/run_g1pp_toys.py`, `scripts/run_g1pp_v2.py`,
  `scripts/run_w_bracket.py`, `scripts/analytic_scaling.py`; copied
  `scripts/capacity_phase2.py` (overnight Phase-2 `capacity.py`, unedited),
  `scripts/capacity_core.py` + `scripts/alpha_search.py` +
  `scripts/meso_families.py` (Round-2 copies, attribution headers retained);
  outputs in `results/`; records in `records/`; SHA-256 in `SHA256SUMS.txt`.
  No Lean was run.

Sources read first: `AGENTS.md`; `round2-mesoscopic/MESOSCOPIC.md` (§0.2 (G),
§2.4–2.5, Thm G); overnight `STATUS.md` §8 (intermediate-$D^*$ realizability);
`phase2-capacity/CAPACITY.md` ($W,D$ definitions, W1–W3);
`track2-intermediate-D/INTERMEDIATE-D.md` (HIT subset-sampling (HIT),
Lemma RB); `round3-ml3-extract/ML3-EXTRACT.md` (coordinator update).
Labels: **[Proved]** complete here; **[Proved modulo quoted]** Chernoff/
Phase-2 as named; **[Heuristic]** random-graph/union-bound scaling, not
proved; **[Numerical]** finite computation.

---

## 0. Setup

$X,Y$ finite subsets of $\mathbb Z$, $n=|X|$, $G(X,Y)$: vertices $X$, edge
$x\ne x'$ iff $(x+x')/2\in Y$. $\alpha=\alpha(G(X,Y))$.
$E(p)=\sum_s(p*p)(s)^2$ (ordered), $W(F)=1/\min_pE(p)$,
$D(p)=P_2(p)/E(p)$, $P_2=\sum p^2$, $D_{\rm unif}=D(p_u)$ uniform.
Quoted Phase-2 [Proved there]: $|F|\le W(F)\le|F+F|$, and for uniform $p$,
$1/E(p_u)=|F|\,D_{\rm unif}(F)$, so
$$|F|D_{\rm unif}(F)\le W(F)\le|F+F|. \tag{W}$$
Also $D_{\rm unif}(F)\le|F+F|/|F|$ (Cauchy on $p_u*p_u$), so
$|F+F|\ge D_{\rm unif}(F)|F|$.
Retention (R) is defeated iff a cheap chain ($a_i\le A$) reaches $t_R$ with
$W(F_{t_R})\le N/(8A^2)$ (MESOSCOPIC §0.1).

**GAP$_d$ centres (MESOSCOPIC §0.2(G)).** $s=\sum_{i=1}^d c_iP_i$,
$0\le c_i<k_i$, $\prod k_i=k$, $P_1\ge4\ell$,
$P_{i+1}>4\,{\rm diam}_{\le i}$, ${\rm diam}_{\le i}=\sum_{j\le i}(k_j-1)P_j$.
$X=\bigsqcup_{a}[s_a,s_a+\ell)$, $n=k\ell$. Superincreasing scales give:
centre sums $\sigma=s_a+s_b$ have unique digitwise form
$\sigma_i=c_i+c_i'\in[0,2k_i-2]$, distinct $\sigma$ are $\ge P_1$-separated
in $\mathbb Z$, pool intervals
$I_\sigma=[\lceil\sigma/2\rceil,\lfloor(\sigma+2\ell-2)/2\rfloor]$
(length $\ell$ or $\ell-1$) are pairwise disjoint, and
$\mathrm{Mid}(X)$ is the union of the $I_\sigma$, $\sigma\in2S$.
Multiplicity (ordered centre pairs) $m_\sigma=\prod_i\mu_i(\sigma_i)$,
$\mu_i(t)=\min(t+1,2k_i-1-t)$; $\sum_\sigma m_\sigma=k^2$.
*Top-heavy:* $k_d$ huge, $\prod_{i<d}k_i\le A^{t_R}/\ell$ (gap-lemma legal:
all $P_i$ for $i<d$ are $\le A^{t_R}$-scale; $P_d\approx N/k_d$ gives span $\approx N$).

**$\ell=1$ reduction (used in §2–§5 lemmas).** Fixing offset $r\in[0,\ell)$,
the transversal $T_r=\{s_a+r\}$ has size $k$; edges inside $T_r$ have
midpoints in $I_\sigma$ at offset $r$ exactly. Most lemmas are stated for
$T_r$ (centre graph, target $Y_r=\{y\in Y: y\in I_\sigma,\ {\rm offset}=r
\text{ for its }\sigma\}$) and lift verbatim with $\ell$ factors tracked
where they matter (gap/block-hit lemma is $\ell$-sensitive and stated for $X$).

---

## 1. The candidate restated; $D$ and $W$ computations verified

### 1.1 Top-label bound $d\le4.31\log A$ (MESOSCOPIC §2.4, re-derived)

For (G), $D_{\rm unif}(X)=\prod_i f(k_i)\cdot f(\ell)$ with
$f(k)=k^3/(2\sum_{j<k}j^2+k^2)\in[4/3,3/2]$ (disjoint triangular profiles
per $\sigma$), so $\alpha\le A\Rightarrow(4/3)^{d+1}\le2A^2$ (MESO L1),
$d\le6.9\log A+O(1)$ (weak). The sharp necessary condition is L2
(MESO §1): $\sum_{y\in Y}M_y\ge\ell k(k/A-1)$ ($k>A$), where
$M_y\asymp m_\sigma$ for $y\in I_\sigma$. Maximising $\sum_YM_y$ at fixed
$|Y|$ puts $Y$ on the largest $m_\sigma$. Write
$m_\sigma=k\prod_i(1-x_i)$, $x_i=|\sigma_i-(k_i-1)|/k_i\in[0,1]$ uniform
over $\sigma$, $E_i=-\log(1-x_i)\sim{\rm Exp}(1)$ iid.
$\Pr(\sum E_i\le t^*)\approx2^{-d}$ (top $k/3$ of $\sigma$'s among
$\approx2^dk$) gives $t^*/d\to x^*$ with $I(x^*)=\log2$,
$I(x)=x-1-\log x$, $x^*=0.2320$ (`scripts/analytic_scaling.py`, checked:
$x^*=0.231961$). Then $\sum_{\rm top}M_y\asymp k^2\ell e^{-t^*}$, and L2
forces $e^{-t^*}\gtrsim1/A$, i.e. $t^*\lesssim\log A$,
$$d\ \le\ \frac{\log A}{x^*}\ =\ 4.31\log A+O(1)\qquad(\alpha\le A\ \text{necessary}).\tag{1}$$
[Proved modulo standard Chernoff/volume estimates, as in MESO Thm G.]
Candidate takes $d=\lfloor2.16\log A\rfloor$ (half the maximum), so
$$\log_A(4^d)=\frac{d\log4}{\log A}=2.16\times1.3863=2.994,\qquad
\log_A(2^d)=1.497, \tag{2}$$
i.e. $4^d\approx A^{2.99}$, $2^d\approx A^{1.50}$ (checked arithmetic,
`results/analytic.md`). Also $t^*/d=x^*$ gives top threshold
$m_\sigma\gtrsim kA^{-0.50}$ at candidate $d$ ($e^{-t^*}=e^{-0.232d}
=A^{-0.232\times2.16}=A^{-0.501}$; MESO §2.5 writes $A^{-0.52}$, same
order, constants from the $k/3$ vs $k/2$ top cut).

### 1.2 $D_{\rm unif}(Y)$: upper bound and what saturation needs

MESO L6(c): $Y$ covered by $\le|2S|\le2^dk$ pool intervals of length
$\le\ell_Y\le4\ell$; $Y+Y$ by $\le|4S|\le4^dk$ intervals of length
$\le2\ell_Y+2\ell\le10\ell$. Hence
$|Y+Y|\le4^dk\cdot10\ell$ and with $|Y|\ge k\ell/4$,
$$D_{\rm unif}(Y)\le|Y+Y|/|Y|\le40\cdot4^d\ \text{(MESO, using }|Y|\gtrsim k\ell\text{)},\quad
\text{resp. }160\cdot4^d\text{ with the stated }|Y|\ge k\ell/4. \tag{3}$$
[Constant discrepancy flagged: MESO's $40\cdot4^d$ implicitly uses
$|Y|\approx k\ell$; with §0.2's $|Y|\in[n/4,n/2]$ the safe constant is
$160$. Order $O(4^d)$ unaffected.] At candidate $d$ this is $O(A^3)$ and
does **not** exclude $D_{\rm unif}\approx A^3$ (MESO Thm G).

Achieving $D_{\rm unif}(Y)\ge c4^d$ needs near-saturation:
$|Y+Y|\ge c4^dk\ell$ with flat representations
($\sum r_Y^2\approx|Y|^4/|Y+Y|$). Sufficient toy evidence: a uniform
random subset of the pool of size $n/3$ has $|Y+Y|$ covering essentially
all $4S$ intervals (each interval gets $\approx|Y|^2/|4S|\ell\gg1$
representations in the literal regime $k\ell\gg4^d$), giving
$D_{\rm unif}\approx|Y+Y|/|Y|\approx3\cdot4^d$ up to constants.
[Heuristic scaling; toy GAP$_2$ numerics §7: random-pool $Y$ has
$D_{\rm unif}=29.1$ vs $4^d=16$ (factor $1.8$), fractal $27$–$32$, top-only
$3.2$ — the top/fractal tradeoff in one line, consistent with MESO §5.]
Top-concentrated $Y$ collapses $D$ because $Y+Y$ is then supported on the
central sub-box of $4S$ (toy: $3.19$ in MESO §5, $3.22$ here).

### 1.3 $W(Y)\approx N/A^5$ derivation (verified, with constants)

At the final step $n_X\in[N4^{-t_R},N2^{-t_R}]$; $4^{t_R}\in[256A^8,1024A^8]$
($16A^4\le2^{t_R}<32A^4$), so $n_X\approx N/A^8$ up to the constant $256$
(MESO §2.5 drops it). With $|Y|\approx n_X/3$ and (W):
$$W(Y)\ge|Y|D_{\rm unif}(Y)\approx\frac{N}{3A^8}\cdot cA^3=c'N/A^5,\qquad
W(Y)\le|Y+Y|\lesssim4^dk\ell\approx A^3\cdot\frac{N}{A^8}=N/A^5\ (\text{up to }C). \tag{4}$$
So $W(Y)=\Theta(N/A^5)$ **iff** $D_{\rm unif}(Y)=\Theta(4^d)$ and
$|Y+Y|=\Theta(4^dk\ell)$ (saturation both sides). Then
$W(Y)/(N/(8A^2))\approx8/(c''A^3)\to0$: retention (R) would be defeated
at $t_R$ *provided* $\alpha\le A$ and $X$ is reachable (§6). The
$A^3$ in $D$ is therefore the whole question; $W$ adds nothing new.

### 1.4 The literal allocation (MESO §2.5)

$Y$: (i) density $\approx1/3$ on top pool labels
($m_\sigma\gtrsim kA^{-0.52}$); (ii) at every tile scale (partition of the
GAP box into sub-boxes) density $\gtrsim(\log\text{-factors})/A$ on
top-within-tile labels (*fractal allocation*). MESO accounting
[heuristic there]: top measure $\approx n_XA^{-0.47}$ at the coarsest
scale, $\approx n_X/{\rm polylog}$ summed over scales, budget
$|Y|\approx n_X/3$ ample; hit probability per pair $\approx A^{-0.52}/3$
plus $\gtrsim\lambda/A$ from tile scales, giving heuristic
$\alpha\approx A^{0.52}\log k\approx\lambda^{2.6}\ll A$.
MESO's own caveat (retained): Sidon+union bound (Track-2 HIT, $t\gg\lambda/q_{\rm eff}$,
$q_{\rm eff}\approx A^{-0.52}$) gives only $\alpha\le O((\lambda/q_{\rm eff})^2)
\approx\lambda^{5.1}\gg A$ — insufficient by $\lambda^{2.1}$.
§3 below refutes (i)+(ii) as literally stated (cube tiles / uniform
per-scale density); §4–§5 analyse whether *any* reallocation within
budget can repair it.

---

## 2. Proved necessary conditions for $\alpha\le A$ (one step)

All lemmas are for arbitrary $X$ GAP$_d$ as in §0 (resp. arbitrary finite
$X\subset\mathbb Z$ where stated), arbitrary $Y\subseteq\mathrm{Mid}(X)$.

**Lemma GAP (Y-free interval).** *If $J$ is an interval with
$Y\cap J=\varnothing$, then $X\cap J$ is independent in $G(X,Y)$.*
*Proof.* Pair midpoints of points in $J$ lie in $J$ (convexity), hence not
in $Y$. ∎ **[Proved]**
Corollaries: (a) tails: $|X\cap(-\infty,\min Y)|,\ |X\cap(\max Y,\infty)|\le\alpha$;
(b) consecutive $Y$-points $y_i<y_{i+1}$: $|X\cap(y_i,y_{i+1})|\le\alpha$;
(c) *block-hitting cost:* if two consecutive $X$-blocks
$[s_a,s_a+\ell),[s_{a+1},s_{a+1}+\ell)$ contain no $Y$ point, the gap
between the surrounding $Y$ points contains both blocks, so
$\alpha\ge2\ell$. Hence $\alpha\le A\approx\ell$ forces $Y$ to meet at
least every second block interval. A $Y$-block meeting a pool interval
uses $\ge\ell/4$ points there (block lengths $\ge\ell/4$, $Y\subseteq$ pool
intervals of length $\le\ell$, so the intersection is a sub-block of
length $\ge\ell/4$ unless the $Y$-block is split by a pool gap — it
cannot be, $Y\subseteq\mathrm{Mid}(X)$ pool). Cost $\ge(k/2)(\ell/4)=n/8$.
[Tail form is MESO L3's argument dualised; block form is new here.]

**Lemma COL (column Turán).** *Fix direction $i$, other centre coords
$v=(v_j)_{j\ne i}$, offset $r$, and interval $I$ of $c_i$ of length $m$.
Let $P=\{s+r: s\in S,\ s_j=v_j\ (j\ne i),\ s_i\in I\}$ ($|P|=m$), and
$\mathcal L_{v,r,I}=\{( \sigma(s,s'))/2+r: s,s'\in P\text{-centres}\}$
(distinct midpoint labels, $\sigma_{j}=2v_j$ for $j\ne i$).
Let $f=|Y\cap\mathcal L|$. Then $\deg_{G[P]}(x)\le f$ for all $x$, and
$\alpha\ge m/(f+1)$ (Turán $\alpha\ge|P|/(\bar d+1)$).*
*Proof.* For fixed $x$ (centre $s$, offset $r$), each neighbour
$x'=s'+r$ in $P$ gives a distinct label $(s+s')/2+r\in\mathcal L\cap Y$
($s'=2y-s-r$ recoverable from $y$). ∎ **[Proved]**
Corollary: $\alpha\le A\Rightarrow f\ge m/A-1$ for **every**
$(i,v,r,I)$. Summing over a partition of a full column ($I=[0,k_i)$,
disjoint label segments for blocks of $I$) and over $(v,r)$:
$|Y\cap R_i|\ge n/A-n/k_i$ per direction $i$, where
$R_i=\{y\in\mathrm{pool}:\sigma_j(y)\text{ even }\forall j\ne i\}$
($|R_i|=2n$ points). [No contradiction: $n/A\ll n/3$.]

**Lemma ALT (alteration in a sub-box).** *Let $B\subseteq S$ be a sub-box
(product of intervals), $X_B$ its points at fixed offset $r$,
$|B|=b$. Let $r_B^{\rm un}(\sigma)$ = #unordered distinct centre pairs in
$B$ with sum $\sigma$. Then
$\alpha(G[X_B])\ge b^2/(4\sum_{\sigma\in Y_B}r_B^{\rm un}(\sigma)+2b)$,
where $Y_B$ indexes labels in $Y_r$ with $\sigma\in2B$.*
*Proof (random subset).* Include each point of $X_B$ independently with
prob.\ $p$. $\mathbb E|U|=pb$; expected #bad pairs (edges inside $U$)
$\le p^2\sum_{\sigma}r_B^{\rm un}(\sigma)$ (each pair with midpoint in
$Y$ survives with prob.\ $p^2$). Delete one endpoint per bad pair:
independent set $\ge pb-p^2\Sigma$ in expectation. Optimise
$p=\min(1,b/(2\Sigma))$: if $\Sigma\ge b/2$, value $=b^2/(4\Sigma)$;
else $p=1$ gives $\ge b-\Sigma\ge b/2\ge b^2/(4\Sigma+2b)$-form. ∎ **[Proved]**
Corollary: $\alpha\le A\Rightarrow
\sum_{\sigma\in Y_B}r_B^{\rm un}(\sigma)\ge b^2/(4A)-b/2$ for every sub-box $B$.

**Lemma EVEN (parity transversal vs even-supported $Y$).**
*Fix offset $r$. Suppose every $y\in Y_r$ lies in a pool interval
$I_\sigma$ with $\sigma$ all-even (digitwise). If each $k_i\ge2$, then
$\alpha(G[T_r])\ge2^d$.*
*Proof.* Partition $S$ by parity vector $c\bmod2\in\{0,1\}^d$ ($2^d$
nonempty classes). Choose one centre per class. For $a\ne b$ chosen,
$a+b$ is not all-even (parity vectors differ), so $(a+b)/2+r$ lies in a
pool interval with $\sigma$ not all-even, hence $\notin Y_r$: no edge.
The $2^d$ chosen points (offset $r$) are independent. ∎ **[Proved]**
At candidate $d$, $2^d\approx A^{1.5}\gg A$. This is a *single-modulus*
obstruction only (cf. ML3-EXTRACT §5: single-modulus arguments fail in
general; here it rules out exactly the even-supported targets, nothing more).

**Lemma SUB (sub-box gap).** *If $Y\cap\mathrm{Mid}(X_B,X_B)=\varnothing$
for a sub-box $B$, then $X_B$ is independent, $\alpha\ge|B|\ell$.*
(Apply GAP to each component interval, or directly: pair midpoints of
$X_B$ lie in $\mathrm{Mid}(X_B,X_B)$.) **[Proved]**
Corollary: top-only $Y$ (support in central $\sigma$ box) leaves corner
sub-boxes $B$ (e.g.\ $c_i\in[0,k_i/4)$ all $i$) with
$\mathrm{Mid}(B,B)$ disjoint from $\operatorname{supp}Y$:
$\alpha\ge|B|\ell=n\ell/4^d$ — already $\gg A$ since $n\ell/4^d\approx
n/A^2\gg A$ in the literal regime. Toy: GAP$_2$ top $Y$ gap $\alpha_{lb}=744$
($n=2304$), GAP$_3$ top $1152$ (§7).

---

## 3. The literal candidate is impossible

### 3.1 Top-only component ($+$ uniform base): tail + corner column

Let $Y_{\rm top}$ be supported on $\{\sigma:m_\sigma\ge kA^{-0.52}\}$
(MESO top labels). Since $m_\sigma=\prod_i\mu_i(\sigma_i)\le
\mu_d(\sigma_d)\prod_{i<d}k_i=\mu_d(\sigma_d)\,k/k_d$, every top
$\sigma$ satisfies $\mu_d(\sigma_d)\ge k_dA^{-0.52}$, i.e.
$\sigma_d\in[k_dA^{-0.52},\,2k_d-k_dA^{-0.52}]$ (up to $\pm1$).
Hence $\min Y\ge \tfrac12 k_dA^{-0.52}P_d$ (pool interval for $\sigma$
starts at $\ge\sigma/2$; lower-digit terms are $\ge0$).
Centres with $c_d<k_dA^{-0.52}/4$ number $\ge kA^{-0.52}/8$ blocks for
large $A$ (using ${\rm diam}_{<d}<P_d/4$ from superincreasing scales to
absorb lower digits), and all their $X$-points lie below $\min Y$
up to that slack. Lemma GAP (tail) gives
$\alpha\ge \ell kA^{-0.52}/8-O(\ell K_{<d})=nA^{-0.52}/8-\cdots\gg A$
in the literal regime ($n$ is exponential in $\lambda$, $A$ polynomial).
[Proved for pure top support; adding uniform base density $q_0$ does not
repair the tail unless base points are placed below $\min Y_{\rm top}$,
i.e. are not uniform — that is the fractal component, §3.2.]
Toy GAP$_2$/GAP$_3$ top: gap $\alpha_{lb}=744/1152$ (§7), matching.

### 3.2 Cube-fractal: corner column density = base only $\Rightarrow\alpha\ge cA^{3/2}$

*Interpretation:* tiles are dyadic **cubes** (all sides equal $m\ge2$ in
digit coordinates; MESO §2.5 "partition into sub-boxes" read as cubes,
as in its GAP$_2$ toy). Fix direction $d$, corner column
$v=(0,\dots,0)$, offset $r$. Its labels have $\sigma_i=0$ for $i<d$.
For cube tile $T$ of side $m\ge2$ containing a column pair, the low
tile interval is $[0,m)$ (contains $0$), Top$(T)$ requires
$\sigma_i\in[m, \ldots]$ central half $[m/2,3m/2]$ (relative), so
$\sigma_i=0\notin{\rm Top}(T)$. Hence cube-fractal allocations
contribute **0** to this column (every offset $r$).
Remaining density: uniform base over pool, $q_0=|Y|/|\mathrm{pool}|
\approx (n/3)/(2^d n)=2^{-d}/3$ per pool point.
Column labels per offset: $2k_d-1$ values $\sigma_d$ (one point each at
offset $r$). In density terms $\delta=q_0$ on these labels (cube part
$0$), so under random sampling from $\delta$,
$\mathbb E f=2k_dq_0(1+o(1))$ and Chernoff gives $f\le3k_dq_0$ whp
($k_dq_0=k_d2^{-d}/3$ is exponential in $\lambda$, concentration is
overwhelming); for a deterministic allocation in this class read $f$
as the $\delta$-mass $2k_dq_0$ up to rounding. Constants below absorb
the factor $3$.
Lemma COL:
$$\alpha\ \ge\ \frac{k_d}{f_{0,r}+1}\ \approx\ \frac{1}{2q_0}
=\frac32\,2^{d}\ \approx\ \tfrac32A^{1.5}\ \gg\ A. \tag{5}$$
[Proved for the stated allocation class.] Toy verification (§7):
GAP$_2$ top $Y$: corner column $f=0$, $\alpha_{lb}=48=k_d$ (whole column
independent, verified); fractal_cube $Y$: corner-region columns still
give $\alpha_{lb}=22$ with $f=6$ (Turán $48/7\approx6.9$, greedy $22$ —
toy $k_d=48$, $\ell=4$, $2^d=4$, (5) predicts $\alpha\gtrsim6$ at toy
scale, realised $22$ by greedy). GAP$_3$ top: $f=0$, $\alpha_{lb}=32=k_3$.

### 3.3 Uniform rectangular fractal: budget dilution

*Interpretation:* tiles are all dyadic rectangular sub-boxes (side
vectors $m\in\prod_i\{1,2,4,\dots\}$), allocation density
$\varepsilon_{\rm scale}$ per scale, **uniform** in scale
($\varepsilon_m=\varepsilon$ for all $m$ — the natural reading of
"density $\gtrsim(\log)/A$ at every tile scale" with a common density).
Budget ($\ell=1$ normalisation, per offset average): Top points per
scale total $k$ (central $\sigma$ per tile $=|T|$, tiles $k/|T|$), so
$\sum_m\varepsilon_m k\le k/2$, i.e. $\sum_m\varepsilon_m\le1/2$,
$\varepsilon\le1/(2\mathcal N)$ with
$\mathcal N=\prod_i(\lfloor\log_2k_i\rfloor+1)$ scales.
Corner column (direction $d$, $v=0$): only scales with $m_i=1$ for
$i<d$ contribute (Top requires $\sigma_i\in$ central half; $\sigma_i=0$
is central only for $m_i=1$). Number such scales $=\lfloor\log_2k_d\rfloor+1
\approx\lambda/\ln2$; fraction central in top coordinate $\approx1/2$.
Density along corner column $\lesssim\mathcal N^{-1}\cdot(\log k_d)
\approx\prod_{i<d}(\log_2k_i)^{-1}
=\exp(-O((\log\lambda)^2))$ (using $\log_2k_i\approx(\log\lambda)^2/\ln2$
for $i<d$ in the §2.5 parameterisation, $\log_2k_d\approx\lambda/\ln2$).
Lemma COL gives $\alpha\gtrsim\exp(O((\log\lambda)^2))\gg A$.
[Proved for the uniform-$\varepsilon$ class.] Note the needed
per-scale density $(\log\lambda)/A$ at *every* scale would cost
$k\mathcal N(\log\lambda)/A\gg k/2$ — the literal accounting in MESO
§2.5 ("top measure $\approx n/{\rm polylog}$ summed over scales") is
inconsistent with a common per-scale density $\gtrsim(\log)/A$ over
*rectangular* scales; it is consistent only over $O({\rm polylog})$
*cube* scales, which §3.2 refutes. This is the precise sense in which
the §2.5 allocation as written cannot work.

---

## 4. Improved candidate: prioritised allocations (budget-feasible necessary conditions)

Repair attempt (new): allocate budget by *support size* first:
block-hitting (rotating offsets, cost $\ge n/8$, §2 GAP(c)) +
column scales (support-1 dyadic tiles, per direction $i$ total
$\varepsilon^{(i)}$) + cube/global top scales (total $\varepsilon^{\rm top}$)
+ uniform base (for $D$). Budget fractions (units of $n$):
${\rm blockhit}\le1/4$, $\sum_i\varepsilon^{(i)}\le1/4$,
$\varepsilon^{\rm top}\le1/12$, base fills to $|Y|\approx n/3$.
Costs: column allocation at direction $i$, scale $m$: Top points
$=n$ (pool points: $\ell\times$ centre count $k$), density
$\varepsilon_{i,m}$ costs $\varepsilon_{i,m}n$; $\sum_m\varepsilon_{i,m}
=\varepsilon^{(i)}$.

**Column subsets [Proved modulo Chernoff, random sampling from $\delta$]:**
random $Y$ from this $\delta$ hits every *interval* AP in direction $i$
whp and every column subset of size $>A$ for $i=d$... precise statement
proved here is only the Turán density condition (§2 COL): average
$\delta$ along a direction-$i$ column segment from scales $m\le2A$ is
$\ge\varepsilon^{(i)}(\log_2(2A))/(2\log_2k_i)$ (worst segment: scales
$m>2A$ may miss it). With $\varepsilon^{(d)}=1/4$:
$\approx(\log\lambda)/(8\lambda)\gg1/A$ — Turán condition satisfied
with large margin. The *union bound* over all interval APs in direction
$i$ ($k_i$ of them, $\log\#\approx\log k_i$): miss prob per interval
$\le\exp(-2A\cdot\delta_{\rm seg})$; $2A\delta_{\rm seg}\approx
\lambda^2\log\lambda\gg\log k_i$ for $i=d$ — satisfied.
For *arbitrary* subsets $U$ of a column, miss prob
$=\prod_{\sigma\in\mathrm{Mid}(U)}(1-\delta_\sigma)$; $\mathrm{Mid}(U)$
for arbitrary $U$ can be as small as $2A$ distinct labels with
$\delta$ at the segment minimum — the union bound over all
$\binom{k_i}{A}$ subsets needs $\delta_{\rm seg}A^2\gg A\log k_i$ for
generic $U$ (distinct sums $\approx A^2/2$) but only
$\delta_{\rm seg}A\gg\log(\#\text{structured }U)$ for structured $U$.
Both are satisfied at the level of *segment-average* $\delta$ for
interval $U$; for generic $U$ in a column, $\mathrm{Mid}(U)$ spreads
over the whole column where average $\delta\approx\varepsilon^{(i)}/2$,
giving miss prob $\exp(-\varepsilon^{(i)}A^2/4)\ll\exp(-A\log k_i)$
iff $\varepsilon^{(i)}A\gg4\log k_i$: $\varepsilon^{(d)}=1/4$ gives
$A/4\gg\lambda$ ✓. [This paragraph is a union-bound *heuristic* for
arbitrary $U$ — the rigorous step needs $\sum_{\sigma\in\mathrm{Mid}(U)}
\delta_\sigma\ge cA\log k_i$ for *every* $U$, i.e. a lower bound on
$\delta$-mass of sumsets, which is exactly §5.2's missing lemma in
dimension 1 (support-1). For support-1 the needed statement is
plausible by the Freiman-vs-generic dichotomy for subsets of a line
(sumset $\ge2A$, equality only for APs, which are few); no such proof
is completed here.]

Toy v2 (§7): rotating block-hit + column + top at GAP$_2$ scale:
gap $\alpha_{lb}$ drops $72\to6$, corner column $48\to20$–$24$,
$D_{\rm unif}=17.9$–$20.2$ (vs top-only $3.2$). Remaining
$\alpha_{lb}/\ell\approx13$–$15$ is toy distortion
($\log k_d\approx4\approx A_{\rm proxy}$, literal ratio
$\log k_d/A\approx\lambda^{-2}$); it does **not** refute the literal
scaling, and is not evidence for $\alpha\le A$ either.

---

## 5. Where the α upper bound breaks (exact step)

### 5.1 Dyadic minimal-tile viewpoint

For a pair $(a,b)$ of centres, let $T_{a,b}$ be the product of per-coordinate
minimal dyadic intervals containing $a_i,b_i$ (rectangular dyadic tile).
Then $\sigma=a+b\in\mathrm{Top}(T_{a,b})$: per coordinate, $a_i,b_i$ lie
in opposite halves of their minimal interval (or $m_i=1$), so
$\sigma_i$ lies in the central half of $2I_i$. **[Proved, elementary]**
Hence every pair is "top" for its minimal tile. For $U$ spread over the
whole box, most pairs have $T_{a,b}$ = intermediate rectangular tiles
(sides dyadic, varying per coordinate): per coordinate, side $=k_i$
with prob.\ $\approx1/2$ (opposite halves), side $=k_i/2$ with prob.\
$\approx1/4$, etc. Handling spread $U$ therefore requires allocations
at *all* rectangular scales simultaneously — cube scales (all sides
equal) capture only pairs whose per-coordinate minimal sides happen to
be equal, a vanishing fraction.

### 5.2 The missing lemma (precise)

> **Lemma TOP (needed, not proved).** There exist absolute $c,C>0$ such
> that for every dyadic rectangular tile $T$ (sides $m_i$, support
> $s=\#\{i:m_i>1\}$, $|T|=\prod m_i\ge A$), $\alpha(G[X_T])\le A$ implies
> $|Y\cap\mathrm{Top}(T)|\ge c\,|T|\cdot(\log|T|)/A\cdot2^{s}\cdot
> (\text{pool points per }\sigma\text{-interval } \ell\text{-normalised})$
> — i.e. Top-density $\gtrsim(\log|T|)2^{s}/A$ in $\mathrm{Top}(T)$.

If TOP held, summing over all dyadic shapes (partition tiles per shape,
Top sets for fixed shape disjoint) gives total cost
$\sum_{\rm shapes}k\cdot c(\log|T|)2^{s}/A$ vs budget $k/2$ ($\ell=1$):
$\sum_{\rm shapes}(\log|T|)2^{s}\approx
\bigl(\sum_{e\ge0}(\log\text{-avg})\bigr)$-factorised
$\approx\lambda\cdot\prod_i(\sum_{m_i}2^{[m_i>1]}\log\text{-weight})
\approx\lambda\cdot(4/3)^d\cdot\mathcal N_0$ with
$\mathcal N_0=\prod_i\log_2k_i$ — exceeding budget by
$\exp(O((\log\lambda)^2))$ (heuristic arithmetic in §5.3).
Conversely, a construction beating TOP (deterministic $F$ whose
$\mathrm{Top}(T)$-density is far below TOP's RHS for intermediate $T$,
yet $\alpha_T\le A$ via finer-scale points in $\mathrm{Mid}(T)\setminus
\mathrm{Top}(T)$) would rescue the candidate. **Neither direction is
proved.** Lemma ALT (§2) gives only
$\sum_{\sigma\in Y_T}r_T(\sigma)\ge|T|^2/(4A)$ over *all* of
$\mathrm{Mid}(T)$, which is weaker than TOP by the factor
$2^{s}\log|T|$ (top $\sigma$'s carry pair-mass fraction
$\approx A^{-0.15}$–$A^{-0.5}$ depending on shape; §1.1 calculation per
shape). Summing ALT over all shapes telescopes (per-coordinate
$\sum_{m\ {\rm dyadic}}\mu_i(m;\sigma_i)\approx2\mu_i^{\rm global}(\sigma_i)$,
so multi-shape ALT $\approx$ global ALT $\times2^d$ on both sides — no
gain). This telescoping is exactly where the proof attempt fails:
alteration bounds at all scales collapse to the global one, while the
union bound (which would give the $\log$ factor) needs TOP.

### 5.3 Heuristic budget overflow (labelled heuristic, not a proof)

Union-bound requirement per shape $s$ (random $F$ from $\delta$):
generic $U$ in tile $T$ (support $s$) has $\approx A^2\!\cdot\!0.75^{s}/2$
distinct central sums in $\mathrm{Top}(T)$; $\#U$ per tile
$\approx\exp(A\log(|T|/A))$; need
$\varepsilon_s\cdot A^2 0.75^{s}\gtrsim A\log|T|$, i.e.
$\varepsilon_s\gtrsim(\log|T|)A^{-1}(4/3)^s$ (with $A^{-1}$ from
$A\log|T|/A^2$). Sum over dyadic shapes:
$\sum_s\#{\rm shapes}_s\,\varepsilon_s$ with
$\#{\rm shapes}_s\approx\binom{d}{s}\prod_{i\in S}\log_2k_i$.
For $s=1$: $\approx\lambda\cdot\lambda^{-2}\ll1$ ✓;
$s=2$: $\approx\lambda(\log\lambda)^4\lambda^{-2}\ll1$ ✓;
$s\approx d/2\approx3\log\lambda$: $\log(\#{\rm shapes}_s\varepsilon_s)
\approx-\log\lambda+O(s\log\log\lambda)+dH(s/d)\approx+\Omega((\log\lambda)^2)$
✗ overflow. [Heuristic: assumes per-shape Top allocations are the only
material contribution for generic $U$ in that shape, and random-$F$
union bounds are tight. Deterministic reuse (one $\sigma$ serves as Top
point for $\approx\mathcal N/2^d$ shapes on average; $\mathrm{cov}_{\rm top}
(\sigma)=\prod_i c_i(\sigma_i)$, $c_i$ = #dyadic scales where $\sigma_i$
central $=$ #binary transitions of $\sigma_i/2k_i$, $\sim{\rm Bin}(L_i,1/2)$
for dyadic $k_i$ — exact for random bits, §5.2 discussion) could in
principle beat the per-shape union bound by set-cover/log factors, but
the overflow is $\exp(O((\log\lambda)^2))$, far beyond log factors.
Making this overlap accounting rigorous is part of the missing lemma.]

### 5.4 Relation to subset sampling (RANDOM-THINNING §B / HIT)

Track-2 (HIT) needs a *tuple* of $t\approx\lambda/q$ points with all
pair midpoints in $Y$; for fractal $Y$, pair sums of a $t$-tuple land in
$Y$ with probability governed by $\delta$ on $\mathrm{Mid}(\text{tuple})$,
which by §5.1 is $\approx\sum_{\text{pairs}}\varepsilon_{\text{min-tile(pair)}}$
only if tuple points lie in a common tile at each scale — for a spread
tuple, minimal tiles vary per pair and no single scale's density
applies. The prompt's suggested bound "$|\mathrm{Mid}(U)|\ge|U|^2/4$ by
subset sampling" is **false** for AP/column $U$ ($|\mathrm{Mid}(U)|\approx2|U|$);
it holds only after passing to a random sub-tuple or for generic $U$,
which is precisely the Freiman dichotomy missing in §5.2. Counting sums
landing in gaps (GAP lemma) is the $s=0$ case of TOP (density in
$\mathrm{Mid}(B)$ for sub-boxes $B$), proved in §2; the intermediate-$s$
cases are OPEN.

---

## 6. Reachability and relation to ML3-extract / retention

Even if §5.2's lemma were proved positively (candidate works one-step),
$X$ itself must occur as $F_i$, $i\le t_R$, in a cheap chain from $[N]$.
MESO §2.5: top-heavy scales are gap-lemma legal
($P_i\le A^{t_R}$ for $i<d$), dimension doubling per step is consistent,
but no step-by-step $\alpha$ proof exists. This is the same
static-vs-reachable gap as in R3-B's §5 family (static $k$-AP union with
$W\ll{\rm thr}$, $D_{\rm low}\to\infty$, $B_s,B^{\rm comb}_s\gg2n$ — no
cheap chain reaching it is exhibited, ML3-min not refuted). Conversely
our §3 refutations are one-step and do not need reachability.
Chain-history (gap/span preservation MESO L3: $L_{i+1}\le(A+1)L_i$,
${\rm span}(F_i)\ge N-O(A^{t_R})$) is already used in the candidate
parameters ($P_d\approx N/k_d$, $i<d$ scales $\le A^{t_R}$); whether it
*forces* additional structure on $X$ beyond GAP$_d$ (e.g. $k_i$ dyadic
alignment from previous pools) that would make TOP provable is open
and is the chain-history route suggested by R3-B §6.3.

---

## 7. Numerics

Full tables: `results/toys.md` (v1), `results/toys_v2.md` (v2),
`results/w_bracket.json`, `results/analytic.md`; records `-02/-03`.
$\alpha_{lb}$ = verified independent set (gap-exact, column greedy +
Turán count, tile greedy, parity transversal), never an upper bound.
Toy distortion (repeated from scripts): $\ell=4$ (v1/v2 GAP$_2$,
$\ell=2$ small) is the $A$-proxy ($\alpha_{lb}/\ell$ reported);
$d=2,3$ vs literal $d\approx2.16\log A$; $\log k_d\approx4$ vs literal
$\approx\lambda$, $A=\lambda^3$. Toy $\alpha_{lb}/\ell\gg1$ therefore
does **not** refute literal scaling; the *exact* obstructions
($f_{\rm col}=0$ columns, tail gaps) do scale (§3).

- **GAP$_2$** ($\ell=4$, $k=(12,48)$, $n=2304$, $D_{\rm unif}(X)=3.26$):
  top $Y$: $D_{\rm unif}(Y)=3.22$, gap $\alpha_{lb}=744$, corner column
  $f=0$, $\alpha_{lb}=48=k_d$ (whole column independent, verified).
  random pool: $D=29.1$, $\alpha_{lb}=87$ (tile greedy), gap $72$.
  fractal_cube: $D=31.6$, $\alpha_{lb}=98$, gap $60$, column best $22$.
  fractal_rect: $D=27.2$, $\alpha_{lb}=93$, gap $72$, column best $35$
  (Turán $16$, $f=2$ — corner column still nearly empty).
  v2 (rotating block-hit+column): $D=17.9$–$20.2$, gap $6$ ($\le2\ell-2$,
  as §2 GAP(c) predicts), column $20$–$24$ (down from $48$ at fixed
  offset-0 block-hit in the first v2 run — offset-0 hitting leaves
  $r>0$ columns with $f=0$, $\alpha_{lb}=48$; rotating fixes the
  *exact* obstruction, residual is toy log distortion).
- **GAP$_3$** ($\ell=4$, $k=(6,6,32)$, $n=4608$): top $D=4.65$, gap $1152$,
  column $f=0$ $\alpha_{lb}=32=k_3$; random $D=72.8$, $\alpha_{lb}=139$;
  fractal_cube $D=75.2$, $\alpha_{lb}=144$ (gap); fractal_rect $D=64.8$,
  $\alpha_{lb}=112$. $4^d=64$: random/fractal $D$ is $\Theta(4^d)$ up to
  constants $1$–$1.2$ here — saturation (§1.2) is real at toy scale;
  top collapses by factor $\approx15$.
- **$W$ bracket** (Phase-2 exact, small case GAP$_2$small random $Y$,
  $n_Y=196$): uniform candidate $[3902,6006]$ (dual upper $10114$ capped
  by $|Y+Y|=6006$); optimiser candidate $[4034,4085]$, $c_{\min}=0.997$
  (bracket width $1.3\%$). GAP$_2$ top $Y$ uniform bracket
  $[2486,5187]$ ($|Y+Y|$ cap; dual $18854$). $W/|Y|\approx D_{\rm unif}$
  up to the bracket factor, consistent with (W).
- **Parity transversal** toy values $4$ ($d=2$) / $8$ ($d=3$) $=2^d$:
  the transversal construction itself, not an obstruction (Y in toys is
  not even-supported; cf. Lemma EVEN).

No toy has $\alpha_{lb}\le\ell$; minimum $\alpha_{lb}/\ell\approx13$
(v2 GAP$_2$). This is *evidence* that the literal allocation fails and
that block-hit/column repairs, while removing the exact $f=0$/gap
obstructions, do not by themselves reach toy-cheapness — not a proof
about literal scaling (§4, §7 header).

---

## 8. Remaining gaps (precise)

- **G1′′-TOP (exact open step, §5.2).** Prove Lemma TOP (top-density
  $\gtrsim(\log|T|)2^s/A$ per dyadic tile necessary for $\alpha_T\le A$)
  — then budget summing over shapes gives impossibility for *every* $Y$
  with $|Y|\le n/2$ (hence genuine retention threat ruled out in this
  class) — or construct deterministic $F$ beating TOP for intermediate
  $s$ (finer-scale points in $\mathrm{Mid}(T)\setminus\mathrm{Top}(T)$
  hitting generic $U$ in $T$ with total budget $\le n/2$), which would
  prove $\alpha\le A$ for the improved candidate and (with §1 saturation
  + reachability) refute retention.
- **G1′′-REACH.** Reachability of top-heavy GAP$_d$ $X$ as $F_i$,
  $i\le t_R$, via cheap steps (cf. ML3-EXTRACT §6.3 chain-history route).
- **$\ell\ll A$ variant** (MESO G1′): point-like blocks; Lemma COL/GAP
  here are $\ell$-robust for transversals, block-hit cost changes
  ($n/8$ bound uses $\ell_Y\ge\ell/4$); extraction lemma still missing.

Nothing here proves retention (R) for arbitrary chains, and nothing
refutes it. The literal §2.5 candidate is refuted; the mesoscopic class
is closed except G1′′-TOP / G1′′-REACH above.

## 9. Evidence, reproduction, limitations

- **Scripts (unique):** `scripts/g1pp_families.py`, `scripts/g1pp_alpha.py`,
  `scripts/run_g1pp_toys.py`, `scripts/run_g1pp_v2.py`,
  `scripts/run_w_bracket.py`, `scripts/analytic_scaling.py`; copied
  `scripts/capacity_phase2.py` (overnight Phase-2 `capacity.py`),
  `scripts/capacity_core.py`, `scripts/alpha_search.py`,
  `scripts/meso_families.py` (Round-2 copies). Originals not modified.
- **Reproduce** (workdir = this folder; Python 3.11.9, NumPy 2.4.6,
  SciPy 1.16.3; seeds `20261215`):
  `python scripts\run_g1pp_toys.py` (~1 min),
  `python scripts\run_g1pp_v2.py` (~30 s),
  `python scripts\run_w_bracket.py` (~1 min),
  `python scripts\analytic_scaling.py` (seconds).
- **Limitations:** pool-interval $Y$ (block unions inside pool intervals,
  lengths $1$–$\ell$ at toy $\ell$; literal $\ell_Y\in[\ell/4,4\ell]$
  intersected with pool length $\ell$); $\alpha_{lb}$ are lower bounds
  only; $D_{\rm cand}$/optimizer values heuristic except Phase-2 exact
  brackets quoted; toy $d\le3$, $\ell\le4$ (literal regime far away,
  §7); §5.3 budget overflow is heuristic (random-$F$ union bound), not
  a proof — deterministic set-cover reuse across scales is not ruled out.
- **Suggested INDEX rows** (index not modified — task scope is this folder):
  `2026-12-15-round3-g1pp-01 | round3-g1pp | G1'' top-heavy GAP_d alpha bound? | literal candidate refuted (corner column/tail, proved); improved candidate open at TOP lemma | G1PP.md | TOP lemma or deterministic construction beating it`;
  `...-02 | g1pp toys v1+v2 | numerical | run_g1pp_toys.py, run_g1pp_v2.py`;
  `...-03 | g1pp W bracket + analytic scaling | numerical | run_w_bracket.py, analytic_scaling.py`.
