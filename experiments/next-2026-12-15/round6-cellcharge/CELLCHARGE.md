# Round 6 Track R6-D — cell-potential charging step $|N_{i+1}|\le q_{i+1}+E_i$

Date: 2026-12-15. Folder: `experiments/next-2026-12-15/round6-cellcharge/` only.
No Lean builds. Labels: **[PROVED]** = proved on paper here (finite instances
machine-checked by an independent verifier). **[EXACT-finite]** = verified by
direct computation on named hosts. **[NUMERICAL]** = heuristic search/screening.
**[PROBABILISTIC SKETCH]** = moment calculations sketched with the config counts
named; load-bearing finite refutations do not depend on it. **[KNOWN]** = R4/R5
values cited, not re-proved.

## 0. Verdict

**The charging step is REFUTED [PROVED], with explicit hosts, already at
$n\le 400$.** Consequently (★★) $\sum_{j\le i}c_j\le\binom i2$, (C-cell)
$c_i\le 2i-2$, and (★T) are all false, and the descending-greedy cell route to
$\Omega(\sqrt n)$ via $k\le M(A)$ is dead (not merely wrong in its constant).

Smallest clean host in the tasked search range: layered single-extra-pick
host with $s=20$, $n=268$, greedy $k=21$ (`instances/layered_single_s20.json`):
at the step $i=20\to21$,

$$|N_{21}|=57,\qquad q_{21}=20,\qquad E_{20}=0,\qquad |P_{21}|=0,\qquad
\text{excess}_{\rm open}=57-20-0=+37>0,\qquad E_{21}=-37<0.$$

So even the conditional form of the open step ("assume (★★) up to $i$, i.e.
$E_i\ge0$, prove $|N_{i+1}|\le q_{i+1}+E_i$") is false: here $E_{20}=0$ and
slack${}_P=0$, so (★★) itself fails at $i=21$: $\sum_{j\le21}c_j=247>
\binom{21}2=210$.

Strengthenings, all **[EXACT-finite]** on verified instances and with scaling
fits in §5:

- Single extra pick (clean infinite family, §4, **[PROVED]** modulo the
  random-$S$ existence lemma sketched with full config counts):
  $\sum c\big/\binom{k}{2}\to 4/3$; ratios $1.18,1.24,1.28,1.29,1.30$ at
  $s=20,24,30,40,80$. So even the best quadratic constant $\alpha$ in
  $\sum_{j\le i}c_j\le\alpha\binom i2+\beta i+\gamma$ would need $\alpha\ge4/3$
  from this family alone.
- Depth-1 multi-layer ($L=s=t$ extra picks): ratio
  $\sum c/\binom{k}{2}=1.56,1.78,2.48,3.65$ at $t=20,30,40,60$, fit
  $\approx t/18+0.33$ (slope $0.054$ vs predicted $1/18=0.0556$). No fixed
  $\alpha$ works **[NUMERICAL + probabilistic sketch, §5.2]**.
- Depth-2 ($s=L_1=L_2=t$): ratio to $\binom{k}{2}$ reaches $9.87$ at $t=30$,
  $\sum c/t^4\approx0.049$ stable, $\sum c/\binom{k}{3}$ growing
  $0.17\to0.34$. Suggests no fixed-degree polynomial in $i$ bounds $\sum c_j$
  at all (§5.3, **[NUMERICAL + sketch]**).

This does **not** refute $\Omega(\sqrt n)$ for $M_{\rm pos}(n)$: it refutes the
lemma about descending-greedy cells. On the $s=20$ host the true
$M(A)\ge97$ (ascending-greedy independent set, §6), versus descending-greedy
$k=21$. Unconditional status from the greedy route remains $M(A)\ge\log_2(n+1)$
**[KNOWN, R4]**; $\Omega(\sqrt n)$ for arbitrary positive hosts remains open,
but no proof through $c_i$/$(\star\star)$ can work.

## 1. Definitions (exact restatement from POTENTIAL.md)

Quoted/restated from `round5-potential/POTENTIAL.md` §§1, 2, 5.5. Note the
prompt's tentative parenthetical swaps the roles: in POTENTIAL.md, $q$ counts
**large earlier picks** and $E_i$ is the **accumulated pair slack**; neither is
a priori a concrete set of "empty pairs" (see §3.3).

For finite $A\subset\{1,2,\dots\}$, $M(A)=\alpha(G_A)$, $G_A$ on $A$ with edge
$x\ne y$ iff $x+y\in A$. $M_{\rm pos}(n)=\min_{|A|=n,A>0}M(A)$.

**Descending greedy.** Process $A$ descending; pick $x$ iff adjacent to no
earlier pick, i.e. $x+b\notin A$ for every earlier pick $b$. Picks
$b_1>\dots>b_k$, so $k\le M(A)$; $b_1=\max A$, $b_2$ is the second-largest
element of $A$.

**First blocker / cells (verbatim shape).** Every non-pick $a$ has a first
blocker $b_i$ ($i$ minimal with $a+b_i\in A$; then $b_i>a$), and
$z=a+b_i\in A\cap(b_i,2b_i)$. POTENTIAL.md §1:

> $c_i=\#\{a\in A\text{ non-pick: first blocker of }a\text{ is }b_i\}$,
> $T_i=\sum_{j\le i}c_j+R_i$. The *successor* of a non-pick $a$ is
> $\mathrm{succ}(a)=a+b_{f(a)}$; iterating $\mathrm{succ}$ strictly increases
> and ends at a pick (the *final pick* of $a$).

Write $C_i$ for the $i$-th cell, $f(a)$ for the first-blocker index,
$\mathrm{final}(a)$ for the final pick index. Also
$U_i=\#\{z\in A:b_i<z<2b_i\}$, $R_i=\#\{z\in A:z>b_i\}$,
$S_i=\sum_{j\le i}U_j$, and $n=k+\sum_i c_i\le k+S_k$ (assignment (A), since
$a\mapsto a+b_i$ injects $C_i$ into $A\cap(b_i,2b_i)$, so $c_i\le U_i$).

**The corrected potential (★★) [now refuted].** POTENTIAL.md §5.1:

> **(★★)** $\sum_{j\le i}c_j\le\binom i2$ for every $i$. **[was CONJECTURE]**
> **(C-cell)** $c_i\le 2i-2$ for $i\ge2$.
> **(★T)** $T_i=\sum_{j\le i}c_j+R_i\le i(i-1)$.

**The open step (POTENTIAL.md §5.5, quoted).** Induction on $i$ for (★★) needs
$c_{i+1}\le i+E_i$, where $E_i=\binom i2-\sum_{j\le i}c_j$ is the accumulated
slack. Decompose targets $t=a+b_{i+1}$ ($a\in C_{i+1}$) into pick targets $P$
and non-pick targets $N$: $|P|\le\#\{j\le i:b_j<2b_{i+1}\}=i-q_{i+1}$. It
therefore suffices to prove

> **[OPEN STEP]** $|N_{i+1}|\le q_{i+1}+E_i$,
> where $N_{i+1}=\#\{a\in C_{i+1}:a+b_{i+1}\text{ is a non-pick}\}$,
> $q_{i+1}=\#\{j\le i:b_j\ge 2b_{i+1}\}$, $E_i=\binom i2-\sum_{j\le i}c_j$.

Notation in this report: at step $i\to i+1$ write $b=b_{i+1}$,
$\mathrm{excess}_{\rm open}=|N_{i+1}|-q_{i+1}-E_i$,
$\mathrm{slack}_P=(i-q_{i+1})-|P|\ge0$. Identities (proved, machine-checked in
`scripts/cell_lib.py`):

$$c_{i+1}=|P|+|N|,\qquad E_{i+1}=E_i+i-c_{i+1}=\mathrm{slack}_P-\mathrm{excess}_{\rm open}.$$

Hence the open step is **sufficient but not necessary** for the (★★) step:
(★★) at $i+1$ needs only $\mathrm{excess}_{\rm open}\le\mathrm{slack}_P$.
Our refuting hosts have $\mathrm{slack}_P=0$, so both fail together.
Any non-pick target $t=a+b\in N$ lies in an earlier cell: $t>b$, so
$f(t)\le i$ (its blocker exceeds $t>b_{i+1}$, hence has smaller index).

## 2. What was already known going in [KNOWN, R5 §5.5]

- Top-band case of (★★) **[PROVED in R5]**: if $R_i=i-1$ (all elements
  $>b_i$ are picks, in particular $i\le t_1$), map $a\mapsto\{b_{f(a)},t\}$,
  $t=a+b_{f(a)}$ a pick $\ne b_{f(a)}$; injective since $\{b_f,t\}$ with
  $b_f<t$ determines $a=t-b_f$. Count $\le\binom i2$.
- $\varphi$-injectivity (distinct first blockers on $N$) **refuted**: dyadic
  $c=64,J=5$, step to $b=504$: $|N|=31$ targets share two blockers
  ($1024,1008$). Recomputed here (§3.2): $E_{19}=93$ there, so the step itself
  has huge slack; the *proof attempt* fails, not the inequality.
- Pair-map $(f,\mathrm{final})$ injectivity **refuted** on dyadic
  (multiplicity 16, 112 of 253 pairs used for 202 non-picks).

Python cross-check here: set-based greedy in `scripts/cell_lib.py` agrees with
the R5 bitmask greedy on dyadic16,3 / interval50 / cex8
(`results/scan_existing.json`), and every saved instance below was re-verified
by a separately written naive greedy (`scripts/verify_instances.py`).

## 3. Proof attempts and the exact point of failure

### 3.1 Attempt: charge $N$ to distinct blockers ($|N|\le q+E$ via $\varphi$)

Group $N$ by $f=\mathrm{fb}(t)$, $m_f=|N_f|$. Distinct blockers used:
$D=|\{f:m_f>0\}|\le i$. This gives $|N|\le D+\sum_f(m_f-1)$, and $\sum(m_f-1)$
is the multiplicity excess. Dyadic $b=504$ step: $D=2$, $m=(16,15)$,
$\sum(m_f-1)=29$. Charging needs $29\le q+E-D=19+93-2=110$: true there, but
only because $E_{19}=93$ is huge. No local argument bounds $m_f-1$.

### 3.2 Attempt: bundle multiplicities inside the blocker cell

Prompt-suggested form: for fixed blocker $f$, charge $m_f-1$ extra targets to
"empty pairs inside cell $f$", via distinctness of sums $x+b_f$ ($x\in C_f$).
Two readings, both false:

- *Empty = $C_f\setminus N_f$.* Dyadic $b=504$, $f=18$ ($b_f=1024$):
  $m_{18}=16$ and $c_{18}=16$, so $|C_{18}\setminus N_{18}|=0<15=m_{18}-1$.
  (`scripts/blocker_detail.py`.) The targets **are** the whole cell
  ($512,544,\dots,992$).
- *Empty = pick pairs $\{b_f,b_j\}$, $j<f$, not realised by $\mathrm{succ}$
  (or by $\mathrm{final}$).*
  For $f=18$ the succs $t+1024$ are 16 distinct level-5 elements, 15 of them
  picks (indices $3$–$17$; $1536$ is a non-pick with final pick $3104$);
  the finals are 16 distinct picks (indices $1,3$–$17$). Either way at most
  2 of the 17 pairs $\{b_{18},b_j\}$, $j<18$, are unrealised, and $2<15$.

Distinctness of $x+b_f$ is real but buys the wrong count: it injects $C_f$
into $A\cap(b_f,2b_f)$ (that is $c_f\le U_f$), and summing over $f$ gives
$|N|\le\sum_{f\le i}c_f=\binom i2-E_i$ — the budget appears with the **wrong
sign**. To get $+E_i$ one must charge against pairs *not* used by earlier
cells; but when earlier cells already saturate $\binom i2$ pairs ($E_i=0$,
as in §4 where the top-band injection is a bijection onto all
$\binom s2$ pairs of $S$), there are no unused pairs at all, while
multiplicities $\sum(m_f-1)$ can be $\Theta(s^2)$.

### 3.3 Attempt: abstract pair injection (strengthened induction)

Strengthen (★★) to: there is an injection $\Phi_i:\bigsqcup_{j\le i}C_j
\hookrightarrow\{\text{pairs of }b_1,\dots,b_i\}$. Then $E_i$ is literally the
number of unused pairs, and the step needs $\Phi$ extended to $C_{i+1}$ using
the $i$ new pairs $\{b_{i+1},b_j\}$ plus the $E_i$ old unused ones. This is
equivalent in strength to the numeric step (existence of *some* $\Phi_i$ is,
by Hall/counting, just $\sum_{j\le i}c_j\le\binom i2$ with no coherence), so it
restates rather than proves the open step. The natural candidate
$\Phi(a)=\{b_{f(a)},\mathrm{final}(a)\}$ collides (R5: multiplicity 16 on
dyadic; the 16 preimages of $(19,1)$ have chains $a\to a+1008\to3104$ with
$a=48,80,\dots,272$ — their intermediate succs are distinct non-picks, but
$f$ and $\mathrm{final}$ agree). No choice of features $(f_0,f_1),(f_0,\mathrm{final})$ etc. was injective in R5's 7-feature test. §4 shows the
obstruction is not a shortage of clever features: at $E_i=0$ there is *no*
unused pair to assign to, for any $\Phi_i$, and $c_{i+1}>i$ (the number of new
pairs) on its own refutes extendability.

**Exact missing step, restated:** the step would need
$\sum_{f}(m_f-1)_+\le q_{i+1}+E_i-D$ (multiplicity excess paid by large-blocker
pairs plus global slack). Section 4 gives hosts where the left side is
$\Theta(s^2)$ and the right side is $O(s)$ with $E_i=0$.

## 4. Refutation: the layered single-extra-pick family [PROVED]

### 4.1 Deterministic construction and proof

**Theorem (single layer).** Let $s\ge2$, $M\ge1$, $S\subset(M,2M]$,
$|S|=s$, $D=\{u-v:u,v\in S,u>v\}$. Assume

(i) all positive differences of $S$ are distinct: $|D|=\binom s2$;
(ii) $p<M/2$ and $p\notin D$;
(iii) $X=\{d-p:d\in D,\ p<d<2p,\ d-p\notin D\}$.

Let $A=S\cup D\cup\{p\}\cup X$ (disjoint: $S\subset(M,2M]$,
$D\subset[1,M)$, $\{p\}\subset(0,M/2)\setminus D$, $X\subset(0,p)\setminus D$).
Then descending-greedy picks are exactly $S$ (descending) followed by $p$;
$C$-cells over $S$ are exactly $D$, so $E_s=0$, $q_{s+1}=s$, $P_{s+1}=\varnothing$,
$N_{s+1}=|X|$, $\mathrm{slack}_P=0$, and

$$\mathrm{excess}_{\rm open}=|X|-s,\qquad
|X|=\bigl|D\cap(p,2p)\bigr|-\#\{d\in D\cap(p,2p):d-p\in D\}.$$

In particular the OPEN STEP and (★★) at $i=s+1$ both hold iff $|X|\le s$.

*Proof.*
- $S$ is independent ($x,y\in S\Rightarrow x+y>2M\ge\max A$) and lies above
  every other cluster, so $S$ are the first $s$ picks.
- $d=u-v\in D$ ($u>v\in S$): $d+v=u\in A$ with $v$ an earlier pick, so $d$ is
  a non-pick whose first blocker is in $S$ (indices $1..s$ precede $p$).
  Hence $\sum_{j\le s}c_j=|D|=\binom s2$, $E_s=0$ by (i).
- $p$ is a pick: its only larger picks are $S$, and for $v\in S$,
  $p+v>M$ so $p+v\in A\iff p+v\in S\iff p\in D$, excluded by (ii).
- $a=d-p\in X$: $a+p=d\in A$, so $a$ is blocked by $p$. For $v\in S$,
  $a+v>M$ so $a+v\in A\iff a+v\in S\iff a\in D$, excluded in (iii)
  (also $a<p<M$ so $a\notin S$ automatically). Every other element $>a$ is in
  $S\cup\{p\}\cup D\cup X$, and elements of $D\cup X$ larger than $a$ are
  non-picks (blocked by $S$, resp. by $p$), so $p$ is the first blocker of
  $a$: $a\in C_{s+1}$. Conversely every element of $C_{s+1}$ is in $X$ by the
  same checks. Thus $c_{s+1}=|X|$, all targets $a+p=d\in D$ are non-picks,
  $P=\varnothing$, $N=|X|$.
- $q_{s+1}=\#\{v\in S:v\ge2p\}=s$ since $v>M>2p$ by (ii); $i-q=0=\mathrm{slack}_P+|P|$. ∎

Note the mechanism in one line: the previous stage ($S\cup D$) is the
top-difference host saturating (★★) exactly ($E_s=0$; R5 §5.3), and the new
low cluster $X$ reuses the *same* $D$ elements as non-pick targets for $p$.
There is no pair budget left, yet $|X|$ is a positive fraction of $|D|$.

### 4.2 Existence of $S$ with $|X|=\Theta(s^2)$ [probabilistic lemma]

Fix $p=\lfloor M/3\rfloor$ (so $p<M/2$). Model: each element of $(M,2M]$ is in
$S$ independently with probability $\rho=s/M$; take $M=M(s)$ large (e.g.
$M=\lceil s^6\rceil$). Let $t=|S|$. Standard bounds quoted: Chernoff gives
$t=(1\pm\varepsilon)s$ w.h.p. The bad events, all by first-moment (Markov)
on representation counts and a variance bound:

- *Colliding differences.* A collision gives either two disjoint pairs with
  equal difference (representations $\le M^3$ ambient configs: choose
  difference $d$, then two larger endpoints; 4 distinct elements,
  probability $\rho^4$) or a 3-term equal-gap triple $u-v=v-w$
  ($\le M^2$ configs, probability $\rho^3$).
  Expected representations $\le M^3\rho^4+M^2\rho^3=s^4/M+s^3/M\to0$.
- *Exclusions $Z=\#\{a<p:a\in D,\ a+p\in D\}$.* For each $a$,
  $P(a\in D\wedge a+p\in D)$ is union-bounded by disjoint pair-of-pairs
  ($\le M^2\rho^4$) plus sharing configurations ($O(M\rho^3)$: choose the
  shared site and one endpoint); summing over $a<p\le M$:
  $E[Z]=O(M^3\rho^4+M^2\rho^3)=O(s^4/M+s^3/M)\to0$. So $Z=0$ w.h.p.
- *$p\in D$:* $\le M\rho^2=s^2/M\to0$.
- *Count $Y=\#\{\text{pairs in }S\text{ with difference in }(p,2p)\}$.*
  $E[Y]=\rho^2\sum_{d=p+1}^{2p}(M-d)=(1/6+o(1))s^2$ (the sum is
  $M^2\int_{1/3}^{2/3}(1-x)\,dx+O(M)=M^2/6+O(M)$).
  $\mathrm{Var}(Y)=O(s^3)$: diagonal $O(s^2)$; disjoint ambient pairs are
  independent in this model (covariance $0$); pairs sharing a vertex number
  $O(M^3)$ with covariance $\le\rho^3$, contributing $O(M^3\rho^3)=O(s^3)$.
  Chebyshev: $Y=(1/6\pm\delta)s^2$ w.h.p.

On the good event: $|D|=\binom t2$, $|X|=Y$ (no collisions, $Z=0$),
$E_t=0$, $q=t$, $\mathrm{excess}_{\rm open}=Y-t\ge(1/6-\delta)s^2-(1+\varepsilon)s
\to+\infty$, and
$\sum c/\binom{t+1}{2}=[\binom t2+Y]/\binom{t+1}{2}\to1+\tfrac13=4/3$
(with $\varepsilon,\delta$ chosen small, then $s$ large; diagonalised).
Hence (★★) fails for infinitely many $s$, $\alpha\ge4/3$ is necessary in any
bound $\sum_{j\le i}c_j\le\alpha\binom i2+\beta i+\gamma$, and
$c_{s+1}=|X|\sim s^2/6$ refutes (C-cell) $c_i\le2i-2$ directly. **[PROVED]**
(modulo Chernoff quoted; all config counts above are elementary.)

### 4.3 Verified instances

`scripts/layered_family.py` (sequential construction = §4.1 with the
exclusions built in; verified by `verify_claimed` + independent
`verify_instances.py`):

| $s$ | $n$ | $k$ | $|D|$ | $c_p=|N|$ | $q$ | $E_s$ | excess | $\sum c/\binom{k}{2}$ |
|---|---|---|---|---|---|---|---|---|
| 8 | 49 | 9 | 28 | 12 | 8 | 0 | +4 | 1.111 |
| 12 | 102 | 13 | 66 | 23 | 12 | 0 | +11 | 1.141 |
| 16 | 183 | 17 | 120 | 46 | 16 | 0 | +30 | 1.221 |
| 20 | 268 | 21 | 190 | 57 | 20 | 0 | +37 | 1.176 |
| 24 | 397 | 25 | 276 | 96 | 24 | 0 | +72 | 1.240 |
| 30 | 627 | 31 | 435 | 161 | 30 | 0 | +131 | 1.282 |
| 40 | 1102 | 41 | 780 | 281 | 40 | 0 | +241 | 1.294 |
| 60 | 2425 | 61 | 1770 | 594 | 60 | 0 | +534 | 1.292 |
| 80 | 4308 | 81 | 3160 | 1067 | 80 | 0 | +987 | 1.305 |

($M=s^6$, seed $1000+s$, $p=M/3$ adjusted past $D$; all differences distinct
in every row, $E_s=0$.) Per-blocker detail at $s=20$
(`scripts/blocker_detail.py`): 16 distinct blockers hit, multiplicities
$1,1,1,2,3,3,3,3,3,3,4,4,6,6,5,9$ (sum 57, $\sum(m_f-1)=41$), against budget
$q+E-D=20+0-16=4$.

## 5. Multi-layer strengthenings: no corrected quadratic (or fixed-degree) potential

### 5.1 Sequential layered construction (deterministic validity)

Generalise §4.1: choose descending extra picks $w_1>\dots>w_L$, each assigned a
*target pool* $T_j$ consisting of elements already in the host when $w_j$ is
processed (level 1: $T_j=D$; level 2: $T_j=$ level-1 cell union; …), with
$T_j\subset(0,2w_1]$ and pick intervals decreasing by level (depth-1:
$w_j\in(0,M/3]$; depth-2: level 1 in $(M/6,M/3]$, level 2 in $(0,M/6]$).
Process picks descending; maintain $A_{\rm partial}$ (starts $S\cup D$) and
earlier picks. Prune $w$ if $w\in A_{\rm partial}$ or $w+v\in A_{\rm partial}$
for an earlier pick $v$. Its cell is
$\{t-w:t\in T\cap(w,2w),\ t-w\notin A_{\rm partial},\
t-w+v\notin A_{\rm partial}\ \forall$ earlier picks $v\}$; then add $w$ and
its cell. **[PROVED]** (size argument): sums $w+v$ and $a+v$ with $v$ an
earlier pick exceed $v>w\ge$ every future pick, hence exceed every future cell
element (which is $<$ its own pick $\le w$); same-layer/future hits are
impossible, past hits are excluded by construction. So surviving picks and
cells are exactly the greedy picks/cells of the final host, for *any* choices
of $S$ and $w_j$ (pruning only deletes picks). Code:
`scripts/layered.py:build_sequential`, checked by brute force on every
instance below.

### 5.2 Depth-1 multi-layer ($L$ extra picks, pool $D$)

[EXACT-finite] (`results/layered_family.json`, instances
`layered_depth1multi_t{20,30}.json`):

| $t=s=L$ | $n$ | $k$ | $\sum c$ | ratio to $\binom{k}{2}$ | first-violation excess ($E_i=0$) |
|---|---|---|---|---|---|
| 20 | 1260 | 40 | 1220 | 1.564 | +44 |
| 30 | 3219 | 60 | 3159 | 1.785 | +118 |
| 40 | 7913 | 80 | 7833 | 2.479 | +233 |
| 60 | 26165 | 120 | 26045 | 3.648 | +559 |

Fit (`scripts/small_variants_and_fits.py`): ratio $\approx0.0543\,t+0.33$ for
$t\ge20$, vs the expectation calculation: random $p$ uniform on $(0,M/3]$,
random pair difference $xM$ with density $2(1-x)$,
$E[\text{fraction}]=\int_0^{1/3}2(1-x)\tfrac{3x}{2}dx+
\int_{1/3}^{2/3}2(1-x)(1-\tfrac{3x}{2})dx=\tfrac{7}{54}+\tfrac{5}{54}=\tfrac29$,
so $E[\sum c]=\binom t2\bigl(1+\tfrac29L\bigr)+o(\cdot)$ and with $L=t$,
ratio $\sim t/18$. **[PROBABILISTIC SKETCH]** for the asymptotic statement
(same Bernoulli config counts as §4.2 with $M$ a large polynomial in $t$;
exclusion/pruning losses are $o(t^3)$ for $M$ large enough), **[EXACT-finite]**
for the table. Conclusion: **no** $\alpha,\beta,\gamma$ make
$\sum_{j\le i}c_j\le\alpha\binom i2+\beta i+\gamma$ true at $i=k$; task-5's
"best $\alpha$ from data" is $\alpha(t)\approx t/18$ at scale $t$ — i.e. there
is no finite best $\alpha$.

### 5.3 Depth-2 ($L_1=L_2=t$ extra picks, pools $D$ then level-1 cells)

[EXACT-finite] (`instances/layered_depth2_t{16,20}.json`):

| $t$ | $n$ | $k$ | $\sum c$ | ratio to $\binom{k}{2}$ | level-1 cells | level-2 cells |
|---|---|---|---|---|---|---|
| 12 | 1266 | 36 | 1230 | 1.952 | 273 | 891 |
| 16 | 3468 | 48 | 3420 | 3.032 | 601 | 2699 |
| 20 | 7876 | 60 | 7816 | 4.416 | 1290 | 6336 |
| 24 | 16380 | 72 | 16308 | 6.380 | 2244 | 13788 |
| 30 | 39621 | 90 | 39531 | 9.870 | 4399 | 34697 |

Fits: $\sum c/t^4=0.059,0.052,0.049,0.049,0.049$ (stable $\approx0.049$);
ratio to $\binom{k}{2}\approx0.0105\,t^2$; ratio to $\binom{k}{3}$ grows
$0.17\to0.34$ ($\approx0.011t$). Same sequential lemma with a second pool
level gives, by the same expectation heuristics (level-2 pool = level-1
cells, a positive fraction of which lie in $(q,2q)$ for random level-2 $q$),
$\sum c=\Theta(t^4)$ with $k=3t$: **[NUMERICAL + sketch]**. Iterating the
pool idea to depth $d$ (intervals $(M/(3\cdot2^{\ell-1}),M/(3\cdot2^{\ell-2})]$)
gives $\sum c$ growing like $t^{d+1}$ at $k\approx(d+1)t$ per fixed $d$ —
so no fixed-degree polynomial potential in $i$ bounds $\sum c_j$ either.
The only general bound standing is the exponential one,
$n\le2^k-1$ **[KNOWN, R4 §3.3]**, i.e. $\sum c\le2^k-1-k$; depth-$d$ families
show greedy $k$ can be $O(n^{1/(d+1)})$ for each fixed $d$, so *no* polynomial
lower bound on descending-greedy $k$ in terms of $n$ exists beyond $\log$.

## 6. Search summary (Task 3)

- **Pre-existing hosts** (`scripts/scan_existing.py`, 271 hosts: dyadic grid
  $c\in\{8,\dots,256\}\times J\in\{1,\dots,8\}$, intervals, R5 §4 family,
  topdiff, hillU, 200 random): global max $\mathrm{excess}_{\rm open}=0$
  (no positive host; $0$ is attained e.g. at dyadic early steps and
  throughout topdiff hosts, where $N=0$, $E_i=0$). This explains why R5's 312-host scan
  saw no violation: none of those families contain a low cluster under a new
  pick reusing saturated difference targets. Worst nontrivial dyadic step:
  $b=504$ in dyadic64,5, excess $-81$ ($|N|=31,q=19,E=93$, §3.2).
- **Small layered variants** (`scripts/small_variants_and_fits.py`): 90 hosts
  ($s\in\{8,12,16,20,24\}$, $\theta=p/M\in\{0.05,\dots,0.45\}$,
  $M=s^5$, 2 seeds), $n\le\sim650$: **73 with excess $>0$**, max $+70$ at
  $s=24,\theta=0.3,n=395$. Positive excess occurs across the whole
  $\theta$ range where $\binom s2(2\theta-3\theta^2)\gtrsim s$.
- **Annealing** (`scripts/anneal_excess.py`, fixed-$n$ swaps, score
  $\max\mathrm{excess}_{\rm open}$, 12 s each): from dyadic64,5 ($n=225$):
  7967 iterations, best remains excess $0$ (the seed). From layered-$s20$
  ($n=268$): 10615 iterations, 0 accepted moves at the temperature schedule
  used — the analytic host is an isolated optimum under single swaps (any
  one swap destroys $\approx37$ of excess); best $=$ seed, $+37$, saved as
  `instances/anneal_best_layered_s20.json` (= the §4 instance). Annealing is
  **[NUMERICAL]** only; the refutation is analytic.
- **Independent verification**: `scripts/verify_instances.py` recomputes
  greedy/cells/steps from the definition for all 8 saved instances; all
  stored headline numbers match (`results/verify_instances.json`).

Remark (not load-bearing): ascending greedy on the refuting hosts gives
independent sets of sizes $97$ ($s20$ single, $n=268$), $316$ ($s40$),
$1009$ (depth1-multi $t20$), $7704$ (depth2 $t20$, $n=7876$)
(`scripts/test_ascending.py`). Descending greedy is an exceptionally bad
choice of independent set on sparse layered hosts; $M(A)$ is large there.

## 7. Conditional $\Omega(\sqrt n)$ assembly — status of the constants

Had the OPEN STEP held (with $E_i\ge0$ maintained), induction gives (★★),
then **[KNOWN arithmetic, R5 §6]**: $n=k+\sum c_j\le k+\binom k2=k(k+1)/2$,
so $k\ge(-1+\sqrt{1+8n})/2\sim\sqrt{2n}$, and $k\le M(A)$ gives
$M_{\rm pos}(n)\ge(-1+\sqrt{1+8n})/2$. Constants match dyadic exactly
**[KNOWN, R4 §2]**: for $c=4t,J=t$, $n=2t^2+4t+1$ and $M=2t+2$; at these $n_t$,
$k=2t+1$ allows at most $(2t+1)(2t+2)/2=2t^2+3t+1<n_t$, forcing $k\ge2t+2=M$.
So (★★) $\Rightarrow M_{\rm pos}(n)=\Theta(\sqrt n)$ with matching constant
$\sqrt2$ on both sides. **This implication is now vacuous as a proof route**,
because its hypothesis (★★) is false (§4): on the $s=20$ host,
$n=268$ would force greedy $k\ge\lceil(-1+\sqrt{2145})/2\rceil=23$, but
$k=21$. The dyadic upper bound $M_{\rm pos}(n)=O(\sqrt n)$ **[KNOWN]** is
unaffected; the lower bound $\Omega(\sqrt n)$ for $M(A)$ (not just greedy $k$)
remains open, with $\log_2(n+1)$ the standing greedy-route bound.

Corrected-potential fit (Task 5), summarised: single-layer best constant
$\alpha\to4/3$; depth-1-multi $\alpha(t)\approx t/18+0.33$ (no finite
$\alpha$); depth-2 $\sum c\approx0.049\,t^4$ at $k=3t$ (no fixed-degree
polynomial). Any corrected potential must therefore carry additional state
beyond $i$ (e.g. succ-chain depth / level profile), or abandon descending
greedy. No $\Omega(\cdot)$ constant for $M_{\rm pos}$ follows from cell counts.

## 8. Files and reproducibility

Python 3.11, no external solvers. Workdir = this folder.

```text
python scripts\scan_existing.py                  (271 hosts: global max excess_open = 0; incl. set-greedy vs R5 bitmask crosscheck)
python scripts\quick_test_layered.py             (single-layer spot check s=12..40)
python scripts\quick_test_multi.py               (depth1/depth2 spot checks)
python scripts\layered_family.py                 (Tables in §§4.3, 5.2, 5.3; saves instances)
python scripts\small_variants_and_fits.py        (90 small variants; scaling fits)
python scripts\inspect_steps.py                  (dyadic b=504 detail; layered s20 detail)
python scripts\blocker_detail.py                 (per-blocker multiplicities, §3.2/§4.3)
python scripts\anneal_excess.py --seconds 12 --seed 99
python scripts\test_ascending.py                 (ascending-greedy remark, §6)
python scripts\verify_instances.py               (independent naive verifier, all instances)
```

Results: `results/*.json`. Instances: `instances/layered_single_s{20,30,40}.json`,
`layered_depth1multi_t{20,30}.json`, `layered_depth2_t{16,20}.json`,
`anneal_best_layered_s20.json` (byte-relevant unique evidence for §4 at
$s=20$; deterministic regeneration via `layered_family.py` with the seeds
recorded in each file). Copies `scripts/greedy_potential_r5_copy.py`,
`scripts/counterexample_family_r5_copy.py` are byte copies of the R5 originals
for provenance (not entry points; new code is in `cell_lib.py`/`layered.py`).
Experiment record: `records/2026-12-15-round6-cellcharge-01.md`.
`SHA256SUMS.txt` generated last.

**What this does not show:** no $o(\sqrt n)$ family for $M_{\rm pos}$ (the
refuting hosts have large $M(A)$ via other independent sets); no disproof of
$M_{\rm pos}(n)=\Theta(\sqrt n)$ itself; depth-2/depth-1-multi *asymptotic*
statements are **[NUMERICAL + probabilistic sketch]** (§5), while the
refutation of the OPEN STEP, (★★), (C-cell), (★T) is **[PROVED]** by §4.1–4.2
plus the verified $s=20$ instance. Whether some non-greedy ordering admits a
cell/potential proof of $\Omega(\sqrt n)$ is untouched by this track.
