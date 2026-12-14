# Phase 2 (overnight 2026-12-15): weighted additive-energy capacity W — proofs of W1–W3 and calibration

- **Track / scope:** `experiments/overnight-2026-12-15/phase2-capacity/` only. Proofs on paper
  (complete elementary arguments below); numerics in Python (labelled heuristic where float,
  exact-rational where stated). **No Lean claim; no Lean was run** (a full verify was running
  for another track). Frozen 1/13 releases untouched.
- **Context read:** `AGENTS.md`, `CURRENT_STATUS.md` (no capacity section exists there),
  `experiments/audit/STATUS.md` §H (ρᵢ, multiplicities, why naive energy/maxrep decay fails —
  AUD-07 hybrid counterexample §H.2), Phase-1 `REFUTATION.md` and coordinator
  `RETENTION-NOTES.md` (for §6 stress test only).

## 0. Definitions, conventions, and two corrections

Let ambient group be ℝ, ℤ, ℤᵈ, or any torsion-free abelian group (so that $y\mapsto 2y$ is
injective and midpoints are unique). $F,X,Y$ are **finite nonempty** sets unless stated.

$$E(p)=\sum_s (p*p)(s)^2,\qquad (p*p)(s)=\sum_{x+y=s}p(x)p(y)\ \text{(ordered pairs)},$$
$$W(F)=1/\min_p E(p)\quad\text{over } p\ge0,\ \sum_{x\in F}p(x)=1,\ \operatorname{supp}p\subseteq F.$$

**Graph convention (audit convention).** $G(X,Y)$ has vertex set $X$ and edges between
*distinct* $x\ne x'$ iff $(x+x')/2\in Y$, i.e. $x+x'\in 2Y$. $\alpha(G(X,Y))$ is the max
independent-set size (no edge inside). This is audit STATUS §A line 46.

> **Correction C1 (prompt parenthetical).** The task statement parenthesised the edge condition
> as "$x+y\in Y$" while writing the conclusion with $\sum_{y\in Y}(p*p)(2y)$. These two do not
> match: the displayed formula is the *midpoint* convention above. Under the literal
> sum convention (edge iff $x+x'\in Y$, $Y$ a sum-target), the identical proof gives
> $\sum_x p(x)^2+\sum_{s\in Y}(p*p)(s)\ge 1/A$. Constants are unchanged. Below, $Y$ always
> means the midpoint target, so the formula is as printed in the task.

> **Correction C2 (where $\sum\psi$ is taken).** In W3, $\sum\psi=W(F)$ holds for the sum over
> the **whole ambient group** (support $\subseteq F+F-F$), *not* over $F$ alone.
> $\sum_{x\in F}\psi(x)\le W(F)$ in general, and can be $\ll W(F)$ (toy Phase-1 layers:
> $\sum_F\psi/W = 0.29,0.17,0.12$; §6.2). Any downstream use equating $\sum_F\psi$ with $W$
> (e.g. RETENTION-NOTES line 68) is an overestimate by the factor $W/\sum_F\psi$.

**Verdict summary (details below).**

| Lemma | Verdict |
|---|---|
| W1 | **Proved on paper, constant exactly $1/A$** (midpoint convention). Diagonal explicitly accounted. |
| W2 | **Proved on paper, exactly as proposed:** $W(X)\le A^2(1+\sqrt{|Y|})^2\le 4A^2|Y|$ ($Y\ne\varnothing$); also $|X|\le W(X)\le|X+X|$. The step $\sum p^2\le\sqrt{E(p)}$ is **true with constant 1** (proved). |
| W3 | **Proved on paper** by elementary perturbation (no KKT machinery needed); $\psi\ge1$ on $F$, $=1$ on $\operatorname{supp}p$, $\psi\ge0$ ambient, $\sum_{\rm ambient}\psi=W(F)$. Endpoint cases included. |
| W3-dual (bonus) | **Proved on paper:** $\min_F\psi_p\ge c>0 \Rightarrow E(q)\ge c^4E(p)\ \forall q$, i.e. $W(F)\le c^{-4}/E(p)$. This certifies the calibration brackets. Not a formal consequence of KKT alone (E is quartic, nonconvex in p) — it uses the special convolution structure. |
| Calibration | Numerical (float optimizer) **plus exact-rational brackets** $[W_{\rm lo},W_{\rm hi}]$ of relative width $<0.83\%$ for all 39 cases. Mass-split/$\psi$-profile statements are float-candidate statements. |

---

## 1. Lemma W1 — exact constant $1/A$

**Statement.** Let $X,Y$ be finite, $X\ne\varnothing$, $G=G(X,Y)$ as above, and
$\alpha(G)\le A$ (hence $A\ge\alpha\ge1$). Then for every probability $p$ on $X$,
$$\sum_{x\in X}p(x)^2+\sum_{y\in Y}(p*p)(2y)\ \ge\ \frac1A.$$

### 1.1 The needed Motzkin–Straus bound, proved by mass transfer

Let $H$ be the complementary graph on $X$ for distinct pairs: $u\sim_H v$ ($u\ne v$) iff
$u+v\notin 2Y$ (midpoint $\notin Y$). Cliques in $H$ are exactly independent sets in $G$, so
$\omega(H)=\alpha(G)\le A$.

**Lemma MS.** For any probability $p$ on $X$,
$\sum_{\{u,v\}\in E(H)}p_up_v\le \tfrac12(1-1/A)$.

*Proof.* Maximise $f(p)=\sum_{\{u,v\}\in E(H)}p_up_v$ over the simplex (compact, continuous;
maximiser $p^*$ exists). If $\operatorname{supp}p^*$ is not a clique, pick nonadjacent
$u\ne v$ in the support. Shifting mass: $p_u\mapsto p_u-\varepsilon$, $p_v\mapsto p_v+\varepsilon$
(other coordinates fixed) changes $f$ by $\varepsilon(A_v-A_u)$ where
$A_u=\sum_{w\sim_H u}p_w$, $A_v=\sum_{w\sim_H v}p_w$ — there is no $p_up_v$ term since $u\not\sim_H v$,
and all other terms are affine in $\varepsilon$. Push $\varepsilon$ to an endpoint
($\varepsilon=p_u$ or $\varepsilon=-p_v$, whichever does not decrease $f$): one support point
is eliminated, no new support is created, $f$ does not decrease. Repeat; support size drops by
≥1 each time, so after finitely many steps we reach a maximiser $q$ supported on a clique
$K$, $|K|=m\le\omega(H)\le A$. On a clique,
$f(q)=\sum_{u<v\in K}q_uq_v=\tfrac12\bigl((\sum q)^2-\sum q^2\bigr)=\tfrac12(1-\sum q^2)
\le\tfrac12(1-1/m)\le\tfrac12(1-1/A)$,
using $\sum_{K}q^2\ge1/m$ (Cauchy, $(\sum_K q)^2\le m\sum_K q^2$) and $m\le A$ (so $1/m\ge1/A$).
Since $p^*$ was already a maximiser, $f(p)\le f(p^*)=f(q)\le\tfrac12(1-1/A)$ for all $p$. ∎

### 1.2 Assembly, with diagonal accounting

Write $q=p*p$, $E_G=\sum_{\{u,v\}:u+v\in2Y}p_up_v$ (distinct unordered, midpoint in $Y$),
$E_H$ analogously (midpoint $\notin Y$). Total mass over ordered pairs:
$$1=\Bigl(\sum_xp_x\Bigr)^2=\sum_xp_x^2+2E_G+2E_H. \tag{1}$$
By Lemma MS, $2E_H\le 1-1/A$. Hence from (1), $\sum_xp_x^2+2E_G\ge 1/A$.

Now the $2y$-sum, ordered pairs, diagonal separated:
$$\sum_{y\in Y}q(2y)=\sum_{\substack{(u,v)\ \text{ordered}\\ u+v\in2Y}}p_up_v
=\underbrace{\sum_{u\in X\cap Y}p_u^2}_{\text{diagonal }u=v\in Y,\ \ge0}
+2E_G,$$
because an ordered diagonal pair $(u,u)$ contributes iff $2u\in2Y$, i.e. $u\in Y$ (the graph
has no loops, but the convolution sum *does* include the diagonal — this term is the only
difference between the two sides), and ordered off-diagonal pairs contribute exactly $2E_G$.
Therefore
$$\sum_xp(x)^2+\sum_{y\in Y}(p*p)(2y)=\sum_xp_x^2+D_Y+2E_G\ge\sum_xp_x^2+2E_G\ge\frac1A.\qquad\blacksquare$$

**Constant check.** The constant is exactly $1/A$ (not $1/2A$), with the ordered-pair
convention above: the factor 2 from ordered pairs cancels the $\tfrac12$ in Motzkin–Straus.
Tight examples: $X=\{x\}$, $Y=\varnothing$, $p=\delta_x$: LHS $=1=1/A$ ($A=\alpha=1$).
$X=\{0,1\}$, $Y=\varnothing$, $p$ uniform: LHS $=\tfrac12=1/A$ ($A=\alpha=2$).
Brute-force check on 150 random small graphs (α by enumeration, rational p) in
`scripts/verify_theory.py`: all pass, slack $A\cdot$LHS$-1$ attains 0. If $A$ is real with
$\alpha\le A$, the same proof gives $1/A$ (monotonicity in $\omega\le A$).

---

## 2. Lemma W2 — $W(X)\le A^2(1+\sqrt{|Y|})^2\le4A^2|Y|$, and $|X|\le W\le|X+X|$

**Statement.** With $G(X,Y)$, $\alpha(G)\le A$ as in W1, $X$ finite nonempty:
$W(X)\le A^2(1+\sqrt{|Y|})^2$. If $Y\ne\varnothing$ then $W(X)\le4A^2|Y|$.
Unconditionally, $|X|\le W(X)\le|X+X|$.

### 2.1 Two convolution identities (used here and in W3)

Extend $p,q$ by 0 to the ambient group. Define autocorrelation
$A_p(t)=\sum_xp(x)p(x-t)=(p*\tilde p)(t)$, $\tilde p(x)=p(-x)$; note $A_p(t)\ge0$ and
$A_p(0)=\sum_xp(x)^2$.

**Identity I.** $\sum_s(p*q)(s)^2=\sum_tA_p(t)A_q(t)$.

*Proof.* LHS $=\sum_{a+b=c+d}p_ap_cq_bq_d$ (expand both convolutions with common sum $s$).
RHS $=\sum_{a-c=b-d}p_ap_cq_bq_d$. The relabelling $(a,b,c,d)\mapsto(a,d,c,b)$ is a bijection
mapping the condition $a-c=b-d\iff a+d=c+b$ to $a'+b'=c'+d'$ and preserving the term
$p_ap_cq_bq_d$. All sums are finite. ∎

In particular $E(p)=\sum_tA_p(t)^2$ (take $q=p$), hence
$$\Bigl(\sum_xp(x)^2\Bigr)^2=A_p(0)^2\le\sum_tA_p(t)^2=E(p),\qquad\text{i.e.}\qquad
\sum_xp(x)^2\le\sqrt{E(p)}, \tag{2}$$
with constant 1. (Equivalent elementary view: $E(p)$ expanded in quadruples
$a+b=c+d$ contains the injective subfamily $(x,x',x',x)$ whose sum is $(\sum p^2)^2$.)

### 2.2 Upper bound on W

Let $p$ be any probability on $X$, $U=\sum_xp(x)^2$, $V=\sum_{y\in Y}(p*p)(2y)$.
By (2), $U\le\sqrt{E(p)}$. By Cauchy–Schwarz over $y\in Y$ (the values $2y$ are distinct),
$V\le\sqrt{|Y|}\,\bigl(\sum_{y\in Y}(p*p)(2y)^2\bigr)^{1/2}\le\sqrt{|Y|}\sqrt{E(p)}$.
W1 gives $1/A\le U+V\le\sqrt{E(p)}\,(1+\sqrt{|Y|})$, i.e.
$E(p)\ge 1/\bigl[A^2(1+\sqrt{|Y|})^2\bigr]$ for **every** $p$. Taking the minimum and inverting,
$W(X)\le A^2(1+\sqrt{|Y|})^2$. If $Y\ne\varnothing$, $|Y|\ge1$ so $1\le\sqrt{|Y|}$ and
$1+\sqrt{|Y|}\le2\sqrt{|Y|}$, giving $W(X)\le4A^2|Y|$. ∎

*Edge case $Y=\varnothing$:* the bound $W\le A^2$ still holds ($V=0$), but $4A^2|Y|=0$ is false;
nonemptiness is essential for the second form. (Then $\alpha=|X|$, so $A\ge|X|$ and the bound is
weak; $|X+X|$ below is better.)

### 2.3 $|X|\le W(X)\le|X+X|$

*Upper:* $p*p$ is supported on $X+X$ and sums to 1, so by Cauchy–Schwarz
$1\le|X+X|\,E(p)$ for all $p$; hence $\min E\ge1/|X+X|$, $W\le|X+X|$.
*Lower:* for uniform $p_u$ on $X$, $(p_u*p_u)(s)=r(s)/|X|^2$ with
$r(s)=\#\{(x,y)\in X^2:x+y=s\}\le|X|$ and $\sum_sr(s)=|X|^2$. Thus
$E(p_u)=\sum_sr(s)^2/|X|^4\le|X|\sum_sr(s)/|X|^4=1/|X|$, so $\min E\le1/|X|$, $W\ge|X|$. ∎

Useful consequences (proved identically): **monotonicity** $F'\subseteq F\Rightarrow W(F')\le W(F)$
(simplex inclusion); **translation/dilation/reflection invariance** $W(F+t)=W(cF)=W(-F)=W(F)$
($c\ne0$); and $W(F)\ge1/E(p_u)=|F|^4/\sum_sr(s)^2\ge |F|^2/\max_sr(s)$.

---

## 3. Lemma W3 — the dual certificate ψ at a minimiser, and dual sufficiency

**Statement.** Let $p$ minimise $E$ on the simplex over finite nonempty $F$ (a minimiser exists:
simplex compact, $E$ a quartic polynomial, hence continuous). Extend $p$ by 0, $\tilde p(x)=p(-x)$,
$$\psi(t)=\frac{(p*p*\tilde p)(t)}{E(p)}.$$
Then $\psi(t)\ge0$ everywhere; $\psi(t)=1$ wherever $p(t)>0$; $\psi(t)\ge1$ for all $t\in F$;
and $\sum_{t\in\text{ambient}}\psi(t)=W(F)$.

### 3.1 Gradient (factor 4, reflection)

For $t\in F$, with $q=p*p$,
$\partial q(s)/\partial p_t=2p(s-t)$ in all cases: if $s-t\notin F$ both sides are 0 (no term of
$q(s)$ involves $p_t$ with a nonzero partner); if $s-t\in F$, $s-t\ne t$, the terms $u=t$ and
$u=s-t$ each contribute $p(s-t)$; if $s=2t$ the single term $p_t^2$ contributes $2p_t=2p(s-t)$.
Hence
$$\frac{\partial E}{\partial p_t}=\sum_s2q(s)\cdot2p(s-t)=4\sum_sq(s)p(s-t)
=4\,(q*\tilde p)(t)=4\,(p*p*\tilde p)(t), \tag{3}$$
since $(q*\tilde p)(t)=\sum_sq(s)\tilde p(t-s)=\sum_sq(s)p(s-t)$. No sign error: the reflection
enters exactly as $\tilde p(t-s)=p(s-t)$. (Finite-difference check in `verify_theory.py`:
max error $5.9\times10^{-11}$.)

### 3.2 Elementary perturbation (avoids KKT constraint-qualification issues)

Let $S=\operatorname{supp}p\ne\varnothing$. Fix $t\in F$, $u\in S$, $t\ne u$. For
$0\le\varepsilon<p(u)$, $p_\varepsilon=p+\varepsilon(\delta_t-\delta_u)$ is feasible, so
$\phi(\varepsilon)=E(p_\varepsilon)\ge\phi(0)$ and the right derivative is $\ge0$:
$\phi'(0)=\partial_tE-\partial_uE=4[\,\mathrm{triple}(t)-\mathrm{triple}(u)\,]\ge0$ by (3), where
$\mathrm{triple}(t)=(p*p*\tilde p)(t)$. Thus $\mathrm{triple}(t)\ge\mathrm{triple}(u)$ for all
$t\in F$, $u\in S$. Swapping roles for $t,u\in S$ gives equality on $S$: triple is a constant
$C_0$ on $S$, and $\ge C_0$ on all of $F$ (in particular at points where $p(t)=0$ — these are
exactly the inequality constraints, handled directly by the one-sided feasible curve; no
LICQ/KKT invocation needed, and the argument is valid at simplex corners).

Euler homogeneity ($E(\lambda p)=\lambda^4E(p)$) gives
$\sum_{t\in F}p_t\,\partial_tE=4E(p)$, i.e. $\sum_tp_t\,\mathrm{triple}(t)=E(p)$.
The left side is $C_0\sum_{S}p_t=C_0$. Hence $C_0=E(p)$: triple $=E(p)$ on $S$, $\ge E(p)$ on $F$.
Dividing by $E(p)>0$ gives $\psi=1$ on $S$, $\psi\ge1$ on $F$. Nonnegativity is termwise.
Finally $\sum_{t\in\mathrm{ambient}}\mathrm{triple}(t)=(\sum p)^2(\sum\tilde p)=1$ (finite sums),
so $\sum_{\mathrm{ambient}}\psi=1/E(p)=W(F)$. ∎

Remarks: (i) any global minimiser works (the argument uses only global⇒feasible-direction
optimality); non-uniqueness is harmless. (ii) $\psi(t)\ge1$ is claimed only for $t\in F$;
for $t\notin F$, $\psi$ is generally $\ge0$ but can be $<1$ (values off $F$ were never tested
by feasible perturbations). (iii) $F$ need not be symmetric: $\tilde p$ is supported on $-F$,
$\psi$ on $F+F-F$, all formulas are on the ambient group.

### 3.3 Dual sufficiency (bonus; this is what certifies the numerics)

$E$ is **not** convex in $p$ (quartic), so (3.1)–(3.2) alone would only be necessary conditions.
For this specific functional they are also sufficient, via Identity I:

**Corollary.** Let $p\in\Delta_F$ and $c=\min_{x\in F}\psi_p(x)>0$. Then every
$q\in\Delta_F$ satisfies $E(q)\ge c^4E(p)$. In particular $\psi_p\ge1$ on $F$ implies $p$ is a
global minimiser, and in general $W(F)\le c^{-4}/E(p)$.

*Proof.* For any $q$: $\sum_xq(x)\,\mathrm{triple}_p(x)
=\sum_s(p*p)(s)(p*q)(s)$ (expand triple and swap finite sums). Cauchy–Schwarz in $s$, then
Identity I, then Cauchy–Schwarz in $t$ with $E=\sum_tA^2$:
$$\Bigl(\sum_xq_x\mathrm{triple}_p(x)\Bigr)^2\le E(p)\sum_s(p*q)(s)^2
=E(p)\sum_tA_p(t)A_q(t)\le E(p)\sqrt{E(p)E(q)}.$$
If $\psi_p\ge c$ on $F$, the left inner sum is $\ge cE(p)$ (q supported on F), so
$c^2E(p)^2\le E(p)^{3/2}E(q)^{1/2}$, i.e. $E(q)\ge c^4E(p)$. ∎

(Rational-arithmetic checks of every identity above: `verify_theory.py`, 60 trials × 6 identities,
0 failures; dual-chain inequality max ratio $0.999884\le1$ over 200 float trials.)

### 3.4 A family solved exactly: strong Sidon sets

If $F$ is strong Sidon (all sums $a+b$, $a\le b$, distinct; $|F|=n$), uniform $p$ is an exact
global minimiser and $W(F)=n^3/(2n-1)$. Indeed $r(s)\in\{1\text{ (}s=2a),2\text{ (}s=a+b,a\ne b)\}$,
so $E(p_u)=(2n-1)/n^3$; and for $t\in F$,
$\#\{(a,b,c):a+b-c=t\}=2n-1$ (Sidon forces $\{a,b\}=\{c,t\}$ as multisets:
$n$ choices for $(a,b)=(c,t)$ plus $n-1$ reversed with $c\ne t$), so
$\mathrm{triple}_{p_u}(t)=(2n-1)/n^3=E(p_u)$, $\psi\equiv1$ on $F$, and §3.3 applies.
Hence $W/|F+F|\to1$; capacity per point $W/|F|\approx n/2$ is unbounded as $n\to\infty$.
(Greedy Sidon and $\{2^i\}$ in §4 are instances; there the exact bracket collapses to a point
whenever $n\mid M$ in the rounding, since uniform counts are then exact.)

---

## 4. Calibration: method and honest labelling

**Float part (heuristic).** Minimise $E(p)$ over the simplex by multi-start SLSQP
(analytic gradient (3), starts: uniform + Dirichlet/block starts; seeds fixed in code).
**Exact part.** Round the float candidate to rational counts $k_i/M$, $M=10000$ (largest
remainder). Then $E(k/M)$ and $\psi_{k/M}$ on $F$ are computed in exact integer arithmetic:
$W_{\rm lo}=1/E(k/M)$ is a rigorous lower bound on $W$ (feasible point), and with exact
$c=\min_F\psi$, $W\le W_{\rm lo}/c^4$ (§3.3) is a rigorous upper bound; we also cap by $|F+F|$
(W2). All 39 cases have $c\ge0.9979$ and bracket relative width $<0.83\%$ — so the *values* of
$W$ below are certified to <1%, while *mass splits / ψ profiles* of the float candidate are
labelled numerical evidence (a different exact minimiser with the same $E$ is not ruled out
by the bracket alone; in practice all starts converged to the same $E$).

Full table + machine-readable data (sets, candidate $p$, exact $E_{\rm num}$/$c$ strings):
`results/calibration.md`, `results/results.json`. Reproduce: `python scripts/run_calibration.py`
(~6 s; Python 3.11.9, NumPy 2.4.6, SciPy 1.16.3).

### 4.1 Headline table (selected cases; $W_{\rm cand}$ float, bracket exact)

| family | case | $|F|$ | $|F{+}F|$ | $W$ | $W/|F|$ | $W/|F{+}F|$ |
|---|---|---|---|---|---|---|
| interval | $N=4$ | 4 | 7 | 6.12 | 1.53 | 0.874 |
| interval | $N=32$ | 32 | 63 | 54.82 | 1.71 | 0.870 |
| interval | $N=256$ | 256 | 511 | 444.6 | 1.74 | 0.870 |
| sparse rand. | $N{=}256,\delta{=}0.5$ | 134 | 501 | 431.6 | 3.22 | 0.862 |
| sparse rand. | $N{=}512,\delta{=}0.1$ | 58 | 745 | 580.3 | 10.01 | 0.779 |
| two blocks | $64{+}64$ | 128 | 381 | 294.7 | 2.30 | 0.773 |
| two blocks | $128{+}8$ | 136 | 405 | 355.9 | 2.62 | 0.879 |
| hybrid (§H.2-style) | block85 + 19 sparse | 104 | 606 | 488.1 | 4.69 | 0.805 |
| hybrid | block128 + 17 sparse tail | 145 | 1104 | 796.2 | 5.49 | 0.721 |
| Sidon greedy | $n=50$ | 50 | 1275 | 1262.6 | 25.25 | 0.990 |
| product | $12\times12$ | 144 | 529 | 400.8 | 2.78 | 0.758 |
| Ruzsa tower toy | $d{=}3,R{=}3$ | 54 | 868 | 620.6 | 11.49 | 0.715 |
| separated APs | $40{+}30{+}20$ | 90 | 686 | 569.6 | 6.33 | 0.830 |
| interval+isolated pt | $64 + \{100000\}$ | 65 | 192 | 154.0 | 2.37 | 0.802 |

### 4.2 What the calibration shows (verdicts)

1. **$W$ is $\Theta(|F+F|)$ empirically, not $\Theta(|F|)$.** Across all 39 cases
   $W_{\rm cand}/|F+F|\in[0.618,0.990]$. The driver of large $W$ is a large, flatly-represented
   sumset, not $|F|$ itself.
2. **Intervals:** $W/N$ increases slowly $1.53\;(N{=}4)\to1.74\;(N{=}256)$ with
   $W/|F+F|\approx0.870$ stable; uniform $p$ already gives $W_{\rm lo}/N\approx1.50$, the optimiser
   gains a factor $\approx1.16$ at $N=256$ via a U-shaped density (at $N=32$: endpoint mass
   $3.19\times$ uniform, centre $0.66\times$). Single APs are dilations: identical $W$ (checked).
3. **Sparse random / Sidon / tower:** $W/|F|$ large (up to $25.3$ for Sidon $n=50$, exact by §3.4)
   because $|F+F|\gg|F|$ while $W/|F+F|$ stays $\approx0.72$–$0.99$. These families **retain
   capacity far above $|F|$** — capacity does not decay with $|F|$; it tracks $|F+F|$.
4. **Separated blocks and hybrids — the "concentrates on one dense block" guess is refuted
   numerically.** Equal blocks $64{+}64$: mass $0.500/0.500$, $W=294.7 = 2.67\times W(\text{one block})$.
   Unequal $128{+}8$: the 8-point block (5.9% of points) gets $21.3\%$ of the mass;
   $W=1.60\times W([128])$. $128{+}32$: small block gets $29.7\%$ mass. One isolated point added
   to $[64]$ gets $14.0\%$ mass and raises $W$ by $39\%$. Audit-style hybrid (85-block + 19 sparse
   points): mass $49.8\%/50.2\%$ — the 19 sparse points carry half the mass ($\approx4.5\times$
   per-point mass of block points) and $W=3.32\times W(\text{block85})$. Block128 + 17-point sparse
   tail: mass $56/44$, $W=3.59\times W([128])$. Adding a component with (mostly) disjoint sums
   *increases* $W$ substantially; the optimiser spreads mass to exploit new sum values.
   (Caveat: mass splits are float-candidate values; $W$ values are bracket-certified.)
5. **Products $[n]\times[n]$** (base-encoded, carry-free): $W/|F|$ rises $2.34\to2.78$
   ($n=4\to12$), consistent with the tensor heuristic $W\approx W(\text{interval }n)^2/n\to\approx3.0$
   (labelled heuristic scaling, not a theorem here). $W/|F+F|\approx0.76$.
6. **Ruzsa tower toys** ($d{=}2,3$, $R{=}3,4$; carry-free layered balls, base-$Q$ encoded):
   $W/|F|=7.4$–$11.5$, all layers carry substantial mass. These sets are sparse in their range,
   hence large sumsets — same mechanism as (3).
7. **Densest retention loss** is the geometric-tail case ($W/|F+F|=0.618$): still $\Theta(|F+F|)$.

**Answer to "which families retain large W despite decreasing |F|":** precisely those with
$|F+F|\gg|F|$ and flat representations (sparse random, Sidon, tower, separated-block/hybrid
with a sparse component). Dense families (intervals, products, overlapping APs) have
$W/|F|$ bounded by small constants ($\approx1.7$–$2.8$ in the tested range).

---

## 5. (Reserved numbering: calibration mass-split caveat)

Mass splits quoted in §4.2(4) and §6 come from the float SLSQP candidate (verified near-optimal
*in value* by the exact bracket). They are **numerical evidence**, not theorems about every
exact minimiser. The $W$ values themselves are bracket-certified as described in §4.

---

## 6. Stress test (task 6): Phase-1 hybrid family vs backward retention propagation

Phase-1 (`REFUTATION.md` §1) family, literal parameters: $N$ large, $\lambda=\log(2N)$,
$q=\lambda^{-1/2}$, $B=\lceil10\lambda^2\rceil$, $h=\lfloor\log\lambda/(4\log3)\rfloor$,
$I_i=[1+iB,N-iB]$, one backbone $R$ (Bernoulli($q$) per label, reused),
blocks $J_i^k$ of length $\ell_i=\lfloor N/(2\cdot3^i)\rfloor$ concentric at $N/4,3N/4$,
$F_i=(J_i^1\cup J_i^2)\cup(R\cap I_i)$, $|F_i|\approx N/3^i$, ratios $\approx1/3$, $a_i\le C_\ast\lambda^3$,
for $i\le h$ only. Retention target (RETENTION-NOTES): $W(F_t)>N/(8A^2)$ at
$t_R=\lceil4\log_2(2A)\rceil$, $A=C\lambda^3$ (so a further cheap step would contradict W2-ceiling).

### 6.1 Toy-scale exact optimisation (sparse regime — distorted, labelled)

`scripts/stress_phase1_family.py` part A: $N=1024$, $q=0.02$, $B=24$, $i=1,2,3$ (exact optimizer +
exact brackets as in §4). Here $Nq^2=0.41$ (backbone in sparse/Sidon-like regime — *not* the literal
$Nq^2=N/\lambda\to\infty$ regime; see §6.3 for the literal scaling).

| $i$ | $\ell_i$ | $|F_i|$ | backbone-only pts | $W$ | mass blk1 | mass blk2 | mass backbone-only | $\sum_F\psi/W$ |
|---|---|---|---|---|---|---|---|---|
| 1 | 170 | 354 | 14 | 1219 | 0.363 | 0.371 | 0.266 | 0.290 |
| 2 | 56 | 125 | 13 | 741 | 0.316 | 0.310 | 0.374 | 0.169 |
| 3 | 18 | 49 | 13 | 412 | 0.252 | 0.247 | 0.500 | 0.119 |

Findings (float candidate; $W$ bracket-certified): the minimiser does **not** concentrate on one
block — the two blocks carry near-equal mass throughout, and the $\approx$13 backbone-only points
carry $27\%\to50\%$ of the mass. $\psi\equiv1.0000$ on all of $F_i$ (full support at the optimum,
consistent with W3), and $\sum_F\psi/W=|F_i|/W$ falls to $0.12$: most $\psi$-mass lies outside $F_i$.

### 6.2 Literal-regime scaling estimate (paper estimate + large-scale candidate scan)

In the literal regime $\ell_h/N\approx\tfrac12\lambda^{-1/4}\to0$ **and** $Nq^2=N/\lambda\to\infty$.
Two candidate distributions already separate the components:

- *Backbone-only, uniform:* for $R\subset[N]$ Bernoulli($q$), $m\approx qN$,
  $\mathbb E\,r_R(s)\approx q^2t(s)$ ($t(s)$ = triangular pair count), $\sum_s(\mathbb E r)^2\approx\tfrac23q^4N^3$,
  and the variance contribution is $O(q^2N^2)$ (partial-overlap pairs collapse to the pair or its
  reverse), so $\mathbb E\,E(p_{\rm unif,R})\approx \frac{2}{3N}+O\!\bigl(\frac1{q^2N^2}\bigr)$
  (estimate; whp refinement by per-$s$ Chernoff for $\mu_s\gg\log N$, edges negligible).
  Hence $W(F_h)\ge W(R\cap I_h)\gtrsim \tfrac32N$ (estimate). Numerically (part C, $q=N^{-1/4}$):
  $E\cdot N = 0.713\;(N{=}4096)\to0.672\;(N{=}65536)$, approaching $2/3$ as predicted.
- *Blocks-only:* two equal intervals of length $\ell_h$, separated: $W\approx2.67\,W([\,\ell_h])\approx4.6\ell_h
  =\Theta(N\lambda^{-1/4})$ (§4.2(4) scaling), negligible against $\Theta(N)$.

Component-mass tradeoff (scaling heuristic): with collective block mass $m$, block–block energy
contributes $\asymp m^4/\ell_h$ (narrow peaks, §4.2(4)); forcing this to $O(1/N)$ requires
$m=O(\lambda^{-1/16})\to0$, and balancing against the backbone term $(1-m)^4\cdot\frac{2}{3N}$ drives
$m^*\to0$ polynomially. Part B scan ($N=8192$, $q=1/16$, $\ell=128$, mixture
$\beta\cdot\mathrm{Unif}(R)+(1-\beta)\cdot(\text{interval-optimal blocks})$) confirms the direction:
best grid value $\beta^*=0.90$ with $1/E=11316$ ($=1.38N$), vs blocks-only $1/E=592$ and
backbone-only $1/E=11240$; best-candidate $\psi$ means are $0.99$ (blocks) and $1.00$ (backbone),
i.e. $\psi\approx1$ on $F_h$, not indicator-like and not small.

**$\psi$ profile verdict (literal regime, estimate):** the exact minimiser is expected to have
full support on $F_h$ (backbone-dominant, blocks with vanishing collective mass but positive
per-point mass), so by W3 $\psi=1$ on **all** of $F_h$ — both blocks and backbone. It cannot be
"small" anywhere on $F_h$ (W3 forbids $\psi<1$ there), and it is not concentrated on one block.
Ambiently, $\sum_\text{ambient}\psi=W(F_h)=\Theta(N)$ (between $\approx1.5N$ above and
$|F_h{+}F_h|\le2N$), while $\sum_{F_h}\psi=|F_h|\approx N\lambda^{-1/4}$, a fraction
$\approx\lambda^{-1/4}\to0$ of the total; the rest spreads over $F_h{+}F_h{-}F_h\subseteq[-N,2N]$
where $\psi$ is a coarse-grained $O(1)$ smooth function (triple convolution of the limiting
density), in particular **not small on empty boxes inside $[0,N]$**. Also
$D:=\sum p^2/E(p)\approx\tfrac32\sqrt\lambda\to\infty$ for the backbone candidate — this family
is in the *high-$D$* regime, not the $D=O(1)$ low-spectrum regime.

### 6.3 Retention at reachable steps, and propagation losses

*Retention itself at $i=h$:* trivially $W(F_h)\ge|F_h|\approx N\lambda^{-1/4}$ (W2 lower bound +
Phase-1 concentration), exceeding the threshold $N/(8A^2)=N/(8C^2\lambda^6)$ by a factor
$\approx 8C^2\lambda^{23/4}\to\infty$ (and heuristically $W(F_h)\gtrsim\tfrac32N$ by §6.2).
So (R)-type retention **holds with huge slack at every reachable $i\le h$**; the Phase-1 family
does not refute retention.

*Plain backward propagation:* the box recurrence loss $(2^dA)$ per step over $t$ steps has
log-loss $t(\log A+d\log2)$. At $t=h\approx\frac{\ln\lambda}{4\ln3}$ this is
$\approx0.684\,(\ln\lambda)^2$ nats (leading term), against available slack at $h$ of only
$\approx\frac{23}{4}\ln\lambda$ (trivial bound) — ratio $\to\infty$ (numerically $4.1$ at
$\lambda=10^{16}$ and growing $\propto\ln\lambda$). Hence plain $(2^dA)$-per-step propagation
proves **less than the trivial bound already at reachable $h$**: as a proof method for retention
it fails outright (this matches RETENTION-NOTES' conclusion, with one arithmetic correction:
$(2^dA)^t$ for $t=C_1\log_2A$ has $\log_A$-value $t(1+d/\log_2A)\approx C_1\log_2A$, i.e. loss
$A^{\Theta(\log A)}=\exp(\Theta((\log A)^2))$, **not** $A^{C_1+o(1)}$ as written in
RETENTION-NOTES lines 49–55. Correct budget: total log-loss $\le C_0\log A$ over
$t=C_1\log_2A$ steps forces *average per-step factor $\exp(O(1))$* — the factor $A$ must be
removed per step by ψ-weighting, $d=O(1)$ alone does not rescue an $A$-per-step recurrence.)

*Too short to test (R) at $t_R$:* $h/t_R\to\frac{1/(4\ln3)}{12/\ln2}=\frac{\ln2}{48\ln3}\approx0.0131$.
Structurally the family also stops at the crossover $i_*$ with $D_{i_*}\approx qN$
($3^{i_*}=\sqrt\lambda$, $i_*=\frac{\ln\lambda}{2\ln3}\approx2h$): beyond $i_*$ the backbone
($\approx qN$ points, barely shrinking since $I_i$ shrinks by $B$/step) dominates $|F_i|$,
ratios $n_{i+1}/n_i\to1$ violate the halving premise, and the $\alpha$-hitting argument needs
backbone density $\gtrsim\lambda^{-1/2}$ (Phase-1 §5.D), so the backbone cannot be thinned to
extend the chain. $t_R/i_*\to38$. No cheap chain from this family reaches $t_R$.

**Distinguishing verdict (as requested):**
1. *Plain* backward propagation with $(2^dA)$ loss/step is refuted as a retention proof —
   it fails already at reachable $i\le h$, where retention is nevertheless true trivially.
   Method failure $\ne$ retention failure.
2. A hypothetical ψ-weighted propagation with $\exp(O(1))$ loss/step (total $A^{O(1)}$) is
   **not tested** by this family at $t_R$: the family is too short by a factor $\approx76$ in
   steps ($h/t_R\to0.013$). "Family too short to test retention" is the correct verdict for (R).
3. The specific hope that $\psi$ is small off $F_t$ (to control empty-box error terms) is
   **contradicted in the literal regime**: $\psi=1$ on $F_h$, $\psi=\Theta(1)$ smooth on the
   ambient range, $\sum_{F_h}\psi/W\to0$. Any successful argument must handle empty boxes by a
   mechanism other than pointwise decay of this $\psi$ (e.g. Bohr boxes adapted to $p^*$ —
   but here $D\to\infty$, so the $d=O(1)$ spectrum hypothesis itself fails for this $p^*$).
   This obstructs the skeleton as written in RETENTION-NOTES §"Attempted proof skeleton"
   (compounded by Correction C2: $\sum_{F_t}\psi=W(F_t)$ there is false; $\sum_{F_t}\psi\le W$,
   with ratio $\to0$ here — the inequality direction survives, the quantitative main term does not).

---

## 7. Evidence paths, reproduction, limitations

- Proofs: this file (§§1–3, §3.4, §6.2–6.3 scaling estimates labelled as such).
- Scripts: `scripts/capacity.py` (Problem/optimizer/exact bounds),
  `scripts/run_calibration.py`, `scripts/verify_theory.py`, `scripts/stress_phase1_family.py`.
- Results: `results/results.json`, `results/calibration.md`, `results/verify_theory.json`
  (all checks PASS), `results/stress_phase1.json`, `results/stress_phase1.md`.
  Reproduce (workdir = this directory): `python scripts/verify_theory.py && python scripts/run_calibration.py && python scripts/stress_phase1_family.py`.
- Limitations: float optimiser values are heuristics (values of $W$ are bracket-certified <1%;
  mass splits are candidate-specific); toy/analogue regimes in §4–§6 are explicitly distorted
  scalings of the literal families (in particular $Nq^2$ regimes differ — flagged at each use);
  §6.2 backbone asymptotics are estimates with the concentration step sketched, not a full
  whp proof (Phase-1 §5 supplies the analogous Chernoff machinery for the events it needs).
- Experiment record: `EXPERIMENT.md` (template form), SHA-256 list therein.

**Bottom line for Phase 3:** W1 ($1/A$ exact), W2 ($4A^2|Y|$), W3 (ψ certificate + dual
sufficiency with $c^4$ loss) are all proved with the proposed constants (modulo Corrections
C1–C2). Calibration says $W(F)\approx\Theta(|F+F|)$ across dense and sparse families alike.
The Phase-1 hybrid family retains capacity $\Theta(N)$ at its reachable depth $h$ and does not
refute retention; plain $(2^dA)$-per-step backward propagation cannot prove retention (loss
$\exp(\Theta((\log\lambda)^2))$ already at $h$, and $A^{\Theta(\log A)}$ at $t_R$), and the
$\psi$-decay/empty-box hope fails in this regime. Retention at $t_R$ remains untested by this
family — it is simply too short ($h/t_R\to0.013$).
