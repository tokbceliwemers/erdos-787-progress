# Round 8 Triage-2 — explicit positive Ruzsa-tower host refuting universal $M_{\rm pos}(n)\ge c\sqrt n$

Date: 2026-12-15. Folder: `experiments/round8-reachability/pos-counterexample/` only.
No Lean builds. Labels: **[PROVED]** = proved on paper here (finite instances
machine-checked exactly). **[EXACT-finite]** = exact integer enumeration for the
named $d$. **[KNOWN]** = cited from R3/R4/R7 or historical notes, not re-proved.

## 0. Verdict

1. **The construction is correct [PROVED].** For every integer $d\ge1$, with
   $r=16d$, $b=8d+1$, $C=2b^d$, $e(x)=\sum_{j=0}^{d-1}x_jb^j$,
   $$H_d=\bigcup_{0\le i\le r}\{\,2^i(C+e(x)):\textstyle\sum_jx_j^2\le r-i\,\}$$
   is a finite set of **positive integers**, $|H_d|\ge 9^d$, and the conflict
   graph on $H_d$ has a clique cover by the (layer, parity) classes, whence
   $$M(H_d)\le r2^d+1=16d\,2^d+1.$$
   Hence $M(H_d)/\sqrt{|H_d|}\le(16d2^d+1)/3^d\to0$.
2. **Consequence [PROVED].** $\liminf_{n\to\infty}M_{\rm pos}(n)/\sqrt n=0$ along
   $n=n_d=|H_d|$. Therefore there are **no** $c>0,N_0$ with
   $M_{\rm pos}(n)\ge c\sqrt n$ for all $n\ge N_0$:
   $$M_{\rm pos}(n)=\Omega(\sqrt n)\quad\text{over ALL positive hosts is FALSE,}$$
   and so is the all-$n$ statement $M_{\rm pos}(n)=\Theta(\sqrt n)$ conjectured
   in R3/R4. This is a subsequence (liminf) statement only; it does **not** prove
   $M_{\rm pos}(n)=o(\sqrt n)$ for all $n$ (see §7).
3. **Scope match.** The definition used in POTENTIAL2 §1 (and POS-LOWER §1,
   POS-THEORY §1) is exactly "finite $A\subset\{1,2,\dots\}$, no bound on
   $\max A$". $H_d$ meets it verbatim (§1). Width-restricted variants are not
   refuted (§8).
4. **Attribution.** This is Ruzsa's lattice-ball tower mechanism, corroborated
   by local historical notes (§9) — including an explicit positive-integer
   guarded realization already on file. **No novelty is claimed** for the
   mechanism. The brief's specific "Sudakov–Szemerédi–Vu pp.130–131" page
   attribution is **not corroborated by any local file** and is not relied on.
5. **Route retirement (recommendation, §8).** Retire every proof route to
   $\Omega(\sqrt n)$ that would apply to all positive hosts: R4 potential (★),
   R5 (**), R7 ($\star\star\alpha$)/($\star\star2$), and BC1+BC2 (BC2-C with any
   fixed $C$). Surviving statements need an extra hypothesis excluding towers
   (bounded width / interval / dyadic-family-internal).

## 1. Definitions matched verbatim

POTENTIAL2 §1: "For finite $A\subset\{1,2,\dots\}$, $M(A)=\alpha(G_A)$, $G_A$ on
$A$ with edge $x\ne y$ iff $x+y\in A$. $M_{\rm pos}(n)=\min_{|A|=n,A>0}M(A)$."
POS-LOWER §1 and POS-THEORY §1 ($g_{\rm pos}$) are the same definition.
There is no restriction $\max A\le Cn$, $\max A/\min A\le\text{const}$, or
$A\subseteq[1,n]$ in $M_{\rm pos}$ (such caps appear only in separate
width-restricted tracks, e.g. POS128). Each $H_d$ below is finite, consists of
positive integers (§3), so $M_{\rm pos}(n_d)\le M(H_d)$ for $n_d=|H_d|$.

## 2. Construction

Fix integer $d\ge1$. Put $r=16d$, $b=8d+1$, $C=2b^d$, and for $x\in\mathbb Z^d$
$e(x)=\sum_{j=0}^{d-1}x_jb^j$ (a linear form; not digit-normalised).
Let $B_s=\{x\in\mathbb Z^d:\sum_jx_j^2\le s\}$. Layer $i$ ($0\le i\le r$) is
$2^i\bigl(C+e(B_{\,r-i})\bigr)$, and $H_d$ is their union.
The conflict graph $G_{H_d}$ has edge $u\ne v$ iff $u+v\in H_d$; $M(H_d)$ is
its independence number $\alpha$.

## 3. Line-by-line verification

### 3.1 Digit bound, injectivity of $e$, bound on $|e(x)|$ [PROVED]

If $x\in B_r$ then $x_j^2\le\sum_kx_k^2\le r=16d\le(4d)^2$ (as $d\ge1$), so
$|x_j|\le4\sqrt d\le4d$; for $d=1$, $|x_0|\le4$ exactly. Hence every digit of
every vector occurring in any layer satisfies $|x_j|<b/2=(8d+1)/2$.

*Injectivity.* If $e(x)=e(y)$ with all $|x_j|,|y_j|\le4d$, put
$\delta_j=x_j-y_j\in[-8d,8d]$; then $\sum_j\delta_jb^j=0$. Mod $b^1$ gives
$b\mid\delta_0$, and $|\delta_0|\le8d<8d+1=b$, so $\delta_0=0$; divide by $b$
and induct on $j$. Thus $\delta\equiv0$: $e$ is injective on the whole digit
range $[-4d,4d]^d$, in particular on $B_r\supseteq\bigcup_iB_{r-i}$.

*Size.* Using the crude bound $|x_j|\le4d$,
$|e(x)|\le\sum_j|x_j|b^j\le4d\sum_{j<d}b^j=4d\,\frac{b^d-1}{b-1}=\frac{b^d-1}{2}$,
because $b-1=8d$ so $4d/(b-1)=1/2$ **exactly** (boundary case in the brief:
equality $(b^d-1)/2$, but still $<b^d/2$). At $d=1$ this is $|x_0|\le4=(9-1)/2$.
In particular $C+e(x)\ge2b^d-(b^d-1)/2=(3b^d+1)/2>0$.

### 3.2 Layers positive and disjoint [PROVED]

Every layer-$i$ value lies in
$2^i\bigl[C-\tfrac{b^d-1}{2},\,C+\tfrac{b^d-1}{2}\bigr]
=2^i\bigl[\tfrac{3b^d+1}{2},\tfrac{5b^d-1}{2}\bigr]
\subseteq2^ib^d[1.5,\,2.5]$.
Successive intervals are disjoint:
$\text{high}_i=2^i\frac{5b^d-1}{2}<2^i(3b^d+1)=\text{low}_{i+1}$
(since $5b^d-1<6b^d+2$). All values $>0$. With §3.1, representation of an
element of $H_d$ as $2^i(C+e(x))$ is unique, so
$|H_d|=\sum_{i=0}^r|B_{r-i}|$ exactly (script-confirmed for $d=2,3,4$).

### 3.3 $n_d=|H_d|\ge9^d$ [PROVED]

Layer $0$ contains the cube $[-4,4]^d$: each coordinate contributes
$x_j^2\le16$, so $\sum_jx_j^2\le16d=r$. Its $9^d$ points have distinct
$e$-values (§3.1), hence $n_d\ge9^d$ from layer $0$ alone, and
$\sqrt{n_d}\ge3^d$. (Upper sanity: $\log n_d=\Theta(d)$ — lower bound $d\log9$;
upper bound via $\sum_j|x_j|\le\sqrt{d\sum x_j^2}\le4d$ and counting sign/
support/composition choices, $\le(r+1)(4d+1)2^{6d}$. The brief's
"$n=\exp(\Theta(d\log d))$" is **not** justified by the crude cube bound it
cites (that gives only $O(d\log d)$ above) and is not used; the sharp order is
$\Theta(d)$ in the exponent by the $L^1$ count just given. Only $n_d\ge9^d$
is needed below.)

### 3.4 Key step: same layer + same parity $\Rightarrow$ clique [PROVED]

Let $i<r$ and $x\ne y\in B_{r-i}$ with $x\equiv y\pmod2$ coordinatewise.
Put $u=2^i(C+e(x))$, $v=2^i(C+e(y))$ (distinct, by §3.1–3.2).
Since $x+y$ is even coordinatewise, $z:=(x+y)/2\in\mathbb Z^d$, and
**by linearity of $e$ as an integer** (no carry question arises — $e$ is the
plain sum $\sum x_jb^j$, so $e(x)+e(y)=e(x+y)$ identically),
$$u+v=2^i\bigl(2C+e(x)+e(y)\bigr)=2^i\bigl(2C+2e(z)\bigr)=2^{i+1}\bigl(C+e(z)\bigr).$$
Parallelogram identity:
$\|z\|^2=\tfrac12(\|x\|^2+\|y\|^2)-\tfrac14\|x-y\|^2$.
Distinct same-parity integer vectors differ by a **nonzero** even vector, so
some coordinate differs by $\ge2$ in absolute value and
$\|x-y\|^2\ge4$. Hence
$\|z\|^2\le(r-i)-1=r-(i+1)$, i.e. $z\in B_{r-(i+1)}$, so $u+v$ **is** the
layer-$(i+1)$ element for $z$, and $u+v\in H_d$: $u,v$ are adjacent in $G_{H_d}$.

Therefore each class $\{(i,\varepsilon):i<r,\ \varepsilon\in\{0,1\}^d\}$ is a
clique (empty classes allowed). Layer $r$ has $B_0=\{0\}$, one element, counted
as one singleton block. An independent set meets each class in $\le1$ point, so
$$M(H_d)\le r\cdot2^d+1=16d\,2^d+1.$$
No claim about cross-layer or cross-parity edges is needed (or made).

### 3.5 Ratio $\to0$ and refutation of the quantifiers [PROVED]

$M_{\rm pos}(n_d)\le16d2^d+1$ and $\sqrt{n_d}\ge3^d$, so
$0\le M_{\rm pos}(n_d)/\sqrt{n_d}\le(16d2^d+1)/3^d$.
For $d\ge2$, $(3/2)^d=(1+\tfrac12)^d\ge\binom d2\tfrac14=\tfrac{d(d-1)}8$
(single binomial term $j=2$), hence
$(16d2^d+1)/3^d\le\frac{128}{d-1}+3^{-d}\to0$.
If $c>0,N_0$ satisfied $M_{\rm pos}(n)\ge c\sqrt n$ for all $n\ge N_0$, choosing
$d$ with $n_d\ge N_0$ and the ratio $<c$ gives a contradiction. ∎

## 4. Exact enumeration $d=2,3,4$ [EXACT-finite]

Script `scripts/enumerate_small.py` builds $H_d$ as exact Python integers
($d=4$: $|H_4|=451\,689$ elements, $\max H_4\approx4.4\times10^{25}$), asserts
$e$-injectivity on the union ball, layer disjointness, positivity, cube
inclusion, top singleton, and verifies every (layer, parity) class is a clique
two independent ways: **Method A** (direct big-integer $u+v\in H_d$ for every
unordered pair; $d=2,3$) and **Method B** (every ordered pair chunked in numpy:
midpoint integral, $\|z\|^2\le(r-i)-1$, and
$(C+e(x))+(C+e(y))=2(C+e(z))$). Pair counts agree where both run.

| $d$ | $r$ | $b$ | $n_d=|H_d|$ exact | $\sqrt{n_d}$ | $M\le r2^d+1$ | enumerated blocks | $\max|e|$ exact vs $(b^d-1)/2$ | pairs checked A / B |
|---|---|---|---|---|---|---|---|---|
| 2 | 32 | 17 | 1,713 | 41.4 | 129 | 128 | 87 vs 144 | 14,176 / 14,176 |
| 3 | 48 | 25 | 28,155 | 167.8 | 385 | 380 | 3,826 vs 7,812 | 1,572,559 / 1,572,559 |
| 4 | 64 | 33 | 451,689 | 672.1 | 1,025 | 1,008 | 287,496 vs 592,960 | — / 176,816,828 |

($\max|e|$ attained at $(-2,-5)$, $(-1,-3,-6)$, $(0,0,0,-8)$ respectively;
runtime $\approx$42 s total, $d=4$ Method B $\approx$41 s.) At these small $d$
the bound still exceeds $\sqrt{n_d}$ (ratios 3.1, 2.3, 1.5) — the refutation is
asymptotic, as expected. Results: `results/small_enumeration.json`.

## 5. $d=16$ by exact inequalities only [EXACT arithmetic, no enumeration]

Script `scripts/d16_inequalities.py` uses big integers only; $H_{16}$ is
**not** enumerated. $r=256$, $b=129$,
$C=2\cdot129^{16}=11\,761\,571\,700\,513\,038\,418\,396\,412\,943\,011\,842$,
boundE $=(129^{16}-1)/2=2\,940\,392\,925\,128\,259\,604\,599\,103\,235\,752\,960$.
Layer-0 theoretical interval
$[\,8\,821\,178\,775\,384\,778\,813\,797\,309\,707\,258\,882,\;
14\,701\,964\,625\,641\,298\,022\,995\,516\,178\,764\,802\,]$.
Checks: $(4d)^2\ge r$; $2(4d)=128<129=b$; $4d\sum_{j<16}b^j=(b^{16}-1)/2$
exact; $\text{high}_i<\text{low}_{i+1}$ for all $i<256$; cube $16d=r$.
Headline:
$$M(H_{16})\le256\cdot2^{16}+1=16\,777\,217\;<\;43\,046\,721=3^{16}\le\sqrt{n_{16}},$$
ratio $16777217/43046721\approx0.3897$ (also $(16\,777\,217)^2<9^{16}$).
First $d$ with $r2^d+1<3^d$: $d=14$ ($3\,670\,017<4\,782\,969$, ratio 0.767;
$d=13$ ratio 1.069). Full table $d=1..32$: `results/d16_inequalities.json`.

## 6. Challenges attempted (all resolved against the brief's critics)

- **Carries in $e(x)+e(y)$?** None: $e$ is a linear form on $\mathbb Z^d$;
  $e(x)+e(y)=e(x+y)$ is an identity of integers, no normalisation involved.
- **$|e|=(b^d-1)/2$ boundary?** Equality holds for the crude digit bound, but
  $(b^d-1)/2<b^d/2$ strict, and layer separation only needs this. $d=1$ checked.
- **Midpoint norm drop?** $\|x-y\|^2\ge4$ is sharp (e.g. $\pm e_1$ at $s=1$);
  drop of exactly $1$ suffices and is attained.
- **Terminal layer?** $i=r$ excluded from classes; $B_0=\{0\}$ singleton. ✓
- **Empty parity classes?** Counted in $r2^d+1$; the bound only strengthens
  when empty classes are dropped (enumerated blocks column, §4).
- **Distinct-pair convention?** Clique edges use $x\ne y\Rightarrow u\ne v$. ✓
- **Subsequence vs all $n$?** The brief's "$M(H)=o(\sqrt n)$" is along
  $n_d\to\infty$; this refutes the $\forall n\ge N_0$ statement but does not
  interpolate to all $n$ (§7). Anyone quoting it as $M_{\rm pos}(n)=o(\sqrt n)$
  for all $n$ would be overclaiming.

## 7. What is NOT shown

No all-$n$ upper bound $M_{\rm pos}(n)=o(\sqrt n)$: padding $H_d$ up to the
next $n_{d+1}$ with isolated (superincreasing) elements would add $\Theta(n_d)$
independent points, destroying the ratio; deleting points can *raise* $M$.
Exact values $\alpha(G_{H_d})$ are not computed (only the clique-cover upper
bound). Nothing here improves any unrestricted lower bound ($g(n)$,
the frozen 1/13 theorem), all untouched.

## 8. Route-retirement recommendation

**Dies (refuted for arbitrary positive hosts; do not retry without a new
hypothesis):**
- $M_{\rm pos}(n)\ge c\sqrt n$ for all large $n$; $M_{\rm pos}=\Theta(\sqrt n)$.
- R4 potential (★) $S_i+R_i\le2i^2-2i$ and R5 (**) $\sum c_j\le\binom k2$ as
  universal lemmas (each would imply $\Omega(\sqrt n)$; already refuted on
  other hosts in R5/R6, now necessarily false on $H_d$ for large $d$).
- R7 ($\star\star\alpha$) $\sum c_j\le\binom\alpha2$ / ($\star\star2$):
  on $H_d$, $\sum c_j=n-k\ge9^d-\alpha$ while $\binom\alpha2=O(d^24^d)=o(9^d)$.
- BC2-C ($t_j\le C\alpha$, any fixed $C$): layer 0 (size $\ge9^d$) lies in an
  interval of ratio $<2$, hence meets $\le2$ dyadic bands, so some $t_j\ge9^d/2
  \gg\alpha$. BC1+BC2 as a route is dead (BC1 alone is not addressed).

**Survives (different statements; hypotheses exclude $H_d$):**
- Dyadic family exact $M=c/4+J+2$ and $M_{\rm pos}(n)=O(\sqrt n)$ upper bound
  (R3/R4) — true but no longer sharp along $n_d$.
- $M_{\rm pos}(n)\ge\log_2(n+1)$ (R4 §3.3) — consistent ($\log n=\Theta(d)\ll M$
  bound $O(d2^d)$).
- Width-restricted variants: interval hosts $[1,n]$, $A\subseteq[1,Cn]$,
  fixed-width caps (POS128-style), bounded $\max A/\min A$. $H_d$ violates
  $\max A\le Cn$ eventually: $\max H_d\ge2^rC$ while
  $n_d\le(r+1)(2\lfloor\sqrt r\rfloor+1)^d$, and the ratio $\to\infty$ already
  under this crude bound (script: $\log_{10}$ of the lower-bound ratio is
  $84.4$ at $d=16$). Any $\Omega(\sqrt n)$ claim must now carry such a
  hypothesis explicitly.
- Open replacement: behaviour of $M_{\rm pos}(n)$ at **non-subsequence** $n$,
  and the optimal positive subsequence rate (the prior guarded tower with
  radius parameter $2^d$ recovers Ruzsa's $\exp(O(\sqrt{\log n}))$ scale;
  the present $r=16d$ choice is a minimal, self-contained witness against
  $\sqrt n$ only).

## 9. Attribution (precise, from local files)

- Historical note `experiments/historical/1-13bound/paper/dyadic_localization_barrier.md`
  §1: $A_i=2^i(c+B_{r-i})$, called "the nested-ball construction of Ruzsa"
  (doi:10.1007/s11139-005-0826-4), first-coordinate bands disjoint,
  same-layer/same-parity midpoint in next layer, $2^d$ parity classes, last
  layer singleton; positive-integer transfer by a generic positive linear form.
- `.../paper/luna_thinning_sparse_chart_obstruction_2026-12-05.md` §§"exact
  positive integer tower", "layer/parity clique cover": explicit guarded
  $\mathbb Z^{d+1}$ tower $\{(2^i,2^i(c+u)):u\in B_{R-i}\}$, $R=2^d$, base-$Q$
  carry-free $\Phi_Q$ into $\mathbb Z_{>0}$, clique cover $R2^d+1$. Read
  independently here, that family already has $M\le4^d+1$ with
  $\log n=\tfrac12(\log2)d^2+O(d\log d)$, i.e. the same liminf conclusion —
  the POS $\Theta(\sqrt n)$ conjecture in R3/R4 overlooked this on-file
  positive realization (its "must use a non-level mechanism" remark is
  superseded). The present scalar balanced-digit encoding (centre $C=2b^d$,
  magnitude-separated layers, $r=16d$) is a streamlined specialisation of the
  same mechanism, verified from scratch; no generic Freiman projection or
  guard coordinate is needed.
- The brief's "Sudakov–Szemerédi–Vu pp.130–131" attribution: **no local file
  mentions it** (local SSV citations concern Cor. 4.6 / Lemma 5.2 of the
  Erdős–Moser paper). Mark it unverified; credit Ruzsa (2005) for the mechanism.

## 10. Files and reproducibility

Python 3.11.9, numpy 2.4.6. No Lean builds. Workdir = this folder.

```text
python scripts\enumerate_small.py          (d=2,3,4 full enumeration, ~42 s)
python scripts\d16_inequalities.py         (d=16 exact inequalities only, <1 s)
```

Results: `results/small_enumeration.json`, `results/d16_inequalities.json`.
Experiment record: `records/2026-12-15-round8-pos-counterexample-01.md`.
`SHA256SUMS.txt` generated last.
