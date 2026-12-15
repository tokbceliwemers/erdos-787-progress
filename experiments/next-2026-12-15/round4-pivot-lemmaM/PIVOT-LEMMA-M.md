# Round 4 Track R4-B — Averaged pinned Lemma M for the collective pivot

Date: 2026-12-15. Folder: `experiments/next-2026-12-15/round4-pivot-lemmaM/`.
Scripts: `scripts/families.py`; log `results/run_log.txt` (exit 0).

**Status labels.** [Lean-checked] = read verbatim in canonical tree
`erdos-787-progress/proofs/analytic/Erdos787Analytic/` (no build).
[Paper proof] = complete argument here. [Numerical] = `results/run_log.txt`.
[Conditional] = under a named missing statement.
No Lean built/modified; frozen releases untouched; only this folder written.

**Sources read.** Canonical `AGENTS.md`; `round3-pivot/PIVOT.md` in full;
`round2-threshold/THRESHOLD.md` in full; frozen Lean
`Sub435Gram435.lean` (full: `gram_shortcut` 61–66, `gram_k` 116–128,
`one_pivot` 172–218, `tilt` 250–322, `weighted_pivot` 326–360),
`Sub441GraphInd.lean` (`pairProd438/Zval438` 164–170, `incProd438` 174–177,
`pivot_term_abs_le438` 772–835, `two_sided438` 865–881),
`GraphCount.lean` (`uniformGridRawMoment` 572–578,
`uniformGridRawMoment_transpose` 587–638, `uniformGridRawMoment_eq_source_block`
647–664, `uniformGridRawMoment_one_eq_rowMeanMoment` 674–685).

---

## 0. Verdict

**Lemma M as stated in PIVOT §4.4 is refuted. PIVOT′ itself is not refuted;
no extremal family blocks it. The product-lemma route via Lemma M is dead;
a corrected pinned-ratio statement (M′′, §6) is equivalent to the missing
PIVOT′ step itself. Unconditional exponent remains $E=13$ ($a=2$, frozen).
Conditional on M′′ with $\Lambda=O(k^2)$ (downstream-sufficient, §7),
$E=2a+9$ for every $a>0$, even $d_0\ge2$ constant, infimum $E=9$.**

Three independent failures, each decisive:

1. **M1 and the variance input are false for every $d\ge2$.**
   $E_{\mu_A}E_yF_{ij}^{2k}=O(1)$ and $\mathrm{Var}=O(1/k+1/d)$ fail already
   at $A=\varnothing$ for random-sign kernels $F=1\pm\varepsilon$
   ($\varepsilon=\tfrac12$ fixed) and for $\mathfrak B/0$ kernels
   ($F=\mathfrak B$ w.p. $1/\mathfrak B$, else $0$; $\mathfrak B=4$ fixed),
   with $M=|X_i|$ chosen large (depending on $k,p,d$) so Row$_d$/C2$_d$/G2k
   all pass (§2, [Paper proof]; numerics §2, `run_log.txt`).
   Root cause: PIVOT §4.1's identity $EF^{2k}=U_{1,2k}$ is **false**;
   $U_{1,2k}=E_x r(x)^{2k}$ for row means $r$ [Lean-checked,
   `GraphCount:674–685`], and $EF^{2k}\ge E_xr(x)^{2k}$ by Jensen, with
   strict gap $\Theta(1)$ vs $\exp(\Theta(k))$ in the families above.
   Consequently $\tau^2=O(1/k)$ from G2k alone is also false
   ($\tau^2=\varepsilon^2$, resp. $\mathfrak B-1$).

2. **M2 ($\lVert d_i\rVert_2=O(1)$) is false when $d<k$.**
   Tensor product of two-value row kernels ($R=\lfloor k/2d\rfloor$
   coordinates, §3.2) passes Row$_d$/C2$_d$/G2k with $B=1$ and has
   $\lVert d_0\rVert_2^2=\rho^{R}\approx\exp(0.228\,k/d)\to\infty$,
   while $\Lambda=\Theta(k^2/d)$ (PIVOT′ holds). Numerics:
   $k=128,d=2$: $\lVert d_0\rVert_2^2=2.28\times10^6$ [Numerical].
   For $d\ge k$ M2 is **open** (no counterexample found) but insufficient
   anyway by (1). The suggested invariant
   $\lVert d_i-1\rVert_2\le C\sqrt{|A|/k}$ is false already at $|A|=2$
   (§3.1, two exact counterexamples).

3. **Even the implication "M1+M2 $\Rightarrow$ product lemma" needs M1
   essentially alone** (Lyapunov: $E(C-1)^2\le (EC^{2k})^{1/k}-2(1-1/d)+1
   =O(1/k+1/d)$ given $EC^{2k}=O(1)$), and M2 cannot transfer M1 from
   uniform because the uniform bound itself is false. Transfer via
   $\lVert q_A\rVert_2$ loses $\exp(\Theta(k^2\log\mathfrak B))$ in the
   $\mathfrak B/0$ family while marginals stay $O(1)$ there (§4.3).

PIVOT′ with weakened $\Lambda=O(k^2)$ (not $O(k^2/d)$) already suffices
downstream by PIVOT §3 tolerance $(\star)$ $\Lambda_k<2Lk^2-2\log k$,
$L\ge4\times10^4$; spike/tensor families saturate $\Lambda=\Theta(k^2/d)$
so $\Lambda=o(k^2/d)$ is impossible, but no family gives $\Lambda\gg k^2/d+k$.

---

## 1. Exact restatement of Lemma M (from Lean tilt definitions)

### 1.1 Setup [Lean-checked definitions]

Vertices $[k]$, finite nonempty $X_i$, uniform product $\mu=\bigotimes\mathrm{unif}_{X_i}$.
For $i<j$, $F_{ij}:X_i\times X_j\to[0,B]$. Tests at general $d\ge2$, $p$ even $\ge2$,
$((4B)^k)^3\le2^p$ (PIVOT §2):
```
Row_d : ∀x, E_y F_ij(x,y) ≥ 1-1/d
C2_d  : U_{2,d(p+1)}(F_ij) ≤ 2^{p+1}
G2k   : U_{2k,kp}(F_ij) ≤ 2^{kp}
```
where $U_{r,s}(K)=E_{x^r}\big[(E_y\prod_aK(x_a,y))^s\big]
=E_{x^r,y^s}\prod_{a,b}K(x_a,y_b)$ (`GraphCount:572–578,647–664`).

`pairProd438 Fij I w = ∏_{i<j∈I}Fij i j (w i)(w j)` (`Sub441:164–166`),
`Zval438 Fij I = E_w pairProd438` (`:168–170`). Write $Z_I$, $P_I$ for these.

**Tilted measure.** For $A\subseteq[k]$ with $Z_A>0$ (if $Z_A=0$, PIVOT′ is
already false), $\mu_A$ on $\prod_{i\in A}X_i$ is defined by
$d\mu_A/d\mu = q_A := P_A/Z_A$. In Lean's `tilt`/`pivot_term_abs_le438`
(`Sub435:250–322`; `Sub441:772–835`) the same density is split at a pivot
$\ell\in A$ as $q_0(z)=P_{A\setminus\ell}(z)/M$, $q_1(x,z)=$`incProd438`$(A,\ell)$
with $M=Z_A$ (`Sub441:826–827`); $E[q_0E_xq_1]=1$ is $E_\mu q_A=1$.

**Marginal density.** For $i\in A$,
$d_i^{(A)}(x) := E_\mu[q_A\mid W_i=x]$, a density wrt uniform on $X_i$
($E_xd_i=1$). With $B=A\setminus\{i\}$ and $P_i(x,w_B)=\prod_{j\in B}
F_{ij}^{\mathrm{or}}(x,w_j)$ (oriented: $F_{ij}(x,w_j)$ if $i<j$,
$F_{ji}(w_j,x)$ if $j<i$),
$$d_i^{(A)}(x)=\frac{Z_B}{Z_A}\,E_{w_B\sim\mu_B}\big[P_i(x,w_B)\big].\tag{1}$$
[Paper proof: integrate $q_A=(Z_B/Z_A)q_B\cdot P_i$ over $w_B$.]
Note $d_i^{(A)}-1$ is exactly the ANOVA $\{i\}$-component of $q_A$ under
$\mu$ (conditional expectation kills all other components).

**Pinned ratio.** Insert the maximum $j_0\notin A$ (as in `two_sided438`,
`Sub441:901–962`). Every $i\in A$ has $i<j_0$. Put
$H_{A,j_0}(w_A)=E_y\prod_{i\in A}F_{ij_0}(w_i,y)$, $y\sim\mathrm{unif}_{X_{j_0}}$.
Then $Z_{A\cup\{j_0\}}/Z_A=E_{\mu_A}H$ [Paper proof: `pairProd_insert_max438`,
`Sub441:288–297`].

### 1.2 Product lemma inputs (PIVOT §4.3–4.4)

Joint space $(W,Y)$, $W\sim\mu_A$, $Y$ uniform independent,
$C_i=F_{ij_0}(W_i,Y)$, $m=|A|$. PIVOT §4.3 needs:
$EC_i\ge1-\delta$ ($\delta=1/d$; **true** by Row pointwise in $W_i$,
hence under any $\mu_A$), $\mathrm{Var}(C_i)\le\sigma^2$,
$q:=\Pr(C_i<\tfrac12)$ with $mq\ll1$, and $m\sigma^2\le1/8$, $m\delta\le1/8$,
to conclude $E\prod C_i\ge\exp(-O(m\delta+m\sigma^2))$.
Their $q$ bound uses $EC_i^{2k}\le2$ via Jensen on $C\mathbf1_{C\ge1/2}$,
or Chebyshev $q\le4\sigma^2$ when $m\sigma^2\le1/8$.

**Lemma M (PIVOT §4.4, verbatim substance).**
$$\text{(M1)}\quad E_{w\sim\mu_A}E_yF_{ij}(w_i,y)^{2k}\le O(1)\ \forall A,i,j;
\qquad
\text{(M2)}\quad \lVert d_i^{(A)}\rVert_{L^2(\mathrm{unif})}\le O(1)\ \forall A,i.$$
Claimed consequence there: $\mathrm{Var}_{\mathrm{joint}}(C_i)=O(1/k+1/d)$,
hence per-insertion ratio $\ge\exp(-O(m/d+1))$.

Precise variance identity [Paper proof]:
$\mathrm{Var}(C_i)\le E(C_i-1)^2=E_{\mu_{A,i}}g_i$ with
$g_i(x)=E_y(F_{ij_0}(x,y)-1)^2$. **If M1 holds, then**
$E(C_i-1)^2\le (EC_i^{2k})^{1/k}-2(1-1/d)+1=O(1/k+1/d)$ by Lyapunov
($EC_i^2\le(EC_i^{2k})^{1/k}$) and $EC_i\ge1-1/d$ — so M1 alone gives the
$\sigma^2$ input; M2's only role in §4.4 was to transfer the (claimed)
uniform bound $EF^{2k}\le2$: $E_{\mu_A}E_yF^{2k}=E_{\mathrm{unif}}[d_i\varphi]$,
$\varphi(x)=E_yF(x,y)^{2k}$, via Cauchy–Schwarz with $\lVert d_i\rVert_2$
and $\lVert\varphi\rVert_2$. Both links fail (§2).

### 1.3 The §4.1 erratum

PIVOT §4.1 asserts $E_{x,y}F^{2k}=U_{1,2k}\le2$ by grid monotonicity.
But $U_{1,p}(K)=\sum_x\mathrm{unif}(x)\,(\mathrm{rowMean}\,K\,x)^p$
[Lean-checked: `uniformGridRawMoment_one_eq_rowMeanMoment`,
`GraphCount:674–685`], i.e. $U_{1,2k}=E_xr(x)^{2k}$, and
$E_xr(x)^{2k}\le E_{x,y}F^{2k}$ by Jensen with strict inequality in
general. Monotonicity $\lVert F\rVert_{1,2k}\le\lVert F\rVert_{2k,kp}$
gives $E_xr(x)^{2k}\le2$ (correct, and used below), **not**
$EF^{2k}\le2$ and **not** $\tau^2:=E(F-1)^2\le2^{1/k}-1$.
What monotonicity does give correctly (used in §3–4):
$E_xr(x)^2=U_{1,2}\le2^{1/k}$, $E_y\gamma(y)^2=U_{2,1}\le2^{1/k}$
($\gamma(y)=E_xF(x,y)$; $U_{2,1}=U_{1,2}(F^\top)$ by transpose),
$EF\le2^{1/(2k)}$, $U_{2,2}(F)\le2^{2/k}$, $U_{2,2m}(F)\le2^{m/k}$ ($2m\le kp$).
Proof of monotonicity: $U_{r,s}=E_{x^r}h^s$, $h=E_y\prod_aK(x_a,y)$;
Lyapunov in $s$; symmetry via transpose [Paper proof].

Also correct from §4.2: centred $\sum\sigma_t^4=O(1/k^2)$ in the doubly
centred case, and $\lVert\mathrm{Gram}_{J}\rVert_2\le144/d$ from
`gram_shortcut` at $p=2$ [Lean-checked, `Sub435:61–66`] for $J=F-1$,
hence operator norm $\sigma_1(J)\le12/\sqrt d$ since
$\sigma_1^4\le\sum\sigma_t^4=U_{2,2}(J)$. This part survives and is used in §4.

---

## 2. Refutation of M1 and of the variance input (all $d\ge2$)

### 2.1 Random-sign family [Paper proof]

Fix $k\ge2$, $d\ge2$, $\varepsilon\in(0,1)$ (take $\varepsilon=\tfrac12$),
$p$ even with $((4(1+\varepsilon))^k)^3\le2^p$.
Let $X_i=X_j=[M]$, $F_{ij}(x,y)=1+\varepsilon\sigma_{xy}$,
$\sigma$ i.i.d. Rademacher per pair (independent per edge for the system;
for a single edge the argument is identical).

**Claim.** For all sufficiently large $M$ there exists $\sigma$ with
Row$_d$, C2$_d$, G2k all passing, $0\le F\le1+\varepsilon$, and
$EF^{2k}=\tfrac12[(1+\varepsilon)^{2k}+(1-\varepsilon)^{2k}](1-o(1))$,
$\tau^2=\varepsilon^2$.

*Proof.* Fix $k,p,d,\varepsilon$; let $M\to\infty$.
(i) Row: $\max_x|r(x)-1|=\varepsilon\max_x|\bar\sigma_x|
=O(\sqrt{\log M/M})$ whp (Hoeffding + union bound), so $r(x)\ge1-1/d$
eventually a.s.
(ii) C2: $E_\sigma U_{2,s}\to1$ for fixed $s=d(p+1)$: for $x\ne x'$,
$E_\sigma\mathrm{Gram}(x,x')^s\to1$ (dominated convergence; Gram $\to1$
in prob., bounded by $(1+\varepsilon)^{2s}$); for $x=x'$,
$E_\sigma\mathrm{Gram}(x,x)^s\to(1+\varepsilon^2)^s$; averaging over
$(x,x')$ the diagonal has weight $1/M$, so $E_\sigma U_{2,s}\to1$.
Markov: $\Pr(U_{2,s}>2^{p+1})\to\le2^{-(p+1)}\cdot1<1/2$ eventually
actually $\to0$ relative bound gives $<1/3$ for large $M$ after
tightening ($E_\sigma U\to1<2^p$ for $p\ge1$).
(iii) G2k: $E_\sigma U_{2k,kp}=E_{x^r,y^s}\prod_c\varphi(m_c)$,
$r=2k$, $s=kp$, $\varphi(m)=E_\sigma(1+\varepsilon\sigma)^m
=\tfrac12[(1+\varepsilon)^m+(1-\varepsilon)^m]$,
$m_c$ = multiplicity of cell $c$ in the $r\times s$ grid.
$\prod_c\varphi(m_c)\le(1+\varepsilon)^{rs}$ (bounded, fixed $k,p$) and
$=1$ when all $x_a$ distinct and all $y_b$ distinct (all $m_c=1$,
$\varphi(1)=1$), an event of probability $\to1$. Dominated convergence:
$E_\sigma U\to1$. Markov as in (ii).
Union bound: some $\sigma$ passes all three tests for large $M$.
For that $\sigma$, total $+$ fraction $\to\tfrac12$ in prob., so
$EF^{2k}\to\tfrac12[(1+\varepsilon)^{2k}+(1-\varepsilon)^{2k}]$
along a subsequence; intersect the positive-probability events. ∎

Consequences for **any** $A$ and cross edge $(i,j_0)$ with pattern
independent of internal edges: $\varphi(x)=E_yF(x,y)^{2k}
=(1+\varepsilon)^{2k}\mathrm{frac}_+(x)+(1-\varepsilon)^{2k}(1-\mathrm{frac}_+(x))
\ge(\tfrac12-\delta_M)(1+\varepsilon)^{2k}$ for **all** $x$ whp
($\delta_M=O(\sqrt{\log M/M})$), hence
$E_{\mu_A}E_yF^{2k}\ge(\tfrac12-\delta_M)(1+\varepsilon)^{2k}\to\infty$
exponentially in $k$: **M1 false**. Also $(F-1)^2=\varepsilon^2$
pointwise, so $E_{\mathrm{joint}}(C_i-1)^2=\varepsilon^2$ exactly,
$\mathrm{Var}=\varepsilon^2-O(\delta_M^2)$: **M3 false**.
For $\varepsilon=\tfrac12$: $EF^{2k}$ at $k=8$ is $328$ (claim $\le2$),
$\tau^2=0.25$ (claim $\le0.091$) [Numerical §1].
For the full system (independent patterns per edge), $Z_{[k]}\to1$ in
prob. as $M\to\infty$ at fixed $k$: $E_\sigma Z=1$,
$E_\sigma Z^2=E_{w,w'}\prod_e(1+\varepsilon^2\mathbf1_{w_e=w'_e})
\le1+(1+\varepsilon^2)^{\binom k2}\binom k2/M^2\to1$. So $\Lambda\approx0$:
PIVOT′ holds, Lemma M fails. ∎

### 2.2 $\mathfrak B/0$ family [Paper proof]

Fix $\mathfrak B=4$ (any $\ge2$), $F=\mathfrak B$ w.p. $1/\mathfrak B$,
$0$ else, i.i.d. per pair. Same $M\to\infty$ argument:
Row means $\to1$ uniformly; $E_\sigma U_{2,s}\to1$
(diagonal Gram $\approx\mathfrak B$, contribution $\mathfrak B^s/M\to0$);
$E_\sigma U_{2k,kp}\to1$ ($\varphi(m)=\mathfrak B^{m-1}$, $\varphi(1)=1$,
bounded by $\mathfrak B^{rs}$, no-collision whp).
$EF^{2k}=\mathfrak B^{2k-1}(1-o(1))$, $\tau^2\to\mathfrak B-1$,
$\varphi(x)=\mathfrak B^{2k}\mathrm{frac}_{\mathrm{good}}(x)
\approx\mathfrak B^{2k-1}$ for all $x$ whp.
Hence M1 fails by $\exp(\Theta(k\log\mathfrak B))$, Var $\approx\mathfrak B-1$.
$Z\to1$ in prob. at fixed $k$ as in §2.1
($E_\sigma Z^2\le1+\mathfrak B^{\binom k2}\binom k2/M^2$). ∎

[Numerical] Small-$M$ enumerations (§4b–c of script) show the same
quantities at $M=12$/$32$, $k=3$: $E(C_i-1)^2=0.81=\varepsilon^2$,
$EC_i^6\approx24.9$ vs claimed $O(1)$; $\mathfrak B/0$:
$E(C-1)^2\approx2.93$, $EC^6\approx986$ vs $\mathfrak B^5=1024$,
while insertion ratios are $1.04$ and $0.93$ (PIVOT′ fine).
MC $E_\sigma U$ at $(k,p)=(2,18)$: $M=128$ gives $\approx3.6\times10^{18}
>2^{36}$ (fails — $M$ too small for that regime, as expected);
$M=10^{12}$ gives $1.000$ (rare-collision terms
$\approx\frac{\binom42}{M}(1+\varepsilon^2)^{36}$ need
$\log M\gg36\log(1+\varepsilon^2)$; plain MC at $M=10^6$ misses them,
$\approx1.1\times10^4$ contribution — still $\ll2^{36}$).
The $M\to\infty$ dominated-convergence proof above is the evidence;
MC is illustration only.

---

## 3. Marginal invariant: base cases proved, suggested form refuted, O(1) refuted for $d<k$

### 3.1 Base cases $|A|\le2$ [Paper proof]

$|A|\le1$: $P_A\equiv1$, $d_i\equiv1$. ✓

$|A|=2$, $A=\{i,j\}$, $i<j$: $d_i(x)=r(x)/Z$, $d_j(y)=\gamma(y)/Z$,
$Z=EF\in[1-1/d,\,2^{1/(2k)}]$, $E_xr^2=U_{1,2}\le2^{1/k}$,
$E_y\gamma^2=U_{2,1}\le2^{1/k}$ (§1.3). Hence
$\lVert d_i\rVert_2^2,\lVert d_j\rVert_2^2\le2^{1/k}/(1-1/d)^2\le8$ ($d\ge2$):
M2 at $|A|=2$ ✓ with absolute constant.

Row-side refinement: $\rho=r-1\ge-1/d$ pointwise.
For $\rho\ge0$, $(1+\rho)^{2k}\ge1+2k\rho+\binom{2k}2\rho^2$ (binomial,
all terms $\ge0$); for $\rho<0$, $(1+\rho)^{2k}\ge1+2k\rho$ (convexity).
Taking expectations and using $E_xr^{2k}=U_{1,2k}\le2$, $E\rho\ge-1/d$:
$E[\rho^2\mathbf1_{\rho>0}]\le(1+2k/d)/\binom{2k}2=O(1/k)$;
$E[\rho^2\mathbf1_{\rho<0}]\le1/d^2$ pointwise. So
$E\rho^2=O(1/k+1/d^2)$, $\lVert d_i-1\rVert_2=O(1/\sqrt k+1/d)$ at $|A|=2$ (row side).

**Suggested invariant $\lVert d_i-1\rVert_2\le C\sqrt{|A|/k}$ is false.**
(a) Row side: $X=\{0,1\}$, $F(x,y)=r(x)$, $r\in\{1,1-1/d\}$ half-half.
Row ✓ ($r\ge1-1/d$); $U_{2,s}=(Er^s)^2\le1$ ✓ C2; $U_{2k,kp}=(Er^{kp})^{2k}\le1$ ✓ G2k;
$B=1$. At $|A|=2$: $\lVert d_i-1\rVert_2=1/(2dZ)$, $Z=1-1/(2d)$.
For $d=k^a$, $a<\tfrac12$: $1/(2d)\gg\sqrt{2/k}$ by factor $\asymp k^{1/2-a}\to\infty$
[numerical ratios §4d: $1.6,3.0,5.8$ at $d=4,8,16$ with $k=d^4$, $\to\infty$].
(b) Column side: $X=Y=[d]$, $F(x,y)=0$ if $y=0$ else $1$.
Row $=1-1/d$ ✓; Gram $=1-1/d$ constant, $U_{2,s}=(1-1/d)^s\le1$ ✓;
$h(x^r)=1-1/d$, $U_{2k,kp}=(1-1/d)^{kp}\le1$ ✓; $B=1$.
$\lVert d_j-1\rVert_2^2=1/(d-1)$ at $|A|=2$: $\approx1/\sqrt d\gg\sqrt{2/k}$
for $a<\tfrac12$. (Row controls only the first argument; incoming-edge
marginals see column means, uncontrolled below.) ∎

Correct base scaling must include $1/d$ (row) resp. $1/\sqrt d$ (column) terms.

### 3.2 Tensor two-value family: M2 fails for $d<k$ [Paper proof]

Fix $k\ge4$, $2\le d\le k/2$, $R=\lfloor k/(2d)\rfloor\ge1$, $D=Rd\le k/2$.
$X_i=\{0,1\}^R$ for all $i$; for every edge $i<j$,
$F_{ij}(x,y)=\prod_{t=1}^R r(x_t)$, $r(1)=1$, $r(0)=1-1/D$ (indep. of $y$).

*Tests.* Row: $E_yF=\prod_tr(x_t)\ge(1-1/D)^R\ge1-R/D=1-1/d$ (Bernoulli) ✓.
C2: $F$ indep. $y$ $\Rightarrow$ $\mathrm{Gram}_F(x,x')=F(x)F(x')$,
$U_{2,s}=(E_xF^s)^2\le1\le2^{p+1}$ ✓ (each factor
$E_xF^s=\prod_t\tfrac12[1+(1-1/D)^s]\le1$).
G2k: $U_{2k,kp}=(E_xF^{kp})^{2k}\le1\le2^{kp}$ ✓. $B=1$; any admissible $p$ ($p\ge6k$) works.

*Marginal blowup.* $P_A(w)=\prod_t\prod_{i\in A}r(w_i^{(t)})^{\deg_L(i)}$,
$\deg_L(i)=\#\{j\in A:j>i\}$. At $i=\min A$, $A=[k]$: $\deg_L=k-1$ and
$d_0$ factorises over $t$: $d_0^{(t)}(x_t)=r(x_t)^{k-1}/E[r^{k-1}]$. Hence
$$\lVert d_0\rVert_2^2=\prod_{t=1}^R\frac{E[r^{2(k-1)}]}{E[r^{k-1}]^2}
=\rho^{R},\quad \rho=\frac{2(1+q^2)}{(1+q)^2},\ q=(1-1/D)^{k-1}.$$
$\rho(q)$ decreasing on $[0,1]$ ($\rho'(q)=4(q-1)/(1+q)^3\le0$);
$q\le\exp(-(k-1)/D)\le e^{-1}$ since $(k-1)/D\ge2(k-1)/k\ge1$.
So $\rho\ge2(1+e^{-2})/(1+e^{-1})^2\approx1.21$ and
$\log\lVert d_0\rVert_2^2\ge0.19\,R\approx0.095\,k/d\to\infty$ iff $k/d\to\infty$.
Sharper value at $q\to e^{-2}$: $\rho\to1.577$, $\log\lVert d_0\rVert_2^2\sim0.228\,k/d$.
[Numerical: $k=128,d=2$: $\lVert d_0\rVert_2^2=2.28\times10^6$,
$\log=14.6$; $k=64,d=64$: $1.21$ — threshold at $d\asymp k$, as predicted.]

*PIVOT′ holds for the family.* $\log Z_{[k]}=R\sum_{\deg=0}^{k-1}
\log\tfrac12[1+(1-1/D)^{\deg}]$; using $\tfrac12(1+e^{-s})\ge e^{-s/2}$,
$\Lambda\le R\sum\deg/(2D)\le k^2/(4d)$; and $\Lambda=\Theta(k^2/d)$
(terms with $\deg\ge D$ contribute $\ge c>0$ each).
Also M1 holds here ($F\le1$) and $\mathrm{Var}_{\mathrm{joint}}\le1/d^2$
($C_i=\prod_tr_t(W_i^{(t)})\in[1-1/d,1]$): only M2 fails. ∎

Remark (optimality within tensor two-value class): per coordinate
$\log\rho=\varphi(s)$, $s=m/D$, Row budget $\sum_t1/D_t\le1/d$ i.e.
$\sum_ts_t\le m/d$. $\max_s\varphi(s)/s\approx0.228$ at $s\approx2$
($\varphi(1)=0.191,\varphi(2)=0.456,\varphi(3)=0.598,\varphi(4)=0.657$),
so $\log\lVert d\rVert_2^2\le0.228\,k/d$ in this class: threshold
$d\asymp k$ is exact here. For $d\ge k$ this family gives $R\le1$,
$\lVert d\rVert_2^2\le2$. Whether M2 holds for $d\ge k$ in general is open (§4).

---

## 4. Induction on $|A|$: attempt, exact gap

Induction measure: $|A|$, inserting $\ell=\max(A\cup\{\ell\})$ as in
`two_sided438` strong induction. Invariant candidates were (I1) M2,
(I2) $\lVert d_i-1\rVert_2\le C\sqrt{|A|/k}$ — (I2) refuted at $|A|=2$ (§3.1),
(I1) refuted for $d<k$ at $|A|=k$ (§3.2). What survives:

**Step algebra [Paper proof].** With $A$ old, $\ell$ new, $r=Z_{A\cup\ell}/Z_A$,
$\bar I_\ell(w_A)=E_y\prod_{j\in A}F_{j\ell}(w_j,y)$:
$d_i^{\mathrm{new}}(x)=d_i^{\mathrm{old}}(x)h_i(x)/r$ ($i\in A$),
$h_i(x)=E_{\mu_A\mid W_i=x}\bar I_\ell$, and
$d_\ell^{\mathrm{new}}(y)=r^{-1}E_{\mu_A}\prod_jF_{j\ell}(W_j,y)$.
Also $\lVert d_i\rVert_2^2=r^{-2}E_{\mu_A\otimes\mu_A}\Psi$,
$\Psi(W,W')=E_x\prod_{j\in A\setminus i}F_{ij}(x,W_j)F_{ij}(x,W'_j)$ (§1.1).

**Uniform pinned bounds [Paper proof, no induction].**
Under $\mu$ (not $\mu_A$): $E_{W,W'}\Psi=E_x\prod_j\bar F_{ij}(x)^2\le2$
by Hölder over $x$ ($m$ factors) and $E_x\bar F^{2m}\le2^{m/k}$
($U_{1,2m}$ resp. transpose $U_{2m,1}$; $2m\le kp$ for $p\ge2$);
$E_{W,W'}\Psi^2=E_{x,x'}\prod_j\mathrm{Gram}_{ij}(x,x')^2
\le\prod_jU_{2,2m}(F_{ij})^{1/m}\le2^{m/k}\le2$.
Base $|A|\le2$ for M2: §3.1. ✓

**Transfer gap (exact blocked step).** Need
$E_{\mu_A\otimes\mu_A}\Psi\le C\,(E_{\mu_A}\bar\Phi)^2$,
i.e. replace uniform $W,W'$ by $\mu_A$-tilted. Cauchy–Schwarz:
$E_{\mu\otimes\mu}[q_Aq_A'\Psi]\le\lVert q_A\rVert_2^2\lVert\Psi\rVert_2
\le\sqrt2\,\lVert q_A\rVert_2^2$. But
$\lVert q_A\rVert_2^2=E\prod_{e\in A}F_e^2/Z_A^2$ is
$\approx\mathfrak B^{\binom m2}$ in the $\mathfrak B/0$ independent-edge
family ($E_{\sigma}E_w\prod_eF_e(w_e)^2=\prod_eE_{x,y}F_e^2=\mathfrak B^{\binom m2}$
exactly, since per-edge patterns are independent), while true marginals
there are $\lVert d_i\rVert_2\to1$. Loss $\exp(\Theta(k^2\log\mathfrak B))$:
full-density $\chi^2$ tensorisation cannot prove marginal bounds.
ANOVA refinement ($d_i-1=q_A^{(\{i\})}$) needs graph-integral pairings
$\langle\prod_{j\in S}\varphi_j,\prod_{e\in\Gamma}J_e\rangle$ bounded by
$\sigma_1(J_e)\le12/\sqrt d$ contractions rather than
$\lVert q_A^{(S)}\rVert_2$ (huge for large $S$ in $\mathfrak B/0$);
leaf contraction gains $\sigma_1$ but creates products
$\psi\cdot\varphi_k$ whose $L^2$ norms need diagonal Gram moments
$E_x\mathrm{Gram}_{ij}(x,x)\mathrm{Gram}_{ik}(x,x)$ — **not** grid-controlled
($\mathfrak B/0$: $E_x\mathrm{Gram}(x,x)^2\approx\mathfrak B^2$ vs
$E_{x,x'}\mathrm{Gram}^2\approx1+\mathfrak B^2/M$). Missing inequality
(Gram-diagonal conjecture, verified in all families of §5, unproved):
$\sigma_1(J_{jk})^2\,E_x[\mathrm{Gram}_{ij}(x,x)\mathrm{Gram}_{ik}(x,x)]\le C/k^2$.
Even granting it, §3.2 shows $|A|$-induction alone cannot yield (I1) for
$d<k$: blowup accumulates over tensor coordinates of $X_i$ (factor
$\rho_t$ per coordinate), invisible to vertex-count induction.
Entropy/support-size measure ($\sum_i\log|X_i|$) sees the accumulation
and correctly predicts failure for $d<k$; for $d\ge k$ the two-value
budget $\sum_tm/D_t\le m/d\le1$ bounds it — a proof for $d\ge k$ would
need this coordinate-wise tensorisation plus Gram-diagonal, neither
available here. **Status: induction blocked at transfer step above;
M2 open for $d\ge k$, refuted for $d<k$, and insufficient in all cases by §2.**

Circularity made precise: transfer bound
$E_{\mu_A\otimes\mu_A}\Psi\le C(Z_{A\cup i}/Z_A)^2$ is exactly M2 for
$A\cup\{i\}$; assuming it at $|A|$ to prove pinned ratio at $|A|$ is the
PIVOT′ step itself (§6). No non-circular route via $q_A$ $L^2$ norms exists
(counterexample above).

---

## 5. Extremal families: complete scoreboard

$B$ = kernel bound. "M1" = $E_{\mu_A}E_yF^{2k}=O(1)$ averaged;
"M2" = $\lVert d_i\rVert_2=O(1)$; "Var" = $E_{\mathrm{joint}}(C_i-1)^2$ small.
All families pass Row$_d$/C2$_d$/G2k under stated parameter ranges
($M$ large where stated). $\Lambda=\log(1/Z_{[k]})$ (minimising sign).

| Family | Tests need | $\Lambda$ | M1 | M2 | Var | Verdict for Lemma M / PIVOT′ |
|---|---|---|---|---|---|---|
| Spike left §5.1 PIVOT ($F=f_i(x)$, $f(x_0)=\mathfrak B$, else $1-1/d$) | $\log M\gtrsim kp\log\mathfrak B$ | $\frac{k^2}{2d}(1+o1)$, $d\ge2$; $d=1$: $\Theta(k^3L^2)$ ✗PIVOT′ | ✓ averaged ($\approx1$; pointwise $\mathfrak B^{2k}$) | ✓ $\approx1$ | $O(1/d)$ | Lemma M ✓ (averaged); PIVOT′ sharp |
| Collision ($F=0$ diag, $b=M/(M-1)$) | $M\gtrsim\max(1.44d,2.88k)$ | $\Theta(\min(k,k^3/d^2))$ | ✓ $O(1)$ | ✓ $=1$ exact | $O(1/M)$ | Lemma M ✓; PIVOT′ ✓ |
| Rank-1 $1\pm\delta\varepsilon_i\varepsilon_j$ / oriented | G2k forces $\delta\le0.66/k$ (fails $a<2$ at $\delta=k^{-a/2}$) | $O(k^2\delta^2)=O(1)$ ($-\delta$) | ✓ | ✓ ($=1$ symmetric, parity) | $O(\delta^2)$ | Lemma M ✓ where tests pass |
| Random-sign $1\pm\varepsilon$, indep. edges, $M$ large | $M\to\infty$ (§2.1) | $\approx0$ ($Z\to1$) | ✗ $\tfrac12(1+\varepsilon)^{2k}$ | ✓ $\to1$ | $\varepsilon^2$ ✗ | **M1/M3 refuted**; PIVOT′ ✓ |
| $\mathfrak B/0$ indep. edges, $M$ large | $M\to\infty$ (§2.2) | $\approx0$ | ✗ $\mathfrak B^{2k-1}$ | ✓ $\to1$ ($\lVert q_A\rVert_2^2\approx\mathfrak B^{\binom k2}$!) | $\mathfrak B-1$ ✗ | **M1/M3 refuted**; PIVOT′ ✓ |
| Two-value tensor (§3.2) | none ($B=1$, all $p$) | $\Theta(k^2/d)$ | ✓ $\le1$ | ✗ $\exp(\Theta(k/d))$ if $d<k$ | $\le1/d^2$ ✓ | **M2 refuted ($d<k$)**; PIVOT′ ✓ sharp |
| Partition zero-sets ($F_{ij}=g_i(y)$, $g_i=0$ on disjoint $S_i$, $|S_i|/|Y|=q$) | $q\le1-2^{-1/(2k-1)}$ (G2k), $q\le1-2^{-1/d}$ (C2) | $\Theta(\min(k,k^3/d^2))$ | ✓ $\le2$ | ✓ $\le1/(1-kq)$ | $q/(1-q)$ | Lemma M ✓; PIVOT′ ✓ |
| Two-block rare reward ($F=\theta$ if $b=b'=1$, $\Pr[b=1]=\alpha$) | $\log(1/\alpha)\gtrsim2k\log\theta$ (G2k collapsed) | $O(1)$ (no concentration: $m^2/2\log\theta<m\log(1/\alpha)$) | ✓ $O(1)$ | ✓ $\approx1$ | small | Lemma M ✓; no concentration possible |

No family refutes PIVOT′ ($\Lambda=O(k^2/d)$ for $d\ge2$, resp. $O(k^2/d+k)$
downstream form). Spike and tensor families saturate $\Theta(k^2/d)$.

Collision-concentration barrier (general mechanism behind §4): pairwise
reward $\theta$ on $S_i\times S_j$ ($\alpha_i=\mu(S_i)$) cannot concentrate
$\mu_A$ on $\prod S_i$ for $|A|\le k$: G2k collapsed rows give
$\log(1/\alpha)\gtrsim2k\log\theta$ (resp. $kp\log\theta$ for hub kernels),
concentration needs $\log(1/\alpha)\lesssim\tfrac m2\log\theta$, $m\le k$ —
factor $\ge2$ (resp. $p$) gap. This is why no marginal-concentration
counterexample to PIVOT′ was found; the tensor blowup of M2 is
multiplicative over coordinates, not concentration on a rare set
($d_0$ is $\approx2^{R-k\ldots}$-spread: $\lVert d_0\rVert_2$ large via
$\approx R$ independent coordinates each contributing factor $\rho_t$,
while $\mu_A$ remains spread over $\approx2^{-\Theta(k^2/d)}$ mass).

---

## 6. Corrected needed statement (M′′) and status

**Lemma M′′ (pinned ratio).** *There is an absolute $C$ such that for all
$A$, $j_0=\max$ outside $A$:*
$Z_{A\cup\{j_0\}}/Z_A=E_{\mu_A}H_{A,j_0}\ge\exp(-C|A|)$.
*Then $\Lambda_k\le\sum_{m<k}Cm=O(k^2)$, and PIVOT′ holds in the
downstream form $\Lambda=O(k^2)$ (hence also $O(k^2/d+k)$ is not needed).*

- M′′ $\Rightarrow$ PIVOT′ (telescoping product over insertions) $\Rightarrow$
  downstream $(\star)$ $\Rightarrow$ $E=2a+9$ (§7). [Paper proof]
- Lemma M (M1+M2+Var) $\Rightarrow$ M′′ via §4.3 product lemma — but
  Lemma M is false (§2–3), so this implication is vacuous for the route.
- M′′ $\not\Rightarrow$ Lemma M: tensor family (M′′ ✓ with ratio
  $\ge(1-1/D)^{Rm}\ge e^{-2m/d}$ per insertion, M2 ✗) and random-sign
  family (M′′ ✓ ratio $\approx1$, M1 ✗). M′′ is **equivalent** to the
  PIVOT′ induction step — assuming it is assuming the conclusion.
  Its proof is the open collective step; §4 identifies the transfer
  inequality that any proof must establish without $\lVert q_A\rVert_2$.

Suggested non-Lemma-M route (open, with exact gap): sequential sampling /
variational with general (non-product) trial measure $\nu$,
$\log Z\ge E_\nu\sum\log F_{ij}-\mathrm{KL}(\nu\|\mu)$.
Product $\nu$ loses factor $p$ on $\mathfrak B/0$ (biclique
$\mathrm{KL}\approx k\log M$ vs edge gain $\approx k^2\log\mathfrak B$);
sequential $\nu$ (sample $W_j$ given $W_{<j}$) restores it but its KL cost
is $-\log H_{j-1}(W_{<j})$, whose expectation needs negative-moment /
truncation control: $E[1/H^{(\alpha)}]\le E_{w,y}\prod F_{ij}^{-\alpha}=\infty$
when $F$ has zeros. Truncating at $\delta=\mathfrak B^{-1}$ costs
$O(k^2\log\mathfrak B)=O(k^2L)$ in 569 parameters — within $(\star)$ iff
constant $<2$ — but bounding $\Pr(F<\delta)$ from tests is exactly the
pinned-indicator ratio problem (same difficulty as M′′). No proof found.

---

## 7. Downstream assembly and resulting $E$ range

Downstream tolerance (PIVOT §3, [Paper proof from Lean-checked]):
$|pairs|/m_{\min}<z_0\cdot\gamma$Prod with $m_{\min}$ unchanged needs
only $\Lambda_k<2Lk^2-2\log k$ ($(\star)$), $L\ge4\times10^4$.
Hence **$\Lambda=O(k^2)$ suffices for every $a\ge0$**; the sharper
$\Lambda=O(k^2/d)$ in PIVOT §2 is not needed downstream (and for
$d>k$ is stronger than $\Lambda=O(k)$ delivered by M′′).

Conditional on M′′ (hence $\Lambda=O(k^2)$): $d_0=k^a$ gives, by
THRESHOLD §2.4 arithmetic (steps $\sim k^a$, G2k fresh $k^8$ unchanged,
radius $k^{a+1}$)
$$E=2a+9:\quad a=\tfrac32\Rightarrow12\ (13/12),\ a\to1^+\Rightarrow11,\ a\to0^+\Rightarrow9,$$
even $d_0\ge2$ constant ($\Lambda=O(k^2)\ll2Lk^2$). $E=9$ is the floor
from the unaffected G2k fresh charge $k^8$ + radius $k^1$.

**Barrier from extremal families:** spike/tensor force
$\Lambda\ge\Theta(k^2/d)$ (resp. $\ge k^2/(2d)-o(1)$), so no collective
proof gives $\Lambda=o(k^2/d)$; collision/partition force
$\Lambda\ge c\min(k,k^3/d^2)$. All are $O(k^2/d+k)$, hence $\le O(k^2)$
for $d\ge2$ and inside $(\star)$. **No $a>0$ is excluded by any family;
best conditional $a$ is infimum $0$ ($d_0\ge2$), $E\to9$.**

**Unconditional: $a=2$, $E=13$ (frozen $d_0=9216k^2$, `gram_k` + termwise
tilt). Lemma M route to $a<2$ is refuted (not merely incomplete);
M′′/PIVOT′ remains open.**

---

## 8. Experiment record

- **ID/date/track:** 2026-12-15-round4-pivot-lemmaM-01 / R4-B.
- **Claim tested:** Lemma M (PIVOT §4.4: M1 $E_{\mu_A}E_yF^{2k}=O(1)$,
  M2 $\lVert d_i\rVert_2=O(1)$, implied Var $=O(1/k+1/d)$) and invariant
  $\lVert d_i-1\rVert_2\le C\sqrt{|A|/k}$, as needed for PIVOT′ ($d=k^a$, $\Lambda=O(k^2/d)$).
- **Method:** verbatim Lean definitions (§1); $M\to\infty$ existence +
  dominated convergence/Markov/Hoeffding for random-sign and
  $\mathfrak B/0$ families (§2); exact two-value/tensor computations (§3);
  $|A|$-induction attempt with uniform pinned bounds proved and transfer
  gap isolated (§4); scoreboard over 8 families (§5); corrected M′′ (§6).
- **Reproduce:** `python scripts/families.py` (Python 3.11.9, numpy 2.4.6
  for §2 Gram/MC only; §§1,3,4a,4d exact stdlib; seeds fixed in script;
  output `results/run_log.txt`, exit 0).
- **Verdict:** Lemma M **refuted** (M1/M3 all $d$; M2 for $d<k$;
  $\sqrt{|A|/k}$ invariant at $|A|=2$). PIVOT′/M′′ **open**; no
  counterexample family found. Resulting $E$: unconditional $13$;
  conditional on M′′ $\Lambda=O(k^2)$: $E=2a+9$, infimum $9$.
- **Evidence:** this file; `scripts/families.py`, `results/run_log.txt`
  (SHA-256 recorded in `EXPERIMENT.md`). Numerics labelled [Numerical]
  throughout; $M\to\infty$ statements are [Paper proof], MC at finite
  $M$ is illustration (rare-collision caveat §2).
- **What failed and why (precise steps):**
  (i) PIVOT §4.1 $EF^{2k}=U_{1,2k}$ — wrong identity (§1.3);
  (ii) transfer uniform$\to\mu_A$ via $\lVert q_A\rVert_2$ — loses
  $\exp(\Theta(k^2\log\mathfrak B))$ on $\mathfrak B/0$ (§4);
  (iii) ANOVA pairing via $\lVert q^{(S)}\rVert_2$ — needs Gram-diagonal
  moments not grid-controlled (§4);
  (iv) $|A|$-only induction — tensor coordinates accumulate (§3.2).
- **Next step:** prove M′′ directly (sequential/variational with
  truncation, §6) with $\Lambda=O(k^2)$; or prove/refute Gram-diagonal
  conjecture + $d\ge k$ marginal bound (insufficient alone by §2);
  or find a family with $\Lambda\gg k^2/d+k$ passing all tests
  (would refute PIVOT′ and give a collective $a/E$ barrier — none found).
- Registration in `experiments/INDEX.md` left to coordinator (task scope:
  write only in this folder).

Label summary: §1 identities and §3.1–3.2 constructions [Paper proof]
from [Lean-checked] definitions; §2 existence [Paper proof];
§4 uniform bounds [Paper proof], transfer/Gram-diagonal **open**;
§5–7 [Paper proof] conditional on named M′′ where stated; all numbers
from script [Numerical].
