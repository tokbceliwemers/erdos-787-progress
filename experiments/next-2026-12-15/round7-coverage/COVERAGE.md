# Round 7 Track R7-B — M′′_{d≥αk}: transfer-of-coverage (α > α*)

Date: 2026-12-15. Folder: `experiments/next-2026-12-15/round7-coverage/`.
Script: `scripts/coverage_scan.py`; log `results/run_log.txt` (exit 0).

**Status labels.** [Lean-checked] = read verbatim in canonical tree
`erdos-787-progress/proofs/analytic/Erdos787Analytic/` (no build).
[Paper proof] = complete argument here. [Numerical] = `results/run_log.txt`.
[Conditional] = under a named missing statement. No Lean built/modified;
frozen releases untouched; only this folder written.

**Sources read.** Canonical `AGENTS.md`;
`round6-pinned2/PINNED2.md` in full (M′′_{d≥k} refuted at $d=k$ by
column-cover, ratio $0$; threshold $D_k/k\to\alpha^*
=2/(2-\ln2)\approx1.5304$ via G2k; $\|d_i\|_2\le C$ false at $d=k$,
$\|d_{k-1}\|_2^2=k-1$; $\sum\mathrm{Var}\le Cm/d+C'm/k$ holds $\approx1$
yet ratio $0$ — coverage $\sum q_j=1$ binding; slack forms
$e^{-Cm},e^{-Cm^2/d},e^{-C(m/d+m/k+1)}$ any suffices for $(\star)$);
`round5-pinned/PINNED.md` in full (quotient refutation $d<k$; $B\le1$
proof $H\ge1-m/d$; concentrate-then-kill/Potts searches);
`round4-pivot-lemmaM/PIVOT-LEMMA-M.md` in full (Lemma M refuted;
$\mathfrak B/0$ and random-sign families pass tests with $M\to\infty$,
ratio $\to1$; **erratum** $EF^{2k}\ne U_{1,2k}$);
`round3-pivot/PIVOT.md` §5.1 spike, §3 tolerance $(\star)$;
frozen Lean `Sub435Gram435.lean` `term` (168–170), `one_pivot`
(172–218), `tilt` (250–322), `weighted_pivot` (326–360) — §1.

---

## 0. Verdict

**M′′_{d≥αk} ($\alpha>\alpha^*$) is OPEN — proved in the $B\le1$ and
uniform-$\mu_A$ subcases below, refuted in its naive transfer forms,
and blocked at one exact inequality (compensated transfer-of-coverage,
TC, §4). No counterexample at $d\ge\alpha k$ was found: hard/soft
column-cover, scaled quotient, concentrate-then-kill, soft quotient
and $\mathfrak B/0\times$partition families are all computed exactly
(§2, script) and none passes the tests with ratio below the bound.
In particular the soft-cover optimisation shows $\alpha^*$ is the
exact threshold for column (uniform-$\mu_A$) kernels: the minimum
passing ratio $\to\sqrt2\,\eta(\alpha)>0$,
$\eta(\alpha)=1-1/\alpha-(\ln2)/2$.**

1. **Weakest sufficient form (§1).** Downstream tolerance is
   $\Lambda_k<2Lk^2-2\log k$ ($(\star)$, $L\ge4\times10^4$, `mmin`
   unchanged). The weakest polynomial per-insertion form that sums
   inside $(\star)$ is $\exp(-C|A|)$ with $C\le4L$ ($\Lambda\le
   Ck(k-1)/2$). The form $\exp(-C(m/d+m/k+1))$ is *stronger*
   (per-insertion $\Theta(1)$ at $d\asymp k$, total $\Lambda=O(k)$)
   and sufficient for any fixed $C$; it is what the proved subcases
   and all extremal families satisfy, but it is not needed downstream.

2. **Proved subcases [Paper proof, §3].**
   (a) $B\le1$, all $d\ge k$: ratio $\ge1-m/d\ge1-1/\alpha>0$ pointwise
   (R5 §3.3, reproved).
   (b) Internal edges $\equiv1$ ($\mu_A$ uniform), general $B$,
   $d\ge\alpha k$, $\alpha>\alpha^*$, $k\ge K_0(\alpha)$: ratio
   $\ge c(\alpha)>0$ independent of $k,m$ — hence sharp form
   $\exp(-C_\alpha(m/d+m/k+1))$ — via column means $\gamma_i$,
   a sharp $\delta$-coverage bound
   $P(\gamma_i<\delta)\lesssim[1/d+(\ln2)/(2k)]/(1-\delta)$,
   an excess bound $E(1-\gamma_i)_+\le1/d+2/(e(2k-1))$, and a
   clamped-Jensen step. This is the covered case of transfer:
   coverage *is* transferred when $\mu_A$ is uniform.

3. **Naive transfers refuted [Paper proof, §3–4].** Under general
   $\mu_A$ the two inputs of the clamped proof both fail:
   $\sum_iP_{\mu_A}(C_i<\delta)\le1-\eta$ is false ($\mathfrak B/0$:
   each term $\approx1-1/\mathfrak B$, sum $\approx m$, yet ratio
   $\to1$ — compensation by the large value $\mathfrak B$ on the
   good event is essential); $\sum_iE_{\mu_A}(1-C_i)_+\le2$ is false
   the same way. The corrected Gram-diagonal conjecture is false
   (deterministic mixed $\mathfrak B/0\times$partition, §3.5:
   $\sigma_1^2E[\mathrm{Gram}\,\mathrm{Gram}]\approx\mathfrak B/2\to\infty$
   and centred version $\approx\mathfrak B/4\to\infty$, while
   $\|d_i\|_2^2=2$ exactly, $U\equiv1$). Marginal $\sum\mathrm{Var}$
   resummation is insufficient in both directions (R6 §5.1:
   $\sum\mathrm{Var}\approx1$ with ratio $0$ at $d=k$;
   $\mathfrak B/0$: $\sum\mathrm{Var}\approx m(\mathfrak B-1)$ with
   ratio $\to1$).

4. **ANOVA order (§3.6).** In the cover family
   $R=\sum_{t=0}^mS_t$ with
   $S_t=\binom mt[(1-tq)(v-1)^t+tq(\varepsilon-1)(v-1)^{t-1}]$
   exactly; the tail beyond pair truncation is dominated by the
   first omitted order $t=3$ (79–95% of the tail in scans §S6;
   pair truncation $P_2\ge0.079$ at $k=32,\alpha=1.6$ while $R=0$
   hard case). No fixed ANOVA order suffices uniformly as
   $\alpha\downarrow\alpha^*$; controlling order $t$ in general
   requires $t$-fold star/leaf contractions under $\mu_A$, for
   which no bound is known (and the $t=2$ Gram form is false).

5. **Conditional downstream (§5).** Weak M′′$_{\alpha}$ with
   $C\le4L$ $\Rightarrow$ $\Lambda_k\le Ck(k-1)/2$, $(\star)$,
   `mmin` unchanged, $E=2a+9$ for $a\ge\alpha$, infimum
   $2\alpha^*+9\approx12.0608$. **Unconditional: $E=13$ (frozen
   $a=2$).** Literal $a=1$ ($E=11$) remains withdrawn (R6).

---

## 1. Exact restatement [Lean-checked definitions]

Vertices $[k]=\{0,\dots,k-1\}$, finite nonempty $X_i$, uniform product
$\mu=\bigotimes\mathrm{unif}_{X_i}$. Edge kernels
$F_{ij}:X_i\times X_j\to[0,B]$, $i<j$ (heterogeneous; no symmetry
assumed — essential in §3.5). Tests at general $d\ge1$, even $p\ge2$,
$((4B)^k)^3\le2^p$:
```
Row_d : ∀x, E_y F_ij(x,y) ≥ 1-1/d
C2_d  : U_{2,d(p+1)}(F_ij) ≤ 2^{p+1}
G2k   : U_{2k,kp}(F_ij) ≤ 2^{kp}
```
$U_{r,s}(K)=E_{x^r}[(E_y\prod_aK(x_a,y))^s]
=E_{x^r,y^s}\prod_{a,b}K(x_a,y_b)$ (`GraphCount`, via
PIVOT-LEMMA-M §1.1).

Frozen tilt structure [Lean-checked, `Sub435Gram435.lean`]: `term`
(168–170) $=E_y[J(x,y)\prod_iK_i(z_i,y)]$; `one_pivot` (172–218)
bounds its mixed moment by $(CG^m)^{kp}$ from
$U_{2,p}(J)\le C^{2p}$ and $U_{2k,kp}(K_i)\le G^{2k\cdot kp}$;
`tilt` (250–322) assumes $0\le q_0\le A$, $0\le q_1\le B$,
$E[q_0E_xq_1]=1$ (split density $q_0q_1$ has uniform mean $1$),
$E[q_0]\le R$, cost $B^kR^{k-1}A\le2^{kp}$, and concludes
$|E[q_0E_x(q_1T)]|\le2H$ from $E_z[(E_xT^p)^k]\le H^{kp}$;
`weighted_pivot` (326–360) combines `gram_k` ($C=1/(8k)$ at the
frozen $d=9216k^2$), `one_pivot`, tilt cost $L^{3k}\le2^{kp}$,
$L=(4B)^k$, to bound each telescoping term by $Z_A/(2k)$ at the
frozen $d$ only. In `pivot_term_abs_le438` (`Sub441`, via R5 §1)
with pivot $\ell\in A$: $q_0(z)=$ `pairProd438`$(A\setminus\ell,z)/M$,
$q_1=$ `incProd438`$(A,\ell)$, $M=Z_A$. I.e. with
$P_I=\prod_{i<j\in I}F_{ij}$, $Z_I=E_\mu P_I$, the tilted measure is
$d\mu_A/d\mu=q_A:=P_A/Z_A$ ($Z_A>0$ required for `tilt`'s
`hnorm`). Marginal density $d_i^{(A)}(x)=E_\mu[q_A\mid W_i=x]$.

**Lemma M′′_{d≥αk} (restated).** *Fix $\alpha>\alpha^*
=2/(2-\ln2)$. There is a constant $C$ (absolute, or $C_\alpha$
depending only on $\alpha$ where stated) such that for all $k$, all
$d\ge\alpha k$, all systems passing Row$_d$/C2$_d$/G2k at
$(k,d,p,B)$, all $A$ and $j_0=\max$ outside $A$ (in particular every
chain step $A=[m]\to[m+1]$, $m<k$),*
$$Z_{A\cup\{j_0\}}/Z_A=E_{\mu_A}H_{A,j_0}\ge\exp(-C|A|)
\quad\text{(weak form)},\qquad
\ge\exp\!\big(-C(|A|/d+|A|/k+1)\big)\quad\text{(sharp form)},$$
*whenever $Z_A>0$, where
$H_{A,j_0}(w_A)=E_y\prod_{i\in A}F_{ij_0}(w_i,y)$.*
Sharp $\Rightarrow$ weak with constant $3C$ (for $m\ge1$,
$m/d+m/k+1\le3m$; $m=0$ ratio $=1$). If $Z_A=0$, $\mu_A$ undefined
and M′′ already fails at $A$; if $Z_A>0=Z_{A\cup j_0}$ ratio $=0$.

**Downstream tolerance and weakest sufficient form [Paper proof].**
$(\star)$: $\Lambda_k<2Lk^2-2\log k$, $L\ge4\times10^4$, `mmin`
unchanged (PIVOT §3; R5 §6 carrier slack). Totals
$\Lambda_k=\sum_{m<k}e_m$ for per-insertion exponent $e_m$
($m=|A|$, $d\ge\alpha k$, $\alpha\ge1$):
```
exp(-Cm)                 Λ ≤ Ck(k-1)/2          suffices iff C ≤ 4L
exp(-C(m/d+m/k+1))       Λ ≤ C[(k-1)/(2α)+(3k-1)/2] = O(Ck)
                                                   suffices any fixed C (k large)
exp(-Cm²/d)              Λ ≤ Ck³/(3d) ≤ Ck²/(3α) suffices iff C ≤ 6αL
exp(-C(2m+1)/d) sharp    Λ ≤ Ck²/d ≤ Ck/α        suffices any fixed C
```
Hence the **weakest polynomial form sufficient downstream is the
weak form $\exp(-C|A|)$ with $C\le4L$** (total $\Theta(k^2)$ at the
tolerance boundary); $\exp(-C(m/d+m/k+1))$ (total $O(k)$) is
strictly stronger than needed. Forms with $e_m=\Theta(m^{1+\epsilon})$
fail $(\star)$ for large $k$. The sharp form is nevertheless the
right target for a proof: every extremal family in §2 saturates
$\Theta(1)$ per insertion at $d\asymp\alpha k$ (soft-cover minimum
$\sqrt2\eta(\alpha)$, quotient $1-1/\alpha$, spike/tensor
$\exp(-\Theta(m/d))$), and §3 proves the sharp form in both
subcases where transfer is available. Downstream assembly is §5.

Erratum carried forward (R4 §1.3, R5/R6 §1): $EF^{2k}\ne U_{1,2k}$;
$U_{1,2k}=E_xr(x)^{2k}\le EF^{2k}$. Correct grid consequences
(R6 §4.1): $\|F\|_{r,s}$ nondecreasing in each argument (Lyapunov +
transpose), so G2k gives $E_xr^t,E_y\gamma^t\le2^{t/(2k)}$ ($t\le2k$)
for row/column means $r,\gamma$, $E(r-1)^2,E(\gamma-1)^2
=O(1/k+1/d)$, $U_{2,2m}(F)\le2^{2m/k}$, $\sigma_1(F-1)\le12/\sqrt d$
(`gram_shortcut`). **Not** controlled: $EF^{2k}$, $E(F-1)^2$,
$P(F<1/2)$, $\|q_A\|_2$, $\|d_i\|_2$ in general (§3.5).

---

## 2. Counterexample search at $d\ge\alpha k$ [Paper proof + Numerical]

Script `scripts/coverage_scan.py`, log `results/run_log.txt` (§S1–S7).
Exact Fractions for all moments/$Z$/ratios in §S1, §S4–S6; float
log-domain for heterogeneous $U_{r,s}$ in §S3 (labelled).

### 2.1 Soft column-cover: $\varepsilon$-optimisation, exact threshold [Paper proof]

Generalise R6 §2.1: $m=k-1$, $X_j$ singleton ($j<m$), $X_{k-1}=Y$,
$F_{j,k-1}(x,y)=\varphi_j(y)$, $\varphi_j=\varepsilon$ on block
$S_j$ (disjoint, fraction $q=c/m$, $c=mq\le1$), $=v$ else,
$v=(\mu-q\varepsilon)/(1-q)$, $\mu=1-1/d$ (Row$_d$ equality).
For $K(x,y)=\varphi(y)$: $U_{r,s}=(E\varphi^r)^s$ exactly, so
C2 $\iff E\varphi^2\le2^{1/d}$, G2k $\iff E\varphi^{2k}\le2$
[exact in script]. Ratio (disjoint blocks):
$$R=(1-c)v^m+c\,\varepsilon v^{m-1}
=v^{m-1}\big[(1-c)v+c\varepsilon\big]\qquad\text{[exact]}.$$
Hard case $\varepsilon=0,c=1$: $R=0$ for every $d$, but
$E\varphi^{2k}=(1-1/d)^{2k}((k-1)/(k-2))^{2k-1}$:
at $d=\lceil\alpha k\rceil$, $\alpha\in\{1.6,2,3\}$,
$k\in\{4,8,16,32,64\}$, $E\varphi^{2k}$ ranges $2.19$–$8.52>2$
[G2k fails, exact; §S1], $\log_2(E\varphi^{2k}/2)\in[+0.13,+2.09]$.
This is R6 §3: hard cover passes iff $d\le D_k$, $D_k/k\to\alpha^*$
(G2k binds; C2 threshold $d_C/k\to2+\ln2$).

**Soft optimisation (asymptotic, $k\to\infty$, $d=\alpha k$ fixed
$\alpha>\alpha^*$).** Let $s=c(1-\varepsilon)\in[0,1]$.
$\log E\varphi^{2k}=\log[(1-q)v^{2k}+q\varepsilon^{2k}]
\to2s-2/\alpha$ (the $q\varepsilon^{2k}$ term is negligible for
$\varepsilon$ bounded away from $1$; $\log(1-q)\to0$), so G2k
$\iff s\le1/\alpha+(\ln2)/2=:s_G$. C2:
$\log E\varphi^2=\log(1-q)+2\log v+o(1/k)
\approx-2/d+q(1-2\varepsilon)$, so C2 $\iff
c(1-2\varepsilon)\le(2+\ln2)/\alpha=:s_C$ (note the $\log(1-q)$
term is leading order here). Ratio:
$\log v^{m-1}\to s-1/\alpha$ and $(1-c)v+c\varepsilon\to1-s$, so
$R\to e^{\,s-1/\alpha}(1-s)$, decreasing in $s$ on $[0,1]$.
Maximising $s$ subject to G2k, C2, $c\le1$: $s=s_G$ is feasible
iff $s_G\le1$ (i.e. $\alpha\ge\alpha^*$) and
$\max(s_G,2s_G-s_C)\le1$; indeed
$2s_G-s_C=(\ln2)(1-1/\alpha)<1$. Hence C2 does **not** bind at
the soft optimum, and
$$\min R\;\longrightarrow\;e^{(\ln2)/2}\big(1-\tfrac1\alpha-\tfrac{\ln2}2\big)
=\sqrt2\,\eta(\alpha),\qquad
\eta(\alpha)=1-\frac1\alpha-\frac{\ln2}2>0\ \ (\alpha>\alpha^*),$$
attained at $c(1-\varepsilon)=s_G$ (e.g. $c=1$,
$\varepsilon=\eta(\alpha)$, or $\varepsilon=0$, $c=1-\eta$).
As $\alpha\downarrow\alpha^*$, $\eta\to0$ and $\min R\to0$:
$\alpha^*$ is exact for soft column kernels too. For fixed
$\alpha>\alpha^*$, $\min R=\Theta_\alpha(1)$: loss per insertion
$(-\log R)/m\to0$. Scans (§S1, exact): minimum passing ratio in
the $(\varepsilon,c)$ grid at $k=64$: $0.0865$ ($\alpha\approx1.61$,
$\sqrt2\eta\approx0.045$; grid $\varepsilon\ge1/16>\eta\approx0.032$
explains the gap), $0.2730$ ($\alpha=2$, $\sqrt2\eta=0.217$),
$0.5043$ ($\alpha=3$, $\sqrt2\eta=0.453$). No grid point passing
C2+G2k exactly has $R<0.08$ at $k=64$; $R=0$ points all fail G2k
exactly. **Soft cover does not refute M′′$_{\alpha}$.**

### 2.2 Scaled quotient ($G=k-1$) [Paper proof for $t{=}1$ term; Numerical occupancy]

$X_i=[G]$, $G=k-1$, $F_{ij}=v\mathbf1_{x\ne y}$,
$v=(1-1/d)/(1-1/G)$ (Row equality). $Z_G>0$, $Z_k=0$ (pigeonhole):
ratio $0$ at $m=G$ for every $d$. $U_{2k,kp}$ occupancy sum over
$t=\#$distinct rows: the $t=1$ term is
$G^{1-2k}(E\varphi^{2k})^{kp}$ with $\varphi$ the §2.1 two-value
law ($q=1/G$), and $U\ge$ that term (all terms $\ge0$). Hence
G2k $\Rightarrow kp\log_2(E\varphi^{2k}/2)\le(2k-1)\log_2G$.
For $\alpha>\alpha^*$, $E\varphi^{2k}>2$ exactly (§S2:
$2.19$–$5.87$) and the left side is $\Theta(k^2)$ ($p=18k$)
against $O(k\log k)$: $t{=}1$ excess $\log_2\mathrm{term}-kp$
$= +368$ to $+34871$ across the scan. **Scaled quotient fails
G2k at $d\ge\alpha k$; no refutation.**

### 2.3 Concentrate-then-kill (diluted bad rows) [Paper proof barrier + Numerical]

Two-type family: $X_i$ with $S\subset X_i$, $\alpha_S=|S|/|X_i|$.
Internal $K_{\mathrm{int}}(x,y)=\theta$ on $S\times S$, else $1$.
Cross $F_j(x,y)=\varphi_j(y)$ if $x\in S$, else $1$, with
$\varphi_j$ soft cover ($c=1$, $\varepsilon$, $v$ as §2.1).
Exact: with $t=\#$bad coordinates,
$Z_A=\sum_t\binom mt\alpha_S^t(1-\alpha_S)^{m-t}\theta^{\binom t2}$,
$H_t=v^{t-1}[(1-tq)v+tq\varepsilon]$ ($t\ge1$), $H_0=1$,
$R=\sum_t\mu_A(t)H_t$ [Fractions, §S3]. $H_t$ is decreasing in
$t$: $H_{t+1}/H_t=v[1-q(v-\varepsilon)/B_t]\le1$ since
$v-1=q(v-\varepsilon)-1/d\le q(v-\varepsilon)$ and $B_t\le v$.

Necessary G2k terms (single terms of the exact $U$ sums, all
terms $\ge0$):
$$\text{(cross)}\quad \alpha_S^{2k}(E\varphi^{2k})^{kp}\le2^{kp},
\qquad
\text{(internal)}\quad \alpha_S^{2k+kp}\theta^{2kkp}\le2^{kp}.$$
Internal gives
$\log\theta\le\log(1/\alpha_S)\big(\tfrac1{2k}+\tfrac1{kp}\big)
+\tfrac{\ln2}{2k}$, hence
$(m-1)\log\theta\le\tfrac12\log(1/\alpha_S)+O(1)$ ($m\le k$).
All-bad dominance: comparing all-bad with the $m$ one-out
configurations,
$\mu_A(\text{all bad})\le\big[1+m\tfrac{1-\alpha_S}{\alpha_S}
\theta^{-(m-1)}\big]^{-1}$ [exact weight ratio].

Case $\varepsilon\ge\eta(\alpha)/2$: $R\ge H_m
=\varepsilon v^{m-1}=\Theta_\alpha(1)$ (monotone $H_t$).
Case $\varepsilon<\eta/2$: $\log E\varphi^{2k}-\ln2
\to2(1-\varepsilon)-2/\alpha-\ln2\ge\eta>0$, so (cross) forces
$\log(1/\alpha_S)\ge(p/2)\eta(1-o(1))\ge3k\eta(1-o(1))$
($p\ge6k$). Then
$\alpha_S\theta^{(m-1)/2}
=\exp(-\log(1/\alpha_S)+\tfrac{m-1}2\log\theta)
\le\exp(-\tfrac14\log(1/\alpha_S)+O(1))$ is exponentially small,
$Z_A\le(1-\alpha_S+\alpha_S\theta^{(m-1)/2})^m$ (convexity
$\binom t2\le t(m-1)/2$), so $\mu_A(t=0)\to1$ and
$R\ge\mu_A(t=0)\to1$. In both cases $R=\Theta_\alpha(1)$ for
large $k$: **two-type concentrate-then-kill cannot refute even
the sharp form** [Paper proof, asymptotic in $k$]. Scans (§S3,
$k=4,8,12$, $d=2k$, float $U$): the only passing combos have
$\theta=1$ (no concentration); minimum passing ratio $0.339$
($k=8$), $0.333$ ($k=12$); every $\theta>1$ combo fails internal
or cross G2k by $\log_2$ excess $\ge+352$; diluted
$\alpha_S=1/16$ passing combos have $R=0.971$ with
$\mu_A(\text{all bad})\approx4\times10^{-9}$. Mixed
quotient+spike variants are subsumed: spike concentration is
the $\theta$ mechanism above (R4 §5 collision-concentration
barrier: factor $\ge2$ gap between (cross) dilution cost
$\log(1/\alpha_S)\gtrsim(p/2)\Delta$ and internal dominance
$(m-1)\log\theta\lesssim\tfrac12\log(1/\alpha_S)$).

### 2.4 Soft quotient ($B=1$) and other families [Paper proof + exact]

$F(x,y)=1$ if $x_1\ne y_1$, $=c_0=1-G/d$ if $x_1=y_1$ ($G=k-1$,
$X_i=[G]\times T$): Row equality, $0\le F\le1$ so C2/G2k vacuous.
$Z_m=E[c_0^{\#\mathrm{equal\ pairs}}]$ by occupancy DP [exact
Fractions, §S4, $k\le16$]: ratios $\ge1-m/d$ all $m$ (as $B\le1$
theory §3.1 dictates), $\min$ ratio $0.595$ ($k=16,d=32$),
$\Lambda_k\approx4.05\le k^2/d=8$. **No violation.** Unscaled
quotient $G=d$, tensor two-value, spike-left, random-sign/
$\mathfrak B/0$ (ratio $\to1$, R4 §2): all satisfy the bound
(R5/R6 tables, unchanged). Summary:

| Family at $d\ge\alpha k$, $\alpha>\alpha^*$ | Tests | Ratio | Verdict |
|---|---|---|---|
| Hard column cover ($c{=}1,\varepsilon{=}0$) | G2k fails exactly ($E\varphi^{2k}>2$) | $0$ | not a counterexample |
| Soft column cover | pass iff $s=c(1-\varepsilon)\le s_G$ (+C2) | $\min\to\sqrt2\eta(\alpha)>0$ | ✓ |
| Scaled quotient $G=k-1$ | G2k fails ($t{=}1$ term) | $0$ at $m=G$ | not a counterexample |
| Concentrate-then-kill | $\theta>1$ fails (barrier) | passing: $\ge0.33$ ($k\le12$) | ✓ |
| Soft quotient $B=1$ | vacuous | $\ge1-m/d$ exact DP | ✓ |
| $\mathfrak B/0$, random-sign | pass ($M\to\infty$) | $\to1$ | ✓ (kills Var/Gram, §3) |

---

## 3. Proof attempts

Joint space $(W,Y)$, $W\sim\mu_A$, $Y$ uniform independent,
$C_i=F_{ij_0}(W_i,Y)$, $m=|A|$, $R=E\prod C_i$. Row gives
$EC_i\ge1-1/d$ under *any* $\mu_A$ (pointwise in $W_i$).

### 3.1 $B\le1$ subcase: proved [Paper proof]

If $0\le F\le1$ everywhere: for $a_i\in[0,1]$,
$\prod a_i\ge1-\sum(1-a_i)$, so for every $w$,
$H(w)\ge1-\sum_iE_y(1-F_i(w_i,y))\ge1-m/d$ (Row pointwise).
For $d\ge\alpha k$, $m\le k-1$: $R\ge1-1/\alpha=:c_1(\alpha)>0$.
Hence sharp form with $C=\log(1/c_1)$ (exponent $\ge1$). No
C2/G2k, no transfer needed. Quotient saturates $1-m/d$.

### 3.2 Uniform $\mu_A$ (internal $\equiv1$): proved, sharp form [Paper proof]

Assume internal edges $\equiv1$, so $\mu_A=\mu$ uniform product.
Put $\gamma_i(y)=E_{x_i}F_i(x_i,y)$; independence factorises
$R=E_y\prod_i\gamma_i(y)$.

*Moments.* $E\gamma_i\ge1-1/d$ (Row averaged over $x_i$) and
$E\gamma_i^{2k}=U_{1,2k}(F_i^\top)\le2$ by grid monotonicity +
transpose (§1 erratum box: $U_{1,2k}$ is a *column-mean* moment,
controlled; $EF^{2k}$ is not).

*$\delta$-coverage lemma.* For $\delta\in(0,1)$,
$q_i(\delta)=P(\gamma_i<\delta)$ satisfies, for $k\ge K_0(\delta)$,
$$q_i(\delta)\le\frac{1/d+(\ln2)/(2k)+o(1/k)}{1-\delta}.$$
Proof: Hölder,
$1-1/d\le E\gamma_i\le\delta q_i+(E\gamma_i^{2k})^{1/2k}
(1-q_i)^{1-1/2k}\le\delta q_i+2^{1/2k}(1-q_i)^{1-1/2k}$;
$q_i>1/2$ is impossible for large $k$ (RHS $\le\delta+2^{1/k-1}
\le0.84<1-1/d$ when $\delta\le0.33$, $k\ge100$); expanding
$2^{1/2k}=1+(\ln2)/(2k)+O(1/k^2)$ and
$(1-q_i)^{-1/2k}=1+O(q_i/k)$ gives
$q_i[(1-\delta)-O(1/k)]\le1/d+(\ln2)/(2k)+O(1/k^2)$. ∎
With $\delta=\eta/2$, $\eta=\eta(\alpha)>0$:
$\sum_iq_i\le(1-\eta+o(1))/(1-\delta)\le1-\eta/4$ for
$k\ge K_0(\alpha)$ ($m\le k$, $d\ge\alpha k$).

*Excess lemma.* $s_i:=E(1-\gamma_i)_+\le1/d+2/(e(2k-1))$.
Proof: $s_i=1-E\gamma_i+E(\gamma_i-1)_+\le1/d+E(\gamma_i-1)_+$.
With $p=P(\gamma_i>1)$,
$E(\gamma_i-1)_+\le2^{1/2k}p^{1-1/2k}-p\le\max_p f(p)
=p^*/(2k-1)$, $p^*=2(1-\frac1{2k})^{2k}\le2/e$. ∎

*Clamped step.* Let $b_i=\mathrm{clamp}(\gamma_i,\delta,1)\in
[\delta,1]$, $E=\{\forall i,\gamma_i\ge\delta\}$,
$S=\sum_i(1-b_i)$, $K=\log(1/\delta)/(1-\delta)
=\max_{b\in[\delta,1]}\frac{-\log b}{1-b}$.
On $E$, $\prod\gamma_i\ge\prod b_i\ge e^{-KS}$; off $E$ product
$\ge0$. Hence by conditional Jensen,
$$R\ge E\big[e^{-KS}\mathbf1_E\big]
\ge P(E)\exp\big(-K\,E[S\mid E]\big)
\ge P(E)\exp\big(-K\,E[S]/P(E)\big).$$
$P(E)\ge1-\sum q_i\ge\eta/4$; $E[S]\le\sum s_i\le m/d+2m/(e(2k-1))
\le1/\alpha+2/e\le2$. Therefore
$R\ge(\eta/4)\exp(-8K/\eta)=:c(\alpha)>0$, independent of $k,m$.
Sharp form with $C=\log(1/c(\alpha))$. ∎
(Downstream only needs $k\ge9216$; $K_0(\alpha)$ adjustments for
small $k$ are finite-case and do not affect §5.)

*Remark.* The cruder bound $R\ge E\prod(\gamma_i\wedge1)
\ge1-\sum s_i$ gives $\Theta(1)$ only for $\alpha>e/(e-1)
\approx1.582$ (constant $1/e$ vs sharp $(\ln2)/2$); the clamped
step above recovers the sharp threshold $\alpha^*$ because
$P(E)$ uses the sharp $\delta$-coverage constant while $E[S]$
needs only the crude excess bound. The $t$-integral (Fréchet)
optimisation of §2.1 gives the same $\sqrt2\eta$ scale.

### 3.3 General $\mu_A$: the clamped template and where it breaks

Apply §3.2's template directly to $C_i$ on the joint space:
$\tilde C_i=\mathrm{clamp}(C_i,\delta,1)$, $E=\{\forall C_i\ge\delta\}$,
$S=\sum(1-\tilde C_i)$:
$R\ge P(E)\exp(-KE[S\mid E])$. The two inputs that
$\gamma_i$-profiles supplied uniformly are now
$$\text{(i)}\ \sum_iP(C_i<\delta)\le1-\eta',
\qquad\text{(ii)}\ \sum_iE(1-C_i)_+\le2.$$
Both are **false** under general $\mu_A$ [Paper proof on
$\mathfrak B/0$, R4 §2.2: $F=\mathfrak B$ w.p. $1/\mathfrak B$ else
$0$, $M\to\infty$ pattern passing Row/C2/G2k; joint cells
$(W_i,Y)$ asymptotically independent, so
$P(C_i<\delta)\approx1-1/\mathfrak B$ ($\delta<1$),
$E(1-C_i)_+\approx1-1/\mathfrak B$, sums $\approx m$; yet
$R=E\prod C_i\to1$ because on the good event (probability
$\mathfrak B^{-m}$) the product is $\mathfrak B^m$ — compensation
that clamping at $1$ discards]. Clamping at $T=\mathfrak B$
repairs this instance ($E[S_T\mid E]=0$, $T^mP(E)=1$) but then
$K_T\approx\log(T/\delta)$ is unbounded in $\mathfrak B$, and
$E[S_T\mid E]\le E[S_T]/P(E)$ is lossy by $\mathfrak B^m$.
The repair must be *compensated and conditional* — §4.

Variance version: $\sum\mathrm{Var}(C_i)\le Cm/d+C'm/k$ is false
in general ($\mathfrak B/0$: $\mathrm{Var}\to\mathfrak B-1$ per
$i$, ratio $\to1$) and insufficient where true (R6 §5.1 column
cover at $d=k$: $\sum\mathrm{Var}\approx1$, ratio $0$; binding
quantity coverage $\sum q_j=1$, disjoint bad events). Marginal
second moments do not detect coverage in either direction.

$\|d_i\|_2\le C$: false at $d=k$ (R6 §4.2, $\|d\|_2^2=k-1$);
at $d\ge\alpha k$ no counterexample was found (column-truncated
family gives $\|d\|_2^2\approx1/(1-c)\le1/\eta$ under G2k;
tensor gives $\exp(O(k/d))$; spike/$\mathfrak B/0$ give $\approx1$),
but §3.5 shows the usual proof route (Gram-diagonal) is invalid,
and $\|d_i\|_2$ bounds are essentially the transfer step itself
(R4 §4 circularity: $\|d_i^{(A\cup i)}\|_2^2$ is a ratio for the
doubled graph with squared kernels, which fail G2k). Status at
$\alpha>\alpha^*$: **open**, not assumed anywhere below.

Hypercontractivity cannot substitute: the extremal densities
are degree-1 indicators on general alphabets, where
Bonami–Beckner fails (R6 §4.3).

### 3.4 ANOVA attempt [Paper proof on cover; open in general]

$R=1+\sum_{S\ne\emptyset}E\prod_{i\in S}(C_i-1)
=: \sum_{t\ge0}S_t$. For soft column cover ($c=1$):
$$S_t=\tbinom mt\big[(1-tq)(v-1)^t+tq(\varepsilon-1)(v-1)^{t-1}\big]
\quad\text{[exact]},$$
$\sum_{t\le m}S_t=\varepsilon v^{m-1}$. Scans (§S6, exact):
hard case $k=32$, $d=52$ ($\alpha=1.625$): $P_1=0.404$,
$P_2=0.079$, $P_3=0.010$, $R=0$ — pair truncation overestimates
by $0.079$, and $S_3$ is $87\%$ of the tail beyond pair
($79$–$95\%$ across the scan; soft $\varepsilon=1/4$:
$P_2-R\in[0.008,0.064]$, $S_3/$tail $\in[0.87,0.95]$).
Asymptotically $S_t\approx s^{t-1}(s-t)/t!$ with
$s=c(1-\varepsilon)-1/\alpha$ (for $t\ll m$): the tail after
order $T$ is dominated by $S_{T+1}$ ($s<1$ Poisson-like tail),
and the full sum telescopes to $e^s(1-s-1/\alpha)$-type form
whose vanishing at $s=1-1/\alpha$ (coverage) is invisible to
any fixed order as $\alpha\downarrow\alpha^*$ ($s_G\to(\ln2)/2$,
tail beyond pair $\to0.061$ while $R\to0$, §S6 pattern).
**The saturating order is the first omitted order; no fixed
$T$ works.** In general $S_t$ ($t\ge2$) are $t$-fold star
moments $E\prod_{i\in S}(C_i-1)$ under $\mu_A\otimes$unif,
expanding to mixed moments $E_y\prod_{i\in T}\gamma_i^{A}(y)$
($\gamma_i^A$ = $\mu_{A,i}$-column means) contracted against
internal edges. Bounding them order-by-order is the leaf-
contraction problem of R4 §4; §3.5 shows the $t=2$ Gram form
needed there is false as stated.

### 3.5 Gram-diagonal: deterministic exact counterexample [Paper proof]

R5 corrected conjecture:
$\sigma_1(J_{jk})^2E_x[\mathrm{Gram}_{ij}(x,x)
\mathrm{Gram}_{ik}(x,x)]\le C(1/d^2+1/k)$.
R6 §4.4 refuted it with random $\mathfrak B/0$ edges
($\approx\mathfrak B^2/(8k)$). The following deterministic
variant is exact at every finite size and also kills the
centred form (§S5b). Vertices $i,j,k$; $X_i$ half typeA, half
typeB; blocks $S_j\subset X_j$, $B_k\subset X_k$ of fraction
$q=1/\mathfrak B$; $g(z)=0$ on $B_k$, $=\mathfrak B/(\mathfrak B-1)$ else.
$$F_{ij}(x,y)=\mathfrak B\mathbf1_{y\in S_j}\ (\text{typeA }x),\ 1\ (\text{typeB});\quad
F_{ik}(x,z)=\mathfrak B\mathbf1_{z\in B_k}\ (\text{typeA}),\ 1;\quad
F_{jk}(y,z)=g(z).$$
Row means $=1$ everywhere. For $F_{ik}$:
$U_{r,s}=\big[\tfrac12+\tfrac12(q\mathfrak B)^s\big]^r=1$ for all
$r,s$ (product nonzero iff all columns in $B_k$; $q\mathfrak B=1$),
so C2/G2k pass with $U\equiv1$ (same for $F_{ij}$);
$F_{jk}$: $U_{r,s}=(Eg^r)^s$, $Eg^2=1/(1-q)$,
$Eg^{2k}=(1-q)^{1-2k}\le2$ for $q=1/\mathfrak B$,
$\mathfrak B\ge8k$ say (checked exact §S5 for the $q=1/(8k)$
scaling; here $Eg^{2k}\le e^{2k/\mathfrak B}\le2$ for
$\mathfrak B$ large). C2$_d$ for $g$ at given $d$:
$(Eg^2)^d=(\mathfrak B/(\mathfrak B-1))^d
\le e^{d/(\mathfrak B-1)}\le2$ once $\mathfrak B\ge2d$ —
so choose $\mathfrak B\ge\max(8k,2d)$ (then let
$\mathfrak B\to\infty$ at fixed $k,d$; $B=\mathfrak B$,
$p\ge3k\log_2(4\mathfrak B)$). $\mathrm{Gram}_{ij}(x,x)=\mathfrak B$
(typeA) / $1$ (typeB), likewise $ik$;
$E_x[\mathrm{Gram}_{ij}\mathrm{Gram}_{ik}]
=(\mathfrak B^2+1)/2$; centred product $=((\mathfrak B-1)/2)^2$
(types perfectly correlated). $J_{jk}(y,z)=g(z)-1$ is rank-1
with $\sigma_1^2=E(g-1)^2=q/(1-q)=1/(\mathfrak B-1)$. Hence
$$\sigma_1(J_{jk})^2E_x[\mathrm{Gram}_{ij}\mathrm{Gram}_{ik}]
=\frac{\mathfrak B^2+1}{2(\mathfrak B-1)}\approx\frac{\mathfrak B}2
\to\infty,\qquad
\sigma_1^2\cdot(\text{centred})\approx\frac{\mathfrak B}4\to\infty$$
at fixed $k,d$ (any $\alpha$; $\mathfrak B$ unbounded with
$p\ge3k\log_2(4\mathfrak B)$, $M$ free). Yet the actual objects
are harmless: $Z_{\{i,j,k\}}=1/2$ (typeA contributes $0$ since
$F_{ik}$ is supported where $g=0$; typeB contributes $1$),
$Z_{\{i,j\}}=1$, insertion ratio $=1/2$;
$d_i=2$ on typeB, $0$ on typeA, $\|d_i\|_2^2=2$ exactly.
The loss in the Gram bound is alignment: leaf contraction on
$j$ is against the *constant* left singular vector of $J_{jk}$
(mean $r_{ij}(x)=1$), not $\|F_{ij}(x,\cdot)\|_2=\sqrt{\mathfrak B}$;
and $|\langle F_{ik}(x,\cdot),g-1\rangle|=1$ (typeA) while
$\sigma_1\|F_{ik}(x,\cdot)\|_2=\sqrt{\mathfrak B/(\mathfrak B-1)}
\cdot\sqrt{\mathfrak B}$-type bounds give $\gg1$. **Any sharp
leaf inequality must use row-profile structure (means
$\approx1$, centred parts), not Gram $L^2$ norms.** No such
inequality is proved here; this is part of the §4 open step.
(Under $d\ge\alpha k$+G2k, $\mathfrak B$ is *not* bounded:
$B=\mathfrak B$ with $p$ adapted and $M$ large passes, R4 §2.2;
$o(1)$-checks: $\mathfrak B/0$ passes G2k by $M\to\infty$
dominated convergence, $E_\sigma U\to1$, Markov — $\log M\gg
kp\log\mathfrak B$ suffices.)

---

## 4. The exact open step: compensated transfer-of-coverage

§3.2 proves sharp M′′ when $\mu_A$ is uniform. §3.3–3.5 show
every naive generalisation (union bound on $P(C_i<\delta)$,
$\sum E(1-C_i)_+$, $\sum\mathrm{Var}$, $\|d_i\|_2$ via
Gram-diagonal, hypercontractivity, fixed-order ANOVA) is
false or insufficient. What is needed is the compensated
form of the clamped step. Fix $\delta=\eta(\alpha)/2>0$ and
caps $T_i>0$ to be chosen from the marginal law of $C_i$ under
$\mu_A\otimes$unif (e.g. $T_i=1$ in §3.1–3.2 and quotient;
$T_i=\mathfrak B$ in the $\mathfrak B/0$ case; $T_i=v_i$ in
soft cover). Let $E=\{\forall i,C_i\ge\delta\}$.

**(TC1) Compensated coverage:**
$\big(\prod_iT_i\big)P(E)\ge c(\alpha)>0$ (sharp form), resp.
$\ge\exp(-C_1(m/d+m/k+1))$ (weak form sufficient downstream).

**(TC2) Compensated log-deficit:**
$E\big[\sum_i\log(T_i/C_i)\,\big|\,E\big]\le C(\alpha)$ (sharp),
resp. $\le C_2(m/d+m/k+1)$ (weak).

TC1+TC2 $\Rightarrow$ sharp M′′: on $E$,
$\prod C_i=(\prod T_i)\exp(-\sum\log(T_i/C_i))$, so
$R\ge(\prod T_i)P(E)\exp(-E[\sum\log(T_i/C_i)\mid E])$
(conditional Jensen) $\ge c(\alpha)e^{-C(\alpha)}$.
TC1+TC2 are true in every family computed: uniform (§3.2,
$T_i=1$), $B\le1$ ($T_i=1$, deficit $0$ on $E$ up to $1$),
soft cover ($T_i=v$, $E=$ all $Y$ since $\delta<\varepsilon_{\min}
=\eta$, deficit $mq\log(v/\varepsilon)\approx\log(v/\eta)$),
$\mathfrak B/0$ ($T_i=\mathfrak B$, deficit $0$ on $E$),
quotient ($T_i=1$, deficit $0$), concentrate-then-kill
passing combos (§2.3). Naive choices fail: $T_i\equiv1$ kills
TC1 on $\mathfrak B/0$ ($\mathfrak B^{-m}$); $T_i\equiv B$
kills TC2's absolute bound ($m\log(B/\delta)$ worst case);
per-threshold product-marginal bounds
$P(\cap\{C_i>t_i\})\ge e^{-C}\prod P(C_i>t_i)$ are false even
in passing soft cover (take $t_i\in(\varepsilon,v)$: LHS $=0$,
RHS $>0$; compensation lives in the *integrated* layer-cake /
conditional form, not per-threshold). **Proving TC1+TC2 for
some marginal-based caps $T_i$ under general $\mu_A$ passing
Row$_d$/C2$_d$/G2k at $d\ge\alpha k$ is the exact open step.**
Equivalently: transfer of *coverage* (not variance, not
marginals, not Gram norms) from uniform to $\mu_A$, with
compensation caps tracking the large-value tail of each $C_i$.

Status summary: M′′$_{\alpha}^{\mathrm{sharp}}$ open at TC;
M′′$_{\alpha}^{\mathrm{weak}}$ open at weak TC; both proved
for $B\le1$ (all $\alpha\ge1$) and internal$\equiv1$
($\alpha>\alpha^*$, $k\ge K_0(\alpha)$). No family in §2
violates either form at $\alpha>\alpha^*$.

---

## 5. Downstream conditional consequence [Paper proof]

**Theorem (conditional, refined).** *Assume weak
M′′$_{\alpha}$: there is $C\le4L$ ($L$ as in 569, $L\ge4\times10^4$)
such that for all systems with $d\ge\alpha k$
($\alpha>\alpha^*:=2/(2-\ln2)$), every insertion ratio
$Z_{A\cup j_0}/Z_A=E_{\mu_A}H\ge e^{-C|A|}$ whenever $Z_A>0$
(interface: $Z_A>0$ is exactly `tilt`'s `hnorm`
$E[q_0E_xq_1]=1$ with $q_0=\mathrm{pairProd438}/Z_A$,
$q_1=\mathrm{incProd438}$; frozen `weighted_pivot` is at
$d=9216k^2$ only, the $d_0=k^a$ carrier is THRESHOLD arithmetic).
Then $\Lambda_k\le Ck(k-1)/2<2Lk^2-2\log k$ $(\star)$ for
$k\ge9216$ (at $C=4L$: $\Lambda=2Lk(k-1)<2Lk^2-2\log k$),
`mmin` unchanged (PIVOT §3), and with $d_0=k^a$ (steps $\sim k^a$,
G2k fresh $k^8$ unchanged, radius $k^{a+1}$)*
$$E=2a+9\quad\text{for every }a\ge\alpha,\qquad
\inf_{a>\alpha^*}E=2\alpha^*+9=12.0608\ldots\ \text{(not attained)};$$
$a=2\Rightarrow13$ (frozen value). *Sharp form
$\exp(-C'(m/d+m/k+1))$ with any fixed $C'$ gives the same
conclusion with $\Lambda=O(k)$ for $k\ge k_0(C')$; the
$C\le4L$ hypothesis is what keeps the frozen $k\ge9216$
threshold verbatim. If $C_\alpha\to\infty$ as
$\alpha\downarrow\alpha^*$ (as in §3.2 subcase proofs), read
the infimum over $\{\alpha:C_\alpha\le4L\}$ accordingly.*

Status of hypotheses:
- Literal M′′$_{d\ge k}$ ($a\ge1$): **false** (R6 §2 at $d=k$;
  R6 §3 for $k\le d\le D_k$, $D_k/k\to\alpha^*$). $E=11$
  infimum withdrawn; any literal-route proof needs
  $d/k>\alpha^*$ asymptotically.
- Refined M′′$_{\alpha}$ ($\alpha>\alpha^*$): **open** at TC
  (§4). Proved subcases: $B\le1$ (all $\alpha\ge1$);
  internal$\equiv1$ sharp form (§3.2). Template ($0/v$)
  column kernels are subsumed by §3.2; general template
  kernels under general $\mu_A$ are not (same TC step).
- Kernel455-restricted route ($a<\alpha^*$): not addressed;
  §2 kernels are not claimed `kernel455` (R5 §6 open route).

**Necessity.** $d<k$: quotient (R5). $k\le d\le D_k\approx
\alpha^*k$: column-cover/scaled quotient (R6). $d>\alpha^*k$:
open (TC). Spike/tensor force $\Lambda=\Theta(k^2/d)$
throughout. **Unconditional: $a=2$, $E=13$ (frozen).**

---

## 6. Experiment record

- **ID/date/track:** 2026-12-15-round7-coverage-01 / R7-B.
- **Claim tested:** M′′$_{d\ge\alpha k}$ ($\alpha>\alpha^*$,
  per-insertion ratio in weak $\exp(-C|A|)$ and sharp
  $\exp(-C(|A|/d+|A|/k+1))$ forms) via transfer-of-coverage
  (union bound on $\{C_i<\delta\}$, ANOVA/Gram-diagonal,
  clamped Jensen with compensation caps); weakest sufficient
  downstream form; counterexample search at $d\ge\alpha k$.
- **Method:** verbatim Lean tilt definitions (§1); downstream
  exponent bookkeeping (§1); soft/hard column-cover exact
  optimisation (§2.1, asymptotic + exact scans $k\le64$);
  scaled-quotient $t{=}1$ G2k term (§2.2); two-type
  concentrate-then-kill necessary-term barrier + exact
  $Z/H_t/R$ scans (§2.3); soft-quotient occupancy DP (§2.4);
  $B\le1$ and uniform-$\mu_A$ proofs (§3.1–3.2); naive-transfer
  counterexamples $\mathfrak B/0$ (§3.3), ANOVA tails (§3.4),
  deterministic mixed $\mathfrak B/0\times$partition (§3.5).
- **Reproduce:** `python scripts/coverage_scan.py`
  (Python 3.11+, stdlib only, deterministic; output
  `results/run_log.txt`, exit 0). Exact Fractions in
  §S1/S4/S5/S5b/S6; §S3 $U$-values float logsumexp.
- **Verdict:** M′′$_{\alpha}$ ($\alpha>\alpha^*$) **open** at
  compensated transfer-of-coverage TC1+TC2 (§4). Proved:
  $B\le1$ subcase; uniform-$\mu_A$ sharp form. Refuted (naive
  forms): $\sum q_i^A\le1-\eta$, $\sum E(1-C_i)_+\le2$,
  Gram-diagonal (centred and uncentred), fixed-order ANOVA,
  per-threshold product-marginal coverage. No counterexample
  at $d\ge\alpha k$ in any family scanned (soft-cover minimum
  $\to\sqrt2\eta(\alpha)>0$ exact threshold). Conditional
  downstream: $E=2a+9$, infimum $2\alpha^*+9\approx12.06$;
  unconditional $E=13$.
- **Evidence:** this file; `scripts/coverage_scan.py`,
  `results/run_log.txt` (SHA-256 in `EXPERIMENT.md`).
- **Failed steps (precise):** (i) union bound on joint bad
  events under $\mu_A$ — $\mathfrak B/0$ compensation (§3.3);
  (ii) Gram-diagonal leaf contraction — deterministic mixed
  family, $\|d_i\|_2^2=2$ vs quantity $\approx\mathfrak B/2$
  (§3.5); (iii) ANOVA truncation — tail dominated by first
  omitted order, $S_3$ is 79–95% of pair tail (§3.4);
  (iv) $\|d_i\|_2$/hypercontractivity transfer — false at
  $\alpha=1$, circular at $\alpha>\alpha^*$ (§3.3);
  (v) concentrate-then-kill — necessary-term LP barrier
  (§2.3).
- **Next step:** prove TC1+TC2 (or weak analogue) for
  marginal-based caps under $\mu_A$ from Row/C2/G2k at
  $d\ge\alpha k$ — a centred row-profile leaf inequality
  (§3.5) replacing Gram norms; or exhibit $\alpha>\alpha^*$
  passing family violating TC1 (compensated coverage
  $<e^{-C(m/d+m/k+1)}$) beyond two-type mechanisms.

Label summary: §1 downstream bookkeeping and §3.1–3.2,
§2.1 optimisation, §2.3 barrier, §3.5 construction [Paper
proof]; §1 Lean definitions [Lean-checked]; §2 scans, §3.4
tails [Numerical] (exact where stated); §4 TC and §5
implication [Conditional] on TC / weak M′′$_{\alpha}$ as
stated. Registration in `experiments/INDEX.md` left to
coordinator (task scope: write only in this folder).
