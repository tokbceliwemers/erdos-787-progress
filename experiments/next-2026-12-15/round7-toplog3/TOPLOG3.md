# Round 7 Track R7-C: repaired TOP-log — (NEC) arbitrary-U necessity and (FD-INT) intermediate-D sufficiency

- **ID / date / track:** `2026-12-15-round7-toplog3-01` (this note) / 2026-12-15 /
  R7-C subagent / `experiments/next-2026-12-15/round7-toplog3/` (only place written).
  Numerics records `records/2026-12-15-round7-toplog3-01.md` (exact $\mu$),
  `-02` (analytic exponents) in `records/`.
- **Scope:** round6-toplog2 TOPLOG2.md open steps (NEC) arbitrary-$U$
  necessity and (FD-INT) intermediate-doubling sufficiency, plus exact
  $\mu(64,4)$. Paper math + exact small-case Python (R6 scripts copied).
  No Lean.
- **Sources read first:** `AGENTS.md`; `round6-toplog2/TOPLOG2.md`
  ((APH) false via digit $Y_0$; (NEC) open; (FD-spec) bounded-$D$ proved
  modulo quoted Bernstein/Hoffman/Green–Ruzsa; (FD-INT) open; exact table
  $(32,3),(32,4)$ brackets, $(64,3)\in[47,61]$, $(64,4)\in[18,50]$;
  G1$''$ $\alpha\le A^{3/2}$polylog only); `round4-top/TOP.md`
  (TOP-weak proved, central-box reduction); `round5-toplog/TOPLOG.md`
  (normalisation $\mathcal R$, (FD) form).

## Verdict summary

| Object | Verdict |
|---|---|
| **(NEC) arbitrary-$U$ necessity in $\mathcal R$** ($\mu_{\rm dens}\ge c(\log\|C\|)/B$) | **OPEN; threshold exponent undetermined, $\beta\in[0,1]$** [§2]. Write conjectured threshold $\varepsilon^*=(\log\|C\|)/\bigl(B(\log B)^\beta\bigr)$. Proved here: (i) first-moment averaging over *any* distribution on $U$ caps at $1/(2B-1)$ (fractional barrier, §2.1 — reproved in sharp form); (ii) second-moment/Paley–Zygmund over translates cannot beat it (wrong direction; digit counterexample, §2.2); (iii) AP+subcube pattern families together cap at $\beta=1$: digit $Y_0$ + random augmentation hits both at density $(1+o(1))(\log\|C\|)/(B\log B)$ on an explicit subsequence [Proved §2.3, numbers `exponents3.py` §B]; (iv) hitting all $U\subseteq$ digit half-cube $H$ is *equivalent* to the original problem on $[m]^D$ with $\log\|H\|=(1-o(1))\log\|C\|$ [Proved §2.4] — the obstruction is self-similar, not a pattern family. Unconditional: $\varepsilon^*\ge c/B$ (Turán). Conditional on named **(APH-log)** (digit-optimal AP-hitting lower bound): $\varepsilon^*\ge c(\log\|C\|)/(B\log B)$ ($\beta\le1$ attained by APs). Conditional on full (FD): $\varepsilon^*\le C(\log\|C\|)/B$ ($\beta\ge0$). **$\beta=0$ (NEC true) vs $\beta=1$ (digit scale sharp for arbitrary $U$) is exactly open.** |
| **(FD-INT) intermediate $D_0<D\lesssim B/K$** | **OPEN; container-union method proved dead beyond bounded $D$** [§3]. Spectral $K_{\rm req}(D)\approx72(F(D)+1)r(D)$ computed for quoted shapes (illustrative $C=1$): Green–Ruzsa $D=3$ already $\log_{10}K_{\rm req}\approx95$; Sanders shape $D=2$: $\approx6.2$, $D=3$: $\approx10.6$ (`exponents3.py` §C). Intervals ($r=1,F=f$): spectral works iff $f\lesssim K/72$. AP-containing containers have per-container failure $\ge\exp(-2K\lambda(1+o(1)))$, so union over $\exp(r(D)\lambda)$ containers needs $K>r(D)/2$ — false for large $D$ at any fixed $K$ [Proved §3.4]. Needed: per-GAP rate depending on internal $D_P=\min_{U\subseteq P}\|{\rm Mid}(U)\|/(B+1)$ (statement **(FD-INT$'$)**, §3.5); spectral gives rate $\gamma=1/(72F(D_P))$ decreasing in $D_P$, the wrong direction. In G1$''$ parameters $B=A=\lambda^3$: $D_{\min}=2$ (long-line shapes) up to $B^{0.585}$ (binary boxes), intermediate range nonempty in all geometries [§3.3]. |
| **TOP-log route to G1$''$ $\alpha\le A$** | **DEAD (in min-hit (S$\delta$) form) regardless of (NEC)/(FD)** [Proved §4]. Any universal sufficiency "min-hit $\ge\varphi(C,B)\Rightarrow\alpha_C\le B$ whp" valid for all boxes must have $\varphi(C,A)\ge\mu_{\rm dens}(C,A)$; on $s=2$ boxes $\mu_{\rm dens}\ge(1/4)(1/A-1/\|C\|)$ (Turán). G1$''$ needs $\varphi\le q_0\approx\tfrac13A^{-1.497}$ on intermediate $s=2$ central boxes, but $q_0/(1/4A)\asymp A^{-0.497}\to0$: uniform profile $\delta\equiv q_0$ is a counterexample (random $Y$ has $\alpha>A$ whp by Turán counting). Best $\alpha$ any such $\varphi$ can give is $\gtrsim A^{1.497}$. Scope: min-hit/universal-profile form (the TOPLOG §6 form); a profile-sensitive statement using average-vs-min gap on corner sub-boxes is *not* ruled out by §4 alone and remains the (NEC-corner) question for the candidate itself (§4.3). |
| **Exact small cases** (§5) | [Numerical-exact, R6 values reproduced] $(32,4)\in[18,21]$ unchanged (strong-init CG master optimum $18$, $\alpha=6$–$8$, tailing). **$(64,4)\in[33,50]$ improved this round** (was $[18,50]$): strong-init CG ($L_0=15$, 52,152 interval-subset constraints) CP-SAT dual bound $33.0$ (valid lower bound for $\mu$ via restricted master; LP cap is $125/7\approx17.9$), incumbent $50$ verified $\alpha=4$ (R6 greedy). $(64,3)\in[47,61]$ unchanged. Fixed-$B$ cases outside $\mathcal R$ (controls only). Finite AP-free check: $r_5(125)\ge72$ verified (digit gives 64) — digit not finite-optimal (`apfree_test3.py`). |

Labels: **[Proved]** complete here (elementary, given quoted §2.5-type
inputs only where flagged); **[Proved modulo quoted]** = modulo named
literature forms (matrix Bernstein/Hoffman, Freiman containers) as in
TOPLOG2; **[Conditional]** = modulo named (APH-log)/(FD)/(FD-INT$'$);
**[Numerical-exact]** solver results labelled OPTIMAL/bracket.

---

## 1. Fixed normalisation (TOPLOG2 §1, restated)

$\ell=1$ centres. Box $C=\prod_{i=1}^d[0,m_i-1]\subset\mathbb Z^d$,
$|C|=\prod m_i$, support $s=\#\{i:m_i>1\}$.
${\rm Mid}^*(C)=\{a+b:a,b\in C,a\ne b\}$,
$|{\rm Mid}^*(C)|=\prod_i(2m_i-1)-2^{s}$.
$G(C,Y)$: distinct $a,b$ adjacent iff $a+b\in Y\subseteq{\rm Mid}^*(C)$.
$$\mu_{\rm count}(C,B)=\min\{|Y|:\alpha(G(C,Y))\le B\},\quad
\mu_{\rm dens}=\mu_{\rm count}/|{\rm Mid}^*(C)|,\quad 1\le B<|C|.$$
$\alpha\le B$ iff every $U\subseteq C$, $|U|=B+1$, has
${\rm Mid}(U)\cap Y\ne\varnothing$.
$\lambda_C=\log|C|$ (natural).

**Regime $\mathcal R$:** $B\to\infty$, $\lambda_C/B\to0$, $B/|C|\to0$.
**TOP-log-N($\mathcal R$):** $\mu_{\rm dens}\ge c\lambda_C/B$, some absolute
$c>0$, all boxes in $\mathcal R$.
**TOP-log-S($\mathcal R$):** Bernoulli($\varepsilon$) $Y$,
$\varepsilon=K\lambda_C/B$, $K$ absolute large, has $\alpha_C\le B$ whp in
$\mathcal R$.
1-D first: $C=[0,N)$, pool $[1,2N-3]$, $\lambda=\log N$.

**(NEC)** is TOP-log-N contraposed: $\varepsilon\le c\lambda_C/B\Rightarrow
\exists U$, $|U|=B+1$, ${\rm Mid}(U)\cap Y=\varnothing$, for every $Y$ of
density $\varepsilon$ (equivalently every $Z={\rm Mid}^*\setminus Y$ of
density $1-\varepsilon$ contains some ${\rm Mid}(U)$).

Define the **threshold** $\varepsilon^*(C,B)=\sup\{\varepsilon:$ every $Y$
of density $\le\varepsilon$ admits an avoiding $U\}$; by minimality
$\varepsilon^*<\mu_{\rm dens}\le\varepsilon^*(1+o(1))$ at integer scale
($\varepsilon^*=\mu_{\rm dens}$ up to $1/|{\rm Mid}^*|$ granularity:
$Y$ of density $<\mu_{\rm dens}$ has $\alpha>B$ by definition of $\mu$).
So determining $\varepsilon^*$ *is* determining $\mu_{\rm dens}$ up to
constants. We parametrise $\varepsilon^*= \lambda_C/\bigl(B(\log B)^\beta\bigr)$
on the subsequence $B=\lambda^3$ (so $\log B\asymp\log\lambda_C$ and
$\lambda_C/B\to0$); $\beta=0$ is TOP-log-N, $\beta=1$ is the AP-digit scale.

## 2. (NEC): averaging barriers, pattern cap at $\beta=1$, half-cube obstruction

### 2.1 First-moment barrier [Proved]

**Theorem 2.1 (no averaging over $U$ beats $1/B$).** Let $\mu$ be any
probability distribution on $(B+1)$-subsets $U\subseteq C$. For fixed $Y$,
$X_U=|{\rm Mid}(U)\cap Y|$, $\mathbb E_\mu X=\sum_{\sigma\in Y}p_\sigma$,
$p_\sigma=\Pr_\mu[\sigma\in{\rm Mid}(U)]$. If $\max_\sigma p_\sigma\le\rho$
then $\mathbb E_\mu X\le\varepsilon|{\rm Mid}^*(C)|\rho$, so existence of
avoiding $U$ via $\mathbb E_\mu X<1$ requires
$\varepsilon<1/\bigl(|{\rm Mid}^*(C)|\rho\bigr)$. But
$\sum_\sigma p_\sigma=\mathbb E_\mu|{\rm Mid}(U)|\ge2B-1$ (at least $2B-1$
distinct pair sums for every $U$, by a generic linear functional), hence
$\rho\ge(2B-1)/|{\rm Mid}^*(C)|$ and the method can only ever give
$$\varepsilon^*\ \le\ \frac1{2B-1}\qquad\text{(density units)},$$
with equality only if coverage is uniform over the pool and
$|{\rm Mid}(U)|=2B-1$ $\mu$-a.s.

*Proof.* As written; the last inequality is $\rho\ge$ average of $p_\sigma$.
∎

This is the LP-duality cap of TOPLOG2 §2.3 stated as a barrier for *every*
averaging distribution (translates, dilates, subcubes, random subsets —
all are distributions $\mu$). In particular averaging over translates
$t$ of a fixed pattern $U_0$ with $|{\rm Mid}(U_0)|=\kappa(B+1)$:
$p_\sigma\approx\kappa B/|C|$ (interior $\sigma$), $\rho\approx2\kappa B/|{\rm Mid}^*|$
in 1-D, $\mathbb E X\approx2\varepsilon\kappa B$; $\mathbb E X<1$ iff
$\varepsilon\lesssim1/(2\kappa B)$. Dilating ($U_0\mapsto sU_0+t$) does not
change $\mathbb E|{\rm Mid}|$ and cannot beat the cap. **Corollary:**
any proof of (NEC) at $\varepsilon\gg1/B$ must use that $X_U=0$ for some
$U$ *without* $\mathbb E X<1$ — i.e. integrality (distribution of $X$
concentrated on $0$ for some $U$ despite mean $\gg1$), never a bare mean.

Remark on the prompt's entropy balance: for random $Y$ the union-bound
condition $\varepsilon\kappa B\gtrsim\log\#\mathcal F$ is the *sufficiency*
balance; run backwards for fixed $Y$ existence of avoiding $U$ needs
$\mathbb E_{U\sim\mu}|{\rm Mid}(U)\cap Y|<1$, i.e.
$\varepsilon\kappa B\lesssim1$. The two coincide only if $Y$ is random and
$\mu$ is uniform over the family — and then Theorem 2.1 caps it at $1/B$.

### 2.2 Second moment goes the wrong way [Proved barrier]

Suppose $\mu$ is a distribution on $U$ with $\mathbb E X=m\gg1$
(e.g. $\varepsilon=c\lambda_C/B$, $\kappa=O(1)$: $m\asymp c\lambda_C$).
Paley–Zygmund / Chebyshev give *lower* bounds on $\Pr[X>0]$:
$\Pr[X>0]\ge m^2/\mathbb E[X^2]$. To prove $\Pr[X=0]>0$ one needs an
*upper* bound on $\Pr[X>0]$, e.g. anti-concentration
$\Pr[X=0]\ge1-m/\min_{X>0}X$ — vacuous since $X$ integer $\ge1$ on
$\{X>0\}$ gives only $\Pr[X>0]\le m$. Explicit obstruction: digit $Y_0$
(TOPLOG2 §2.2) hits *every* AP-translate family ($U$ = intervals/APs,
$\kappa=2$) at density $\varepsilon_0\asymp\lambda/(B\log B)$, where
$m=\mathbb E X\asymp\varepsilon_0\cdot2B\asymp2\lambda/\log B\to\infty$
along $B=\lambda^3$, yet $\Pr[X=0]=0$ exactly. So second-moment over
translates/dilates of any AP pattern *cannot* yield an avoiding $U$ at
$\varepsilon\asymp\lambda/(B\log B)$, let alone $\lambda/B$: the method's
hypotheses (mean $\gg1$, variance controlled by pattern autocorrelations
in the usual way) are satisfied by a $Y$ with no avoiding translate.
Entropy compression (random $U$, resample on hit) is the random-$Y$
(finite, §3) algorithm run backwards; for fixed adversarial $Y$ its
resampling tree has no reason to terminate at $X=0$ when a hitting digit
$Y$ exists for the family. **Second moment is a sufficiency tool, not a
necessity tool, here.**

### 2.3 AP + subcube patterns cap at $\beta=1$ [Proved]

Digit $Y_0$ hits all AP-$U$ cheaply but misses subcubes. Random
augmentation hits subcubes cheaply. Together they hit the *pattern union*
at digit density — so no argument using only APs and subcubes can force
$\varepsilon^*$ above the digit scale.

**Setup (explicit subsequence in $\mathcal R$).** Let $t\to\infty$,
$B+1=2^t$, $q$ prime, $B<q\le2B-1$ (Bertrand; $q>4$), $D=t^2$,
$C=[0,N)$ with $N=\lfloor q^D/2\rfloor$ (1-D; pool $[1,2N-3]\subseteq[0,q^D)$,
so $\sigma$ has $D$ base-$q$ digits), $\lambda=\log N=D\log q-\log2+o(1)$.
Then $B\to\infty$, $\lambda/B=t^2\log q/(2^t-1)\to0$, $B/N\to0$: in
$\mathcal R$. AP-$U$'s are $(B+1)$-APs in $C$; their Mids are
$(2B-1)$-APs in the pool, length $2B-1\ge q$.

$Y_0=\{\sigma\in[0,q^D):$ some base-$q$ digit (of $D$ digits) is $0\}$
hits every pool AP of length $\ge q$ (TOPLOG2 Lemma 2.1), hence every
AP-${\rm Mid}$. Density on pool $\le D/q$ (count $(q-1)^D$ avoiders in
$[0,q^D)$; pool $\subseteq[0,q^D)$ only lowers the density denominator
issue by factor $\le2$, constants immaterial — see remark below).
With $D=t^2$, $q\asymp2^{t+1}$: density $\asymp t^2/2^{t+1}$;
in $\lambda/\bigl(B\log B\bigr)$ units
$\lambda/(B\log B)\asymp D/B$ (since $\log q\asymp\log B$), so digit
density $\asymp\lambda/(B\log B)$ up to an absolute constant factor
($\log q/\log B\to1$, $q/B\to$ const in $[1,2]$).
(Remark: taking instead $C=[0,q^D)$ and $D{+}1$ digits would put
$\ge1/2$ of the $[0,2q^D)$ pool in $Y_0$ via the leading digit — the
$N\approx q^D/2$ choice is essential, as in TOPLOG2 §2.2.)

**Subcubes.** $U=\{x<N: x_i\in S_i\ \forall i\}$ digitwise ($D$ digits),
where the most significant digit is fixed $S_{D-1}=\{0\}$ (so
$x<q^{D-1}\le N$), $S_i=\{s_i,s_i+1\}$ for $t$ chosen coordinates
$i<D-1$, $S_i=\{a_i\}$ singleton otherwise, $a_i\in[0,q)$, and
$s_i+1\le(q-1)/2$ (no carries in pair sums; $q>4$). Then $|U|=2^t=B+1$,
pair-sum digits lie in $\{2s_i,2s_i+1,2s_i+2\}$ on varying coordinates
($3$ values, no carry since $2s_i+2\le q-1$) and are fixed elsewhere;
$|{\rm Mid}^*(U)|=3^t-2^t$ (subtract diagonal-only sums $2U$).
Count: choose the $t$ coordinates from $D-1$, fixed digits $q^{D-1-t}$,
varying pairs $\le(q/2)^t$:
$\log\#\le(D-t)\log q+t\log D+t\log(q/2)=O(\lambda)$ with leading
coefficient $\le1+o(1)$ times $\lambda$ (since $D\log q=\lambda$,
$t\log D+t\log q=o(\lambda)$ as $D=t^2$).
Random $Y_1$ Bernoulli($\delta$) on the pool misses a given subcube-Mid
with probability $(1-\delta)^{3^t-2^t}\le\exp(-\delta3^t/2)$ for large $t$.
Union bound: if $\delta\cdot3^t/2\ge2\log\#$, i.e.
$\delta\ge4\log\#/3^t$, then $Y_1$ hits all subcube-Mids whp.
$\delta_{\rm req}\asymp\lambda/3^t=\lambda/B^{\log_2 3}$.

**Conclusion.** $Y_0\cup Y_1$ hits every AP-$U$ and every subcube-$U$
(with prob $\to1$) at density
$$\frac{D}{q}+\delta_{\rm req}
=\Theta\!\Bigl(\frac{\lambda}{B\log B}\Bigr)
+\frac{\lambda}{B^{\log_2 3}}(4+o(1))
=\Theta\!\Bigl(\frac{\lambda}{B\log B}\Bigr)\ \text{(digit dominates)},$$
since $\delta_{\rm req}/(\text{digit})\asymp
\frac{\lambda/B^{1.585}}{\lambda/(B\log B)}=\frac{\log B}{B^{0.585}}\to0$.
Numerics (`exponents3.py` §B, $D=t^2$ subsequence):
$t=10$: $\delta_{\rm req}/\text{digit}=0.28$;
$t=20$: $8.9\times10^{-3}$; $t=40$: $5.2\times10^{-6}$.

Hence **any proof of (NEC) of the form "restrict to AP-$U$'s and
subcube-$U$'s" cannot give $\varepsilon^*$ above the digit scale**
($\beta=1$): at density $\asymp\lambda/(B\log B)$ there is a $Y$ hitting
both families. The same argument caps any family $\mathcal F_2$ with
$\log\#\mathcal F_2=O(\lambda)$ and $\min_{U\in\mathcal F_2}|{\rm Mid}(U)|
\ge B^{1+\alpha}$, $\alpha>0$, after digit augmentation
($\delta_{\rm req}=O(\lambda/B^{1+\alpha})=o(\text{digit})$).

*Remark.* Subcubes have $|{\rm Mid}|\approx B^{1.585}\gg2B$: as targets
they are *easier* to hit than APs. Their role against digit $Y_0$ is
qualitative (digit misses them entirely), cured by negligible random
density. They are not "worse than APs" for hitting-density purposes.

### 2.4 The half-cube obstruction is the whole problem [Proved]

Let $m=(q-1)/2$, $H=\{x<q^D:\text{all base-}q\text{ digits in }[1,m]\}$
(digit half-cube from TOPLOG2 §2.2). Every $U\subseteq H$ has all
pair-sum digits in $[2,2m]=[2,q-1]$ (no carries, digit sums $\le q-1$,
$\ge2$), so ${\rm Mid}(U)\cap Y_0=\varnothing$ for *every* $U\subseteq H$,
not just subcubes. $|H|=m^D$.

**Equivalence.** Hitting all $(B+1)$-$U\subseteq H$ from
${\rm Mid}(H)=\{\sigma:\text{digits in }[2,q-1]\}$ is, after shifting
digits by $1$ per coordinate, exactly $\mu$ on the box
$C_H=[0,m)^D\subset\mathbb Z^D$ with the same $B$:
$|C_H|=m^D$, $\lambda_H=D\log m=D\log q\,(1-\frac{\log2}{\log q}+o(1))
=\lambda(1-o(1))$ along $q\to\infty$, support $s_H=D$ if $m>1$.
$|{\rm Mid}(C_H)|=(2m-1)^D\asymp q^D=N$, i.e.
$|{\rm Mid}(H)|/|{\rm pool}(C)|\to1/2$ in 1-D pool units
(($q-2$)$^D/(2q^D)\to1/2$).

Consequences:
1. Digit+random augmentation for *arbitrary* $U$ must solve (NEC)/(FD)
   on $C_H$ at density $\delta$ (relative to ${\rm Mid}(C_H)$). Random
   $\delta$ works iff (FD) holds on $C_H$ at parameters
   $(\lambda_H,B)$ — circular, no gain: $\lambda_H/\lambda\to1$.
2. Recursive digit augmentation on $H$ (next digit level) needs
   $T$ with $(m-T)^D<B+1$ to kill $[T+1,m]^D$ avoiding sets, i.e.
   $T=m-B^{1/D}+o(1)=m-1-o(1)$ since $B^{1/D}=\exp((\log B)/D)\to1$
   when $D\gg\log B$ (e.g. $D=t^2$, $\log B\asymp t$). Digit density
   added $\approx DT/q\approx D/2\to\infty$ (saturates at $1$).
   Proved quantitatively in §2.4 by the count $(m-T)^D$; no iteration
   of digit levels beats $\lambda/B$ by this route.
3. In $C_H$ (high-dimensional box, sides $m\asymp B$, dimension
   $D\asymp\lambda/\log B$), AP-$U$'s are lines with direction
   $v\in\{-1,0,1\}^D$ (step components bounded by side/length
   $\approx1$ for length-$B$ lines). Hitting all such lines
   (Mid-lines of length $2B-1$ in pool $[0,2m]^D$) by the endpoint set
   $\{\sigma:\exists i,\sigma_i\in\{0,2m\}\}$ costs density
   $\approx2D/(2m)=D/m\asymp\lambda/(B\log B)$ (digit scale again;
   `exponents3.py` §E: endpoint/(λ/B) $=0.052,0.043,0.036,0.031$ at
   $\lambda=20,40,80,160$, $\to0$ like $1/\log B$). Axis lines alone
   force only $1/(2m)\asymp1/(2B)$. Whether line-hitting in $C_H$
   alone forces $\asymp D/m$ (blocking-set problem for
   $\{-1,0,1\}^D$-lines in $[2m]^D$) is the clean finite sub-problem
   **(BLK)** below; even if it does, arbitrary $U\subseteq C_H$
   (subsets of subcubes/GAPs) is strictly stronger.

**(BLK)** Minimum density of $Y\subseteq[0,L]^D$ meeting every
full line $\{a+tv:t=0,\dots,L\}$ with $0\ne v\in\{-1,0,1\}^D$,
$a_i\in\{0,L\}$ when $v_i\ne0$. Upper bound $2D/L$ (endpoints).
Lower bounds proved here: $1/L$ (one axis direction). Conjectured
$\asymp D/L$; the slice-induction gap is exactly additivity over
coordinates (§2.5 remark). (BLK) would give $\beta=1$ *for lines in
$C_H$*, matching digit — it does not decide arbitrary $U$.

### 2.5 AP threshold: conditional digit optimality (APH-log)

For AP-$U$ alone the threshold is *at most* digit scale
($Y_0$ hits all, §2.3): $\varepsilon^*_{\rm AP}\le(1+o(1))\lambda/(B\log B)$
up to constants from $q\asymp2B$. At least $c/B$ (§2.1). The matching
lower-bound statement is:

> **(APH-log)** $\exists c>0$: for $M$ large, $k=2B-1$ with
> $\log M\lesssim k\le\sqrt M$ (say), every $Y\subseteq[M]$ meeting
> every $k$-AP has density $\ge c(\log M)/(k\log k)$.

Evidence: (i) digit construction shows the $\log k$ denominator is
necessary for any $k$ (ratio argument TOPLOG2 §2.2); (ii) quoted
Brown–Freedman ($k=N^\varepsilon$: density $O_\varepsilon(1/k)$,
matching $(\log N)/(k\log k)\asymp1/(\varepsilon k)$) and Korsky
($k=\sqrt N$: $\Theta(1/k)$, matching) — flag: quoted forms, not
reproved; (iii) finite check this round (`apfree_test3.py`):
$r_5(125)\ge72$ (CP-SAT FEASIBLE maximisation, independently
brute-force verified: $0$ five-APs in the stored $72$-set), vs digit
$64$. So digit is **not** finite-optimal at $(125,5)$ (min hitting
density $\le53/125=0.424$ vs digit $0.488$; (APH-log) at this toy
point forces $c\le0.424/0.60\approx0.71$, no contradiction).
Asymptotic constant-factor optimality of digit remains open.

*Proof attempt (block induction) and exact gap.* $M=q^D$, $k=q$ prime.
Blocks by MSD: induction gives per-block complement $\ge c(D-1)/q$
in average. Cross-block APs (step $q^{D-1}$) give
$\bigcup_i\bar Z_i=$ all offsets, i.e. $\sum_i|\bar Z_i|\ge q^{D-1}$,
average complement $\ge1/q$. The two bounds do not add: the same
complement points serve both, and digit extremal has one block with
$\bar Z_0=$ all (non-uniformity is essential, §2.4). Fractional packing
over all scales caps at $1/q$ by Theorem 2.1. Closing the induction
needs a stability statement (near-extremal $Z_i$ are digit-like, hence
misaligned across blocks unless one block is emptied) — a Fourier/
density-increment input at $k\approx\lambda^3$, $M=e^\lambda$ that
quoted fixed-$k$ Szemerédi does not supply (TOPLOG2 §2.5). **(APH-log)
is named, not proved here.** Conditional on it,
$\varepsilon^*\ge\varepsilon^*_{\rm AP}\ge c\lambda/(B\log B)$ for
arbitrary $U$ (AP-$U$ are admissible $U$), i.e. $\beta\le1$ is sharp
for the AP sub-problem.

Thin boxes: if all sides $\ll B$ there is no AP-$U$; (APH-log) is
vacuous and (NEC) there needs the $C_H$-type analysis (§2.4). Turán
in thin boxes gives only $\mu_{\rm dens}\ge2^{-s}(1/B-1/|C|)$
($2^{-s}$ can be $\ll\lambda_C$). (NEC) uniformity over thin boxes is
an additional open layer beyond APs.

### 2.6 (NEC) verdict

$$\frac{c}{B}\ \le\ \varepsilon^*_{\rm arb}\ \le\
\begin{cases}C\lambda_C/B & \text{conditional on (FD) full (§3)},\\
\multicolumn{2}{l}{\text{no unconditional upper bound beyond digit for APs.}}\end{cases}$$
In $\beta$-units on $B=\lambda^3$: **$\beta\in[0,1]$ undetermined.**
Proved caps: first-moment/Second-moment methods $\Rightarrow\beta\ge1$
value $1/B$ only (no $\lambda$); AP+subcube patterns $\Rightarrow$
$\varepsilon^*$ cannot be forced above digit scale by those families
alone. The deciding object is (NEC) on digit half-cubes $C_H=[m]^D$
itself (§2.4) — self-similar, $\lambda_H\sim\lambda$. **(NEC) remains
open; the exact exponent of $\log$ is NOT determined here, and any
claimed determination must prove (APH-log) plus a $C_H$ integrality
step (for $\beta=0$) or an arbitrary-$U$ digit-scale construction
(for $\beta=1$), neither of which is supplied by averaging.**

## 3. (FD-INT): spectral numbers, container-union barrier, regime in G1$''$

### 3.1 Spectral recap with constants (TOPLOG2 §3.3)

For a container/GAP $P$, $n=|P|$, Bernoulli($\varepsilon$),
$\varepsilon=K\lambda_C/B$:
$\Pr[\alpha_P>B]\le2n\exp\!\bigl(-\tfrac1{72}\varepsilon B^2/(n+B)\bigr)$
(matrix Bernstein + Hoffman, quoted). With $n=FB$:
exponent $=\frac{K\lambda_C}{72(F+1)}$ (using $\varepsilon B=K\lambda_C$).
Container count (TOPLOG2 §3.2): $\log\#{\rm cont}_D\lesssim
r(D)\lambda_C+r(D)\log B+\log\#{\rm translates}$.
Union bound over containers at doubling $D$ needs
$$\frac{K\lambda_C}{72(F(D)+1)}\ \gtrsim\ r(D)\lambda_C
\quad\Longleftrightarrow\quad K\ \gtrsim\ 72\,(F(D)+1)\,r(D)\ =:\ K_{\rm req}(D),$$
up to the $\log B/\lambda_C\to0$ terms in $\mathcal R$ (for $B=\lambda^3$,
$\log B/\lambda=3(\log\lambda)/\lambda\to0$). This is the formula behind
the numbers below. Constants $72$ from $t=\varepsilon B/6$ in Bernstein
(not optimised); $r,F$ constants in quoted forms not extracted —
tables use $C=1$ illustrative shapes and are labelled as such.

### 3.2 Shape numbers [Numerical-illustrative]

`exponents3.py` §C (Green–Ruzsa $r=D^4\log(D+2)$,
$\log F=D^4\log^2(D+2)$ at $C_{\rm GR}=1$; Sanders shape
$r=(\log_2 2D)^3$, $\log F=r$ illustrative):

| $D$ | $r_{\rm GR}$ | $\log_{10}K_{\rm req}^{\rm GR}$ | $r_{\rm Sand}$ | $\log_{10}K_{\rm req}^{\rm Sand}$ | $K_{\rm req}^{\rm interval}$ ($r=1,F=D/2$) |
|---|---|---|---|---|---|
| 2 | 22 | 16.6 | 8.0 | 6.2 | 144 |
| 3 | 130 | 95 | 17.3 | 10.6 | 180 |
| 4 | 459 | 361 | 27 | 15.0 | 216 |
| 6 | 2695 | 2439 | 46 | 23.5 | 288 |
| 8 | 9431 | 9437 | 64 | $\gtrsim$ (logF=64) | 360 |

Reading: even at $D=2$, $K_{\rm req}$ is $10^{6}$ (Sanders-illustrative)
to $10^{16}$ (GR $C=1$); actual GR constant $C>1$ worsens GR rows
exponentially in $C$. For intervals the requirement is only
$K\gtrsim72(f+1)$ with $f=D/2$: spectral closes interval containers
iff $f\lesssim K/72$, i.e. $D\lesssim K/36$. **$D_0(K)$ (largest $D$
with $K_{\rm req}(D)\le K$):** illustrative Sanders: $K=10^3$: none
($D=2$ needs $10^{6.2}$); $K=10^6$: none ($D=2$ borderline $>10^6$);
$K=10^9$: $D_0=2$. Interval: $f_{\max}=K/72-1$ ($K=10^3\Rightarrow f\approx13$).

These are shape computations, not theorems about the true $r(D),F(D)$
constants; the qualitative conclusion ($K_{\rm req}(D)\to\infty$
super-polynomially/exponentially in $D$ in every quoted shape) is
shape-independent: $F(D)\to\infty$ as $D\to\infty$ in GR and in
Sanders/Raghavan forms ($F=\exp(\log^{O(1)}D)$).

### 3.3 Which $D$ arise in G1$''$? [Proved arithmetic]

Application parameters: $B=A=C_A\lambda^3$ (take $C_A=1$ illustrative),
$\lambda=\log(2N)$, intermediate/global/column central boxes $C(T)$ with
$\log|C(T)|\le\lambda$. Strata are by
$D(U)=|{\rm Mid}(U)|/(B+1)$, $U\subseteq C(T)$, $|U|=B+1$.
$D_{\min}(C,B)=\min_U D(U)$ by geometry:

| geometry of $C(T)$ | $D_{\min}$ at $B=\lambda^3$ | intermediate range |
|---|---|---|
| long line present (side $\gg B$): $s=2$ shapes with a long side, global tile | $2-1/B$ (APs/intervals) | $D_0(K)<D<B/K$ contains interval strata $D=2f$, $f\approx(K/72, B/2K)$: nonempty for $B\gg K^2$ ✓ |
| binary box $[2]^s$, $2^s\gg B$ | $B^{\log_2(3/2)}=B^{0.585}$ (subcube $t=\log_2B$) | $B^{0.585}\ll B/K$: nonempty ✓ |
| $[4]^s$ box | $B^{\log_4(7/4)}=B^{0.403}$ (sub-box $4^t$) | nonempty ✓ |
| generic $U$ in any geometry | $D\approx B/2$ | handled by generic union bound ($D\ge B/K$) |

So (FD-INT) is not vacuous in any G1$''$ geometry: bounded-$D$ strata
($D\le D_0(K)=O_K(1)$ by §3.2) miss interval strata with
$f\gg K/72$ in long-line shapes and miss *everything* in thin boxes
(where even $D_{\min}\to\infty$). Note $B/K$ threshold: generic union
bound needs $KD\lambda_C\ge B\lambda_C$, i.e. $D\ge B/K$ — with
$B=\lambda^3$ this is $\gg D_{\min}$ in thin cases, so the gap
$D_0<D<B/K$ has logarithmic width $\log(B/K)-\log D_0\to\infty$.

### 3.4 Container-union barrier beyond bounded $D$ [Proved]

**Lemma 3.1.** If $P$ contains a $(B+1)$-AP $U_0$ then
$\Pr[\alpha_P>B]\ge(1-\varepsilon)^{2B-1}=\exp(-2K\lambda_C(1+o(1)))$.
Hence per-container exponent $\gamma(D)K\lambda_C$ in
$\Pr[\alpha_P>B]\le|C|^{-\gamma K}$ must satisfy $\gamma\le2+o(1)$
for AP-containing containers, and container-union needs
$\gamma K>r(D)$, i.e. $K>r(D)/2$, for those containers.

*Proof.* SECT event $\{{\rm Mid}(U_0)\cap Y_P=\varnothing\}$ has
probability $(1-\varepsilon)^{|{\rm Mid}(U_0)|}$,
$|{\rm Mid}(U_0)|=2B-1$. ∎

For $D$ with $r(D)>2K$ (Sanders shape: $r(D)=(\log_2 2D)^3>2K$ once
$\log_2 D\gtrsim K^{1/3}$; such $D<B/K$ exist since $B=\lambda^3\to\infty$
with $K$ fixed), union over $\exp(r(D)\lambda_C)$ containers times
per-container $\ge\exp(-2K\lambda_C)$ is $\gg1$: **the container-union
method cannot close (FD-INT)**, independently of per-GAP improvements
that only bound $\Pr[\alpha_P>B]$ for each $P$ separately with a rate
$\le2K\lambda_C$. (This does not refute (FD): AP-containing containers'
failure events are implied by AP events, counted once in the AP stratum
($\log\#_{\rm AP}=O(\lambda_C)$). The proof must stratify containers by
internal content, not just by $D$.)

### 3.5 What would close it: (FD-INT$'$) and the interval prototype

Stratify containers by internal minimum doubling
$D_P=\min_{U\subseteq P,|U|=B+1}|{\rm Mid}(U)|/(B+1)$.
Containers with $D_P\le D_0$ are handled in the bounded stratum
(replace $P$ by its Freiman container at level $D_P$; events via
low-$D$ $U$ are counted there). For $D_P>D_0$ one needs:

> **(FD-INT$'$)** $\Pr[\exists U\subseteq P,|U|=B+1,
> {\rm Mid}(U)\cap Y=\varnothing]\le\exp(-\gamma(D_P)K\lambda_C)$
> uniformly over GAPs $P$ (in boxes in $\mathcal R$), with
> $\gamma(d)\to\infty$ as $d\to\infty$ fast enough that
> $\gamma(D_P)K$ exceeds the container-count coefficient for
> containers of internal level $D_P$ at every scale
> (sufficient: count coefficient $O(r(D_P))$ with Sanders shape and
> $\gamma(d)K\gg(\log d)^3$; e.g. $\gamma(d)\ge d^\alpha$ any $\alpha>0$).

Spectral (FD-spec) gives $\gamma(d)=1/(72(F(d)+1))$, *decreasing* in
$d$ — wrong direction, because Hoffman loses the factor $|P|/B\approx F$.
Heuristic for $\gamma(d)\ge d^\alpha$: in an expanding GAP ($D_P$
large), the cheapest failure mode is a specific minimising $U$ with
$|{\rm Mid}|\approx D_PB$, probability $\exp(-K\lambda_CD_P)$; but
upper-bounding the union over all $U\subseteq P$ by strata $D\ge D_P$
hits the same first-moment wall as §2 (count $\exp(B\log F(D))$ vs
prob $\exp(-K\lambda_CD)$). (FD-INT$'$) is a genuine large-deviation
statement for sum graphs on GAPs, uniform in shape — not in the quoted
literature in this form (flagged, as in TOPLOG2 §4.5 of round 5).
*Interval prototype:* $P=[fB]$ ($D_P\approx2$, $r=1$): need
$\Pr[\alpha_P>B]\le\exp(-cK\lambda_C)$ uniform in $f\le B/K$ with
$cK>1$ (container count $\approx|C|$). Lower bound $\exp(-2K\lambda_C)$
(Lemma 3.1) shows $c\le2$. First moment over $U\subseteq P$ is
$\exp(\Omega(B))$ (TOPLOG2 §3.1); distinct-${\rm Mid}$ counting
($\#\{$distinct ${\rm Mid}(U)\}$ for $U\subseteq[fB]$) is the missing
combinatorial input — generic $U$ have ${\rm Mid}(U)\approx$ full pool
interval (few distinct sets), AP $U$ have interval Mids ($O(fB)$ sets),
but a uniform distinct-Mid count $\exp(O(\lambda_C+f\log B))$ with
$f$-independent $\lambda_C$-coefficient is not proved here.

**Sufficiency verdict:** TOP-log-S($\mathcal R$) open at (FD-INT$'$);
bounded-$D$ strata proved modulo quoted (TOPLOG2 Cor. 3.2) with
$K_{\rm req}$ as in §3.2; container-union beyond bounded $D$ disproved
as a method (§3.4); per-GAP spectral disproved as a method for
$f\gg K\lambda/\log n$ (interval threshold §3.2).

## 4. G1$''$: the TOP-log route is dead in min-hit form [Proved]

### 4.1 What would suffice

G1$''$ setup (TOPLOG2 §5, TOP §4.4): $A=C_A\lambda^3$,
$d=\lfloor2.16\log A\rfloor$, $2^d\asymp A^{1.497}$, base density
$q_0\approx2^{-d}/3$, columns/global funded, intermediate shapes
$2\le s\le d-1$ see min-hit $q_0$. The (S$\delta$) form needed is:

> **(S$\delta$)** $\exists\varphi(C,B)$: for all boxes $C$ in
> $\mathcal R$ and all profiles $\delta$ on ${\rm Mid}^*(C)$ with
> $\min_{|U|=B+1}\frac1{|{\rm Mid}(U)|}\sum_{\sigma\in{\rm Mid}(U)}
> \delta_\sigma\ge\varphi(C,B)$, random $Y\sim\delta$ has
> $\alpha_C\le B$ whp (as $\lambda_C\to\infty$ along the family).

Via central-box reduction ($\alpha_T\le\alpha_{C(T)}+2s$), $\alpha\le A$
for intermediate shapes needs $\varphi(C(T),A)\le q_0(1+o(1))$ for
*every* intermediate $C(T)$, including $s=2$. In $\psi/B$ notation
($\varphi=\psi/A$): need $\psi\le Aq_0\asymp\tfrac13A^{-0.497}\to0$.

### 4.2 Dead-end theorem [Proved]

**Theorem 4.1.** No $\varphi$ satisfying (S$\delta$) for all boxes in
$\mathcal R$ can have $\varphi(C,A)\le q_0$ on $s=2$ central boxes with
$|C|\gg A$. In fact $\varphi(C,A)\ge\mu_{\rm dens}(C,A)\ge
\frac14\bigl(\frac1A-\frac1{|C|}\bigr)$ for every $s=2$ box $C$.
Consequently (S$\delta$) gives at best $\alpha\lesssim c/q_0\asymp
A^{1.497}$ on intermediate shapes — never $\alpha\le A$ — regardless of
(FD)/(FD-INT) truth.

*Proof.* (i) *Necessity of $\varphi\ge\mu_{\rm dens}$:* if
$\varphi(C,A)<\mu_{\rm dens}(C,A)$, take uniform profile
$\delta\equiv\varphi'$ with $\varphi<\varphi'<\mu_{\rm dens}$
(if $\varphi=\mu_{\rm dens}$-scale, perturb). Min-hit $=\varphi'\ge\varphi$,
so (S$\delta$) asserts $\alpha_C\le A$ whp for $Y\sim\delta$.
But every $Y$ with $|Y|<\mu_{\rm count}(C,A)$ has $\alpha_C>A$ by
definition of $\mu$, and $\mathbb E|Y|=\varphi'|{\rm Mid}^*|
<\mu_{\rm count}$ with ratio $\varphi'/\mu_{\rm dens}<1$ fixed;
Binomial Chernoff concentration ($\mathbb E|Y|\asymp|C|/A\to\infty$ in
$\mathcal R$ families with $|C|/A\to\infty$) gives
$|Y|<\mu_{\rm count}$ whp, so $\alpha_C>A$ whp. Contradiction.
Hence $\varphi\ge\mu_{\rm dens}$
(up to $1\pm o(1)$ granularity).

(ii) *Turán on $s=2$:* $\mu_{\rm count}\ge|C|/A-1$ (TOPLOG2 §2.1
reproved: $\alpha\ge n/(\bar d+1)$, $r^{\rm un}(\sigma)\le n/2$), so
$\mu_{\rm dens}\ge\frac{|C|}{|{\rm Mid}^*|}\bigl(\frac1A-\frac1{|C|}\bigr)$.
For $s=2$: $|{\rm Mid}^*|=(2m_1-1)(2m_2-1)-4\le4m_1m_2=4|C|$, ratio $\ge1/4$,
for *all* side lengths (including $m_i=2$: ratio $=4/5$). Hence
$\mu_{\rm dens}\ge\frac14(1/A-1/|C|)$.

(iii) *Comparison:* $q_0=\frac13 2^{-d}$, $d=\lfloor2.16\log A\rfloor$,
$2^d=A^{1.497+o(1)}$, so $q_0\big/\bigl(\frac1{4A}\bigr)
=\frac43 A2^{-d}\asymp A^{-0.497}\to0$. For large $A$ (with $|C|\gg A$,
true for intermediate tiles carrying the $\alpha_T\le A$ obligation),
$q_0<\frac14(1/A-1/|C|)\le\varphi(C,A)$. The $s=2$ intermediate shape
occurs (dyadic tile with two active sides $\ge4$ and central box
$|C|\gg A$ exists in the G1$''$ GAP$_d$ at all large $\lambda$; e.g.
sides $(2M,2M,1,\dots)$ with $M^2\asymp e^{\lambda}/4$). Min-hit on it
is $q_0+o(q_0)$ (TOP §4.4 quoted), below $\varphi$. Inversion:
$\varphi(C,B')\le q_0$ with $\varphi\ge\mu_{\rm dens}\ge1/(4B')$ forces
$B'\ge1/(4q_0)\asymp A^{1.497}$. ∎

Numerics (`exponents3.py` §D): $q_0/(1/4A)=0.081,0.020,0.010,0.0025$ at
$\lambda=10,20,40,80$ ($A=\lambda^3$); $(1/q_0)/A=49,197,393,1573$ —
the $A^{1.497}$ gap is already $10^2$–$10^3$ at toy asymptotics.

### 4.3 Scope (what Theorem 4.1 does not kill)

Theorem 4.1 kills sufficiency statements whose hypothesis is a
*universal min-hit threshold* $\varphi(C,B)$ (uniform over profiles),
including TOP-log-S in density form (uniform $\delta$) and (S$\delta$).
It does **not** kill:
- the G1$''$ candidate itself with its *specific non-uniform* profile
  (average density over ${\rm Mid}(C(T))$ receives coverage overlaps
  $\gg q_0$; min-hit $q_0$ is attained only on corner/Cantor $U$);
  refuting/proving that needs average-density control on corner
  sub-boxes — (NEC-corner) of TOPLOG2 §5, still open (Turán on Cantor
  sets fails by $|D'|/|{\rm Mid}(D')|\to0$; on corner boxes the
  relevant average is allocation-specific);
- a sufficiency statement with profile-sensitive hypothesis
  (e.g. min-hit at every sub-box scale simultaneously) — but any such
  statement restricted to uniform profiles reduces to (S$\delta$)
  and inherits Theorem 4.1's bound on uniform boxes; to give
  $\alpha\le A$ on $s=2$ shapes it must use non-uniformity essentially,
  i.e. it is no longer a TOP-log statement.

**Net:** repaired TOP-log (either direction, in $\mathcal R$) cannot
deliver G1$''$ $\alpha\le A$. (FD-INT) may still be interesting for
TOP-log-S itself (§3), but its G1$''$ application is closed.

## 5. Exact small cases

Method: copied R6 scripts (`exact_mu2.py` direct CP-SAT,
`exact_mu_highs2.py`, `lp_bound.py`, greedy deletion) plus new
`cg_decision3.py` (decision CG) and `cg_fullinit3.py` (strong-init CG:
all interval subsets of length $\le L_0$ + APs as initial master,
CP-SAT dual bound tracked — valid lower bound for $\mu$ at any time
since restricted master $\le\mu$). Every feasible $Y$ re-verified by
independent exact-$\alpha$ CP-SAT. LP note: uniform fractional
$y\equiv1/7$ ($B=4$) caps LP at $|{\rm pool}|/7=17.86$ for $(64,4)$
(R6 LP $17.77$ is near-optimal *fractionally*; integer bounds need
CP-SAT cuts, as $(32,4)$ dual $18\gg61/7$ shows). Reflection
$\sigma\mapsto2(N-1)-\sigma$ is the only symmetry of the interval
problem (no translation invariance in $\mathbb Z$); it is not used for
bounds (would restrict optima), only noted.

| $N$ | $B$ | $\mu_{\rm count}$ | status (this round + R6) |
|---|---|---|---|
| 16 | 2,3,4 | 14, 12, 8 | OPTIMAL direct (R6) |
| 32 | 2 | 30 | OPTIMAL direct (R6) |
| 32 | 3 | 29 | OPTIMAL direct (R6, 287 s) |
| 32 | 4 | $\in[18,21]$ | bracket: CP-SAT dual 18 (R6 direct 900 s; reproduced as strong-init CG master optimum 18 in 5 s at $L_0=12$, `cg_fullinit3.py` — but its size-18 $Y$'s have $\alpha=6$–$8$, CG tails; 300 s run, 10 iterations, no convergence), incumbent 21 verified $\alpha=4$ |
| 64 | 2 | 62 | OPTIMAL direct (R6) |
| 64 | 3 | $\in[47,61]$ | bracket (R6 direct dual 47, incumbent 61 verified) — unchanged |
| 64 | 4 | $\in[33,50]$ | **improved lower bound**: strong-init CG ($L_0=15$, 52,152 constraints, 900 s, 5 iterations): CP-SAT dual bound $33.0$ at iteration 2 ($32$ at it.5; max valid), master feasible $\|Y\|=44$ with $\alpha=8$–$10$ (not full-feasible); incumbent $50$ verified $\alpha=4$ (R6 greedy, all-even set). Previous LP lb was $18$ ($17.77$) |

Decision-CG (`cg_decision3.py`, test $(32,4,k{=}21)$, 120 s): master
feasibility is fast ($\le0.3$ s/iteration) but separation tailing is
severe ($\alpha$ stuck at $6$–$8$ over 283 iterations, $\alpha\le4$
never reached despite feasibility at $k=21$ being known via incumbent):
plain CG (few constraints/iteration) is not competitive here; strong
initial constraints (interval subsets) are essential and still tail
(master optimum plateau at 18 for $(32,4)$). Recorded as method
evidence, not as bounds beyond the dual/incumbent already listed.

Reading: as in R6, no case is in $\mathcal R$; brackets are labelled
and incumbents $\alpha$-verified. $(64,4)\in[33,50]$ is the improved
bracket (densities $\in[0.264,0.400]$); $(32,4)$ and $(64,3)$ brackets
unchanged.

Dual-bound validity note for $(64,4)$: at each CG iteration the master
has *fewer* constraints than the full problem, so
${\rm dual}\le{\rm master\ opt}\le\mu$; CP-SAT `BestObjectiveBound`
$33.0$ is therefore a valid lower bound for $\mu(64,4)$ (integer
$\mu\ge33$), far above the LP cap $125/7$ — the improvement comes from
integer cuts over the $52$k interval-subset constraints, not from LP.
Master integrality gap remains wide ($44$ restricted-feasible vs
$\alpha=8$–$10$ full; $50$ full-feasible): closing needs many more CG
iterations (tailing §5) or a full direct model ($7{,}624{,}512$
5-subset constraints — not attempted, model size prohibitive).

## 6. Exact remaining gaps

- **(NEC) ≡ $\beta$ determination (§2.6).** Proved: $1/B$ first-moment
  cap (any distribution), second-moment wrong-direction barrier,
  AP+subcube pattern cap at digit scale, half-cube self-similarity.
  Open: (APH-log) lower bound (induction gap §2.5), (NEC) on
  $[m]^D$ half-cubes / thin boxes, (BLK) line-blocking density.
  $\beta=0$ ⇔ (NEC) full log; $\beta=1$ ⇔ digit-scale construction
  for arbitrary $U$ (would refute TOP-log-N). Neither proved.
- **(FD-INT) ≡ (FD-INT$'$) (§3.5).** Proved modulo quoted: bounded-$D$
  strata with $K_{\rm req}(D)$ (§3.2). Proved dead methods: naive union
  over $U$ (TOPLOG2 §3.1), spectral for $f\gg K/72$ intervals,
  container-union for $r(D)>2K$ AP-containers (§3.4). Needed:
  per-GAP large deviation with rate growing in internal $D_P$,
  uniform over GAP shapes (interval prototype stated §3.5).
- **G1$''$ via TOP-log: closed (§4, min-hit form).** Remaining G1$''$
  question is the candidate itself via (NEC-corner)/profile-sensitive
  analysis — outside TOP-log scope. REACH unchanged.

**Bottom line.** (NEC): averaging/second-moment/pattern routes are
proved capped (at $1/B$, resp. digit scale $\lambda/(B\log B)$);
arbitrary-$U$ threshold exponent $\beta\in[0,1]$ remains open at the
half-cube self-similar obstruction. (FD-INT): spectral/container
numbers computed, container-union method proved dead beyond bounded
$D$, needed (FD-INT$'$) stated. G1$''$ α≤A via TOP-log-S/(Sδ) is
proved impossible (Turán on $s=2$ vs $q_0$) regardless of (FD-INT).
Exact $(64,4)$: see §5 update.

## 7. Evidence, reproduction, limitations

- **Scripts (this folder):** copied from round6-toplog2:
  `exact_mu2.py`, `exact_mu_highs2.py`, `lp_bound.py`,
  `greedy_delete.py`, `greedy_multi.py`, `greedy_cases.py`,
  `summarize2.py`, `exponents2.py` (provenance: R6 scripts, unmodified
  except path-relative results). New: `exponents3.py` (§§A–F:
  NEC scales, subcube augmentation numbers, container $K_{\rm req}$,
  $D_0(K)$, G1$''$ dead-end numbers, half-cube parameters, finite
  digit check), `cg_decision3.py`, `cg_fullinit3.py`,
  `apfree_test3.py` (max AP-free in $[125]$, $k=5$).
  Results: `results/exponents3.json`, `results/cg_decision3.json`,
  `results/cg_fullinit3.json`, `results/apfree_test3.json`, plus copied R6 `exact_mu2.json` etc.
  (labelled by method/seconds inside). Records:
  `records/...-01.md` (exact), `-02.md` (analytic).
- **Reproduce** (workdir = this folder; Python 3.11.9, OR-Tools
  9.15.6755 CP-SAT 8 workers, SciPy/HiGHS): `python scripts\exponents3.py`
  (seconds); `python scripts\cg_fullinit3.py 32 4 300 12 120`;
  $(64,4)$ long run per record -01.
- **Limitations:** Freiman/Sanders/Raghavan/Bernstein/Hoffman forms
  quoted as in TOPLOG2 (constants not re-derived; §3.2 shapes
  illustrative $C=1$); (APH-log)/(BLK)/(FD-INT$'$) are named open
  lemmas, not theorems; subcube augmentation (§2.3) is a union-bound
  (random $Y_1$) existence argument whp, not deterministic;
  Theorem 4.1 scope is min-hit/universal-profile sufficiency (§4.3);
  exact $(64,4)$ may remain a bracket (labelled).
- **Suggested INDEX rows** (index not modified — scope is this folder):
  `2026-12-15-round7-toplog3-01 | round7-toplog3 | (NEC) arbitrary-U + (FD-INT) + G1'' dead-end | (NEC): first-moment/second-moment barriers proved, AP+subcube cap at digit scale proved, half-cube self-similarity proved, beta in [0,1] open (APH-log named); (FD-INT): K_req(D) computed, container-union dead beyond bounded D proved, (FD-INT') named; G1'' TOP-log route dead in min-hit form (Turán s=2 vs q0, proved); exact mu (64,4) long CG | TOPLOG3.md | (APH-log)/(BLK) line-blocking; (FD-INT') per-GAP rate in D_P; (NEC-corner) for G1'' candidate itself`;
  `...-02 | round7-toplog3 numerics | exponents3 + cg decision/fullinit | exponents3.json, cg_decision3.json, cg_fullinit3.json`.
