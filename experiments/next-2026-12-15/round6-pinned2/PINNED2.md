# Round 6 Track R6-B — M′′_{d≥k}: transfer + resummation for the collective pivot

Date: 2026-12-15. Folder: `experiments/next-2026-12-15/round6-pinned2/`.
Script: `scripts/refute.py`; log `results/run_log.txt` (exit 0).

**Status labels.** [Lean-checked] = read verbatim in canonical tree
`erdos-787-progress/proofs/analytic/Erdos787Analytic/` (no build).
[Paper proof] = complete argument here. [Numerical] = `results/run_log.txt`.
[Conditional] = under a named missing statement. No Lean built/modified;
frozen releases untouched; only this folder written.

**Sources read.** Canonical `AGENTS.md`; `round5-pinned/PINNED.md` in full
(M′′ refuted for $d<k$ by quotient $X_i=[d]\times T$, $F=\mathbf1_{x_1\ne y_1}$,
$B=1$, $p=6k$; M′′_{d≥k} open, pointwise proof for $B\le1$ via
$H(w)\ge1-|A|/d$; $\sum\mathrm{Var}\le Cm/d^2$ false; Gram-diagonal corrected
conjecture $C(1/d^2+1/k)$; downstream M′′_{d≥k} ⇒ $E$ infimum $11$);
`round4-pivot-lemmaM/PIVOT-LEMMA-M.md` in full (Lemma M refuted, spike
$\Lambda=(k^2/2d)$ sharp, product lemma, erratum $EF^{2k}\ge E_xr^{2k}$);
`round3-pivot/PIVOT.md` in full (`weighted_pivot` structure, tolerance
$(\star)$ $\Lambda<2Lk^2$, `mmin` unchanged); frozen Lean
`Sub435Gram435.lean` `term` (168–170), `one_pivot` (172–218), `tilt`
(250–322), `weighted_pivot` (326–360) — exact tilt/density definitions in §1.

---

## 0. Verdict

**M′′_{d≥k}, as a universal statement over all $d\ge k$ (all finite nonempty
$X_i$, all per-edge kernels $F_{ij}$ passing Row$_d$/C2$_d$/G2k), is
REFUTED. The refuting instance is at $d=k$ (e.g. $k=d=4$), and a parametric
family refutes every $k\le d\le D_k$ with $D_k/k\to\alpha^*
=2/(2-\ln2)=1.53039\ldots$**

1. **Column-cover counterexample [Paper proof, §2].**
   $k\ge4$, $d=k$, $m=k-1$: $X_j=\{$singleton$\}$ for $j<k-1$,
   $X_{k-1}=[m]$, internal edges $F\equiv1$, cross edges
   $F_{j,k-1}(x,y)=\varphi_j(y)$ with $\varphi_j=0$ on block $S_j=\{j\}$,
   $=v$ else, $v=(1-1/d)/(1-1/m)=(k-1)^2/(k(k-2))=1+1/(k(k-2))$.
   Row$_d$ holds with equality, C2$_d$ and G2k hold exactly
   ($E\varphi^2\le1$, $E\varphi^{2k}\le e^{2/3}<2$), $B=2$, $p=18k$.
   $Z_{[k-1]}=1$, $Z_{[k]}=E_y\prod_j\varphi_j(y)=0$ (blocks partition $Y$):
   ratio $=0<e^{-C(k-1)}$ for every $C$. Minimal case $k=d=4$:
   $v=9/8$, $E\varphi^2=27/32$, $E\varphi^8=(2/3)(9/8)^8=1.7105\ldots\le2$
   [exact enumeration, `run_log.txt` §S1].
   This is R5's N2 "concentrate-then-kill" partition family at Row$_d$
   *equality* rather than mean $1$: the slack factor $(1-1/d)^{2k}\approx e^{-2}$
   at $d=k$ is exactly what R5 §5.3's mean-$1$ search missed (cf. their §3.1(c)
   quotient lesson, now applied to partition kernels).

2. **Sharp threshold for cover-type refutations [Paper proof §3, Numerical].**
   Column-cover (and homogeneous scaled-quotient, §2.3) passes tests iff
   $d\le D_k=\min(d_G(k),d_C(k))$ with $d_G/k\to\alpha^*$,
   $d_C/k\to2+\ln2=2.693\ldots$; G2k binds. $D_k/k$: $1.000\,(k{=}4)$,
   $1.250\,(8)$, $1.375\,(16)$, $1.469\,(32)$, $1.520\,(256)$ [Numerical §S2].
   Turán/greedy heuristics (§3.3) suggest $\alpha^*$ is the exact threshold
   for $0/v$ template obstructions; the refined statement
   M′′_{d≥αk} ($\alpha>\alpha^*$) is **open** — transfer for general
   (non-template) kernels is still blocked (§4), and no sufficiency proof
   is claimed here.

3. **Transfer $\|d_i\|_2\le C$ is false already at $d=k$ [Paper proof §4].**
   Truncating the counterexample one step earlier ($m'=k-2$ cross edges):
   $\|d_{k-1}^{(A')}\|_2^2=k-1\to\infty$, while every grid-controlled moment
   ($E\varphi^2$, $E\varphi^{2k}$, $U_{2,2m}$, $\sigma_1(F-1)$) stays $O(1)$.
   Hypercontractivity cannot repair this: the extremal density is a
   *degree-1* (single-coordinate) indicator on $[k-1]$, for which
   Bonami–Beckner fails on general alphabets (§4.3). The corrected
   Gram-diagonal conjecture $C(1/d^2+1/k)$ is also **false** for
   heterogeneous per-edge kernels (𝔅/0 edges $\times$ partition edge,
   §4.4) — R5 tested only homogeneous families.

4. **Resummation [Paper proof §5].** On the counterexample
   $\sum\mathrm{Var}(\varphi_j)=(k-1)^3/[k^2(k-2)]\approx1$ satisfies the
   proposed $\sum\mathrm{Var}\le Cm/d+C'm/k$, yet ratio $=0$: marginal-variance
   resummation is insufficient in principle. The binding quantity is
   coverage $\sum_j q_j=1$ ($q_j=P(\varphi_j<1/2)=1/(k-1)$), whose
   inclusion–exclusion resummation involves *all* ANOVA orders (§5.2).
   Downstream exponent bookkeeping is slack (§5.3): any of
   $\exp(-Cm)$, $\exp(-Cm^2/d)$, $\exp(-C(m/d+m/k+1))$ per insertion would
   suffice for $(\star)$; none is available for $\alpha>\alpha^*$ either.

5. **Downstream corrected [Paper proof §6].** Literal M′′_{d≥k} ⇒ $E=11$
   infimum is vacuous/false-premise ($a=1$ excluded). Necessary condition
   for the literal route: $a\ge\alpha^*\approx1.53$ asymptotically.
   Conditional on the *refined* M′′_{d≥αk} ($\alpha>\alpha^*$, $C\le4L$):
   $E=2a+9$, infimum $2\alpha^*+9\approx12.06$, `mmin` unchanged.
   **Unconditional: $E=13$ (frozen $a=2$).**

---

## 1. Exact restatement [Lean-checked definitions]

Vertices $[k]=\{0,\dots,k-1\}$, finite nonempty $X_i$, uniform product
$\mu=\bigotimes\mathrm{unif}_{X_i}$. Edge kernels $F_{ij}:X_i\times X_j\to[0,B]$,
$i<j$ (per-edge heterogeneous; no symmetry/homogeneity assumed — this is
essential in §2 and §4.4). Tests at general $d\ge1$, even $p\ge2$,
$((4B)^k)^3\le2^p$ (PIVOT §2; frozen case $d=9216k^2$):
```
Row_d : ∀x, E_y F_ij(x,y) ≥ 1-1/d
C2_d  : U_{2,d(p+1)}(F_ij) ≤ 2^{p+1}
G2k   : U_{2k,kp}(F_ij) ≤ 2^{kp}
```
$U_{r,s}(K)=E_{x^r}[(E_y\prod_aK(x_a,y))^s]=E_{x^r,y^s}\prod_{a,b}K(x_a,y_b)$
(`GraphCount`, via PIVOT-LEMMA-M §1.1).

Frozen tilt structure [Lean-checked, `Sub435Gram435.lean`]: `term`
(168–170) $=E_y[J(x,y)\prod_iK_i(z_i,y)]$; `one_pivot` (172–218) bounds its
mixed moment by $(CG^m)^{kp}$ from $U_{2,p}(J)\le C^{2p}$ and
$U_{2k,kp}(K_i)\le G^{2k\cdot kp}$; `tilt` (250–322) assumes weights
$0\le q_0\le A$, $0\le q_1\le B$, $E[q_0E_xq_1]=1$ (i.e. the split density
$q_0(z)q_1(x,z)$ has uniform mean $1$) and cost $B^kR^{k-1}A\le2^{kp}$, and
concludes $|E[q_0E_x(q_1T)]|\le2H$ from $E_z[(E_xT^p)^k]\le H^{kp}$;
`weighted_pivot` (326–360) combines `gram_k` ($C=1/(8k)$ at $d=9216k^2$),
`one_pivot`, and tilt cost $L^{3k}\le2^{kp}$, $L=(4B)^k$, to bound each
telescoping term by $Z_A/(2k)$ in absolute value at the frozen $d$ only.
In `pivot_term_abs_le438` (`Sub441`, via R5 §1) with pivot $\ell\in A$:
$q_0(z)=$`pairProd438`$(A\setminus\ell,z)/M$,
$q_1=$`incProd438`$(A,\ell)$, $M=Z_A$. I.e. with
`pairProd438 Fij I w = ∏_{i<j∈I}Fij i j (w i)(w j)`,
`Zval438 Fij I = E_w pairProd438` (write $Z_I,P_I$), the tilted measure is
$d\mu_A/d\mu=q_A:=P_A/Z_A$ on $\prod_{i\in A}X_i$ ($Z_A>0$).
Marginal density $d_i^{(A)}(x)=E_\mu[q_A\mid W_i=x]$ ($E_xd_i=1$).

**Lemma M′′_{d≥k} (PINNED §2 verbatim substance, restricted regime).**
*There is an absolute $C$ such that for all $k$, all $d\ge k$, all systems
passing Row$_d$/C2$_d$/G2k at $(k,d,p,B)$, all $A$ and $j_0=\max$ outside $A$*
($j_0>\max A$; in particular every chain step $A=[m]\to[m+1]$, $m<k$),
$$Z_{A\cup\{j_0\}}/Z_A=E_{\mu_A}H_{A,j_0}\ge\exp(-C|A|),
\qquad\text{whenever }Z_A>0,$$
*where $H_{A,j_0}(w_A)=E_y\prod_{i\in A}F_{ij_0}(w_i,y)$, $y\sim\mathrm{unif}_{X_{j_0}}$.*
Equivalently ($\Lambda$-form, PINNED §2): M′′$_{\rm all}\Rightarrow
Z_I\ge\exp(-C|I|(|I|-1)/2)$ for all $I$; M′′$_{\rm sharp}$ is the stronger
per-step $\exp(-C(2m+1)/d)$ (PIVOT′ $\Lambda=O(k^2/d)$).
If $Z_A=0$, $\mu_A$ is undefined and M′′/PIVOT′ already fail at $A$;
if $Z_A>0=Z_{A\cup j_0}$ the ratio is $0$.

Erratum carried forward (R4 §1.3, R5 §1): $EF^{2k}\ne U_{1,2k}=E_xr(x)^{2k}\le EF^{2k}$.
Correct grid-monotonicity consequences are tabulated in §4.1.

## 2. Counterexample at $d=k$: column-cover family [Paper proof]

### 2.1 Construction

Fix $k\ge4$, $d=k$, $m=k-1$, $B=2$, $p=18k$ (even; $((4B)^k)^3=2^{9k}\le2^p$).
Vertices $0,\dots,k-1$. Spaces:
$X_j=\{0\}$ (singleton) for $j<k-1$; $X_{k-1}=[m]=\{0,\dots,k-2\}$.
Kernels: for $j<j'<k-1$, $F_{jj'}\equiv1$. For $j<k-1$ (cross edges into $j_0=k-1$),
$$F_{j,k-1}(x,y)=\varphi_j(y),\qquad
\varphi_j(y)=\begin{cases}0,&y=j,\\ v,&y\ne j,\end{cases}
\qquad v=\frac{1-1/d}{1-1/m}=\frac{(k-1)^2}{k(k-2)}=1+\frac1{k(k-2)}\le\frac98.$$
($\varphi_j$ depends only on the right endpoint; blocks $S_j=\{j\}$ partition $Y=X_{k-1}$.)

### 2.2 Tests, $Z$ values, ratio [Paper proof; exact §S1]

For a kernel $K(x,y)=\varphi(y)$ independent of $x$:
$\prod_{a<r,b<s}K(x_a,y_b)=\prod_b\varphi(y_b)^r$, so
$U_{r,s}(K)=(E\varphi^r)^s$ exactly. With $q:=P(\varphi_j=0)=1/m$:
- **Row$_d$:** $E_yF_{j,k-1}(x,y)=E\varphi_j=(1-q)v=1-1/d$ for every $x$ ✓ (equality).
  Internal edges: $E=1\ge1-1/d$ ✓.
- **C2$_d$:** need $(E\varphi^2)^{d(p+1)}\le2^{p+1}$, i.e. $E\varphi^2\le2^{1/d}$.
  $E\varphi^2=(1-q)v^2=(k-1)^3/[k^2(k-2)]\le1\le2^{1/d}$: indeed
  $k^2(k-2)-(k-1)^3=k^2-3k+1=k(k-3)+1\ge5$ for $k\ge4$ ✓.
  (In fact $U_{2,s}=(E\varphi^2)^s\le1$ for every $s$.)
- **G2k:** need $(E\varphi^{2k})^{kp}\le2^{kp}$, i.e. $E\varphi^{2k}\le2$.
  $\log E\varphi^{2k}=\log(1-q)+2k\log v
  \le -\frac1{k-1}+\frac{2}{k-2}=\frac{k}{(k-1)(k-2)}\le\frac23<\ln2$
  for $k\ge4$, using $\log(1+x)\ge x/(1+x)$ with $x=1/(k-2)$ for the first term
  and $\log v\le v-1=1/(k(k-2))$ for the second; $k/((k-1)(k-2))\le2/3
  \iff2k^2-9k+4=(k-4)(2k-1)\ge0$ ✓. Hence $E\varphi^{2k}\le e^{2/3}<2$ ✓.
- $0\le F\le v\le B=2$ ✓.

$Z_{[k-1]}=1$ (internal product $\equiv1$, $\mu_{[k-1]}$ uniform on singletons).
$Z_{[k]}=E_{w,y}\prod_{j<k-1}\varphi_j(y)=E_y\prod_j\varphi_j(y)=0$:
every $y\in[m]$ lies in its own block $S_y$, so $\varphi_y(y)=0$ kills the product.
At $A=[k-1]$, $j_0=k-1$: ratio $Z_{[k]}/Z_{[k-1]}=0<\exp(-C(k-1))$ for **every** $C$. ∎

Minimal instance $k=d=4$: $v=9/8$, $E\varphi=3/4$, $E\varphi^2=27/32$,
$E\varphi^8=\frac23(9/8)^8=86093442/50331648\approx1.7105\le2$;
$Z_{\{0,1,2\}}=1$, $Z_{\{0,1,2,3\}}=0$ [exact, §S1]. One instance refutes the
universal statement; the family refutes it for every $k\ge4$ at $d=k$.

**Why R5 missed it.** R5 §5.3 (N2) used cross value $v=1/(1-q)$ (Row$=1$
normalisation): at full cover $mq=1$, $E\varphi^{2k}=(1-q)^{1-2k}\approx e^2>2$
fails G2k. At Row$_d$ equality $v$ shrinks by $(1-1/d)$, and
$E\varphi^{2k}$ shrinks by $(1-1/d)^{2k}\approx e^{-2}$ at $d=k$ — precisely
the R5 §3.1(c) rescaling lesson (their scaled-collision family was normalised
to $EF=1$; the unnormalised quotient was the killer). Here $B=v>1$ barely:
$B=1$ forces $q\le1/d$ and $mq\le(k-1)/d<1$ (R5 §3.3 $B\le1$ proof intact).

### 2.3 Homogeneous variant: scaled quotient [Paper proof for $Z$; Numerical for G2k]

Same $v$, $G=k-1$, $X_i=[G]$ for all $i$, $F_{ij}(x,y)=v\mathbf1_{x\ne y}$ for all
edges (Row$_d$ equality since $v(1-1/G)=1-1/d$). $Z_m=(G)_m/G^m\cdot v^{\binom m2}$
for $m\le G$, $Z_k=0$ ($k>G$ pigeonhole): ratio $0$ at $m=k-1$.
C2$_d$: Gram values $v^2(1-1/G),v^2(1-2/G)$; $v^2(1-1/G)=(1-q)v^2=E\varphi^2\le1$
by §2.2 and the second is smaller, so $U_{2,s}\le1$ ✓ [Paper proof].
G2k: occupancy sum over $t=\#$distinct groups among $2k$ rows,
$U_{2k,kp}=\sum_tP(t)[v^{2k}(1-t/G)]^{kp}$; $t=1$ term equals
$G^{1-2k}(E\varphi^{2k})^{kp}$ with the same $E\varphi^{2k}\le e^{2/3}$ as §2.2,
and numerically $\log_2U_{2k,kp}\ll kp$ for $k\le12$ at $p=18k$ (e.g.
$211.9\le288$ at $k=4$) [Numerical §S3; $t\ge2$ dominance not proved in general
here — the column family §2.2 is the proved refutation]. Brute-force $Z_m$
matches the formula exactly for $k\le6$ [§S3].

## 3. Threshold $D_k$ and $\alpha^*$

### 3.1 Exact conditions for the cover family at general $d\ge k$ [Paper proof]

Fix $k\ge4$, $m=k-1$, $q=1/m$, $\mu=1-1/d$, $v(d)=\mu/(1-q)$ (column family §2.1
with general $d$; $B=2$ works since $v<(k-1)/(k-2)\le3/2$).
$Z$-values unchanged ($Z_{[k]}=0$ for every $d$). Tests become:
$$\text{(G)}\quad (1-\tfrac1d)^{2k}\big(\tfrac{k-2}{k-1}\big)^{1-2k}\le2,
\qquad
\text{(C)}\quad (1-\tfrac1d)^2\tfrac{k-1}{k-2}\le2^{1/d}.$$
Both are monotone harder in $d$ (LHS moments increase in $d$; $2^{1/d}$ decreases),
so the family refutes M′′$_d$ exactly for $k\le d\le D_k:=\min(\lfloor d_G\rfloor,
\lfloor d_C\rfloor)$ where (G) gives the closed form
$1-1/d\le\theta_k:=[2((k-2)/(k-1))^{2k-1}]^{1/(2k)}$, i.e. $d_G=1/(1-\theta_k)$
($\theta_k<1$ since $(1+\frac1{k-2})^{2k-1}\ge1+\frac{2k-1}{k-2}>3>2$ by Bernoulli).

### 3.2 Asymptotics [Paper proof]

$d_G(k)/k\to\alpha^*=2/(2-\ln2)=1.53039\ldots$: indeed
$2k\log\theta_k=\ln2+(2k-1)\log(1-\frac1{k-1})\to\ln2-2$, so
$k(1-\theta_k)\to(2-\ln2)/2$ and $d_G/k=1/[k(1-\theta_k)]\to2/(2-\ln2)$.
(C) gives $d_C/k\to2+\ln2=2.6931\ldots$ (multiply log(C) by $k$ at $d=\alpha k$:
$1-(2+\ln2)/\alpha\le0$). Hence G2k binds and $D_k/k\to\alpha^*$.
Numerics [§S2]: $D_k/k=1.000,1.167,1.250,1.375,1.469,1.520$ at
$k=4,6,8,16,32,256$ — approaching $\alpha^*$ from below.

### 3.3 Why $\alpha^*$ is plausibly the template threshold (not a proof)

For $0/v$ template kernels, G2k's collapsed-row term bounds each row's
forbidden fraction $f_x=P_y(F(x,y)=0)$ by $f\lesssim1/d+(\ln2)/(2k)$
($2k\log v+\log(1-f)\lesssim\ln2$ with $v\approx(1-1/d)/(1-f)$).
Unsatisfiability ($Z=0$) needs $\sum$coverage $\ge1$ over $m=k-1$ sets,
i.e. $f\ge1/(k-1)$ (Turán: max edges without $K_k$ in template graph ⇒
average $f\ge1/(k-1)$, attained by the scaled quotient = complete
$(k-1)$-partite template). $1/d+(\ln2)/(2k)\ge1/(k-1)$ iff $d\lesssim\alpha^*k$.
Conversely if $(k-1)f<1$ a greedy sequential assignment always exists.
This makes $\alpha^*$ exact *for template obstructions*; general kernels
(continuous values, compensation) are not covered — see §4–§5 open step.

## 4. Transfer attack: uniform → $\mu_A$, $\|d_i\|_2$, hypercontractivity

### 4.1 Moments that ARE controlled [Paper proof]

Grid-norm monotonicity: $\|K\|_{r,s}:=U_{r,s}(K)^{1/(rs)}$ is nondecreasing
in each argument (Lyapunov in $s$, transpose in $r$). G2k:
$\|F\|_{2k,kp}\le2^{1/(2k)}$; C2$_d$: $\|F\|_{2,d(p+1)}\le2^{1/(2d)}$.
Consequences (all correct; cf. R4 §1.3 — note $U_{2,2m}\le2^{2m/k}$, not
$2^{m/k}$ as misprinted in R4/R5: constant kernel $F\equiv2^{1/(2k)}$ saturates
$2^{2m/k}$):
```
EF ≤ 2^{1/(2k)};   E_x r(x)^t ≤ 2^{t/(2k)} (t≤2k);   E_y γ(y)^t ≤ 2^{t/(2k)} (t≤2k)
E(r-1)², E(c-1)² ≤ 2^{1/k}-1+2/d = O(1/k+1/d)  (r(x)=E_yF, c(y)=E_xF; Er,Ec≥1-1/d)
U_{2,2m}(F) ≤ 2^{2m/k} (2m≤kp);   σ1(F-1) ≤ 12/√d   (gram_shortcut, C2+Row)
E_x r(x)^{2k} ≤ 2;   E_y γ(y)^{2k} ≤ 2     (column/row MEAN moments — controlled)
```
**Not controlled:** $EF^{2k}$ (≥$E_xr^{2k}$, strict; random-sign/𝔅0, R4 §2),
$E(F-1)^2$ ($\varepsilon^2$, resp. 𝔅$-1$), $P(F<1/2)$ ($\to1-1/\mathfrak B$),
$\|q_A\|_2^2$ ($\approx\mathfrak B^{\binom m2}$ on 𝔅/0), and — new — $\|d_i\|_2$:

### 4.2 $\|d_i\|_2\le C$ is false at $d=k$ [Paper proof]

In family §2.1 truncated to $m'=k-2$ cross edges ($A'=[k-1]$, $|A'|=k-1\le k$):
$Z_{A'}=v^{k-2}/(k-1)>0$, $d_{k-1}^{(A')}(y)=\prod_{j<k-2}\varphi_j(y)/Z_{A'}$
equals $k-1$ on the remaining block $S_{k-2}$, $0$ elsewhere.
$\|d_{k-1}^{(A')}\|_2^2=(1/(k-1))(k-1)^2=k-1\to\infty$ [exact §S1],
while $E\varphi^2\le1$, $E\varphi^{2k}\le e^{2/3}$, $U_{2,2m}\le2^{2m/k}$
($\varphi$-kernel: $U_{2,2m}=(E\varphi^2)^{2m}\le1$), $\sigma_1\le12/\sqrt d$ all hold.
Replica reading: $\|d_i\|_2^2=E(\prod_j\mathrm{mean}_j)^2/(E\prod_j\mathrm{mean}_j)^2$
(under uniform $B$; exact replica in R4 §4 in general) — numerator $O(1)$ by §4.1,
denominator $=1/(k-1)$ by coverage. No moment in §4.1 bounds the denominator.
Tensor family (R4 §3.2) has $\|d_0\|_2^2\le2$ at $d\ge k$ — transfer holds there;
partition/cover is the extremal mechanism for marginals, as for ratios.

### 4.3 Hypercontractivity (Bonami–Beckner) fails on general alphabets [Paper proof]

The extremal $d_{k-1}$ above is a function of a *single* coordinate $y\in[k-1]$:
$f=(k-1)\mathbf1_{y=k-2}$, $Ef=1$, $\|f\|_2^2=k-1$, ANOVA degree $1$ in the vertex
product. For resampling noise $T_\rho f=\rho f+(1-\rho)Ef$,
$\|T_\rho f\|_2^2\approx\rho^2(k-1)\to\infty$ at fixed $\|f\|_1=1$:
the Boolean-cube inequality $\|T_\rho f\|_2\le C_\rho\|f\|_1$ for degree-1 $f$
is false for general finite alphabets (rare-set indicators saturate the
counterexample). Low-degree Fourier (vertex-ANOVA) weight of $q_A$ therefore
does **not** control $\|q_A\|_{1+\epsilon}$ or $\|d_i\|_2$: $d_i-1$ *is* the
degree-$\{i\}$ component, and its $L^2$ norm is unbounded at $d=k$.
(What §4.1 controls is $L^t$ norms of *means* $\prod\mathrm{mean}_j$'s factors,
not of their product's normalisation.)

### 4.4 Corrected Gram-diagonal conjecture is false (heterogeneous) [Paper proof]

R5 §4.3 conjecture: $\sigma_1(J_{jk})^2E_x[\mathrm{Gram}_{ij}(x,x)
\mathrm{Gram}_{ik}(x,x)]\le C(1/d^2+1/k)$, consistent with all *homogeneous*
families tested there. Counterexample with per-edge heterogeneity (allowed
in M′′): edges $ij,ik$ are 𝔅/0 random kernels ($F=\mathfrak B$ w.p. $1/\mathfrak B$,
$M\to\infty$ regime of R4 §2.2: tests pass, $\mathrm{Gram}(x,x)\to\mathfrak B$
uniformly, so $E_x[\mathrm{Gram}_{ij}\mathrm{Gram}_{ik}]\to\mathfrak B^2$);
edge $jk$ is partition $F_{jk}(x,y)=g(y)$, $g=0$ on chunk fraction
$q=1/(8k)$, $=1/(1-q)$ else (mean $1$; C2/G2k at $d=k$ pass with margin:
$E g^{2k}=(1-q)^{1-2k}\le e^{1/4}<2$). Then $\sigma_1(J_{jk})^2=q/(1-q)=1/(8k-1)$ and
$$\sigma_1(J_{jk})^2E_x[\mathrm{Gram}_{ij}\mathrm{Gram}_{ik}]
\;\approx\;\frac{\mathfrak B^2}{8k-1}\;\xrightarrow[\mathfrak B\to\infty]{}\;\infty
\ \text{at fixed }k,$$
violating $C(1/k^2+1/k)$ for every fixed $C$ (choose $\mathfrak B$ large;
$p\ge3k\log_2(4\mathfrak B)$, $M$ large enough by R4 §2.2's dominated-convergence
+ Markov argument, intersected with Gram concentration).
[Numerical scaling §S6.] So the Gram-diagonal route is dead even in corrected
form as a *general* lemma; any salvage must use homogeneity/sum-form structure
not present in M′′ as stated.

## 5. Resummation

### 5.1 Why $\sum\mathrm{Var}$ cannot suffice [Paper proof]

Product lemma (R5 §4.1): on joint space $(W,Y)$, $W\sim\mu_A$, $C_i=F_{ij_0}(W_i,Y)$,
if $\sum_iq_i\le1/2$ ($q_i=P(C_i<1/2)$) then
$\log E\prod C_i\ge-O(\sum_i(1/d+E(C_i-1)^2+q_i))$.
Proposed weaker resummation $\sum_i\mathrm{Var}_{\mu_A}(C_i)\le Cm/d+C'm/k$:
- **False in general:** 𝔅/0 cross+internal edges ($M\to\infty$, R4 §2.2):
  $\mathrm{Var}(C_i)\to\mathfrak B-1$ arbitrary at fixed $k,d$; ratio $\to1$ there.
- **Insufficient where true:** on §2.1 at the fatal step,
  $\mathrm{Var}(\varphi_j)=E\varphi^2-(E\varphi)^2$ with
  $E\varphi^2=(1-q)v^2$, $E\varphi=(1-q)v$, $q=1/(k-1)$, so
  $\sum_j\mathrm{Var}(\varphi_j)=(k-1)(1-q)qv^2=(k-2)v^2/(k-1)\to1$
  (exact values $27/32,64/75,343/384,\dots$ for $k=4,5,8$ [§S1]),
  i.e. $\le Cm/d+C'm/k$ with $C+C'\ge1$,
  yet $\log\text{ratio}=-\infty$. The failing hypothesis is
  $\sum q_j=(k-1)\cdot\frac1{k-1}=1>1/2$: bad events $S_j$ are *disjoint covering*
  $Y$ (maximal negative correlation; pairwise intersections $0$).
  Chebyshev $q_j\le4\mathrm{Var}_j$ gives only $\sum q_j\le4\sum\mathrm{Var}_j\approx4$,
  useless. **Marginal second moments do not detect coverage — at any order of
  pairwise Gram terms either (§5.2).**

### 5.2 Inclusion–exclusion needs all orders [Paper proof on §2.1]

$E\prod_j\varphi_j=\sum_{S\subseteq[m]}E\prod_{j\in S}(\varphi_j-1)$.
For disjoint blocks, the $|S|=t$ terms are $\approx(-1)^t\binom mt(1-tq)(v-1)^t
+\text{(boundary }-1\text{'s)}$ and the series telescopes to $(1-mq)v^m=0$ at
$mq=1$ only after summing *all* $t\le m$. Pair-truncated ($t\le2$) expansions
give $\approx1-m/d\cdot(\ldots)=O(1)$, compatible with ratio $>0$ — the loss
is genuinely $m$-th order (coverage). Any proof for $\alpha>\alpha^*$ must
resum the full inclusion–exclusion / $\exp(\text{cumulants})$ against the
$\sum q_j^{\rm zero}\le m/d+m(\ln2)/(2k)<1$ bound of §3.3 — for *tilted*
$\mu_A$, where zero-set fractions are $x$-dependent and §4.2 shows marginal
densities already blow up like $\sqrt{k}$. **This is the exact open step for
M′′$_{d\ge\alpha k}$: uniform→$\mu_A$ transfer of coverage (not of variance),
without $\|d_i\|_2$ (false, §4.2) and without Gram-diagonal (false, §4.4).**

### 5.3 Downstream exponent recomputation (slack) [Paper proof]

Tolerance $(\star)$ (PIVOT §3): $\Lambda_k<2Lk^2-2\log k$, $L\ge4\times10^4$,
`mmin` unchanged. Per-insertion forms and totals ($m\le k\le d$):
```
exp(-Cm)              Λ ≤ Ck(k-1)/2        suffices iff C ≤ 4L        (R5 §6)
exp(-C(2m+1)/d) sharp Λ ≤ Ck^2/d ≤ Ck/α    suffices for any fixed C (α≥1)
exp(-Cm²/d)           Λ ≤ Ck³/(3d) ≤ Ck²/3 suffices iff C < 6L        (d≥k)
exp(-C(m/d+m/k+1))    Λ = O(k)             suffices for any fixed C
```
So the *form* of resummation is not the bottleneck — even $\Lambda=O(k)$
would do. The bottleneck is proving any per-insertion lower bound for
tilted $\mu_A$ when $d\ge\alpha^*k$; at $d=k$ §2 shows none exists.

## 6. Counterexample search at $d\ge k$ (summary of script)

| Family | Tests at $d\ge k$ | Ratio / $\Lambda$ | Verdict |
|---|---|---|---|
| **Column-cover** (§2.1, $\varphi_j$ disjoint blocks, Row equality) | exact ✓ ($E\varphi^2\le1$, $E\varphi^{2k}\le e^{2/3}$) | **ratio $0$ at $m=k-1$** | **REFUTES M′′$_{d≥k}$** |
| Scaled quotient $v\mathbf1_{x≠y}$, $G=k-1$ (§2.3) | C2 ✓; G2k numerical ✓ ($k\le12$) | ratio $0$ at $m=k-1$ | refutes (homogeneous form) |
| Unscaled quotient $G=d$, $B=1$ (R5) | vacuous ✓ | ratio$_m=1-m/d$, loss $\le0.46$ | ✓ at $d\ge k$ (§S4a) |
| Tensor two-value $R{=}1$ | ✓ ($B{=}1$) | ratio$_m=Er^m$, $\|d_0\|_2^2\le1.20$ | ✓ (§S4b) |
| Spike left (PIVOT §5.1, $M{=}10^6$) | ✓ regime | loss/step $\approx0.13$–$0.29$ | ✓ (§S4c) |
| Random-sign / 𝔅0 ($M\to\infty$) | ✓ (R4 §2) | ratio $\to1$, Var $\to\mathfrak B-1$ | ✓ ratio; refutes Var (§4–5) |
| Partition mean-$1$ (R5) | $q\lesssim(\ln2)/2k$ | ratio $\ge e^{-O(1)}$ | ✓ (Row slack is the difference) |

Grid search §S5 (two-point column kernels, $q=\text{num}/40m$): the *only*
passing+covering values at $d=k$ are $q=1/(k-1)$ exactly ($k=4,6,8$) — the
§2.1 family is the unique extremal in that grid, as §3 predicts.

## 7. Downstream $E$ consequence (corrected)

**Theorem (conditional, refined) [Paper proof].** *Assume M′′$_\alpha$:
there is absolute $C\le4L$ such that for all systems with $d\ge\alpha k$
($\alpha>\alpha^*:=2/(2-\ln2)$), every insertion ratio $\ge e^{-C|A|}$.
Then $\Lambda_k\le Ck(k-1)/2$, $(\star)$ holds for $k\ge9216$ with `mmin`
unchanged (PIVOT §3 tolerance; carrier slack as in R5 §6), THRESHOLD
arithmetic ($d_0=k^a$, steps $\sim k^a$, G2k fresh $k^8$ unchanged, radius
$k^{a+1}$) gives $E=2a+9$ for every $a\ge\alpha$, infimum
$E\to2\alpha^*+9=12.0608\ldots$ as $a\downarrow\alpha^*$ (not attained;
$a=2\Rightarrow13$, the frozen value).*

Status of hypotheses:
- **Literal M′′$_{d\ge k}$ ($a\ge1$): false** (§2, at $d=k$; §3, all
  $k\le d\le D_k$). The R5 conditional "$E$ infimum $11$" must be withdrawn:
  $a=1$ is impossible for the literal route, and $a<\alpha^*$ is impossible
  asymptotically (§3.2). Any literal-route proof must have $d/k>\alpha^*$.
- **Refined M′′$_{d\ge\alpha k}$, $\alpha>\alpha^*$: open** at the exact
  transfer-of-coverage step (§5.2). Template ($0/v$) kernels are handled by
  the greedy/Turán argument of §3.3 at the level of $Z>0$ (ratio $\ge1-(k-1)f
  >0$ per insertion for $f\le1/d+(\ln2)/(2k)$) — but general kernels with
  compensation (𝔅/0-type) are not templates, and no proof is claimed.
- $B\le1$ subcase at $d\ge k$: proved (R5 §3.3, union bound) — unaffected,
  since §2 needs $v=1+1/(k(k-2))>1$.
- Kernel455-restricted route ($a<\alpha^*$): not addressed here; §2 kernels
  are not claimed to be `kernel455` with 569-size parts (R5 §6 remains the
  separate open route to $E<11$).

**Necessity summary.** $d<k$: quotient (R5). $k\le d\le D_k\approx\alpha^*k$:
column-cover/scaled-quotient (§2–3). $d>\alpha^*k$: open (transfer of
coverage). Spike/tensor force $\Lambda=\Theta(k^2/d)$ throughout their
valid regimes. **Unconditional: $a=2$, $E=13$ (frozen).**

## 8. Experiment record

- **ID/date/track:** 2026-12-15-round6-pinned2-01 / R6-B.
- **Claim tested:** M′′$_{d\ge k}$ (per-insertion ratio
  $E_{\mu_A}H\ge e^{-C|A|}$, $d\ge k$) via uniform→$\mu_A$ transfer
  ($\|\!d_i\!\|_2$, moments, hypercontractivity, Gram-diagonal) +
  variance/coverage resummation; counterexample search at $d\ge k$.
- **Method:** verbatim Lean tilt definitions (§1); column-cover construction
  (R5 N2 partition at Row$_d$ equality) with exact test verification;
  scaled-quotient variant; threshold $D_k$ monotonicity + asymptotics;
  controlled-moment table (§4.1); $\|d_i\|_2$ and hypercontractivity
  counterexamples on the same family; heterogeneous Gram-diagonal
  counterexample; exact small-model script (Fractions; occupancy logs).
- **Reproduce:** `python scripts/refute.py` (Python 3.11+, stdlib only,
  deterministic; output `results/run_log.txt`, exit 0).
- **Verdict:** M′′$_{d\ge k}$ **refuted** (column-cover family, ratio $0$
  at $d=k$, $k\ge4$; parametric threshold $D_k/k\to\alpha^*=1.53039\ldots$).
  $\|d_i\|_2\le C$ **refuted** at $d=k$ ($\|d\|_2^2=k-1$). Corrected
  Gram-diagonal conjecture **refuted** (heterogeneous 𝔅/0 × partition).
  $\sum\mathrm{Var}$ resummation **insufficient** (holds $\approx1$ on the
  counterexample; coverage $\sum q_j=1$ is binding). Refined
  M′′$_{d\ge\alpha k}$ ($\alpha>\alpha^*$) **open** at transfer-of-coverage.
  Conditional refined downstream: $E=2a+9$, $a\ge\alpha$, infimum
  $2\alpha^*+9\approx12.06$; unconditional $E=13$.
- **Evidence:** this file; `scripts/refute.py`, `results/run_log.txt`
  (SHA-256 in `EXPERIMENT.md`).
- **Failed steps (precise):** (i) $\|d_i\|_2$ transfer — false at $d=k$
  (§4.2); (ii) hypercontractivity on general alphabets — false for
  degree-1 indicators (§4.3); (iii) Gram-diagonal $C(1/d^2+1/k)$ —
  false heterogeneous (§4.4); (iv) $\sum\mathrm{Var}$ resummation —
  insufficient, coverage is $m$-th order (§5.1–5.2); (v) literal
  $d\ge k$ threshold — off by factor $\alpha^*$ (§2–3).
- **Next step:** prove/refute refined M′′$_{d\ge\alpha k}$ for general
  kernels (must transfer coverage under $\mu_A$ without $\|d_i\|_2$);
  or exhibit $\alpha>\alpha^*$ refutation beyond template mechanisms;
  kernel455 route for $a<\alpha^*$ remains separate (R5 §6).

Label summary: §1 [Lean-checked]; §2.1–2.2, §3.1–3.2, §4.2–4.3, §5, §7
implications [Paper proof]; §2.3 G2k, §3 numerics, §6 table [Numerical]
(exact where stated); §4.4 existence via R4 §2.2 argument [Paper proof];
refined M′′$_{\alpha}$ conditional/open where stated.
