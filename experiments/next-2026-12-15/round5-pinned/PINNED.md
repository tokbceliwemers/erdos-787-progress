# Round 5 Track R5-B — Averaged pinned ratio M′′ for the collective pivot

Date: 2026-12-15. Folder: `experiments/next-2026-12-15/round5-pinned/`.
Scripts: `scripts/pinned.py`, `scripts/search.py`; log `results/run_log.txt`.

**Status labels.** [Lean-checked] = read verbatim in canonical tree
`erdos-787-progress/proofs/analytic/Erdos787Analytic/` (no build).
[Paper proof] = complete argument here. [Numerical] = `results/run_log.txt`.
[Conditional] = under a named missing statement. No Lean built/modified;
frozen releases untouched; only this folder written.

**Sources read.** Canonical `AGENTS.md`; `round4-pivot-lemmaM/PIVOT-LEMMA-M.md`
in full (Lemma M refuted; erratum $EF^{2k}\le2$ false; corrected target M′′ §6);
`round3-pivot/PIVOT.md` in full (frozen `weighted_pivot/one_pivot/tilt`,
spike/collision/rank-1 families, tolerance $(\star)$ $\Lambda<2Lk^2$ with
`mmin` unchanged); frozen Lean `Sub435Gram435.lean` `weighted_pivot` section
(`term` 168–170, `one_pivot` 172–218, `tilt` 250–322, `weighted_pivot` 326–360),
`Sub441GraphInd.lean` (`pivot_term_abs_le438` 772–835, `two_sided438` 865–881),
`Sub457Iter.lean` (`kernel455` 289–292, `terminal_Z455` 390–417),
`Sub569Step.lean` (`mmin` 507, `hsize_term` 517–566),
`Sub569Terminal.lean` (`terminal569` 36–80).

---

## 0. Verdict

**Lemma M′′ as stated in PIVOT-LEMMA-M §6 is REFUTED. PIVOT′ as stated in
PIVOT §2 (all finite nonempty $X_i$, all $d\ge2$) is REFUTED for every $d<k$.
The refutation is one line of pigeonhole that Round 3–4 missed because they
normalised the collision kernel to mean $1$ ($b=M/(M-1)$), which forces
$M\gtrsim k$ via G2k; the unnormalised kernel sitting at Row$_d$ equality
passes C2$_d$/G2k trivially ($0\le F\le1\Rightarrow U\le1$) and kills $Z$.**

1. **Quotient-collision refutation (all $d<k$, all sizes).** $X_i=[d]\times T$
   (any $T$), $F_{ij}(x,y)=\mathbf1_{x_1\ne y_1}$. Row$_d$ holds with equality,
   C2$_d$/G2k hold since $F\in\{0,1\}$, $B=1$, $p=6k$. For $k=d+1$:
   $Z_{[d]}=d!/d^d>0$ but $Z_{[k]}=0$; at $A=[d]$, $j_0=d$ the per-insertion
   ratio is $0<e^{-C|A|}$ for every $C$. Minimal case $d=2,k=3$:
   $X_i=\{0,1\}$, $F=\mathbf1_{x\ne y}$, $Z_{\{0,1\}}=\tfrac12$, ratio $=0$
   [Paper proof; exact enumeration §3, `run_log.txt` §1]. Taking $|T|$ large
   shows **no size hypothesis $|X_i|\ge k$ or $\ge m_{\min}$ saves M′′**:
   the pigeonhole is on the quotient coordinate, not on $|X_i|$.
   R4's collision row ($M\gtrsim\max(1.44d,2.88k)$, §5) is the $EF=1$
   rescaling only; at Row$_d$ equality the threshold is $M\ge d$ (here:
   quotient size $d$), and $k>d$ is fatal.

2. **Threshold $d\ge k$ is exactly where the quotient stops refuting, and
   where M′′ becomes provable in the subcase $B\le1$.** For $B\le1$ kernels
   and $d\ge k$, $H(w)\ge1-|A|/d$ **pointwise** in $w$ (union bound
   $\prod a_i\ge1-\sum(1-a_i)$, $a_i\in[0,1]$, Row$_d$), hence ratio
   $\ge1-m/d\ge e^{-Cm}$ for $m<k\le d$ [Paper proof, §3.3]. The quotient
   saturates this ($\text{ratio}_m=1-m/d$). For general $B$ and $d\ge k$,
   M′′ remains **open** at the uniform$\to\mu_A$ transfer step (§4); no
   family with $d\ge k$ was found violating it (spike/tensor/scaled
   collision saturated at $\Theta(k^2/d)$; new concentrate-then-kill,
   hierarchical and Potts searches all blocked by G2k, §5).

3. **Equivalence claim corrected.** M′′ (all insertions) $\Rightarrow$
   global $\Lambda=O(k^2)$ by telescoping [Paper proof]. Sharp per-insertion
   ($\exp(-C(2m{+}1)/d)$) $\Rightarrow$ M′′ $\Rightarrow$ downstream
   $(\star)$, but M′′ $\not\Rightarrow$ sharp $\Lambda=O(k^2/d)$, and global
   lower bound alone $\not\Rightarrow$ per-insertion ratio (needs an upper
   bound on $Z_A$ not in PIVOT′). "Equivalent to the PIVOT′ step" (R4 §6) is
   true only in the informal sense: ratio bounds are exactly what an
   insertion induction must prove at each step (§2).

4. **Induction via marginal variance is dead in both directions.**
   Candidate $\sum_i\mathrm{Var}_{\mu_A}(F_i)\le Cm/d^2$: false on
   random-sign ($\mathrm{Var}_i=\varepsilon^2$), $\mathfrak B/0$
   ($\approx\mathfrak B-1$), and quotient ($\mathrm{Var}_i=(1/d)(1-1/d)$,
   ratio to $1/d^2$ is $d-1\to\infty$) [Paper proof §4.2]. Worse, quotient at
   $m=d$ has $\sum\mathrm{Var}_i=1-1/d=O(1)$ yet ratio $0$, while
   $\mathfrak B/0$ has $\sum\mathrm{Var}_i\approx m(\mathfrak B-1)$ yet
   ratio $\to1$: marginal variances anti-correlate with loss. Loss is
   driven by joint bad-event coverage ($\bigcup_i\{C_i<\tfrac12\}$, disjoint
   in quotient), i.e. by pairwise Gram covariances of size $1/d^2$ summing
   to $m^2/d^2\approx1$ at $m=d$. Gram-diagonal conjecture in R4 form
   ($\le C/k^2$) is **false** (spike: LHS $\approx1/d^2$; partition at
   maximal $q$: LHS $\approx1/k$); corrected form
   $C(1/d^2+1/k)$ is consistent with all families tested, unproved, and
   still insufficient for $d<k$ (quotient satisfies it yet ratio $=0$) (§4.3).

5. **Downstream.** M′′ (with $C\le4L$, §6) $\Rightarrow\Lambda\le Ck(k-1)/2
   \Rightarrow(\star)$ ($L\ge4\times10^4$, `mmin` unchanged, carrier slack)
   $\Rightarrow E=2a+9$
   [Paper proof, §6]. But literal M′′ is false, so this implication is vacuous
   as stated. Restricted to $d\ge k$ ($a\ge1$): conditional $E=2a+9$,
   infimum $11$. For $a<1$ ($d<k$) the route needs a **new named hypothesis**
   excluding quotient kernels — e.g. restriction to application kernels
   `kernel455` (sum-form on $\mathbb Z_N$ parts, `Sub457:289–292`), which
   quotient kernels are not — under which infimum $9$ would follow. Size
   hypotheses alone do **not** suffice (point 1). **Unconditional: $E=13$.**

---

## 1. Exact definitions [Lean-checked]

Vertices $[k]=\{0,\dots,k-1\}$, finite nonempty $X_i$, uniform product
$\mu=\bigotimes\mathrm{unif}_{X_i}$. Edge kernels $F_{ij}:X_i\times X_j\to[0,B]$
for $i<j$ ($B\ge1$; $F\le B$ also admissible with $B=1$ when kernels are
$\{0,1\}$-valued). Tests at general $d\ge1$ and even $p\ge2$ with
$((4B)^k)^3\le2^p$ (PIVOT §2; frozen case $d=9216k^2$):
```
Row_d : ∀x, E_y F_ij(x,y) ≥ 1-1/d
C2_d  : U_{2,d(p+1)}(F_ij) ≤ 2^{p+1}
G2k   : U_{2k,kp}(F_ij) ≤ 2^{kp}
```
$U_{r,s}(K)=E_{x^r}[(E_y\prod_aK(x_a,y))^s]=E_{x^r,y^s}\prod_{a,b}K(x_a,y_b)$
(`GraphCount`, via PIVOT-LEMMA-M §1.1).

`pairProd438 Fij I w = ∏_{i<j∈I}Fij i j (w i)(w j)`;
`Zval438 Fij I = E_w pairProd438` (write $Z_I$, $P_I$).
**Tilted measure:** for $Z_A>0$, $d\mu_A/d\mu=q_A:=P_A/Z_A$ on $\prod_{i\in A}X_i$.
In `pivot_term_abs_le438` (`Sub441:826–827`) with pivot $\ell\in A$,
$q_0(z)=$`pairProd438`$(A\setminus\ell,z)/M$, $q_1=$`incProd438`$(A,\ell)$,
$M=Z_A$; `tilt` (`Sub435:250–322`) assumes $E[q_0E_xq_1]=1$ (i.e. $E_\mu q_A=1$)
and bounds $|E[q_0E_x(q_1T)]|\le2H$;
`weighted_pivot` (`Sub435:326–360`) combines `gram_k` ($C=1/(8k)$ at
$d=9216k^2$), `one_pivot` (`term` $=E_y[J(x,y)\prod_iK_i(z_i,y)]$,
`Sub435:168–170`), and `tilt` cost $L^{3k}\le2^{kp}$, $L=(4B)^k$, to get each
telescoping term $\le Z_A/(2k)$ in absolute value.
`two_sided438` inserts $j_0=\max I$, telescopes $\prod F_{lj_0}-1$ into
$|A|$ such terms, sum $\le Z_A/2$, hence $Z_I\in[Z_A/2,3Z_A/2]$ and
$2^{-|I|}\le Z_I\le2^{|I|}$.

**Marginal density.** $d_i^{(A)}(x)=E_\mu[q_A\mid W_i=x]$ (density wrt uniform,
$E_xd_i=1$; equals $1+$ ANOVA $\{i\}$-component of $q_A$).

**Pinned ratio / insertion step.** Fix $A$ and $j_0\notin A$ with
$j_0>\max A$ (the `two_sided438` order; all cross edges oriented
$i\to j_0$). Put
$$H_{A,j_0}(w_A)=E_y\prod_{i\in A}F_{ij_0}(w_i,y),\qquad y\sim\mathrm{unif}_{X_{j_0}}.$$
Then $Z_{A\cup\{j_0\}}/Z_A=E_{\mu_A}H_{A,j_0}$ [Paper proof:
`pairProd_insert_max438`, PIVOT-LEMMA-M §1.1]. If $Z_A=0$, $\mu_A$ is
undefined and M′′/PIVOT′ already fail at $A$; if $Z_A>0=Z_{A\cup j_0}$ the
ratio is $0$.

**Erratum carried forward (R4 §1.3).** $EF^{2k}\ne U_{1,2k}$;
$U_{1,2k}=E_xr(x)^{2k}\le EF^{2k}$ by Jensen, strict in general.
Correct consequences of grid monotonicity under G2k:
$E_xr^2\le2^{1/k}$, $EF\le2^{1/(2k)}$, $U_{2,2m}\le2^{m/k}$ ($2m\le kp$);
`gram_shortcut` (`Sub435:61–66`) at general $d$ gives
$U_{2,p}(F-1)\le(144/d)^p$, hence $\sigma_1(F-1)^2\le144/d$ (operator
$L^2\to L^2$, $\sigma_1^4\le\sum\sigma_t^4=U_{2,2}(F-1)$). The claim
$\tau^2=E(F-1)^2\le2^{1/k}-1$ is false (random-sign, $\mathfrak B/0$, and
quotient below: $\tau^2=1/d$ at $d=2<2^{1/3}-1$ bound $0.26<0.5$).

---

## 2. M′′ restated; equivalence check

**Lemma M′′ (PIVOT-LEMMA-M §6, verbatim substance).** *There is an absolute
$C$ such that for all $A$ and $j_0=\max$ outside $A$ (in particular every
insertion step $A=[m]\to[m+1]$),*
$$Z_{A\cup\{j_0\}}/Z_A=E_{\mu_A}H_{A,j_0}\ge\exp(-C|A|),\quad\text{whenever }Z_A>0,$$
*for all systems passing Row$_d$/C2$_d$/G2k at the given $(k,d,p,B)$.*

Quantifier variants matter:
- **M′′$_{\rm all}$:** $\forall A\subset[k],\forall j_0\notin A$ with
  $j_0>\max A$ (equivalently all ratios $Z_B/Z_A$, $A\subset B$, by chaining).
- **M′′$_{\rm chain}$:** only $A=[m]$, $j_0=m$, $m<k$.
- **M′′$_{\rm sharp}$:** ratio $\ge\exp(-C(2m+1)/d)$ (PIVOT §2 per-insertion form).
- **PIVOT′$_{\rm global}$:** $\forall I$, $Z_I\ge\exp(-C_0|I|^2/d)$.
  **PIVOT′$_{\rm down}$:** $\Lambda_k\le Ck^2$ (downstream form; $(\star)$).

**Proposition 2.1 [Paper proof].**
(i) M′′$_{\rm sharp}\Rightarrow$ M′′$_{\rm all}$ (take $C'=\tfrac32C$;
$(2m+1)/d\le(2m+1)/2\le\tfrac32m$ for $d\ge2,m\ge1$, and $m=0$ ratio
$=Z_{\{j_0\}}/Z_\emptyset=1$).
(ii) M′′$_{\rm all}\Rightarrow\forall I:\ Z_I\ge\exp(-C|I|(|I|-1)/2)$
(order $I$ increasingly, telescope; $Z_\emptyset=1$).
(iii) M′′$_{\rm chain}\Rightarrow Z_{[k]}\ge\exp(-Ck(k-1)/2)$, i.e.
$\Lambda_k=O(k^2)$: downstream-sufficient by $(\star)$ (§6).
(iv) M′′ $\not\Rightarrow$ PIVOT′$_{\rm global}$ with $\Lambda=O(k^2/d)$:
per-step exponent $Cm$ vs $Cm/d$; summed M′′ gives $O(k^2)$, weaker than
$O(k^2/d)$ for $d>1$. So M′′ is the **weakened** step sufficient downstream,
not equivalent to sharp PIVOT′.
(v) PIVOT′$_{\rm global}\not\Rightarrow$ M′′ as statements about
$\{Z_I\}$: global lower bounds constrain each $Z_I$ separately but not
ratios $Z_{A\cup j}/Z_A$ (denominator may be large). Abstract counterexample:
$Z_0=1,Z_1=e^{-100},Z_2=1$ satisfies $Z_m\ge e^{-100}$ but ratio
$Z_1/Z_0=e^{-100}<1=e^{-C\cdot0}$. With an **upper** bound
$Z_A\le e^{\Lambda'_{|A|}}$, global$+$upper $\Rightarrow$ ratio
$\ge\exp(-\Lambda_{m+1}-\Lambda'_m)$; such upper bound at general $d$ is
not part of PIVOT′ and is not proved here (frozen termwise argument gives
two-sided control only while $m\ll\sqrt d$, §1).
(vi) Informal equivalence (R4 §6) corrected: *any* proof of
PIVOT′$_{\rm global}$ by successive max-insertion must establish *some*
ratio lower bound at each step given the previous step's conclusions;
M′′ is one sufficient form (weakened), M′′$_{\rm sharp}$ the sharp form.
Assuming M′′$_{\rm all}$ is strictly stronger than global (it controls all
$Z_B/Z_A$), weaker than sharp step. In particular "M′′ $\iff$ PIVOT′ step"
holds only as "M′′ is a sufficient induction step", not as logical
equivalence of the global statements.

**Remark.** Since quotient refutation (§3) kills both M′′$_{\rm all}$ and
PIVOT′$_{\rm global}$ for $d<k$, the non-implications in (iv)–(v) are about
the *forms* of the statements (exponents/quantifiers), exhibited abstractly
and by the $d\ge k$ quotient boundary (§3.2), where global holds with
$\Lambda\le k^2/d$ yet step ratio $1-m/d$ is the binding quantity.

---

## 3. Refutation: quotient-collision family; boundary $d\ge k$; $B\le1$ proof

### 3.1 Counterexample [Paper proof]

Fix $d\ge2$, $T\ge1$ arbitrary, $X_i=[d]\times T$ for all $i$, and for every
$i<j$,
$$F_{ij}(x,y)=\mathbf1_{x_1\ne y_1},\qquad x=(x_1,x_2),\;y=(y_1,y_2).$$
Take $k=d+1$ (any $k>d$ works), $B=1$, $p=6k$ (even, $((4B)^k)^3=2^{6k}=2^p$).

*Tests.* Row$_d$: $E_yF_{ij}(x,y)=P(y_1\ne x_1)=1-1/d$ for every $x$ ✓
(equality). C2$_d$/G2k: $0\le F\le1$ pointwise, so every grid product lies in
$\{0,1\}$ and $U_{r,s}(F)\le1\le2^{p+1},\,2^{kp}$ ✓✓. (Exact values:
$U_{2,s}=\tfrac1d(1-\tfrac1d)^s+(1-\tfrac1d)((d-2)/d)^s\le1$;
$U_{2k,kp}=E_{x^{2k}}[(1-|S_x|/d)^{kp}]\le1$, $S_x$ = set of first coordinates
appearing in $x^{2k}$; both $\le1$ trivially, numerics in §1 of script.)

*$Z$ values.* $P_A(w)=\prod_{i<j\in A}\mathbf1_{w_{i1}\ne w_{j1}}$: equals $1$
iff first coordinates on $A$ are pairwise distinct, else $0$. Hence for
$|A|=m\le d$: $Z_A=(d)_m/d^m$ (falling factorial over $d^m$; second
coordinates free), in particular $Z_{[d]}=d!/d^d>0$; for $m=d+1$:
$Z_A=0$ (pigeonhole: $d+1$ values in $[d]$). At $A=[d]$, $j_0=d$:
$\mu_A$ is supported on distinct-first-coordinate assignments, and for
every such $w$ and every $y$, $y_1$ equals some $w_{i1}$, so
$H_{A,j_0}(w)=E_y\prod_{i\in A}\mathbf1_{w_{i1}\ne y_1}=0$.
Ratio $=Z_{[d+1]}/Z_{[d]}=0<e^{-Cd}$ for **every** $C$. ∎

Minimal instance $d=2,k=3,T=1$: $X_i=\{0,1\}$, $F=\mathbf1_{x\ne y}$,
$Z_{\{0,1\}}=\tfrac12$, $Z_{\{0,1,2\}}=0$. Exact enumeration
(`run_log.txt` §1): $d=2,T=1,2,3$ and $d=3,T=1,2$ all give ratios
$[1,\dots]$ ending in $0$ at $m=d$, with $\log U_{2,d(p+1)}<0\le(p+1)\log2$
and $U_{2k,kp}\le10^{-17}\le2^{kp}$.

**Corollaries.**
(a) Literal M′′ (all $d\ge2$) false; literal PIVOT′ false for all $d<k$
($\Lambda_{d+1}=\infty$). In particular R4 §7's "$d_0\ge2$ constant,
conditional on M′′" cannot be discharged at $a<1$ by any size hypothesis:
$|X_i|=d|T|$ arbitrary via $T$ (e.g. $|T|=m_{\min}$) still refutes.
(b) $d=1$ subsumed: $[1]\times T$, $F\equiv0$, Row$_1$ ($0\ge0$) ✓, ratio $0$
for $k\ge2$ (also spike PIVOT §5.1). Necessity of $d\ge2$ is far from
sufficient; literal threshold is $d\ge k$.
(c) Why R3/R4 missed it: their collision family uses
$F=b\mathbf1_{x\ne y}$, $b=M/(M-1)$, so $EF=1$ and $B=b>1$; G2k then forces
$M\gtrsim2.88k$ (collapsed-row term $b^{rs}M^{1-r-s}$). Rescaling to Row
equality ($F\mapsto(1-1/d)F$ at $M=d$ gives exactly $\mathbf1_{x\ne y}$)
removes the $b^{rs}$ boost and G2k becomes vacuous. PIVOT′ hypotheses allow
$EF=1-1/d$; the frozen application has $EF\approx1$ only because
$d=9216k^2\gg k$.

### 3.2 Boundary $d\ge k$: quotient saturates sharp bound [Paper proof]

For $d\ge k$, quotient family: $\text{ratio}_m=1-m/d$ ($m<k$),
$\Lambda_m=\sum_{t<m}-\log(1-t/d)$. Claim $\Lambda_m\le4m^2/d$ for $m\le d$:
if $m\le d/2$, $-\log(1-u)\le2u$ for $u\le1/2$ gives
$\Lambda_m\le\sum_{t<m}2t/d\le m^2/d$; if $m>d/2$,
$\Lambda_m\le\Lambda_d=-\log(d!/d^d)\le d\le4m^2/d$ using $d!\ge(d/e)^d$
(Stirling lower bound). Numerics §1: $\Lambda_k/(k^2/d)=0.75$–$0.95$ at
$d=k=8,16,64$; $\max_m(-\log\text{ratio}_m)/m\le0.30$. And per-step
$-\log(1-m/d)/m\le C$ absolute for $m<d$ (split $m\le d/2$ / $m>d/2$:
$\log d\le m$). So quotient is extremal ($\Theta(k^2/d)$) but not a
counterexample when $d\ge k$ — threshold $d\asymp k$ is exact for this family.

### 3.3 $B\le1$ subcase of M′′$_{d\ge k}$: proved pointwise [Paper proof]

Assume $0\le F_{ij}\le1$ for all edges and Row$_d$. For any $A$ with
$m=|A|<d$ and any $w,y$: $\prod_i a_i\ge1-\sum_i(1-a_i)$ for $a_i\in[0,1]$
(induction on $m$). Hence for every $w$,
$$H_{A,j_0}(w)=E_y\prod_iF_{ij_0}(w_i,y)\ge1-\sum_iE_y(1-F_{ij_0}(w_i,y))\ge1-m/d,$$
using Row$_d$ pointwise in $w_i$. If $d\ge k$ then $m\le k-1\le d-1$ (if
$d=k$, $1-m/d\ge1/d>0$), and $-\log(1-m/d)\le Cm$ for absolute $C$ by the
§3.2 split ($m\le d/2$: $-\log(1-u)\le2u$; $m>d/2$: $-\log(1-m/d)\le\log d\le m$).
Telescoping: $Z_I\ge\prod_{t<|I|}(1-t/d)\ge\exp(-O(|I|^2/d))$ for $d\ge k$.
Quotient shows $1-m/d$ pointwise is best possible. Note this proof uses
**no** C2/G2k (vacuous at $B\le1$) and no $\mu_A$ averaging — the failure for
$d<k$ is exactly the union bound going negative at $m=d$, and quotient
realises failure. For $B>1$ the truncation $F\wedge1$ destroys compensation
($\mathfrak B/0$: $E(F\wedge1)=1/\mathfrak B$ while $EF=1$), so §3.3 does
not extend naively; see §4.4.

---

## 4. Induction attempt via ANOVA/Gram-diagonal; exact blocked steps

### 4.1 Product-lemma sufficient condition (what marginals would need)

Joint space $(W,Y)$, $W\sim\mu_A$, $Y$ uniform independent,
$C_i=F_{ij_0}(W_i,Y)$, $m=|A|$. Truncated $\phi(c)=\max(\log c,-\log2)$
satisfies $\phi(c)\ge(c-1)-2(c-1)^2-2\mathbf1_{c<1/2}$ (Taylor on
$c\ge1/2$ as PIVOT §4.3). Standard consequence (PIVOT §4.3 argument): if
$\sum_iq_i\le1/2$ where $q_i=P(C_i<1/2)$, then
$$\log E\prod C_i\;\ge\;-O\Big(\sum_i\big(1/d+E(C_i-1)^2+q_i\big)\Big). \tag{2}$$
$EC_i\ge1-1/d$ holds (Row pointwise in $W_i$). So marginal sufficient
condition for M′′ is $\sum_i[E(C_i-1)^2+q_i]=O(m)$. PIVOT §4.3 route
(Chebyshev $q_i\le4\sigma_i^2$) needs $\sum\sigma_i^2=O(m)$ **and**
$\sum q_i\le1/2$.

### 4.2 Marginal-variance invariants are false, and cannot detect loss

Candidate invariants and their status (all [Paper proof] on families;
script §6):
```
(I-V1) Σ_i Var(C_i) ≤ C m/d^2        FALSE: quotient Var_i=(1/d)(1-1/d) (ratio to 1/d^2 is d-1);
                                      random-sign Var_i=ε^2; B/0 Var_i≈𝔅-1. All pass tests (quotient any d,k;
                                      others M->∞ regime R4 §2).
(I-V2) Σ_i Var(C_i) = O(m) absolute  FALSE as absolute: 𝔅/0 with 𝔅=e^L large (admissible: choose M huge,
                                      p for B=𝔅) has Var_i≈𝔅-1 -> ∞, ratio->1.
(I-V3) product-lemma bound (2)      FALSE as implication: quotient at m=d has ΣVar=1-1/d, Σ(1/d)=1,
                                      EC_i=1-1/d, yet E∏C_i=0. Hypothesis Σq_i≤1/2 fails: q_i=1/d,
                                      Σq_i=1, bad events {Y1=W_{i1}} disjoint covering Y.
```
Quotient vs $\mathfrak B/0$ is decisive: marginal second moments do not
monotone-control $\log E\prod C_i$ in either direction. The loss mechanism
in quotient is **coverage**: $\bigcup_i\{C_i=0\}$ has probability $1$ because
bad events are disjoint (maximal negative correlation). Pairwise:
$P(C_i{<}\tfrac12,C_j{<}\tfrac12)=0$ while $q_iq_j=1/d^2$; covariance
$=-1/d^2$. Inclusion–exclusion / ANOVA pair terms are exactly the Gram
quantities below; at $m=d$ they sum to $m^2/d^2\approx1$, i.e. $\Theta(1)$
loss in $\log P(\text{Good})$, and here loss is infinite (Good prob $0$).
Any induction whose invariant is a bound on marginal variances/moments
under $\mu_A$ alone is therefore refuted as a proof strategy for literal
M′′, not merely incomplete.

### 4.3 Gram-diagonal: R4 form false; corrected form tested, still insufficient for $d<k$

ANOVA expansion of $E\prod C_i-1=\sum_{S\ne\emptyset}E\prod_{i\in S}(C_i-1)$
pair terms ($|S|=2$) under $\mu_A\otimes$unif involve, for fixed $Y$,
$\mathrm{Cov}_{\mu_A}(F_{ij_0}(W_i,Y),F_{jj_0}(W_j,Y))$, bounded via
$\sigma_1(J_{ij_0})\sigma_1(J_{jj_0})$ times $\mu_A$-correlation of
$(W_i,W_j)$; $\mu_A$-correlation in turn expands over internal edges $J_{jk}$
($\sigma_1(J_{jk})\le12/\sqrt d$ by `gram_shortcut`) contracted against
diagonal Gram products $E_x[\mathrm{Gram}_{ij}(x,x)\mathrm{Gram}_{ik}(x,x)]$
(R4 §4). Missing inequality as stated there:
$\sigma_1(J_{jk})^2E_x[\mathrm{Gram}_{ij}(x,x)\mathrm{Gram}_{ik}(x,x)]\le C/k^2$.
**False** [Paper proof on families, script §6]:
- Spike ($d<k$): $\sigma_1(J)^2=E(f-1)^2\approx1/d^2$ (non-spike value
  $1-1/d$), $E_x\mathrm{Gram}^2=E f^4\approx1$: LHS $\approx1/d^2\gg1/k^2$.
- Partition ($g_i(y)$, $q\approx(\log2)/(2k)$ maximal under G2k):
  $\sigma_1(J)^2=q/(1-q)\approx1/k$, Gram product $\approx1$: LHS $\approx1/k\gg1/k^2$
  (also $\gg1/d^2$ when $d\gg\sqrt k$, e.g. $d=k$: LHS $1/k$ vs $1/d^2=1/k^2$).
Corrected candidate consistent with all families:
$\sigma_1(J_{jk})^2E_x[\mathrm{Gram}_{ij}\mathrm{Gram}_{ik}]\le C(1/d^2+1/k)$.
Table (script §6): spike $1/d^2$ (sharp), quotient $(1/d^2)(1-1/d)^2$,
partition $\approx1/k$ (sharp), tensor $\lesssim1/(kd)$, scaled collision
$\approx1/M^2$, random-sign/$\mathfrak B/0\to0$ as $M\to\infty$ in test-passing
regime ($\sigma_1^2\sim\mathrm{Var}(\text{entry})/M$). **Unproved** in general.
Crucially, even granting corrected form, literal M′′ for $d<k$ does not
follow: quotient satisfies it with room ($1/d^2$) yet ratio $=0$ at $m=d$;
pair-covariance sum $m^2(1/d^2+1/k)$ at $m=d$ is $\Theta(1)$, compatible
with $P(\text{Good})=0$. For $d\ge k$, $m^2(1/d^2+1/k)\le m^2/k\le m$
($m\le k$), consistent with per-step loss $O(m)$ — but higher ANOVA orders
($|S|\ge3$) and exponential resummation (pair-truncated expansion of
$\prod(1+a_i)$ is useless when $m/d\gg1$, cf. §4.5) remain uncontrolled.

### 4.4 Bootstrap with ratio itself: circularity exact step

Candidate invariant (task): assume ratio bounds for $|A|\le m$, prove for
$m{+}1$ using Gram-diagonal transfer. Transfer needed (R4 §4, restated):
for $g_i(x)=E_y(F_{ij_0}(x,y)-1)^2$ (and bad-event indicators),
$E_{\mu_A}g_i(W_i)=E_{\rm unif}[d_i g_i]$; Cauchy–Schwarz needs
$\|d_i\|_2$ or $\|g_i\|_{2}$ under uniform. $\|d_i\|_2$ for $A\cup\{i\}$ is
itself a ratio-type quantity for the doubled graph with squared kernels
$F^2$ (replica: $\|d_i^{(A\cup i)}\|_2^2=Z^{(2)}_{A\cup i}/Z_{A\cup i}^2$),
and $F^2$ does not pass G2k ($\mathfrak B/0$: exactly the
$\|q_A\|_2^2\approx\mathfrak B^{\binom m2}$ blowup, R4 §4). Ratio bootstrap
gives $Z_A\ge e^{-Cm^2/2}$ (lower only); transfer needs **upper** control
of densities, which lower ratios do not supply (quotient at $m=d$:
$\|q_A\|_2^2=d^d/d!\approx e^d/\sqrt{2\pi d}$ — moderate, yet ratio $0$;
$\mathfrak B/0$: $\|q_A\|_2^2$ astronomically large, yet ratio $\approx1$).
Growth comparison: accumulated bootstrap factor $e^{O(m^2)}$ vs Gram gains
$e^{-O(m^2/d)}$ per pair-sum — for $d=k^a$, $a<2$, loss exponent dominates
gain exponent, so no choice of constants closes the loop for $a<1$; at
$a\ge1$ exponents are comparable ($m^2/d\le m$) but the transfer inequality
itself is exactly M2 for $A\cup\{i\}$ (R4 §4 circularity), unproved.
**Blocked step (exact):** $E_{\mu_A\otimes\mu_A}\Psi\le C\,(E_{\mu_A}\bar\Phi)^2$
analyser's form, i.e. replacing uniform pairs $(W,W')$ by $\mu_A$-tilted
pairs in $E\Psi$ ($=\|d_i\|_2^2\,r^2$), without $\|q_A\|_2$. For $d<k$ this
step is not just unproved but false in consequence (quotient: all uniform
quantities $O(1)$, tilted ratio $0$).

### 4.5 What survives for $d\ge k$

$B\le1$ proved (§3.3). General $B$, $d\ge k$: spike/tensor/collision/
partition/random-sign/$\mathfrak B/0$ all satisfy M′′ with loss
$\le-\log(1-1/d)$ per step $\approx1/d$ or $O(1)$ total (§5); new searches
§5.3–5.5 find no violation. Proof would need (i) corrected Gram-diagonal
$C(1/d^2+1/k)$, (ii) non-perturbative resummation of ANOVA/product
($\exp$ of cumulants, controlling $\bigcup$bad via pairwise+ terms, not
marginal Var), (iii) transfer avoiding $\|q_A\|_2$ (leaf contractions only).
None completed here. **Status: M′′$_{d\ge k}$ open at transfer+resummation.**

---

## 5. Extremal families and counterexample search

Loss $=\sup_m(-\log\text{ratio}_m)/m$ over insertions $[m]\to[m+1]$.
"M′′?" means ratio $\ge e^{-Cm}$ for some absolute $C$ (loss bounded).

| Family | Tests | $\Lambda_k$ | loss/step | M′′? |
|---|---|---|---|---|
| **Quotient** $F=\mathbf1_{x_1\ne y_1}$, $X=[d]\times T$ (§3) | Row equality; C2/G2k vacuous ($B{=}1$) | $\infty$ if $k>d$; $O(k^2/d)$ if $d\ge k$ | $\infty$ at $m=d$ if $k>d$; $\le0.3$ if $d\ge k$ | **REFUTED $d<k$; ✓ $d\ge k$** |
| Spike left (PIVOT §5.1) | $\log M\gtrsim kpL$ | $k^2/(2d)(1{+}o1)$; $d{=}1$: $\Theta(k^3L^2)$ | $\approx-\log(1-1/d)$ (script §2: $0.693$ at $d{=}2$, $0.0158$ at $d{=}64$) | ✓ all $d\ge2$ (incl. $d<k$); ✗ $d=1$ |
| Tensor two-value (R4 §3.2) | none ($B{=}1$) | $\Theta(k^2/d)$ | $\approx1/(2d)$ (script §2) | ✓ all $d\ge2$ (M2 fails $d<k$, M′′ holds) |
| Scaled collision $b\mathbf1_{x\ne y}$ (R4 §5.2) | $M\gtrsim\max(1.44d,2.88k)$ | $\Theta(\min(k,k^3/d^2))$ | $O(k/M^2)$ | ✓ (quotient $b{=}1$ is the $d<k$ killer they rescaled away) |
| Partition $g_i(y)$ (R4 §5) | $q\lesssim(\log2)/(2k)$ (G2k) | $\Theta(\min(k,k^3/d^2))$ | $H=(1-mq)(1-q)^{-m}\ge e^{-O(1)}$ | ✓ |
| Random-sign / $\mathfrak B0$ (R4 §2) | $M\to\infty$ regime | $\approx0$ | $\to0$ as $M\to\infty$ | ✓ (Lemma M fails, M′′ holds) |
| **N2 concentrate-then-kill** (§5.3) | exact both edge types | — | no passing combo beats loss $O(1)$; full-cover $\rho{=}1$ fails cross G2k | no refutation |
| **N3 hierarchical** (§5.4) | exact (factorised) | — | same barrier additive over coords | no refutation |
| **N4 Potts+kill** (§5.5) | exact (partitions/compositions) | — | loss $\to0$ as $M$ grows in passing regime | no refutation |

Spike at $d=1$ and quotient at $d=1$ both give $\Lambda=\infty$/$0$ ratio:
$d\ge2$ necessary, $d\ge k$ necessary (literal), §3.

### 5.3 N2 concentrate-then-kill [Numerical + Paper proof of barrier]

Internal edges reward $S\times S$ by $\theta$ ($P(S)=\alpha$); cross edges
kill $S\times E_i$ ($E_i$ disjoint chunks, $|E_i|/|Y|=q=\rho/m$), value
$v=1/(1-q)$ off chunk (Row$_{\rm cross}=1$). $H_t=(1-tq)_+v^t$, $t$=#bad.
Exact grid search over $(k,d,\rho,\alpha,\theta)$ with both edge types'
$U_{2,s}$ (2-type Gram) and $U_{2k,kp}$ (binomial sums) computed exactly
(`pinned.py` §3 at $\rho=1$: $0/288$ passing — cross G2k alone kills full
cover; `search.py` Search A, $216$ combos at $\rho\in\{0.3,0.9,1.0\}$:
$24$ passing, best passing loss $0.00343$ ($k{=}4,d{=}2,\rho{=}0.3,
\alpha{=}0.5,\theta{=}1.05$, ratio $0.990$); best overall (test-failing)
loss $0.454$ at $\rho{=}1,\theta{=}2$ with G2k excess $\ge+5578$ internal.
Barrier
[Paper proof]: internal G2k necessary term ($u=r,v=s$):
$rs\log\theta-(r+s)\log(1/\alpha)\le kp\log2$, i.e.
$\log\theta\le\log(1/\alpha)(1/(2k)+1/(kp))+(\log2)/(2k)$;
$S^m$-dominance over $S^{m-1}$ needs $(m-1)\log\theta\gtrsim\log(1/\alpha)$;
since $m-1\le k-1<2k$, incompatible unless $\log(1/\alpha)=O(1)$ with
$\theta\approx1$ (no concentration). Cross at $\rho<1$: $H_t\ge H_m\approx
(1-\rho)e^\rho>0$ for all $t$ (log $H$ decreasing in $t$), so ratio
$\ge(1-\rho)e^\rho$ even under full concentration; at $\rho=1$ cross G2k
term $u=r$ gives $\log U\gtrsim s(r-1)(-\log(1-q))+r\log\alpha\approx
2kp+r\log\alpha$, forcing $\log(1/\alpha)\gtrsim0.65p$, incompatible with
internal dominance for $p\gtrsim3k\log_2(4B)$. Tensorising over coordinates
(N3) adds both sides linearly — same LP, no escape.

### 5.4 N3 hierarchical spike-in-spike [Numerical]

Product of two N2 coordinates (bad iff both spike): internal log-moments
additive, cross $\alpha_{12}=\alpha_1\alpha_2$. Grid (`search.py` Search B,
$12$ combos incl. asymmetric $(\alpha,\theta)$ pairs): $0$ passing, best
overall loss $0.0116$ (ratio $0.944$) even ignoring tests. Hierarchical
nesting does not change LP ratios
(coefficients $rs$ vs $\binom m2$ per coordinate).

### 5.5 N4 correlated reuse (Potts) [Numerical]

Internal $\theta$ on equality (common value reused across insertions),
cross bad only at $x_0$ with chunks. Ratio via set-partition sums (exact,
$M$ up to $1024$); internal UG via occupancy histograms (`search.py`
Search C, $k{=}6$): $18$ of $32$ combos pass internal G2k (e.g. $M{=}16,
\theta{=}1.1$; $M{=}256,\theta\le1.5$), all with loss $\le0.0006$,
ratio $\ge0.997$; failing combos have excess $\ge+17$ growing with
$\theta$. Passing regime requires $\log M\gtrsim2k\log\theta$ (necessary
term $M^{1-r-s}\theta^{rs}$), under which $\mu_A(\text{all }x_0)\le1/M$
× diagonal mass $\to$ small; loss $\to0$. Reuse pattern that *does* kill is
quotient disequality (pairwise distinct first coordinates), not equality
concentration — disequality needs no $\theta$ boost and no $v$ compensation.

### 5.6 Correlated rows across insertions — why quotient is the extremal reuse

Same spike location reused = Potts (equality) — G2k-suppressed above.
Opposite reuse — same *value set* $[d]$ reused with pairwise disequality —
needs no concentration at all: $\mu_A$ is uniform over injective first
coordinates (marginals exactly uniform, $\|d_i\|_2=1$, $\|d_i-1\|_2=0$ on
quotient coordinate marginals!), yet next insertion is impossible.
This is the sharpest possible failure of "averaged pinned" hopes: every
pinned marginal is perfect, joint insertion still $0$. Any proof of
M′′$_{d\ge k}$ must use $d\ge k$ essentially (pigeonhole room), not merely
marginal pinned bounds.

---

## 6. Conditional downstream assembly (corrected)

**Theorem (conditional) [Paper proof].** *Assume M′′$_{\rm all}$ (resp.
M′′$_{\rm chain}$ for $[k]$) at parameters $(k,d,p,B)$ with $d\ge2$ and
M′′-constant $C$ satisfying $C\le4L$ (e.g. $C\le10^4$ as in PIVOT §3;
$L=4000H\ge4\times10^4$ in 569 parameters, so $4L\ge1.6\times10^5$).
Then $\Lambda_k\le Ck(k-1)/2$ and $(\star)$ $\Lambda_k<2Lk^2-2\log k$
holds for $k\ge9216$, with `mmin` $=\lceil e^{4k^2L}\rceil$ unchanged
(PIVOT §3 tolerance; carrier slack $|Bf|\ge e^{6k^2L}$ tolerates raising
`mmin` by $e^{\Lambda'}$, $\Lambda'\lesssim k^2L$, as further room).
A proof of M′′ delivering only $C\gg L$ would not suffice downstream
without enlarging $L$ throughout 569. Replacing $2^{-k}$ by $e^{-\Lambda_k}$ in `Dom438/hZ/hdom`
(`Sub440Config:51,350`; `Sub569Terminal:45,64`) leaves
`config438_of_count` verbatim. With THRESHOLD arithmetic ($d_0=k^a$, steps
$\sim k^a$, G2k fresh $k^8$ unchanged, radius $k^{a+1}$): $E=2a+9$.*

Status of hypotheses:
- Literal M′′$_{\rm all}$ ($d\ge2$, all $X_i$): **false** (§3). Theorem
  vacuous at $a<1$; R4 §7 "$d_0\ge2$ constant" claim must be withdrawn as
  conditional-on-false-premise for literal reading.
- M′′$_{d\ge k}$ ($a\ge1$): open (§4.5). Conditional $E=2a+9$, $a\ge1$,
  infimum $E=11$ ($a\to1^+$; at $a=1$, $d=k$, quotient saturates
  $\Lambda\approx k^2/d=k$). Barriers: spike/tensor force
  $\Lambda\ge\Theta(k^2/d)$ (sharp, §5), quotient forces same at $d\ge k$.
- M′′$_{\rm sized}$ ($|X_i|\ge k$ or $\ge m_{\min}$): **still false** for
  $d<k$ (quotient with $|T|$ large, §3.1). Size is not the missing hypothesis.
- M′′$_{\rm kernel455}$: restriction to application kernels
  $F_{ij}(x,y)=\gamma_j^{-1}\mathbf1_{x+y\in W_j}$ on parts
  $X'_i\subseteq\mathbb Z_N$ (`Sub457:289–292`; parts satisfy
  $|X'_i|\ge m_{\min}$ in 569 via Kept/`hsize_term`, `Sub569Step:517`,
  fed to `terminal569` at `Sub569Step:691–692`). Quotient kernels are not
  sum-form (condition $x_1\ne y_1$ is not a function of $x+y$), so §3 does
  not refute this restriction. **Not proved here; named hypothesis.**
  Conditional on it: $E=2a+9$ for every $a>0$, infimum $E=9$ ($a\to0^+$,
  $d_0\ge2$), $E=12$ at $a=3/2$, $11$ at $a\to1^+$. Establishing/refuting
  M′′$_{\rm kernel455}$ for $d<k$ is the remaining route to $E<11$;
  it must use sum-form/additive structure beyond Row/C2/G2k per edge.

**Necessity summary.** $d=1$: spike + quotient both refute. $1<d<k$:
quotient refutes literal/sized M′′ and PIVOT′. $d\ge k$: literal M′′ open,
$B\le1$ proved, sharp $\Lambda=\Theta(k^2/d)$ forced by spike/tensor/quotient.
No $a>0$ excluded by families *within* their valid regimes; $a<1$ excluded
for literal PIVOT′ by quotient.

**Unconditional: $a=2$, $E=13$ (frozen).**

---

## 7. Experiment record

- **ID/date/track:** 2026-12-15-round5-pinned-01 / R5-B.
- **Claim tested:** M′′ (per-insertion ratio $E_{\mu_A}H\ge e^{-C|A|}$)
  as sufficient/equivalent step for PIVOT′ $\Lambda=O(k^2/d)$ / downstream
  $\Lambda=O(k^2)$, all $d=k^a$, $a>0$; ANOVA/Gram-diagonal induction with
  $\sum\mathrm{Var}$ invariant.
- **Method:** verbatim Lean definitions (§1); equivalence analysis (§2);
  quotient-collision construction with exact test verification (§3);
  $B\le1$ union-bound proof (§3.3); product-lemma/Var/Gram-diagonal
  analysis with family counterexamples (§4); exact finite searches
  N2/N3/N4 (§5, scripts).
- **Reproduce:** `python scripts/pinned.py`; `python scripts/search.py`
  (Python 3.11.9, stdlib only, deterministic; output `results/run_log.txt`).
- **Verdict:** M′′ **refuted** (literal and sized, $d<k$: quotient family,
  ratio $0$ at $|A|=d$); M′′$_{d\ge k}$ **open** at transfer+resummation
  step (§4.4–4.5), $B\le1$ subcase proved; Gram-diagonal $C/k^2$ form
  **refuted** (spike/partition), corrected $C(1/d^2+1/k)$ consistent,
  unproved. Conditional downstream $E=2a+9$ ($a\ge1$ literal-restricted,
  infimum $11$; $a>0$ infimum $9$ only under kernel455-form hypothesis).
- **Evidence:** this file; `scripts/pinned.py`, `scripts/search.py`,
  `results/run_log.txt` (SHA-256 in `EXPERIMENT.md`).
- **Failed steps (precise):** (i) R4 equivalence phrasing (§2 (iv)–(vi));
  (ii) $\sum\mathrm{Var}\le Cm/d^2$ and $O(m)$ absolute (§4.2);
  (iii) Gram-diagonal $\le C/k^2$ (§4.3); (iv) ratio-bootstrap transfer
  (§4.4); (v) sized-$X_i$ rescue (§3.1, quotient $\times T$).
- **Next step:** prove/refute M′′$_{d\ge k}$ for general $B$ (transfer +
  resummation, §4.5); or prove/refute M′′$_{\rm kernel455}$ for $d<k$
  (needs additive sum-form input; quotient CSP analogue on $\mathbb Z_N$
  parts); or find $d\ge k$ family with loss $\omega(1)$/step.

Label summary: §1 [Lean-checked] definitions; §2–3, §6 implications
[Paper proof]; §3.1 refutation [Paper proof] + [Numerical] enumeration;
§4.2–4.3 family computations [Paper proof]/analytic table [Numerical];
§4.4–4.5 open gaps named; §5 searches [Numerical] exact on finite models
with stated grids; M′′$_{d\ge k}$/kernel455 conditional where stated.
