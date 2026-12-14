# Conditioning the centred moments in Erdős–Moser

> **Supersedes pointer (2026-12-05).** The opening status and the old
> Section 2 endpoint-cost tables below are historical; retain them as part
> of the record, but do not use them to justify the corrected `1/13`
> endpoint. The current internal conventional synthesis is
> [luna_1_13_integrated_audit_2026-12-05.md](luna_1_13_integrated_audit_2026-12-05.md),
> with its separate check in
> [luna_1_13_referee_2026-12-05.md](luna_1_13_referee_2026-12-05.md).
> It uses a sampler proved in that synthesis plus the cited published
> Beker v2, SSV, and Schoen–Sisask inputs. The synthesis is not published or
> externally reviewed and is not a full Lean proof; the internally audited
> [1/15 synthesis](luna_1_15_integrated_proof_2026-12-04.md) remains a
> fallback. The published unconditional baseline and the open
> square-root-order goal are unchanged.

**Status: internal candidate, not a verified theorem.** Section 1 gives a
self-contained two-moment graph-counting lemma. The global conclusion below
is conditional on the local density-increment accounting and configuration
transfer in Section 2 and its cited notes; these have not been independently
closed into a publication-ready proof. If those dependencies are valid, the
route would give, for unrestricted finite real hosts,
\[
 g(n)\gg \frac{(\log n)^{1+1/13}}{(\log\log n)^{22/13}}.
\tag{1}
\]
The change from the [relative almost-periodicity bound](relative_periods_configuration_bound.md)
is in the graph count. An error term involving two centred factors
uses a moment of order $k\log(2/\alpha)$ on their source variables
and a moment of order $k^2\log(2/\alpha)$ on the other variables.
The larger moment is still used on the uncentred grid factors.
This saves a factor of $k^2$ in the dominant rank budget.

## 1. A graph-count lemma with two moment orders

Consider the ordered complete graph on $k\ge3$ variables, with
independent uniform measures on their finite domains. For each edge
$e=(i,j)$, $i<j$, let $f_e(x_i,x_j)\in\{0,1\}$ have mean
$\beta_e\ge\alpha_*>0$. Write $F_e=f_e/\beta_e$,
$D_e(x_i)=\mathbb E_{x_j}F_e(x_i,x_j)$, and $J_e=F_e-D_e$. Let
\[
 L_* = \log(2/\alpha_*),\quad P=2\lceil C_0 k L_*\rceil,\quad
 P_0=kP,\quad R=2\lceil5k\log(2k)\rceil,\quad
 \theta=1/(100k),
\]
where $C_0$ is a sufficiently large absolute constant. In the grid
norm notation of [Filmus–Hatami–Hosseini–Kelman, §2](https://arxiv.org/html/2311.12248v5),
either the normalized clique count is at least $4^{-(k-1)}$, or
one of the following holds on some edge:

- **D:** $\|D_e-1\|_{P}\ge d_0(k)/k$ for any chosen
  $0<d_0(k)\le1/8$;
- **G:** $\|F_e\|_{U(R,P_0)}\ge1+\theta$;
- **C:** $\|J_e\|_{U(2,P)}^2\ge c_*k^{-2}$.

Here $c_*>0$ is a sufficiently small absolute constant. The degree
and centred tests use $P$, not $P_0$. The D threshold is parameterized by
$d_0(k)$ only to expose the full dense range; the counting proof below remains
valid for any choice $d_0(k)\le1/8$ because its row-degree tail is then at
most $(4d_0(k))^P\le2^{-P}$. The global local-increment accounting in §2
uses the fixed choice $d_0=1/8$; the $k$-dependent choice is only used for
the endpoint subcase in §1.10.

For a nonnegative kernel $K$, these grid norms are monotone separately in
their dimensions. Indeed, if
$M_{r,p}=\mathbb E_{x_1,\ldots,x_r,y_1,\ldots,y_p}\prod_{a,b}K(x_a,y_b)$,
then
\[
\|K\|_{U(r,p)}
=\left\|\mathbb E_y\prod_{a=1}^rK(x_a,y)\right\|_{L^p(X^r)}^{1/r}
=\left\|\mathbb E_x\prod_{b=1}^pK(x,y_b)\right\|_{L^r(Y^p)}^{1/p}.
\]
Monotonicity of ordinary $L^q$ norms proves the claim. Thus failure of G
controls all smaller grid dimensions used below; in particular it controls
$\|D_e\|_{P_0}=\|F_e\|_{U(1,P_0)}$ and $\|F_e\|_{U(4,P)}$.

### 1.1 Upper counts when G fails

Assume G fails on every edge. The normalized count on **any induced
subset** of the variables is at most $C_1^k$ for an absolute $C_1$.
Indeed, add its vertices in the inherited order. When adding a
sink $y$ with incoming edges indexed by $h$, put
$T_0(\boldsymbol x)=\mathbb E_y\prod_hF_h(x_h,y)$. Expand its
$P_0$th moment using $P_0$ independent copies of $y$. After
averaging each source separately, Hölder with exponent $R$ on
each source factor gives
\[
 \|T_0\|_{P_0}\le\prod_h\|F_h\|_{U(R,P_0)}\le(1+\theta)^k.
\]
The remaining Hölder weight goes on the constant function $1$.
Let $Q$ be the normalized edge product on the old variables and
$A_*=\alpha_*^{-\binom k2}$. By $0\le Q\le A_*$,
\[
 \mathbb E[QT_0]\le A_*^{1/P_0}(\mathbb E Q)^{1-1/P_0}(1+\theta)^k
 \le C_1\max(1,\mathbb E Q).
\]
Induction proves the asserted upper bound. This did not require
either D or C to fail, and it applies to the old graph after
deleting any source variables, not only to prefixes.

### 1.2 The lower count and the row degrees

Assume none of D, G, C holds. Prove by induction that the count on
the first $j$ variables is at least $4^{-(j-1)}$. The base $j=1$
is immediate. Add a new sink $y$ with $\ell=j-1$ incoming edges, and
let $Q$ again be the old normalized product. Its mean is at least
$4^{-(j-2)}$. For a set of one or two specified source variables
$X$, let $Z$ denote the other old variables, and decompose
\[
 Q(X,Z)=Q_0(Z)Q_1(X,Z),\qquad 0\le Q_1\le\alpha_*^{-2k},
\]
where $Q_0$ is the old product on the induced graph after deleting
$X$. By §1.1,
\[
 \mathbb E Q_0/\mathbb E Q\le C_2^k. \tag{2}
\]

For an event $E$ depending on one incoming source, use the
one-variable decomposition and its stronger $Q_1\le\alpha_*^{-k}$.
Independence of $1_E(X)$ and $Q_0(Z)$ gives
\[
 \mathbb E[Q1_E]/\mathbb E Q\le\alpha_*^{-k}C_2^k\mathbb P(E).
\]
By failure of D, the event $D_h(x_h)<1-1/(4k)$ has unweighted
probability at most $(4d_0)^P\leq2^{-P}$. The union over all incoming edges has
probability less than $1/4$ under the measure with weight
$Q/\mathbb E Q$, by the choice of $C_0$. Away from this union the
product of degrees is at least $(1-1/(4k))^k\ge3/4$. The count with
the sink split into independent copies is thus at least
$(9/16)\mathbb E Q$.

### 1.3 The two-moment estimate for a centred summand

The same two telescopings as in the [sink-splitting note](sink_split_configuration_bound.md)
give
\[
 \mathbb E_y\prod_{h=1}^{\ell}F_h-\prod_{h=1}^{\ell}D_h
 =\sum_{1\le i<j'\le\ell}
  \mathbb E_y\left[J_i J_{j'}\prod_{h<j',\ h\ne i}D_h
                              \prod_{h>j'}F_h\right]. \tag{3}
\]
In the first telescoping the term with just one centred factor and
all other factors equal to row degrees vanishes after averaging
over $y$; the second telescoping supplies the second centred factor.

Fix a summand $T(X,Z)$ in (3), with $X=(x_i,x_{j'})$ the two
centred-source variables. Put
$H(Z)=(\mathbb E_X|T(X,Z)|^P)^{1/P}$ and $U(Z)=\mathbb E_X Q_1(X,Z)$.
Conditional Hölder in $X$ gives
\[
 |\mathbb E[QT]|\le\alpha_*^{-2k/P}\mathbb E_Z[W(Z)H(Z)],\qquad
 W=Q_0U^{1-1/P}.
\]
Hölder (or weighted Jensen) gives
\[
 \mathbb E_Z W\le (\mathbb E Q)^{1-1/P}(\mathbb E Q_0)^{1/P}
 \le C_3\mathbb E Q
\]
by (2). Also $0\le W\le A_*$: the factors in $Q_0$ and $Q_1$
partition the old edges, and the power $1-1/P$ cannot increase
the bound $\alpha_*^{-e_1}\ge1$ for $U$. Thus
\[
 \|W\|_{P_0/(P_0-1)}\le A_*^{1/P_0}(C_3\mathbb E Q)^{1-1/P_0}
 \ll\mathbb E Q,
\]
where the lower induction hypothesis on $\mathbb E Q$ is used.
The inner factor $\alpha_*^{-2k/P}$ is bounded. Consequently
\[
 |\mathbb E[QT]|\ll (\mathbb E Q)\|H\|_{P_0}. \tag{4}
\]

To bound $\|H\|_{P_0}$, use that $P$ is even and $P_0=kP$.
Expand $\mathbb E_Z(\mathbb E_X T^P)^k$ using $k$ independent copies
of $X$ and an array $(y_{b,a})_{1\le b\le k,\,1\le a\le P}$ of
independent sink variables. A centred factor $J_h$ therefore gives
\[
 V_h=\prod_{b=1}^k u_h(y_{b,1},\ldots,y_{b,P}),\qquad
 u_h(\boldsymbol y)=\mathbb E_{x_h}\prod_{a=1}^P J_h(x_h,y_a).
\]
An uncentred factor $K_h=F_h$ or $D_h$ gives
$V_h=\mathbb E_{x_h}\prod_{b,a}K_h(x_h,y_{b,a})$ instead, because
the old variable $x_h$ belongs to the shared $Z$. The expansion
equals $\mathbb E_{\boldsymbol y}\prod_h V_h$. Apply Hölder with
exponents $s,s,R,\ldots,R$, where $s=2+1/\log(2k)$. These are
admissible since $2/s+(\ell-2)/R\le1$.

For each uncentred factor, $\|V_h\|_R^{1/P_0}\le1+\theta$ by G
and monotonicity (for $D_h$, use $\|D_h\|_{P_0}=\|F_h\|_{U(1,P_0)}$).
On a centred factor, independence across the $k$ blocks gives
$\|V_h\|_s^{1/P_0}=\|u_h\|_s^{1/P}$. Let $w$ satisfy
$1/s=w/2+(1-w)/4$. By interpolation, the even-even grid seminorm
triangle inequality, and G,
\[
 \|u_h\|_s^{1/P}
 \le \|J_h\|_{U(2,P)}^w\|J_h\|_{U(4,P)}^{1-w}
 \le \|J_h\|_{U(2,P)}^w (2(1+\theta))^{1-w}.
\]
There are two centred factors, $h=i,j'$. Their **product**, rather than
either factor separately, is what uses the squared C-test:
\[
 \|J_i\|_{U(2,P)}^w\|J_{j'}\|_{U(2,P)}^w
 =\bigl(\|J_i\|_{U(2,P)}^2\|J_{j'}\|_{U(2,P)}^2\bigr)^{w/2}
 \le (c_*k^{-2})^w
\]
when C fails on every edge. The remaining factors from interpolation and
Hölder contribute an absolute constant because
$k\theta=O(1)$ and $1-w=O(1/\log k)$. Thus
$\|H\|_{P_0}\ll(c_*k^{-2})^w$.
Since $1-w=O(1/\log k)$, summing (4) over fewer than $k^2$ terms
costs at most $(1/4)\mathbb E Q$ for $c_*$ small. Subtract this
from the split count $(9/16)\mathbb E Q$ to complete the induction.

### 1.4 A parameter barrier for this two-moment interpolation

This proof cannot reduce the sink moment $R$ below order $k\log k$ merely by
choosing a different Hölder exponent. To make the limitation explicit, let
$s=2+\delta\in(2,4]$ be the exponent on each of the two centred factors,
and use $R$ on the other at most $k-3$ incoming factors. Hölder admissibility
requires
\[
\frac2s+\frac{k-3}{R}\le1,
\qquad\text{hence}\qquad
R\ge\frac{(k-3)(2+\delta)}{\delta}.
\tag{5}
\]
Interpolation between $U(2,P)$ and $U(4,P)$ gives
\[
w=\frac4s-1=1-\frac{2\delta}{2+\delta}.
\]
Under failure of C, each pair term in (4) contributes at most a constant
times $(c_*k^{-2})^w$. The proof sums up to $k^2$ such terms, so the total
factor to absorb is
\[
k^2(c_*k^{-2})^w
=c_*^w k^{2-2w}
=c_*^w k^{4\delta/(2+\delta)}.
\tag{6}
\]
For a fixed absolute $c_*>0$, keeping (6) bounded as $k\to\infty$ forces
$\delta=O(1/\log k)$. Substitution into (5) forces
$R=\Omega(k\log k)$. Taking $\delta\asymp1/\log k$ attains this order,
as in the choice $s=2+1/\log(2k)$ above. Thus a smaller $R$ requires a
different summation of the centred terms (or a $k$-dependent smaller
$c_*$, which worsens the centred-branch increment); it is not obtained by
retuning this interpolation alone. This is only a barrier for the displayed
Hölder-and-termwise-sum argument, not a limitation on other graph-counting
proofs.

### 1.5 Orthogonality in the unweighted, doubly-centred model

There is a genuine way to save one factor of $k$ in the special case where
the source variables remain independent and each centred factor has also
been centred in its source variable. This isolates the exact obstacle in
using an aggregate, rather than termwise, bound.

Let $X_1,\ldots,X_\ell,Y$ be independent uniform finite spaces, and let
$J_i:X_i\times Y\to\mathbb R$ satisfy
\[
\mathbb E_{y\in Y}J_i(x,y)=0\quad\text{for every }x,\qquad
\mathbb E_{x\in X_i}J_i(x,y)=0\quad\text{for every }y.
\tag{7}
\]
For $i<j$, put
\[
K_{ij}(x_i,x_j)=\mathbb E_y J_i(x_i,y)J_j(x_j,y),
\qquad S=\sum_{i<j}K_{ij}(X_i,X_j).
\]
Then distinct summands are orthogonal in $L^2(X_1\times\cdots\times X_\ell)$.
Indeed, disjoint pairs are independent and mean zero; pairs sharing one
index have zero covariance after averaging over either unshared variable,
by the second centering in (7). Therefore
\[
\|S\|_2^2=\sum_{i<j}\|K_{ij}\|_2^2.
\tag{8}
\]
Define
\[
C_i(y,y')=\mathbb E_{x_i}J_i(x_i,y)J_i(x_i,y').
\]
Expanding the square and applying Cauchy--Schwarz gives
\[
\|K_{ij}\|_2^2
=\mathbb E_{y,y'}C_i(y,y')C_j(y,y')
\leq\bigl(\mathbb E C_i^2\,\mathbb E C_j^2\bigr)^{1/2}
=\|J_i\|_{U(2,2)}^2\|J_j\|_{U(2,2)}^2.
\tag{9}
\]
Consequently, if every $\|J_i\|_{U(2,2)}^2\leq c/\ell$, then
\[
\|S\|_2^2\leq\binom\ell2(c/\ell)^2\leq c^2/2.
\tag{10}
\]
Thus a termwise $\ell^2$ sum needs an individual squared grid norm of order
$\ell^{-2}$, whereas this unweighted degenerate sum is controlled with
order $\ell^{-1}$ when measured using the fixed $U(2,2)$ norm. The actual
C test above uses $U(2,P)$ with $P\asymp k$; its high moment can be much
larger, as the Tur\'an calculation in §1.7 demonstrates.

This does **not** yet improve the graph-count lemma above. In its application,
the old-edge weight $Q$ couples the source variables, and the telescoped
pair terms also carry products of $D_h$ and $F_h$ depending on those
variables. Those weights destroy the orthogonality used in (8). Moreover,
the current $J_i=F_i-D_i$ is row-centred but need not satisfy the second
centering in (7). There is, however, a useful automatic $L^2$ control of
that missing column mean under failure of C. For one edge write
\[
 \bar J(y)=\mathbb E_xJ(x,y),\qquad
 K(x,x')=\mathbb E_yJ(x,y)J(x',y).
\]
Then
\[
 \mathbb E_{x,x'}K(x,x')
 =\mathbb E_y\bar J(y)^2=\|\bar J\|_2^2,
 \qquad
 \|J\|_{U(2,P)}^2=\|K\|_P\geq|\mathbb E K|.
\]
The first identity is Fubini; the second follows by expanding the even
grid moment, and the inequality is monotonicity of $L^p$ norms. Thus
failure of C implies
\[
 \|\bar J\|_2^2\leq c_*k^{-2},
 \qquad \|\bar J\|_2\leq\sqrt{c_*}/k.
\tag{11}
\]

**Scope clarification for the candidate above.** The coupling by $Q$ is not
an unproved independence assumption in the displayed $k^{-2}$ C-branch
argument: §1.3 handles it by factoring $Q=Q_0Q_1$, using the induced-subgraph
upper bound (2), and applying conditional Hölder to obtain (4). No source
independence under the $Q$-tilted law is used there. The joint-dependence
obstruction discussed below applies only to the proposed *improvement* that
would aggregate the pair terms and try to raise the C threshold from
$k^{-2}$ to $k^{-1}$; it is not a gap in the base two-moment graph-count
lemma. The overall $(\log n)^{14/13}$ candidate remains conditional on the
local increment and transfer interfaces in §2.

The loss of orthogonality from $Q$ occurs even in the smallest exact model.
Let $X_1=X_2=X_3=Y=\{-1,1\}$ with uniform measure, and set
\[
 J_i(x_i,y)=x_i y\quad(i=1,2,3),\qquad
 K_{12}(x_1,x_2)=x_1x_2,\quad K_{13}(x_1,x_3)=x_1x_3.
\]
Each $J_i$ is centred in both variables, and $K_{12},K_{13}$ are
orthogonal under the independent product measure:
\[
 \mathbb E[K_{12}K_{13}]=\mathbb E[x_2x_3]=0.
\]
Now weight the source variables by the normalized indicator of the old edge
$x_2=x_3$,
\[
 Q(x_2,x_3)=2\mathbf1_{x_2=x_3},\qquad \mathbb E Q=1.
\]
Both weighted means remain zero, but their weighted covariance is maximal:
\[
 \mathbb E[QK_{12}K_{13}]
 =2\mathbb E[\mathbf1_{x_2=x_3}x_2x_3]=1.
\]
Indeed, under the probability measure with density $Q$, $K_{12}=K_{13}$
almost surely. Thus even double centering of the individual kernels does
not justify carrying (8) through an old-edge weight; the dependence of
$Q$ must be controlled by a separate argument. This toy weight is not,
however, a counterexample under failure of G: for the same equality kernel
$F(x,y)=2\mathbf1_{x=y}$ on $\{-1,1\}$, direct enumeration gives
\[
 \|F\|_{U(R,P_0)}
 =2^{1-1/R-1/P_0+1/(RP_0)}.
\]
For the candidate $R\asymp k\log k$ and $P_0\asymp k^2\log k$, this is
close to $2$, far above $1+1/(100k)$. Therefore the example isolates the
failure of a *weight-free* orthogonality argument; an improved aggregate
proof could still exploit G-failure to rule out exactly this concentration.

Here is one precise form of that possible leverage. If $F\geq0$ and
$\|F\|_{U(R,P_0)}\leq1+\theta$, then every nonempty rectangle
$S\times T$ satisfies
\[
 \mathbb E_{S\times T}F
 \leq(1+\theta)\mu_X(S)^{-1/P_0}\mu_Y(T)^{-1/R}.
\tag{12}
\]
Indeed, restrict $F$ to $S\times T$. Monotonicity of the nonnegative grid
norm makes its norm no larger than that of $F$, while the restricted norm
factors as $\mu_X(S)^{1/P_0}\mu_Y(T)^{1/R}$ times the conditional grid
norm on $S\times T$; that conditional norm is at least the conditional
mean. Thus a G-failing old-edge factor cannot concentrate too much mass
on any rectangle whose two sides have controlled logarithmic density.
Writing $h_S=\log(1/\mu_X(S))$ and $h_T=\log(1/\mu_Y(T))$, the explicit
bound is
\[
 \mathbb E_{S\times T}F\leq(1+\theta)e^{h_S/P_0+h_T/R};
\]
when $h_S/P_0+h_T/R\leq1$, its excess over $1$ is
$O(\theta+h_S/P_0+h_T/R)$. The missing aggregate-C step would need to use
this rectangle control on the Gram-factorized pair terms while retaining
the old-edge product $Q$.

The rectangle estimate also gives a genuine cut-norm consequence. If
$0\leq F\leq M$, $\mathbb EF=1$, and $0<\eta\leq1/2$, then
\[
 \|F-1\|_{\square}
 \ll \theta+\eta+\log(2M/\eta)\left(\frac1R+\frac1{P_0}\right),
 \qquad \|F\|_{U(R,P_0)}\leq1+\theta.
\tag{13}
\]
Here $\|H\|_{\square}=\sup_{S,T}|\mathbb E_{x,y}[1_S(x)1_T(y)H(x,y)]|$
is the normalized cut norm. Here is the full partition argument. Put
$\delta=\eta/M$ and
\[
 u=\log(1+\theta)+\log(1/\delta)(R^{-1}+P_0^{-1}),
 \qquad q=e^u-1.
\]
For any rectangle $A\times B$ with $\mu(A),\mu(B)\geq\delta$, (12)
implies
\[
  \Delta(A,B):=\mathbb E_{x,y}[1_A(x)1_B(y)(F(x,y)-1)]
 \leq q\,\mu(A)\mu(B).
\]
If all four sets $S,S^c,T,T^c$ have measure at least $\delta$, apply this
upper bound to the four cells of the $2\times2$ partition. Their signed
discrepancies sum to zero. A positive cell discrepancy is at most $q$;
the negative of any cell discrepancy is the sum of the other three and is
at most $q$ times their total baseline mass, hence at most $q$. Thus
$|\Delta(S,T)|\leq q$.

For any strip $A$ of measure below $\delta$ and any set $B$,
\[
 |\Delta(A,B)|\leq \mathbb E_{x,y}[1_A(x)1_B(y)F(x,y)]
                         +\mu(A)\mu(B)
 \leq(M+1)\delta\leq2\eta,
\]
using $M\geq1$. If $S$ or $T$ is such a small set, this already proves
the desired bound. If $S^c$ is small while $S,T$ are not, write
$\Delta(S,T)=\Delta(X,T)-\Delta(S^c,T)$. When both $T,T^c$ have
measure at least $\delta$, the two marginal cells $X\times T$ and
$X\times T^c$ have total discrepancy zero and each has positive
discrepancy at most $q$, so $|\Delta(X,T)|\leq q$; the strip term is at
most $2\eta$. If $T^c$ is small instead, use
$\Delta(X,T)=-\Delta(X,T^c)$ and bound both terms by the strip estimate,
giving at most $4\eta$. The case of small $T^c$ and non-small $S^c$ is
symmetric. Therefore every rectangle has discrepancy at most
$q+4\eta$.

Finally, write $w=\log(M/\eta)(R^{-1}+P_0^{-1})$. If
$\theta+w\leq1$, then $q=(1+\theta)e^w-1\ll\theta+w$. If
$\theta+w>1$, use the trivial bound $|\Delta(S,T)|\leq1$. Replacing
$\log(M/\eta)$ by the slightly larger $\log(2M/\eta)$ gives (13).
For the normalized indicator kernels in the polynomial-density regime,
$M=\beta^{-1}\leq k^{O(1)}$, $\eta=1/k$, and
$R\asymp k\log k$, so G-failure forces
$\|F-1\|_{\square}=O(1/k)$. This is quantitative pseudorandomness of
each old edge, but it is still not enough by itself to sum $k^2$ weighted
pair terms: the Gram kernels are signed and their factorization has
large $L^\infty$ cost $\beta^{-2}$.

In particular, both one-sided degree marginals are $L^1$-close to $1$:
if $D(x)=\mathbb E_yF(x,y)$ and $C(y)=\mathbb E_xF(x,y)$, then
 \[
 \|D-1\|_1,\ \|C-1\|_1\leq2\|F-1\|_{\square}.
 \]
For example, since $\mathbb E(D-1)=0$, its $L^1$ norm is twice the
positive mass $\sup_S|\mathbb E[1_S(D-1)]|$, which is bounded by the cut
norm by taking the second side to be all of $Y$; the column statement is
the same argument with the sides reversed. This marginal conclusion is
weaker than the high-moment D alternative in tail strength, but it follows
from G alone and applies symmetrically to both endpoints.

The order $1/k$ in this cut estimate cannot by itself force a positive
$k$-fold common neighborhood. Let $Y=[k]$ be uniform, let each source
space $X_i$ be a singleton, and set
$$F_i(x_i,y)=\frac{k}{k-1}1_{y\ne i}.$$
Each $F_i$ is a normalized indicator of mean one, and
$\|F_i-1\|_{\square}=1/k$, but
$$\mathbb E_y\prod_{i=1}^kF_i(x_i,y)=0,\qquad
\|F_i\|_{U(R,P_0)}=\left(\mathbb E_yF_i(y)^R\right)^{1/R}
=\left(\frac{k}{k-1}\right)^{1-1/R}.$$
For $R\asymp k\log k$ the last quantity is $1+(1+o(1))/k$, so G detects
this exact obstruction at the required $1/(100k)$ threshold. The example
shows why the cut-norm corollary is only a diagnostic: a relative
$O(1/k)$ discrepancy on each edge can still partition the sink space into
disjoint forbidden slices, and the grid moment rather than cut norm is
what rules out that star.

In fact G alone gives a quantitative lower bound for every star with
independent sources. Suppose $X_1,\ldots,X_\ell,Y$ are independent uniform
finite spaces, $1\leq\ell\leq k-1$, and $F_i:X_i\times Y\to[0,\infty)$ have
mean one and satisfy $\|F_i\|_{U(R,P_0)}\leq1+\theta$, where
$P_0\geq1$, $R\geq4$, and $\theta=1/(100k)$. Define the column marginals
$C_i(y)=\mathbb E_{x_i}F_i(x_i,y)$. Monotonicity gives
$\|C_i\|_{L^R(Y)}=\|F_i\|_{U(R,1)}\leq1+\theta$ and $\mathbb E C_i=1$.
For $A_i=\{y:C_i(y)<1/2\}$, let $a_i=\mu_Y(A_i)$. The complement has
conditional mean at least $(1-a_i/2)/(1-a_i)$, so Jensen gives
\[
 \log(1+\theta)\geq
 \phi_R(a_i):=\log(1-a_i/2)-(1-1/R)\log(1-a_i).
\]
For $0\leq a<1$, $\phi_R'(a)=-1/(2-a)+(1-1/R)/(1-a)$ is increasing
and is at least $1/2-1/R\geq1/4$. Hence $a_i\leq4\theta$. Outside the
union of the $A_i$, every $C_i\geq1/2$, and therefore
\[
 \mathbb E_{x_1,\ldots,x_\ell,y}\prod_{i=1}^{\ell}F_i(x_i,y)
 =\mathbb E_y\prod_{i=1}^{\ell}C_i(y)
 \geq(1-4\ell\theta)2^{-\ell}
 \geq0.96\,2^{-\ell}>4^{-\ell}.
\]
Thus the zero-star example above is not a limitation of G for independent
sources. It isolates the genuinely missing ingredient in the clique step:
the old-edge density $Q$ replaces the product source law by a correlated
measure, and the displayed Fubini factorization no longer holds.

There is nevertheless a one-vertex remnant under the old-edge tilt. Let
$Q$ be the old normalized edge product on $\ell$ sources, with
$\mathbb E Q\geq4^{-(\ell-1)}$, and assume G fails on all old and new
edges while D fails with threshold $d_0/k$. Its
$i$th marginal density is
$$q_i(x_i)=\frac{\mathbb E_{\widehat x_i}Q(x_i,\widehat x_i)}{\mathbb E Q}.$$
Factor $Q=Q_0Q_i$, where $Q_i$ is the product of the at most $k-1$
incident edge factors. Since $Q_i\leq\alpha_*^{-(k-1)}$ and the G upper
count bound gives $\mathbb E Q_0\leq C_1^k$,
$$\|q_i\|_\infty\leq \alpha_*^{-(k-1)} C_1^k4^{\ell-1}
                  \leq \exp(C kL_*).$$
For a new incident edge $F_i(x_i,y)$ satisfying G-failure, define its
column mean under this marginal by
$C_i^Q(y)=\mathbb E_{x_i}q_i(x_i)F_i(x_i,y)$. Let
$g(x_1,\ldots,x_R)=\mathbb E_y\prod_{a=1}^R F_i(x_a,y)$ and
$p'=P_0/(P_0-1)$. Expanding the $R$th power and applying H\"older gives
\[
 \begin{aligned}
 \|C_i^Q\|_R^R
 &=\mathbb E_{x_1,\ldots,x_R}\left(\prod_{a=1}^R q_i(x_a)\right)g(x_1,\ldots,x_R)\\
 &\leq \|g\|_{P_0}\|q_i\|_{p'}^R
 \leq (1+\theta)^R\|q_i\|_\infty^{R/P_0}.
 \end{aligned}
\]
Here $\|g\|_{P_0}=\|F_i\|_{U(R,P_0)}^R$ and
$\|q_i\|_{p'}\leq\|q_i\|_\infty^{1/P_0}$ because $\mathbb E q_i=1$.
Thus
$$\|C_i^Q\|_R\leq(1+\theta)\exp(CkL_*/P_0)=1+O(1/k),$$
with the extra constant in $O(1/k)$ made arbitrarily small by taking
$C_0$ large. Its mean is not automatically one. D-failure supplies the
needed control:
$$\left|\mathbb E_yC_i^Q(y)-1\right|
 =\left|\mathbb E_{x_i}q_i(x_i)(D_i(x_i)-1)\right|
 \leq e^{CkL_*/P}\frac{d_0}{k}.$$
Thus both the mean and high moment of this single-vertex marginal are
close to their unweighted values (with constants adjustable through
$d_0$ and $C_0$). This does not control the joint dependence of
$(X_1,\ldots,X_\ell)$ under Q, which is exactly what the star
factorization needs.

There is a stronger spectral consequence. Let $T_J:L^2(Y)\to L^2(X)$ be
the integral operator $(T_Jg)(x)=\mathbb E_yJ(x,y)g(y)$. Its positive
operator $T_JT_J^*$ has kernel $K$. Since $P\ge2$ and the underlying
measure is normalized,
\[
 \|T_J\|_{2\to2}^2=\|T_JT_J^*\|_{2\to2}
 \leq\|K\|_{L^2(X^2)}
 \leq\|K\|_{L^P(X^2)}
 =\|J\|_{U(2,P)}^2.
\tag{11a}
\]
Thus C-failure bounds the whole $L^2$ operator norm of each centred edge
kernel by $\sqrt{c_*}/k$, not merely its constant-mode projection
$J^*1=\bar J$. This may help with bilinear terms against source weights
having controlled $L^2$ density. It does not control diagonal row energy
under arbitrary source weights, or nonlinear products of many edge
factors; those are where the old graph weight can concentrate.
More precisely, for independent source spaces $X_1,\ldots,X_\ell$ and
separable source weights $a_i\in L^2(X_i)$, define
$T_i^*a_i(y)=\mathbb E_{x_i}a_i(x_i)J_i(x_i,y)$. Then the entire weighted
pair layer obeys the exact Gram bound
\[
 \begin{aligned}
 &\sum_{i<j}\mathbb E_{x_i,x_j}a_i(x_i)a_j(x_j)
                  \mathbb E_yJ_i(x_i,y)J_j(x_j,y)\\
 &=\frac12\left(\left\|\sum_iT_i^*a_i\right\|_2^2
                      -\sum_i\|T_i^*a_i\|_2^2\right)\\
 &\geq-\frac12\sum_i\|T_i^*a_i\|_2^2
 \geq-\frac12\sum_i\|J_i\|_{U(2,P)}^2\|a_i\|_2^2.
 \end{aligned}
\]
Thus a C threshold of order $1/\ell$ would suffice for this pair layer
when the separable weights have uniformly bounded $L^2$ norms. The actual
old-edge density $Q$ is not separable: it couples every pair of source
variables. A valid extension must retain this dependence (or prove a
quantitative low-rank approximation compatible with the G budget), and
must also handle the higher-$J$ layers. This pinpoints a possible route
to save the termwise factor of $\ell$, but not a proof of the needed
weighted estimate.
Consequently $\widetilde J(x,y)=J(x,y)-\bar J(y)$ is doubly centred,
and the column-mean term has small $L^2$ norm. This removes the need for
an independent column-mean test, but it does not yet justify replacing
$J$ by $\widetilde J$ in the weighted product expansion: the available
bound is only $L^2$, whereas the expansion is coupled by $Q$ and contains
products of as many as $k$ factors. The tail of $\bar J$ and the weighted
error from that substitution still require control.
One possible proof obligation for an improved trichotomy is a weighted,
two-sided-centred analogue of (8), with the present graph weights and
without paying a factor $\ell$ for each term. The sign-sensitive observation
below suggests that a weaker one-sided estimate might suffice. Neither is
proved here; the $k^{-1}$ threshold suggested by the unweighted model is
only a target, not a valid replacement for the $k^{-2}$ C threshold.

The failure of weighted orthogonality is not merely formal. Let
$X_i=Y=\{-1,1\}$ and $J_i(x_i,y)=\varepsilon x_i y$. These kernels satisfy
(7), and
\[
S=\varepsilon^2\sum_{i<j}X_iX_j,
\qquad \|S\|_2^2=\varepsilon^4\binom\ell2,
\qquad \|J_i\|_{U(2,2)}^2=\varepsilon^2.
\]
Take the normalized old-edge factors $F_{ij}(x_i,x_j)=2\mathbf1_{x_i=x_j}$,
each of mean one, and let $Q=\prod_{i<j}F_{ij}$. Then
\[
\frac{Q}{\mathbb E Q}=2^{\ell-1}\mathbf1_{\{X_1=\cdots=X_\ell\}},
\qquad
\mathbb E\!\left[\frac Q{\mathbb E Q}S\right]
 =\varepsilon^2\binom\ell2.
\]
With $\varepsilon^2=c/\ell$, the unweighted $L^2$ norm stays bounded
while the weighted mean is $\asymp c\ell$. Thus no two-sided $L^2$ estimate
of the form (10) can simply be transferred to the $Q$-weighted measure,
even for doubly-centred kernels. This is not a counterexample to the
lower-count lemma: here the weighted pair sum is large and **positive**, so
the sign helps rather than hurts. Also, the old equality factors have very
large $U(R,P_0)$ norm and are detected by G. The example cautions against
transferring orthogonality blindly, but by itself does not obstruct a
lower-bound argument.

There is a useful sign-sensitive replacement for the orthogonality
calculation. For any fixed source tuple, set $v_i(y)=J_i(x_i,y)$ in the
real Hilbert space $L^2(Y)$. Then
\[
\sum_{i<j}\mathbb E_y J_iJ_j
=\frac12\left(\left\|\sum_i v_i\right\|_2^2-\sum_i\|v_i\|_2^2\right)
\geq-\frac12\sum_i\|v_i\|_2^2.
\tag{11}
\]
This inequality survives multiplication by any nonnegative source weight
$Q$ and averaging over the sources. For the pair layer in the full product
expansion, the same identity holds with the nonnegative factor $\prod_hD_h$
included in the $y$-integral, after replacing $v_i$ by $J_i/D_i$ where
$D_i>0$; higher-order layers are not covered by that identity.
Consequently, a lower-count proof need not control the **absolute**
weighted sum of pair terms; it only needs to prevent excessive weighted
diagonal energy from defeating (11). In this application
$\mathbb E_yJ_i^2=D_i/\beta_i-D_i^2$, so the crude diagonal bound is too
large when $\beta_i$ is small. A sharper estimate would have to combine
this Gram positivity with the G pseudorandomness condition and the
small-centred-grid-norm condition, rather than seek weighted orthogonality
for arbitrary $Q$.

A constant-density high-rank model shows why the spectral consequence above
does not control this diagonal term, even when the D, G, and C tests all fail.
Take the common source/sink space $X=Y=\mathbb F_2^d$, put $N=2^d$, and
\[
 f(x,y)=\mathbf 1_{x\cdot y=0},\qquad
 \beta=\frac{N+1}{2N},\qquad F=f/\beta.
\]
For $x\ne0$, $D(x)=N/(N+1)$ and
$J(x,y)=(N/(N+1))(-1)^{x\cdot y}$; at $x=0$, $D(0)=1/\beta$ and
$J(0,y)=0$. Thus $\|D-1\|_P\to0$ for fixed $P$, while every nonzero
row has energy $\mathbb E_yJ(x,y)^2=(N/(N+1))^2\to1$. The Gram kernel is
\[
 K(x,x')=\left(\frac N{N+1}\right)^2\mathbf 1_{x=x'\ne0},\qquad
 \|J\|_{U(2,P)}^2=
 \left(\frac N{N+1}\right)^2\left(\frac{N-1}{N^2}\right)^{1/P}.
\]
In particular, with $\theta=1/(100k)$, D and C fail whenever
\[
 2^{-d/P}+2^{-d}<d_0(k)/k,
 \qquad 2^{-d/P}<c_*k^{-2},
\]
since $\|D-1\|_P^P\leq N^{-1}+N^{-P}$ and
$\|J\|_{U(2,P)}^2\leq N^{-1/P}$. For the G grid moment $M_{R,P_0}$, the
rank formula gives the explicit upper bound
\[
 M_{R,P_0}\leq 1+2^{RP_0+R-d}.
\]
Thus G fails whenever
$2^{RP_0+R-d}<(1+\theta)^{RP_0}-1$. These are simultaneous finite
conditions on $d$ for each $k$; no limiting or infinite-domain model is
needed.
For fixed $R,P_0$, the $R\times P_0$ grid moment of $F$ tends to $1$ as
$d\to\infty$. Conditional on the $R$ source vectors having full linear
rank, each sink vector has all $R$ dot products zero with probability
$2^{-R}$; the factor $\beta^{-R}$ from its $R$ edge weights tends to
$2^R$, so each sink column contributes $1+o(1)$. The source vectors fail
to have full rank with probability at most
$\sum_{j=0}^{R-1}2^{j-d}<2^{R-d}$. For fixed $R,P_0$, the exceptional
grid contribution is at most $\beta^{-RP_0}2^{R-d}\leq2^{RP_0+R-d}$.
More exactly, if $r(x_1,\ldots,x_R)$ is the linear rank of the source
tuple, its conditional grid moment is
\[
 \left(\beta^{-R}2^{-r(x_1,\ldots,x_R)}\right)^{P_0}.
\]
Consequently the full-rank contribution is
$\mathbb P(r=R)(2\beta)^{-RP_0}$, while the deficient-rank contribution
is at most $\beta^{-RP_0}\mathbb P(r<R)$.
Therefore D, G, and C all fail for large enough
$d$ (for any fixed $k$ and the stated moments), even though the row energy
stays near $1$. On the same space, using this kernel on every edge of
$K_k$, the normalized clique count tends to $1$: expose source vectors
successively; conditioned on the preceding vectors being linearly
independent, the new vector's dot products with them are jointly uniform;
the probability that a fixed $k$-tuple is linearly dependent is at most
$2^{k-d}$, so the probability of all $\binom{k}{2}$ orthogonality
constraints is $2^{-\binom{k}{2}}+O_k(2^{-d})$.
This is not a counterexample to the count alternative. It rules out
controlling row energy from C, D, and G by a uniform pointwise estimate;
the count branch must exploit the collective high-rank pseudorandom
structure.

### 1.6 A rank-one calibration of the G test

The G hypothesis is strong enough to detect a coherent rank-one mode at
scale $1/k$. This can be checked exactly on the real-valued model
$F_\varepsilon(x,y)=1+\varepsilon xy$ on $\{-1,1\}^2$, with
$0\leq\varepsilon\leq1$. It has mean one. For even $R$ and any $P_0$,
conditioning the grid moment on $x_1=\cdots=x_R=1$ gives
\[
\|F_\varepsilon\|_{U(R,P_0)}^{RP_0}
\geq 2^{-R}\left(
  \frac{(1+\varepsilon)^R+(1-\varepsilon)^R}{2}
\right)^{P_0}
\geq 2^{-R-P_0}(1+\varepsilon)^{RP_0}.
\]
Therefore
\[
\|F_\varepsilon\|_{U(R,P_0)}
\geq (1+\varepsilon)2^{-1/R-1/P_0}.
\tag{12}
\]
If G fails, so that this grid norm is at most $1+\theta$, then
\[
\varepsilon\leq (1+\theta)2^{1/R+1/P_0}-1
=O(\theta+R^{-1}).
\]
With $\theta=1/(100k)$ and $R\asymp k\log k$, this forces
$\varepsilon=O(1/k)$. Thus a coherent perturbation cannot accumulate a
large $k$-vertex effect while evading G. This is only a calibration model:
$F_\varepsilon$ is not a normalized $0$--$1$ edge indicator, and the
estimate does not control general high-rank kernels. It does indicate that
any obstruction to upgrading the C threshold from $k^{-2}$ to $k^{-1}$
must survive the large grid test without being a coherent rank-one mode.

### 1.7 A sharp-looking indicator stress test: the Tur\'an graphon

The complete balanced $q$-partite graph gives a useful $0$--$1$ test of the
two branches. Let $X=Y=\{1,\ldots,q\}$, with uniform measure, and set
\[
F(x,y)=\frac{q}{q-1}\mathbf1_{x\ne y},\qquad D(x)=1,
\qquad J=F-1.
\]
Then $F$ has mean one and is exactly a normalized indicator of density
$\beta=(q-1)/q$. Directly computing the row Gram kernel
$C(y,y')=\mathbb E_xJ(x,y)J(x,y')$ gives
\[
C(y,y)=\frac1{q-1},\qquad
C(y,y')=-\frac1{(q-1)^2}\ (y\ne y'),\qquad
\|J\|_{U(2,2)}^2
=\bigl(\mathbb E_{y,y'}C(y,y')^2\bigr)^{1/2}
=\frac1{(q-1)^{3/2}}.
\]
Taking the same graphon on every edge of $K_{q+1}$ gives normalized
clique count zero, because a complete $q$-partite graph has no
$(q+1)$-clique. The $U(2,2)$ calculation above is not the actual C test,
which uses $U(2,P)$ with $P\asymp k$. For even $P$, integrating first in
the $P$ sink variables gives
\[
\|J\|_{U(2,P)}^{2P}
=\mathbb E_{x,x'}C(x,x')^P
=\frac{(q-1)^{-P}}q\left(1+(q-1)^{1-P}\right),
\]
and hence
\[
\|J\|_{U(2,P)}^2
=\frac1{q-1}q^{-1/P}
  \left(1+(q-1)^{1-P}\right)^{1/P}
\sim\frac1k\qquad(q=k-1, P\asymp k).
\]
So this stress test is consistent with a $k^{-1}$ C threshold and is
detected by such a threshold with a sufficiently small constant. It does
show that the lower-moment $U(2,2)$ norm can understate what the high-$P$ C
test sees; one must compute the actual test norm before drawing a barrier
conclusion.

The mechanism extends beyond multipartite graphons. Suppose $W$ is a
$\beta$-regular graphon with $W=0$ almost everywhere on $S\times S$, where
$\mu(S)=\delta>0$, and set $F=W/\beta$, $J=F-1$. Then $D=1$ and
$J=-1$ on $S\times S$. For
$C(x,x')=\mathbb E_yJ(x,y)J(x',y)$,
\[
\mathbb E_{x,x'\in S}C(x,x')
=\int\left(\mathbb E_{x\in S}J(x,y)\right)^2dy
\geq\delta,
\]
because the integrand is $1$ on $y\in S$. Jensen's inequality (using even
$P$) therefore yields
\[
\|J\|_{U(2,P)}^2
=\left(\mathbb E_{x,x'}C(x,x')^P\right)^{1/P}
\geq\delta^{1+2/P}.
\tag{14}
\]
Thus any such regular graphon with an independent set of measure
$\delta\asymp1/k$ naturally has high-$P$ C size $\asymp1/k$. The Tur\'an
example realizes this scale. The missing general step is to find a
quantitatively large independent region, or an equivalent substitute,
for arbitrary kernels without assuming regularity or multipartite structure.

But G detects this example. For an $R\times P_0$ grid, the product is
nonzero precisely when the set of source labels is disjoint from the set
of sink labels. The event that all source labels equal one fixed part and
all sink labels avoid that part has probability $q^{-R}\beta^{P_0}$, so
\[
\|F\|_{U(R,P_0)}
\geq \beta^{-1}q^{-1/P_0}\beta^{1/R}
=\beta^{-(1-1/R)}q^{-1/P_0}.
\]
Consequently
\[
\log\|F\|_{U(R,P_0)}
\geq (1-1/R)(-\log\beta)-\frac{\log q}{P_0}
=\frac{1-o(1)}{q}
\]
for the candidate choices $R\asymp k\log k$, $P_0\asymp k^2$ and
$q=k-1$. This exceeds $\theta=1/(100k)$ for all sufficiently large $k$.
So the most immediate indicator-valued obstruction is already seen at
scale $1/k$ by both C and G. This supports (but does not prove) the
possibility that the G test and an aggregate C test can be combined more
efficiently than termwise summation.

More generally, the count/G dichotomy holds for every finite complete
multipartite graphon, even with unequal part masses. Let the part masses be
$p_1,\ldots,p_q$, set $\rho=\sum_a p_a^2$, $\beta=1-\rho>0$, and
$s=\max_a p_a$. Its normalized $K_k$ count is
\[
\tau_k=\frac{\Pr(X_1,\ldots,X_k\text{ are all distinct})}
                  {\beta^{\binom k2}},
\]
for independent labels $X_i$ with distribution $(p_a)$. Fix
$c_0=1/10$. If $\rho\leq c_0/k$, then after any $j$ distinct labels have
been sampled, their total mass is at most
\[
\sum_{a\in S}p_a\leq\sqrt{j\sum_{a\in S}p_a^2}
\leq\sqrt{j\rho}.
\]
Sequential sampling therefore gives
\[
\Pr(X_1,\ldots,X_k\text{ distinct})
\geq\prod_{j=0}^{k-1}(1-\sqrt{j\rho})
\geq\exp\!\left(-\frac{k\sqrt{c_0}}{1-\sqrt{c_0}}\right)
>4^{-(k-1)}.
\tag{15}
\]
The last inequality follows from $\sqrt{c_0}/(1-\sqrt{c_0})<1/2$.
Since $\beta^{\binom k2}\leq1$, the count branch follows.

If instead $\rho>c_0/k$, use the single-part grid event with the largest
part $s$:
\[
\log\|F\|_{U(R,P_0)}
\geq -\log\beta+\frac{\log s}{P_0}
                         +\frac{\log(1-s)}R.
\tag{16}
\]
When $s\leq1/2$, we have $s\geq\rho$, so (16) is at least
\[
\frac{c_0}{k}-\frac{\log(k/c_0)}{P_0}-\frac{\log2}{R}
=\frac{c_0-o(1)}k>\frac1{100k}
\]
for sufficiently large $k$ and the candidate moment choices. When
$s>1/2$, use $\beta\leq1-s^2$ in (16) to bound it below by
\[
(1-1/R)(-\log(1-s))-\log(1+s)+\frac{\log s}{P_0}.
\]
The first two terms increase for $s\geq1/2$ (for $R\geq3$) and at
$s=1/2$ equal $(1-1/R)\log2-\log(3/2)>0$; the final term is
$-O(P_0^{-1})$. Thus G fires by a constant in this case. This proves the
candidate count/G dichotomy for complete multipartite graphons. The
unresolved generalization is to arbitrary edge kernels, which need not
share a common partition or even be identical.

### 1.8 Edge-specific forbidden matchings

The same argument survives a genuinely non-common-partition model. Give
each vertex the domain $[q]$. For every ordered edge $i<j$, choose an
arbitrary permutation $\pi_{ij}$ of $[q]$ and let
\[
W_{ij}(a,b)=\mathbf1_{b\ne\pi_{ij}(a)},\qquad
F_{ij}=\frac{W_{ij}}{1-1/q}.
\]
The permutations need not be compatible around any cycle. Every row and
column has degree $1-1/q$, so all D tests pass. Relabeling the second
coordinate shows that every edge has the same G norm as the balanced
Tur\'an kernel; when $q\leq k-1$, the single-edge event estimate gives
\[
\log\|F_{ij}\|_{U(R,P_0)}
\geq (1-1/R)\left(-\log(1-1/q)\right)-\frac{\log q}{P_0}
\geq\frac{1-o(1)}{k-1},
\]
so G fires.

When $q\geq k$, count satisfying assignments greedily. After choosing
$x_1,\ldots,x_{j-1}$, each earlier vertex forbids just one value
$\pi_{ij}(x_i)$ for $x_j$. Thus at least $q-j+1$ values remain, regardless
of the permutations, and
\[
\Pr\bigl(W_{ij}(x_i,x_j)=1\ \forall i<j\bigr)
\geq\frac{(q)_k}{q^k}
\geq\frac{k!}{k^k}\geq e^{-k}.
\]
The normalized count divides this by $(1-1/q)^{\binom k2}\leq1$, so it
is also at least $e^{-k}>4^{-(k-1)}$ for $k\geq4$; for $k=3$ the greedy
probability is at least $3!/3^3=2/9>1/16=4^{-(k-1)}$.
Consequently the count/G dichotomy holds for arbitrary edge-specific
permutation constraints. This removes the shared-partition assumption,
but still relies on each forbidden relation being a matching; arbitrary
dense bipartite edge relations remain untreated.

### 1.9 A general near-complete regime from the Lov\'asz local lemma

There is also a count bound for arbitrary edge relations when every edge is
almost complete. First, a pointwise row-degree condition gives a simple
greedy bound: if for every $i<j$ and every $x_i$ the bad row
$\{x_j:f_{ij}(x_i,x_j)=0\}$ has measure at most $1/k$, then after assigning
$x_1,\ldots,x_{j-1}$ the union of their forbidden sets has measure at most
$(j-1)/k$. Hence the unnormalized clique probability is at least
\[
\prod_{j=1}^{k}\left(1-\frac{j-1}{k}\right)
=\frac{k!}{k^k}\geq e^{-k}>4^{-(k-1)}
\]
for $k\geq4$ (and the $k=3$ case is immediate). The normalized count is
larger still because its denominator $\prod\beta_{ij}$ is at most one.

If only **average** edge densities are known to be high, use the local
lemma instead. Let $X_1,\ldots,X_k$ be independent uniform finite spaces,
and let $f_{ij}:X_i\times X_j\to\{0,1\}$ have mean
$\beta_{ij}=1-\delta_{ij}$ with $\delta_{ij}\leq1/(16k)$. For each edge,
let $B_{ij}$ be the bad event $f_{ij}(X_i,X_j)=0$. The dependency graph of
these events is the line graph of $K_k$: edges with disjoint endpoint sets
are independent, and each event has at most $2(k-2)$ neighbours. Set
$x=1/(8k)$. For every event,
\[
x\prod_{B_{uv}\sim B_{ij}}(1-x)
\geq x(1-2(k-2)x)
\geq\frac{3}{32k}
>\frac1{16k}\geq\mathbb P(B_{ij}).
\]
The Lov\'asz local lemma's avoidance bound then yields
\[
\mathbb P(\text{all }f_{ij}=1)
=\mathbb P\Bigl(\bigcap_{i<j}\overline{B_{ij}}\Bigr)
\geq(1-x)^{\binom k2}
\geq e^{-(k-1)/8}
>4^{-(k-1)}.
\]
Since $\prod_{i<j}\beta_{ij}\leq1$, the normalized clique count is at
least this probability. Thus the graph-count lemma's count alternative
holds for arbitrary edge indicators whenever every edge density is
$1-O(1/k)$ with a sufficiently small constant. The hard regime is not
near-complete edges; it is the intermediate or sparse regime where the
bad-event dependency graph has too much local probability for this LLL
criterion, and where G/C structure must supply the missing control.

### 1.10 A triangular defect budget when D fails

The pointwise greedy argument in §1.9 combines with D to handle average
row irregularity. Suppose D fails on every edge, so
$\|D_{ij}-1\|_P<d_0(k)/k$ for a chosen $0<d_0(k)\leq1/8$. Allow edge-dependent
density and row thresholds: assume $\beta_{ij}\geq1-\gamma_{ij}/k$, with
$\gamma_{ij}\geq0$, and choose $\tau_{ij}>d_0(k)$. Define
\[
G_{ij}=\{x_i:D_{ij}(x_i)\geq1-\tau_{ij}/k\},
\qquad
G_i=\bigcap_{j>i}G_{ij},
\]
and set
\[
\eta_i=\sum_{j>i}\left(\frac{d_0(k)}{\tau_{ij}}\right)^P,
\qquad
b_j=\frac1k\sum_{i<j}(\gamma_{ij}+\tau_{ij}).
\]
Markov gives $\mathbb P(X_i\notin G_i)\leq\eta_i$. For $x_i\in G_{ij}$,
\[
\mathbb P_{x_j}(f_{ij}(x_i,x_j)=0)
=1-\beta_{ij}D_{ij}(x_i)
\leq\frac{\gamma_{ij}+\tau_{ij}}{k}.
\]
Consequently, if $b_j+\eta_j<1$ for every $j$,
\[
\mathbb P(\text{all edges present})
\geq\prod_{j=1}^k(1-b_j-\eta_j).
\tag{16}
\]
Indeed, after fixing good $x_1,\ldots,x_{j-1}$ that satisfy their mutual
edges, the incoming forbidden neighborhoods have total measure at most
$b_j$; removing them and $G_j^c$ leaves measure at least
$1-b_j-\eta_j$. In particular, if
\[
\sum_{j=1}^k-\log(1-b_j-\eta_j)<(k-1)\log4,
\tag{17}
\]
then the normalized count exceeds $4^{-(k-1)}$, since
$\prod_{i<j}\beta_{ij}\leq1$.

For the uniform near-complete corollary with fixed D threshold $d_0$, suppose
$\beta_{ij}\geq1-\gamma/k$ for fixed $0\leq\gamma<1-d_0$. Choose fixed
$\tau\in(d_0,1-\gamma)$ and set $a=\gamma+\tau<1$. Then
$\eta_i\leq\eta:=k(d_0/\tau)^P$, which decays exponentially because
$P\geq2C_0k\log2$. Formula (16), together with
$1-au\geq(1-u)^a$ for $0\leq u,a\leq1$, yields
\[
\mathbb P(\text{all edges present})
\geq\prod_{j=1}^k\left(1-a\frac{j-1}{k}-\eta\right)
\geq\left(\frac{k!}{k^k}\right)^a
       \left(1-\frac{\eta}{1-a}\right)^k
\geq\exp(-ak-o(1)).
\]
Since $a<1<\log4$, this exceeds $4^{-(k-1)}$ for all sufficiently large
$k$. Thus in this near-complete regime the count alternative holds whenever
D fails; otherwise D itself is an alternative. Since the D threshold may
be chosen at any fixed $d_0\in(0,1/8]$, this covers every fixed
$\gamma<1$ by selecting $d_0<1-\gamma$. Formulae (16)–(17) also cover
nonuniform edge-density profiles whenever their triangular defect budget is
small enough. They do not address the intermediate-density range central to
the problem. The cutoff $\gamma=1$ is natural for this row-selection method:
for fixed $\gamma>1$, take $q=\lceil k/\gamma\rceil<k$ equal parts and the
complete $q$-partite edge relation. Its mean $1-1/q$ is at least
$1-\gamma/k$, every row degree is constant (so D vanishes), but the
$k$-clique count is zero. In this model the G/C structural branches, rather
than row selection, must do the work.

The row-selection argument tracks any fixed order in the expansion of the
balanced Tur\'an obstruction. Fix an integer $d\geq2$, a coefficient
$0\leq\mu<1$, and $0<c<(1-\mu)/2$. Take
$d_0(k)=c/k^{d-1}$ (so the D anomaly threshold is $c/k^d$) and row cutoff
$\tau=2c/k^{d-1}$. Suppose
\[
 \beta_{ij}\geq1-\sum_{q=1}^{d-1}\frac1{k^q}-\frac\mu{k^d},
\tag{18}
\]
and D fails. Markov gives a discarded-row probability at most
$\eta=k2^{-P}$ per vertex. On a retained row, the fraction of forbidden
neighbors is at most
\[
 t_k=\sum_{q=1}^{d-1}\frac1{k^q}+\frac\xi{k^d},
 \qquad \xi:=\mu+2c<1.
\]
At the step with $r=j-1$ previously assigned vertices put $m=k-r$; the
sequential success factor before discarded rows is
\[
 b_m=1-(k-m)t_k.
\]
Use the exact geometric identity
$\sum_{q=1}^{d-1}k^{-q}=(1-k^{-(d-1)})/(k-1)$ and put
$\Delta=1/(k-1)-t_k=[k-\xi(k-1)]/[k^d(k-1)]>0$. Then
\[
 b_m=\frac{m-1}{k-1}+(k-m)\Delta.
\]
In particular, $b_1=(k-1)\Delta\geq(1-\xi)/k^{d-1}$, while for
$2\leq m\leq k$ we have $b_m\geq(m-1)/(k-1)$. Hence
\[
 \prod_{m=1}^k b_m
 \geq\frac{1-\xi}{k^{d-1}}
       \frac{(k-1)!}{(k-1)^{k-1}}
 \asymp_{\xi} e^{-k}k^{3/2-d}.
\]
Every factor is at least $(1-\xi)/k^{d-1}$. Subtracting the discarded-row
term from each step changes the product by at most the relative factor
\[
 \prod_{m=1}^k\left(1-\frac\eta{b_m}\right)
 \geq1-\frac{k^d\eta}{1-\xi}
 =1-o(1),
\]
since $\eta=k2^{-P}$. Because $4/e>1$, the resulting probability
exceeds $4^{-(k-1)}$ for all sufficiently large $k$ (with fixed $d,\mu,c$).
The normalized count is no smaller. Thus under (18), either D fires at
threshold $c/k^d$ or the count branch holds. Since
\[
 \frac1{k-1}=\sum_{q=1}^{\infty}\frac1{k^q},
\]
this reaches any fixed finite number of the balanced Tur\'an density
coefficients, with an arbitrary fixed coefficient below $1$ at the next
order. It remains only a near-Tur\'an D/count subcase; the intermediate-
density regime still requires G or C.

There is also a growing-order consequence of the exact product bound. Fix
any $0<\delta<\log4-1$, set $\mu=0$, $c=1/4$, and
$d=d(k)=\lfloor\delta k/\log k\rfloor$. For large $k$, condition (18) has
$\alpha_*=1/2$, $\xi=1/2$, and D threshold $1/(4k^d)$. The count bound has
logarithm at least
\[
 -(k-1)-(d-1)\log k+\tfrac12\log k+O(1)
 =-(1+\delta+o(1))k,
\]
while the discarded-row relative error is
$O(k^{d+1}2^{-P})=o(1)$ because $P\geq2C_0k\log4$. Since
$1+\delta<\log4$, the count branch still exceeds $4^{-(k-1)}$. The distance
between the required edge density and the balanced Tur\'an density is
\[
 \frac1{k-1}-\sum_{q=1}^{d-1}\frac1{k^q}
 =\frac1{k^{d-1}(k-1)}
 =\exp(- (\delta+o(1))k).
\]
Thus this D/count subcase resolves an exponentially small window around
the Tur\'an edge-density boundary, at the cost of an equally tiny D
threshold. The exponent $\delta$ can approach $\log4-1$ from below. It
still does not cover the arbitrary intermediate-density
kernel regime.

## 2. Local density increments and transfer

Use the same regular nested boxes as in the [sink-splitting proof](sink_split_configuration_bound.md#3-local-costs-and-the-final-threshold),
the density-increment backends of [Beker, Propositions 3.3–3.4](https://arxiv.org/html/2501.10203v2),
and the [relative almost-periodicity refinement](relative_periods_configuration_bound.md).
The only changes to those local inputs are the moments in D and C.
Indeed, with current density $\alpha$, all edge means are comparable
to $\alpha$ after the edge-mean check. Write $L=\log(2/\alpha)$ and
$H=L+\log(2k)$ (this $H$ is a parameter, not the function in (4)).
The application only needs initial density $\gg k^{-724}$, so
$L,H=O(\log(2k))$ throughout.

- **D:** The level-set extraction at discrepancy $\Omega(k^{-1})$
  now uses $P=O(kL)$. The logarithmic carrier density in its Bohr
  box is $O(kLH)$, so the local rank is $O(k^5H^8)$ by the revised
  degree backend, rather than $O(k^7H^8)$.
- **C:** For the row Gram kernel
  $K(x,x')=\mathbb E_yJ(x,y)J(x',y)$, we have
  $|K|\leq M:=\beta^{-2}$. Put $\sigma=\|K\|_P
  =\|J\|_{U(2,P)}^2\gg k^{-2}$. For odd $r$,
  \[
   \mathbb E K^r
   =\mathbb E_{y_1,\ldots,y_r}
      \left(\mathbb E_x\prod_{a=1}^r J(x,y_a)\right)^2\geq0.
  \]
  Since $P$ is even, apply this with $r=P+1$. Either
  $\mathbb E(K_+)^P\geq\sigma^P/2$, or
  \[
   M\mathbb E(K_+)^P\geq\mathbb E(K_+)^{P+1}
    \geq\mathbb E(K_-)^{P+1}
    \geq\bigl(\mathbb E(K_-)^P\bigr)^{1+1/P}.
  \]
  In either case
  $\|K_+\|_P\gg\sigma(\sigma/M)^{1/P}\gg k^{-2}$:
  here $M\ll\alpha^{-2}$ and $P\asymp kL$, so $(\sigma/M)^{1/P}$
  is bounded below absolutely. Increasing the even moment if needed
  still uses only $O(kL)$ in the polynomial-density regime.
  Choose $a\asymp k^{-2}$ with $\|K_+\|_P\geq2a$. Layer cake shows
  that some $q\geq1$ satisfies
  \[
   \mathbb P(K_+\geq aq)\geq q^{-2P};
  \]
  otherwise $\mathbb P(K_+>t)\leq(t/a)^{-2P}$ for every $t\geq a$, and
  \[
   \mathbb E K_+^P
   =P\int_0^\infty t^{P-1}\mathbb P(K_+>t)\,dt
   \leq a^P+Pa^{2P}\int_a^\infty t^{-P-1}\,dt
   =2a^P,
  \]
  contradicting $\|K_+\|_P\geq2a$. Since
  $K_+\leq M$, $q\leq M/a$. The selected carrier therefore has
  logarithmic density $h_S=O(P\log(2q)+H)
  =O(kL\log(2q)+H)$. Put $v=\min(aq,1)$. The gain is
  $\Omega(v)$: projecting the high-Gram set gives either a fixed-sign
  degree carrier or a positive rectangle, and in the rectangle case its
  second endpoint has logarithmic density $h_T=O(H)$. The full projection
  and endpoint calculation is in
  [the conditioned-branch audit, §1](luna_conditioned_audit.md#tail-and-simultaneous-local-density-bounds).
  The rank costs per unit gain from the revised backends are
  \[
   O(v^{-4}(h_S+H)^2LH^3)\quad\text{or}\quad
   O(v^{-4}(h_S+H)^2H^2L^2).
  \]
  To see the uniformity in the tail parameter, put
  $q_*=\min(q,a^{-1})$ so $v=aq_*\asymp k^{-2}q_*$. For
  $q\leq a^{-1}$,
  \[
   v^{-4}(h_S+H)^2
   \ll k^8q^{-4}\bigl(k^2L^2\log^2(2q)+H^2\bigr)
   \ll k^{10}L^2.
  \]
  Here $\sup_{q\geq1}\log^2(2q)/q^4<\infty$ and
  $H^2\ll k^2L^2$. If $q>a^{-1}$, then $q_*=a^{-1}\asymp k^2$;
  since $q\leq M/a\ll\alpha^{-2}k^2$, $\log(2q)=O(H)$, and the capped
  expression is again $O(k^{10}L^2)$. Multiplying by either remaining
  factor $LH^3$ or $H^2L^2$, and using $L\leq H$, gives
  $O(k^{10}L^3H^3)$ per unit gain.
  See also the expanded calculation in
  [the conditioned-branch audit](luna_conditioned_audit.md#width-and-threshold-accounting).
- **G:** Apply the direct common-neighbourhood moment extraction from
  [the relative-periods note, §1](relative_periods_configuration_bound.md#1-extract-the-grid-anomaly-at-its-original-moment)
  with $P=P_0$. It gives a prefix common-neighbourhood $T\subseteq A_j$
  with $\mu_{A_j}(T)\geq\tfrac12\beta^R$ and
  \[
   \left\|x\mapsto\mu_T\{y\in A_j:x+y\in 2\cdot\widetilde A_j\}
   \right\|_{L^{P_0}(A_i)}\geq(1+\theta/2)\beta.
  \]
  Set $W=2\cdot\widetilde A_j$ and
  $\alpha_W=\mu_{B^{(j)}}(W)$. For Beker's correlation convention, if
  $d_T(x)=\mu_T\{y\in A_j:x+y\in W\}$, then exactly
  \[
   (\mu_W\circ\mu_T)(x)
   =\frac{|G|}{|W|}d_T(x)
   =\frac{\mu(B^{(j)})^{-1}}{\alpha_W}d_T(x).
  \]
  The edge mean satisfies $\beta=\alpha(1+O(\delta))$ and
  $\alpha_W=\alpha(1+O(\gamma))$, with $\delta,\gamma\ll k^{-2}$, so
  the row-norm anomaly is relative $\Omega(\theta)=\Omega(k^{-1})$
  above $\mu(B^{(j)})^{-1}$. Extending the $L^{P_0}$ norm from $A_i$ to
  $B^{(i)}$ loses only
  the factor $\mu_{B^{(i)}}(A_i)^{1/P_0}=1-O(k^{-2})$, so the resulting
  relative anomaly is still $\Omega(k^{-1})$. To put this norm on the
  measure required by Proposition 3.4, choose regular dilates
  $B^{(1)}=(B^{(i)})_{\lambda'}$ and
  $B^{(2)}=(B^{(1)})_{\lambda''}$ with
  $\lambda',\lambda''\in[c/(2d),c/d]$, using Lemma B.10; take $c$ small
  enough that $B^{(2)}\subseteq B^{(1)}_{c/d}$. The probability measure
  $\nu=\mu_{B^{(1)}}*\mu_{B^{(2)}}$ is supported on
  $2B^{(i)}_{c/d}$. Lemma B.11 (with $k=2$) gives
  $\mu_{B^{(i)}}\leq2(\mu_{B^{(i)}_{1+2c/d}}*\nu)$, and Lemma A.2
  therefore supplies a translate $x$ for which
  \[
   \|\mu_{2\cdot\widetilde A_j}\circ\mu_T\|_{L^{P_0}(\mu_{B^{(1)}}*\mu_{B^{(2)}+x})}
   \geq 2^{-1/P_0}(1+\Omega(k^{-1}))\mu(B^{(j)})^{-1}.
  \]
  Since $2^{-1/P_0}=1-O(P_0^{-1})$, this is still a relative
  $\Omega(k^{-1})$ anomaly. This is the precise input to Proposition 3.4
  with reference set $B=B^{(j)}$, endpoints
  $A_1=2\cdot\widetilde A_j$ and $A_2=T$, and densities
  $\alpha_1=\mu_{B^{(j)}}(2\cdot\widetilde A_j)\asymp\alpha$ and
  $\alpha_2=\mu_{B^{(j)}}(T)$. The endpoint $T$ has Bohr-relative
  logarithmic density
  $h_T=O(RL+L)=O(kH^2)$, while the lifting moment is
  $P_0=O(k^2L)$, which exceeds the required
  $C\varepsilon^{-1}\mathcal L(\varepsilon)$ for
  $\varepsilon\asymp k^{-1}$. Inserting these into the revised
  Proposition 3.4 rank bound from the relative-sampling refinement gives
  \[
   d'\ll \varepsilon^{-1}p^2
    \mathcal L(\varepsilon(\alpha_1\alpha_2)^{1/2})^2
    \mathcal L(\alpha_1)\mathcal L(\alpha_2).
  \]
  Here the sampler replaces Beker's original $\varepsilon^{-2}$ prefactor
  by $\varepsilon^{-1}$; see
  [relative periods, §3](relative_periods_configuration_bound.md#3-bootstrapping-and-consequences-for-the-local-backends).
  With $\varepsilon^{-1}=O(k)$, $p=O(k^2H)$,
  $\mathcal L(\varepsilon(\alpha_1\alpha_2)^{1/2})=O(kH^2)$,
  $\mathcal L(\alpha_1)=O(H)$ and
  $\mathcal L(\alpha_2)=O(kH^2)$, this gives
  \[
   O\!\left(k\,(k^2H)^2\,(kH^2)^2\,H\,(kH^2)\right)
   =O(k^8H^9).
  \]
  In particular this branch does not use a rare row carrier or the
  much larger moment $O(k(h_S+H))$ that would arise from a rectangle-only
  extraction. The two regular-dilate choices cost $O(\log(2d))$ in
  logarithmic width, absorbed by the common per-step $O(kH)$ loss; the
  endpoint term in Proposition 3.4 costs $O(h_T)$. Hence a G step has
  width loss $O(kH+h_T)=O(kH^2)$, as used in the total width budget.

### 2.1 Explicit cumulative iteration budget

Here is the accounting needed to pass from the one-step branches to the
terminal volume estimate. Let $L_0=\log(2/\alpha_0)$ and
$H_0=L_0+\log(2k)$. The transfer only uses $\alpha_0\gg k^{-724}$,
so $L_0,H_0=O(\log(2k))$. At step $s$, write $g_s$ for the relative
density gain, $r_s$ for the number of new auxiliary frequencies, and
$w_s$ for the logarithmic width loss. The one-step estimates above,
together with the scale-selection argument in
[the orbit-volume note, §6](bohr_orbit_compression.md#6-selection-of-nested-scales-improves-the-exponent-from-30-to-29),
give the following ledger (all constants are absolute):

For clarity, the frequency-orbit recurrence used in this ledger is the one
implemented by the local boxes. If $\Gamma$ is the current frequency set,
the scale-selection family and the backend smoothing boxes use
$\Gamma\cup(\Gamma\circ\psi^{-1})$, where $\psi(x)=2x$. An ordinary
increment therefore retains this set and adds the backend's auxiliary set
$\Delta$. If the increment is on $W=2\cdot\widetilde A_j$ and is pulled
back by $x\mapsto x/2$, each constraint $\chi(2x)$ becomes
$(\chi\circ\psi)(x)$, so the inherited set becomes
$(\Gamma\cup(\Gamma\circ\psi^{-1}))\circ\psi
=\Gamma\cup(\Gamma\circ\psi)$. The auxiliary set is composed with the
same automorphism and keeps its cardinality. Thus each step has
\[
 \Gamma_s\subseteq\Gamma_{s-1}\cup
 (\Gamma_{s-1}\circ\psi^{\sigma_s})\cup\Delta_s,
 \qquad \sigma_s\in\{-1,1\},
\]
with $\Delta_s=\varnothing$ for uniformisation and $|\Delta_s|$ equal to
the local rank cost in the table below. This is the recurrence needed by
the source-orbit compression; the remaining dependency is the stated
one-step backend output, not an extra factor of two in the rank ledger.

| Branch | Minimum gain $g_s$ | New rank $r_s$ | Extra width beyond the common $O(kH_s)$ |
|---|---:|---:|---:|
| Uniformisation | $\gg k^{-2}$ | $0$ | $0$ |
| Edge-mean discrepancy | $\gg k^{-2}$ | $O(k^6H_s^6)$ | $0$ |
| D | $\gg k^{-1}$ | $O(k^5H_s^8)$ | $0$ |
| C, degree | $\gg v_s\;(v_s\ge c k^{-2})$ | included in $O(v_s k^{10}L_s^3H_s^3)$ | $0$ |
| C, rectangle | $\gg v_s\;(v_s\ge c k^{-2})$ | included in $O(v_s k^{10}L_s^3H_s^3)$ | $O(H_s)$ |
| G | $\gg k^{-1}$ | $O(k^8H_s^9)$ | $O(kH_s^2)$ |

The two C rows use the per-unit-gain rank estimate of §2; thus for either
row $r_s\le Cg_sk^{10}L_s^3H_s^3$. The common width term includes the
scale nesting and is $O(k(H_s+\log(2d_s)))$, where $d_s$ is the current
physical Bohr rank. Since each nonterminal step increases density by at
least $1+c g_s$, while the density never exceeds $1$,
\[
 \sum_s g_s=O(L_0),\qquad
 t:=\#\{s\}=O(k^2L_0),\qquad
 t_G=O(kL_0).
\]
Using $L_s\le L_0$ and $H_s\le H_0$, the total auxiliary rank is
\[
 U_{\rm aux}:=1+\sum_s r_s
 =O\!\left(k^6L_0H_0^8+k^8L_0H_0^6
       +k^{10}L_0^4H_0^3+k^9L_0H_0^9\right)
 =O\!\left(k^{10}(\log(2k))^7\right).
\tag{19}
\]
The four terms respectively charge D, edge-mean, C, and G. In particular,
the G contribution is $O(k^9(\log(2k))^{10})$ and is absorbed by the C
term for large $k$.

The orbit-compression recurrence gives
$d_s\le(2t+1)U_{\rm aux}$, so (19) implies
$\log(2d_s)=O(\log(2k))=O(H_0)$. This closes the only apparent
dependence of the common width cost on the evolving physical rank.
Summing that common cost gives $O(k^3L_0H_0)$. The extra G width is at
most $O(t_G kH_0^2)=O(k^2L_0H_0^2)$, and the C-rectangle extra width is
at most $O(k^2L_0H_0)$. Hence the total logarithmic width loss satisfies
\[
 W:=\log(2/\rho_t)=O(k^3(\log(2k))^2).
\tag{20}
\]
This accounting is conditional on the one-step backend estimates and the
frequency recurrence stated above; it makes explicit how they compose.

In the count branch the local sampling probability of a
configuration is $\exp(-O(k^2L))$ or larger. Using the [orbit volume
and collision estimates](bohr_orbit_compression.md#1-effective-rank-for-the-volume-bound),
the rank and width budgets give the sufficient threshold
\[
 \log|G|\ge C k^{13}(\log(2k))^9
\tag{21}
\]
for a nondegenerate configuration in the polynomial-density regime.

The threshold uses source-orbit volume for a **single** smallest sampling set,
not the product of the \(k\) Bohr-box volumes. To make this explicit, write
\(A_j=A'\cap B^{(j)}\), where each \(B^{(j)}\) is a nested regular terminal
dilate. If
\[
U_{\rm aux}=1+\sum_s r_s
\]
is the number of initial/auxiliary frequency sources, the orbit compression in
[bohr_orbit_compression.md, §1](bohr_orbit_compression.md#1-effective-rank-for-the-volume-bound)
gives
\[
\mu_G(B^{(j)})\ge
 \left(\frac{2^{-2t-1}\rho_t\lambda_j}{8}\right)^{U_{\rm aux}}.
\]
The retained \(k\) scales have \(\log(1/\lambda_j)=O(kH_0)\), so, using
\(|A_j|\ge(\alpha_t/2)|B^{(j)}|\),
\[
\min_j |A_j|\ge \frac{\alpha_t}{2}|G|
 \exp\!\left(-C U_{\rm aux}(W+t+kH_0)\right)
\]
for an absolute constant \(C\). Since \(L_t=\log(2/\alpha_t)\le L_0\),
the prefactor costs only \(O(L_0)\) in the logarithm. Conditional
on independent uniform \(x_j\in A_j\), the count branch gives a clique
probability \(p\ge\exp(-O(k^2L_0))\). In this same sampling space,
\[
\mathbb P(x_i=x_j)=\frac{|A_i\cap A_j|}{|A_i||A_j|}
 \le\frac1{\min_h|A_h|}.
\]
Thus \(\min_j|A_j|>2\binom{k}{2}/p\) suffices to leave positive probability
of a nondegenerate configuration. It is not necessary to pay the product
\(\prod_j\mu_G(B^{(j)})\) to control collisions. Consequently a sufficient
ambient size condition is
\[
\log|G|\ge C\!\left(k^2L_0+
 U_{\rm aux}(W+t+kH_0)\right).
\]
With \(U_{\rm aux}=O(k^{10}(\log k)^7)\), \(W=O(k^3(\log k)^2)\), and
\(t=O(k^2\log k)\), the dominant term is
\(U_{\rm aux}W=O(k^{13}(\log k)^9)\); the \(U_{\rm aux}t\) contribution is
only \(O(k^{12}(\log k)^8)\). This
recovers (21) and identifies precisely where the source-orbit volume saving
enters.
The [near-ambient reduction and increasing-prefix selection](bohr_orbit_compression.md#3-transfer-from-configurations-to-the-unrestricted-problem)
can therefore take $k$ to be a small constant times
$(\log n)^{1/13}/(\log\log n)^{9/13}$, rounded down. This gives
$\gg\log n/\log\log n$ compatible blocks of size $k$ and proves (1).
No rank, diameter, or sign restriction on the original real host
is needed. The result improves the lower bound, not its unknown
asymptotic order.
