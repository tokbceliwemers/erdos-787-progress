# Published-backend fallback ledger for the conditioned-moment route

**Scope and verdict.** This note audits the fallback that keeps the two-moment
graph count but uses Beker's published, unchanged Proposition 3.4 and
Corollary 3.5 (arXiv:2501.10203v2), not the relative shift-sampling
replacement. Under the graph-count/trichotomy and nested-scale hypotheses
stated below, the local increments, their rank/width costs, the terminal
collision argument, and the near-ambient transfer fit together and give the
conditional configuration threshold
\[
  \log |G|\ge C k^{15}(\log(2k))^9
\tag{1}
\]
for initial density \(\alpha\ge c k^{-724}\) in an odd-order finite cyclic
group. The SSV transfer then gives
\[
 M(A)\gg \frac{(\log n)^{16/15}}{(\log\log n)^{8/5}}
\]
for positive integer hosts of size \(n\), and hence for real hosts after
preserving the finite conflict relation. This is an intermediate lower
bound, not a solution of the unrestricted square-root-order target.

I found no unmet hypothesis in the audited applications of the *published*
Beker backends, the terminal diagonal/collision step, or the SSV transfer.
The conclusion is conditional on the two-moment trichotomy in §1 of
[`conditioned_moment_configuration_bound.md`](conditioned_moment_configuration_bound.md)
and the explicit scale-uniformization/edge-mean setup below; this ledger does
not independently reprove those inputs or promote their internal-candidate
status.

## 1. Local setup and the two-moment stopping rule

At an iteration step let \(B=\operatorname{Bohr}(\Gamma;\rho)\) be regular
of physical rank \(d\), and let \(A\subseteq B\) have relative density
\(\alpha\ge c k^{-724}\). Write
\[
 L=\log(2/\alpha),\qquad H=L+\log(2k).
\]
Thus \(L,H=O(\log(2k))\) throughout. Choose fixed small constants
\(c_\delta,c_\gamma>0\), with \(c_\gamma\) sufficiently smaller than
\(c_\delta\), and set \(\delta=c_\delta k^{-2}\),
\(\gamma=c_\gamma k^{-2}\). Thus the uniformization gain
\(\gg\gamma\) is still \(\gg k^{-2}\), while endpoint-density errors
are small compared with the edge tolerance and Gram threshold. The
elementary 2k-candidate selection in
[`bohr_orbit_compression.md`, §6](bohr_orbit_compression.md#6-selection-of-nested-scales-improves-the-exponent-from-30-to-29)
uses
\[
 \lambda\asymp \frac{\alpha\gamma}{kd}
\]
and returns either an increment of relative size \(\gg\gamma\), or one
translate and \(k\) retained regular scales with both the ordinary and
half-dilated local densities in \([(1-\gamma)\alpha,(1+\gamma)\alpha]\).
For retained indices \(r_1<\cdots<r_k\), the actual scale facts are
\[
 (\lambda/2)^{2k}\le \lambda_{r_i}/\lambda_{r_j}\le\lambda
 \quad(i<j),\qquad \log(1/\lambda_{r_i})=O(kH).
\tag{2}
\]
The upper ratio is used in the local small-scale hypotheses; the lower ratio
is used only for the width. No stronger reindexed adjacent-ratio assertion
is needed.

For each retained scale put
\[
 A_i=A'\cap B^{(i)},\qquad
 \widetilde A_i=A'\cap (B^{(i)}/2),\qquad W_i=2\widetilde A_i,
\]
where \(A'\) is the translated current host. Then \(A_i\subseteq B^{(i)}\),
\(W_i\subseteq B^{(i)}\), and both have relative density
\(\alpha(1+O(\gamma))\) in their displayed boxes. For \(i<j\), use
\[
 f_{ij}(x,y)=1_{W_j}(x+y),\quad x\in A_i,\ y\in A_j,
 \quad \beta_{ij}=\mathbb E f_{ij}.
\]
If some \(|\beta_{ij}-\alpha|\ge c\delta\alpha\), use the edge branch
below. Otherwise every edge mean is \(\alpha(1+O(\delta+\gamma))\),
so \(\beta_{ij}\ge\alpha/2\) and the edge lower-density parameter in the
graph count is \(\alpha_*\asymp\alpha\).

Set
\[
 P=2\lceil C_0 k\log(2/\alpha_*)\rceil,\quad P_0=kP,\quad
 R=2\lceil5k\log(2k)\rceil,\quad \theta=(100k)^{-1}.
\]
The two-moment graph-count lemma says that either the normalized clique
count is at least \(4^{-(k-1)}\), or an edge has one of:
\[
 \|D-1\|_{L^P}\gg k^{-1},\qquad
 \|F\|_{U(R,P_0)}\ge1+\theta,\qquad
 \|J\|_{U(2,P)}^2\gg k^{-2},
\tag{3}
\]
where \(F=f/\beta\), \(D(x)=\mathbb E_yF(x,y)\), and \(J=F-D\).
The direct common-neighborhood prefix extraction in
[`relative_periods_configuration_bound.md`, §1](relative_periods_configuration_bound.md#1-extract-the-grid-anomaly-at-its-original-moment)
is elementary and is used only for the middle alternative: if a binary
kernel of mean \(\beta\) has \(U(R,P_0)\)-norm at least
\((1+\theta)\beta\), and \(P_0\theta\ge2\), there is a common-neighborhood
prefix \(T\) with
\[
 \mu_Y(T)\ge\tfrac12\beta^R,\qquad
 \|x\mapsto\mathbb E_{y\in T}f(x,y)\|_{L^{P_0}(X)}
       \ge(1+\theta/2)\beta.
\tag{4}
\]
Here \(P_0\theta\asymp C_0 k\log(2/\alpha_*)\), so the premise holds.
No almost-periodicity replacement is used anywhere in this ledger.

## 2. Published Beker statements and exact normalization

The unchanged statements used here are the following.

* **Proposition 3.4.** For regular rank-\(d\) Bohr sets
  \(B^{(1)},B^{(2)}\) with \(B^{(2)}\subseteq B^{(1)}_{c/d}\), if
  \(A_1,A_2\) lie in translates of a common nonempty \(B\), have relative
  densities \(\alpha_1,\alpha_2\), and for some integer
  \(p\ge C\varepsilon^{-1}\mathcal L(\varepsilon)\)
  \[
  \|\mu_{A_1}\circ\mu_{A_2}\|_{L^p(\mu_{B^{(1)}}*\mu_{B^{(2)}+x})}
       \ge(1+\varepsilon)\mu(B)^{-1},
  \]
  then
  \[
  d'\ll\varepsilon^{-2}p^2
       \mathcal L(\varepsilon\sqrt{\alpha_1\alpha_2})^2
       \mathcal L(\alpha_1)\mathcal L(\alpha_2),\qquad
  \rho'\gg\frac{\rho\varepsilon\sqrt{\alpha_1\alpha_2}}{d^3d'}.
  \tag{5}
  \]
* **Corollary 3.5.** If \(A_1,A_2\subseteq B\) have densities at least
  \(\alpha\), \(B'=B_{\lambda'}\) is regular with
  \(\lambda'\le c\varepsilon\alpha/d\), \(C\subseteq B'\) has density
  \(\gamma_C\), and
  \[
  |\langle\mu_{A_1}\circ\mu_{A_2},\mu_C\rangle-\mu(B)^{-1}|
       \ge\varepsilon\mu(B)^{-1},
  \]
  then one dense endpoint has an increment, with
  \[
  \widetilde d\ll\varepsilon^{-4}
       \mathcal L(\min(\varepsilon,\gamma_C))^2
       \mathcal L(\varepsilon\alpha)^2\mathcal L(\alpha)^2,
  \qquad
  \widetilde\rho\gg\frac{\lambda'\rho\varepsilon\alpha}
                                {d^5\widetilde d}.
  \tag{6}
  \]

These are Beker v2, not the improved formulas in the relative-sampling
note; see [Beker v2](https://arxiv.org/html/2501.10203v2). Throughout,
\(\mathcal L(u)=\log(2/u)\).

For \(W,C\subseteq B\), \(U\subseteq B\), and the convolution convention
in Beker, direct substitution gives the exact identity
\[
 \langle\mu_W\circ\mu_U,\mu_C\rangle
  =\frac{1}{\alpha_W\mu(B)}
       \mathbb E_{x\in C,y\in U}1_W(x+y),
 \qquad \alpha_W=\mu_B(W).
\tag{7}
\]
Thus a rectangle mean is compared with \(\alpha_W\), and no factor of
\(\mu(U)\) is missing. All applications of Corollary 3.5 below use
\(B=B^{(j)}\), dense endpoints \(W_j,A_j\subseteq B^{(j)}\), and carrier
\(C\subseteq B^{(i)}=B^{(j)}_{\lambda'}\). By (2),
\(\lambda'\le\lambda\ll\alpha k^{-3}/d\); since every relevant
\(\varepsilon\gg k^{-2}\), the exact hypothesis
\(\lambda'\le c\varepsilon\alpha/d\) holds after choosing the scale
constant small. The carrier box is regular because it is the retained
regular dilate. Every Proposition 3.4 application has endpoints in the
common reference \(B^{(j)}\); its two smoothing boxes are regular dilates
of the same frequency set, and their ratio is chosen in \([c/(2d),c/d]\),
so \(B^{(2)}\subseteq B^{(1)}_{c/d}\).

## 3. The five local branches with the original costs

The total relative density gain during an iteration is \(O(L_0)\), where
\(L_0=\log(2/\alpha_0)\), because the density is at most one. Branch
parameters below are fixed small constant multiples of the indicated
anomalies; such constants absorb the endpoint-density errors
\(O(\delta+\gamma)\).

### Uniformization and edge-mean discrepancy

The uniformization alternative gives gain \(\gg k^{-2}\) and adds no
auxiliary frequency. If edge means were not within \(O(\delta\alpha)\),
equation (7) with \(C=A_i\), \(U=A_j\) gives an absolute normalized
correlation discrepancy \(\varepsilon\asymp k^{-2}\). Here
\(\gamma_C=\mu_{B^{(i)}}(A_i)\asymp\alpha\). Equation (6) therefore
gives the raw local rank
\[
 \widetilde d\ll k^8 H^4L^2\le k^8H^6,
\tag{8}
\]
gain \(\gg k^{-2}\), and no endpoint-entropy width term beyond the common
scale cost. The branch is attempted before the graph count, so the count
stopping case has all \(\beta_{ij}\ge\alpha/2\).

### Degree anomaly D

For \(Z=D-1\), the trichotomy gives \(\|Z\|_P\gg k^{-1}\) and
\(|Z|\le\beta^{-1}+1\ll\alpha^{-1}\). Splitting at a constant multiple
of \(k^{-1}\), one sign has a carrier \(S\subseteq A_i\) with
\[
 \log(2/\mu_{B^{(i)}}(S))=O(P(L+\log(2k)))=O(kLH).
\tag{9}
\]
Its row-degree average has a fixed-sign discrepancy \(\varepsilon\gg k^{-1}\)
from \(\beta\). Equation (7) and \(\beta=\alpha(1+O(\delta))\),
\(\alpha_{W_j}=\alpha(1+O(\gamma))\) give the Corollary 3.5 hypothesis
with absolute values, so either sign is permitted. From (6),
\[
 \widetilde d\ll k^4(kLH)^2H^2L^2
       =O(k^6L^4H^4)=O(k^6H^8),
\tag{10}
\]
gain \(\gg k^{-1}\). The scale condition follows from (2); no carrier
entropy enters the Corollary 3.5 width formula.

### Centred Gram anomaly C

Take an edge with \(\|J\|_{U(2,P)}^2\ge c_*k^{-2}\) and define
\[
 K(x,x')=\mathbb E_{y\in A_j}J(x,y)J(x',y),\quad
 \sigma=\|K\|_{L^P(A_i^2)}=\|J\|_{U(2,P)}^2,\quad M=\beta^{-2}.
\]
Then \(|K|\le M\), and for every odd integer \(r\),
\[
 \mathbb E K^r=
 \mathbb E_{y_1,\ldots,y_r}
  \left(\mathbb E_x\prod_{a=1}^rJ(x,y_a)\right)^2\ge0.
\]
Since \(P\) is even, comparison of the positive and negative \((P+1)\)-st
moments gives
\[
 \|K_+\|_P\gg \sigma(\sigma/M)^{1/P}\gg k^{-2}.
\]
Indeed \(P\asymp kL\) and \(P^{-1}\log(M/\sigma)=O(1)\) for
\(\alpha\ge ck^{-724}\). Choose \(a\asymp k^{-2}\) with
\(\|K_+\|_P\ge2a\). Layer cake supplies \(q\ge1\) such that
\[
 E=\{(x,x'):K(x,x')\ge aq\},\quad \mu(E)\ge q^{-2P},
 \quad q\le M/a\ll\alpha^{-2}k^2.
\tag{11}
\]
Indeed, if every threshold failed, then for \(t\ge a\) one would have
\(\mathbb P(K_+>t)\le(t/a)^{-2P}\), and layer cake would give
\(\mathbb E K_+^P\le2a^P\), contradicting \(\|K_+\|_P\ge2a\).
Put \(v=\min(aq,1)\), so \(v\gg k^{-2}\). The positive Gram projection
in [`luna_c_local_bridge_2026-12-04.md`, §§2--5](luna_c_local_bridge_2026-12-04.md)
gives exactly one of:

1. a high-degree carrier \(C\subseteq A_i\) with
   \(\mathbb E_C d>2\beta\);
2. a signed degree carrier \(S\subseteq A_i\) with
   \(|\mathbb E_Sd-\beta|\gg v\beta\);
3. a positive rectangle \(S\times T\subseteq A_i\times A_j\) whose
   \(1_{W_j}(x+y)\)-mean is at least \((1+c v)\beta\).

In every carrier case, the set used as a degree carrier (call it
\(C_*\), whether it is the high-degree \(C\) or the low-degree \(S\))
obeys
\[
 h_*:=\log(2/\mu_{B^{(i)}}(C_*))
      =O(kL\log(2q)+H).
\tag{12}
\]
This follows by projecting the tail \(E\) to the chosen carrier, whose
\(A_i\)-density is at least \(q^{-2P}/2\), and using
\(\mu_{B^{(i)}}(A_i)\asymp\alpha\).
For the rectangle, the exact Gram identity and projection are as follows.
Write \(d(x)=\mathbb E_y1_{W_j}(x+y)\) and
\(d_0=\mu_{A_j}\{y:1_{W_j}(x_0+y)=1\}\), where \(x_0\) is a
low-degree first coordinate carrying a large Gram slice
\(S=\{x':K(x_0,x')\ge aq\}\). With
\(T=\{y:1_{W_j}(x_0+y)=1\}\),
\[
 \mathbb E_y1_{W_j}(x_0+y)1_{W_j}(x'+y)
      =d_0d(x')+\beta^2K(x_0,x').
\tag{13}
\]
The left side is at most \(d_0\), hence \(d_0\ge v\beta^2\); also
\(d_0\le2\beta\) by the low-degree choice. Averaging (13) over
\(y\in T\) gives
\[
 \mathbb E_{x'\in S,y\in T}1_{W_j}(x'+y)
   =\mathbb E_Sd+\frac{\beta^2}{d_0}\mathbb E_SK(x_0,x').
\tag{14}
\]
If \(|\mathbb E_Sd-\beta|\ge v\beta/4\), this is the signed-carrier
case. Otherwise the second term in (14) is at least \(v\beta/2\),
giving the positive rectangle. Since \(\mu_{A_j}(T)=d_0\), its density
in \(B^{(j)}\) satisfies
\[
 c v\alpha^3\le \alpha_T:=\mu_{B^{(j)}}(T)\le C\alpha^2,
 \qquad \mathcal L(\alpha_T)=O(H).
\tag{15}
\]
The high-degree and signed-carrier cases use (7) and Corollary 3.5 with
\(\varepsilon\asymp v\), so their raw rank is
\[
 d_{C,\mathrm{deg}}\ll
 v^{-4}(h_*+H)^2H^2L^2.
\tag{16}
\]
Their gain is \(\gg v\). All inputs in (6) are met because
\(\lambda'\ll\alpha k^{-3}/d\le c v\alpha/d\).

For the positive rectangle use (7), then Hölder on \(S\) to get
\[
 \|\mu_{W_j}\circ\mu_T\|_{L^p(\mu_{B^{(i)}})}
      \ge(1+c'v)\mu(B^{(j)})^{-1},\qquad
 p\asymp v^{-1}(h_*+H).
\tag{17}
\]
This \(p\) both absorbs the support factor \(\mu_{B^{(i)}}(S)^{1/p}\)
and exceeds Beker's unchanged threshold
\(C v^{-1}\mathcal L(v)\), since \(v\ge ck^{-2}\). To place the norm on
the Proposition 3.4 smoothing measure, take regular nested dilates
\(B_1=(B^{(i)})_{\lambda_1}\),
\(B_2=(B_1)_{\lambda_2}\), with
\(\lambda_1,\lambda_2\in[c/(2d),c/d]\). Beker's Lemmas B.11 and A.2
give a translate with norm at least \(2^{-1/p}\) times (17); this loss is
absorbed because \(p\gg v^{-1}\). Proposition 3.4 then applies with
reference \(B^{(j)}\), endpoints \(W_j,T\), and densities
\(\alpha_1\asymp\alpha\), \(\alpha_2=\alpha_T\). Its original rank
formula gives
\[
 d_{C,\mathrm{rect}}\ll
 v^{-4}(h_*+H)^2LH^3,
\tag{18}
\]
gain \(\gg v\). The box condition is exactly
\(B_2\subseteq(B_1)_{c/d}\). The width term from the sparse endpoint is
only \(O(\mathcal L(\alpha_T))=O(H)\), not \(O(h_*)\), because the
increment is on the dense endpoint \(W_j\).

For either C case, the **published** rank must be divided by gain, so the
tail expression is \(v^{-5}(h_*+H)^2\). With
\(q_*:=\min(q,a^{-1})\), \(v\asymp k^{-2}q_*\), (12), and
\(\log(2q)=O(H)\),
\[
 v^{-5}(h_*+H)^2
 \ll \begin{cases}
 k^{10}q^{-5}\bigl(k^2L^2\log^2(2q)+H^2\bigr),&q\le a^{-1},\\
 k^2L^2H^2,&q>a^{-1},
 \end{cases}
 \ll k^{12}L^2.
\tag{19}
\]
Here \(\sup_{q\ge1}q^{-5}\log^2(2q)<\infty\), and in the capped case
\(H=O(\log k)\). Multiplying (19) by \(H^2L^2\) from (16), or by
\(LH^3\) from (18), yields the common per-unit-gain bound
\[
 \frac{d_C}{\text{gain}}\ll k^{12}L^3H^3.
\tag{20}
\]

### Uncentred grid anomaly G

Apply (4) with \(X=A_i,Y=A_j\), and \(p=P_0\), to obtain a prefix
\(T\subseteq A_j\) with
\[
 \mu_{B^{(j)}}(T)\ge \tfrac14\alpha\beta^R,
 \qquad \log(2/\mu_{B^{(j)}}(T))=h_T=O(RL+L)=O(kH^2).
\tag{21}
\]
The map in (4) is the function \(x\mapsto\mu_T\{y:x+y\in W_j\}\).
Equation (7), pointwise in \(x\), says
\[
 (\mu_{W_j}\circ\mu_T)(x)
   =\frac{\mu(B^{(j)})^{-1}}{\alpha_{W_j}}
      \mathbb E_{y\in T}1_{W_j}(x+y).
\tag{22}
\]
The edge-mean and scale checks give \(\beta=\alpha(1+O(k^{-2}))\) and
\(\alpha_{W_j}=\alpha(1+O(k^{-2}))\). Extending the \(L^{P_0}\) norm
from \(A_i\) to \(B^{(i)}\) costs only
\(\mu_{B^{(i)}}(A_i)^{1/P_0}=1-O(L/P_0)=1-O(k^{-2})\). The two regular
convolution boxes and Lemmas B.11/A.2 cost \(2^{-1/P_0}=1-O(P_0^{-1})\).
Since \(\theta\asymp k^{-1}\), both losses leave an anomaly
\(\varepsilon\asymp k^{-1}\) in the exact Proposition 3.4 norm
hypothesis. Its moment requirement holds because
\(P_0\asymp k^2L\gg k\log(2k)\). With \(p=P_0\),
\(\alpha_1\asymp\alpha\), and \(\mathcal L(\alpha_2)=O(kH^2)\),
(5) gives the raw rank
\[
 d_G\ll k^2(k^2H)^2(kH^2)^2 H(kH^2)
       =O(k^9H^9),
\tag{23}
\]
and gain \(\gg k^{-1}\). Its extra log-width cost is
\(O(h_T)=O(kH^2)\). The common reference set for Proposition 3.4 is
\(B^{(j)}\), while its two smoothing boxes are nested regular dilates of
the source box \(B^{(i)}\); thus both its common-set and scale hypotheses
are satisfied.

### Transfer from the selected endpoint back to the current host

Beker's output on an endpoint \(D\) is
\(\|\mu_D*\mu_{\widetilde B}\|_\infty\ge
(1+c\varepsilon)\mu(B)^{-1}\), equivalently
\(\|1_D*\mu_{\widetilde B}\|_\infty\ge
(1+c\varepsilon)\alpha_D\), where
\(\mu_D=1_D/(\alpha_D\mu(B))\). If \(D=A_j\), then
\(A_j\subseteq A'\), and \(\alpha_D=(1+O(\gamma))\alpha\), so
monotonicity transfers the increment to \(A'\). If \(D=W_j=2\widetilde
A_j\), the automorphism \(x\mapsto2x\) gives
\[
 (1_{W_j}*\mu_{\widetilde B})(2z)
       =(1_{\widetilde A_j}*\mu_{\widetilde B/2})(z),
\]
and \(\widetilde A_j\subseteq A'\); this transfers the increment to
the current host at the half-dilated scale. Since \(\gamma\ll k^{-2}\le
\varepsilon\), the density comparison preserves a fixed fraction of every
branch's gain. The scale family already carries both the ordinary and
half-dilated frequency sets, so this transfer adds no auxiliary rank.

## 4. Cumulative rank, width, and the terminal diagonal check

Let \(g_s\) be the relative gain at step \(s\). Every nonterminal branch
has \(g_s\gg k^{-2}\), and the density is at most one, so
\[
 \sum_s g_s=O(L_0),\qquad t=O(k^2L_0),\qquad t_G=O(kL_0).
\tag{24}
\]
Using the raw ranks (8), (10), (16), (18), and (23),
\[
\begin{split}
 U&:=1+\sum_s|\Delta_s|\\
 &\ll k^{10}L_0H_0^6+k^7L_0H_0^8
       +k^{12}L_0^4H_0^3+k^{10}L_0H_0^9\\
 &=O(k^{12}(\log(2k))^7),
\end{split}
\tag{25}
\]
where the four terms charge edge, D, C, and G respectively. In particular,
the G total is \(O(k^{10}(\log(2k))^{10})\), absorbed by the C term.

The ordinary increment retains the current frequencies together with the
doubled/halved scale frequencies and adds \(\Delta_s\). If an increment
on \(W_j=2\widetilde A_j\) is pulled back by \(x\mapsto x/2\), its
inherited frequency set changes from
\(\Gamma\cup(\Gamma\circ\psi^{-1})\) to
\(\Gamma\cup(\Gamma\circ\psi)\), where \(\psi(x)=2x\); the auxiliary
characters are composed with the same automorphism and their number is
unchanged. Therefore
\[
 \Gamma_s\subseteq\Gamma_{s-1}\cup
       (\Gamma_{s-1}\circ\psi^{\sigma_s})\cup\Delta_s,
       \qquad \sigma_s\in\{-1,1\}.
\tag{26}
\]
The orbit-compression lemma in
[`bohr_orbit_compression.md`, §1](bohr_orbit_compression.md#1-effective-rank-for-the-volume-bound)
then bounds physical rank by \((2t+1)U\). By (24)--(25),
\(\log(2d_s)=O(\log(2k))=O(H_0)\), closing the rank term in the scale
cost.

Every step has common logarithmic width loss \(O(kH_0)\). For Corollary
3.5 the output width contains \(\lambda'\varepsilon\alpha/(d^5\widetilde d)\);
\(\log(1/\lambda')=O(kH_0)\) by (2), while
\(\mathcal L(\varepsilon\alpha)=O(H_0)\) and the logarithms of the
physical and auxiliary ranks are \(O(\log k)\). The rare carrier entropy
does not enter this width formula. Proposition
3.4 contributes the endpoint term \(O(h_T)=O(kH_0^2)\) on G steps; on
C-rectangle steps its sparse endpoint contributes only \(O(H_0)\).
Thus
\[
 W:=\log(2/\rho_t)
   =O(k^3L_0H_0+k^2L_0H_0^2)
   =O(k^3(\log(2k))^2).
\tag{27}
\]

At the stopping time, let \(A_j=A'\cap B^{(j)}\) denote the terminal
sets. They have \(|A_j|\ge(\alpha_t/2)|B^{(j)}|\), and each pair edge
has mean at least \(\alpha_t/2\). The graph-count case gives conditional
probability
\[
 p_{\rm cl}\ge4^{-(k-1)}(\alpha_t/2)^{\binom{k}{2}}
       \ge\exp(-Ck^2L_0)
\tag{28}
\]
that all off-diagonal sums \(x_i+x_j\) lie in their respective
\(W_j=2(A'\cap B^{(j)}/2)\). Thus every midpoint is in \(A'\); diagonal
midpoints are already in \(A'\). The local sampling sets are different
and may intersect, but for independent uniform \(x_i\in A_i,x_j\in A_j\),
\[
 \mathbb P(x_i=x_j)=\frac{|A_i\cap A_j|}{|A_i||A_j|}
                    \le\frac1{\min_h|A_h|}.
\tag{29}
\]
So it suffices that
\[
 \min_j|A_j|>2\binom{k}{2}/p_{\rm cl}.
\tag{30}
\]
This uses the same product sampling space as (28) and pays no product of
the \(k\) box volumes for diagonals.

For each terminal box, the source-orbit volume estimate is
\[
 \mu_G(B^{(j)})\ge
  \left(2^{-2t-1}\lambda_j\rho_t/8\right)^U,
 \qquad \log(1/\lambda_j)=O(kH_0).
\tag{31}
\]
Consequently
\[
 \log\min_j|A_j|\ge\log|G|-C U(W+t+kH_0)-O(L_0).
\]
Equations (28)--(31) show it is sufficient that
\[
 \log|G|\ge C\left(k^2L_0+U(W+t+kH_0)\right)
       \le C' k^{15}(\log(2k))^9.
\tag{32}
\]
The leading term is \(UW=O(k^{15}(\log k)^9)\); the \(Ut\) term is
\(O(k^{14}(\log k)^8)\). Once collisions are removed, the generators are
distinct and the midpoint configuration is nondegenerate.

## 5. Exact SSV near-ambient transfer

This section checks the structural transfer rather than treating the
exponent loss as a black box. The cited inputs are SSV
[Corollary 4.6 and Lemma 5.2](https://people.math.ethz.ch/~sudakovb/erdos-moser.pdf).
Suppose \(X\subseteq Y\subset\mathbb Z\),
\[
 |Y|\le(1+k^{-29})|X|,\qquad |X|\ge k^{32},
\tag{33}
\]
and there is no \(k\)-element subset \(S\subseteq X\) for which
\(x+x'\notin Y\) for every distinct \(x,x'\in S\). Let \(H_X\) be the simple graph whose distinct vertices
\(x,x'\in X\) are adjacent exactly when \(x+x'\in Y\). Its independence
number is at most \(k-1\). More generally, every induced subgraph on
\(V\subseteq X\), \(|V|\ge3k\), has at least \(|V|^2/(3k)\) edges by
Turán: the sharper lower bound
\(|V|(|V|-k+1)/(2(k-1))\) is at least this for \(|V|\ge3k\).
Every restricted edge-sumset is contained in \(Y\).

SSV Corollary 4.6 says that a graph on an \(n\)-point set with at least
\(n^2/(2K)\) edges and at most \(Cn\) distinct restricted edge sums
has a subset \(B\) of size at least \(n/(4K)\) with
\[
 |B+B|\le 2^{28}C^6K^{13}|B|.
\tag{34}
\]
Apply this first to \(X\), with \(K=3k/2\) and
\(C=|Y|/|X|\le2\). It gives \(B\subseteq X\),
\(|B|\gg |Y|/k\), \(|B+B|\ll k^{13}|B|\). Thus \(Y\) is an
\((c/k,C_0k^{13})\)-set in the sense of SSV Lemma 5.2. That lemma
supplies \(Y_0\subseteq Y\) with
\[
 |Y_0|\ge c_1 k^{-28}|Y|,\qquad (2Y_0)\cap Y=\varnothing.
\tag{35}
\]
Since \(|Y\setminus X|\le k^{-29}|X|\le k^{-29}|Y|\), for sufficiently
large \(k\) the set \(Y_2=Y_0\cap X\) satisfies
\[
 |Y_2|\gg |Y|/k^{28},\qquad 2Y_2\cap Y=\varnothing.
\tag{36}
\]
By \(|X|\ge k^{32}\), \(|Y_2|\ge3k\) for all sufficiently large
\(k\). Apply (34) again to the conflict graph induced on \(Y_2\), now
with \(C=|Y|/|Y_2|=O(k^{28})\) and \(K=3k/2\). The output
\(X'\subseteq Y_2\subseteq X\) obeys
\[
 |X'|\gg |X|/k^{29},\qquad |X'+X'|\ll k^{181}|X'|,
 \qquad 2X'\cap Y=\varnothing.
\tag{37}
\]
The exponent is \(6\cdot28+13=181\); the subset-size loss is one more
factor \(k\) after (34).

Plünnecke--Ruzsa gives \(|2X'-2X'|\ll k^{724}|X'|\). Choose an odd
integer \(N>4|2X'-2X'|\) with \(N\ll k^{724}|X'|\). Ruzsa's
Freiman-2 embedding lemma (Beker v2, Lemma 4.3) gives
\(X''\subseteq X'\), \(|X''|\ge|X'|/2\), Freiman-2-isomorphic to a
subset of \(\mathbb Z/N\mathbb Z\). Therefore the image has density
\(\gg k^{-724}\), and \(N\ge|X''|\gg |X|/k^{29}\). Taking
\[
 D(k)=\left\lceil\exp(C k^{15}(\log(2k))^9)\right\rceil
\tag{38}
\]
with a sufficiently large constant (absorbing the factor \(k^{29}\)),
\(|X|\ge D(k)\) puts \(N\) above the configuration threshold (32).

A nondegenerate configuration in the image pulls back: each midpoint
equation is the Freiman-2 equality
\(x_i+x_j=z+z\) with all four terms in \(X''\). Its generators are
distinct because the Freiman-2 map is injective. Since each pulled-back
midpoint \(z\in X''\subseteq X'\),
\(x_i+x_j=2z\in2X'\), contradicting \(2X'\cap Y=\varnothing\).
This proves that (33) forces a \(k\)-subset of \(X\) sum-free with
respect to \(Y\). The use of \(X\subseteq Y\) and the small difference
\(|Y\setminus X|\) is essential in (36); without it Lemma 5.2 need not
leave points in \(X\).

## 6. Prefix transfer and the 1/15 exponent

For a positive integer host \(A\) with \(|A|=n\), assume for contradiction
that it has no large ambient-independent set. Put
\[
 k=\left\lfloor c_0\frac{(\log n)^{1/15}}
                              {(\log\log n)^{3/5}}\right\rfloor
\]
with sufficiently small fixed \(c_0>0\). Then (38) is at most
\(n^{1/2}\) for large \(n\). Let \(Z_i\) be the prefixes of the
decreasing ordering of \(A\) with sizes \(2D(k)Q^i\), where
\[
 Q=\left\lceil4k^{29}(k\lceil\log n\rceil+1)\right\rceil.
\]
There are \(\gg\log n/\log\log n\) such prefixes and at most
\(\lceil\log n\rceil\) of them.

At the first prefix apply (33)--(38) with \(X=Y=Z_0\) to choose \(k\)
points. At a later prefix, let \(S\) be the points already selected and
put
\[
 X_i=Z_i\setminus\bigl(Z_{i-1}\cup(Z_{i-1}-S)\bigr).
\]
At most \((1+|S|)|Z_{i-1}|\le |Z_i|/(4k^{29})\) points are removed.
Hence \(|X_i|\ge D(k)\) and
\(|Z_i|\le(1+k^{-29})|X_i|\). Apply the near-ambient result to
\(X_i\subseteq Z_i\) to choose \(k\) new points sum-free with respect
to \(Z_i\). For two new positive points, any host witness is larger than
both and therefore lies in the decreasing prefix \(Z_i\). For an old
point \(s\in S\) and a new point \(x\), a host witness \(s+x\) is
larger than \(s\) and hence in \(Z_{i-1}\); the definition of \(X_i\)
removed every such \(x\). Thus the union remains independent with respect
to the whole host.

The number of selected blocks is \(\gg\log n/\log\log n\), so the final
independent set has size
\[
 \gg k\frac{\log n}{\log\log n}
 =\frac{(\log n)^{16/15}}{(\log\log n)^{8/5}}.
\]
For a finite real host, first retain a sign class (sums of two same-sign
numbers cannot be witnessed in the other sign class), then choose a
rational linear functional preserving positivity, distinctness, and all
finitely many true/false equations \(a+b=c\); clear denominators. The
integer proof preserves the ambient conflict graph exactly.

## 7. Audit ledger and remaining scope

| Interface | Checked condition | Outcome |
|---|---|---|
| Corollary 3.5 | Dense endpoints in \(B^{(j)}\); carrier in regular \(B^{(i)}\); \(\lambda'\le c\varepsilon\alpha/d\) | Met by (2), since \(\varepsilon\gg k^{-2}\) and \(\lambda\asymp\alpha k^{-3}/d\) |
| Proposition 3.4 | Endpoints in common \(B^{(j)}\); nested same-rank smoothing boxes; \(p\ge C\varepsilon^{-1}\mathcal L(\varepsilon)\) | Met in C-rectangle and G by the moment and smoothing checks above |
| Signed carrier | Corollary 3.5 uses absolute correlation deviation | Both signs handled |
| Sparse endpoint | Cor. 3.5 width does not charge carrier entropy; Prop. 3.4 width charges \(\mathcal L(\alpha_2)=O(H)\), not \(h_*\) | Met; output is on dense endpoint |
| SSV first application | No k-independent subset; restricted sums lie in Y | Met by Turán and exact witness membership |
| SSV Lemma 5.2 transfer | Need most of its output in X | Met exactly by \(|Y\setminus X|\le |Y|k^{-29}\) |
| SSV second application | \(|Y_2|\ge3k\); restricted sumset ratio \(O(k^{28})\) | Met from \(|X|\ge k^{32}\) |
| Freiman pullback | Only midpoint equalities among four points of \(X''\) must be preserved | Met by Freiman 2-isomorphism |
| Terminal nondegeneracy | Collision probability in same draw space | Met by (29)--(30) |

No additional published-backend hypothesis failed in these checks. The
first substantive dependency is the two-moment graph-count/trichotomy and
the stated local scale/edge-mean setup, whose status is the one recorded in
the source candidate. Even if those are accepted, (1) is only a
configuration-based \(1/15\) fallback. It does not resolve the unrestricted
square-root target or the moderate-drop shell/matching obstruction in the
current unrestricted proof plan.
