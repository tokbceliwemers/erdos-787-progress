# Modular midpoint comparison: guarded fibers, prime hashing, and the remaining parity cost

**Date:** 2026-12-05  
**Scope:** A bounded modeling audit for finite positive-integer hosts. The result is a collision-free modular lift of controlled rank and an exact obstruction to treating that lift as a faithful conflict model. It does not improve the unrestricted square-root scale.

Let $A\subset\mathbb Z_{>0}$ be finite, $n=|A|$, and $k=\max(2,M(A))$, where $M(A)$ is the largest size of a subset whose distinct-member sums avoid $A$. Write
\[
A_j=A\cap[2^j,2^{j+1}).
\]
The magnitude-bin bound in [luna_magnitude_profile.md](luna_magnitude_profile.md) gives at most $k^3$ occupied bins.

## 1. Scalar-fiber endpoint-preserving baseline

For an occupied bin define $\kappa_j$ to be the independence number of the graph on $A_j$ whose edges are distinct pairs $a,b$ with $a+b\in A_{j+1}$. Every such independent set is independent in the full host: a sum of two distinct points in $A_j$ lies in $[2^{j+1},2^{j+2})$. Thus $\kappa_j\le k$ and
\[
\sum_j\kappa_j\le k^4. \tag{1}
\]

The grade map $\Psi(a)=(2^j,a)$ for $a\in A_j$ has an exact two-way relation property:
\[
\Psi(a)+\Psi(b)=\Psi(c)
\quad\Longleftrightarrow\quad
a,b\in A_j,\ c=a+b\in A_{j+1}.
\tag{2}
\]
Indeed, in one grade the first coordinate forces the target grade to be $j+1$, and the second coordinate is the original sum. For two different source grades, the first-coordinate sum $2^i+2^j$ is not a power of two. Therefore the graph of this model is the disjoint union of the same-bin graphs and has independence number $\sum_j\kappa_j\le k^4$. This is an endpoint-preserving scalar-fiber model: after dividing a fiber by $2^j$, it is an arbitrary subset of $[1,2)$ with the actual successor midpoint tests. No global rank-one claim is intended.

Any finite vector model used below can be encoded as positive integers without changing its relation graph. Choose an integer base larger than twice every coordinate appearing in a model point. Encode a vector by its base expansion. No coordinate sum carries, so equality of an encoded pair sum with an encoded model point is equivalent to coordinatewise equality.

There is also a witness-generated scalar tower. Choose a largest occupied bin $j_0$, so $|A_{j_0}|\ge n/k^3$, set $C_0=2^{-j_0}A_{j_0}$, and recursively put
\[
C_{t+1}=\left\{\frac{x+y}{2}:x,y\in C_t,\ x\ne y,\
2^{j_0+t}(x+y)\in A_{j_0+t+1}\right\}. \tag{3}
\]
Then $2^{j_0+t}C_t\subseteq A_{j_0+t}$, and every point of $C_{t+1}$ is an actual normalized witness from $C_t$. If nonempty, $\min C_{t+1}>\min C_t$ and $\max C_{t+1}<\max C_t$. The within-bin independence budgets still sum to at most $k^4$.

A square-root-order bound for these witness-generated guarded scalar towers implies the unrestricted bound: the first fiber retains at least $n/k^3$ vertices, and the whole tower has independence at most $k^4$. Conversely, any finite such tower with real coordinates has an exact positive integer realization. On the finitely generated torsion-free group spanned by its vector points, perturb the first-coordinate homomorphism to a rational one: preserve the strict positivity inequalities and avoid the finitely many hyperplanes for nonzero differences and false distinct-pair sum equations. Clear denominators. A signed real input first reduces to its larger nonzero sign, reflecting if needed. Thus this is an equivalent order problem, not merely a special case.

This is an exact guarded reduction, but nesting of the hull endpoints alone gives no quantitative contraction of the interior. If $s_t=|C_t|\ge2k$, Turán gives at least $s_t^2/(4k)$ source edges. A fixed sum is a matching, so it supports at most $s_t/2$ edges. Consequently the number of distinct next witnesses is only guaranteed to be
\[
|C_{t+1}|\ge \frac{s_t}{2k}. \tag{4}
\]
After $t$ iterations this can lose $(2k)^t$. The unresolved scalar issue is arbitrary interior holes despite nested hulls.

## 2. Modular lift: exact same-parity equations and their limit

Take distinct odd primes $p_1,\ldots,p_r$, let $P_*=\prod_\ell p_\ell$, and let $[z]_{p_\ell}$ denote the least residue in $[0,p_\ell-1]$. For $a\in A_j$ define
\[
u_\ell(a)=[2^{-j}a]_{p_\ell},\qquad
\Phi(a)=(2^j,2^ju_1(a),\ldots,2^ju_r(a)),
\tag{5}
\]
where $2^{-j}$ means the inverse of $2^j$ modulo $p_\ell$. The normalized residue vector belongs to the box
\[
P=\prod_{\ell=1}^r\bigl([0,p_\ell-1]\cap\mathbb Z\bigr).
\]

**Same-parity witness lemma.** Suppose $a,b\in A_j$, $a\ne b$, $a+b=c\in A_{j+1}$, and $u_\ell(a)\equiv u_\ell(b)\pmod 2$ for every $\ell$. Then
\[
\Phi(a)+\Phi(b)=\Phi(c). \tag{6}
\]
For each coordinate, $v_\ell=(u_\ell(a)+u_\ell(b))/2$ is an integer in $[0,p_\ell-1]$. It is congruent to $2^{-(j+1)}c$ modulo $p_\ell$, so it is exactly the least representative $u_\ell(c)$. This proves (6), including for an arbitrary actual witness $c$; no closure assumption on $A$ is used.

For each parity vector, choose one original representative per distinct image of an independent subset. These representatives are independent in $A$ by (6), even if other points of $A$ collide. Thus the same-parity comparison bounds independence in one grade by $2^rk$. On any affine line of integer points there are at most two parity vectors, since the points are indexed by a primitive integer step. Its local independence number is at most $2k$, independent of $r$.

The full lifted graph has no cross-grade edges by the first coordinate. If $\alpha_j$ denotes its independence number in grade $j$, then
\[
\alpha_j\le 2^r\kappa_j,\qquad
\alpha(\Phi(A))=\sum_j\alpha_j\le 2^rk^4. \tag{7}
\]
The factor $2^r$ is a genuine global parity tax. The line-local bound $2k$ does not bound the full lifted independence number.

Here is an exact stress test for any attempt to drop that tax. Let $H=2^j$, let $A$ contain every integer in $[H,4H)$, and let $p_1,\ldots,p_t$ be odd primes whose product $P_t$ is at most $H/2$. As $a$ ranges over the even integers in $[H,2H)$, the residue vector
\[
\bigl([2^{-j}a]_{p_\ell}\bigr)_{\ell=1}^t
\]
runs through every vector modulo the product: the even sequence has step $2$, which is invertible modulo $P_t$, and contains a full period. Every coordinate can have either parity, so choose one even $a_\sigma$ for each of the $2^t$ parity signatures $\sigma\in\{0,1\}^t$.

These $2^t$ points form an actual clique in the source bin: for distinct even $a,b\in[H,2H)$, their sum lies in $[2H,4H)\subset A$. But two different signatures have odd coordinate sum somewhere, so their lifted vector midpoint is not integral. The first coordinate forces any model target to be in grade $j+1$. Hence these selected lifted points are independent in the exact vector-sum model. This is a deterministic lost-conflict clique, not a counterexample to (6). The larger line-controlled version is recorded in [luna_modular_energy_line_barrier_2026-12-05.md](luna_modular_energy_line_barrier_2026-12-05.md), “A deterministic tiny-prime lift of full scalar bins”: there the lift has polynomial line population and still loses a clique of size $k_0^{\omega(1)}$. Thus line-population control plus many residue coordinates cannot by itself certify small global independence after modular lifting.

## 3. Collision control without a hull-size assumption

For a fixed prime list, two points in one grade collide under $\Phi$ exactly when their difference is divisible by every selected prime. The elementary deterministic bound is
\[
\mu_j:=\max_v|\{a\in A_j:\Phi(a)=v\}|
\le 1+\left\lfloor\frac{\max A_j-\min A_j}{P_*}\right\rfloor. \tag{8}
\]
This is a worst-case sufficient bound, not a necessary condition for a given sparse bin. In particular, requiring $P_*\gtrsim(\max A_j-\min A_j)/k^C$ is one sufficient way to ensure $\mu_j\le k^C$, but it is not necessary.

A random-prime hash gives a collision-free alternative after the endpoint-preserving small-height compression in [luna_rank_locked_tower_2026-12-05.md](luna_rank_locked_tower_2026-12-05.md), which supplies a positive integer host $B$ with $M(B)\le k$ and $\log\max B\le C_0k^2$.

Fix $D>3$ and put $P_0=\lceil k^D\rceil$. Let $\mathcal P$ be the primes in $[P_0,2P_0]$; by the prime number theorem, $|\mathcal P|\gg P_0/\log P_0$. For any nonzero difference $d$ of points of $B$, the number of primes in $\mathcal P$ dividing $d$ is at most
\[
\frac{\log|d|}{\log P_0}\le \frac{C_0k^2}{D\log k}.
\]
Hence the fraction of pool primes dividing a fixed $d$ is at most
\[
\theta\le C_1\frac{k^2}{P_0}\le C_2 k^{2-D}. \tag{9}
\]
For sufficiently large $k$ this is less than one. If $r$ distinct primes are sampled uniformly without replacement, the probability that all divide $d$ is at most $\theta^r$ (by the corresponding falling-factorial ratio).

Let $n=|B|$. Count colliding unordered pairs only within the same dyadic bin; pairs from different bins already have distinct first coordinates in (5). The expected number of collisions over the whole host is at most $n^2\theta^r/2$. Taking $r$ with $n^2\theta^r<1$ makes this expectation less than $1/2$, so some one common prime list has no collision in any bin. Since $n\le\max B\le\exp(C_0k^2)$, one can choose
\[
r=O\!\left(\frac{\log(2n)}{\log k}\right)
=O\!\left(\frac{k^2}{\log k}\right),
\tag{10}
\]
and this is smaller than the pool size for $D>3$ and large $k$. This is a global, common-list hash, not a separately chosen modulus for each grade. It makes every graded fiber injective while keeping $p_{\max}\le 2k^D$ polynomial in $k$.

The same argument can be localized to two designated bins of sizes $s,t$: replacing $n^2$ by $s^2+t^2$ yields one list injective on both in $r=O(\log(2s+2t)/\log k)$ coordinates. For a largest bin, $s\ge n/k^3$ and $t\le s$, so the required rank is still $O(\log(2s)/\log k+1)$. The common all-bin choice (10) avoids any interface issue when following several actual successor bins.

This resolves the collision/hull gate for the modular model: one may have injective fibers and polynomial coordinate width with $r=O(\log n/\log k)$. It does not resolve the parity gate.

## 4. Best checked transfer and why it remains circular

Write $p_{\max}=\max_\ell p_\ell$. Every affine line in the residue box contains at most $p_{\max}$ lattice points, hence at most that many holes. By the affine-line transfer in [affine_lattice_fiber_bound.md](affine_lattice_fiber_bound.md), a source line with local independence at most $2k$ has the uniform cap across the at most $k^3$ occupied magnitude bins
\[
L_{\rm line}\le 2k+k^3(8k+4p_{\max}). \tag{11}
\]
At a missing successor the source line is independent, hence has at most $2k$ points; at an occupied successor each step costs at most $8k+4p_{\max}$. With $p_{\max}\le2k^D$, this is polynomial in $k$. In this model the direct box bound $p_{\max}$ is already stronger than (11); the $2k$ local independence observation could matter in a lift without short coordinate widths.

Now choose a largest source fiber $Q_j$ among the original bins; let $s=|A_j|$ and $b=|Q_j|$. With the collision-free list, $b=s\ge n/k^3$. If $b<2^{r+1}k$, this already gives the elementary bound $b<2^{r+1}k$. Otherwise same-parity Turan gives at least
\[
e\ge \frac{b^2}{4\cdot2^rk}
\]
actual lifted source edges. Their targets lie in $Q_{j+1}$, of size at most $b$ by maximality; each fixed target sum is a matching and supports at most $b/2$ edges. Cauchy gives additive energy
\[
E(Q_j)\ge \frac{e^2}{b}\ge \frac{b^3}{16\cdot4^rk^2}. \tag{12}
\]
Polynomial BSG and weak Freiman--Ruzsa therefore give a subset of size $b\exp[-O(r+\log k)]$ lying in an affine span of dimension $O(r+\log k)$. The original line cap (11) survives because this is an actual subset in the lattice, not a replacement model. Residue packing with modulus $q=L_{\rm line}+p_{\max}$ gives
\[
\log b\le C(r+\log k)\log(2k+p_{\max}) \tag{13}
\]
for an absolute $C$.

With $p_{\max}\asymp k^D$, the transfer modulus in (11) has $\log q=O((D+3)\log k)$. The hash rank has $r=O(\log b/\log k)$ (up to the $O(\log k)$ loss from the number of bins). Substitution into (13) leaves an upper estimate of the form
\[
\log b\le C(D+3)\log b+O(D\log^2 k), \tag{14}
\]
not a contraction. Using the direct box line cap changes the packing modulus to at most $2p_{\max}$, but still leaves a term of order $r\log p_{\max}$, which is already the ambient box capacity. Thus randomized collision control removes the hull dependence but the available line-packing estimate still feeds back the full $\log b$ scale.

There is a one-generation actual-palette bound that avoids parity. If $s$ distinct original representatives are chosen from a source bin, $s\ge2k$, then the original conflict graph has at least $s^2/(4k)$ edges. Each actual target is a matching with at most $s/2$ edges, so at least $s/(2k)$ distinct actual target integers occur. Under the collision-free hash these targets remain distinct in the next fiber. Iteration still loses a factor $2k$ per generation, as in (4); the $k^3$-bin bound does not make that cumulative loss polynomial in $k$.

Finally, the same-parity box energy gives the best direct global palette estimate checked here. For $I_p=[0,p-1]\cap\mathbb Z$, let $r_p(s)$ count ordered representations as a pair sum. Direct summation gives
\[
\sum_{s\ {\rm even}}r_p(s)^2=
\begin{cases}
(p^3-p)/3,&p\ \text{even},\\
(p^3+2p)/3,&p\ \text{odd}.
\end{cases}
\]
For odd primes the ratio to $p^3$ is at most $11/27$, so the product box has even-vector-sum energy at most $(11/27)^r|P|^3$. If $b=|Q_j|\ge2^{r+1}k$, Cauchy on same-parity source edges yields at least
\[
|W_j|\ge \frac{b(b/|P|)^3}{4k^2}\left(\frac{27}{44}\right)^r \tag{15}
\]
distinct actual midpoint labels, where $W_j\subseteq Q_{j+1}$. This improves the crude full-box-energy factor but is exponentially small in $r$; for $r/\log k\to\infty$, it is smaller than every fixed inverse power of $k$.

## 5. Conclusion and exact remaining gate

The guarded scalar tower is exact and witness-generated, with nested hull endpoints and only the $(2k)^t$ worst-case mass loss. The modular lift preserves every actual same-bin equation whose endpoint residues have a common parity vector. Random prime hashing, after the known small-height compression, removes the hull/collision obstruction globally: it gives injective fibers with $r=O(\log n/\log k)$ and polynomial coordinate width. The full-interval parity-signature construction shows that the remaining $2^r$ loss is real for this comparison method, even for actual same-bin cliques; it is not fixed by line-population bounds.

The remaining gap is quantitative: one needs either a way to charge lost mixed-parity actual conflicts without paying $2^r$, or a stronger global structural bound than line-packing (13) that beats the $\log b$ feedback. Neither the witness-generated scalar hull nesting nor the checked parity-energy estimate (15) supplies it. No improvement to the unrestricted square-root scale follows from this pass.
