# Actual independence in a separated centered-ball tower

## Model

Let
\[
\Lambda_i=\operatorname{diag}(2^{-a_{i,1}},\ldots,2^{-a_{i,d}})\mathbb Z^d,
\quad a_{0,j}=0,\quad a_{i+1,j}-a_{i,j}\in\{0,1\},
\]
let \(B_i=\Lambda_i\cap B_2(0,R_i)\) with \(R_{i+1}\le R_i\le R_0\), and set
\[
A_i=2^i(c+B_i),\qquad A=\bigcup_{i=0}^T A_i,
\]
where \(c\in\mathbb Z^d\) has first coordinate \(c_1>8R_0\). Assume the layers are interpreted in the rational vector space before any generic integer Freiman-2 projection. Such a projection preserves the sum-conflict graph and hence \(M(A)\). Write
\[
H_i=2^i\Lambda_i,\qquad H_{i+1}\subseteq H_i.
\]
In each coordinate the index from \(H_i\) to \(H_{i+1}\) is 2 on an unchanged coordinate and 1 on a refined coordinate. Consequently
\[
H_i/H_{i+1}\cong (\mathbb Z/2\mathbb Z)^{u_i},
\]
where \(u_i\) is the number of unchanged coordinates. In particular this quotient has exponent two. Also \(A_i\subseteq H_i\), since \(c\in\mathbb Z^d\subseteq\Lambda_i\).

For \(i<T\), let \(r_i\) be the number of nonzero cosets of \(H_{i+1}\) occupied by \(A_i\). Then the following lower bound holds without any midpoint-closure assumption:
\[
\boxed{\ M(A)\ \ge\ |B_T|+\sum_{i<T}r_i.\ } \tag{1}
\]

### Proof of the glued quotient bound

Choose one element of \(A_i\) from each occupied nonzero coset of \(H_i/H_{i+1}\), for each \(i<T\), and include every element of \(A_T\).

First, a sum involving an element from level \(i\) and one from a later level \(j>i\) is too large in the first coordinate to belong to any level \(k\le i\): its first coordinate is at least
\[
2^i(c_1-R_0)+2^j(c_1-R_0)\ge 3\,2^i(c_1-R_0)>2^i(c_1+R_0),
\]
whereas every level \(k\le i\) has first coordinate at most \(2^i(c_1+R_0)\). For two elements of the same level \(i\), the analogous bound is \(2^{i+1}(c_1-R_0)>2^i(c_1+R_0)\). Thus sums cannot land in levels at or below the earlier level.

For two selected elements in the same level \(i<T\), their cosets are distinct nonzero classes \(g,h\in H_i/H_{i+1}\). Since this quotient has exponent two, \(g+h=0\) would imply \(g=h\); hence their sum is not in \(H_{i+1}\). For selected elements from levels \(i<j\), the earlier element is outside \(H_{i+1}\), while the later element lies in \(A_j\subseteq H_j\subseteq H_{i+1}\); their sum is again outside \(H_{i+1}\). Every level \(k\ge i+1\) lies in \(H_k\subseteq H_{i+1}\), so none of these sums can be a host element in a later level. Finally, two terminal-level elements have sum first coordinate at least \(2^{T+1}(c_1-R_0)>2^T(c_1+R_0)\), exceeding every host layer. The selected set is independent and has the size in (1). \(\square\)

The exclusion of the zero coset is essential to this gluing proof: an earlier element in \(H_{i+1}\), added to a later element, need not leave \(H_{i+1}\).

## Independent caps from radius drops

For any \(i<T\) and coordinate \(j\), the within-layer cap
\[
P_{i,j}=\{2^i(c+x):x\in B_i,\ x_j>R_{i+1}\}
\]
is sum-avoiding with respect to all of \(A\). Indeed, a sum of two level-\(i\) elements cannot land at a level \(k\le i\), by the first-coordinate estimate above. It cannot land at \(k\ge i+2\), since its first coordinate is at most \(2^{i+1}(c_1+R_0)<2^{i+2}(c_1-R_0)\). The only remaining candidate is level \(i+1\), where equality would require the midpoint of the two underlying ball points to belong to \(B_{i+1}\). Its \(j\)-th coordinate is still greater than \(R_{i+1}\), so this is impossible. Therefore
\[
M(A)\ge |P_{i,j}|\ge
\max\!\left(0,
\left\lfloor R_i2^{a_{i,j}}\right\rfloor-
\left\lfloor R_{i+1}2^{a_{i,j}}\right\rfloor
\right). \tag{2}
\]
The last inequality counts the axis points \(q2^{-a_{i,j}}e_j\) with \(R_{i+1}<q2^{-a_{i,j}}\le R_i\). The negative cap has the same size.

## Global bound for actual independence

The preceding cap estimate, together with a layer-max transversal, yields a complete bound for this tower model. Write
\[
\alpha_i=\min_{x\in B_i}2^i(c_1+x_1),\qquad
\beta_i=\max_{x\in B_i}2^i(c_1+x_1).
\]
The radius bound gives
\[
2^i(c_1-R_0)\le \alpha_i\le\beta_i\le2^i(c_1+R_0).
\]
Since \(c_1>8R_0\), the layer intervals are strictly separated and ordered: \(\alpha_{i+1}>\beta_i\).

For each layer choose one point \(z_i\in A_i\) with first coordinate \(\beta_i\). If \(i<j\), then \(z_i+z_j\) has first coordinate strictly greater than \(\beta_j\), so it cannot lie in any layer \(\le j\). On the other hand,
\[
(z_i+z_j)_1\le 2^i(c_1+R_0)+2^j(c_1+R_0)
\le \tfrac32\,2^j(c_1+R_0)
<2^{j+1}(c_1-R_0)\le\alpha_{j+1},
\]
where the strict inequality follows from \(c_1>7R_0\). Thus it cannot lie in a layer \(\ge j+1\), either. The transversal \(\{z_0,\ldots,z_T\}\) is sum-avoiding, and
\[
T+1\le k:=M(A). \tag{3}
\]
Also the entire terminal layer is independent: the sum of two of its elements has first coordinate at least \(2^{T+1}(c_1-R_0)>2^T(c_1+R_0)\), above every host layer. Hence
\[
|B_T|\le k. \tag{4}
\]
Neither assertion uses any subgroup or midpoint-closure condition.

For each coordinate put \(N_{i,j}=\lfloor R_i2^{a_{i,j}}\rfloor\). By (2),
\[
N_{i,j}-\left\lfloor R_{i+1}2^{a_{i,j}}\right\rfloor\le k.
\]
Because \(a_{i+1,j}\ge a_{i,j}\),
\[
\left\lfloor R_{i+1}2^{a_{i,j}}\right\rfloor\le N_{i+1,j},
\]
so \(N_{i,j}\le N_{i+1,j}+k\). The terminal axis points imply \(N_{T,j}\le |B_T|\le k\). Iterating and using (3) gives, for all \(i,j\),
\[
N_{i,j}\le N_{T,j}+k(T-i)\le k(T+1)\le k^2. \tag{5}
\]
At the initial layer \(a_{0,j}=0\), so \(\lfloor R_0\rfloor=N_{0,j}\le k^2\), and therefore \(R_0<k^2+1\). If \(R_0\ge e^{ad}\), this forces
\[
d\le a^{-1}\log(k^2+1)=O_a(\log(2k)). \tag{6}
\]
Finally, the Euclidean-ball lattice count is at most its coordinate box:
\[
|B_i|\le\prod_{j=1}^d(2N_{i,j}+1)\le(2k^2+1)^d.
\]
Together with \(T+1\le k\), this proves
\[
n=\sum_{i=0}^T|B_i|\le k(2k^2+1)^d,
\qquad \log n=O_a(\log^2(2k)). \tag{7}
\]
Thus this separated centered-ball diagonal tower satisfies \(M(A)\ge \exp(c_a\sqrt{\log n})\) for some \(c_a>0\), with no full midpoint-closure assumption.

The argument uses: (i) the common first-coordinate center and \(c_1>8R_0\), to separate levels and obtain the layer-max transversal; (ii) nonincreasing radii and the radius-drop caps (2); (iii) dyadic exponents that never decrease, to compare successive coordinate counts; and (iv) \(R_0\ge e^{ad}\), to bound dimension. It does not use the quotient-gluing estimate (1), nor any full midpoint closure. The conclusion is restricted to this specified tower family and is not a lower bound for arbitrary hosts.