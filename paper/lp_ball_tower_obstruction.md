# Fixed-ℓp geometry in the 2-adic ball tower

## Statement and scope

This note analyzes a precise fixed-\(\ell_p\) version of Ruzsa's
centered 2-adic ball tower. For fixed \(1<p<\infty\), use the radius
functional \(\Phi_p=\|\cdot\|_p^2\) for \(p\le2\) and
\(\Phi_p=\|\cdot\|_p^p\) for \(p\ge2\), and take the layer depth
\(L_d=\exp((\lambda+o(1))d)\). The standard residue-class upper bound
is matched, up to a factor \(1+o(1)\), by an explicit parity-transversal
independent set omitting one exceptional parity class per layer. Thus
this tower has

\[
\log M(A_d)=(\lambda+\log2)d+o(d),\qquad
\log|A_d|=\left(\frac{\lambda}{s_p}+o(1)\right)d^2,
\quad s_p=\max(p,2).
\]

Optimizing in \(\lambda>0\) gives the actual leading constant
\(2\sqrt{s_p\log2}\): it equals \(\sqrt{8\log2}\) for every fixed
\(1<p\le2\), and is larger for fixed \(p>2\). So changing to a
different fixed \(\ell_p\) ball does not improve this tower's constant.
This is a theorem about this particular centered, nested-ball family;
it says nothing about other bodies, variable norms, nonconvex gadgets,
or arbitrary upper constructions.

## Curvature functionals

Take \(\Lambda=\mathbb Z^d\), whose quotient \(\Lambda/2\Lambda\) has
size \(2^d\). Define

\[
\Phi_p(x)=\begin{cases}
\|x\|_p^2,&1<p\le2,\\
\|x\|_p^p,&2\le p<\infty.
\end{cases}
\]

For \(1<p\le2\), the \(\ell_p\) uniform-convexity inequality gives

\[
\left\|\frac{u+v}{2}\right\|_p^2
+(p-1)\left\|\frac{u-v}{2}\right\|_p^2
\le \frac{\|u\|_p^2+\|v\|_p^2}{2}.
\]

For \(p\ge2\), Clarkson's inequality gives

\[
\left\|\frac{u+v}{2}\right\|_p^p
+\left\|\frac{u-v}{2}\right\|_p^p
\le \frac{\|u\|_p^p+\|v\|_p^p}{2}.
\]

Thus, if \(u,v\in\mathbb Z^d\) are distinct and lie in the same
residue class modulo \(2\mathbb Z^d\), their midpoint is an integer
vector and

\[
\Phi_p\!\left(\frac{u+v}{2}\right)
\le \frac{\Phi_p(u)+\Phi_p(v)}2-\delta_p,
\qquad
\delta_p=\begin{cases}p-1,&1<p\le2,\\1,&p\ge2.
\end{cases} \tag{1}
\]

Here \(z=(u-v)/2\) is a nonzero integer vector, so \(\|z\|_p\ge1\).
The first inequality is the Ball--Carlen--Lieb uniform convexity
inequality; see [Ball--Carlen--Lieb, *Inventiones Mathematicae* 115
(1994)](https://doi.org/10.1007/BF01231769). The second is the standard
Clarkson inequality.

## Matching upper and lower bounds for the tower

Fix \(\lambda>0\), let \(L=L_d=\lfloor e^{\lambda d}\rfloor\), and
put

\[
B_j=\{x\in\mathbb Z^d:\Phi_p(x)\le j\delta_p\},\qquad
A_d=\bigcup_{i=0}^L2^i(c+B_{L-i}).
\]

Let \(R_L=(L\delta_p)^{1/s_p}\), where \(s_p=\max(p,2)\), and choose
\(c=(C,\ldots,C)\) with integer \(C>8R_L\). Then the layers are
positive and separated in their first coordinate. A same-layer sum can
only land in the next layer. For a cross-layer pair from levels \(i<j\),
the sum can only land back in the later layer \(j\); if it does, its
vector equation forces the earlier shifted vector \(c+u\) to be even
in every coordinate. A sufficiently large radix embedding of the finite
vector set into the integers preserves pair-sum relations; for example,
if all coordinates lie in \([0,H]\), any integer base \(Q>3H+1\)
works.

For the separation claim, put \(R=R_L\). A same-layer sum has first
coordinate in \([2^{i+1}(C-R),2^{i+1}(C+R)]\), strictly above the
maximum of layer \(i\) and below the minimum of layer \(i+2\). For
\(i<j\), a cross-layer sum has first coordinate at least
\[
2^j(C-R)+2^i(C-R)>2^{j-1}(C+R)
\]
and at most
\[
2^j(C+R)+2^i(C+R)\le\tfrac32\,2^j(C+R)<2^{j+1}(C-R).
\]
Thus it cannot land in a layer below \(j\) or above \(j\).

For the upper bound, (1) says that two distinct points from the same
parity class in layer \(i<L\) sum to a point in layer \(i+1\).
Thus an independent set uses at most one point from each of the \(2^d\)
parity classes per nonterminal layer. The terminal layer \(B_0\) is a
singleton, so

\[
M(A_d)\le L2^d+1. \tag{2}
\]

For the matching lower bound, set
\[
J_0=\left\lceil\frac{\Phi_p(\mathbf1)}{\delta_p}\right\rceil.
\]
This is polynomial in \(d\) for each fixed \(p>1\). For every layer
with \(j=L-i\ge J_0\), the ball \(B_j\) contains \(\{0,1\}^d\),
which represents every parity class. In each such layer choose one
representative from each parity class except the unique class
\(u\equiv c\pmod2\). Within a layer, two chosen points have distinct
parity vectors; their half-sum is not integral, so their sum cannot
lie in layer \(i+1\). Across two selected layers \(i<j\), the earlier
representative has \(c+u\) odd in at least one coordinate. But a sum
landing in layer \(j\) would require
\(c+u=2^{j-i}(w-v)\) for some \(v,w\in\mathbb Z^d\), impossible.
The coordinate separation excludes all other target levels. Add the
singleton terminal layer. This gives

\[
(L-J_0+1)(2^d-1)+1\le M(A_d)\le L2^d+1. \tag{3}
\]

Since \(J_0=\operatorname{poly}_p(d)=o(L)\), (3) yields

\[
\log M(A_d)=(\lambda+\log2)d+o(d). \tag{4}
\]

The largest radius is \(R_L\asymp_p L^{1/s_p}\). Coordinate-box
counting gives \(|B_L|\le(2R_L+1)^d\). Conversely, for each
\(j\in[L/2,L]\), the ball \(B_j\) contains a cube of side
\(\gg_p R_L/d^{1/p}\), so its size is at least
\((c_p R_L/d^{1/p})^d\). Summing these \(\Theta(L)\) layers proves

\[
\log|A_d|=\left(\frac{\lambda}{s_p}+o(1)\right)d^2. \tag{5}
\]

Combining (4)--(5), the actual leading constant for this family at
depth exponent \(\lambda\) is

\[
\frac{\log M(A_d)}{\sqrt{\log|A_d|}}
=\sqrt{s_p}\,\frac{\lambda+\log2}{\sqrt\lambda}+o(1).
\]

The minimum occurs at \(\lambda=\log2\) and equals
\[
2\sqrt{s_p\log2}=\begin{cases}
\sqrt{8\log2},&1<p\le2,\\
2\sqrt{p\log2},&p\ge2.
\end{cases}
\]
In particular, the residue-class certificate is sharp up to \(e^{o(d)}\)
for these towers; this is not just an upper estimate for \(M(A_d)\).

## Abstract homogeneous-potential version

The same calculation is not specific to \(\ell_p\). Suppose for each
dimension \(d\) there is an even, positive, degree-\(s\) homogeneous
potential \(\Phi_d\) and a constant \(C_0>0\), independent of \(d\),
such that
\[
d^{-C_0}\|x\|_\infty^s\le \Phi_d(x)
\le d^{C_0}\|x\|_\infty^s,
\]
and a decrement \(\delta_d\in[d^{-C_0},d^{C_0}]\) satisfying
\[
\frac{\Phi_d(u)+\Phi_d(v)}2-
\Phi_d\!\left(\frac{u+v}{2}\right)\ge\delta_d
\]
whenever \(u\ne v\) are integer vectors congruent modulo \(2\mathbb Z^d\).
Define \(B_j=\{x\in\mathbb Z^d:\Phi_d(x)\le j\delta_d\}\) and use
the same centered tower with \(L=\lfloor e^{\lambda d}\rfloor\).
Then
\[
\log M(A_d)=(\lambda+\log2)d+o(d),\qquad
\log|A_d|=(\lambda/s+o(1))d^2.
\]
Indeed, the decrement gives the one-per-parity-class upper bound.
Polynomial coordinate equivalence makes the largest coordinate radius
\(d^{O(1)}(L\delta_d)^{1/s}=e^{(\lambda/s+o(1))d}\), so a center
separates layers. Also \(\Phi_d(\mathbf1)/\delta_d\) is polynomial in
\(d\), so all but polynomially many nonterminal layers contain every
parity class. Choosing one representative from each class other than
\(u\equiv c\pmod2\) gives the matching independent-set lower bound;
the omitted class prevents cross-layer sums from landing in the later
layer. Finally, polynomial coordinate equivalence sandwiches the lattice
point count in each large ball between cubes of radii differing by only
polynomial factors, giving the stated volume asymptotic. Optimizing over
\(\lambda\) again yields \(2\sqrt{s\log2}\).

This criterion covers fixed \(\ell_p\) balls with \(s=2\) for
\(1<p\le2\) and \(s=p\) for \(p\ge2\), using (1). It isolates what
the standard ball-tower method uses: a polynomially sized lattice
midpoint decrement and a polynomially distorted coordinate volume. It
does not cover curvature whose midpoint decrement decays with radius,
non-homogeneous or changing layer potentials, or constructions not of
this tower form.

## Actual independence lower bound for separated \(\ell_p\) towers

The preceding calculation gives the leading constant for the fixed-ball
tower. There is also an exponent-level bound for more general
variable-radius, coordinate-refined \(\ell_p\) towers. Let
\[
\Lambda_i=\operatorname{diag}(2^{-a_{i,1}},\ldots,2^{-a_{i,d}})\mathbb Z^d,
\quad a_{0,j}=0,\quad a_{i+1,j}-a_{i,j}\in\{0,1\},
\]
\(R_i\) be nonincreasing, and
\(B_i=\Lambda_i\cap\{x:\|x\|_p\le R_i\}\). Suppose
\(A_i=2^i(c+B_i)\), with \(c_j>R_0\) for every coordinate and
\(c_1>8R_0\). Then the coordinate ranges of the layers are disjoint;
a same-layer sum can only land in layer \(i+1\), and a cross-layer sum
can only land in its later layer. Put \(k=M(A)\).

For each layer choose its point with largest first coordinate. These
\(T+1\) points are independent, so \(T+1\le k\). The terminal layer
is independent too, so \(|B_T|\le k\). For each \(i<T\) and
coordinate \(j\), the cap
\[
P_{i,j}=\{2^i(c+x):x\in B_i,\ x_j>R_{i+1}\}
\]
is independent: the midpoint of two cap points still has
\(j\)-coordinate greater than \(R_{i+1}\), hence is outside \(B_{i+1}\),
and the separation assumption excludes every other target layer. It
contains the axis points \(q2^{-a_{i,j}}e_j\) for
\(R_{i+1}<q2^{-a_{i,j}}\le R_i\). Therefore, writing
\(N_{i,j}=\lfloor R_i2^{a_{i,j}}\rfloor\),
\[
N_{i,j}-\lfloor R_{i+1}2^{a_{i,j}}\rfloor\le k.
\]
Since \(a_{i+1,j}\ge a_{i,j}\), this implies
\(N_{i,j}\le N_{i+1,j}+k\). At the terminal layer the \(2N_{T,j}+1\)
axis points all belong to \(B_T\), so \(N_{T,j}\le(k-1)/2\). Iterating
and using \(T+1\le k\) gives \(N_{i,j}\le k^2\) for every \(i,j\).

Consequently
\[
|A|=\sum_{i=0}^T|B_i|
\le k(2k^2+1)^d.
\]
If the initial radius satisfies \(R_0\ge e^{a d}\) for fixed \(a>0\),
then \(\lfloor R_0\rfloor=N_{0,j}\le k^2\), and hence
\(d\le (2/a)\log k+O_a(1)\). Thus
\[
\log|A|=O_a((\log(2k))^2),\qquad
k\ge \exp(c_a\sqrt{\log|A|})
\]
for a constant \(c_a>0\). The proof is independent of \(p\); it
extends the axis-count argument for Euclidean towers. The condition
\(R_0\ge e^{ad}\) holds in the exponential-in-dimension parameter
regime used in the curvature/volume optimization above. It is a
restricted-family exponent bound, not a lower bound for arbitrary
finite sets.

## Endpoint \(p=1\)

The argument genuinely stops at \(p=1\): for even \(m\),
\(u=(m,0)\) and \(v=(0,m)\) are congruent modulo \(2\mathbb Z^2\),
but \(\|(u+v)/2\|_1=\|u\|_1=\|v\|_1=m\). There is no positive
uniform radial decrement to charge to successive layers. This is a
failure of this layer certificate, not evidence that an \(\ell_1\)
construction with some different mechanism cannot work.

## Dimension-dependent exponents

The fixed-\(p\) calculation extends to dimension-dependent exponents.
Below we handle every sequence \(p_d\in(1,2]\), including the critical
and supercritical decay rates of \(p_d-1\), and every sequence
\(p_d\ge2\) by a subsequence split. These are still results only for
the same centered, separated tower, not for arbitrary upper
constructions. Let the layer depth be \(L_d=\lfloor e^{\lambda d}\rfloor\),
with fixed \(\lambda>0\).

### The range \(1<p_d\le2\)

Set \(\delta_d=p_d-1\), \(c_d=d^{-1}\log(1/\delta_d)\), and assume
\(c_d\to c<\lambda\). Use
\(\Phi_d(x)=\|x\|_{p_d}^{2}\) and
\(B_j=\{x:\Phi_d(x)\le j\delta_d\}\). Uniform convexity gives the
same midpoint decrement \(\delta_d\) for every \(d\). The number of
layers omitted in the parity-transversal lower bound is at most
\[
J_0=\left\lceil\frac{d^{2/p_d}}{p_d-1}\right\rceil
 =\exp(cd+o(d))=o(L_d),
\]
so \(\log M(A_d)=(\lambda+\log2)d+o(d)\). The outer radius is
\[
R_d=(L_d\delta_d)^{1/2}
 =\exp\bigl(((\lambda-c)/2+o(1))d\bigr).
\]
For \(j\in[L_d/2,L_d]\), the corresponding radius
\(R_j=(j\delta_d)^{1/2}\) satisfies \(R_j\asymp R_d\). The ball lies
in the coordinate box \([-R_j,R_j]^d\), and it contains the integer
cube \([0,\lfloor R_j/d^{1/p_d}\rfloor]^d\), since every point of that
cube has \(p_d\)-th power sum at most \(R_j^{p_d}\). Thus
\[
 d\log R_d-\frac d{p_d}\log d-O(d)
 \le \log|B_j|\le d\log R_d+O(d).
\]
Summing the \(\Theta(L_d)\) layers in this range adds only
\(O(d)\) to the logarithm. As \(\log R_d=((\lambda-c)/2+o(1))d\),
the \(O(d\log d)\) box/cube discrepancy is lower order, and consequently
\[
\log|A_d|=\left(\frac{\lambda-c}{2}+o(1)\right)d^2,
\]
and hence
\[
\frac{\log M(A_d)}{\sqrt{\log|A_d|}}
 =\frac{\sqrt2(\lambda+\log2)}{\sqrt{\lambda-c}}+o(1).
\]
For fixed \(c<\lambda\), minimizing over \(\lambda\) gives
\(\lambda=2c+\log2\) and the constant
\[
2\sqrt{2(c+\log2)}\ \ge\ \sqrt{8\log2}.
\]
Thus subexponential decay of \(p_d-1\) (\(c=0\)) recovers the usual
constant, while exponential decay worsens it. This covers the regime
where the decrement is exponentially small at a finite exponential rate.

### Critical and supercritical decrement decay

The remaining lower-endpoint regime cannot yield a smaller ratio. Every
layer is nonempty, and the same separation argument used above gives an
independent set of size at least \(L_d+1\): choose a point with maximal
first coordinate in each layer. A sum from two selected layers can only
land in the later layer, but its first coordinate exceeds the maximum in
that layer. Thus
\[
\log M(A_d)\ge \log(L_d+1)=\lambda d+o(d).
\]
If \(c_d\to\lambda\), then \(\log R_d=(\lambda-c_d)d/2+o(d)=o(d)\).
The coordinate-box bound yields
\[
\log|A_d|\le \log(L_d+1)+d\log(2R_d+1)=o(d^2),
\]
so \(\log M(A_d)/\sqrt{\log|A_d|}\to\infty\). If
\(c_d\to c\in(\lambda,\infty]\), then \(L_d\delta_d\to0\), and eventually
\(B_{L_d}=\{0\}\), since every nonzero integer vector has
\(\ell_{p_d}\)-norm at least one. In that case \(|A_d|=L_d+1\), and
the ratio again diverges.

Consequently the lower-endpoint conclusion extends to **arbitrary
sequences** \(1<p_d\le2\): for fixed \(\lambda>0\), every subsequence
has a further subsequence on which \(c_d\) converges in
\([0,\infty]\). A finite limit below \(\lambda\) is covered by the
previous calculation and gives a constant at least
\[
\sqrt2\,\frac{\lambda+\log2}{\sqrt\lambda};
\]
a limit at or above \(\lambda\) gives a diverging ratio. Optimizing over
\(\lambda\) proves the lower bound \(\sqrt{8\log2}\) for every
dimension-dependent \(p_d\in(1,2]\) in this tower.

### The range \(p_d\ge2\)

If \(p_d=o(d/\log d)\), use
\(\Phi_d=\|\cdot\|_{p_d}^{p_d}\), with decrement one. The
parity-transversal omits only \(J_0=d\) layers. For
\(j\in[L_d/2,L_d]\), the ball has radius \(R_j=j^{1/p_d}\) and lies
in \([-R_j,R_j]^d\), while it contains the integer cube of side
\(\lfloor R_j/d^{1/p_d}\rfloor+1\). Here
\(\log(R_j/d^{1/p_d})=(\lambda d-O(\log d))/p_d\to\infty\).
The upper box bound and lower cube bound therefore give
\[
\log|A_d|=\frac{\lambda d^2}{p_d}
 +O\!\left(\frac{d\log d}{p_d}+d\right)
 =\left(\frac{\lambda}{p_d}+o(p_d^{-1})\right)d^2.
\]
Also
\[
\log M(A_d)=(\lambda+\log2)d+o(d).
\]
The optimized ratio is \(2\sqrt{p_d\log2}+o(\sqrt{p_d})\); its
liminf is at least the \(p=2\) value, and it diverges if
\(p_d\to\infty\). If instead
\(p_d\ge c_0d/\log d\) along a subsequence for some \(c_0>0\), the
outer radius is polynomial in \(d\), so \(\log|A_d|=O(d\log d)\),
while the parity-transversal lower bound still gives
\(\log M(A_d)=(\lambda+\log2)d+o(d)\). The ratio then diverges.

Together the two ranges show that every dimension-dependent sequence
\(p_d>1\) in this tower satisfies
\[
\liminf_{d\to\infty}\frac{\log M(A_d)}{\sqrt{\log|A_d|}}
\ge\sqrt{8\log2}.
\]
For the upper range, take any subsequence along which the ratio has its
liminf. Either a further subsequence has \(p_d\ge c_0d/\log d\) for
some \(c_0>0\), where the ratio diverges, or a further subsequence has
\(p_d=o(d/\log d)\). In the latter case, extract once more so that
\(p_d\to p\in[2,\infty]\); the first upper-range calculation gives
\(2\sqrt{p\log2}\ge\sqrt{8\log2}\) for finite \(p\), and divergence
for \(p=\infty\). This is a lower bound on the ratio for the stated
tower family.

These statements concern only the displayed separated 2-adic
\(\ell_{p_d}\)-ball towers. They do not constrain other upper-bound
constructions or arbitrary hosts.
