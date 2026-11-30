# Why the dyadic modulus is special in centered-ball towers

This note rules out a direct replacement of the factor \(2\) by any fixed integer \(q>2\) in a natural radius-scaled version of Ruzsa's layered construction. The statement is restricted to that model; it is not a universal obstruction to non-dyadic constructions.

## The \(q\)-scale model

Fix an integer \(q\ge3\), dimension \(d\), and \(R>1\). Let
\[
R_i=(2/q)^iR,\qquad B_i=\mathbb Z^d\cap B_2(0,R_i),
\]
and let \(c\in\mathbb Z^d\) have first coordinate \(c_1>3R\) and all other coordinates zero. For \(0\le i\le T\), where \(T=\lfloor\log_{q/2}R\rfloor\), define
\[
A_i=2^ic+q^iB_i,\qquad A=\bigcup_{i=0}^T A_i.
\]
All host vectors have positive first coordinate. The layer \(A_i\) lies in the slab
\[
I_i=2^i[c_1-R,c_1+R],
\]
and the slabs are pairwise disjoint and ordered because \(c_1>3R\).

A sum of two points from \(A_i\) has first coordinate in
\[
2^{i+1}[c_1-R,c_1+R]=I_{i+1}.
\]
It therefore cannot be witnessed in any layer other than \(A_{i+1}\).

## A large independent residue class

Choose \(r=(1,0,\ldots,0)\in(\mathbb Z/q\mathbb Z)^d\). Since \(q>2\), \(2r\ne0\) modulo \(q\). Consider
\[
S=\{c+x:x\in B_0,\ x\equiv r\pmod q\}\subseteq A_0.
\]
If \(x,y\equiv r\pmod q\), then \(x+y\equiv2r\not\equiv0\pmod q\). A possible witness in \(A_1=2c+qB_1\) would require
\[
(c+x)+(c+y)=2c+qz,
\]
hence \(q\mid x+y\), a contradiction. No other layer can contain the sum by the slab separation. Thus \(S\) is sum-avoiding with respect to the entire host \(A\).

For fixed \(d,q\) and \(R\to\infty\), standard lattice-point counting gives
\[
|S|=(q^{-d}+o_{d,q}(1))|B_0|,
\qquad
|A|=\left(\frac{1}{1-(2/q)^d}+o_{d,q}(1)\right)|B_0|,
\]
because the layer sizes have asymptotic ratio \((2/q)^d\). The tail where \(R_i=O(1)\) contributes only \(O_{d,q}(\log R)=o(R^d)\). Hence
\[
M(A)\ge\left(q^{-d}(1-(2/q)^d)-o_{d,q}(1)\right)|A|.
\]
The host is not a subpolynomial-\(M(A)\) example.

In the usual Ruzsa scaling regime \(R=\exp(\Theta(d))\), an elementary cube count gives
\[
\log M(A)\ge d\log R-O(d\log(dq)),
\qquad
\log |A|\le d\log R+O(d).
\]
For fixed \(q\), this implies \(\log M(A)=(1-o(1))\log|A|\), far above the desired subpolynomial upper scale.

## The structural reason

For \(q=2\), every residue \(r\in(\mathbb Z/2\mathbb Z)^d\) satisfies \(2r=0\). Thus any two points in the same residue class have a sum divisible by \(2\), allowing the next layer to witness all same-class pairs and cap an independent set by one point per class.

For every \(q>2\), some residues satisfy \(2r\ne0\). A whole such residue class avoids the next-layer divisibility condition and remains independent. This pinpoints why the simple “same residue class contracts to the next layer” mechanism is intrinsically dyadic.

The argument says nothing about constructions that use several residue classes jointly, non-ball bodies, or a different witness mechanism.
