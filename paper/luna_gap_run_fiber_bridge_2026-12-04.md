# Line-gap counts do not replace affine-lattice packing

**Conclusion.** A run-count bound on actual affine-mesh lines is not a
quantitative substitute for an absolute hole bound in the residue-packing
step of [the affine-lattice fiber argument](affine_lattice_fiber_bound.md),
even when every line has very few host points and the set contains genuine
ambient sum witnesses. The exact failed implication below has a fixed-rank,
fixed-parameter counterexample. The forced-center Ruzsa chain separately
shows why one cannot repair it by imposing a polynomial upper bound on every
gap length.

## The proposed run-to-packing implication

For a lattice \(\Lambda\) of rank \(r\), call a run on an affine lattice line a
maximal consecutive block of occupied points in the line's induced lattice
mesh. A tempting replacement for the absolute-hole hypothesis in the
modulo-\(q\Lambda\) argument is:

> **(GP), false.** If \(B\subseteq\Lambda\) has at most \(L\) points and at most \(s\)
> runs on every affine lattice line, and \(q>L\), then every coset of
> \(q\Lambda\) contains at most \(s\) points of \(B\). In particular,
> \(|B|\le s q^r\).

The linewise intuition is that a single run of length at most \(L<q\) has at
most one representative of a residue modulo \(q\). This is correct **on a
fixed line**. It does not control a single \(q\Lambda\)-coset spread over many
directions; that is exactly where the implication fails.

## Fixed-rank counterexample, including actual witnesses

Fix rank \(r=4\), \(\Lambda=\mathbb Z^4\), and \(q=3\). For odd \(R\ge1\), let
\[
 S_R=\{x\in\mathbb Z^4:\|x\|_2^2=4R^2\},\qquad B_R=3S_R.
\]
Every affine real line meets the Euclidean sphere of radius \(2R\) in at
most two points: substituting \(x=a+tv\), \(v\ne0\), into
\(\|a+tv\|_2^2=4R^2\) gives a quadratic with positive leading
coefficient. Hence every affine lattice line contains at most \(L=2\)
points of \(B_R\), and at most \(s=2\) runs (equivalently, at most one
missing interval between its first and last occupied points).

Nevertheless, \(B_R\subset3\mathbb Z^4\), so the entire set lies in the
single zero coset modulo \(3\Lambda\). Its size is unbounded with \(R\).
Indeed, Jacobi's four-square formula
\[
 r_4(n)=8\sum_{d\mid n,\ 4\nmid d}d
\]
gives
\[
 |B_R|=r_4(4R^2)\ge 8(2R^2)=16R^2,
\]
using the divisor \(2R^2\mid4R^2\), which is not divisible by \(4\) for
odd \(R\). Thus for the fixed tuple
\((r,s,L,q)=(4,2,2,3)\), the occupancy of one quotient fiber tends to
infinity. No finite bound on that occupancy can depend only on
\((r,s,L,q)\); in particular, the claimed bound \(\le s\) and the consequent
\(|B|\le s q^r\) are false.

This is not a witness-free artifact. The sphere \(S_R\), and hence \(B_R\),
contains the distinct-summand witness triple
\[
 u=(2R,0,0,0),\quad v=(-R,R,R,R),\quad w=(R,R,R,R),
 \qquad u+v=w.
\]
All three vectors have squared norm \(4R^2\); after scaling by \(3\), they
are an actual conflict in the full host \(B_R\). This example does **not**
assert that \(M(B_R)\) is small. Its exact purpose is to falsify the
geometric packing inference even for a set carrying genuine ambient
witnesses.

For contrast, the absolute-hole hypothesis used in the existing proof
directly controls a pair of points in one residue fiber: their difference
is \(q\gamma\), and the intervening affine-lattice segment has at least
\(q+1\) mesh points. If at most \(\eta\) are absent and \(q>L+\eta\), more
than the line cap \(L\) are occupied, a contradiction. A run count supplies
no bound on how many mesh points lie in the intervening gap, so this
segment argument cannot be repeated.

## Ruzsa calibration: a huge gap is compatible with small \(M(A)\)

Use the carry-free ordinary-lattice Ruzsa tower from
[the dense-shell obstruction](ruzsa_dense_shell_obstruction.md):
\[
 r=4^d,\quad c=Ce,\quad C=4r+1,\quad e=(1,\ldots,1),\qquad
 A_{\rm vec}=\bigcup_{i=0}^{r}2^i(c+B_{r-i}),
\]
where \(B_m=\{v\in\mathbb Z^d:\|v\|_2^2\le m\}\). Its carry-free
integer image has \(M(A)\le r2^d=2^{3d}\).

The exact center chain is also forced by the realized parallelogram
relations under every relation-preserving functional; see
[the Ruzsa relation-quotient calibration](ruzsa_relation_quotient_calibration.md),
Theorem 1. The interval length computed below is specifically in the
canonical \(\mathbb Z^d\) lattice model; gap length itself is not a
Freiman invariant under arbitrary embeddings.

On the center line \(\ell=\mathbb R e\), a point \(2^i(c+v)\) lies on
\(\ell\) only if \(v=te\) for an integer \(t\), so \(dt^2\le r-i\).
In the last two layers \(i=r-1,r\), this forces \(t=0\) for \(d\ge2\).
Every earlier layer lies below \(2^{r-1}Ce\): its line coordinate is at
most \(2^{r-2}(C+\sqrt{r/d})<2^{r-1}C\). Therefore the two last center
points \(2^{r-1}Ce\) and \(2^rCe\) are consecutive occupied blocks at the
top of this line section, with a single maximal missing interval between
them containing exactly
\[
 C2^{r-1}-1
\]
points of the primitive line mesh \(\ell\cap\mathbb Z^d=\mathbb Ze\).
Since \(\log M(A)=O(d)\) but
\(\log(C2^{r-1})\asymp r=4^d\), this gap length exceeds every fixed
polynomial in \(M(A)\) as \(d\to\infty\). Thus a uniform short-gap
assumption is incompatible with the forced-center Ruzsa chain; the known
upper bound on \(M(A)\) permits an exponentially long empty interval on an
actual line.

The chain itself only certifies \(r+1\) exact doubling centers; it does not
claim that the entire line section has only \(r+1\) runs. Other points in
the ball slices can create additional runs. The stated large-gap calculation
uses the final two layers, where the line intersections are exactly their
centers, and is unaffected by those other runs.

## What this falsification forces us to retain

The first line-local calculation (few runs imply a line-count cap after
using the actual source-to-target witness graph) may still be useful. It
cannot by itself replace the absolute-hole hypothesis in affine-lattice
packing: the sphere has bounded line occupancy and bounded run count, yet
arbitrarily many points collapse into one quotient fiber across directions.
The Ruzsa tower also forbids simply bounding every gap length by
\(k^{O(1)}\).

Any successful common-chart bridge must therefore retain more than
\((\text{line run count},\text{line occupancy})\). It needs either a
length-sensitive gap charge, or a multidirectional invariant that controls
the points of a \(q\Lambda\)-coset by the **actual ambient witness maps**
\(y\mapsto y+x\) across the layers. In particular, it must account for
whether the many same-coset points are supported by reusable witness
translations; a per-line interval count alone cannot do so. No unrestricted
bound on \(|A|\) is claimed here.
