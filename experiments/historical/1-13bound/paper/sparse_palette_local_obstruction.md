# Sparse witness palettes can make a local block a clique

**Purpose:** rule out a tempting but invalid local reduction. A layer can
have a tiny independent set while every individual witness supports only a
single pair. The witness set itself then carries a large independent set,
so any global argument must track the new layer as well.

## General one-layer obstruction

Let `B={b_1,...,b_r}` be linearly independent over `Q`, with all
`b_i>0`, and let `H` be any simple graph on `[r]`. Form the
one-step host

\[
 W_H=\{b_i+b_j:ij\in E(H)\},\qquad A_H=B\cup W_H.
\]

Then `G_{A_H}[B]=H`, while `W_H` is sum-avoiding relative to `A_H`.
Indeed, linear independence makes distinct edge sums distinct and prevents
an edge sum from lying in `B`. A sum of two distinct members of `W_H`
has total coefficient sum `4` in the `b_i`, whereas every member of
`A_H` has coefficient sum `1` or `2`; hence it cannot lie in `A_H`.

Consequently, if `M(A_H)<=k`, then both
\[
 |E(H)|=|W_H|\le k,\qquad \alpha(H)\le k.
\]
For `r>k`, Turán applied to the complement of `H` gives
\[
 |E(H)|\ge\frac{r(r-k)}{2k}.
\]
Together with `|E(H)|<=k`, this implies `r<=2k`, and therefore
\[
 |A_H|=r+|E(H)|\le3k.
\]
The same conclusion is immediate when `r<=k`. Thus a generic
one-step encoding of an arbitrary dense graph by adding its edge sums
cannot produce a superlinear bad host. Large counterexamples must exploit
additional additive dependencies or repeated witness layers; the argument
does not bound those constructions.

## Exact construction

Fix \(r\ge2\), put \(b_i=5^i\) for \(0\le i<r\), and let
\[
 T=\{\pm b_i:0\le i<r\}.
\]
Let \(C\) consist of all nonzero sums \(x+y\) with distinct \(x,y\in T\),
and set \(A=T\cup C\).

Balanced base-five uniqueness applies to coefficient vectors with entries
in \(\{-2,-1,0,1,2\}\): if a nonzero relation has largest nonzero
coefficient at index \(h\), its leading term has magnitude at least
\(5^h\), while all lower terms have magnitude at most
\[
 2\sum_{j<h}5^j=\frac{5^h-1}{2}<5^h.
\]
Thus no such relation can vanish.

It follows that:

1. Every unordered pair of distinct, non-antipodal elements of \(T\) has a
   different nonzero sum, and none of these sums lies in \(T\).
2. The only zero sums of distinct elements of \(T\) are the \(r\)
   antipodal pairs \(\{b_i,-b_i\}\).
3. Hence \(|C|=\binom{2r}{2}-r=2r^2-2r\), \(|A|=2r^2\), and the conflict
   graph induced on \(T\) is \(K_{2r}\) minus a perfect matching. In
   particular, \(\alpha(G_A[T])=2\).
4. Every \(c\in C\) supports exactly one unordered conflict pair in \(T\);
   equivalently, \(|T\cap(c-T)|=2\). The palette has
   \(2r^2-2r=\Theta(|T|^2)\) colors, each a sparse matching.

Thus small independence in one block does **not** force any near-complete
reflection witness, even when the block itself is centrally symmetric.
This directly marks the limitation of
[approximate_witness_palette_rigidity.md](approximate_witness_palette_rigidity.md).

## Why the local obstruction does not give a counterexample to the problem

The positive two-term sums
\[
 P=\{b_i+b_j:0\le i<j<r\}\subset C
\]
form an independent set in the *whole* host \(A\). The sum of two distinct
members of \(P\) has a nonnegative base-five coefficient vector with total
coefficient sum \(4\), and coefficients at most \(2\). By the uniqueness
above, it cannot equal an element of \(T\) (one nonzero coefficient of
magnitude \(1\)) or \(C\) (two such coefficients). Therefore
\[
 M(A)\ge |P|=\binom r2,\qquad |A|=2r^2.
\]
In particular \(M(A)\ge |A|/8\) for every \(r\ge2\). The global
independent set is already a positive fraction of the host.
The example is not a bad-host construction; it shows that local palette
arguments must account for independent sets in their witness layer, rather
than trying to extract a near-complete color inside the original layer.

## Consequence for the proof program

The next reduction cannot be “small local independence implies one
near-complete witness.” A viable proof must couple successive witness
layers: either show that sparse-color local cliques force a large independent
set among their witnesses, or quantify enough cross-layer edges to prevent
that witness-set independence from combining with an independent set in the
original layer.
