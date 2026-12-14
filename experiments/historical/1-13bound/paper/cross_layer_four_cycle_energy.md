# Cross-layer 4-cycles force energy in the witness palette

This is a precise bridge between a dense bipartite conflict pattern and
additive structure of its witness set. It does not handle the sparse-matching
regime, which is the main remaining obstruction.

Let $A$ lie in a torsion-free abelian group, and let $X,Y\subseteq A$ be
disjoint nonempty sets. Form the bipartite graph with sides $X,Y$, joining
$x\in X$ to $y\in Y$ when $x+y\in A$. Put
\[
 W=(X+Y)\cap A,\qquad a=|X|,\quad b=|Y|,\quad e=|E(X,Y)|.
\]
Write
\[
 E_+(W)=|\{(u_1,u_2,u_3,u_4)\in W^4:
                         u_1+u_4=u_2+u_3\}|.
\]
Let $R_4$ be the number of ordered rectangles
$(x_1,x_2,y_1,y_2)$, with $x_1\ne x_2$, $y_1\ne y_2$, for which all
four cross-pairs are edges. Then
\[
 R_4\le \min(a,b)E_+(W).                                      \tag{1}
\]

## Proof of the energy transfer

Map each rectangle to
\[
 (u_1,u_2,u_3,u_4)=
 (x_1+y_1,\ x_1+y_2,\ x_2+y_1,\ x_2+y_2).
\]
These four witnesses lie in $W$ and satisfy $u_1+u_4=u_2+u_3$.
For a fixed ordered witness quadruple, choosing $x_1\in X$ determines
\[
 y_1=u_1-x_1,\quad y_2=u_2-x_1,\quad x_2=u_3-y_1,
\]
so there are at most $a$ preimages. Choosing $y_1\in Y$ instead also
determines the other three vertices, giving at most $b$ preimages. This
proves (1). No injectivity of the witness-sum map is assumed.

## A lower bound from the number of edges

For distinct ordered $x,x'\in X$, let
$c_{x,x'}=|N(x)\cap N(x')|$. Then
\[
 R_4=\sum_{x\ne x'}c_{x,x'}(c_{x,x'}-1),\qquad
 S:=\sum_{x\ne x'}c_{x,x'}=\sum_{y\in Y}d(y)(d(y)-1).
\]
By Cauchy--Schwarz, $S\ge e^2/b-e$. Put
$S_0=\max(0,e^2/b-e)$. If $a\ge2$, another application of
Cauchy--Schwarz gives the exact useful bound
\[
 R_4\ge
 \max\!\left(0,\frac{S_0^2}{a(a-1)}-S_0\right).
\]
Indeed $R_4=\sum c^2-S\ge S^2/[a(a-1)]-S$, and the right-hand
quadratic is increasing once $S\ge a(a-1)/2$; below that point its
positive part is zero. Consequently, for $a,b\ge2$,
\[
 E_+(W)\ge
 \frac{1}{\min(a,b)}
 \max\!\left(0,\frac{S_0^2}{a(a-1)}-S_0\right).             \tag{2}
\]

In the balanced case $a=b=m$, if the edge density
$\delta=e/m^2\ge2/\sqrt m$, then
\[
 E_+(W)\ge \frac{\delta^4m^3}{8}.                           \tag{3}
\]
To see this, $S_0\ge \delta^2m^3-\delta m\ge\delta^2m^3/2$, and
the density assumption gives $S_0\ge2m(m-1)$. Hence
$R_4\ge S_0^2/[2m(m-1)]\ge\delta^4m^4/8$; divide by $m$ in
(1).

If additionally $|W|\le Rm$, then (3) implies
\[
 E_+(W)\ge \frac{\delta^4}{8R^3}|W|^3.                    \tag{4}
\]
Thus, when the right-hand coefficient is a positive constant, the usual
Balog--Szemerédi--Gowers theorem extracts a positive-proportion subset of
the witness palette with bounded doubling.

## Scope and the remaining gap

The estimate is useful when many edges create many 4-cycles and the palette
is not much larger than the layers. It identifies an additive-energy source
for the compatible-witness pullback route: a dense layer-to-layer graph
cannot have a small unstructured witness palette.

It does not address a bipartite matching (one edge per witness), or the
near-matching patterns that may suffice to keep a union of independent
layers' independence number at most $k$. In particular, for $e=\Theta(m)$
and $a=b=m$, condition (3) fails. Any proof of the square-root target still
needs a mechanism that either charges such sparse palettes through later
witness layers or combines the layers despite them.

The exact finite bookkeeping is checked by
[../code/verify_cross_layer_four_cycle_energy.py](../code/verify_cross_layer_four_cycle_energy.py).
