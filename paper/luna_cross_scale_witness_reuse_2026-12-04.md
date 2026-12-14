# A disjoint-support obstruction to three-layer witness composition

## The tempting bridge and its failure

Let \(X,Y,U,Z\subset A\) be disjoint, with \(X,Y,U\) in lower dyadic shells and
\(Z\) above them. For a middle set \(M\subset A\), define
\[
 r(w)=|\{(x,y)\in X\times Y:x+y=w\}|,\qquad
 d(w)=|\{z\in Z:w+z\in A\}|.
\]
The number of composable two-step paths \(x+y=w,\ w+z\in A\) is exactly
\[
 P=\sum_{w\in M}r(w)d(w).
\]
It is tempting to infer a positive lower bound for \(P\) from large aggregate
edge counts \(E_1=\sum_{w\in M}r(w)\) and \(E_2=\sum_{w\in M}d(w)\), perhaps of
order \(E_1E_2/|M|\), when the middle shell has small local independence number.
This inference is false even for a positive-real host with exact ambient
independence number, four occupied dyadic shells, and each shell's local
independence at most half the ambient one.

## Exact construction

Fix \(m\ge1\). Choose
\[
X=\{x_1,\ldots,x_m\},\quad
Y=\{y_1,\ldots,y_m\},\quad
U=\{u_1,\ldots,u_{m+1}\},\quad
Z=\{z_1,\ldots,z_{m+1}\}
\]
so that all displayed generators are linearly independent over \(\mathbb Q\), and
place them respectively in the open intervals
\[
(1,1.01),\quad (2.20,2.25),\quad(3.50,3.55),\quad(7.50,7.55).
\]
Such a choice exists: at each step the rational span of the previously chosen
finite set is countable, while the interval is uncountable. Put
\[
W=X+Y=\{x_i+y_j:1\le i,j\le m\},\qquad
T=U+Z=\{u_a+z_b:1\le a,b\le m+1\},
\]
and define the positive host
\[
A=X\cup Y\cup W\cup U\cup Z\cup T.
\]
Linear independence makes all sums within \(W\) and \(T\) distinct, makes these
six displayed pieces pairwise disjoint, and rules out every additive equality
among two distinct elements of \(A\) other than
\[
x_i+y_j\in W,\qquad u_a+z_b\in T.
\]
Indeed, relative to the independent generators, elements of \(A\) have
coefficient vectors of the forms \(e_{x_i},e_{y_j},e_{u_a},e_{z_b},
e_{x_i}+e_{y_j},e_{u_a}+e_{z_b}\). A sum of two distinct such vectors is one
of the listed forms only for the two cross-family cases displayed above.

Therefore the conflict graph is exactly the disjoint union of
\(K_{m,m}\) on \(X\cup Y\), \(K_{m+1,m+1}\) on \(U\cup Z\), and isolated
vertices \(W\cup T\). Hence
\[
 k=M(A)=m+(m+1)+|W|+|T|
   =2m^2+4m+2=2(m+1)^2.
\]
Relative to \(a=\min A\in(1,1.01)\), the dyadic shells are
\[
 A_0=X,\quad A_1=Y\cup W\cup U,\quad A_2=Z,\quad A_3=T,
\]
with all intervening shells empty. Their local independence numbers are
\[
 p_0=m,\quad p_1=m^2+2m+1=(m+1)^2=k/2,\quad
 p_2=m+1,\quad p_3=(m+1)^2=k/2.
\]
Thus every occupied shell satisfies \(p_i\le k/2\).

There are \(E_1=m^2\) actual conflict edges from \(X\times Y\), witnessed in
\(W\subset A_1\), and \(E_2=(m+1)^2\) actual conflict edges from
\(U\times Z\), witnessed in \(T\subset A_3\). Both counts are \(\Theta(k)\).
Every first-stage witness has a unique representation in \(X\times Y\), and
every second-stage witness has a unique representation in \(U\times Z\).
Crucially, the first palette \(W\) and the second map's middle-domain \(U\)
are disjoint. For all \(x\in X,y\in Y,z\in Z\),
\[
(x+y)+z=x+y+z\notin A,
\]
again by linear independence and the listed coefficient-vector forms. Thus the
number of composable paths is exactly \(P=0\), although
\[
\frac{E_1E_2}{|A_1|}=m^2=\Theta(k).
\]
This disproves any positive lower bound on two-step path count that uses only
these two aggregate edge totals, the middle-shell size, and the local caps
\(p_i\le k/2\).

## What survives

The failure is not a counterexample to an asymptotic bound for \(n_{\max}(k)\):
this host has \(|A|=2m^2+6m+3=k+2m+1\). It falsifies the incidence-only
composition step. Aggregate edge counts do not say that the first witness
palette is reused as the second map's domain; even exact ambient membership and
small local shell independence do not force that overlap.

A valid three-layer argument must retain an overlap-sensitive quantity such as
\(\sum_w r(w)d(w)\), or prove independently that the two support sets overlap
substantially. The remaining route is therefore to combine an overlap bound
with a global independent-set budget (for example, the realized-degree/Caro--Wei
profile or a coherent forest of reflection matchings). This construction does
not falsify such a strengthened route, and its near-linear host size is
consistent with Ruzsa's calibration.
