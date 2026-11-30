# Disjoint-union padding defeats the high-size path-radius dichotomy

## Result

The tempting repair to the failed universal short-path claim is also false:

> There are no absolute constants \(C_0,C_1\) such that every positive
> integer host \(A\), with \(k=M(A)\), satisfies either
> \(|A|\le k^{C_0}\), or has a maximum independent set \(I\) with
> \(D(I,A)\le C_1\log(2k)\).

The failure is a padding phenomenon. A large Ruzsa host controls the
size/independence profile, while a much smaller disjoint additive component
forces every maximum independent set to have a long witness path.

## Additive disjoint-union lemma

Let \(X,Y\subset\mathbb Z_{>0}\) be finite, and choose an integer
\(Q>2\max Y\). Put
\[
                         A=QX\cup Y.
\]
Then \(G_A\) is the disjoint union of the scaled copy of \(G_X\) and
\(G_Y\). Indeed:

* For distinct \(x,x'\in X\), the sum \(Qx+Qx'=Q(x+x')\) lies in \(QX\)
  exactly when \(x+x'\in X\), and it cannot lie in \(Y\).
* For \(y,y'\in Y\), \(y+y'<Q\le Q\min X\), so the sum cannot lie in
  \(QX\); its membership in \(A\) is exactly its membership in \(Y\).
* A cross-sum \(Qx+y\) exceeds \(\max Y\) and is not divisible by \(Q\),
  since \(0<y<Q\). Thus it lies in neither component.

Consequently,
\[
M(A)=M(X)+M(Y).
\]
Every maximum independent set is the union of maximum independent sets
from the two components. Moreover, witness paths cannot cross between the
components, so for every such \(I=QI_X\cup I_Y\),
\[
D(I,A)=\max\bigl(D(I_X,X),D(I_Y,Y)\bigr).
\tag{1}
\]

## The dichotomy fails even for relation-connected hosts

One might try to rescue the unqualified dichotomy by restricting to hosts
connected through their additive relations. That does not work either.

Define the **sum-relation hypergraph** \(\mathcal H(X)\) to have vertex set
\(X\) and a hyperedge \(\{x,y,z\}\) whenever \(x\ne y\) and \(x+y=z\in X\).
Its connected components are genuine additive components: if \(x,y\)
belong to one component and \(x+y\in X\), then the witness \(z\) is in
that component; no distinct-pair sum crosses components. Thus \(G_X\)
is the disjoint union of the conflict graphs on these components.
If \(\mathcal H(X)\) has \(s\) components, then \(s\le M(X)\), since
independence numbers add and each nonempty component has independence at
least one.

The formalized Ruzsa family in
[AsymptoticClosureStandalone.lean](../proofs/AsymptoticClosureStandalone.lean),
theorem ruzsa_quasipolynomial_nat, supplies positive integer hosts \(X_m\)
with
\[
 |X_m|\ge 2^{2m^2+4m},\qquad M(X_m)\le K_m:=8m\,2^{4m}.
\tag{2}
\]
Let \(C_1,\ldots,C_s\) be the relation-hypergraph components of \(X_m\).
The component count above gives \(s\le M(X_m)\le K_m\). Choose an anchor
\(a_j\in C_j\) from each component.

Now take the long-path host \(Y_N=T\cup U\) from
[short_generator_path_reduction.md](short_generator_path_reduction.md).
Its relation hypergraph is connected: the span-one relations
\(t_i+(t_{i+1}-t_i)=t_{i+1}\) connect all centers, and every difference
vertex belongs to a relation triple. The star at \(t_0\) has
\[
d_0=|\{s:1\le s\le\lfloor\sqrt N\rfloor,\ s\equiv1\pmod3\}|
=\Theta(\sqrt N)
\]
leaves. Set \(N_m=K_m^4\), so \(d_0\gg s\), and choose distinct leaves
\(y_1,\ldots,y_s\in U\) from that star. For an integer
\(Q>2\max Y_{N_m}\), define
\[
 A_m=QX_m\cup Y_{N_m}\cup\{z_1,\ldots,z_s\},\qquad
 z_j=Qa_j+y_j.
\tag{3}
\]
The sum relations in \(A_m\) are exactly those internal to \(X_m\) and
\(Y_{N_m}\), together with the bridges \(Qa_j+y_j=z_j\). For a cross-sum
\(Qx+y\) to hit a bridge vertex, the difference of its \(Y\)-parts has
absolute value less than \(Q\), so it must be the designated pair
\((x,y)=(a_j,y_j)\). Sums within \(Y\) are below \(Q\), and sums within
\(QX_m\) have residue zero, so neither creates a bridge vertex.
Each \(z_j\) has nonzero residue \(y_j\pmod Q\). A sum \(z_j+Qx\)
cannot land in \(A_m\); a sum \(z_j+z_\ell\) could be a bridge vertex
only if \(y_j+y_\ell=y_h\in U\), impossible since \(U\equiv1\pmod3\)
and \(U+U\equiv2\pmod3\). Finally, \(z_j+y\) could be a bridge vertex
only if \(y_j+y=y_h\in U\): this is impossible for \(y\in U\) by the
same residue argument, and for \(y\in T\) because a \(T+U\) sum in
\(Y_N\) lands in \(T\), not \(U\). These checks show that each \(z_j\)
is an isolated conflict-graph vertex and that \(\mathcal H(A_m)\) is
connected.

At the conflict-graph level, (3) adds only the matching edges
\(\{Qa_j,y_j\}\) to \(G_{X_m}\sqcup G_{Y_{N_m}}\); every \(z_j\) is
isolated. Therefore
\[
 M(Y_{N_m})\le M(A_m)\le K_m+M(Y_{N_m})+s.
\tag{4}
\]
For the lower bound, take a maximum independent set in \(Y_{N_m}\) and
all the isolated vertices \(z_j\), with no vertices from \(X_m\). Since
\(M(Y_{N_m})=\Theta(N_m^{3/2})=\Theta(K_m^6)\),
\[
 M(A_m)=\Theta(K_m^6),\qquad \log M(A_m)=\Theta(m).
\tag{5}
\]

For large \(m\), \(d_0-s\ge2\). In any maximum independent set of
\(G_{A_m}\), no center \(t_i\) with \(i\le N_m-5\) is selected:
an unaffected such center can be replaced by all its leaves; \(t_0\)
can be replaced by its at least two leaves not used by bridges. Starting
at \(t_0\), every allowed generator step therefore moves to a center
\(t_{i+s}\), with \(s\le\lfloor\sqrt{N_m}\rfloor\), and cannot terminate
before the last four centers. Thus every maximum independent set satisfies
\[
 D(I,A_m)\ge
 \left\lceil\frac{N_m-4}{\lfloor\sqrt{N_m}\rfloor}\right\rceil
=\Omega(\sqrt{N_m})=\Omega(K_m^2).
\tag{6}
\]

The Ruzsa host \(X_m\) lies in \(2m\) coordinates with radius parameter
\(R_m=8m2^{2m}\), so
\(|X_m|\le(R_m+1)(2R_m+1)^{2m}\). Consequently
\(\log|A_m|=\Theta(m^2)\). For every fixed \(C_0\),
\(|A_m|>M(A_m)^{C_0}\) eventually, while (6) gives
\(D(I,A_m)\gg\log M(A_m)\) for every maximum independent set. This
refutes the polynomial-size-or-logarithmic-radius dichotomy even after
imposing connectedness of the full sum-relation hypergraph. Since
\(\log|A_m|=\Theta((\log M(A_m))^2)\), it is not a disproof of the
Erdős–Moser asymptotic target.

Finite instances are checked by
[verify_bridged_path_gadget.py](../code/verify_bridged_path_gadget.py):
the one-bridge \(N=49\) case checks all eight maximum independent sets,
and a two-component/two-bridge \(N=100\) case checks all sixteen. Both
checks verify the full conflict graph, path radii, and connectedness of
the sum-relation hypergraph.

The conclusion is decisive for this route: path radius alone is not an
additive-component-invariant size statistic. A proof of the asymptotic
target must use more than a radius bound, even on relation-connected hosts.
