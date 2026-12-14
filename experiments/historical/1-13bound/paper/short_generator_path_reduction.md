# Short generator paths would prove the square-root lower bound

This is a precise reduction suggested by the maximal-independent-set
generator argument. It gives a sufficient counting implication, then
records an explicit family showing that the proposed logarithmic path
radius is false. The endpoint/multiset count is therefore too crude:
many distinct paths can encode the same host element.

## Witness-path setup

Let \(A\subset\mathbb R_{>0}\) be finite, let \(k=M(A)\), and let
\(I\subseteq A\) be a maximum independent set. Since \(I\) is maximal,
every \(x\in A\setminus I\) has a \(b\in I\) with \(x+b\in A\).
Iterating such steps strictly increases the current value, so every
vertex reaches \(I\). Define \(d_I(x)\) to be the shortest number of
steps in such a path, and put
\[
 D(I,A)=\max_{x\in A} d_I(x).
\]

If \(D(I,A)\le L\), then
\[
 |A|\le k\sum_{t=0}^{L}\binom{k+t-1}{t}
      = k\binom{k+L}{L}.                            \tag{1}
\]
Indeed, a path of length \(t\) ending at \(b_*\in I\) writes
\[
 x=b_*-\sum_{i=1}^{t}b_i,\qquad b_i\in I.
\]
The endpoint and the multiset of increments determine \(x\). There are
\(k\) choices for the endpoint and \(\binom{k+t-1}{t}\) multisets of
increments of size \(t\), giving (1).

Consequently, an \(O(\log k)\) path-radius theorem would settle the
square-root order. The next construction disproves that theorem.

For \(L=\lceil C\log(2k)\rceil\), the binomial estimate
\[
 \log |A|
 \le \log k + L\log\!\left(\frac{e(k+L)}{L}\right)
 =O_C((\log k)^2)
\]
follows from (1). Splitting a real host into its positive and negative
parts transfers the same order bound to arbitrary real hosts.

This lemma is only sufficient, not necessary: a host could have very long
paths for every maximum independent set while still having few distinct
values, because many path multisets can collide.

## The one-step version fails

Take
\[
 A=\{1,2,3,4,5,9\}.
\]
Its conflict edges are exactly
\[
 \{1,2\},\{1,3\},\{1,4\},\{2,3\},\{4,5\},
\]
so \(M(A)=3\). Its maximum independent sets are
\[
 \{1,5,9\},\ \{2,4,9\},\ \{2,5,9\},\
 \{3,4,9\},\ \{3,5,9\}.
\]
Each has a vertex outside it whose one-step witnesses all lie outside
that independent set:
\[
\begin{array}{c|c|c}
 I & x & x+I\\ \hline
 \{1,5,9\} & 2 & \{3,7,11\}\\
 \{2,4,9\} & 1 & \{3,5,10\}\\
 \{2,5,9\} & 1 & \{3,6,10\}\\
 \{3,4,9\} & 2 & \{5,6,11\}\\
 \{3,5,9\} & 1 & \{4,6,10\}
\end{array}
\]
None of the displayed sums lies in the corresponding \(I\). The smallest
possible value of \(D(I,A)\) over maximum independent sets is exactly
\(2\); for \(I=\{2,4,9\}\), paths of length at most two reach all of \(A\).
Thus a direct-neighbor assertion is false, and a logarithmic-depth proof
must exploit more than maximality alone.

## An asymptotic counterexample to logarithmic path radius

Fix \(N\ge 16\), set \(r=\lfloor\sqrt N\rfloor\), and let
\[
 S=\{s:1\le s\le r,\ s\equiv1\pmod3\}.
\]
Put
\[
 M=3\cdot2^{N+1}+1,\qquad C=10NM,\qquad
 t_i=C+iM+3\cdot2^i\quad(0\le i<N),
 \]
and define
\[
 T=\{t_i:0\le i<N\},\qquad
 U=\{t_{i+s}-t_i:0\le i<N-s,\ s\in S\},\qquad A_N=T\cup U.
 \tag{2}
\]
All these are positive integers.

**Difference uniqueness.** A difference in (2) is
\[
 t_{i+s}-t_i=sM+3\cdot2^i(2^s-1).
\]
For fixed \(s\), this is strictly increasing in \(i\). The second term
is less than \(3\cdot2^N<M\), so the ranges for distinct \(s\) are
disjoint. Thus all positive differences \(t_j-t_i\), \(i<j\), are
distinct, and
\[
 |U|=\sum_{s\in S}(N-s).                           \tag{3}
\]
Also \(M\equiv1\pmod3\), so every \(u\in U\) is \(1\bmod3\).

**Exact conflict graph.** We have \(\max U<NM+M/4\), while
\(\min T=C+3\) and \(C=10NM\). Hence \(U+U\) lies below \(T\);
distinct \(u,v\in U\) have \(u+v\equiv2\pmod3\), so \(u+v\notin U\).
Thus \(U\) is independent. Also \(2\min T>\max T\), so \(T\) is
independent. A mixed sum \(t_i+u\) exceeds \(\max U\); if it belongs to
\(A_N\), it must equal some \(t_j\), and difference uniqueness forces
\(u=t_{i+s}-t_i\) with \(s\in S\) and \(j=i+s\). Therefore the full
conflict graph consists exactly of the disjoint stars with centers
\(t_i\) and leaves \(t_{i+s}-t_i\), for \(i+s<N\), \(s\in S\).
Writing \(d_i=|\{s\in S:i+s<N\}|\), this gives
\[
 k_N:=M(A_N)=\sum_{i=0}^{N-1}\max(1,d_i)=|U|+1.    \tag{4}
\]
The final \(+1\) is the isolated vertex \(t_{N-1}\); every earlier
center has at least its span-one leaf.

**Every maximum independent set has a long path.** Since \(r\ge4\),
\(1,4\in S\). For \(i\le N-5\), the center \(t_i\) has at least two
leaves, so every maximum independent set omits \(t_i\) and contains all
its leaves. The only centers that a maximum independent set can contain
are among \(t_{N-4},\ldots,t_{N-2}\), where \(d_i=1\), and the isolated
\(t_{N-1}\). Starting from \(t_0\), any allowed path step adds an
independent-set element \(u=t_{i+s}-t_i\) and moves to \(t_{i+s}\),
with \(s\le r\). It cannot stop before reaching the last four centers.
Consequently every maximum independent set \(I\) satisfies
\[
 D(I,A_N)\ge \left\lceil\frac{N-4}{r}\right\rceil
 =\Omega(\sqrt N).                                  \tag{5}
\]
From (3), \(|U|=\Theta(Nr)\), hence \(k_N=\Theta(N^{3/2})\).
Thus \(D(I,A_N)=\Omega(k_N^{1/3})\) for every maximum \(I\), disproving
the \(O(\log k)\) path-radius lemma.

This is **not** a counterexample to the asymptotic problem:
\(|A_N|=|U|+N=\Theta(k_N)\). It only invalidates the path-radius route.
Indeed, there are exponentially many distinct paths from \(t_0\) to
\(t_{N-1}\): using spans \(1\) and \(4\), each block of four index steps
can be traversed either as one span-four step or four span-one steps.
The paths have distinct increment multisets, but their increments
telescope to the same difference \(t_{N-1}-t_0\), so all encode the
same starting vertex \(t_0\). A successful path-based proof needs a
collision-sensitive count, not just a depth bound.

The exact finite construction is sanity-checked by running
python code/verify_path_collision_family.py. For \(N=16,20,36,64\),
the verifier checks all vertex pairs against the claimed star graph and
evaluates every maximum-set choice; the respective tuples
\((|A_N|,k_N,\min_I D(I,A_N),\#\text{ bottom-to-top paths})\) are
\[
 (43,28,3,69),\quad(55,36,4,250),\quad
 (103,68,8,43371),\quad(244,181,9,5083475259).
\]
These finite checks corroborate the formulas; the asymptotic conclusion
above follows from the exact construction and star decomposition.

## Research target

Replace the disproved depth bound with an encoding bound that controls
the number of distinct endpoints despite path collisions, or abandon
this reduction for a different route. The family above shows that
arbitrarily long paths coexist with only linear \(|A_N|\) and \(k_N\);
the original target still requires a bound on all hosts or a genuinely
super-quasipolynomial counterexample.

A possible salvage, still sufficient for the original target, was the
conditional dichotomy: for some absolute \(C_0,C_1\), every positive
host either has \(|A|\le k^{C_0}\), or has a maximum independent set
with \(D(I,A)\le C_1\log(2k)\). This too is false: a padding construction
combining a Ruzsa host with the family (2) violates both branches, even
after joining the sum-relation hypergraph with a single bridge. See
[disjoint_union_path_radius_obstruction.md](disjoint_union_path_radius_obstruction.md).
The natural irreducibility condition of connectedness in the full
sum-relation hypergraph is not enough either. Any path-based proof needs
an invariant beyond radius: at most \(k\) bridges can preserve an
arbitrarily long-radius gadget inside a much larger host while connecting
all sum-relation components.


## Generator depth need not be monotone under host sums

A possible way to repair the path-radius route is to prove that shortest
 generator-path depth behaves monotonically under the host's sum relation:
if distinct x,y in A satisfy x+y=z in A, perhaps
`d_I(z) <= max(d_I(x), d_I(y))` for a suitable maximum independent set I.
This fails for every maximum independent set of the following nine-element
positive host.

Take `A = {1,2,3,4,5,7,10,11,12}`. Its full conflict-edge list is

`{1,2}, {1,3}, {1,4}, {1,10}, {1,11}, {2,3}, {2,5}, {2,10}, {3,4}, {3,7}, {4,7}, {5,7}`.

The vertex 12 is isolated. On the other eight vertices,
`{1,2,3,7}` is a vertex cover, so every independent set has size at most
four there; adding 12 gives `M(A) <= 5`. The two sets
`I_1={3,5,10,11,12}` and `I_2={4,5,10,11,12}` are independent of size
five, hence maximum. They are the only maximum sets: if 1 is selected,
at most two of the first eight vertices can be selected; otherwise 10 and
11 can both be selected, and the only size-two independent choices among
`{2,3,4,5,7}` are `{3,5}` and `{4,5}`.

For `I_1`, the depths of 1, 3, and 4 are respectively 1, 0, and 2:
`1+11=12`, `4+3=7`, and `7+3=10`. Since `1+3=4`, we have
`d_{I_1}(4)=2 > max(d_{I_1}(1),d_{I_1}(3))=1`.
For `I_2`, the depths of 1, 2, and 3 are respectively 1, 1, and 2:
`1+4=5`, `2+10=12`, `3+4=7`, and `7+4=11`. Since `1+2=3`,
`d_{I_2}(3)=2 > max(d_{I_2}(1),d_{I_2}(2))=1`.

Thus even the weak monotonicity inequality fails for every maximum I.
Depth layers cannot be assumed to be preserved by addition; a path-based
proof needs a different collision-sensitive invariant. The exact finite
check is reproducible with `../code/verify_depth_sum_counterexample.py`.
