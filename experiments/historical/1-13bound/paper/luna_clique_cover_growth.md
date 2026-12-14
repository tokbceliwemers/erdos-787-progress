# A maximum-routing bound for witnessed clique covers

Let \(A\subset\mathbb R_{>0}\) be finite and partitioned into nonempty classes \(C_1,\ldots,C_q\), each a witnessed clique: whenever \(x\ne y\) lie in the same \(C_i\), their sum \(x+y\) belongs to \(A\), with no restriction on its destination class. Write \(s_i=|C_i|\) and \(n=|A|\).

Order the classes by their distinct maxima:
\[
 M_1<M_2<\cdots<M_q,\qquad M_i=\max C_i.
\]
For each \(x\in C_i\setminus\{M_i\}\), the value \(M_i+x\) is an actual distinct-summand witness, belongs to \(A\), and is strictly larger than \(M_i\). Translation by \(M_i\) is injective, so these \(s_i-1\) values are distinct. Any such value belongs to a class whose maximum is strictly larger than \(M_i\), hence to \(\bigcup_{j>i}C_j\). Therefore
\[
 s_i-1\le\sum_{j>i}s_j. \tag{1}
\]
Set \(S_i=\sum_{j\ge i}s_j\), with \(S_{q+1}=0\). Then (1) gives
\[
 S_i=s_i+S_{i+1}\le1+2S_{i+1}.
\]
Backward induction yields \(S_i\le2^{q-i+1}-1\), and in particular
\[
 \boxed{\,n\le2^q-1\,}. \tag{2}
\]
This applies to arbitrary positive-integer hosts and arbitrary witness routing; it uses no common center, lattice, or layer structure.

For scale, the bound is not the desired \(n\le\exp(O(\log^2(2q)))\): \(2^q\) is much larger than every fixed \(\exp(C\log^2 q)\) for large \(q\). Nor is (2) a counterexample to that target. The proof routes only the \(s_i-1\) sums with the class maximum. Other within-class sums are also witnesses, but can lie below \(M_i\), so this argument does not route them monotonically to higher-max classes. Extracting a stronger budget from those sums is the unresolved step.

A small exact example is
\[
 A=\{1,3,4,5,7,12\},\quad
 C_1=\{1,3,4\},\quad C_2=\{5,7\},\quad C_3=\{12\}.
\]
The distinct sums inside \(C_1\) are \(4,5,7\), and \(5+7=12\), so this is a witnessed three-clique partition with \(n=6\). It is only a finite illustration, not an asymptotic construction.

## A multiplicity-sensitive routing bound

The maximum-routing proof has a sharper form when destination mergers are sparse. For every non-singleton color define its open maximum interval
\[
 J_i=(M_i,2M_i),
\]
and let
\[
 \Delta=\max_{y\in A}\#\{i:s_i\ge2,\ y\in J_i\}.
\]
Form a directed graph on the *elements* of \(A\): for each \(x\in C_i\setminus\{M_i\}\), add the edge
\[
 x\longrightarrow x+M_i.
\]
This is an actual witness edge. Its endpoint \(y=x+M_i\) satisfies \(M_i<y<2M_i\), and the color of \(y\) has maximum strictly larger than \(M_i\). Thus every directed path strictly increases the color-max index and has length at most \(q-1\). The \(q\) class maxima are exactly the sinks; every other vertex has one outgoing edge. A vertex \(y\) has at most \(\Delta\) incoming edges, since a predecessor from class \(i\) must be the unique value \(y-M_i\), and its color maximum must lie in \(J_i\).

The graph is therefore a forest directed toward \(q\) roots, of depth at most \(q-1\) and reverse branching at most \(\Delta\). Level counting gives
\[
 n\le q\sum_{d=0}^{q-1}\Delta^d. \tag{3}
\]
Together with (2), this yields
\[
 n\le \min\!\left(2^q-1,\ q\sum_{d=0}^{q-1}\Delta^d\right).
\]
In particular, if the open intervals \((M_i,2M_i)\) of nonsingleton classes are pairwise disjoint, then \(\Delta\le1\) and \(n\le q^2\). This recovers the no-merger case from the color-maxima geometry.

The bound is genuinely conditional: for \(\Delta\ge2\), (3) alone can still be exponential in \(q\), while (2) is then at least as strong up to constants. No argument here bounds \(\Delta\) from the witnessed-clique hypothesis. Full within-class pair sums could in principle restrict repeated mergers, but the guaranteed max-plus routing only gives one incoming arc per source class and does not control sums from different colors. Thus this parameterization sharpens the sparse-merger case but leaves the clustered-maxima case—and the \(\exp(O(\log^2q))\) target—open.

High local multiplicity is possible without large growth: for any \(q\ge2\), choose distinct \(a_1,\ldots,a_{q-1}\in(M/2,M)\) and set
\[
 C_i=\{a_i,M-a_i\}\quad(1\le i<q),\qquad C_q=\{M\}.
\]
All values are distinct, the classes partition a set of \(2q-1\) positive reals, and every two-point class has its sum \(M\) in \(A\). Each maximum interval \((a_i,2a_i)\) contains \(M\), so \(\Delta=q-1\): all \(q-1\) routing branches merge at one sink. This is a genuine witnessed construction, but it has only linear size and supplies no sustained branching example.
