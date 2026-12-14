# How many approximate reflection centers can one core support?

This note isolates a rigidity principle relevant to repeated one-witness
separator cuts. A single selected core union can be nearly invariant under
only a controlled number of distinct reflections. The statement is useful
only when the same core union is coherent across cuts; obtaining that
coherence remains open.

## Theorem

Let \(B\subset\mathbb R\) be finite, \(|B|=K\), and let \(C\subset\mathbb R\)
be a set of \(m\) distinct centers. Suppose

\[
  |B\mathbin{\triangle}(c-B)|\le \varepsilon K
  \qquad(c\in C)
\]
for some \(0\le\varepsilon\le1/4\). If \(\varepsilon=0\), then \(m\le1\).
For \(0<\varepsilon\le1/4\),

\[
  m\le 1+\frac{K-1}{\lfloor(2\varepsilon)^{-1}\rfloor}
    \le 1+4\varepsilon(K-1)
\tag{1}
\]

## Proof

For \(c,d\in C\), compose the reflections \(r_c(x)=c-x\) and
\(r_d(x)=d-x\). Since \(r_dr_c(B)=B+(d-c)\), the triangle inequality for
symmetric difference gives

\[
 |B\mathbin{\triangle}(B+(d-c))|
 \le |B\mathbin{\triangle}r_d(B)|
      +|r_d(B)\mathbin{\triangle}r_dr_c(B)|
 \le 2\varepsilon K.
\]

Put \(D=C-C\), so \(0\in D\) and \(|D|\ge2m-1\). For every
\(\delta\in jD\), translation invariance and another triangle inequality
give

\[
 |B\mathbin{\triangle}(B+\delta)|\le2j\varepsilon K.
\]

Take \(j=\lfloor(2\varepsilon)^{-1}\rfloor\) when \(\varepsilon>0\).
Then \(j\varepsilon\le1/2\), so every nonzero \(\delta\in jD\) has
\(|B\cap(B+\delta)|\ge K/2\). The identity

\[
 \sum_{\delta\ne0}|B\cap(B+\delta)|=K(K-1)
\]
counts ordered pairs of distinct elements of \(B\) by their difference.
Hence \(|jD|\le2K-1\). Since finite subsets of \(\mathbb R\) satisfy
\(|X+Y|\ge|X|+|Y|-1\),

\[
 2jm-2j+1\le |jD|\le2K-1,
\]
which yields \(m\le1+(K-1)/j\). For \(0<\varepsilon\le1/4\),
\(j=\lfloor(2\varepsilon)^{-1}\rfloor\) and
\(j\ge(4\varepsilon)^{-1}\), proving (1). When \(\varepsilon=0\), the
same argument works for every positive integer \(j\), and letting
\(j\to\infty\) gives \(m\le1\). \(\square\)

The exact finite audit in
[../code/verify_reflection_center_rigidity.py](../code/verify_reflection_center_rigidity.py)
checks every nonempty subset of \(\{1,\ldots,8\}\), all admissible integer
centers, and every integral error threshold up to \(K/4\): 255 sets, 2,837
center candidates, and 419 set/threshold cases. This is a consistency check;
the proof above is the general argument.

## Application to one-witness separator cuts

At a cut with local budget \(k_v\), suppose a maximum-core family has union
\(B\) of size \(K\) and exactly one realized witness \(c_v\). Its conflict
graph is a matching. If \(e_v\) is the number of matched edges, then

\[
 K-e_v=\alpha(F_v)\le k_v,
 \qquad u_v:=K-2e_v\le2k_v-K.
\]

Reflection \(x\mapsto c_v-x\) exchanges the endpoints of every matched
edge, so

\[
 |B\mathbin{\triangle}(c_v-B)|\le2u_v\le2(2k_v-K).
\tag{2}
\]

Now suppose the same core union \(B\) is used at \(m\) such cuts, with
distinct witnesses \(c_v\), and every cut has defect
\(2k_v-K\le d\le K/8\). By (2), the theorem applies with
\(\varepsilon=2d/K\), giving

\[
 m\le1+\frac{K-1}{\lfloor K/(4d)\rfloor}\le1+8d
\tag{3}
\]

when \(d>0\); for \(d=0\), it gives \(m\le1\).

Thus a coherent core cannot experience many distinct near-factor-two
one-witness cuts with uniformly small defects. This suggests a route to
charging repeated low-palette cuts by reflection periods.

## Limitation

The recursive separator argument does not currently produce one common
core union across different nodes. A node's component cores need not be
nested in, or equal to, the cores chosen at descendant nodes. Therefore
(3) is a conditional coherence lemma, not a bound on path length and not a
solution of the unrestricted asymptotic problem.
