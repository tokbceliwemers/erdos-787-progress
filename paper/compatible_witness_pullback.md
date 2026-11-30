# Pulling back geometry from a witness set

Let \(A\) be a finite subset of a torsion-free abelian group, and
write \(k=\max(2,M(A))\). For \(S\subseteq A\), its *witness set* is
\(W=(S\mathbin{\hat+}S)\cap A\). A triangle on \(x,y,z\in S\) gives
\[
 2x=(x+y)+(x+z)-(y+z).
\]
The [triangle-count bound](tagged_witness_triangle_bound.md) used this
identity to count triangles. Here its representation multiplicity
also forces the three witness pieces to be additively compatible.
In particular, one can transfer a small-doubling model from a
witness layer to nearly all vertices of the preceding layer.

## 1. Pullback from compatible triples

Let \(m=|S|\), \(R\ge1\), and \(0<\eta\le 1/2\). Suppose
\(m\ge C k^2/\eta\), \(|W|\le Rm\), and all but at most
\(\eta m/(32k^2)\) of \(W\) is covered by \(r\ge1\) nonempty parts
\(U_i\subseteq W\) of doubling at most \(K\).
Put
\[
 \delta=\frac{\eta^2}{256 k^3 r^3},\qquad
 B=K^6 R^6\delta^{-3}.
\]
Then all but \(\eta m\) points of \(S\) can be partitioned into at
most \(r^3B^2\) pieces \(D\) with the following properties:

- Each piece has a designated triple of witness parts \((U_i,U_j,U_\ell)\).
  Every vertex \(x\) of the piece is the first vertex of at least
  \(\delta m^2\) ordered triangles with witnesses in these parts, in
  the order \(x+y,x+z,y+z\).
- All mixed sumsets and difference sets of two designated parts
  have cardinality at most \(K^6R^5\delta^{-2}m\).
- For a translate \(c\), the scalar doubled piece
  \(2\cdot D=\{2x:x\in D\}\) lies in \(c+3U_i-2U_i\).
  In particular
  \[
   |(2\cdot D)+U_i|\le K^6|U_i|.
   \tag{1}
  \]
  The pieces can be taken to have doubling at most
  \(2K^{10}R r^3 B^2/\eta\).

In \(3U_i-2U_i\) and similar expressions without a dot, the
coefficients denote iterated sumsets rather than scalar dilation.

**Find triangles avoiding the uncovered witnesses.** Let \(U\)
be the union of the given parts, and let \(E=W\setminus U\).
There are at most \(\eta m/4+k\) vertices of degree at most
\(\eta m/(4k)\) in the conflict graph on \(S\): their induced
graph has that maximum degree and independence number at most \(k\).
For any other vertex \(x\), delete its neighbors whose edge from
\(x\) has witness in \(E\). At most \(|E|\) neighbors are deleted,
so the remaining set \(N'\) has size \(d'\ge\eta m/(8k)\).
Take \(C\) large enough that \(d'\ge2k\). Turán's theorem gives at
least \(d'^2/(2k)\) ordered conflicts within \(N'\).
At most \(|E|d'\le d'^2/(4k)\) of their witnesses are in \(E\).
Consequently \(x\) begins at least \(\eta^2m^2/(256k^3)\) ordered
triangles all three of whose witnesses are in \(U\).
Assign each witness one part containing it. Some ordered triple
of parts accounts for at least \(\delta m^2\) of these triangles.
For fixed \(x\), their witness triples are distinct.

**Show that a qualifying triple is compatible.** Write its
parts \(P,Q,T\), and fix one vertex \(x\) with the stated number
of representations \(2x=u+v-w\) in this triple. There are at least
\(\delta m^2\) ordered pairs in \(P\times Q\) whose sum is in
\(2x+T\). Hence by Cauchy–Schwarz their mixed energy satisfies
\[
 E(P,Q)\ge \delta^2m^3/R.
\]
Here \(E(P,Q)=\sum_d r_{P-P}(d)r_{Q-Q}(d)\).
The common difference set \(J=(P-P)\cap(Q-Q)\) therefore
has size at least \(\delta^2m/R^3\), since each summand
is at most \(|P||Q|\le R^2m^2\). Ruzsa's triangle inequality and
the Plünnecke–Ruzsa bound \(|2P-P|\le K^3|P|\) give
\[
 |P\pm Q|\le \frac{|P+J|\,|Q+J|}{|J|}
            \le K^6R^5\delta^{-2}m .
\]
The same argument with \(P,-T\) and \(Q,-T\) gives the other
two mixed bounds. The representation count also implies
that each part has size at least \(\delta m/R\), because two
entries of a triple determine the third.

**Pull the compatible shape back.** The Ruzsa covering lemma
covers each of \(Q,T\) by at most \(B\) translates of \(P-P\):
use \(|P+Q|/|P|\le B\) and \(|P+T|/|P|\le B\), respectively.
Thus \(P+Q-T\) is contained in at most \(B^2\) translates
of \(3P-2P\). Assign each high-degree vertex one qualifying
triple and one such translate containing \(2x\). This gives the
pieces and (1) by the Plünnecke–Ruzsa inequality. Finally discard
any piece of size less than \(\eta m/(2r^3B^2)\), losing at most
\(\eta m/2\) more vertices. The claimed doubling bound follows
from \(|6P-4P|\le K^{10}|P|\) and injectivity of \(x\mapsto 2x\).
The total loss is at most \(\eta m\).

## 2. Application to arbitrary large layers

If \(m\ge n/F\) for \(n=|A|\) and \(F\ge1\), and
\(m\ge Ck^3/\eta\), the cover hypothesis above holds with \(R=F\)
and \(r,K\le (kF/\eta)^{O(1)}\).
Indeed, for any residual \(Z\subseteq W\) of size greater than
\(\eta m/(32k^2)\), Turán and Cauchy–Schwarz give
\[
 E(Z,Z)\ge |Z|^4/(4k^2n)
         \gg \frac{\eta}{k^4F}|Z|^3 .
\]
The size hypothesis gives \(|Z|\ge 2k\). The polynomial
[Balog–Szemerédi–Gowers theorem](https://arxiv.org/abs/2308.10245)
and the sum–difference inequality extract a subset of relative
size \((kF/\eta)^{-O(1)}\) and doubling \((kF/\eta)^{O(1)}\).
Remove it and repeat; the number of extractions before reaching
the residual cutoff is at most
\((kF/\eta)^{O(1)}(1+\log(n/(\eta m/(32k^2))))\), which is
still \((kF/\eta)^{O(1)}\).

There is also a form independent of \(n/m\). Call \(S\)
*witness-closed* if \(W\subseteq S\). Then any sum of two
distinct vertices of \(W\) that belongs to \(A\) also belongs to
\(W\); in the preceding energy calculation one may replace \(n\)
by \(|W|\le m\). In particular, define the nested sequence
\[
 A_0=A,\qquad A_{j+1}=(A_j\mathbin{\hat+}A_j)\cap A .
\]
Every \(A_j\) is witness-closed. At every stage of sufficient
size, \((k/\eta)^{O(1)}\) pieces cover \(1-\eta\) of \(A_j\).
Each piece, after scalar doubling, is modeled by a bounded
sum-difference set of a structured part of \(A_{j+1}\), and has
many actual triangles supported by a compatible triple of parts
of \(A_{j+1}\). This couples the two layers; extracting large
small-doubling subsets separately does not give this compatibility.

## 3. An independence budget for changes in the witness subgroup

Suppose all witnesses of \(S\) lie in a coset \(c+H\) of an additive
subgroup \(H\). In \(G/H\), the only possible edges from a residue
\(r\) go to \(c-r\). Thus the non-fixed orbits of this involution
are bipartite, whereas the fixed residues satisfy \(2r=c\)
and do not interact with one another. If the conflict graph on
\(S\) has independence number \(a\), at most \(2a\) of its vertices
lie outside the fixed residues. Moreover, independent sets from
all occupied fixed residues can be combined.

In the nested witness sequence above take \(H_j=\langle A_j\rangle\)
and \(a_j=M(A_j)\). Use the quotient by \(H_{j+1}\) at step \(j\).
The zero residue contains \(A_{j+1}\), and has no conflicts across
to other residues. Consequently
\[
 a_j-a_{j+1}\ \ge\
 \#\{\text{nonzero occupied residues of order two}\}
 +\frac12|\{x\in A_j:2x\notin H_{j+1}\}|.
 \tag{2}
\]
One may replace the first term by the sum of the independence
numbers within those order-two residues. Summing (2) charges
these residue splits and exceptional vertices to a single budget
of at most \(k\) over the whole sequence. The rows of a triangle
map thus constrain both the actual additive shapes in consecutive
layers and the possible coset changes.

## 4. Large parts must send witnesses to compatible parts

Let \(W\subseteq A\) be witness-closed, and partition it into
nonempty parts \(U_1,\ldots,U_r\) of doubling at most \(K\) and
a residual set \(E\). Define
\[
 F_K=1+\log(3K)\log\log(9K),\qquad
 L=C F_K^3\log(2F_K)\log(2k).
\]
Fix a part \(U\) of size \(s>2k e^L\), and assume
\(|E|\le s e^{-2L}/(8k)\). Then some other part \(U_j\) satisfies
\[
 \frac{|U_j\cap (U\mathbin{\hat+}U)|}{|U_j|}
    \ge \frac{s}{|W|}\frac{e^{-2L}}{8k},
 \qquad
 |U-U_j|\le 8kK^5 |W|e^{2L}.
 \tag{3}
\]
Indeed, the [omitted-conflict bound](witness_escape_filtration.md#2-an-estimate-for-omitted-conflicts)
forces at least \(s e^{-2L}/(4k)\) distinct witnesses outside \(U\):
each witness can account for at most \(s\) ordered pairs.
They all belong to \(W\) by closure. After removing \(E\),
summing over the remaining parts and averaging weighted by
their sizes gives the first inequality. For a part chosen this
way, put \(V=U_j\cap (U\mathbin{\hat+}U)\) and use
\[
 |U-U_j|\,|V|
 \le |U-V|\,|V-U_j|
 \le K^3s\,K^2|U_j|.
\]
This proves (3). In particular, a witness-closed palette with
negligible residual mass cannot consist of large, mutually
separated small-doubling parts at this scale.

The coupling in §2 applies one transition at a time. It does
not yet control how the compatible parts change over many steps
or produce a large witness-closed piece with small doubling.
The budget (2) does not charge changes inside one subgroup, and
(3) needs residual control at a substantially finer scale than
the cover provided in §2.
