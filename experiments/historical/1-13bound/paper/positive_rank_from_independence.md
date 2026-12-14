# Rank budget from nested witness sets

This note records an unconditional structural consequence of the quotient
independence budget. It bounds the additive rank of a host by its
sum-avoidance number. It does **not** bound the host's cardinality in terms
of its rank, so it does not settle the square-root asymptotic.

## Theorem

Let \(P\) be a finite subset of a torsion-free abelian group \(G\), and
suppose there is a homomorphism \(\lambda:G\to\mathbb R\) such that
\(\lambda(x)>0\) for every \(x\in P\). Write \(k=M(P)\), where witnesses
are required to lie in \(P\). Then
\[
  \operatorname{rank}\langle P\rangle\le k.
\]

Consequently, for every finite \(A\subset\mathbb R\),
\[
  \operatorname{rank}\langle A\rangle\le 2M(A).
\]
The same conclusion holds for a finite subset of any finite-rank
torsion-free abelian group after splitting it by a generic real-valued
homomorphism into its positive and negative parts.

## Short proof of the rank conclusion

Choose a maximum independent set \(I\subseteq P\), so \(|I|=k\). Since
\(I\) is maximal, every \(x\in P\setminus I\) has some \(b\in I\) with
\(x+b\in P\). Starting at \(x\), repeatedly replace the current element
\(x'\notin I\) by \(x'+b\) for such a \(b\in I\). The \(\lambda\)-value
strictly increases at each step, and \(P\) is finite, so the process must
terminate; maximality forces the terminal element to lie in \(I\).
Therefore \(x=b_*-\sum_{i=1}^t b_i\) for some \(b_*,b_i\in I\), and
every \(x\in P\) lies in \(\langle I\rangle\). Hence
\(\operatorname{rank}\langle P\rangle\le k\).

The filtration proof below records a stronger stage-by-stage rank budget.

## Stagewise quotient refinement

Define the nested witness filtration
\[
 P_0=P,\qquad P_{j+1}=(P_j\mathbin{\hat+}P_j)\cap P.
\]
The map \(F(S)=(S\mathbin{\hat+}S)\cap P\) is monotone. Since
\(P_1\subseteq P_0\), induction gives \(P_{j+1}\subseteq P_j\) for all
\(j\). If \(P_j\ne\varnothing\), every element of \(P_{j+1}\) is a sum of
two distinct elements of \(P_j\), so its \(\lambda\)-value is at least
twice the minimum \(\lambda\)-value on \(P_j\). The minimum therefore at
least doubles at each nonempty step, and the filtration eventually reaches
the empty set.

Put
\[
 H_j=\langle P_j\rangle,\qquad a_j=M(P_j),\qquad
 \Delta_j=a_j-a_{j+1}.
\]
Here \(M(P_j)\) is computed in the original host \(P\). Every conflict
inside \(P_j\) has its witness in \(P_{j+1}\), and \(a_{j+1}\le a_j\).
Consider the finitely generated quotient
\[
 Q_j=H_j/H_{j+1}.
\]
An edge inside \(P_j\) can join residue classes only when their sum is
zero in \(Q_j\). Thus the class involution is \(r\mapsto-r\).

The zero class contains \(P_{j+1}\), so an independent set of size
\(a_{j+1}\) can be chosen there. For each occupied nonzero fixed class
\(r=-r\), add one vertex from that class: it has no edge to the zero class
or to another fixed class. For each occupied nonfixed orbit
\(\{r,-r\}\), let \(m_r,m_{-r}\) be the two class sizes and add the
larger whole side. A single side has no internal edges, and different
orbits have no edges between them. Combining these choices gives
\[
 \#\{\text{occupied nonzero fixed classes}\}
 +\sum_{\{r,-r\},\ r\ne-r}\max(m_r,m_{-r})
 \le \Delta_j.                                      \tag{1}
\]

Now tensor \(Q_j\) with \(\mathbb Q\). Every fixed class has order at
most two and maps to zero. In each nonfixed orbit, the two residue classes
map to a vector and its negative, so that orbit contributes at most one
dimension. The images of \(P_j\) generate \(Q_j\otimes\mathbb Q\), and
(1) shows there are at most \(\Delta_j\) occupied nonfixed orbits.
Therefore
\[
 \operatorname{rank}(H_j)-\operatorname{rank}(H_{j+1})
 =\dim_{\mathbb Q}(Q_j\otimes\mathbb Q)
 \le \Delta_j.                                      \tag{2}
\]
Summing (2) to the empty stage telescopes:
\[
 \operatorname{rank}\langle P\rangle
 \le \sum_j(a_j-a_{j+1})=a_0=M(P)=k.
\]

## Mixed signs

For \(A\subset\mathbb R\), if \(x,y>0\) and \(x+y\in A\), then
\(x+y>0\); hence the induced conflict graph on
\(A_+=A\cap(0,\infty)\) is exactly the graph with host \(A_+\). Apply
the positive theorem to \(A_+\). Apply it again to \(-A_-\), where
\(A_-=A\cap(-\infty,0)\). Each part has independence number at most
\(M(A)\), and
\[
 \langle A\rangle=\langle A_+\rangle+\langle A_-\rangle,
\]
so the rank is at most \(2M(A)\). The zero element does not affect rank.

## Limitation and next bridge

This replaces an unrestricted-rank problem by one in rank at most \(2k\),
but that is still far too large for the target
\(\log |A|=O((\log k)^2)\). A useful continuation would be a
cardinality-versus-rank theorem exploiting the same conflict relation,
not a generic Freiman-dimension bound. The rank estimate alone allows
arbitrarily large finite subsets of a rank-\(2k\) group.
