# Modular energy does not control exact lifted rank

## Finite-field obstruction

Fix \(0<c<1\), \(\epsilon>0\) with \(c+\epsilon<1\), and a prime \(p\)
large enough that \(p^\epsilon>3\). For \(r\to\infty\), let
\(m=\lfloor cr\rfloor\) and \(L=\lfloor p^{1-c-\epsilon}\rfloor\).
There are \(m\)-dimensional linear codes \(C\le\mathbb F_p^r\) such that:

1. no nonzero codeword has a centered representative in
   \([-L,L]^r\);
2. for the standard lift \(\widetilde C\subset[0,p-1]^r\), every affine
   Euclidean line contains at most
   \[
   \left\lfloor\frac{p-1}{L+1}\right\rfloor+1
   \le p^{c+\epsilon}+1
   \tag{1}
   \]
   points;
3. the modular additive energy is \(E_{\mathbb F_p}(C)=|C|^3\), and
   the modular sum-conflict independence number is \(1\);
4. for a nonempty parameter range, the ordinary integer energy of the
   lift can be only \(O_p(|C|^2)\), despite (3).

### Random-code proof and exact line count

Choose an \(r\times m\) matrix \(G\) with independent uniform entries in
\(\mathbb F_p\). For each nonzero \(v\in\mathbb F_p^m\), \(Gv\) is
uniform in \(\mathbb F_p^r\). Since \(2L+1\le p\),
\[
\Pr\bigl(\exists v\ne0:\|Gv\|_{\infty,\mathrm{cent}}\le L\bigr)
\le p^m\left(\frac{2L+1}{p}\right)^r
\le (3p^{-\epsilon})^r.
\tag{2}
\]
Here the centered norm uses representatives in
\([-(p-1)/2,(p-1)/2]^r\). On the complementary event \(G\) has no
kernel vector, so \(C=\operatorname{im}G\) has dimension \(m\) and the
claimed distance property.

For the line bound, if a line has at least two points in \(\widetilde C\),
the difference of two of them is an integer vector. Write its direction as
a primitive vector \(v\in\mathbb Z^r\), \(\gcd(v_1,\ldots,v_r)=1\).
Every integer point on the line is \(x+t v\) with \(t\in\mathbb Z\):
Bezout gives integers \(a_j\) with \(\sum a_jv_j=1\), hence any real
parameter \(t\) for which \(tv\in\mathbb Z^r\) is itself integral.
Put \(V=\|v\|_\infty\ge1\). Two distinct lifted points differ by
\(t v\), with \(0<|t|V\le p-1\). Thus \(t\not\equiv0\pmod p\), and
\(\bar t\bar v\) is a nonzero codeword. If \(|t|V\le L\), then
\(tv\) is its centered representative, contradicting the distance
property. Consecutive line points therefore have parameter gap at least
\((L+1)/V\). The coordinate attaining \(V\) ranges over only \(p\)
integer values in \([0,p-1]\), so the full parameter span is at most
\((p-1)/V\). This proves (1), including dilated primitive directions
and lines through the origin.

The code is a subgroup, so every triple \((x,y,z)\in C^3\) has the
unique fourth term \(x+y-z\in C\). Hence \(E_{\mathbb F_p}(C)=|C|^3\).
Also every two distinct codewords sum to a codeword, giving modular
independence number \(1\). Its rational lifted span has dimension at least
\(m\), since an integer matrix has rank over \(\mathbb Q\) at least its
rank modulo \(p\). Thus modular closure, small line population, and even
large lifted rational rank coexist with \(m=\Theta(r)\) and line cap
independent of \(r\).

### Ordinary energy of standard representatives

For uniform \(X,Y,Z\in\{0,\ldots,p-1\}\), set
\(W=[X+Y-Z]_p\). An exact integer equality \(X+Y=Z+W\) holds iff
\(0\le X+Y-Z\le p-1\). Direct summation gives
\[
\rho_p:=\Pr(X+Y=Z+W)
=\frac{\sum_{s=0}^{p-1}(s+1)^2+
              \sum_{s=p}^{2p-2}(2p-1-s)^2}{p^3}
=\frac23+\frac{1}{3p^2}.
\tag{3}
\]
For a random generator matrix, independent message triples
\((a,b,c)\in(\mathbb F_p^m)^3\) produce independent uniform
\((X,Y,Z)\) in each row, so their no-carry probability is \(\rho_p^r\).
There are \(O(p^{2m+2})\) dependent message triples. If \(a,b\) span
dimension two, then \(c\) lies in their span, giving at most
\(p^{2m}p^2\) triples. If \(a,b\) are dependent, there are
\(O(p^{m+1})\) such ordered pairs and \(c\) is arbitrary, again giving
\(O(p^{2m+1})\). Counting message triples can only overcount lifted
integer quadruples, whence
\[
\mathbb E E_{\mathbb Z}(\widetilde C)
\le p^{3m}\rho_p^r+O(p^{2m+2}).
\tag{4}
\]
Markov's inequality and (2) give a single injective \(G\) with the
distance property and
\[
E_{\mathbb Z}(\widetilde C)
\le 4\bigl(p^{3m}\rho_p^r+O(p^{2m+2})\bigr).
\]
If additionally \(p^c\rho_p<1\), then
\[
E_{\mathbb Z}(\widetilde C)=O_p(|C|^2).
\tag{5}
\]
For example \(p=13,c=0.09,\epsilon=0.5\) satisfy all conditions:
\(p^\epsilon>3\), \(c+\epsilon<1\), and \(p^c\rho_p<1\). Thus
\(E_{\mathbb F_p}(C)=|C|^3\) does not even force large ordinary energy.

## Exact midpoint gate: what the code does not preserve

For odd \(p\), the exact integer midpoint graph on \(\widetilde C\),
with an edge when \((x+y)/2\in\widetilde C\), is a disjoint union of
cliques indexed by ordinary coordinate-parity vectors. If \(x,y\) have
the same parity vector, their midpoint is integral, lies in
\([0,p-1]^r\), and reduces to \((\bar x+\bar y)/2\in C\), so it is
indeed in \(\widetilde C\). If the parity vectors differ, the midpoint
is nonintegral. Therefore the exact midpoint independence number is
\[
|\{x\bmod 2:x\in\widetilde C\}|,
\tag{6}
\]
not the modular value \(1\).

This is the precise failure of the modular replacement: modular closure
does not provide the actual successor midpoint equations. Nor is the
finite-field group a positive ordered host; its torsion and wraparound
are exactly what the standard lift forgets. The code is a relaxation
counterexample, not a counterexample to the real-host problem.

## A deterministic tiny-prime lift of full scalar bins

There is also an exact host-level stress test for loss of relations.
Use the bulk bins in
[luna_carry_rank_robustness_2026-12-05.md](luna_carry_rank_robustness_2026-12-05.md):
each grade \(i\le B=R-dL_0^2\) contains
\[
A_i=\{2^i(G_0+a):a\in I_i\},\qquad
I_i=\phi(F_i)\subseteq I=[-H,H]\cap\mathbb Z,\quad |I|=N=Q^d,
\tag{7}
\]
and for every bulk grade \(I_i=I\). The original host has
\(R+1\le k_0=M(A)\le R2^d+1\), hence
\(\log k_0=\Theta(d)\) while \(\log N=\Theta(d^2)\).

Put \(\Lambda=\log N\), take
\(r=\lceil 4\Lambda/\log\Lambda\rceil\), and
\(P_0=\lceil C r\log r\rceil\) for a sufficiently large absolute
constant \(C\). The prime-counting estimate
\(\pi(2x)-\pi(x)\gg x/\log x\) supplies \(r\) distinct odd primes
\(p_1,\ldots,p_r\in[P_0,2P_0]\). Then \(P_0^r>N\), and
\(P_0=\operatorname{poly}(d)\). For each coordinate one may use any
unit multiplier and any interval of \(p_j\) consecutive integer
representatives; for clarity take \(a\bmod p_j\) represented in
\(\{0,\ldots,p_j-1\}\). The residue map
\[
\psi(a)=(a\bmod p_j)_{j=1}^r
\]
is injective on \(I\), since if every \(p_j\) divides \(a-b\), their
product divides \(|a-b|<N<P_0^r\).

Define a new graded vector host, restricting each grade to its actual
scalar-label subset \(I_i\),
\[
B_i=\{(2^i,\,2^i(C_0\mathbf1+\psi(a))):a\in I_i\},
\qquad 0\le i\le R,
\tag{8}
\]
with \(C_0>0\). This is injective on every fiber and preserves each
fiber's cardinality. If desired, a carry-free mixed-radix embedding
turns the whole vector host into a positive integer set without changing
its relation graph.

Let
\[
t=\left\lfloor\frac{\log(N/2)}{\log(2P_0)}\right\rfloor.
\tag{9}
\]
Then \(t=\Theta(\log N/\log\log N)=\Theta(r)\), and the product of
the first \(t\) primes is at most \(N/2\). The even integers in the
full interval \(I\) attain every residue vector on these \(t\) primes:
the even sequence has step \(2\), invertible modulo their odd product,
and contains at least one full period. Each residue coordinate takes both
parities, so all \(2^t\) parity patterns of the first \(t\) coordinates
occur among even \(a\in I\).

Fix any bulk index \(i<B\), so both \(I_i\) and \(I_{i+1}\) equal \(I\).
Choose one even \(a_\sigma\) for each such pattern. In the original
scalar bin \(A_i\), these \(2^t\) points form a clique: for distinct
even \(a,b\in I\),
\[
2^i(G_0+a)+2^i(G_0+b)
=2^{i+1}\left(G_0+\frac{a+b}{2}\right)\in A_{i+1}.
\tag{10}
\]
In the lifted bin \(B_i\), two different signatures have odd coordinate
sum somewhere, so their vector midpoint is not integral. The first
coordinate forces any sum target to lie in grade \(i+1\); hence the
selected lifted points are independent in \(B\). Thus
\[
M(B)\ge2^t
=\exp(\Omega(\log N/\log\log N))
=k_0^{\omega(1)}.
\tag{11}
\]
The lost-conflict graph on this source bin contains a clique \(K_{2^t}\):
all its pairs are edges in the original host and none survives as an
exact midpoint edge in the lift.

The lift still has polynomial line population in the original parameter.
A line with varying first coordinate meets at most \(R+1\le k_0\)
grades. A line inside one grade has at most \(2P_0\) points, since one
varying integer coordinate ranges over an interval of length at most
\(2P_0\). Hence every line meets \(B\) in at most
\(\max(k_0,2P_0)=k_0^{O(1)}\) points, while the first \(t\)-coordinate
projection of a bulk grade contains the full product box and has affine
rank at least \(t\gg\log k_0\).

This lift is not a Freiman model of \(A\): (10) is a clique in \(A_i\)
but maps to an independent set in \(B_i\). It shows that line-population
control and residue-coordinate rank alone are insufficient; a useful
modular method must also control the chromatic cost of lost actual
conflicts, or otherwise preserve exact successor equations. This does
not lower \(M(A)\) or disprove the square-root-order bound.

