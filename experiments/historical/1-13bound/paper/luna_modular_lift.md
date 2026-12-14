# Obstruction for valuation-dependent lifts of the Tao–Vu set

Let \(N=2^d\), \(d\ge4\), and let
\[
Q_j=\{\,2^j(4m+1):0\le m<L_j\,\},\qquad
L_j=2^{d-j-2},\qquad 0\le j\le d-2.
\]
These are the canonical integer representatives of the residue set in
Tao–Vu, Proposition 1.3: the residue has exact 2-adic valuation \(j\)
and its odd quotient is \(1\bmod 4\). They are disjoint and
\(\sum_j|Q_j|=2^{d-1}-1\).

Consider the nontrivial but structured class of one-representative lifts
\[
A_H=\{\,r+N H_j:r\in Q_j,\ 0\le j\le d-2\,\},
\tag{1}
\]
where each \(H_j\) is an arbitrary integer for which all displayed
elements are positive. There is no bound on the heights or their
differences. Since the residues \(r\) are distinct modulo \(N\),
(1) has exactly \(2^{d-1}-1\) elements.

## Theorem

For every height sequence \(H_0,\ldots,H_{d-2}\),
\[
M(A_H)\ge 2^{d-4}.
\tag{2}
\]
In particular, valuation-only heights cannot lift this modular family
to a positive-integer host with subexponential-in-\(d\) independence.

## Proof

It suffices to find a large independent subset among the \(j=0\)
vertices
\[
x_m=(4m+1)+N H_0,\qquad 0\le m<L,\qquad L=2^{d-2}.
\]
For distinct \(m,n\), put \(p=m+n\). Their sum modulo \(N\) is
\[
(4m+1)+(4n+1)=4p+2\pmod N.
\]
Since \(N=4L\) and \(0\le p\le2L-2\), the carry
\(\varepsilon=\lfloor(4p+2)/N\rfloor\) is \(0\) if \(p<L\) and
\(1\) if \(p\ge L\). The resulting residue is
\[
t=4p+2-\varepsilon N
 =2\bigl(2(p-\varepsilon L)+1\bigr).
\]
It belongs to the Tao–Vu residue set \(Q_1\) exactly when \(p\) is
even (as \(L\) is even); in that case its \(Q_1\)-index is
\((p-\varepsilon L)/2\). Otherwise the residue is outside \(Q\), so
the sum cannot be an element of \(A_H\).

When \(t\in Q_1\), its unique lift in \(A_H\) is
\(t+NH_1\). The actual integer sum is
\[
x_m+x_n=t+N(2H_0+\varepsilon).
\]
Thus this pair is an actual conflict if and only if
\[
H_1-2H_0=\varepsilon.
\tag{3}
\]
This equation distinguishes the no-wrap and wrap cases; modular
membership alone is insufficient.

Now split by \(a:=H_1-2H_0\).

- If \(a=0\), take all \(m\) in \([L/2,L-1]\) of one fixed parity.
  For distinct such \(m,n\), \(p\ge L\), so \(\varepsilon=1\).
  By (3), no pair in this chosen set is a conflict.
- If \(a=1\), take all \(m\) in \([0,L/2-1]\) of one fixed parity.
  Then \(p<L\), so \(\varepsilon=0\), and again (3) rules out every
  conflict.
- If \(a\notin\{0,1\}\), equation (3) fails for every pair, so the
  entire \(Q_0\)-layer is independent.

Each of the first two choices has exactly \(L/4=2^{d-4}\) elements.
This proves (2). Other layers cannot create edges between vertices of
this selected subset: a sum equal to a host element must have the same
residue modulo \(N\), and the only possible target residue here is the
computed \(t\in Q_1\).

## Scope

The obstruction allows arbitrary, even enormous, residue-dependent
heights \(H_j\); it is not a bounded-height or dense-interval argument.
It applies only when all residues of a fixed 2-adic valuation receive
the same height and there is one representative per residue. It does
not settle lifts with quotient-dependent heights \(h(r)\), nor lifts
with multiple representatives per residue. The proof pinpoints the
carry obstruction: a fixed layer height relation can realize either
the carry-zero same-layer sums or the carry-one same-layer sums, but
not both, leaving a half-layer independent set.