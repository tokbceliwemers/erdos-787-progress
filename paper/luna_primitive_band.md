# What valuation-band profile flow can and cannot force

Let \(A\subset\mathbb Z_{>0}\) be finite and \(k=M(A)\). Write each
element uniquely as \(x=2^iu\) with \(u\) odd. Let \(U\) be the largest
odd part in \(A\), and use primitive bands
\[
P_j=(U/2^{j+1},U/2^j]\cap(2\mathbb Z+1).
\]
Write \(a_{i,j}=|\{2^iu\in A:u\in P_j\}|\).

## Exact top-band flow

For \(u,v\in P_j\) in the same residue class modulo \(4\),
\(u+v\equiv2\pmod4\), so
\[
2^iu+2^iv=2^{i+1}\frac{u+v}{2},
\qquad \frac{u+v}{2}\in P_j.
\tag{1}
\]
Thus same-phase conflicts in cell \((i,j)\) can only be witnessed by
cell \((i+1,j)\). If \(C\) is one such phase class, a fixed \(x\in C\)
has at most \(a_{i+1,j}\) neighbors in \(C\): each target sum determines
at most one partner. Greedy independent-set selection gives
\[
\alpha(G_A[C])\ge \frac{|C|}{a_{i+1,j}+1}.
\tag{2}
\]
In the highest primitive band \(P_0=(U/2,U]\), different valuations
have no cross-conflicts. Indeed, for \(i<i'\),
\[
2^iu+2^{i'}v=2^i(u+2^{i'-i}v)
\]
has valuation \(i\), and its odd part is \(>U/2+U>U\). Hence
independent subsets selected in distinct \((i,0)\) cells add. Taking
the larger mod-\(4\) phase in each cell, of size at least \(a_{i,0}/2\),
yields the necessary profile inequality
\[
\sum_i\frac{a_{i,0}}{2(a_{i+1,0}+1)}\le k.
\tag{3}
\]
Every occupied top-band valuation also contributes at least one
independent representative, so there are at most \(k\) such
valuations.

The flow inequality alone gives only an exponential profile envelope.
Set \(r_i=a_{i,0}/(2(a_{i+1,0}+1))\). Then
\[
a_{i,0}+1\le (2r_i+1)(a_{i+1,0}+1),
\qquad \sum_i r_i\le k.
\]
Along any consecutive occupied run, iteration to the first empty
successor and \(\log(1+2r_i)\le2r_i\) gives
\(a_{i,0}\le e^{2k}\). Since at most \(k\) valuations are occupied, the
top-band population permitted by this weighted-flow information is at
most \(k e^{2k}\). This is not a polylogarithmic bound on \(n\).

## A profile obstruction to a polylogarithmic bound from these counts

The exponential scale is not just an artifact of the last estimate.
Consider the following explicit one-band profile, with all primitive
parts in the same \(1\bmod4\) phase:
\[
a_{i,0}=3^{t-i}\quad(0\le i\le t),\qquad
a_{i,j}=0\quad(j>0),\qquad t=\lfloor k/12\rfloor.
\tag{4}
\]
The total population is
\[
\sum_{i=0}^t a_{i,0}=(3^{t+1}-1)/2
=\exp\bigl((\log 3)k/12+O(1)\bigr).
\]
For \(i<t\), (2) charges at most
\[
\left\lceil\frac{3a_{i+1,0}}{a_{i+1,0}+1}\right\rceil\le3
\]
independent representatives; the terminal cell charges one. Their
sum is at most \(3t+1<k\). The coarse Turán-flow constraint is also
satisfied: if a phase class of size \(c_i=a_{i,0}\) has independence
number at most \(k\), Turán forces
\[
a_{i+1,0}\ge c_i/k-1,
\]
and (4) has \(a_{i+1,0}=c_i/3\). The top-band cross-valuation
constraint is built into the independent-set budget, and the
lower-band matching flows are vacuous because those bands are empty.

Thus the explicit profile-only claim
\[
\text{“(1)--(3) and their cellwise Turán count consequences imply }
n\le \exp(O((\log(2k))^C))\text{ for some fixed }C\text{”}
\]
is false: the profile (4) satisfies those numerical constraints while
having \(n=\exp(\Omega(k))\). This is an obstruction to that
profile-only deduction, not an integer-host counterexample. It does
not assert that the mod-\(4\) sum maps can actually be realized with
all cell independence numbers small. Their simultaneous realization
would require arranging \(3^{t-i}\) distinct odd sums in the next
cell so that the union of their matching graphs has independence
number \(O(1)\); the profile and Turán counts do not guarantee this.

## Where the two-coordinate flow still needs structure

For lower primitive bands, the exact cross-valuation equation is
\[
2^iu+2^{i'}v=2^i(u+2^{i'-i}v),\qquad i<i'.
\tag{5}
\]
The target valuation is exactly \(i\); the shifted primitive scale of
the second summand is determined by \(2^{i'-i}v\). A higher-band
witness can occur only along the matched-scale arrows specified by
these shifted bands. A profile can record these directed arrows between
\((i,j)\) cells, but counting target labels bounds only the number of
neighbors of a fixed vertex. It does not control whether the
corresponding matching graphs in many cells have large common
independent sets, or whether their sum labels can simultaneously
realize the count profile.

The top-band obstruction already avoids lower-band cross flows
entirely. Therefore a stronger unrestricted result needs an additional
additive-realization constraint even before the lower-band directed
flow can help: a profile argument must rule out (4) using the actual
integer sum equations, rather than cell sizes, valuation transitions,
and Turán capacity alone. No stronger bound on \(n\) follows here.
