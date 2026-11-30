# A separator inequality for additive-relation hypergraphs

Let A be a finite subset of a torsion-free abelian group with a homomorphism
lambda positive on A. Define H_A on vertex set A, with a 3-edge {x,y,z}
whenever x != y and x+y=z in A. Positivity ensures these are three distinct
vertices. Let S subset A, and let C_1,...,C_q be the connected components
of H_A - S. Write M(X) for the sum-avoidance number of X with host X.

## Theorem (one-cut independence budget)

\[
  \sum_{i=1}^q M(C_i) \le (|S|+1)M(A).
\tag{1}
\]

For S empty this is equality. For a nonempty separator, (1) says that the
internal independence budgets of the pieces can exceed the ambient budget
only by a factor proportional to separator size.

### Proof

For each i choose B_i subset C_i with |B_i|=M(C_i), and put
B=union_i B_i. Consider a conflict edge {x,y} in B, with witness z=x+y in
A. If z is outside S, then {x,y,z} is an edge of H_A-S, so all three
vertices lie in one component C_i. This edge is impossible because B_i is
sum-avoiding relative to C_i. Therefore every conflict edge remaining in
B has its witness in S.

For each fixed s in S, the pairs {x,y} with x+y=s form a matching: once x
is fixed, y=s-x is unique. The graph of all remaining conflict edges on B
is thus a union of at most |S| matchings, and has maximum degree at most
|S|. Greedy independent-set extraction leaves at least |B|/(|S|+1)
vertices. They are independent in the original host A, so
M(A) >= |B|/(|S|+1), proving (1).  □

## One-step consequence for the extremal profile

Suppose |S| <= k^D and M(A)=k. Put k_i=M(C_i). Then
\[
  \sum_i k_i \le (k^D+1)k \le 2k^{D+1}
\]
for k>=1, and the number q of nonempty components is at most the same
quantity. If each C_i satisfies a bound |C_i| <= exp(C_0(log(2k_i))^2),
then
\[
  |A| \le |S| + 2k^{D+1}
          \exp\!\left(C_0\big((D+1)\log k+O(1)\big)^2\right).
\]
So a single polynomial-size cut preserves the quasipolynomial profile
(order of (log k)^2). This is a reduction to smaller hosts, not a solution:
repeated cuts can multiply the independence budget at each level. A global
argument must control the total separator loss or prove the target directly
for hosts with no small vertex separator.

The bridged padding construction in
`disjoint_union_path_radius_obstruction.md` has exactly this form: deleting
the bridge witnesses disconnects the relation hypergraph. Unlike mere
connectedness, separator size therefore detects that padding. It remains to
show that arbitrary hosts either admit a manageable global separator
structure or have enough additive connectivity to force a large independent
set.

## Finite exhaustive check

`../code/verify_relation_separator_inequality.py` checks (1) for every
positive integer host A subset {1,...,8} and every separator S subset A.
The proof above is general; the script checks the component bookkeeping and
the distinct-summand convention on all these finite cases.
