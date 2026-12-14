# A small-headroom translation-shift obstruction

## Exact nested-valuation profile

For a finite positive-integer host $A$, let $G_A$ join distinct $x,y\in A$
when $x+y\in A$. Define
\[
 A_{\ge v}=\{a\in A:v_2(a)\ge v\},\qquad
 k_v=\alpha(G_A[A_{\ge v}]),
\]
where every edge is still tested against membership in the original ambient
$A$. If $v$ is occupied, let $b_v=\max A_v$, where
$A_v=\{a\in A:v_2(a)=v\}$. A maximum independent set in
$G_A[A_{\ge v+1}]$ can be augmented by $b_v$: for every selected
$s\in A_{\ge v+1}$, $b_v+s$ has valuation $v$ and is larger than
$b_v$, hence is not in $A_v$. Therefore
\[
 h_v:=k_v-k_{v+1}\ge1\quad(v\text{ occupied}),\qquad
 h_v=0\quad(v\text{ unoccupied}),\qquad
 \sum_{v=0}^{V}h_v=k_0=k,
\tag{1}
\]
where $V=\max_{a\in A}v_2(a)$ and $k_{V+1}=0$.

This gives the correct small-headroom specialization of the joint
translation inequality. Let $S_v$ be a maximum independent set of
$G_A[A_{\ge v+1}]$, so $|S_v|=k_{v+1}$, and for $b\in A_v$ put
$N_v(b)=\{s\in S_v:b+s\in A_v\}$. Set
$B_T=\{b\in A_v:N_v(b)\subseteq T\}$ for $T\subseteq S_v$.
Then $\alpha(G_A[B_T])\le h_v+|T|$, because an independent subset of
$B_T$ joins $S_v\setminus T$. Consequently, for $0\le q\le1$ and
$h_v+qk_{v+1}>0$,
\[
 2\sum_{\{b,b'\}\in E(G_A[A_v])}
     q^{|N_v(b)\cup N_v(b')|}
 \ge
 \frac{\left(\sum_{b\in A_v}q^{|N_v(b)|}\right)^2}
      {h_v+qk_{v+1}}
 -\sum_{b\in A_v}q^{|N_v(b)|}.
\tag{2}
\]
The proof is the averaged Turán argument in
[`luna_joint_translation_profiles_2026-12-04.md`](luna_joint_translation_profiles_2026-12-04.md),
with the cap $k_v$ on the nested subhost in place of global $k$.
The increments $h_v$ sum to $k$, so this is a genuine valuation-budget
profile, not an assumption that the global headroom $k-|S_v|$ is small.

**Correction to the preceding boundary note.** Its formal implication
“if $r=k$ and $A_v\ne\varnothing$, then the average cross-degree is at
least one” is vacuous: such an ambient-independent $S\subseteq A_{>v}$
cannot have size $k$. The maximum element of $A_v$ has no higher-valuation
neighbor whose sum lies in $A_v$, so it augments $S$. In (1), the precise
nonvacuous headroom for the maximum higher-valuation set is $h_v\ge1$.

## A host with headroom exactly two

Let $N\ge6$, $J=\lfloor N/3\rfloor$, and
\[
 D=\{3i,3i+1:0\le i<N\}.
\]
Choose an even integer $s>100N$ and an odd integer $U>100s$. Define
\[
 B_0=\{U+2d:d\in D\},\qquad
 B_1=\{U+s+2d:d\in D\},\qquad
 S_0=\{s+6j:0\le j\le J\}.
\]
Let $W_0$ consist of all distinct sums of two distinct points of $B_0$.
Let $W_1$ consist only of sums of two distinct points of $B_1$ whose
indices $d,d'\in D$ are in the same residue class modulo $3$. Put
\[
 S=S_0\cup W_0\cup W_1,\qquad
 A=B_0\cup B_1\cup S.
\tag{3}
\]
Every point in $B_0\cup B_1$ is odd; every point in $S$ is even.
All five displayed pieces are pairwise disjoint. For explicit range
checks, using $0\le d<3N$ and $6J\le2N$ gives
\[
\begin{array}{c|c}
S_0 &[s,s+2N]\\
B_0 &[U,U+6N]\\
B_1 &[U+s,U+s+6N]\\
W_0 &[2U+2,2U+12N]\\
W_1 &[2U+2s+6,2U+2s+12N].
\end{array}
\tag{4}
\]
The actual extrema of $W_0,W_1$ can be smaller; these enclosing intervals
suffice. They are disjoint in the displayed order because $s>100N$ and
$U>100s$.

### All edge types

The conflict graph of (3) has exactly the following edges:

1. $B_0$ is a clique, with all its pair sums in $W_0$.
2. $B_1$ is the disjoint union of two cliques, one for each residue class
   $d\equiv0,1\pmod3$. Same-class sums lie in $W_1$. A cross-class sum
   has index-sum residue $1\pmod3$, while $W_1$ has only residues $0$
   and $2$; range separation excludes $W_0$ and $S_0$.
3. There are no edges between $B_0$ and $B_1$: their sums lie in
   $[2U+s,2U+s+12N]$, strictly between $W_0$ and $W_1$.
4. $S$ is independent. The sums $S_0+S_0$ lie below $U$ and above
   $\max S_0$; $S_0+W_0$ lies in the open gap between $W_0$ and $W_1$;
   $S_0+W_1$ lies above $W_1$; and every $W_i+W_j$ lies above $W_1$.
5. $B_1$ has no edge to $S$. The sum $B_1+S_0$ is odd and strictly
   above $\max B_1$, while $B_1+W_i$ is odd and above $\max B_1$.
   Sums of $B_0$ with $W_i$ are likewise odd and above $\max B_1$.
   The only $B_0$--$S$ edges are those from $S_0$ described next.

For the range assertions in item 4, $S_0+W_0$ is contained in
$[2U+s+2,2U+s+14N]$, which is above $W_0$ and below
$\min W_1=2U+2s+6$. Also $S_0+W_1$ starts at least at
$2U+3s+6>\max W_1$. The lower bound on $W_0+W_0$ is $4U+4>\max W_1$.
These inequalities follow from the chosen $s,U$.

For $d=3i+\epsilon\in D$, $\epsilon\in\{0,1\}$, and
$s_j=s+6j\in S_0$,
\[
 (U+2d)+s_j=U+s+2(d+3j)\in B_1
 \quad\Longleftrightarrow\quad i+j<N.
\tag{5}
\]
Thus every $B_0$ vertex conflicts with $s_0=s$, while no $B_1$ vertex
conflicts with $S$. Since $B_0$ is a clique and $B_1$ consists of two
cliques, an independent set contains at most one point of $B_0$ and at
most two points of $B_1$. If it contains a point of $B_0$, it omits at
least $s_0$ from $S$. Hence
\[
 M(A)=|S|+2,
\tag{6}
\]
attained by all of $S$ and one point from each $B_1$ clique. In particular,
for $v=0$, $A_{\ge1}=S$, $k_1=|S|$, $k_0=|S|+2$, and the local headroom
is exactly $h_0=2$.

For $N\ge6$, both $W_0$ and $W_1$ contain at least $2N-3$ distinct
sums from the class $d=3i$, since $i+j$ runs through every integer from
$1$ to $2N-3$. They each have at most $6N$ values, and
$|S_0|=J+1$. Therefore
\[
 4N-6\le |S|\le 13N+1,\qquad
 |A|=|S|+4N=\Theta(N),\qquad M(A)=|S|+2=\Theta(N).
\tag{7}
\]
This is a linear-size example, not a counterexample to the asymptotic
conjecture.

## Many common shifts, no translated witnesses

Take $b=U+2(3i)\in B_0$ and $b'=U+2(3i'+1)\in B_0$ with
$0\le i,i'\le N-1-J$. They form an actual internal edge because $B_0$
is a clique. By (5), both have the full neighborhood $S_0$, so
\[
 |N_S(b)\cap N_S(b')|=J+1=\Theta(N).
\]
There are $(N-J)^2=\Theta(N^2)$ such cross-class edges.

For any common shift $s_j=s+6j$, the translated endpoints lie in $B_1$
with residue classes $0$ and $1$ modulo $3$. Their sum has index-sum
residue $1\pmod3$. By definition $W_1$ contains only same-class sums,
whose residues are $0$ or $2$; the range table excludes all other pieces
of $A$. Therefore
\[
 (b+s_j)+(b'+s_j)=(b+b')+2s_j\notin A
 \quad\text{for every }s_j\in N_S(b)\cap N_S(b').
\tag{8}
\]
Thus even with headroom $h_0=2$, there are quadratically many actual
internal edges with linearly many common actual shifts, but none of those
translations preserves the witness as an element of $A$. This refutes
the direct “shared-shift parallelogram implies a translated witness” step
in the strongest local regime. It does **not** refute a global
surviving-fraction statement that charges other edges (notably the
$B_1$ cliques), and it does not solve or contradict the unrestricted
square-root bound.

The obstruction is consistent with the weighted Turán inequality (2):
for these $B_0$ edges the union neighborhoods have size $J+1$, while the
$B_1$ clique edges have empty neighborhoods and carry the other part of
the edge budget. The example shows why a proof must use more than
per-edge translation multiplicity; it must also handle how edge mass is
distributed between vertices with empty and large shift neighborhoods.
