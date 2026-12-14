# Joint translation profiles on internal conflict edges

## The averaged Turán inequality

Let $A\subset\mathbb Z_{>0}$ be finite, and let $G_A$ be the graph on
$A$ joining distinct $x,y$ when $x+y\in A$; put $k=\alpha(G_A)=M(A)$.
Fix a valuation $v$ and put $B=A_v=\{b\in A:v_2(b)=v\}$. Let
$S\subseteq A_{>v}=\{s\in A:v_2(s)>v\}$ be ambient-independent, with
$r=|S|$ and $h=k-r\ge0$. For $b\in B$ define its exact cross-neighborhood
\[
 N(b)=\{s\in S:b+s\in A\}=\{s\in S:b+s\in B\}.
\]
The equality holds because $v_2(b+s)=v$. For $T\subseteq S$ put
\[
 B_T=\{b\in B:N(b)\subseteq T\},\qquad n_T=|B_T|.
\]
Any independent subset $I\subseteq B_T$ has no conflict with $S\setminus T$;
therefore $I\cup(S\setminus T)$ is ambient-independent and
\[
 \alpha(G_A[B_T])\le h+|T|.                              \tag{1}
\]

For $q\in[0,1]$ with $h+qr>0$, choose $T$ by retaining every element of
$S$ independently with probability $q$. If $E_B$ denotes the unordered
edge set of the *actual* conflict graph induced on $B$, then
\[
\boxed{
 2\sum_{\{b,b'\}\in E_B}
       q^{|N(b)\cup N(b')|}
 \ \ge\
 \frac{\left(\sum_{b\in B}q^{|N(b)|}\right)^2}{h+qr}
       -\sum_{b\in B}q^{|N(b)|}.
}                                                        \tag{2}
\]
If $h=q=0$, both sides are interpreted by the limit $q\downarrow0$; under
(1), every $N(b)$ is then nonempty and the limit is $0\ge0$.

### Proof, including the zero-denominator event

Fix $T$. If $h+|T|>0$, Turán's bound and (1) give
\[
 2e(G_A[B_T])\ge \frac{n_T^2}{h+|T|}-n_T.
\tag{3}
\]
If $h=0$ and $T=\varnothing$, (1) says
$\alpha(G_A[B_\varnothing])=0$, which forces $B_\varnothing=\varnothing$;
set the fraction in (3) to zero in this case. Thus the exceptional
$T=\varnothing$ contributes neither vertices nor edges. For the random
$T$,
\[
 \mathbb E n_T=\sum_{b\in B}q^{|N(b)|},\qquad
 \mathbb E|T|=qr,
\]
and an actual edge $\{b,b'\}\in E_B$ survives in $G_A[B_T]$ exactly when
$N(b)\cup N(b')\subseteq T$, an event of probability
$q^{|N(b)\cup N(b')|}$. Finally weighted Cauchy gives
\[
 \mathbb E\frac{n_T^2}{h+|T|}
 \ge \frac{(\mathbb E n_T)^2}{\mathbb E(h+|T|)}
 =\frac{(\mathbb E n_T)^2}{h+qr};
\]
when $h=0,T=\varnothing$, the numerator is zero, so this is applied on
$h+|T|>0$. Taking expectations in (3) proves (2).

At $q=0,h>0$, the statement is just (3) for $T=\varnothing$. When
$h=0,q>0$, $B_\varnothing=\varnothing$ as above, but
$h+qr=qr>0$, so the expectation argument remains valid. This addresses
the case where the empty random subset would otherwise give a zero
Turán denominator. At $q=0$, interpret $0^0=1$, as dictated by the
probability $\mathbb P(N(b)\subseteq\varnothing)$.

## What the weights say, and what they do not say

The edge weight in (2) is exactly the probability that both endpoints
survive the random deletion of all cross-neighbors. Thus (2) is a genuine
constraint on the *joint* neighborhoods of realized internal conflict
edges, not just on the average translation degree. In particular,
if $h$ is small and many vertices have small $N(b)$, Turán forces many
actual internal edges whose endpoint-neighborhood unions are small.

There is an additive parallelogram attached to each such edge/shift: if
$\{b,b'\}\in E_B$ and $s\in N(b)\cap N(b')$, then
$b+s,b'+s\in B$ and
\[
 (b+s)+(b'+s)=(b+b')+2s.
\tag{4}
\]
But the left side of (4) is a conflict edge only if the translated witness
$(b+b')+2s$ belongs to $A$. Membership of $b+b'$ in $A$ and of both
translated endpoints in $B$ does not imply this extra membership. The
following positive-integer family makes this failure exact for
quadratically many edges.

## A realizable obstruction to translated-witness closure

Choose odd $a$ with $1\le a<N/2$, and an odd integer
$u>10(N+a)$. Put
\[
 B=\{b_i=u+2i:0\le i<N\},\qquad S=\{s\},\quad s=2a,
\]
so $v_2(b_i)=0<v_2(s)$. Let $R=\{0,1\}\subset\mathbb Z/4\mathbb Z$ and
include exactly the following pair sums as witnesses:
\[
 W=\{b_i+b_j:0\le i<j<N,\ i+j\pmod4\in R\},
 \qquad A=B\cup\{s\}\cup W.
\tag{5}
\]
The choice of $u$ makes $W$ disjoint from $\{s\}$; parity makes $W$
disjoint from $B$. For $b_i,b_j\in B$, their sum belongs to $A$ if and
only if $i+j\pmod4\in R$. Hence all pairs within the residue-0 class
(and within residue-2) are edges, and there are $\gg N^2$ actual edges
with both endpoints in the first $N-a$ indices. For each such interior
endpoint, $N(b_i)=\{s\}$, since $b_i+s=b_{i+a}\in B$. Thus a quadratic
number of actual internal edges have
\[
 |N(b_i)\cup N(b_j)|=1.
\]

Nevertheless, for every one of these edges whose translated endpoints
remain in $B$, their translated sum is
\[
 (b_i+s)+(b_j+s)=2u+2(i+j+2a).
\]
Since $a$ is odd, adding $2a$ to the index-sum residue changes
$R=\{0,1\}$ to $\{2,3\}$ modulo $4$. This translated sum is therefore
not in $W$; it is even and larger than $s$, so it is neither in $B$ nor
 equal to $s$. Consequently it is **not in $A**. The shared shift creates
the parallelogram of endpoints but no translated conflict edge.

The internal independence number is still linear in $N$: with
$n_j=|\{i:i\equiv j\pmod4\}|$, the residue-1 and residue-3 classes are
independent, while each is complete to the other; classes 0 and 2 are
cliques, and the cross-class relations imply
\[
 \max(n_1,n_3)\le\alpha(G_A[B])\le\max(n_1,n_3)+1
 =N/4+O(1).
\]
The lower bound is attained by taking one of the independent residue
classes. (The upper bound follows by cases: using class 1 excludes 0 and
3 and allows at most one vertex of clique 2; using class 3 is symmetric;
using neither 1 nor 3 allows at most one vertex from each of the cliques
0 and 2.) Therefore in the full host $k\ge N/4+O(1)$, and with
$r=1$ the headroom $h=k-r$ is already macroscopic. This example does not
contradict (2), nor the global conjecture. It does refute the direct
structural inference that shared actual shifts force translated
witnesses, even when the internal edge count is quadratic and the
union-neighborhood weight is only $q$ per edge.

## Exact scope and remaining gap

I have verified (2) with the natural convention at $h=0,T=\varnothing$.
The progression host (5) isolates the first failed upgrade: from small
$|N(b)\cup N(b')|$ one gets actual translated endpoint pairs, but not
membership of their translated sums in $A$. The random-subset Turán
inequality remains useful when $h=k-r$ is small; the example has
$h=\Theta(|B|)$, so it does not show that the weighted bound is
quantitatively vacuous in the near-extremal regime.

To obtain a square-root-scale result, a further argument would have to
use either the small headroom to control the incidence profile more
strongly than (2), or some global fact coupling translated candidate
witnesses to actual membership in $A$ across many valuation slices. No
such coupling is proved here, and (2) alone does not imply
$\log n=O((\log k)^2)$.
