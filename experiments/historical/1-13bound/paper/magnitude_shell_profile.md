# A dynamic-range criterion from magnitude shells

This is an unconditional special case of the square-root target, using the
edge-sum coloring lemma in weighted_separator_tree_criterion.md.

## Theorem

Let A be a finite nonempty set of positive reals, let k = M(A), and put
R = max(A) / min(A). Then

    |A| ≤ 4 k^(floor(log_2 R) + 1).

Consequently, for each fixed D, if R ≤ k^D, then

    log |A| ≤ (D / log 2) (log k)^2 + O(log k).

Thus hosts whose multiplicative dynamic range is polynomial in their
sum-avoidance number satisfy the desired quasipolynomial profile.

## Proof

Write m = min(A) and L = floor(log_2 R). Define disjoint shells

    A_0 = A ∩ [m, 2m],
    A_i = A ∩ (2^i m, 2^(i+1) m]  for 1 ≤ i ≤ L,
    A_(L+1) = empty.

For distinct x,y in A_i, their sum lies in A_(i+1): for i=0, distinctness
forces x+y > 2m; for i≥1, both summands exceed 2^i m. In both cases the
sum is at most 2^(i+2)m. If the sum is in A, it is therefore in A_(i+1).
Let W_i be the set of distinct such witnesses in A_(i+1), and let
m_i = |A_i|.

The conflict graph induced on A_i has all its edge sums in W_i. The
edge-sum coloring lemma gives chromatic number at most
rho(|W_i|), where rho(s)=max(1,floor((s+3)/2)). Its largest color class is
independent in the original host, so

    m_i ≤ k rho(|W_i|) ≤ k (m_(i+1) + 1).

At the top, W_L is empty, hence A_L is independent and m_L ≤ k. Iterating
the recurrence gives

    m_i ≤ sum_(j=1)^(L-i+1) k^j ≤ 2 k^(L-i+1)

for k≥2. Summing over i gives |A| ≤ 4 k^(L+1). The case k=1 is immediate
for positive hosts: every two distinct elements would need their sum in A,
which is impossible for the largest element.

## A block inequality for every consecutive shell interval

The shell argument also applies to the union of any consecutive block of
shells, not just one shell. Write

    B_[a,b] = A_a ∪ A_(a+1) ∪ ... ∪ A_b,
    P_[a,b] = A_(a+1) ∪ ... ∪ A_(b+1),

where the shell after the top occupied shell is empty. Every witness for a
conflict with both endpoints in $B_{[a,b]}$ lies in $P_{[a,b]}$. Indeed,
if the larger endpoint lies in shell $j$ and the other in a lower shell,
their sum lies in shell $j$ or $j+1$; if both lie in shell $j$, distinctness
forces their sum into shell $j+1$. Thus all endpoint sums use at most
$|P_{[a,b]}|$ values. Applying the edge-sum coloring lemma gives the
interval constraint

    sum_(i=a)^b m_i <= k rho(sum_(i=a+1)^(b+1) m_i).                 (B)

This is an unconditional consequence of the additive host, so any scalar
shell-profile argument can use (B), in addition to the single-shell
recurrences. The relaxation test in
`shell_profile_relaxation_barrier.md` shows that (B) still does not force
the target: a geometric mass profile can satisfy every such interval
constraint while being far larger than quasipolynomial in $k$.

## A cross-layer bound using suffix maxima

Let $\ell=\max\{i:m_i>0\}$ be the last occupied shell. This is not
always the index $L=\lfloor\log_2 R\rfloor$ used above: with the stated
boundary convention, if $R=2^L$ with $L\ge1$, its maximum lies at the
upper endpoint of shell $L-1$ and shell $L$ is empty. Define
$\mu_i=\max_{i\le j\le\ell}m_j$ for $0\le i\le\ell$. Then the witness
matchings imply the following profile inequality for every positive host,
with no monotonicity assumption and allowing empty intermediate shells:
\[
 M(A)\ge\frac18\sum_{i=0}^{\ell-1}\frac{m_i}{\mu_{i+1}}.
                                                        \tag{C}
\]

For $i<\ell$, properly color the conflict graph on $A_i$ using its within-shell
witness palette $A_{i+1}$. Its chromatic number $\chi_i$ is at most
$\rho(m_{i+1})\le2\mu_{i+1}$. Choose a color uniformly, then retain each
vertex in that color independently with probability
\[
 p_i=\frac{\chi_i}{4\mu_{i+1}}\le\frac12.
\]
Each vertex of $A_i$ is thereby retained with probability
$1/(4\mu_{i+1})$, and no two retained vertices from that shell conflict.
Make these choices independently across shells. The expected retained
vertex count is $\frac14\sum_{i<\ell}m_i/\mu_{i+1}$.

Fix an upper selected shell $A_j$, $1\le j<\ell$, and count all conflict
edges from every lower selected shell to $A_j$ together. Every such witness
lies in $A_j\cup A_{j+1}$. For a fixed witness and upper endpoint
$y\in A_j$, the lower endpoint is uniquely determined and belongs to at
most one lower shell. Thus the total number of these edges is at most
\[
 (m_j+m_{j+1})m_j\le2\mu_jm_j.
\]
For an edge from $A_i$, $i<j$, the endpoint-retention probability is
\[
 \frac1{16\mu_{i+1}\mu_{j+1}}
 \le\frac1{16\mu_j\mu_{j+1}},
\]
because $\mu_{i+1}\ge\mu_j$. The expected number of retained cross edges
ending in $A_j$ is therefore at most $m_j/(8\mu_{j+1})$, half the expected
retained vertex count in $A_j$. Summing over $j$ and deleting one endpoint
per remaining edge leaves an independent set of size at least
$\frac18\sum_{i<\ell}m_i/\mu_{i+1}$, proving (C).

The top occupied shell is internally independent, since the sum of two of
its distinct positive elements exceeds $\max(A)$. Cross edges from lower
selected shells into it have at most $m_\ell^2$ possible pairs: a witness
in $A_\ell$ and an upper endpoint in $A_\ell$ determine the lower endpoint
uniquely. Each selected lower endpoint is retained with probability at most
$1/(4m_\ell)$, so deleting only upper endpoints removes at most
$m_\ell/4$ top vertices in expectation. Similarly, orient the other
selected cross edges toward their higher-index endpoint and delete only
that endpoint, preserving all bottom-shell selections. Thus, when
$\ell\ge1$, the argument gives the sharper bound
\[
 M(A)\ge \frac{3m_\ell}{4}+\frac{m_0}{4\mu_1}
       +\frac18\sum_{1\le i<\ell}\frac{m_i}{\mu_{i+1}}.
\]
When $\ell=0$, the whole host is independent and $M(A)=m_0$.

More generally, the same sampling argument works with any
$0\le a\le\tfrac12$: retain each selected vertex of $A_i$ with marginal
probability $a/\mu_{i+1}$, by taking
$p_i=a\chi_i/\mu_{i+1}\le2a$ inside a uniformly chosen color class.
The expected cross-edge loss into an intermediate shell is at most
$2a^2m_i/\mu_{i+1}$, and the loss into the top shell is at most
$a m_\ell$. Therefore
\[
 M(A)\ge (1-a)m_\ell
       +a\frac{m_0}{\mu_1}
       +(a-2a^2)\sum_{1\le i<\ell}\frac{m_i}{\mu_{i+1}}
 \qquad(0\le a\le\tfrac12).
\tag{D}
\]
The previous displayed refinement is the specialization $a=\tfrac14$.

There is also an adaptive form that records the actual cross-layer witness
palettes. For $1\le j\le\ell$, let
\[
 \mathcal W_j=\{x+y\in A:x\in A_0\cup\cdots\cup A_{j-1},\ y\in A_j\},
 \qquad w_j=|\mathcal W_j|.
\]
For every $0\le a\le\tfrac12$,
\[
 M(A)\ge m_\ell-a w_\ell
       +a\frac{m_0}{\mu_1}
       +\sum_{1\le j<\ell}
          \left(a-\frac{a^2w_j}{\mu_j}\right)
          \frac{m_j}{\mu_{j+1}}.
\tag{E}
\]
Indeed, for a fixed witness and upper endpoint in $A_j$, the lower endpoint
is unique, so there are at most $w_jm_j$ potential cross edges into $A_j$.
Independent shell sampling bounds their expected count by
$a^2w_jm_j/(\mu_j\mu_{j+1})$. For the top shell, the corresponding loss is
at most $aw_\ell$. Since $w_j\le m_j+m_{j+1}\le2\mu_j$ for $j<\ell$ and
$w_\ell\le m_\ell$, (E) implies (D). The adaptive form isolates the
remaining issue: the scalar profile sees only the crude upper bounds on
$w_j$, while a proof of the target must exploit how these palettes are
actually realized and reused by additive equations.

One can sharpen (E) further by charging the realized cross edges directly.
Let $e_j$ be the number of conflict edges with one endpoint in
$A_0\cup\cdots\cup A_{j-1}$ and the other in $A_j$. For every
$0\le a\le\tfrac12$,
\[
 M(A)\ge m_\ell-\frac{a e_\ell}{m_\ell}
       +a\frac{m_0}{\mu_1}
       +\sum_{1\le j<\ell}
          \left(a-\frac{a^2e_j}{\mu_jm_j}\right)
          \frac{m_j}{\mu_{j+1}}.
\tag{F}
\]
For a fixed selected edge into $A_j$, the endpoint-selection probability
is at most $a^2/(\mu_j\mu_{j+1})$; into the top shell it is at most
$a/m_\ell$. Charging each such edge to its higher-shell endpoint proves
(F). Since $e_j\le w_jm_j$, (F) implies (E). Unlike (C)--(E), (F)
records whether a large witness palette actually supports many edges.

The edge counts can be retained separately by shell pair. For $i<j$, let
$e_{ij}$ be the number of conflict edges between $A_i$ and $A_j$. The same
sampling and deletion argument gives the stronger bound
\[
 M(A)\ge m_\ell+a\frac{m_0}{\mu_1}
 -a\sum_{i<\ell}\frac{e_{i\ell}}{\mu_{i+1}}
 +\sum_{1\le j<\ell}\left(
      a\frac{m_j}{\mu_{j+1}}
      -a^2\sum_{i<j}
         \frac{e_{ij}}{\mu_{i+1}\mu_{j+1}}
   \right).
\tag{G}
\]
Indeed, an intermediate-shell endpoint is deleted with probability at most
$a^2/(\mu_{i+1}\mu_{j+1})$ for an edge from $A_i$ to $A_j$; a top-shell
endpoint is deleted with probability at most $a/\mu_{i+1}$. Since
$\mu_{i+1}\ge\mu_j$ for $i<j$, grouping the $e_{ij}$ recovers (F).
Formula (G) preserves the layer of the lower endpoint and can be strictly
stronger when cross edges are concentrated between distant shells.

One can also choose a separate sampling parameter $a_i\in[0,1/2]$ for
each lower shell $A_i$. This gives
\[
 M(A)\ge m_\ell+
 \sum_{i<\ell}a_i\frac{m_i-e_{i\ell}}{\mu_{i+1}}
 -\sum_{0\le i<j<\ell}
     a_i a_j\frac{e_{ij}}{\mu_{i+1}\mu_{j+1}}.
\tag{H}
\]
The right side is multi-affine in the parameters, so its maximum over the
box $[0,1/2]^\ell$ is attained at a corner. Equivalently,
\[
 M(A)\ge m_\ell+
 \max_{S\subseteq\{0,\ldots,\ell-1\}}
 \left[
   \frac12\sum_{i\in S}\frac{m_i-e_{i\ell}}{\mu_{i+1}}
   -\frac14\sum_{i<j,\ i,j\in S}
       \frac{e_{ij}}{\mu_{i+1}\mu_{j+1}}
 \right].
\tag{I}
\]
This turns the best layer-dependent sampling choice into a finite weighted
subset optimization. The uniform-parameter bound (G) is only a one-variable
slice of (H).

There is an additional adaptive gain when the within-shell witness palettes
are much smaller than the next shells. Put
\[
 v_i=\left|\{x+y\in A:x,y\in A_i,\ x\ne y\}\right|,
 \qquad c_i=\rho(v_i)\quad(i<\ell).
\]
The witness-colouring lemma gives $\chi(G_A[A_i])\le c_i$, while
$v_i\le m_{i+1}$ and hence $c_i\le2\mu_{i+1}$. For separate
$a_i\in[0,1]$, sample a uniform color class in each $A_i$ and thin it so
each vertex is retained with probability $a_i/c_i$. Deleting upper endpoints
of selected cross edges as before yields
\[
 M(A)\ge m_\ell+
 \sum_{i<\ell}a_i\frac{m_i-e_{i\ell}}{c_i}
 -\sum_{0\le i<j<\ell}a_i a_j\frac{e_{ij}}{c_ic_j}.
\tag{J}
\]
The previous family (H) is included by setting
$a_i^{\rm new}=a_i^{\rm old}c_i/\mu_{i+1}$, which lies in $[0,1]$
because $a_i^{\rm old}\le1/2$ and $c_i\le2\mu_{i+1}$. It gives the same
vertex-retention probabilities, so optimizing (J) dominates (H). As in (H),
the objective is multi-affine; its maximum occurs at $a_i\in\{0,1\}$:
\[
 M(A)\ge m_\ell+
 \max_{S\subseteq\{0,\ldots,\ell-1\}}
 \left[
    \sum_{i\in S}\frac{m_i-e_{i\ell}}{c_i}
    -\sum_{i<j,\ i,j\in S}\frac{e_{ij}}{c_ic_j}
 \right].
\tag{K}
\]
This formulation combines the realized cross-edge matrix with the actual
within-shell palettes instead of bounding those palettes by shell masses.

There is a useful all-shell subset form that does not require selecting the
top shell. For any $T\subseteq\{0,\ldots,\ell\}$, retain only shells in
$T$, sampling a uniform within-shell color class and thinning it to
marginal $1/c_i$ for each $i<\ell$, and including $A_\ell$ in full
if $\ell\in T$. Deleting one endpoint per surviving cross edge gives
\[
 M(A)\ge \sum_{i\in T}\frac{m_i}{c_i}
 -\sum_{\substack{i<j\\i,j\in T}}\frac{e_{ij}}{c_ic_j}.
\tag{P}
\]
For $T$ containing $\ell$, (P) is exactly the corner family (K); the
additional choices omit the top shell. Thus if $M(A)\le k$, every such
subset has its right side at most $k$.

### A Caro--Wei bound from the cross-shell degree profile

The endpoint-deletion estimate in (P) can be improved by applying the
Caro--Wei inequality after the same independent-color-class sampling. For
$i\ne j$ and $x\in A_i$, define
\[
 d_{ij}(x)=|\{y\in A_j:x+y\in A\}|.
\]
For any $0\le p_i\le1/c_i$,
\[
 M(A)\ge
 \sum_{i=0}^{\ell}p_i\sum_{x\in A_i}
 \frac{1}{1+\sum_{j\ne i}p_jd_{ij}(x)}.
 \tag{CW}
\]
To see this, properly color the within-shell conflict graph using at most
$c_i$ colors, choose a color uniformly, and thin it so each vertex in shell
$i$ is retained with marginal probability $p_i$. The retained set has no
within-shell conflicts. Conditional on retaining $x\in A_i$, its expected
cross-shell degree is exactly $\sum_{j\ne i}p_jd_{ij}(x)$, since choices
in distinct shells are independent. For every realization, Caro--Wei gives
an independent subset of size at least $\sum_x(1+\deg(x))^{-1}$: in a
uniform random ordering of the retained vertices, select a vertex when it
is first in its closed neighborhood. The selected set is independent and
each vertex is selected with probability $(1+\deg(x))^{-1}$. The map
$u\mapsto(1+u)^{-1}$ is convex on $[0,\infty)$, so Jensen's inequality
gives (CW) after taking expectations.

If only the witness-palette sizes
$w_{ij}=|(A_i+A_j)\cap A|$ are retained, then
$d_{ij}(x)\le w_{ij}$ for each $x$, because a fixed witness and endpoint
determine the other endpoint. Hence the coarser consequence is
\[
 M(A)\ge\sum_i
 \frac{p_i m_i}{1+\sum_{j\ne i}p_jw_{ij}}.
 \tag{CW'}
\]
The full degree-profile version (CW) is at least as strong. In contrast to
(P), it charges a conflict-heavy selected graph through reciprocal degrees
rather than subtracting every edge, so it can remain informative when
endpoint deletion has a large edge-loss term. It is still only a necessary
constraint on shell data; no universal $S=O((\log k)^2)$ bound follows yet.

The normalized palette mass also constrains the *number and sizes* of
occupied shells. Put
\[
 S=\sum_{i=0}^{\ell}\frac{m_i}{c_i},
\qquad r=|\{i\le\ell:m_i>0\}|,
\]
with $c_\ell=1$ and $a_i=m_i/c_i$. Since
$c_i=\rho(v_i)\le v_i+1\le m_{i+1}+1$ for $i<\ell$,
\[
 m_i\le a_i(m_{i+1}+1),\qquad
 1+m_i\le(1+a_i)(1+m_{i+1}).
\]
Iterating and using $m_\ell\le k$ gives
\[
 1+m_i\le(k+1)\exp(S)\qquad(0\le i\le\ell).
\]
Call an occupied shell low if $a_i<1/2$ and high otherwise. The top shell
is high. For each low shell, $c_i>2m_i$, so $m_{i+1}>0$ and
$c_i=\rho(v_i)\le(m_{i+1}+3)/2$. Thus $m_{i+1}>4m_i-3$, which implies
$m_{i+1}\ge2m_i$ for positive integer $m_i$.
Thus every consecutive low run of length $q$ ends at an occupied high
shell of size at least $2^q$. The product recurrence above bounds the log
of that endpoint size by $S+\log(k+1)$. There are at most $2S$ high
occupied shells and at most $2S+1$ low runs, so
\[
 r\le2S+(2S+1)\frac{S+\log(k+1)}{\log2}.
\]
Combining with the maximum shell-size bound yields the profile-only
estimate
\[
 |A|\le(k+1)e^S\left(2S+(2S+1)\frac{S+\log(k+1)}{\log2}\right).
\tag{X}
\]
In particular, if $S\le\log|A|$, then
\[
 S\ge\log|A|-\log(k+1)-O\!\left(\log(2+\log|A|+\log k)\right);
\]
if $S>\log|A|$, this lower bound is automatic. This does not settle the
target: the critical scale $S\asymp\log^2 k$ is still below $2k$, where
(Q)'s quadratic edge-density consequence begins to apply.

Assume $M(A)\le k$. This also yields a normalized Tur\'an-type consequence.
For any fixed set of shell indices $T$, put
\[
 S_T=\sum_{i\in T}\frac{m_i}{c_i},\qquad
 W_T=\sum_{\substack{i<j\\i,j\in T}}\frac{e_{ij}}{c_ic_j}.
\]
If $S_T\ge2k$, then
\[
 W_T\ge\frac{S_T^2}{4k}.
\tag{Q}
\]
Indeed, choose a random subcollection $R\subseteq T$ by including each
index independently with probability $p$. Averaging (P) over $R$ gives
$pS_T-p^2W_T\le k$. Taking $p=2k/S_T\le1$ proves (Q). This forces
quadratically many palette-normalized cross edges on every collection of
shells with total normalized mass at least $2k$. It is stronger than a
single pairwise lower bound when many shells are involved, but by itself it
does not show that the reflected matchings at different pairs are
compatible.

The Caro--Wei refinement (CW) strengthens this for the same shell subset.
Write $a_i=m_i/c_i$ and $b_{ij}=e_{ij}/(c_ic_j)$. Taking
$p_i=1/c_i$ on $T$ and zero off $T$, then applying Jensen once more over
vertices in each shell, gives
\[
 M(A)\ge\sum_{i\in T}
       \frac{a_i^2}{a_i+\sum_{j\in T\setminus\{i\}}b_{ij}}.
\]
Cauchy--Schwarz and $\sum_{i\in T}\sum_{j\ne i}b_{ij}=2W_T$ imply
\[
 k\ge \frac{S_T^2}{S_T+2W_T},\qquad
 W_T\ge \frac{S_T^2/k-S_T}{2}.
 \tag{Q-CW}
\]
Together with (P), this yields
\[
 W_T\ge\max\!\left\{0,\ S_T-k,
                    \frac{S_T^2/k-S_T}{2}\right\}.
\]
For $S_T\ge2k$, (Q-CW) improves (Q) to
$W_T\ge S_T^2/(2k)-S_T/2$; the two bounds agree at $S_T=2k$, and
the Caro--Wei bound is strictly stronger above that threshold. The gain
does not reach the critical $S_T\asymp\log^2 k$ range, which lies below
$k$ for large $k$.

The same edge matrix also records a local mixed-energy signal. For $i<j$,
let $P_{ij}=(A_i\mathbin{+}A_j)\cap A$ and
\[
 r_{ij}(z)=|\{(x,y)\in A_i\times A_j:x+y=z\}|.
\]
Then $e_{ij}=\sum_{z\in P_{ij}}r_{ij}(z)$ and
$|P_{ij}|\le m_j+m_{j+1}$, since all such sums lie in $A_j\cup A_{j+1}$.
Define the host-restricted mixed energy
\[
 E_A(A_i,A_j)=\sum_{z\in P_{ij}}r_{ij}(z)^2.
\]
It counts ordered pairs of cross-conflict edges sharing a witness and is
bounded above by the usual mixed additive energy. Cauchy--Schwarz gives the
exact localized bound
\[
 E_A(A_i,A_j)\ge\frac{e_{ij}^2}{m_j+m_{j+1}}.
\tag{L}
\]
For example, if $m_{j+1}\le m_j$ and $e_{ij}\ge\eta m_j^2$, then
$E_A(A_i,A_j)\ge\frac12\eta^2m_j^3$, hence
$E_A(A_i,A_j)/(m_im_j^2)\ge\eta^2m_j/(2m_i)$. Thus a cross-edge block
large enough to cause serious loss in (J) forces nontrivial additive energy
between its endpoint shells.

Under the standing assumption $M(A)\le k$, the singleton case of (P) gives
$m_i/c_i\le k$, so $S_T\ge2k$
requires at least two nonempty shells. By (Q), some pair $i<j$ in $T$
has cross-edge density
\[
 \frac{e_{ij}}{m_im_j}\ge\frac1{2k}.
\tag{R}
\]
To see this, write $a_i=m_i/c_i$ and $q_{ij}=e_{ij}/(m_im_j)$. Then
$W_T=\sum_{i<j}a_i a_jq_{ij}$ and
$\sum_{i<j}a_i a_j\le S_T^2/2$. If all $q_{ij}<1/(2k)$, this would give
$W_T<S_T^2/(4k)$, contradicting (Q). Combining (R) with (L) localizes
mixed energy to that pair:
\[
 E_A(A_i,A_j)\ge
 \frac{m_i^2m_j^2}{4k^2(m_j+m_{j+1})}.
\tag{S}
\]
For example, if $m_{j+1}\le C m_j$, the right side is at least
$m_i^2m_j/(4k^2(1+C))$. This still yields only a pairwise structured
signal; the missing task is to couple it to other layers and control the
ambient conflicts after extraction.

For $S_T\ge2k$, (Q-CW) improves the pair-density conclusion as well. Since
\[
 \sum_{i<j,\ i,j\in T}a_i a_j
 =\frac{S_T^2-\sum_{i\in T}a_i^2}{2}\le\frac{S_T^2}{2},
\]
some pair $i<j$ in $T$ satisfies
\[
 \frac{e_{ij}}{m_im_j}\ge \frac1k-\frac1{S_T}.
 \tag{R-CW}
\]
At $S_T=2k$ this recovers (R), and for $S_T>2k$ it is stronger.
Combining with (L) gives the corresponding localized energy bound with
$(1/k-1/S_T)^2$ in place of $1/(4k^2)$.

More is true about the collection of such pairs. Let
\[
 \mathcal H_T=\left\{(i,j):i<j,\ i,j\in T,\ m_im_j>0,\
          e_{ij}\ge\frac{m_im_j}{4k}\right\},
 \qquad a_i=\frac{m_i}{c_i},
 \qquad Z_T=\sum_{(i,j)\in\mathcal H_T}a_i a_j.
\]
If $S_T\ge2k$, then
\[
 Z_T\ge\frac{S_T^2}{8k}.
\tag{U}
\]
Indeed, pairs outside $\mathcal H_T$ contribute less than $S_T^2/(8k)$
to $W_T$, whereas (Q) gives $W_T\ge S_T^2/(4k)$; on
$\mathcal H_T$, each density factor $e_{ij}/(m_im_j)$ is at most one.
Consequently some shell has heavy-neighbor normalized mass at least
$2Z_T/S_T\ge S_T/(4k)$, and, since every $a_i\le k$ by the singleton
case of (P), the number of heavy pairs is at least $Z_T/k^2$. Every
heavy pair satisfies the localized energy estimate
\[
 E_A(A_i,A_j)\ge
 \frac{m_i^2m_j^2}{16k^2(m_j+m_{j+1})}.
\tag{V}
\]
This is a multi-pair energy package, although it still supplies no
compatibility between the reflection matchings belonging to different
pairs.

There is also a weighted independence restriction on the graph
$\mathcal H_T$. Put $c_*=4-2\sqrt2$. Its maximum independent-set weight
$\sum_{i\in I}a_i$ is strictly below $c_*k$. If $I$ is independent, all
its pair densities are below $1/(4k)$. For normalized mass
$S_I\in[c_*k,2k]$, (P) gives $W_I\ge S_I-k$, while the density cap gives
$W_I<S_I^2/(8k)$; these are incompatible because
$S_I-k\ge S_I^2/(8k)$ on that interval. If $S_I\ge2k$, (Q) gives the
stronger contradiction $W_I\ge S_I^2/(4k)$. This independent-set cap
does not by itself lower-bound $Z_T$ when vertex weights $a_i$ can be
arbitrarily small.

On the restricted subcollection $T_+=\{i\in T:a_i\ge1\}$, weighted
Caro--Wei does yield an additional edge-mass estimate. Give vertex $i$ an
independent exponential clock of rate $a_i$ and select it if its clock is
the minimum in its closed neighborhood. The selected set is independent,
and its expected weight is
\[
 \sum_{i\in T_+}\frac{a_i^2}{a_i+\sum_{j\sim i}a_j}
 \ \ge\ \frac{S_{T_+}^2}
 {S_{T_+}+\sum_{\{i,j\}\in E(\mathcal H_{T_+})}(a_i+a_j)}
 \ \ge\ \frac{S_{T_+}^2}{S_{T_+}+2Z_{T_+}},
\]
where the last inequality uses $a_i+a_j\le2a_ia_j$ for $a_i,a_j\ge1$.
Combining this with the independent-set cap gives
\[
 Z_{T_+}\ge\frac{S_{T_+}^2}{2c_*k}-\frac{S_{T_+}}2.
\]
The restriction $a_i\ge1$ is essential for this conversion from weighted
independence to weighted edge mass.

There is a tunable version. For any $0<\lambda<1/2$, define
\[
 \mathcal H_T(\lambda)=\{(i,j):i<j,\ i,j\in T,\ m_im_j>0,\
                   e_{ij}\ge (\lambda/k)m_im_j\},
 \qquad Z_T(\lambda)=\sum_{(i,j)\in\mathcal H_T(\lambda)}a_i a_j.
\]
The same subset argument shows that this graph has weighted independence
number less than
\[
 c_\lambda k,
 \qquad c_\lambda=\frac{2}{1+\sqrt{1-2\lambda}}.
\]
The direct density split gives, for every $T$,
\[
 Z_T(\lambda)\ge\max\!\left\{0,
   S_T-k-\frac{\lambda S_T^2}{2k}\right\},
\tag{U_\lambda-a}
\]
and, if $S_T\ge2k$,
\[
 Z_T(\lambda)\ge\frac{1-2\lambda}{4k}S_T^2.
\tag{U_\lambda-b}
\]
The Caro--Wei mass bound (Q-CW) further gives, for $S_T\ge2k$,
\[
 Z_T(\lambda)\ge\frac{1-\lambda}{2k}S_T^2-\frac{S_T}{2}.
 \tag{U_\lambda-c}
\]
These follow by bounding the non-heavy contribution by
$\lambda S_T^2/(2k)$ and using respectively $W_T\ge S_T-k$ from (P)
and $W_T\ge S_T^2/(4k)$ from (Q); (U$_\lambda$-c) uses (Q-CW).
On
$T_+=\{i\in T:a_i\ge1\}$, the restricted Caro--Wei bound also gives
\[
 Z_{T_+}(\lambda)\ge
 \frac{1+\sqrt{1-2\lambda}}{4k}S_{T_+}^2-\frac{S_{T_+}}2.
\]
Choosing $\lambda=1/(2\log(2k))$ makes the threshold density
$1/(2k\log(2k))$ and gives $c_\lambda=1+O(1/\log k)$. For
$S_T\ge2k$, (U$_\lambda$-c) places at least the full Turan-scale edge
mass on pairs at this smaller density threshold. The tradeoff is that the
localized energy per such pair loses a factor $\lambda^2$:
\[
 E_A(A_i,A_j)\ge
 \frac{\lambda^2m_i^2m_j^2}{k^2(m_j+m_{j+1})}.
\]
These parameterized bounds sharpen the aggregate graph constraint but do
not by themselves resolve the compatibility barrier.

There is also an exact two-shell dichotomy. Set $c_i=\rho(v_i)$ for
$i<\ell$, and set $c_\ell=1$ since the top shell is independent. For any
$i<j\le\ell$, sampling independently from just $A_i,A_j$ and deleting one
endpoint per surviving cross edge gives
\[
 M(A)\ge \frac{m_i}{c_i}+\frac{m_j}{c_j}
                  -\frac{e_{ij}}{c_ic_j}.
\tag{M}
\]
To get exact marginals $1/c_i$, choose a uniform color class of $A_i$ and
thin it at rate $\chi_i/c_i\le1$; do the same for $A_j$ unless $j=\ell$,
in which case include the top shell. Thus if $M(A)\le k$, then
\[
 e_{ij}\ge m_ic_j+m_jc_i-kc_ic_j.
\tag{N}
\]
The right side can be negative, in which case the inequality is vacuous.
When it is positive, palette averaging yields one witness $z\in P_{ij}$ with
\[
 r_{ij}(z)\ge
 \frac{m_ic_j+m_jc_i-kc_ic_j}{m_j+m_{j+1}}.
\]
Its edges are an exact reflection matching between
$Y_z=\{y\in A_j:z-y\in A_i\}$ and $z-Y_z\subseteq A_i$. In particular,
if $m_{j+1}\le m_j/Q$ and $e_{ij}\ge\eta m_j^2$, some center reflects at
least $\eta/(1+1/Q)$ of $A_j$ into $A_i$. This supplies a large matched
subpair, but not self-symmetry or control of the other witness colors, which
the palette-rigidity theorem still needs.

Converting this localized energy into an independent set in the original
host remains open; a BSG core alone does not control conflicts whose
witnesses leave that core.

The verifier code/verify_magnitude_shell_profile.py checks (F) and (G)
against the exact independence number on all 8,178 nonempty integer hosts
contained in $[1,12]$, for $a\in\{0,1/8,1/4,3/8,1/2\}$. On the 7,584
hosts with at least two occupied shells it also checks that the realized-edge
bounds dominate (E); the largest observed improvement of (F) over (E) at
$a=1/4$ is $41/64$, while the largest improvement of (G) over (F) on the
tested parameter grid is $1/8$. It checks 484,320 layer-parameter vectors
for (H), including every corner; their best value dominates the optimized
common-parameter quadratic, with largest observed gain $55/112$. Another
116,736 vectors check (J), including its corners; its optimized value
dominates (H), with largest observed gain $3$. The pair-local bounds
(M)--(N) and heavy-reflection average are checked on 28,928 shell pairs;
(L) is checked by exact representation counts on 27,404 nonempty shell
pairs. All 79,680 corners of (P) were checked, with no observed improvement
over (K) in this range. The consequences (Q) and (Q-CW) were checked on
all 79,680 shell-subset corners; only four tested subsets have $S_T\ge2k$.
The bounds (R), (U), and (V) were checked on those four dense subsets. The
all-mass bounds (U$_\lambda$-a,b,c) and the restricted Caro--Wei bound on
$T_+=\{i:a_i\ge1\}$ at $\lambda\in\{1/8,1/4\}$ were checked on all
79,680 subset corners using exact rational arithmetic and exact squared
comparisons for the radicals. These finite checks audit
bookkeeping only; they are not proofs of the general inequalities.
The exact product recurrence and low-run doubling steps in (X) were also
checked on all 7,584 tested hosts with at least two occupied shells.
The remaining profile-only
barrier is that coarsening the edge counts to universal palette caps reduces
(F) to (D). Closing the asymptotic problem requires exploiting stronger
additive restrictions on the joint edge pattern or using it in a stronger
independent-set construction.

If the masses are nonincreasing through the occupied shells, then
$\mu_{i+1}=m_{i+1}$ and (C) reduces to
$M(A)\ge\frac18\sum_{i<\ell}m_i/m_{i+1}$. In particular, a run with all
adjacent ratios at least $q\ge1$ has length at most $8k/q$.

As a useful subcase, suppose a maximum-mass shell $A_s$ begins a consecutive
nonempty, nonincreasing run all the way to the top occupied shell $A_\ell$,
and
\[
 \frac{m_i}{m_{i+1}}\ge\frac{k}{\log(2k)}
 \qquad(s\le i<\ell).
\]
Then (C) gives $\ell-s\le8\log(2k)$. The palette recurrence and
$\rho(u)\le u+1\le2u$ for $u\ge1$ give $m_i\le2k m_{i+1}$, while
$m_\ell\le k$. Hence $M(A)=m_s\le k(2k)^{8\log(2k)}$, and the degeneracy
bound yields $|A|\le\exp(O((\log k)^2))$ in this fast-drop tail regime.
The global problem remains open: the moderate-drop profile in
`shell_profile_relaxation_barrier.md` passes (C) while having logarithmic
total mass $\Theta(k)$.

## Large-host reduction to a dense shell chain

There is a second useful consequence of the same shells. Order the vertices
by decreasing shell index, breaking ties arbitrarily. For x in A_i, every
neighbor y later than x in this order has its witness x+y in A_i union
A_(i+1): this follows from the shell endpoints when y is in a lower shell,
and same-shell sums lie in A_(i+1). For each fixed witness
there is at most one such y. Thus the orientation of the conflict graph
induced by this order has outdegree at most m_i + m_(i+1) at x.

Every induced subgraph has a first vertex in this order whose entire
degree is at most max_i(m_i+m_(i+1)). Hence the graph is
max_i(m_i+m_(i+1))-degenerate, and

    |A| ≤ k (2M + 1),   where M = max_i m_i.

In particular M ≥ (|A|/k − 1)/2. If M ≥ 2k, choose an index i attaining
M and continue upward in shell index until the first shell of size below
2k (or the empty shell). The sharper local recurrence

    m_j ≤ k rho(m_(j+1)) ≤ (k/2)(m_(j+1)+3)

holds because the within-shell witness palette is contained in A_(j+1).
Define B_0=2k and B_(t+1)=(k/2)(B_t+3). If the dense run has r shells
of size at least 2k, the shell immediately after it has size below 2k,
so iterating the recurrence backwards gives

    M ≤ B_r,
    |A| ≤ k(2 B_r + 1).

Explicitly, B_r=4+3r when k=2; for k>2,

    B_r = (k/2)^r (2k + 3k/(k-2)) - 3k/(k-2).

In particular B_r ≤ 4 k^(r+1), recovering the coarser estimate
|A| ≤ 9 k^(r+2). The sharper form shows that for large k each dense layer
can grow by at most about k/2 when the recurrence is run backwards.

An O(log k) upper bound on this maximal dense-run length would imply the
desired quasipolynomial host-size bound, but that sufficient condition is
false: Ruzsa's own construction has a superlogarithmic dense run. The exact
obstruction is proved in
[ruzsa_dense_shell_obstruction.md](ruzsa_dense_shell_obstruction.md).
Thus this reduction identifies a hard configuration but does not make its
length alone a viable universal target. Any useful refinement must use
additional information about the layer profile or cross-layer witnesses.

Conversely, if a host violates every bound |A| ≤ exp(C(log k)^2), this
argument forces a consecutive run of omega(log k) shells, each containing
at least 2k elements. Ruzsa's family shows that this condition by itself
does not distinguish counterexamples from known sharp-order examples.

The verifier also checks the degeneracy budget and dense-run inequalities
for all tested hosts.

## Refined recurrence for very large shells

The basic palette-coloring recurrence can be improved when a shell is much
larger than $k^2$. Let

    W_i = {(x,y): x,y in A_i, x != y, x+y in A},
    w_i = |{x+y : (x,y) in W_i}|.

The graph on $A_i$ whose edges are witnessed by these sums has independence
number at most $k$. For $m_i\ge4k^2$, Turan's bound gives at least
$m_i^2/(4k)$ edges. Each fixed witness is a matching, so
$w_i\ge m_i/(2k)$. Also, every triangle $(x,y,z)$ determines its three
witnesses $(x+y,y+z,z+x)$, and conversely these determine the triangle by
$2x=(x+y)+(x+z)-(y+z)$; hence there are at most $w_i^3$ triangles.
The one-block case of the witness-triangle sampling lemma in
[tagged_witness_triangle_bound.md](tagged_witness_triangle_bound.md), based
on [Shearer's triangle-free independence bound](https://doi.org/10.1016/0012-365X(83)90273-X),
gives, for an absolute $c_0>0$,

    k >= c_0 m_i/(w_i+1) *
        log(2 + w_i min(1, sqrt(m_i/(1+w_i^3)))).

If $w_i>m_i$, the claimed lower bound on $w_i$ is immediate after reducing
the absolute constant. Otherwise set $x=m_i/w_i$. The matching count gives
$1\le x\le2k$ and $w_i\ge2k$. Consequently
$w_i\min(1,\sqrt{m_i/(1+w_i^3)})\ge\sqrt{x/2}$, and $w_i+1\le2w_i$.
The display therefore implies
$k\ge c_1x\log(2+\sqrt{x/2})$. If $x\le\sqrt{k}$ then
$x\ll k/\log(2k)$ directly; if $x>\sqrt{k}$, the logarithmic factor is
$\gg\log(2k)$, giving the same conclusion. Thus

    w_i >= c m_i log(2k) / k

for an absolute $c>0$. Since every such witness lies in $A_{i+1}$,

    m_(i+1) \ge c m_i \log(2k) / k       whenever m_i \ge 4k^2.

### Local-independence refinement

The same proof gives a sharper, shell-dependent version. Let
\[
  \kappa_i=\alpha(G_A[A_i]),\qquad
  w_i=| (A_i\mathbin{\hat+}A_i)\cap A_{i+1} |.
\]
If $m_i\ge4k^2$, then $m_i\ge4\kappa_i^2$, and applying the
one-block witness-triangle bound with the *local* cap $\kappa_i$ yields
\[
  w_i\ge c\,m_i\frac{\log(2\kappa_i)}{\kappa_i},
  \qquad
  m_i\le C\frac{\kappa_i}{\log(2\kappa_i)}m_{i+1},       \tag{Y}
\]
for absolute constants $c,C>0$. Indeed, Turan's bound in $A_i$ and the
fact that each witness is a matching give $w_i\ge m_i/(2\kappa_i)$.
If $w_i>m_i$, the first bound in (Y) is immediate after reducing $c$.
Otherwise, with $x=m_i/w_i$, the preceding lower bound on $w_i$ and
$m_i\ge4\kappa_i^2$ imply
$w_i^3\ge m_i^3/(8\kappa_i^3)\ge2\kappa_i m_i\ge m_i$.
The one-block triangle estimate therefore gives
\[
  \kappa_i\ge c' x\log(2+\sqrt{x/2}).
\]
For $x\le\sqrt{\kappa_i}$ use
$\sqrt{\kappa_i}\ll\kappa_i/\log(2\kappa_i)$; for
$x>\sqrt{\kappa_i}$ we have
$\log(2+\sqrt{x/2})\ge\tfrac18\log(2\kappa_i)$ (split at
$\log\kappa_i=4$ and use $\log(2+\kappa_i^{1/4}/\sqrt2)$ above that
threshold). Thus $x\ll\kappa_i/\log(2\kappa_i)$, proving (Y), and
$w_i\le m_{i+1}$ gives its second inequality.

This improves the global-$k$ recurrence when a shell has
$\kappa_i\ll k$. It does not close the profile argument by itself:
separately chosen local independent sets may have many cross-shell
conflicts, and the current cumulative capacity bound pays for them using
the full shell masses rather than the local budgets $\kappa_i$.

Equivalently, for a sufficiently large absolute $C$, with
$\lambda=Ck/\log(2k)\ge2$, every shell satisfies
$m_i\le4k^2+\lambda m_{i+1}$. Iteration gives

    |A| <= 8 k^2 (L+1) lambda^L,
    L = floor(log_2 R).

Thus for each fixed $D>0$ and $R\le k^D$, this improves the lower-order
term in the dynamic-range estimate to

    log |A| <= (D/log 2) (log k)^2
                 - (D/log 2) log k log log(2k) + O_D(log k).

This refinement is still confined to bounded multiplicative dynamic range.
It does not bound the number of dense shells, and so does not evade the
Ruzsa obstruction above.
## What this does not handle

The estimate depends exponentially on the number of occupied magnitude
scales. That count is not universally O(log k): the powers-of-two host
{1,2,4,...,2^(n-1)} has n occupied scales, no conflicts, and k=n. This
does not threaten the target because its size is only linear in k; it shows
that scale count alone needs to be combined with shell masses or
cross-witness information. The path-collision family in
short_generator_path_reduction.md has long generator paths but only
polynomial dynamic range, so it is covered by the present theorem.

The remaining possible use is a core/decomposition dichotomy: either a
large portion of A lies in a window of O(log k) multiplicative scales, or
the many sparse scales can be combined into an independent set. The
second alternative is not proved here; cross-scale conflicts may have
witnesses in higher shells.

The finite verifier code/verify_magnitude_shell_profile.py checks the
shell containments and recurrence for every positive integer host in
{1,...,12}. It also checks (CW) exactly for 7,584 multi-shell hosts at
$p_i=1/c_i$ and over 350,208 rational thinning vectors; the sampled
Caro--Wei value exceeds the all-shell endpoint-deletion bound on 3,330
profiles (largest observed gap $3529/420$). These computations are
consistency checks; the random-sampling proof above establishes (CW) in
general.
