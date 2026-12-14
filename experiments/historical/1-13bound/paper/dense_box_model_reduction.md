# Sum-avoiding bounds from dense integer-box models

There is a route to a quasipolynomial size bound which does not go
through $k$-configurations. A finite host $A$ with $M(A)=k$ cannot be
large if it has an injective model in an integer box that preserves
the existing sum witnesses and has density at least $k^{-O(1)}$ in
the box. The estimate is independent of the dimension. It also gives
a quantitative requirement on the witnesses that can be left out of
a model for just part of $A$.

## 1. A shell bound for a model with missing witnesses

Fix $k\ge2$ and let $A$ be a finite set in an abelian group with
$M(A)\le k$. Let $S\subseteq A$ have size $n_S\ge2$ and write
\[
 b=|(S\mathbin{\hat+}S)\cap(A\setminus S)|.
\]
Suppose $\phi:S\to\mathbb Z^d$ is injective and satisfies
$\phi(x)+\phi(y)=\phi(z)$ whenever $x,y,z\in S$, $x\ne y$ and $x+y=z$.
No converse is required. Suppose $\phi(S)$ lies in the integer box
$Q=I_1\times\cdots\times I_d$, where the $I_i$ are finite intervals
of integers, and put $\alpha=n_S/|Q|$. After discarding fixed
coordinates, the following bound holds with $d$ replaced by
the number of nonfixed coordinates if that number is positive:
\[
 n_S\le 16\max(1,d)(b+1) k^{\lceil\log(2/\alpha)/\log(4/3)\rceil}.
 \tag{1}
\]
The box need not be centred at the origin.

**Cones and shells.** It is enough to treat boxes with no fixed
coordinates. If a coordinate is fixed at a nonzero value, no sum of
two vertices of $S$ can be witnessed in $S$ (by preservation), so
the conflict graph on $S$ has degree at most $b$ and $n_S\le k(b+1)$.
Fixed zero coordinates can simply be dropped.

Let $R_i=\max_{x\in I_i}|x|$ and
$\|x\|_Q=\max_i |x_i|/R_i$. For every nonzero vector, mark the
smallest maximizing coordinate, together with its sign. There are
$2d$ marks. Within one mark the norm is additive: the distinguished
coordinate has common sign and attains the maximum for the sum,
and each earlier coordinate was strictly smaller in both summands.
Thus the sum stays in the same mark. For $j\ge0$ take shell $j$ to
mean $2^{-j-1}<\|x\|_Q\le2^{-j}$. Two points of shell $j$ with
the same mark have sum in shell $j-1$ with that mark. For $j=0$
their sum is outside the box.

Let $m_{j,c}$ count the model vertices of mark $c$ in shell $j$,
with $m_{-1,c}=0$. Fix a vertex $x\in S$ in this shell and mark.
Any conflict of $x$ with another vertex there is witnessed either
by a model vertex of shell $j-1$ of mark $c$, or by one of the $b$
outside witnesses. In either case a fixed witness $z$ accounts for
at most one neighbor $y$, because $x+y=z$ determines $y$. The
shell-and-mark conflict graph therefore has maximum degree at most
$m_{j-1,c}+b$. Greedy coloring and $M(A)\le k$ imply
\[
 m_{j,c}\le k(m_{j-1,c}+b+1)\le2(b+1)k^{j+1}.
\]
Summing over the $2d$ marks and $0\le j<J$ gives
\[
 |\{s\in S:\|\phi(s)\|_Q>2^{-J}\}|\le8d(b+1)k^J. \tag{2}
\]
This uses the geometry only for witnesses inside the model;
outside witnesses are accounted for by $b$.

**Shrink the core and count its capacity.** For a coordinate
interval $I$ of radius $R$, reflect it if necessary to make its
upper endpoint $R$. Its intersection with
$[-2^{-s}R,2^{-s}R]$ either is empty or has integer upper endpoint
$t=\lfloor2^{-s}R\rfloor$. If $t\ge1$, the next intersection
contains at most a $3/4$ fraction of its integer points. To see
this, write the current interval as $[a,t]\cap\mathbb Z$ and put
$u=\lfloor t/2\rfloor$. The fraction retained in $[-u,u]$ is
maximized at $a=-u$, where it is $(2u+1)/(t+u+1)\le3/4$.

Let $J=\lceil\log(2/\alpha)/\log(4/3)\rceil$. If some coordinate
has integer radius at least $1$ up to and including the $(J-1)$st
step, that one coordinate bounds the volume of the entire core
of radius $2^{-J}$ by $(3/4)^J|Q|\le n_S/2$. Otherwise the core
contains at most the origin and hence also at most $n_S/2$ points.
Together with (2) this proves (1). More generally the exact core
cardinality, or the product of shrink factors over all coordinates,
can be used to choose a smaller $J$.

### A multiaxis refinement

The last sentence can be made quantitative. Assume no coordinate is fixed
at a nonzero value, and discard coordinates fixed at zero. For each remaining
interval $I_i$, put
\[
 R_i=\max_{x\in I_i}|x|,\qquad
 \tau_i=\min\{s\ge0:
   |I_i\cap[-2^{-s}R_i,2^{-s}R_i]|\le1\}.
\]
Since the remaining intervals are nonfixed, $\tau_i\ge1$.
For an integer $J\ge0$, let
\[
 Q_J=\prod_{i=1}^d\bigl(I_i\cap[-2^{-J}R_i,2^{-J}R_i]\bigr).
\]
Then
\[
|Q_J|\le |Q|\left(\frac34\right)^{\sum_i\min(J,\tau_i)}.
\tag{1a}
\]
Indeed, in one coordinate each step from radius $2^{-s}R_i$ to
$2^{-(s+1)}R_i$ reduces the number of interval points by a factor at
most $3/4$ whenever the current intersection has at least two points;
this holds for $0\le s<\tau_i$. At depth $\tau_i$ at most one point
remains, so the same bound with exponent $\min(J,\tau_i)$ holds at every
depth $J$. Multiplying the coordinate bounds proves (1a).

Let $h$ be the least integer with
\[
 2|Q|3^h\le n_S4^h,
\]
equivalently $(3/4)^h\le n_S/(2|Q|)$. Define
\[
 J_* = \min\left\{J\in\{1,\ldots,\max_i \tau_i\}:
                    \sum_i\min(J,\tau_i)\ge h\right\},
\]
if this set is nonempty, and otherwise set $J_* = \max_i\tau_i$.
For $n_S\ge2$, $|Q_{J_*}|\le n_S/2$: this follows from (1a) in the
first case, and in the second case every coordinate factor has at most one
point, so $|Q_{J_*}|\le1\le n_S/2$.
The same shell recurrence and $2d$ signed coordinate marks used above
therefore give the sharper estimate
\[
 n_S\le16d(b+1)k^{J_*}.
\tag{1b}
\]
This replaces the single-axis depth $h$ by the inverse of the cumulative
coordinate-core profile. In particular, if every $\tau_i\ge\lceil h/d\rceil$,
then
\[
 n_S\le16d(b+1)k^{\lceil h/d\rceil}.
\tag{1c}
\]
Thus a model with $d$ simultaneously long coordinate cores can reduce the
exponent of $k$ by a factor of $d$. For example, if $d=O(\log k)$, the box
density satisfies $\log(|Q|/n_S)=O(d\log k)$, and all $\tau_i\gg\log k$,
then (1c) gives $\log n_S=O((\log k)^2+\log(b+1))$. The balanced-core
hypothesis matters: a highly unbalanced coordinate-core profile can make
the cumulative contraction much smaller than $dJ$, and (1b), rather than a
blanket dimension factor, is the valid statement. An exact finite audit is in
[`../code/verify_multiaxis_dense_box_bound.py`](../code/verify_multiaxis_dense_box_bound.py).

### Peeling a coordinate with a singleton core

Suppose a full-host model ($S=A$, so $b=0$) has a coordinate with
$\tau_i=t$, and write
\[
 C_i=I_i\cap[-R_i/2^t,R_i/2^t],\qquad
 H_{j,+}=\{x\in A:R_i/2^{j+1}<\phi_i(x)\le R_i/2^j\},
\]
with $H_{j,-}$ defined by the corresponding negative interval, for
$0\le j<t$. The shell $H_{0,+}$ is independent because the sum of two
coordinate values in it exceeds $R_i$; likewise for $H_{0,-}$. For $j\ge1$,
the sum of two values in $H_{j,+}$ lies in the preceding positive shell
$H_{j-1,+}$, and the negative case is symmetric. A fixed witness determines
at most one neighbor of a fixed vertex. Therefore, if
$m_{j,\pm}=|H_{j,\pm}|$ and $m_{-1,\pm}=0$,
\[
 m_{0,\pm}\le k,\qquad
 m_{j,\pm}\le k(m_{j-1,\pm}+1),\qquad
 |A\setminus A_{C_i}|\le8k^t,
\tag{1d}
\]
where $A_{C_i}=\{x\in A:\phi_i(x)\in C_i\}$. The final estimate follows
by iterating the recurrence and summing the two signs and $t$ shells.

If $C_i$ is empty, (1d) bounds $|A|$ directly. If $C_i=\{c\}$ with
$c\ne0$, every conflict inside the central slice $A_c$ has witness
coordinate $2c\notin C_i$, so its witness lies in the outer set. Its
conflict graph consequently has maximum degree at most $8k^t$, giving
\[
 |A|\le 8k^t+k(8k^t+1)\le13k^{t+1}.
\tag{1e}
\]
If instead $C_i=\{0\}$, then $R_i<2^t$ and $|I_i|<2^{t+1}$. The central
slice is witness-closed, since a sum with $i$th coordinate zero has any
host witness in that same slice. Deleting the fixed zero coordinate leaves
an injective relation-preserving model of this slice in dimension $d-1$,
with $M(A_{C_i})\le k$; the discarded outer set costs at most $8k^t$.
Thus a coordinate with a small core depth either gives a direct
$k^{O(t)}$ host bound or reduces to a lower-dimensional witness-closed
host with an explicit additive loss. The interval arithmetic behind the
singleton-core cases and shell routing is included in the exact audit cited
above. This reduction does not handle a residual host whose coordinate-core
depths are all large but highly unbalanced.

In particular, if every coordinate has $\tau_i\le L$, iterating the
alternative over the coordinates gives
\[
 |A|\le 1+8d k^L+13k^{L+1}.
\tag{1f}
\]
At each zero-centered singleton core, at most $8k^L$ vertices are removed
and that coordinate is dropped; an empty or nonzero core stops with the
direct bound (1e). Thus if the full-host model has $d\le k^{O(1)}$ and
$L=O(\log k)$, it already satisfies $|A|\le\exp(O((\log k)^2))$,
without any density assumption. Combined with (1b), this covers both
uniformly shallow coordinate profiles and balanced long profiles. The
remaining geometric obstruction is a strongly unbalanced profile with at
least one coordinate depth much larger than $\log k$.

## 2. Consequences for compact additive models

If $S=A$ so that $b=0$, then (1) implies the dimension-free bound
\[
 \log |A|\ll\log(2k)\log(2/\alpha). \tag{3}
\]
Indeed, since all remaining coordinates are nonfixed,
$d\le\log_2|Q|=\log_2(n_S/\alpha)$. If $\log(1/\alpha)\ge\log|A|$,
(3) is immediate; otherwise $\log(16d)=O(\log\log(2|A|))$ and can
be absorbed for large $|A|$. In particular, a global box model of
density $k^{-C}$ implies $|A|\le\exp(O_C((\log k)^2))$.

For a concrete sufficient hypothesis, let $A\subseteq c+P$, with
$P=\{\sum_i x_i a_i : |x_i|\le L_i\}$ an integer-coordinate
progression proper on the enlarged box $|x_i|\le6L_i$.
If $A$ has no conflict then $M(A)=|A|$. Otherwise any one conflict
expresses $c=\sum_i c_i a_i$ with $|c_i|\le3L_i$, by writing the
three vertices in $c+P$. Model each vertex with coordinate vector
$(c_i+x_i)_i$. All other conflicts are preserved because their
coordinate discrepancy is in the box $|x_i|\le6L_i$ and evaluates
to zero, forcing it to vanish by properness. The model is injective
and has density $|A|/|P|$ in its **translated** coordinate box.
Thus $|P|\le K|A|$ gives $\log|A|\ll\log(2k)\log(2K)$, without
paying an exponential-in-dimension recentering cost.

For a partial model (1) gives a necessary lower bound on $b+1$:
for an absolute $C$ it is at least
$n_S/(C\log(2|Q|)\exp(C\log(2k)\log(2/\alpha)))$. Counting only
the missing *vertices* is enough; a witness contributes a matching,
not an arbitrary set of missing edges. Hence for a box model of a
large part of the host, preserving internal sums alone does not
prove the desired inequality unless sufficiently few external
witnesses remain, or their placement gives a better shell bound.

## 3. An unconditional doubling tradeoff

A weaker estimate follows in the original order without a box model.
For a finite real host $A$ of doubling $K=|A+A|/|A|$,
\[
 \log|A|\ll K\log(2M(A)). \tag{4}
\]
Here is the proof for a positive host of size $n\ge3$ and $k=M(A)\ge2$.
Let $r$ be its $\lceil n/2\rceil$-th smallest element and
$B=A\cap(0,r]$. Partition $A\setminus B$ into the dyadic intervals
$(2^j r,2^{j+1}r]$ for $j\ge0$. Let $l$ be the number of occupied
intervals. Choose one vertex per occupied interval of the more
frequent index parity. The chosen vertices' translates of $B$
are disjoint: indices differ by at least $2$, which leaves a gap
between the vertices exceeding $r$. These translates are contained
in $A+A$, so $(l/2)|B|\le Kn$ and $l\le4K$.

Inside any one of these intervals, conflict witnesses lie in the
next interval. The same degree bound as in §1 gives size at most
$k$ times one plus the next size. Count occupied intervals from
the top down; the interval in position $j$ has size at most
$2k^j$, whether or not there is a gap to the next nonempty one.
Thus $n/3\le n-|B|\le4k^l$ and $n\le12 k^{4K}$. For unrestricted
real hosts pass to a largest sign part and negate if necessary.
It is sum-witness closed, has doubling at most a constant times
the original $K$, and has at least $(n-1)/2$ vertices. This gives
(4); if $k=1$, each sign part has at most one vertex.

## 4. A dense progression core can control external witnesses by packing

Instead of requiring the external witnesses to be few, one can
sometimes use the fact that they all belong to $A$ to bound the
size of $A+S$. Suppose $S\subseteq A\cap(c+P)$, where
\[
 P=\Phi(Q_0),\qquad Q_0=\{x\in\mathbb Z^d:|x_j|\le L_j\},
\]
and $\Phi$ is additive. Put $s=|S|$, $V=|Q_0|$, $\alpha=s/V$ and
$K_S=|A+S|/s$. Let $t\ge1$ and $Q=2^t$. If $\Phi$ is injective
on the coordinate box $|x_j|\le(Q+1)L_j$, some coordinate length
$2L_j+1$ is at least $Q$, and $s\ge4(2k)^t$, then
\[
 K_S\ge \alpha 2^t/12. \tag{5}
\]
This models the core only, not the whole of $A$.

Cut the long coordinate interval of $Q_0$ into consecutive strips,
each of width $w=\lceil (2L_j+1)/Q\rceil$ in number of lattice
points, with a possibly shorter last strip. There are at most $Q$
strips, each with at most $2V/Q$ lattice points. Call a strip rich
if it contains preimages of more than $2k^t$ vertices of $S$;
the preimages are unique. The poor strips cover at most $2Qk^t\le
s/2$ of $S$, so there are at least $\alpha Q/4$ rich strips.

For each rich strip let $C$ be its real coordinate box (the closed
intervals between its extreme integer coordinates). Let $A_h$ be
the vertices of $A$ in $2^h c+\Phi(2^h C\cap\mathbb Z^d)$, and put
$m_h=|A_h|$. By convexity, a conflict between two vertices of $A_h$
has its witness in $A_{h+1}$. For a fixed vertex of $A_h$ each
witness determines at most one neighbor in $A_h$. Thus
$m_h\le k(m_{h+1}+1)$.
If $m_t=0$, iterating gives $m_0\le k+k^2+\cdots+k^t\le2k^t$,
contradicting richness. Choose one witness $z_C$ in the $t$th doubled
box for each rich strip.

Keep the most frequent of the three strip-index residues modulo
three. The retained witnesses have preimages in their doubled
strips that differ by more than $2L_j$ along the chosen axis.
The translates $z_C+S$ are disjoint: an equality between two of
their elements would imply equality of two coordinate vectors in
the enlarged box $|x_i|\le(Q+1)L_i$, where injectivity holds, but
the indicated coordinate differs. Thus $A+S$ contains at least
$\alpha Q/12$ disjoint translates of $S$, proving (5).

For an arithmetic progression of nonzero step in the reals,
injectivity is automatic at every scale. Taking
$t=\lceil\log_2(24K_S/\alpha)\rceil$ gives
\[
 \log |S|\ll\log(2k)\log(2K_S/\alpha). \tag{6}
\]
If the progression length is smaller than $2^t$, this is immediate;
otherwise (5) forces $s<4(2k)^t$. A progression of even length can
be padded by one coordinate point to use a symmetric interval.
In particular a host of doubling $k^{O(1)}$ with a core of size
at least $|A|/k^{O(1)}$ and density $k^{-O(1)}$ in an arithmetic
progression has $\log|A|=O((\log k)^2)$, even if it has many
witnesses outside the core. For a $d$-dimensional core that remains
proper in the enlarged box for this $t$, the bound is instead
$\log |S|\ll(\log(2k)+d)\log(2K_S/\alpha)$: if there is no
long coordinate, then $V<(2^t)^d$.

## 5. The remaining modeling issue

The strong consequence (3) needs a global model or a model of a
large part with the external witnesses controlled as in (1).
The alternative packing argument (5) requires a dense core whose
coordinate map is injective out to the indicated dilation scale.
Even a quasipolynomial [Freiman–Ruzsa cover](https://arxiv.org/html/2512.11217v2)
by translates of one convex progression does not directly provide
that: a sum of two points in one translate can be witnessed in a
different translate, and rectifying just the first translate can
erase these conflicts. Likewise, a Freiman model in a cyclic
group has modular wraparound and is not the integer-box model
used here. A way to keep these witnesses while making a compact
torsion-free model would bypass the $k$-configuration limitation.
No such general modeling statement is established by these bounds.
