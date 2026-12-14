# A relation-group height bound from a maximum independent set

This note combines the universal Freiman model of the host with the
coordinate-peeling estimate in
[`dense_box_model_reduction.md`](dense_box_model_reduction.md). It gives an
unconditional reduction of the square-root target to coefficient heights in
a basis selected from a maximum independent set. The heights are not yet
bounded sharply enough to settle the problem.

## The relation group

Let $A\subset\mathbb R_{>0}$ be finite and let $k=M(A)$. Write
$F=\mathbb Q^{A}$ with basis $(e_a)_{a\in A}$, and let $R$ be the span of
all vectors
\[
 e_x+e_y-e_z,
 \qquad x,y,z\in A,\quad x\ne y,\quad x+y=z.
\]
Put $V_A=F/R$. Evaluation $e_a\mapsto a$ vanishes on $R$, so it induces a
linear map $\varepsilon:V_A\to\mathbb R$. Distinct host elements have
distinct images in $V_A$: if $[e_a]=[e_b]$, applying $\varepsilon$ gives
$a=b$. Thus $a\mapsto[e_a]$ is an injective model preserving every host
conflict equation.

Choose a maximum independent set $I\subseteq A$, $|I|=k$. It is maximal,
so for every $x\in A\setminus I$ there is $b\in I$ with $x+b\in A$.
Repeatedly replacing $x$ by $x+b$ strictly increases its real value and
therefore eventually reaches an element of $I$. In $V_A$ this gives
\[
 [e_x]=[e_{b_*}]-\sum_{j=1}^{t}[e_{b_j}]
\]
for some $b_*,b_j\in I$. Hence the classes of $I$ span $V_A$, and
\[
 r:=\dim_{\mathbb Q}V_A\le k.
\]

Choose a $\mathbb Q$-basis $b_1,\ldots,b_r$ from $I$. The coordinate
functionals of this basis take rational values on the finite set $A$.
Scale each coordinate by a positive integer, then divide by the gcd of its
integer values, to obtain an injective relation-preserving map
\[
 \phi:A\longrightarrow\mathbb Z^r.
\]
For each coordinate $i$, $\phi_i(b_i)\ne0$, whereas
$\phi_i(b_j)=0$ for $j\ne i$. Therefore, when $r\ge2$, the integer
interval $I_i=[\min_{a\in A}\phi_i(a),\max_{a\in A}\phi_i(a)]$ contains
zero and a nonzero value.

Define the coordinate core depth
\[
 \tau_i=\min\{t\ge0:
 |I_i\cap[-2^{-t}R_i,2^{-t}R_i]|\le1\},\qquad
 R_i=\max_{u\in I_i}|u|.
\]
Because $0\in I_i$, the core at depth $\tau_i$ is exactly $\{0\}$.

## The height bound

For $r\ge2$, successively restrict $A$ to the zero slice of coordinate
$1$, then coordinate $2$, and so on. Each current host is witness-closed:
if its points have coordinate zero, any host witness for their sum also has
coordinate zero. At coordinate $i$, the points outside the central core
lie in $\tau_i$ signed dyadic shells. The shell recurrence proved in
[`dense_box_model_reduction.md`](dense_box_model_reduction.md#peeling-a-coordinate-with-a-singleton-core)
bounds their number by $8k^{\tau_i}$. After all $r$ restrictions, at most
one point remains by injectivity. Consequently
\[
 \boxed{|A|\le1+8\sum_{i=1}^{r}k^{\tau_i}.}
 \tag{H}
\]

For $r=1$, use the one-coordinate peeling alternative directly. Its
central core is empty or a nonzero singleton, because every $a\in A$ has
positive coordinate relative to the positive basis element. Thus
\[
 |A|\le13k^{\tau_1+1}.
\]

Since $r\le k$, a uniform bound $\tau_i=O(\log k)$ in this
maximum-independent-set basis would imply
\[
 |A|\le\exp(O((\log k)^2)),
\]
the desired square-root order. More generally, (H) shows that it suffices
to find such a basis with $\sum_i k^{\tau_i}\le\exp(O((\log k)^2))$.

## What remains

The relation-group construction is canonical for the finite list of
conflicts and avoids assuming that the original subgroup $\langle A\rangle$
has small rank. The unresolved step is a height theorem: a maximum
independent set generates the relation group, but its basis coordinates
could in principle be very large. The long-path counterexample in
[`short_generator_path_reduction.md`](short_generator_path_reduction.md)
shows that path length alone is the wrong height measure; this reduction
counts coordinate magnitude after all path collisions have been identified.
No bound on $\sum_i k^{\tau_i}$ strong enough for (H) is currently proved.

The exact small-host audit is
[`../code/verify_freiman_relation_height_bound.py`](../code/verify_freiman_relation_height_bound.py).
It enumerates every nonempty $A\subseteq[1,8]$, checks that every maximum
independent set spans the relation quotient, constructs the integer-coordinate
model for one maximum independent set per host, and verifies injectivity,
relation preservation, core shapes, and the resulting numerical peeling bound.
The run checks 255 hosts and 388 maximum independent sets; the largest
quotient rank observed is 5 and the largest coordinate-core depth is 3.
These checks validate the finite implementation only; the height bound
needed for (T) remains an analytic problem.
