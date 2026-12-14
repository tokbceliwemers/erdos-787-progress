# One-carry quotient slices and the single-cut obstruction

This note records one exact offset improvement to the quotient bound and a
counterexample to using that bound on a progression core alone. It does
not produce a multiscale asymptotic bound.

## 1. Half-window offset lemma

Let $A\subset\mathbb Z_{>0}$ be finite, $k=\max(2,M(A))$, and let
$h=2^t$ with $t\ge1$. For an integer offset $\tau$ modulo $h$, retain
the lower half of each shifted period:
\[
 A^\tau=\{x\in A: (x-\tau)\bmod h\in[0,h/2)\}.
\]
For $a,b\in\mathbb Z$, define vertex and witness bins
\[
 X_a^\tau=A\cap[\tau+ah,\tau+ah+h/2),\qquad
 Y_b^\tau=A\cap[2\tau+bh,2\tau+(b+1)h),
\]
and write $t_a=|X_a^\tau|$, $w_b=|Y_b^\tau|$. Let
$Q_v=\{a:t_a>0\}$ and $Q_w=\{b:w_b>0\}$. Form a graph on the
*different* labels in $Q_v$, putting an edge between $a\ne b$ exactly
when $a+b\in Q_w$.

For every independent label set $I\subseteq Q_v$,
\[
 k\ \ge\ \sum_{a\in I}\frac{t_a}{1+w_{2a}}. \tag{1}
\]
Moreover, some $\tau\in\{0,\ldots,h-1\}$ has $|A^\tau|\ge |A|/2$.

**Proof.** For each fixed $x\in A$, exactly $h/2$ offsets $\tau$ modulo
$h$ satisfy $(x-\tau)\bmod h<h/2$. Averaging proves the last
assertion. If $x\in X_a^\tau$ and $y\in X_b^\tau$, write
$x=\tau+ah+r_x$, $y=\tau+bh+r_y$ with
$0\le r_x,r_y<h/2$. Then
\[
 x+y=2\tau+(a+b)h+(r_x+r_y),\qquad 0\le r_x+r_y<h.
\]
Thus every ambient witness for a cross-fiber pair has the *single*
quotient label $a+b$, not either of two adjacent labels. If $I$ is
independent, no cross-fiber pair from its fibers conflicts. Within
$X_a^\tau$, every witness lies in $Y_{2a}^\tau$; for a fixed vertex
$x$, each such witness determines at most one neighbor $y=z-x$.
The internal conflict degree is therefore at most $w_{2a}$, so greedy
selection leaves at least $t_a/(1+w_{2a})$ vertices in that fiber.
The selected fiber subsets combine to an independent set in $A$,
proving (1). The bins may have negative indices for small $\tau$;
this causes no change to the argument. $\square$

This is an exact one-carry refinement of the two-offset quotient
bookkeeping, at the cost of restricting to half of the residues and
allowing the witness bins to be shifted by $2\tau$. It keeps witnesses
outside the chosen half-window.

## 2. Why the core inequality alone can be vacuous

For an integer $L\ge2$ and $C>L$, put
\[
 S=[C,C+L-1],\qquad
 D=[2C,2C+2L-2],\qquad A=S\cup D.
\]
The sets are disjoint. Every distinct pair of elements of $S$ has its
sum in $D$, so the quotient graph on the singleton fibers of $S$ at
$h=1$ is complete: its largest independent label set has size one.
The displayed weighted quotient bound restricted to this core returns
at most $1/2$: $s_a=1$ and $s_{2a}=1$ for every $a\in S$.

In contrast, $D$ itself is sum-avoiding in the full host. Indeed,
$\min(D+D)=4C>\max A=2C+2L-2$, so
\[
 M(A)\ge |D|=2L-1,\qquad |A|=3L-1.
\]
Thus the core-only single-cut information can be constant even when
the full host has $M(A)\asymp |A|$. This is not a counterexample to a
multiscale argument: the missing independent set is in the witness
block $D$. It shows that a successful iteration must promote witness
bins to vertex bins and account for their independence budget, rather
than repeatedly applying (1) only to the original core.

## 3. Round conclusion

The half-window lemma removes the adjacent-sum ambiguity rigorously,
but no quantitative combination of its bounds across scales is proved
here. The remaining obstacle is compatibility: witness bins at one
scale must become vertices at the next while preserving enough
independent choices across all levels. The example above isolates why
a core-only weighted quotient estimate cannot supply that step by
itself.
