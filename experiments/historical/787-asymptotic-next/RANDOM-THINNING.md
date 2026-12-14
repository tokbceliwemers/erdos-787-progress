# Random thinning: an achievable length and a stopping mechanism

14 December 2026 · Companion to MIDPOINT-RESEARCH-NOTE.md §5 · Draft for audit only.
These are statements about a test family, **not** a new general estimate on Erdős #787.

Write $a(X,Y)$ for the maximum size of $U\subseteq X$ such that no midpoint of two distinct points of $U$ belongs to $Y$. We seek sequences starting at size $N$, decreasing by at least a factor of two at each step and with $a_i=a(F_i,F_{i+1})\le C(\log(2N))^3$. The letter $C$ denotes an absolute constant independent of $N$.

The distinction between an initial segment and a **completed** chain is essential. An initial segment pays for its transitions only. A completed chain must continue to the empty set and so also pays for the entire last nonempty layer.

## A. A necessary length for a completed chain

Let $n_i=|F_i|$ and let $A$ be a common upper bound on the $a_i$. A fixed midpoint and one endpoint uniquely determine the other endpoint, so maximum degree is at most $n_{i+1}$. Greedy selection implies $n_i\le A(1+n_{i+1})$. Thus
\[
 L\ge \frac{\log(1+N)}{\log(1+A)}
\]
if $F_L=\varnothing$. When $A=C(\log(2N))^3$ this is $\Omega(\log N/\log\log N)$. A few successful contractions cannot give the construction. Conversely, geometric halving forces $L\le 1+\log_2 N$.

## B. An initial segment of order log log N is possible

For large $N$ put $\lambda=\log(2N)$, $p_i=3^{-i}$,
$h=\lfloor\log(\lambda)/(2\log 3)\rfloor$ and $B=\lceil10\lambda^2\rceil$.
Let $I_i=[1+iB,N-iB]\cap\mathbb Z$ and choose $F_i$ by including each integer of $I_i$ independently with probability $p_i$, independently across layers, $0\le i\le h$. Thus $F_0=[N]$ and $p_i\ge\lambda^{-1/2}$. With probability tending to one all the following hold simultaneously:

1. $0.9Np_i\le n_i\le 1.1Np_i$ throughout, since $hB=o(N)$ and the binomial counts concentrate. In particular $n_i/4<n_{i+1}<n_i/2$.
2. Every point of $I_{i+1}$, and thus of $F_{i+1}$, is an actual distinct-pair midpoint of $F_i$. Indeed each $z\in I_{i+1}$ has $B$ disjoint pairs $z-r,z+r$ in $I_i$ for $1\le r\le B$. The failure probability is at most $\exp(-Bp_i^2)\le(2N)^{-10}$ per label, so take a union bound.
3. $a_i=O(\lambda^3)$ for all $i<h$, by the following argument.

**Subset sampling.** From any integer set of size $s\ge4t^2$ one can extract $t\ge4$ points with at least $t^2/4$ different distinct-pair sums. For a fixed sum its representations by unordered distinct pairs form a matching. The total number of collisions between different such pairs is at most
\[
 \sum_z\binom{m_z}{2}\le (s/4)\binom{s}{2}\le s^3/8
\]
where $m_z$ counts the representations of $z$. Each collision uses four points. A uniform $t$-subset contains a specified collision with probability at most $(t/s)^4$. The expected number is at most $t^2/32$. For a choice at or below that expectation, subtract collisions from $\binom t2$ to get the claimed lower bound on distinct sums.

**Independence bound.** Set $t_i=\lceil12\lambda/p_{i+1}\rceil$. Remove the outer $2B$ possible source points of $I_i\setminus I_{i+1}$ and split the rest by parity. Any independent set bigger than $2B+8t_i^2$ would give, inside one parity, $t_i$ points with at least $t_i^2/4$ distinct integer midpoints, all in $I_{i+1}$. The probability that even one such tuple avoids $F_{i+1}$ is at most
\[
 N^{t_i}\exp(-p_{i+1}t_i^2/4)\le (2N)^{-2t_i}.
\]
This is unconditional: the union bound runs over candidates in the deterministic interval, not a source chosen after seeing its successor. Sum over $i<h$. Since $t_i=O(\lambda^{3/2})$, this proves item 3.

The last layer is still large, of order $N/\sqrt{\log N}$. Sending it directly to the empty set violates the desired budget.

## C. Why independent thinning in the same interval cannot finish

For the same random model continued to $r=\lceil 4\log(\lambda)/\log3\rceil$, write $p=p_r$, so $1/(3\lambda^4)\le p\le1/\lambda^4$. With probability tending to one $n_r\ge0.9Np$ and **every** midpoint label, including half-integers, has at most $Np^2$ representations by unordered distinct pairs in $F_r$. For a fixed label its pairs are disjoint and their retained count is stochastically dominated by a binomial with $\lfloor N/2\rfloor$ trials and success probability $p^2$. A Chernoff upper tail bound and a union bound over fewer than $2N$ labels suffice, since $Np^2\gg\log N$. Only the marginal law of $F_r$ is needed.

For any next target set $Y$ of size at most $n_r/2$, even selected adversarially after seeing $F_r$, the average degree in $G(F_r,Y)$ is at most $Np^2$. Therefore
\[
 a(F_r,Y)\ge n_r/(1+Np^2)\gg 1/p\ge\lambda^4.
\]
This violates the cap $C\lambda^3$ for every fixed $C$ and all sufficiently large $N$. This is a high-probability obstruction for independent thinning, not a statement that every subset of this density fails.

## D. What to attack

Can deliberately correlated layers beat this $\log\log N$ time scale? A sharp benchmark is an unbounded family with $h/\log\log N\to\infty$ and $n_i/4\le n_{i+1}\le n_i/2$, $a_i\le C\log^3(2N)$ at every transition. A positive answer is not yet a completed construction; a negative one rules out only this mechanism.

For any such step with $n_i\ge2A$, at least $n_i/(4A)$ different actual labels must each represent at least $n_i/(4A)$ unordered pairs, by the counting argument in the other note. In contrast, uniform thinning destroys these multiplicities. Test whether retaining that many highly represented labels forces structure that cannot be reused at the next step. Focus on overlapping representations of *the same actual values* over multiple layers. Bounds on the sizes of layers alone cannot answer this.

A family with a verified cheap **complete** chain would give an upper bound $O(\log^4 m)$ along a subsequence of host sizes $m$. No such family is proved here.
