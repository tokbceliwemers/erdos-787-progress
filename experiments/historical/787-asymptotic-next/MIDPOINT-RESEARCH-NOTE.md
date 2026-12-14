# Midpoint chains: a bound on one loss, and where the problem survives

Research note for skaya / 14 December 2026. **Draft mathematical argument for independent checking.**
Not Lean-checked, not a priority claim, not a new unrestricted bound on g(n).
The submitted proof and email attachments are unchanged. All logarithms below are natural except those marked with base 2.

## 1. Which question to try

The [public formulation](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/787.lean) asks for the growth of the largest universally guaranteed size. The formal target asks for matching estimates up to constants. The intermediate target
\[
 |A|\le \exp(C\log^2(2k))\qquad\text{for every host with }M(A)\le k
\]
would give a lower bound of the form $\exp(c\sqrt{\log n})$. With the upper construction of [Ruzsa](https://doi.org/10.1007/s11139-005-0826-4), this would determine the order of **log g**, not in itself the order of **g** up to constant factors. The scale is a hypothesis to test, not a predetermined answer.

For finite $X,Y\subset\mathbb R$ define $G(X,Y)$ on $X$ by joining distinct $x,x'$ if $(x+x')/2\in Y$. Write $a(X,Y)=\alpha(G(X,Y))$. A chain consists of nonempty $F_0,\ldots,F_{L-1}$ followed by $F_L=\varnothing$. For the application each $F_{i+1}$ is a selected subset of the distinct-pair midpoints of $F_i$. Define
\[
 n_i=|F_i|,\quad a_i=a(F_i,F_{i+1}),\quad K=\sum_{0\le i<L}a_i.
\]
The terminal cost $a_{L-1}=n_{L-1}$ is compulsory. Results in §§2–5 even allow extra, inactive targets.

**Why this model matters.** In the existing project, see paper/luna_magnitude_profile.md and paper/luna_modular_midpoint_comparison_2026-12-05.md (relative to erdos-787-progress). Their reduction starts with a positive integer host with $M(A)\le k$. It uses a largest dyadic magnitude bin and successive actual witnesses, normalized by the powers of two. It gives $|F_0|\ge |A|/k^3$ and $K\le k^4$ for $k\ge2$. Recheck those project lemmas before using the reduction as a formal theorem. An arbitrary real host first reduces via one strict sign and a finite sum-preserving rational projection. Thus $\log(2|F_0|)\ll\log^2(2K)$ would suffice for the intermediate target.

In the other direction no unproved transfer is needed: realize any chain by the vector set of points $(2^i,2^i x)$ with $x\in F_i$. The first coordinate excludes cross-layer sums and orders the witness level correctly. Hence the independence number equals $K$, not the maximum of the $a_i$. A generic real linear functional is injective on this finite set and preserves and reflects its pair-sum equations (avoid finitely many forbidden kernels). This gives a real host of size $\sum_i n_i$.

## 2. Local claim: fixed independence forces almost complete retention

Let $n=|X|>0$, $m=|Y|$, $a=a(X,Y)$, $D=X\setminus Y$, $d=|D|$.
The following estimate is the proposed draft lemma. For $d>0$,
\[
 \log(2d)\ \le\ C(a+1)^{68}\big[\log(2a(1+m/d))\big]^{16}. \tag{1}
\]
Here $C$ is absolute. In particular when $m\le 2n$,
\[
 d/n\le 6a\exp\left(-c\,\frac{(\log(2n))^{1/16}}{(a+1)^{17/4}}\right). \tag{2}
\]
Indeed set $\delta=d/n$. Then $1+m/d\le3/\delta$ and $\log(2n)=\log(2d)+\log(1/\delta)$; absorb the latter term in the RHS with a larger constant. For $d=0$ the conclusion is immediate.

For any fixed $a$ this gives $m\ge(1-o(1))n$, since $m\ge n-d$ and $m>2n$ needs no proof. In particular it addresses the question left open by paper/luna_constant_local_contraction.md for $a\le3$. It does **not** require a progression, bounded mesh, complete midpoint closure, or a hypothesis on how many potential witnesses were omitted.

### Argument for (1)

The key is to look at **departing points** $D$, not at all missing midpoint values. They belong to $X$ but not $Y$. Any $a+1$ distinct elements of $D$ with every pairwise midpoint in $D$ would be an independent set in $G(X,Y)$. This includes midpoints equal to other selected points. No condition on doubles is added. One may replace $X\cup Y$ by an integer model at the outset: choose a rational-valued linear functional on its finite-dimensional rational span, avoiding kernels for nonzero differences and nonzero $x+x'-2y$, and clear denominators. This preserves membership, all required equalities and their negations.

If $d<2a$, increase $C$ and (1) is immediate. Otherwise the induced graph on $D$ has average degree at least $d/a-1\ge \rho d$, where $\rho=1/(2a)$, by Turán. All its edge sums are in $P=\{2y:y\in Y\}$ of size $m$.

**Small difference set inside $D$.** Call an ordered pair in $D^2$ bad if it has fewer than $\beta d$ common neighbors in $D$, where $\beta=\rho^2/128$. Pick a uniformly random vertex in $D$ and take its neighborhood $S$ in $D$. Write $s=|S|$ and let $b$ count ordered bad pairs in $S^2$, including diagonal pairs under the same test. Then
\[
 \mathbb E s^2\ge\rho^2d^2,\qquad \mathbb E b\le\beta d^2.
\]
Choose $S$ with $s^2-64b\ge\rho^2d^2/2$. Delete from $S$ every vertex having more than $s/4$ bad partners in $S$. The surviving $R$ satisfies $r=|R|\ge15s/16\ge\rho d/2$. Any two points in $R$ have at least $s/2$ common good partners in the original $S$.

Let $\Delta$ be the set of differences of good ordered pairs in $S^2$. For one representative $(u,v)$ per difference, each common neighbor $z$ gives a distinct ordered representation $(u+z)-(v+z)$ in $P-P$. Pairs representing different differences do not overlap. Hence $|\Delta|\le m^2/(\beta d)$. For every $x-x'\in R-R$, fixing a representative, each common good partner $w$ gives a distinct ordered representation $(x-w)+(w-x')$ by two elements of $\Delta$. Thus
\[
 |R-R|\,s/2\le|\Delta|^2,\qquad
 B:=|R-R|/r\le 2^{23}a^6(m/d)^4. \tag{3}
\]
This last constant follows from $sr\ge\rho^2d^2/4$ and $\beta=\rho^2/128$.

**From differences to a model.** Here $2R$ denotes $R+R$, not the dilation $2\cdot R$. We need $|2R-2R|\le B^4 r$. For completeness choose a nonempty $U\subseteq -R$ minimizing $\gamma=|U+R|/|U|\le B$. For any finite $V$, add translates $U+v$ one at a time. If $U_0\subseteq U$ consists of those points whose translates by $v$ were already covered, at most $|U+R|-|U_0+R|\le\gamma(|U|-|U_0|)$ new points appear in $U+R+V$. Summing and taking $V=R$ gives $|U+2R|\le\gamma^2|U|$. Choose one representation $b-c$ per difference in $2R-2R$. The ordered pairs $(u+b,u+c)$, $u\in U$, are distinct for all these choices, proving the required bound.

Use [Beker, Lemma 4.3 (Ruzsa) and Theorem 3.1](https://arxiv.org/pdf/2501.10203#page=18). For $q=4|2R-2R|+1$ a subset of $R$ of size at least $r/2$ has a Freiman 2-isomorphism to a subset of $\mathbb Z/q\mathbb Z$. Its density is at least $1/(10B^4)$, since $q\le5B^4r$. A nondegenerate $(a+1)$-configuration there pulls back to distinct endpoints and their midpoints in $R\subseteq D$, impossible as noted above. Theorem 3.1 in [the same paper, page 8](https://arxiv.org/pdf/2501.10203#page=8) therefore bounds $\log q$ by $O((a+1)^{68}\log^{16}(20B^4))$. Since $d\le4ar\le4aq$, (3) gives (1). Use $1+m/d$ in (1) so small ratios cause no sign issue.

## 3. An alternative using the project's checked Config, within its exact density range

This part uses the cyclic theorem in the frozen source ZIP, not a claim that the project proves a theorem for arbitrary density. Let $t\ge9216$ be an integer, $H_t=1+\log(2t)$, $\Phi(t)=\exp(10^{110} t^{13} H_t^9)$. Then the argument above gives the following implication to audit:
\[
 a<t,\quad m\le2n,\quad n\ge 4t^{44}\Phi(t)
 \quad\Longrightarrow\quad d<n/t^{43}. \tag{4}
\]
If $d\ge n/t^{43}$ then $d\ge2a$ and $r\ge d/(4a)\ge\Phi(t)$.
Equation (3) gives $B\le2^{27}t^{178}$. The odd model in TuranConflict.lean:9802 may have $q\le8B^4r+1$, giving density at least $1/(18B^4)$. Since $\mathrm{Dd}(t)\ge2^{30}t^{181}$ (TuranConflict.lean:19648–19659), that density exceeds $1/(17\mathrm{Dd}(t)^4)$. Also $q\ge r$. Thus Independent787.fixed_config in Audit787.lean:75 supplies $t$ distinct endpoints with midpoints in the same image. They pull back to an independent set in $D$ of size $t>a$, a contradiction.

Careful: the existing helper at TuranConflict.lean:8507 takes a **sumset** bound, whereas (3) gives a **difference** bound. Use the preceding minimal-growth proof or the corresponding difference version of Plünnecke–Ruzsa. Do not silently substitute one hypothesis for the other.

## 4. Precisely which layers are still dangerous?

Fix any integer $h\ge1$. Let $s_i=\min_{0\le j\le i}n_j$ and call $i$ a record drop if $s_{i+1}<s_i$. The following follows from (1):
\[
 \log(1+n_0)
 \le C(h+1)^{68}\log^{16}(4hL)
    + \sum_{\substack{i\text{ record drop}\\a_i>h}}\log(1+a_i). \tag{5}
\]
For a record drop with $a_i\le h$, $n_{i+1}< n_i$. If $d_i=|F_i\setminus F_{i+1}|\ge n_i/(2L)$, then (1) gives $\log(1+n_i)\le C(h+1)^{68}\log^{16}(4hL)$; stop telescoping there, charging the remaining size once. Otherwise $s_{i+1}\ge(1-1/(2L))s_i$. The latter losses sum to at most $L[-\log(1-1/(2L))]\le1$ in log size. At any expensive record drop, each vertex has degree at most $n_{i+1}$, so the greedy bound gives $n_i\le a_i(n_{i+1}+1)$. Therefore $(1+s_i)/(1+s_{i+1})\le1+a_i$. Telescope to $s_L=0$ or until stopping, absorbing the constant.

In particular, uniformly bounded $a_i$ give $\log(1+n_0)=O_h(\log^{16}(2L))$, not an exponential-in-$L$ loss. If both $h$ and the number of expensive record drops are at most fixed powers of $\log(2K)$, then $\log(1+n_0)\le(\log(2K))^{O(1)}$ up to a constant. This is a **restricted-chain** conclusion. It is not justified to assume this count holds in general; long tapered constructions can have many small drops. With (4) the corresponding bound for $t^{43}\ge 2L$ is
\[
 \log(1+n_0) \le \log(1+4t^{44}\Phi(t))+1+
       \sum_{\substack{i\text{ record drop}\\ a_i\ge t}}\log(1+a_i).
\]
Neither inequality alone improves the unconditional submitted lower bound.

## 5. The next experiment: can a cheap contraction repeat?

Test the following dichotomy, not two unrelated projects. Set $N=|F_0|$. Is there an absolute $C_0$ and an unbounded sequence of $N$ for which one can choose actual midpoint chains satisfying
\[
 n_{i+1}\le n_i/2,\qquad
 a_i\le A:=C_0(\log(2N))^3\quad(0\le i<L),\qquad F_L=\varnothing? \tag{H}
\]
Terminate by sending a set of size at most $A$ to the empty set. The question is intentionally a **test family**. If yes, §1 gives integer or real hosts of sizes $m\in[N,2N)$ and $M\le K\le A(1+\log_2 N)$, hence $g(m)=O((\log m)^4)$ on an unbounded subsequence. This would refute the square-root lower-bound conjecture, not give a complete order or an upper bound for every $n$. If no, it rules out only this mechanism. Arbitrarily slow tapers and irregular chains remain.

**Control: the first halving is possible.** Take $X=[N]$. Include each of its $2N-3$ distinct midpoints independently with probability $1/5$. With probability tending to one $N/3\le m\le N/2$ by concentration. Let $b=\lceil12\log(2N)\rceil$. Every set of at least $b^3$ endpoints contains $b$ whose distinct-pair sums are all different: once $s<b$ have been picked, at most $s+s\binom{s}{2}$ values are forbidden by repeats and existing pair sums. For a fixed such $b$-set, independence has probability $(4/5)^{\binom b2}$. The union bound $N^b(4/5)^{\binom b2}=o(1)$ proves $a(X,Y)<b^3$ with high probability. Hence an argument forbidding even one such drop is false. It is the renewal of a similarly cheap drop that needs explanation.

**A concrete multi-layer handle.** Fix any $U\subseteq F_i$ of size $u\ge2A$. It has at least $u^2/(4A)$ unordered conflict pairs. Each exact midpoint serves at most $u/2$ such pairs. Consequently for $U=F_i$, at least $n_i/(4A)$ distinct midpoint values each serve at least $n_i/(4A)$ pairs: the less popular values together serve at most $n_i^2/(8A)$ since $n_{i+1}\le n_i/2$.

For a general $U$, let $b=\lceil\log_2(4A n_i/u)\rceil$ and continue empty layers if needed. Then $|F_{i+b}|\le u/(4A)$. At most $u^2/(8A)$ pairs can have a midpoint still present continuously at $i+b$. The other at least $u^2/(8A)$ conflict pairs have a **first exit**: their midpoint belongs to $F_{i+1},\ldots,F_j$ but not $F_{j+1}$, for some $i<j<i+b$. For some such $j$ at least $u^2/(8Ab)$ pairs have labels in $D_j=F_j\setminus F_{j+1}$. This class is itself $(a_j+1)$-configuration-free. A label may reappear later: never assume permanent deletion. The open step is to control the repeated transfer of these highly represented values into future departure sets without multiplying the loss at every layer.

**Stopping rule.** Look for either a proof that repeated halving forces a local budget above $A$, or an explicit scalable construction satisfying (H). A numerical list of sizes, a single low-cost step, or a small-doubling subset at every layer without compatible maps is not enough. Ruzsa towers and the project's sparse/phase counterexamples are controls. A failure of (H) does not prove the conjectured lower bound.
