# A two-centred-factor bound for Erdős Problem 787

Splitting all incoming edges at a sink simultaneously makes the terms with exactly one centred factor vanish. A nearly balanced Hölder inequality then controls the error by the **square** of the largest two-row grid norm. The argument only needs enough configurations to remove coincident generators, not a count within a constant factor of the independent-edge prediction. Allowing a constant relative loss at every added vertex further improves the centred anomaly. Together with asymmetric tuple peeling, this gives

$$g(n)\gg \frac{(\log n)^{1+1/17}}{(\log\log n)^{33/17}}.$$

This uses the local density-increment backends of [Beker](https://arxiv.org/html/2501.10203v2), the centred Gram projection of [Zhi](https://arxiv.org/html/2610.03750v1), and the iteration, terminal volume and transfer in [the preceding note](bohr_orbit_compression.md). The proof below changes the inputs to that iteration; it does not determine the asymptotic order of $g(n)$.

[The relative almost-periodicity refinement](relative_periods_configuration_bound.md) keeps this one-sided graph count and further improves the configuration threshold to $\log|G|\ge Ck^{15}(\log(2k))^9$ at polynomial density.

## 1. A one-sided graph-count trichotomy

Consider the transitive complete graph on $k\ge3$ vertices with edge functions $f_e:X_u\times X_v\to\{0,1\}$ of means $\beta_e\ge\alpha_*>0$. Normalise $F_e=f_e/\beta_e$ and let $D_e(x)=\mathbb E_y F_e(x,y)$ and $J_e=F_e-D_e$. Set

$$m=\binom{k}{2},\quad P=16\lceil m\log(2/\alpha_*)\rceil,\quad \theta=\frac1{100k},\quad R=2\lceil 5k\log(2k)\rceil.$$

Use the grid norms $U(r,p)$ of [Filmus–Hatami–Hosseini–Kelman, §2](https://arxiv.org/html/2311.12248v4). Either the normalised graph count is at least $4^{-(k-1)}$, or at least one of the following holds on an edge, for sufficiently large $k$:

- **D:** $\|D_e-1\|_P\ge 1/(8k)$.
- **G:** $\|F_e\|_{U(R,P)}\ge 1+\theta$.
- **C:** $\|J_e\|_{U(2,P)}^2\ge c_* k^{-2}$ for a sufficiently small absolute constant $c_* > 0$.

Assume none of the three anomalies holds. Prove by induction that the normalised count on the first $j$ vertices is at least $4^{-(j-1)}$. For $j=1$ the count is $1$. When adding the $j$th vertex, write $\ell=j-1$, let $y$ be the new sink variable, and let $Q$ denote the product of the old normalised edge functions. By induction $\mathbb E Q\ge4^{-(j-2)}$. Also $0\le Q\le\alpha_*^{-m}$, so for $p'=P/(P-1)$ we have

$$\frac{\|Q\|_{p'}}{\mathbb E Q}\le\left(\frac{\alpha_*^{-m}}{\mathbb E Q}\right)^{1/P}\le 3.$$

Because D fails, the unweighted measure of the event $D_i(x_i)<1-1/(4k)$ is at most $2^{-P}$ for each incoming edge $i$. Under the probability measure with density $Q/\mathbb E Q$ on the old variables, the union of these bad events has measure at most $k\alpha_*^{-m}4^k2^{-P}<1/4$. Away from that union, $\prod_i D_i\ge(1-1/(4k))^k\ge3/4$. Thus the count with the new sink split into independent copies is $\mathbb E[Q\prod_iD_i]\ge (9/16)\mathbb E Q$.

Index the incoming edges by $1,\ldots,\ell$, and suppress their arguments. The pointwise difference after averaging over the sink variable $y$ is

$$\mathbb E_y\prod_{i=1}^\ell F_i-\prod_{i=1}^\ell D_i
=\sum_{1\le i<j\le\ell}\mathbb E_y\left[J_iJ_j\prod_{h<j,\,h\ne i}D_h\prod_{h>j}F_h\right].$$

Indeed, first telescope $\prod F_i-\prod D_i$ with one $J_i$. In the corresponding summand, the term obtained by replacing every later $F_h$ with $D_h$ has zero mean in $y$. Telescoping the remaining difference of later products introduces the second $J_j$. For $\ell=1$ the difference is zero. Otherwise we estimate it relative to $\mathbb E Q$, not relative to the original independent-edge prediction.

It remains to bound an individual summand. Assume G does not hold anywhere. For a factor $W_h$ in that summand put

$$u_h(y_1,\ldots,y_P)=\mathbb E_{x_h}\prod_{a=1}^P W_h(x_h,y_a).$$

Because $P$ is even, expanding the $P$th moment of the summand leaves exactly $\mathbb E_{\boldsymbol y}\prod_h u_h(\boldsymbol y)$. Let $s=2+1/\log(2k)$ and define $w$ by $1/s=w/2+(1-w)/4$. Hölder with exponents $s,s,R,\ldots,R$ is valid since $2/s+(\ell-2)/R\le1$; put the remaining reciprocal weight on the constant function $1$. For an uncentred factor $F_h$ or $D_h$, $\|u_h\|_R^{1/P}\le1+\theta$, by grid monotonicity and $\|D_h\|_P=\|F_h\|_{U(1,P)}$. For a centred factor $J_h$ we have $\|u_h\|_2^{1/P}=\|J_h\|_{U(2,P)}$ and

$$\|u_h\|_4^{1/P}=\|J_h\|_{U(4,P)}\le \|F_h\|_{U(4,P)}+\|D_h\|_P\le 2(1+\theta).$$

Here the triangle inequality is for the even-even grid seminorm. Interpolating the two centred factors and taking $P$th roots, the summand norm is at most

$$2^{2(1-w)}(1+\theta)^\ell\left(\|J_i\|_{U(2,P)}\|J_j\|_{U(2,P)}\right)^w.$$

The prefactor is bounded absolutely. By failure of C, the summand norms are $O((c_* k^{-2})^w)$. Since $w=1-O(1/\log k)$, we have $k^{2(1-w)}=O(1)$. Therefore the sum of these norms, multiplied by $\|Q\|_{p'}/\mathbb E Q$, is at most $1/4$ when $c_*$ is sufficiently small. The original normalised count is at least $(9/16-1/4)\mathbb E Q\ge\tfrac14\mathbb E Q$. This proves the induction. The permissible relative loss per vertex is essential: insisting on a single constant loss for the entire clique incurs another factor of $k$ in the centred anomaly.

## 2. Asymmetric rectangle extraction in G

The extra $\log k$ in $R$ is inexpensive if the second side of the rectangle is taken to be a common neighbourhood. The following is the tuple-peeling idea from [the repository synthesis](asymptotic_closure_synthesis.md), applied with the orientation needed by Beker’s Proposition 3.4.

Suppose $f:X\times Y\to\{0,1\}$ of density $\beta$ satisfies $\|f\|_{U(R,P)}\ge(1+\theta)\beta$. The mean of the $P$th power of the size of an $R$-tuple's common neighbourhood in $Y$, as a fraction of $Y$, is at least $((1+\theta)\beta)^{RP}$. Let $b=(1+\theta/2)\beta$. The fraction of tuples with common-neighbourhood measure at least $b^R$ is at least $((1+\theta)\beta)^{RP}-b^{RP}\ge \tfrac12\beta^{RP}$ for sufficiently large $k$, since $\theta RP\to\infty$. If the hypothesis holds then $b<1$.

Suppose a fraction $\pi$ of tuples of length $r$ have common-neighbourhood measure at least $b^r$. If a fraction at least $\pi/2$ of prefixes of length $r-1$ already have common-neighbourhood measure at least $b^{r-1}$, decrease $r$. Otherwise some prefix with common neighbourhood $T$ of measure less than $b^{r-1}$ has a set $S$ of extensions of measure at least $\pi/2$ that meet the length-$r$ threshold. Then $\mu_Y(T)\ge b^r$ and all $x\in S$ have degree fraction in $T$ at least $b$. At $r=1$, take $T=Y$. Stopping at any $r$ therefore yields a rectangle of density at least $(1+\theta/2)\beta$ with

$$\mu_X(S)\ge2^{-R-1}\beta^{RP},\qquad \mu_Y(T)\ge\beta^R.$$

The short side $T$ plays the sparse second endpoint in the density-increment backend; the designated first endpoint remains the full doubled target set $2\cdot\widetilde A_j$, not $S$ or $T$.

## 3. Local costs and the final threshold

Use the setup of [the preceding note, §§5–7](bohr_orbit_compression.md) and Beker’s local proof. Write $L=\log(2/\alpha)$ and $H=L+\log(2k)$ for the current density $\alpha$. We only need the polynomial starting-density regime $\alpha_0\gg k^{-724}$ supplied by the transfer. Throughout the iteration $L,H=O(\log(2k))$. Choose the pre-graph edge tolerance $\delta=c_\delta k^{-2}$, then the scale uniformisation tolerance $\gamma=c_\gamma\delta$, with small constants in this order. The nested dilation ratio $\lambda\asymp\alpha\gamma/(kd)$ is still sufficiently small for the local backends at the weakest anomaly $\varepsilon\asymp k^{-2}$. Count or increment on the following branches.

- **U:** The selection of $k$ among $2k$ scales gives gain $\Omega(\gamma)=\Omega(k^{-2})$ with no auxiliary characters, by §6 of the preceding note.
- **Edge discrepancy:** For $|\beta_{ij}-\alpha|\ge\delta\alpha/4$, use Beker’s Corollary 3.5 on the two dense endpoints and carrier $A_i$ as in (8) of his local proof. The gain is $\Omega(k^{-2})$ and rank cost is $O(k^{8}H^6)$.
- **D:** Use the degree-level extraction and Corollary 3.5 from §5 of the preceding note at gain $\Omega(k^{-1})$. The carrier has logarithmic density $O(k^2LH)$ and the rank cost is $O(k^{8}H^8)$.
- **C:** The positive Gram-tail projection starts from $\|K_+\|_P\gg k^{-2}$, since §1 gives $\|J\|_{U(2,P)}^2\gg k^{-2}$ and the odd-moment argument of §5 applies. If needed, increase the even moment for this projection to ensure $2^P\gg\beta^{-2} k^{2}$; it remains $O(k^2L)$. Start the weighted tail tradeoff of §7 at $a=c_a k^{-2}$. It gives $v\ge a$ and a carrier of logarithmic density $h_S=O(k^2 L\log(2q)+H)$, with a second endpoint of logarithmic density $O(H)$ if the output is a rectangle. Here $q\ge1$ is the ratio of the selected tail threshold to $a$, and $v=\min(aq,1)$. The correlation discrepancy survives normalisation by taking $\delta\ll a$, so the relative density increment is $\Omega(v)$. The costs per unit gain are
  $$O(v^{-5}(h_S+H)^2H^2L^2)\quad\text{or}\quad O(v^{-5}(h_S+H)^2 LH^3),$$
  for a degree defect or rectangle respectively. In either case this is $O(k^{14}L^3H^3)$: $v^{-5}\le C k^{10}/\min(q,1/a)^5$, and the ratio of $\log^2(2q)$ to $\min(q,1/a)^5$ is bounded, including after capping since $\log q=O(\log k)$ at polynomial density. This branch's extra log-width cost beyond the common $O(kH)$ is at most $O(H)$.
- **G:** By §2 the two sides have Bohr-relative entropy bounds $h_S=O(k^3H^3)$, $h_T=O(kH^2)$. The lifting moment needed by Proposition 3.4 is $O(k(h_S+H))=O(k^4H^3)$, as in §5 of the preceding note. Substitution in its rank formula gives $O(k^2(k^4H^3)^2(kH^2)^2H(kH^2))=O(k^{13}H^{13})$. This increment has gain $\Omega(k^{-1})$ and extra log-width cost $O(h_T)=O(kH^2)$.

The count branch supplies a relative probability at least $4^{-(k-1)}\prod_{i<j}\beta_{ij}\ge \exp(-C k^2L)$, as required for the terminal argument; the factor $4^{-(k-1)}$ does not materially weaken it. The other branches spend total gain $O(\log k)$, the number of steps is $O(k^2\log k)$, and the number of G steps is $O(k\log k)$. In the notation of the preceding note, the total auxiliary rank is $U=O(k^{14}(\log(2k))^{14})$: C contributes $O(k^{14}(\log(2k))^7)$ and G contributes $O(k^{14}(\log(2k))^{14})$. The physical rank at each step is bounded by $(2t+1)U$, so its logarithm is $O(\log k)$; the width budget is therefore valid. The final log-width loss is $O(k^3(\log(2k))^2)$, since the extra G losses total $O(k^2(\log(2k))^3)$.

Use the orbit-compressed volume bound and the collision estimate in the local sampling space, as in §§1–2 of the preceding note. The effective rank multiplied by the final log-width loss bounds the log of the smallest sampling box's reciprocal measure up to the narrower terminal sampling dilates and the factor $2^{O(t)}$, both absorbed in the width estimate. Therefore a nondegenerate $k$-configuration is forced by $\log|G|\ge C k^{17}(\log(2k))^{16}$. The same near-ambient transfer as in §3 of the preceding note, with $k$ a small constant times $(\log n)^{1/17}/(\log\log n)^{16/17}$, gives the stated lower bound for real hosts.
