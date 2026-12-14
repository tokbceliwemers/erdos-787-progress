# Robustness of dyadic lattice balls under shifts and deletions

Moving the centers a small fraction of the initial radius, or deleting a subexponential-in-$d^2$ number of lattice points from each high layer, cannot improve the leading Ruzsa constant in the balanced radius regime. This statement concerns a restricted construction, not the unrestricted extremal function $g(n)$.

[Short midpoint pairs force quadratic depth](local_midpoint_barrier.md) gives a separate obstruction with no radial or nesting hypothesis on the later layers. Its hypotheses instead require a thick initial cap and enough of the short same-parity conflicts.

## A robustness bound

Fix $0<a<b$. Let $d\to\infty$, $e^{ad}\le R\le e^{bd}$, and take a finite nonincreasing sequence of integer squared radii $s_0=R^2\ge s_1\ge\cdots\ge s_\ell\ge0$. Write $B_\Lambda(s)=\{x\in\Lambda:\|x\|_2^2\le s\}$, where $\Lambda=\mathbb Z^d$ or $D_d$. Suppose

$$A=\bigcup_{i=0}^\ell 2^i(c_i+T_i),\qquad c_i\in\Lambda,\quad \|c_i\|_2\le R/8,\quad T_i\subseteq B_\Lambda(s_i).$$

Let $h=h(d)$ satisfy $\log(1+h)=o(d^2)$. Assume $|B_\Lambda(s_i)\setminus T_i|\le h$ whenever $s_i\ge 3R^2/4$. The lower layers may have arbitrary holes. Then

$$\log M(A)\ge (\sqrt{8\log 2}-o(1))\sqrt{\log |A|}.$$

The construction lives in $\mathbb Z^d$ for the proof. A carry-free integer embedding preserves the same conflict graph.

**Independent parity representatives.** Set $k=M(A)$, $s_* = \lceil 3R^2/4\rceil$, and let $m$ be the number of layers with $s_i\ge s_*$. In each such layer, consider relative coordinates with $3R/4\le x_1\le 4R/5$ and $|x_j|\le R/(4\sqrt d)$ for $j\ge2$. This box lies in the ball of squared radius $s_*$ because $(4/5)^2+1/16<3/4$. Each coordinate parity pattern occurs at least $\exp(d\log R-O(d\log d))$ times in the box. In $D_d$ use only patterns of even total parity. Since the centers lie in $\Lambda$, each allowed parity of $c_i+x$ still has more than $h$ representatives before deletion.

Choose one surviving representative per allowed **nonzero** parity pattern in each high layer. Their unscaled first coordinates exceed $9R/16$. For a pair from layers $i\le j$, the first coordinate of its sum exceeds $2^i(9R/8)$, the maximum possible norm in any layer of index at most $i$. After dividing by $2^i$, the sum has an odd coordinate: for $j>i$ it inherits the first vector's nonzero parity, and for $j=i$ it is the sum of two different parity patterns. It cannot land in any later layer. Thus $k\ge m(2^{d-1}-1)$ for either lattice.

**Independent sets at large drops.** Set $s_{\ell+1}=-1$ and $c_{\ell+1}=0$. For a high layer $i$, put $t_i=\max(s_{i+1},s_*-1)$ and $\Delta_i=s_i-t_i$. Choose the first integer $q>t_i$ of parity opposite to the sum of the first four coordinates of $c_i$. If $q>s_i$, then $\Delta_i\le 1$. Otherwise use Lagrange's four-square theorem to choose $v\in\mathbb Z^4$ of squared norm $q$. Choose its signs so that $v_j(c_{i,j}-c_{i+1,j})\ge0$ for $1\le j\le4$. Consider all surviving points of the form $2^i(c_i+(v,z))$ with $\|z\|^2\le s_i-q$. In the checkerboard case choose a fixed parity pattern for $z$ of total parity $q\bmod 2$; then $(v,z)\in D_d$.

A sum of two such points has norm at least $2^{i+1}(\sqrt q-R/8)>2^i(9R/8)$, so it misses all layers up to $i$. After division by $2^{i+1}$ its first four coordinates have squared distance at least $q>s_{i+1}$ from those of the next center, by the choice of signs. Finally, one of its first four coordinates is odd after that division: the sums of the coordinates of $v$ and of the first four coordinates of $c_i$ have opposite parity. Hence the original sum cannot land in any layer after $i+1$, even if another coordinate is not divisible by $2^{i+1}$.

The box $|z_j|\le\sqrt{(s_i-q)/(d-4)}$ gives at least $(C^{-1}\sqrt{(s_i-q)/d})^{d-4}$ candidates when $s_i-q\ge Cd$, with an absolute constant $C$ allowing for the checkerboard parity restriction. At most $h$ of them are deleted, so $\Delta_i\ll d(k+h)^{2/(d-4)}$. The same inequality holds for smaller drops by increasing the constant. Since $\sum_{i:s_i\ge s_*}\Delta_i=R^2-s_*+1$, the two arguments give

$$k(k+h)^{2/(d-4)}\gg \frac{2^d R^2}{d}.$$

**Size and leading constant.** For a nonzero host vector $x$, write $v_2(x)$ for the largest $p$ with $x\in 2^p\mathbb Z^d$. The primitive vector $2^{-v_2(x)}x$ has norm at most $U=9R/8$. Among the distinct valuations occurring in $A$, select one point per valuation with the selected valuations spaced by at least $Q=\lceil\log_2(2U+1)\rceil$. Two selected points of valuations $p<q$ have sum of valuation $p$, but its norm after division by $2^p$ is at least $2^{q-p}-U>U$. So the selected points are independent. A greedy selection takes at least one in every $Q$ distinct valuations; thus $|A|\le 1+kQ(2\lfloor U\rfloor+1)^d$.

Since $k+h\le k(1+h)$ and $\log(1+h)=o(d^2)$, the drop bound yields $(1+2/(d-4))\log k\ge d\log 2+2\log R-o(d)$. Here $\log R=O(d)$, so $\log k\ge d\log 2+2\log R-o(d)$. Now $\log|A|\le \log k+d\log R+O(d+\log d)$ and $(d\log2+2\log R)^2\ge 8\log 2\cdot d\log R$, which gives the claimed inequality.

In particular, deleting one signed-permutation orbit per layer cannot change the leading constant: each orbit has at most $2^d d!=\exp(O(d\log d))$ points. The proof does not rule out deleting entire parity classes or changing the geometry at a scale comparable to $R$.

## A separate bound for cuts by whole residue classes

Small-modulus cuts can delete far more points than the preceding theorem allows. They still cannot improve the leading constant in the following zero-centered model. Use the same radius regime and nonincreasing schedule, and let $p$ be a power of two with $2\le p\le(d-1)/8$. Now take

$$A=\bigcup_{i=0}^\ell 2^i\{x\in B_{\mathbb Z^d}(s_i):x\bmod p\in C_i\},\qquad C_i\subseteq(\mathbb Z/p\mathbb Z)^d.$$

Assume $C_0$ contains at least one **primitive** residue, meaning it has an odd coordinate. Then again $\log M(A)\ge(\sqrt{8\log 2}-o(1))\sqrt{\log|A|}$. The $D_d$ cuts are included if $C_i$ contains only residues of even total parity. This theorem does not apply to layers cut *within* individual residue classes, or to a first layer with no primitive residue.

**A disappearing residue is expensive.** Keep $s_*$, $m$, and $k$ as above and put $C_{\ell+1}=\varnothing$. If a primitive $r\in C_i$ is missing from $C_{i+1}$ at a high layer $i$, select all points of one lift of $r$ modulo $2p$ in the box from the parity-representative proof. Their sums miss layers up to $i$ by size and all layers after $i+1$ by primitivity of their midpoint. At $i+1$ the midpoint residue is $r$, so those sums also miss the next layer. This gives $\exp(d\log R-O(d\log d))$ independent vertices, since $p\le d$. If $\log k\ge d^{3/2}$, the size bound from the first theorem already gives the result. Otherwise no primitive residue can disappear in a high layer, so each high layer has $M_i\ge1$ primitive residues, where $M_i$ denotes their count, not an independence number.

**Counting representatives modulo $2p$.** In each high layer choose one point in the box from each lift modulo $2p$ of a primitive residue in $C_i$. Partition their modulo-four classes into pairs of negatives, retaining the larger side from each pair. This keeps at least $2^{d-1}M_i$ points; no two retained residue classes sum to zero modulo four. A sum of two retained points misses all layers up to $i$ by size. If their midpoint is integral, it is primitive because the sum is not zero modulo four. Thus the only possible conflicts are witnessed in layer $i+1$ by a primitive residue of $C_{i+1}$. For a fixed point $x$ and a witness residue $w\bmod p$, the equation $x+y\equiv2w\pmod{2p}$ allows at most one retained point $y$. The degree bound $M_{i+1}$ therefore gives an independent set of size at least $2^{d-1}M_i/(1+M_{i+1})$. The sets from different high layers combine: a cross-layer sum with first index $i$ is primitive after division by $2^i$ and too large for layers up to $i$.

By the arithmetic-geometric mean inequality, $M_i\ge(1+M_i)/2$, and $M_i\le p^d$, it follows that

$$k\ge 2^{d-2}\sum_{i=0}^{m-1}\frac{1+M_i}{1+M_{i+1}}\ge 2^{d-2}m(1+p^d)^{-1/m}.$$

**A large drop inside a residue class.** Fix a primitive $r\in C_i$. Reserve an odd coordinate of $r$, and choose eight other coordinates of $r$ with the same residue $u$ modulo $p$; there are enough coordinates by pigeonhole. Set their entries in pairs to $u+pv_j,u-pv_j$, for $j=1,\ldots,4$, and fix the reserved coordinate to an odd representative $w$. The nine fixed coordinates have squared norm

$$8u^2+w^2+2p^2\sum_{j=1}^4v_j^2.$$

By the four-square theorem, this squared norm can be made to exceed $t_i=\max(s_{i+1},s_*-1)$ by at most $2p^2$ for all sufficiently large $d$. If it exceeds $s_i$, the drop is already at most $2p^2$. Otherwise vary the remaining $d-9$ coordinates in their prescribed residue classes inside the current ball. Pair sums miss earlier layers by size, the next layer by the squared norm of the fixed coordinates, and later layers by the reserved odd coordinate. Counting a box as before gives $\Delta_i\ll dp^2 k^{2/(d-9)}$.

Since the high-layer drops cover at least $R^2/4$, we obtain $m\gg R^2/(dp^2 k^{2/(d-9)})$. In the remaining case $\log k<d^{3/2}$, this implies $m\ge \exp((2a-o(1))d)$. Consequently $(1+p^d)^{-1/m}=1-o(1)$, and the bound on $k$ gives $\log k\ge d\log2+2\log R-o(d)$. The preceding size bound finishes the proof.

## Exact finite experiments

The search enumerates one-point, antipodal-pair and signed-permutation-orbit deletions, and one-layer translations. A separate mode tests cuts in one layer or periodically: parity conditions, half-spaces, central slices and their complements. Each candidate is rebuilt as a set before constructing the conflict graph. The score $\log M(A)/\sqrt{\log|A|}$ compares finite candidates; only searches with a proved independence number are scored.

| Search | Instances, including controls | Exact | Examples $(|A|,M(A))$, before and after |
|---|---:|---:|---|
| Local perturbations | 1,381 | 1,171 | $\mathbb Z^4$, depth 2: $(41,11)\to(33,7)$ by deleting the orbit of $(2,0,0,0)$. |
| Structured cuts | 1,238 | 1,090 | $\mathbb Z^4$, depth 3: $(105,21)\to(65,13)$ by keeping $x_1+x_2$ even in unscaled layers 0 and 2. |

Both examples and their controls were independently checked by SAT: requiring $k$ selected vertices is satisfiable and requiring $k+1$ is unsatisfiable. The search found no score improvement among the 310 translations with exact independence numbers, compared with their matched full-ball controls. These are improvements over specific lattice controls, not new finite records for $g(n)$ or evidence of an asymptotic improvement. The structured cuts are worth separating from orbit deletions because cuts deleting a positive fraction of the ball can fall outside the robustness bound.

To reproduce from the repository root:

```powershell
python code/search_dyadic_perturbations.py --self-test
python code/search_dyadic_perturbations.py --sat-test  # Optional; requires python-sat.
New-Item -ItemType Directory -Force tmp | Out-Null
python code/search_dyadic_perturbations.py --json tmp/dyadic_perturbations.json
python code/search_dyadic_perturbations.py --structured --json tmp/dyadic_structured.json
```

Defaults are dimensions 2 to 5, at most 160 distinct points, at most ten layers, and 10,000 clique-search nodes per instance. In JSON, `exact: false` marks a lower bound from a search stopped at its node limit. The bounds point toward testing geometric cuts that act **inside** residue classes and that substantially change the shape of a high layer, rather than using more elaborate parity schedules on a ball.
