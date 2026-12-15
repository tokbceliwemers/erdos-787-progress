# Scaling table (from `scaling.json`, script `scripts/scaling.py`) [Arithmetic]

Scenario "balanced": $\sum_{i<d}L_i=4(\log_2A)^2$ spread evenly,
$L_d$ from $\log_2k=\lambda/\ln2-8\log_2A$, $A=\lambda^3$, $c=1$.
Scenario "g1pp33" gives near-identical corrected ratios (22.2 / 28.1 / 33.9).

| $\lambda$ | $d$ | $\log$(naive ratio to budget $k/2$) | $\log\mathrm{cov}_{\max}$ | $\log$(coverage-corrected ratio) | corrected ratio | $\log$(global-shape density demanded) |
|---|---|---|---|---|---|---|
| $10^4$ | 59 | 304.1 | 281.9 | 22.2 | $4.3\times10^9$ | 22.5 |
| $10^5$ | 74 | 399.0 | 371.0 | 28.0 | $1.4\times10^{12}$ | 28.3 |
| $10^6$ | 89 | 496.5 | 462.7 | 33.8 | $4.7\times10^{14}$ | 34.1 |

Notes: corrected ratio $\approx\lambda^{2.5}$ (increments $\approx5.8$ per
decade in $\lambda$), not $\exp((\log\lambda)^2)$. Global-shape density
demanded at $c=1$ is $e^{22.5}$–$e^{34}$ times the maximum possible density
$1$ — TOP is inconsistent (density cap, TOP.md §2/§5) long before summation.
Capping each shape's cost at its Top-total ($k$) and dividing by
$\mathrm{cov}_{\max}$ gives $\le k=2\times$ budget: vacuous (TOP.md §5).
Small $\lambda$ ($<10^4$) are crossover: $L_d\le0$ in both scenarios.
