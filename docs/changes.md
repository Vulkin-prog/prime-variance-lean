# Research notes for a future revision

Reference text [Zenodo v1](https://doi.org/10.5281/zenodo.25442185), PDF SHA-256
`981f8b3803a1526e608da13a029c9e6295448ff171f4d2e7d7247eedab1231d9`.

## §1 · Exact cost of a change of centre

The proof of the second assertion of Theorem 1.1 uses minimality of the empirical mean. The identity proved in **shift_to_X** gives the precise difference

$$
\sum_a^* (\psi(X;q,a)-X/\varphi(q))^2
= V(X,q) + \frac{(X-\psi_q(X))^2}{\varphi(q)}.
$$

This also follows for arbitrary real weights and either cutoff from **varianceAt_eq**. It clarifies why no estimate for the mean is needed here. This is an optional clarification. The original argument is correct.

## Open analytical steps

Expanding the squares leaves a subtractive term of order at least $X^2/q$ on the main scale. The positive diagonal on its own cannot give the claimed bound. The mixed moment and the cost of the Ramanujan test in §2 are key estimates still to prove. The two parity families also need their own cardinalities for the normalisation in Theorem 1.2.

## §3 · Counts with explicit errors

For $q>0$ the two counts obey

$$
2m_{q,\sigma}=\varphi^*(q)+\sigma\left(\mu(q)+\mathbf 1_{2\mid q}\mu(q/2)\right).
$$

The formula is **twice_card_family**. It follows by applying the parity projection at 1. Only $r=1,2$ can divide the difference $1-(-1)$. The error in (3.2) is therefore at most one for each parity.

Write $\tau(q)$ for the number of divisors. For $q\not\equiv 2\pmod4$, the local factors give $q\le \varphi^*(q)\tau(q)^2$ by multiplication over coprime factors (**phiStar_lower**). For all sufficiently large such $q$, both families are nonempty and $q\le4m_{q,\sigma}\tau(q)^2$ (**eventually_family_lower**). These finite inequalities make the loss from normalisation explicit.

## §6 · A finite bound for the fraction moment

**Proved in Lean.** Write $F=\mathcal F_{q,\sigma}$ and $E=\sum_i |c_i|^2$. For pairwise distinct positive rational numbers $x_i=d_i/j_i$ with $d_i\le U$, $j_i\le J$ and both entries units modulo $q$, **FractionBox.second_moment** proves

$$
\left|\sum_{\chi\in F}\left|\sum_i c_i\chi(x_i)\right|^2-|F|E\right|
\le 2 UJ \tau(q) E .
$$

This holds for every positive modulus including those with an empty family. The normalised statement requires a nonempty family. Presentations of the fractions need not be reduced. The estimate holds without $UJ\le q$, though only some ranges give a small relative error. The asymptotic statement **lemma_6_1** bounds the absolute error of the mean by $UJq^{-1+\varepsilon}E$ for each $\varepsilon>0$ and all sufficiently large $q\not\equiv2\pmod4$, uniformly in both signs, the rectangle, and the coefficients.

### A direct count for both signs

For one fixed residue modulo $r\mid q$, include both signs of each fraction that give this residue. Two distinct signed fractions $d/j,d'/j'$ in the fibre have $r\le |dj'-jd'|$. Send them to the points where the rays through $(dJ,jU)$ and $(d'J,j'U)$ meet the top and the two vertical sides of $[-1,1]\times[0,1]$. Each vector has maximum norm at most $UJ$. Hence the two boundary points have determinant of absolute value at least $r/(UJ)$.

Parametrise these three sides by distance along the boundary, starting at the midpoint of the top and using negative coordinates to the left. The coordinates run from $-2$ to $2$. Moving one coordinate of a boundary point by $h$ changes its determinant against a fixed boundary point by at most $|h|$. The distance along the boundary is thus at least $r/(UJ)$. Packing in this interval gives at most $1+4UJ/r$ signed fractions. This replaces the split into dyadic denominator ranges and removes the additive logarithm in the fibre bound.

### Passing to the moment

For a fixed row $i$, the positive copy of $x_i$ accounts for at least one of the points. The sum of both multiplicities over $j\ne i$ is therefore at most $4UJ/r$. In (3.1), use $|\mu|\le1$ and $\varphi(r)\le r$. The sum of the absolute values of the off-diagonal entries in each row is at most $2UJ\tau(q)$. The diagonal is exactly $|F|$. The kernel has symmetric absolute values, so $2|c_i c_j|\le |c_i|^2+|c_j|^2$ gives the finite bound. This proof includes the case when the two signs agree modulo $r$.
