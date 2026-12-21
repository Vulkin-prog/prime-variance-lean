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
