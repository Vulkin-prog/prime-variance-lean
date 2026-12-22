# Counting primes with weight one

At a modulus of size $X^{3/4}$, how uneven must the **numbers** of primes in the reduced residue classes be? Write $\pi(X;q,a)$ for the number of primes $p\le X$ in class $a$ and $\overline\pi_q$ for the mean over the $\varphi(q)$ units. The answer supplied by the method of [Theorems 1.1 and 1.2](https://doi.org/10.5281/zenodo.25442185) is

$$
\sum_{a\bmod q}^{*}(\pi(X;q,a)-\overline\pi_q)^2
 \ \ge\ \left(\frac18-o(1)\right)\frac{X}{\log X}.
$$

More generally, fix $\delta>0$. Uniformly for $X^{2/3+\delta}\le q\le X$ and for **every** $c\in\mathbb R$,

$$
\sum_{a\bmod q}^{*}(\pi(X;q,a)-c)^2
 \ \ge\ \frac{X}{\log X}
 \left(\frac{\log(q^{3/2}/X)}{\log X}-o_\delta(1)\right).
$$

For $q\not\equiv2\bmod4$, the right side is also a lower bound for

$$
\frac1{|\mathcal F_{q,\sigma}|}\sum_{\chi\in\mathcal F_{q,\sigma}}
\left|\sum_{p\le X}\chi(p)\right|^2
$$

for each prescribed parity $\sigma$. Here $\mathcal F_{q,\sigma}$ contains just the primitive characters. The corresponding bounds with weight $\log p$ have the original scale $X\log X$.

The [final statements](../ProofNotes/PrimeNumbers.lean) are `individual_primes`, `every_centre`, `parity_primes`, `individual_theta` and `parity_theta` in the namespace `PrimeVariance.Unweighted`. The function `count` takes a cardinality. The centre is the number of primes prime to $q$ divided by $\varphi(q)$, and `centre_eq` checks the equality with the mean over classes.

## Why changing the weight needs an argument

A lower bound for a single weighted sum need not persist on replacing every $\log p$ by $\log X$. In particular the fixed-weight quantifier in Theorem 1.2 does not let us insert a new weight for each $X$. Instead put, for $X>1$,

$$
r_X(t)=\frac{\log X}{\log\max(X^{1/4},t)},\qquad f_X(s)=r_X(Xs).
$$

This function $f_X$ is nonincreasing from four to one on $[0,1]$. The [variation estimate](../ProofNotes/CountingWeight.lean) is uniform. To isolate the limiting diagonal, fix $\eta>0$. On $n\ge X^{1/(1+\eta)}$ we have $0\le r_X(n)-1\le\eta$ for $n\le X$. Hence

$$
0\le\sum_{n\le X}\Lambda(n)(r_X(n)-1)
 \le\eta\psi(X)+4\psi(X^{1/(1+\eta)}).
$$

Divide by $X$, use $\psi(x)\ll x$, take the upper limit and then let $\eta$ decrease to zero. The sum on the left is $o(X)$. This also controls the difference against any fixed bounded test function.

In the [finite mixed estimate](../ProofNotes/CountingPairing.lean) the size of the weight enters through its value at zero and total variation. The other data may therefore be taken from the constant function. We evaluate the prime diagonal against a single smooth approximation to the limiting weight $1$. The proposition on the cost of the test does not involve $f_X$. This proves the primitive estimate for the weighted prime powers. The same uniform bound on the weight permits the passage to the large induced conductors at every $q$.

## Removing the prime powers

If $p\ge X^{1/4}$ is prime, $\Lambda(p)r_X(p)=\log X$. At the smaller primes we lose at most $X^{1/4}\log X\le4\sqrt X$ in a single sum. The proper prime powers contribute at most $4(\psi(X)-\theta(X))\ll\sqrt X$ by Chebyshev's bound. Thus for every character of every modulus,

$$
\left|\sum_{n\le X}\Lambda(n)r_X(n)\chi(n)
      -\log X\sum_{p\le X}\chi(p)\right| \le C\sqrt X.
$$

[CountingPowers.lean](../ProofNotes/CountingPowers.lean) proves this estimate. [CountingMass.lean](../ProofNotes/CountingMass.lean) then uses

$$
(1-\eta)|a|^2\le |b|^2+C^2X/\eta\quad\text{if } |a-b|\le C\sqrt X,\quad 0<\eta<1 .
$$

This costs an arbitrarily small multiple of the main scale $X\log X$. The calculation allows either a probability average or a sum over nonprincipal characters divided by $\varphi(q)$. Parseval gives the empirical variance in the latter case. Division by $(\log X)^2$ gives the displayed result for the counts.

## Scope and verification

The argument uses the ordinary prime number theorem in Mathlib and the direct proof of the paper. It has no input from GRH. These are additional consequences of the method. No claim of historical priority is intended. OpenAI Codex (GPT-6) developed and checked these proofs while reviewing the normalization in §1. The [instructions for reproducing the audit](exponential-law.md#reproduction-on-this-branch) use Lean 4.37.1. The 21 targets in the [original comparison](https://github.com/Vulkin-prog/prime-variance-lean/tree/ee507c1dca1c2d8ad825ade691d9069d1abea1ce) remain unchanged.
