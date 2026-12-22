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

## A single exceptional set

For a character $\chi$ put
$$
 A_\chi=\sum_{n\le X}\Lambda(n)\chi(n),\qquad
 T_\chi=\sum_{p\le X}(\log p)\chi(p),\qquad
 U_\chi=\log X\sum_{p\le X}\chi(p).
$$

This normalization puts all three sums on the same scale. In the range of $P,Q$ in [Theorem 1.3](proof-map.md), fix $\varepsilon,\nu>0$. With the same exceptional set for **all three** weights, the variance about the empirical mean in reduced classes is at least

$$
 X\left(\log(PQ/X)-\varepsilon\log X\right)
$$

for every remaining $Q\le q\le X$. When $q\not\equiv2\bmod4$, the same inequality holds for the primitive mean square at each parity. Divide the estimate for $U$ by $(\log X)^2$ to recover the variance of the prime counts. The exceptional set has at most $PX^\nu$ elements, and at most $X^{\nu+\max(2v-1/2,4v-6/5)}$ when $P\le X^v$ and $1/3\le v\le 2/5$.

[CountWindows.lean](../ProofNotes/CountWindows.lean) extends $f_X$ by zero to $(1,2]$. It remains nonincreasing and its total variation is uniformly bounded. This allows the direct exceptional-set estimate on $[0,2]$. [CountExceptions.lean](../ProofNotes/CountExceptions.lean) combines the two good sets before removing the powers. The loss of a factor two in the number of exceptions is absorbed in $X^\nu$.

For example, given $\xi>0$, set $\eta=c=\min(\xi/16,1/24)$. At all but $X^{1/6+\xi}$ moduli in $[X^{2/3-\eta},X]$, the prime counts have variance at least $cX/\log X$. More generally, for prescribed $\eta\ge0$, $c>0$ with $s=\eta+c<1/6$, one may allow $X^{r(s)+\nu}$ exceptions with

$$
 r(s)=\min(1/3+s,\max(1/6+2s,2/15+4s)).
$$

## Fractional moments at one conductor

Write $p_k=2k/(2k-1)$ and $h_k=((1+1/k)\log q/\log X-1)/2$. For fixed $k\ge2$ and $\delta>0$, suppose $q\le X$, $q\not\equiv2\bmod4$ and $h_k\ge\delta$. On either primitive parity family with uniform probability,

$$
 \left\|\sum_{p\le X}\chi(p)\right\|_{p_k}
 \ \ge\ \sqrt{\frac{X}{\log X}}\left(
  \frac{\sqrt{h_k}}{(k!)^{1/(2k)}}-o_{k,\delta}(1)\right).
$$

The estimate for $T_\chi$ has prefactor $\sqrt{X\log X}$. The diagonal argument above still works with the smooth plateau of §12. [CountFractional.lean](../ProofNotes/CountFractional.lean) keeps the plateau fixed and applies the finite Minkowski inequality to absorb the $O(\sqrt X)$ error.

## The same large characters in a block

For $X^{2/3+\delta}\le Q\le X/2$ fix either parity and sum over primitive characters of conductor in $(Q,2Q]$. Let $m_\chi$ and $M_\chi$ denote the least and greatest of $|A_\chi|,|T_\chi|,|U_\chi|$. The first moments satisfy

$$
 \sqrt{X\log X}\ll_\delta Q^{-2}\sum_\chi m_\chi
 \le Q^{-2}\sum_\chi M_\chi\ll_\delta\sqrt{X\log X}.
$$

In fact at least $c_\delta Q^2$ of these characters satisfy all three conditions
$$
 m_\chi\ge c_\delta\sqrt{X\log X},\qquad
 |A_\chi-T_\chi|\le C_\delta\sqrt X,\qquad
 |U_\chi-T_\chi|\le C_\delta\sqrt X.
$$

Here is the estimate behind the simultaneous assertion. For $1\le n\le X$,
$$
 \log^2(X/n)\le 16\sqrt{X/n}
 \le 32\sqrt X\,(\sqrt n-\sqrt{n-1}).
$$
Summing even over all integers bounds $\sum_{p\le X}\log^2(X/p)$ by $32X$. For $Q^2\ge X$ the large sieve then gives
$$
 \sum_\chi |U_\chi-T_\chi|^2\le 1408\, Q^2 X.
$$

Cauchy–Schwarz and the estimate on the higher powers give $\sum_\chi (M_\chi-m_\chi)\ll Q^2\sqrt X$. Thus Corollary 12.2 supplies the lower bound for the mean of $m_\chi$ and the upper bound for the mean of $M_\chi$. The second moment of $m_\chi$ is bounded by that of $A_\chi$, so a positive proportion has large minimum. Discarding characters with $|U_\chi-T_\chi|>C_\delta\sqrt X$ for a sufficiently large fixed $C_\delta$ proves the assertion. See [CountBlock.lean](../ProofNotes/CountBlock.lean), especially `discrepancy_second`, `first_joint` and `joint_approximation`.

## Smaller exceptional sets from nonvanishing

All the arguments above use the direct method and the ordinary prime number theorem in Mathlib. They are independent of half-plane nonvanishing. The [alternative proof](../ProofNotes/CountTwists.lean) starts from `UniformTwists`. For the common set, it gives the bound $X^\nu(1+P^2/Q)$ in the range of Theorem 1.3. With $s=\eta+c<1/6$ in the prescribed version, the exponent becomes $3\eta+2c+\nu$. In particular, at most $X^\xi$ exceptions suffice with $\eta=c=\min(\xi/6,1/18)$.

[LocalMain.lean](../ProofNotes/LocalMain.lean) supplies this input from the included nonvanishing proof. See also the [interval version](interval-counts.md), which uses the same input.

[A refinement of the last comparison in §9](sparse-sets.md) removes the additive one, obtains a power saving and allows arbitrary probabilities on the moduli.

## Scope and verification

These are additional consequences of the method. No claim of historical priority is intended. OpenAI Codex (GPT-6) developed and checked these proofs while reviewing the normalization in §1. The [instructions for reproducing the audit](exponential-law.md#reproduction-on-this-branch) use Lean 4.37.1. The 21 targets in the [original comparison](https://github.com/Vulkin-prog/prime-variance-lean/tree/ee507c1dca1c2d8ad825ade691d9069d1abea1ce) remain unchanged.
