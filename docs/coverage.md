# Coverage of the original paper

Numbering follows the [published v1](https://doi.org/10.5281/zenodo.25442185). A reduction that assumes an estimate is counted separately from a proof of the estimate. The four support propositions and four lemmas are tracked alongside the five theorems and two corollaries.

| Result | Claim | Status |
| --- | --- | --- |
| Theorem 1.1 | Lower bound at one modulus | Exact change of centre proved. Main lower bound open |
| Theorem 1.2 | Primitive characters of either parity | Open |
| Theorem 1.3 | Exceptional moduli | Open |
| Corollary 1.4 | Positive bound below the two-thirds threshold | Open |
| Theorem 1.5 | Short interval variance | Open |
| Proposition 2.1 | Mixed moment | Open |
| Proposition 2.2 | Test function cost | Open |
| Lemma 4.1 | Large sieve | Open |
| Lemma 5.1 | Paired moment | Open |
| Lemma 6.1 | Character sums over reduced fractions | Open |
| Proposition 8.1 | Exceptional set estimate | Open |
| Lemma 10.1 | Hybrid short moment | Open |
| Theorem 12.1 | Fractional moments | Open |
| Corollary 12.2 | First moments | Open |
| Proposition 12.3 | Gaussian moments | Open |

## Conventions

All declarations below are in the namespace PrimeVariance. The positive integer modulus is the first argument of V. The sum runs over the units of ZMod q. The sharp cutoff includes all positive integers at most the floor of a real X. The interval convention is $(X,X+Z]$.

* [Variance.lean](../PrimeVariance/Variance.lean) proves sum_classMass, variance_eq, varianceAt_eq, shift_to_X and V_le_shift. The last two give the exact relation and the one-way implication used in Theorem 1.1.
