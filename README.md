# Lower bounds for the variance of primes at individual moduli

**Proof notes.** This branch supplements the [version selected for the single comparison](https://github.com/Vulkin-prog/prime-variance-lean/tree/ee507c1dca1c2d8ad825ade691d9069d1abea1ce). The 21 targets below are unchanged.

* [A wider band in §11](docs/interval-pairing.md). At $X^{4/5}\le q\le Z\le X$ the factor $3/2$ follows from the ordinary short prime count alone. There is also a gain below $X^{4/5}$. The mixed estimate needs no prime count.
* [From (9.1) to Proposition 8.1](docs/density-route.md). A smooth cutoff takes the exact sharp values at all integers. The resulting bounds hold for every prefix at once. The proof isolates the density input and recovers the published exponent $E(v)$.
* [Explicit first moment and proportion at a single modulus](docs/endpoint-constants.md) for Corollary 12.2. For $0<\rho\le1$, if $X/(\log X)^{1-\rho}\le q\le X$ and $q\not\equiv2\bmod4$, the normalized first moment is at least $\sqrt\rho/12$. A fraction at least $\rho^2/1024$ of either primitive parity reaches $1/8$.
* [How many prime weights can share the same characters?](docs/weight-lists.md) A list of size $\delta(\log X)^2$ is admissible. For the larger family of complex perturbations with coefficient norm at most one, the exponent two is optimal.
* [A conductor sieve for Corollary 12.2](docs/conductor-sieve.md) gives a first moment at **every** eligible primitive modulus in a logarithmic range, for the weight $f$ in the paper. A common set of characters works for a growing list of prime weights.
* [First moments at a single modulus](docs/first-individual.md) for all three prime sums on the same characters. The lower bound (12.1) extends to the nonprincipal characters of either parity, including at $q\equiv 2\bmod 4$.
* [Asymptotic formulas near the length of the interval](docs/endpoints.md) for all moduli in a logarithmic range, with separate bounds at each primitive parity.
* [Sparse sets and weights on the moduli](docs/sparse-sets.md) with a power saving for the final comparison of §9 and lower bounds on arbitrary subsets. The direct sieve and the argument through nonvanishing give the same leading coefficient for sets of at least $\sqrt X$ moduli above $\sqrt X$.
* [The pair formula in §1](docs/pairs.md) and a matching asymptotic near the upper endpoint for all three variances, with a proof of the required bound on prime pairs.
* [Counting primes with weight one](docs/prime-counts.md) at individual moduli, outside a common exceptional set in §1 and in the fractional moments of §12. In each block a positive proportion of the characters give large sums in all three normalizations.
* [Moving intervals](docs/interval-counts.md) for ordinary prime counts, with an elementary bound on the proper prime powers in each interval.
* [Two-sided estimate for Proposition 2.2](docs/sharp-moment.md) with a formula for the main term on any subset of the band.
* [Translated test in §11](docs/translated-sampling.md) with one power margin.
* [Number of primitive characters in §3 and Corollary 12.2](docs/parity-count.md) with optimal constants at a single modulus and an explicit error on a dyadic block.
* [Exponential limit after Proposition 12.3](docs/exponential-law.md) for the normalized square of the test.

**[Brice Pouly](https://orcid.org/0009-0008-8491-2467)** · [Paper, first edition](https://doi.org/10.5281/zenodo.25442185) · [Hexagon 2612.04736v1](https://hexagonmath.org/2612.04736v1) · **Lean 4.37.1**

At a modulus of size $X^{3/4}$, a residue class has room for about $X^{1/4}$ integers. Could the prime weights in the reduced classes be almost equal? Theorem 1.1 rules this out. Their sum of squared deviations from the observed mean is at least $(1/8-o(1))X\log X$ at every such modulus.

More generally, put $\psi(X;q,a)=\sum_{n\le X,\ n\equiv a\bmod q}\Lambda(n)$, with $\Lambda$ the von Mangoldt function. Write $\overline\psi$ for the mean over the units modulo $q$. For fixed $0<\delta<1/3$, uniformly for $X^{2/3+\delta}\le q\le X$,

$$
V(X,q)=\sum_{a\bmod q}^{*}|\psi(X;q,a)-\overline\psi|^2
\ \ge\ X\log(q^{3/2}/X)-o_\delta(X\log X).
$$

The bound also holds with centre $X/\varphi(q)$. The proof tests the prime weights against Ramanujan sums with periods between $X/q$ and $\sqrt q$, leaving small power margins at each end. The logarithmic width of that band gives the coefficient. At a fixed parity one can retain just the characters of exact conductor $q$, with a probability average on that family.

## What is checked

**All 15 numbered results are proved.** One [Comparator configuration](comparator.json) selects 21 theorems covering all 15 numbered statements, the bound for zeros in equation (7.3) and five extensions. The [specification](VarianceChallenge.lean) imports only Mathlib. Its 21 proof placeholders identify the claims to compare. The [solution](VarianceSolution.lean) repeats the definitions and statements, with the proof library imported privately. It supplies every proof. Only `propext`, `Classical.choice` and `Quot.sound` are permitted.

| Paper | Results selected for comparison |
|---|---|
| [§1](docs/proof-map.md#individual-moduli) | Variance at both centres, individual primitive families, exceptional moduli, behaviour below the two-thirds threshold and differences at fixed endpoints |
| [§§2–8](docs/proof-map.md#the-test-and-the-sieves) | Mixed moment, test cost, a large sieve and its adjoint, a paired moment, the second moment over fractions and the mixed estimate outside an exceptional set |
| [§7](docs/proof-map.md#zeros-of-a-single-character) | Summability with multiplicities and a lower bound for the squared zero sum, separately in each primitive parity family |
| [§§10–11](docs/proof-map.md#intervals) | Hybrid first moment and the short interval argument |
| [§12](docs/proof-map.md#lower-moments) | Fractional moments at a single conductor, first moment and count of large values in a block, all even moments of the smooth test |

The [statement map](docs/proof-map.md) gives the ranges, conventions and exact scope of the comparison. The [library guide](docs/coverage.md) traces the proofs, and the [research notes](docs/changes.md) document corrections and changes to the arguments.

### How many moduli can be exceptional?

For $X^{1/2+\delta}\le Q\le X$ and $(X/Q)X^\delta\le P\le X^{1/2-\delta}$, one may replace the logarithm in the lower bound by $\log(PQ/X)$, with a loss $\varepsilon\log X$ inside the bracket. The guarantee extends over $Q\le q\le X$ outside one exceptional set. The same set works for the weighted primitive estimates with a fixed function $f$ of bounded variation.

* The direct proof gives at most $PX^\nu$ exceptions for every fixed $\nu>0$. When $P\le X^v$ and $1/3\le v\le2/5$, it also gives $X^{F(v)+\nu}$, where $F(v)=\max(2v-1/2,4v-6/5)$. This improves the exponent of the paper strictly in the interior.
* A proof using verified nonvanishing gives at most $X^\nu(1+P^2/Q)$ exceptions. For instance, fix $\eta\ge0$, $c>0$ with $\eta+c<1/6$. On $X^{2/3-\eta}\le q\le X$, at most $X^{3\eta+2c+\nu}$ moduli fail $V(X,q)\ge cX\log X$ for all sufficiently large $X$.

### What the auxiliary estimates say

The weights $f$ are fixed complex functions of bounded variation on $[0,2]$, or on $[0,1]$ in short intervals, sampled on the designated interval only. The primitive averages are taken at $q\not\equiv2\bmod4$, separately for $\chi(-1)=1$ and $-1$. The unit variance has no parity restriction. All small power losses are fixed before the large scale tends to infinity.

**Testing on a band.** Take a smooth cutoff times a linear combination of Ramanujan sums at squarefree periods $\ell$, with coefficients bounded by $(\log X)^3/\ell$. For a band inside $[(X/q)X^\lambda,\sqrt q X^{-\lambda}]$, Proposition 2.1 shows that averaging the mixed product over a primitive family retains its integer diagonal up to a power saving. The normalization is $1/q$, with the family size divided by $q$ multiplying the diagonal. The direct proof permits every saving below $\lambda/16$. For the particular coefficients $\mu(\ell)/\varphi(\ell)$, Proposition 2.2 bounds the probability mean square of the test by $X$ times the square of the cutoff norm times the sum of $1/\varphi(\ell)$ over the band, up to $o(X\log X)$. This allows the upper endpoint $\sqrt X X^{-\lambda}$. Proposition 8.1 controls the mixed moment for one fixed sequence across the moduli outside an exceptional set, with the direct counts above.

**Three estimates for characters.** Lemma 4.1 controls the sum of squared character sums at conductors $sa$, $s\le2S$ and $a\mid e$. For length $M\ge1$ it gives $28M+16S^2 e$ times the squared coefficient norm, also for the adjoint. Lemma 5.1 controls a polynomial multiplied by a smooth character sum of any length $H>0$. It sums the squared product over the family before taking a square root and retains the coefficient norm. Lemma 6.1 estimates the probability mean square of a polynomial in distinct positive fractions that are units modulo $q$. With numerators at most $U$ and denominators at most $J$, the error is at most $UJq^{-1+\varepsilon}$ times the squared coefficient norm. It also guarantees nonempty families for sufficiently large eligible moduli.

**Zeros of one character.** At $X=q^u$ with $1\le u\le3/2-\delta$, the mean square of the weighted sum of nontrivial zeros in (7.3) is at least $((3/2-u)\|F\|_2^2-o(1))\log q$. This proof uses [the explicit formula](Zeta23/ThmE/MainChi.lean) for each character and [Theorem 1.2](PrimeVariance/DirectLower.lean), independently of GRH. The [source notes](THIRD_PARTY/zeta23/CHANGES.md) identify the port of Zeta23.

**Below the two-thirds threshold.** Corollary 1.4 gives some $\eta,c>0$ with at most $X^{1/6+\xi}$ failures for any $\xi>0$. The direct estimate for prescribed $\eta,c$ uses the smaller of $1/3+s$ and $F(1/3+s)$, with $s=\eta+c<1/6$, plus any positive loss. The proof uses a fourth moment in place of the density argument of §9.

**Short intervals.** For $R=\max(X^{3/5},(XZ)^{1/3})$ and $RX^\delta\le q\le Z\le X$, Theorem 1.5 gives $Z\|f\|_2^2\log(q/R)-o(Z\log X)$ for both the class variance and the primitive mean square on $(X,X+Z]$. The extension allows any interval of length $Z$ inside $[0,2X]$, replaces $R$ by $(XZ)^{1/3}$ and multiplies the logarithm by $3/2$. Lemma 10.1 bounds the first absolute moment of twisted sums on the original interval for nonprincipal primitive characters of conductor $sa$ with $S\le s\le2S$ and $Sa\le X^2$. Writing $D=S^2a$, the three terms are $D\sqrt X$, $\sqrt D X^{4/5}\sqrt{Z/X}$ and $Z$, up to a weight factor and an arbitrarily small power of $X$.

**Moments.** Proposition 12.3 evaluates the even moments of the smooth test on a band of logarithmic width $H$. In the stated range the $2k$-th moment divided by $(XH)^k$ tends to $k!$ times the product of the two squared cutoff norms raised to $k$. Theorem 12.1 gives a lower bound for the $2k/(2k-1)$ norm of the twisted prime sum, for fixed $k\ge2$ and $h=((1+1/k)\log q/\log X-1)/2\ge\delta>0$ with $q\le X$. Its leading coefficient on the scale $\sqrt{X\log X}$ is $\sqrt h\,\|f\|_2/(k!)^{1/(2k)}$. Corollary 12.2 gives a first absolute moment of order $Q^2\sqrt{X\log X}$ over $Q<q\le2Q$ when $X^{2/3+\delta}\le Q\le X/2$ and $\|f\|_2>0$. At least $cQ^2$ of the absolute values reach $c\sqrt{X\log X}$.

### Which proofs use nonvanishing?

Fourteen of the fifteen numbered results, including the individual lower bound, have proofs independent of the half-plane nonvanishing theorem `New.grh`. For Theorem 1.5 the final diagonal needs a prime count in short intervals. The library [derives this count](PrimeBridge/Zeta.lean) using just the zeta case of `New.grh`, and [proves the implication](PrimeVariance/StripLower.lean) from the short interval prime number theorem separately. This differs from the argument for the count cited in the paper.

Three of the five extensions use the full Dirichlet estimate. They give the smaller exceptional set, its consequence for a prescribed coefficient and a stronger lower bound for moving intervals. **No comparison target assumes GRH.** The included proof of nonvanishing comes from the [Elliott development](https://github.com/Vulkin-prog/affine-elliott-lean/tree/0ab1014590b54c25ad1ccee5bb29ad43281ac785). The proofs here require neither Elliott's nor Chowla's conjecture.

## Reproduce the checks

With elan, Git and Python 3 installed, run the following in the repository root.

    lake exe cache get
    ./scripts/check.sh
    python3 scripts/routes.py

The default build includes the proofs. The check script tests the separate specification and inspects 605 declarations for unexpected axioms. The Python script follows the compiled dependencies of the 21 targets and reports which route each uses. For a separate kernel comparison in a fresh checkout, use `lake comparator` on Linux with bubblewrap available. Allow several hours and ample disk space for the full build and replay. The smaller target `lake build PrimeVariance` omits the final composition with `New.grh`.

The repository pins Lean **4.37.1** and Mathlib **v4.37.1**. The audited version of the paper is the public PDF with SHA-256 `981f8b3803a1526e608da13a029c9e6295448ff171f4d2e7d7247eedab1231d9`.

## Credits and licence

Brice Pouly is the author of the paper and the owner of the formalization project. He selected the paper and specified the verification goals. OpenAI Codex (GPT-6) developed and checked the Lean proofs, adapted earlier work, derived the extensions and prepared the documentation. The alignment checks were performed by the same agent. No independent human review or claim of priority for the extensions is implied.

See [formalization.yaml](formalization.yaml) for sources, related work and automation, and [NOTICE](NOTICE) for the attributions. The Lean development and documentation use [Apache 2.0](LICENSE). The paper has a separate CC BY 4.0 licence.
