# Prime variance at individual moduli

A Lean formalization of [Lower bounds for the variance of primes at individual moduli](https://doi.org/10.5281/zenodo.25442185) by Brice Pouly, [Hexagon 2612.04736v1](https://hexagonmath.org/2612.04736v1).

**Work in progress.** The target is a single Palomar record covering this paper. No submission has been made.

## Build

Lean **4.37.1** and Mathlib **v4.37.1** are pinned. With elan installed, run

    lake exe cache get
    ./scripts/check.sh

The check builds the library and prints the axioms of selected results.

## Results

**[Theorem 1.1](PrimeVariance/Individual.lean), [Theorem 1.2](PrimeVariance/Conductor.lean), Proposition 2.1 and Lemma 10.1 have proofs under an explicit analytic hypothesis.** [The mixed estimate](PrimeVariance/MixedMoment.lean) gives a saving of any power below the slack in the band. [PrimeBridge.lean](PrimeBridge.lean) gives a separate route from Dirichlet nonvanishing to uniform prime estimates. [Hybrid.lean](PrimeVariance/Hybrid.lean) uses them to obtain the first term alone in Lemma 10.1.

**[Theorem 1.5](PrimeVariance/Short.lean) follows from the same analytic hypothesis.** The new argument also proves the lower bound with coefficient $\frac32\log(q/(XZ)^{1/3})$ for $(XZ)^{1/3} X^\delta\le q\le Z\le X$. It is uniform in the origin of the interval inside $[0,2X]$. The [translated test cost](PrimeVariance/ShiftCost.lean) itself needs no hypothesis on primes.

**Proposition 2.2 is proved.** [The cost of the test](PrimeVariance/Cost.lean) is bounded by $XH_I\|\Phi\|_2^2 + X^{1-\lambda+\varepsilon}$ for every fixed $\varepsilon>0$ and all sufficiently large $X$, uniformly on the full band of §2. The same estimate holds for arbitrary squarefree subsets, with the corresponding mass. Lemma 6.1 supplies the second moment bound.

**Lemma 4.1 is proved.** [The large sieve](PrimeVariance/LargeSieve.lean) holds with constant $28M+16 S^2 e$ for both the operator and its adjoint. The proof uses a finite Fourier grid and primitive Gauss sums.

**Lemma 5.1 is proved.** [The paired moment estimate](PrimeVariance/Paired.lean) applies to all positive lengths and all Schwartz weights. The argument allows the dual scale to vary with the conductor.

**Lemma 6.1 is proved.** [The proof](PrimeVariance/FractionMoment.lean) gives a finite bound with explicit constant before normalisation. The total error is at most $2UJ\tau(q)\sum_x |c_x|^2$ for the sum over primitive characters of either parity. A geometric count handles both signs in one interval. The [derivation](docs/changes.md) explains the improvement over the dyadic estimate in §6.

[Variance.lean](PrimeVariance/Variance.lean) defines the sum of squares around the empirical mean. For any real weights on a finite set of integers, it proves the exact cost of moving the centre. In the case of the paper, the additional term for centring at $X/\varphi(q)$ is $(X-\psi_q(X))^2/\varphi(q)$.

[Character.lean](PrimeVariance/Character.lean) proves Parseval with the principal character removed, and [Primitive.lean](PrimeVariance/Primitive.lean) proves the exact conductor and parity projection in (3.1).

[The mass of the closed band](PrimeVariance/BandError.lean) differs from its logarithmic width by a bounded amount. The proof uses a finite convolution identity.

[Coverage](docs/coverage.md) tracks which results are proved and which analytical inputs are still needed. [Research notes](docs/changes.md) record changes to arguments, corrections and obstacles relative to the published version.

The Lean development and documentation are licensed under [Apache 2.0](LICENSE). See [NOTICE](NOTICE) for attribution. The [published paper](https://doi.org/10.5281/zenodo.25442185) has its own CC BY 4.0 licence.
