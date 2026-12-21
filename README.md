# Prime variance at individual moduli

A Lean formalization of [Lower bounds for the variance of primes at individual moduli](https://doi.org/10.5281/zenodo.25442185) by Brice Pouly, [Hexagon 2612.04736v1](https://hexagonmath.org/2612.04736v1).

**All 15 numbered statements of v1 are proved in Lean.** Fourteen have proofs independent of GRH. Theorem 1.5 has been reduced to the ordinary prime number theorem in short intervals, which is also proved here using the zeta case of verified nonvanishing. See [coverage and proof dependencies](docs/coverage.md). Review and preparation for a single Palomar record are in progress. No submission has been made.

## Build

Lean **4.37.1** and Mathlib **v4.37.1** are pinned. With elan installed, run

    lake exe cache get
    ./scripts/check.sh

The check builds [PrimeResults.lean](PrimeResults.lean) and audits the dependencies of every declaration in [scripts/Audit.lean](scripts/Audit.lean). It fails on missing output or axioms outside the standard list of propext, Classical.choice and Quot.sound.

For a faster build of the arithmetic arguments alone, run **lake build PrimeVariance**. A full build also checks 802 modules in [AffineGRH](AffineGRH), carried over from the [Elliott proof](https://github.com/Vulkin-prog/affine-elliott-lean/tree/0ab1014590b54c25ad1ccee5bb29ad43281ac785/AffineGRH). The full proof of nonvanishing can take several hours on a small computer. No precompiled proof objects from that repository are required.

## Results

**[Corollary 12.2](PrimeVariance/FirstMoment.lean) is proved.** For $X^{2/3+\delta}\le Q\le X/2$ and $\|f\|_2>0$, the first moment on $(Q,2Q]$ divided by $Q^2$ has order $\sqrt{X\log X}$. For either parity, at least $c Q^2$ of the absolute values reach $c\sqrt{X\log X}$.

**[Theorem 12.1](PrimeVariance/Fractional.lean) is proved.** For $k\ge 2$ and $h_k(\log q/\log X)\ge\delta>0$ the lower bound holds with exponent $2k/(2k-1)$ and coefficient $\sqrt{h_k}/(k!)^{1/(2k)}$, uniformly in both primitive parity families.

**[Proposition 12.3](PrimeVariance/MomentLimit.lean) is proved.** For every fixed $k\ge 1$ the $2k$-th moment of the smooth test, divided by $(XH)^k$, tends uniformly to $k!\,\|w\|_2^{2k}\|\Phi\|_2^{2k}$ in the stated range and for both parities. The proof uses the classical zero-free line and requires no half-plane nonvanishing theorem.

**[Theorem 1.3](PrimeVariance/Exceptional.lean) and [Corollary 1.4](PrimeVariance/NearThreshold.lean) are proved.** For $0<\eta\le1/18$ the bound $V(X,q)\ge(\eta/2)X\log X$ holds for $X^{2/3-\eta}\le q\le X$ with at most $X^{7\eta}$ exceptions for all sufficiently large $X$.

**[Proposition 8.1](PrimeVariance/ExceptionalMixed.lean) is proved.** Both counts follow from the bound $X^\nu(1+P^2/Q)$, with the same exceptional set for both parities throughout $Q\le q\le X$.

**[Theorem 1.3 and Corollary 1.4](PrimeVariance/DirectVariance.lean) and [Proposition 8.1](PrimeVariance/DirectExceptional.lean) also have direct proofs.** The count in (1.8) improves to $X^{\max(2v-1/2,4v-6/5)+\nu}$, strictly better at every interior point $1/3<v<2/5$. The argument uses the ordinary prime number theorem for the variance and a [fourth-thirds moment](PrimeVariance/PrimeMoment.lean) for the exceptional count. It requires no zero-density theorem or zero-free half-plane for Dirichlet series. [The derivation](docs/changes.md) distinguishes this improvement from the stronger count using nonvanishing.

[PrimeResults.lean](PrimeResults.lean) discharges the analytic hypothesis using **New.grh**. The resulting theorems have no assumption of Dirichlet GRH or any other unproved prime estimate. The proof of the mixed moment differs from the original argument in the article. The estimates and the deduction from nonvanishing are available separately in the smaller libraries.

**[Proposition 2.1](PrimeVariance/DirectMixed.lean) also has a direct proof.** Vaughan’s identity, Pólya–Vinogradov, and the two large sieves yield every saving $\kappa<\lambda/16$ in the exponent. The direct proof uses no zero estimates for Dirichlet series.

**[Theorems 1.1 and 1.2](PrimeVariance/DirectLower.lean) have direct proofs.** The evaluation of the diagonal needs only [the ordinary prime number theorem](PrimeVariance/OrdinaryPNT.lean). [The mixed estimate](PrimeVariance/MixedMoment.lean) gives a saving of any power below the slack in the band. [PrimeBridge.lean](PrimeBridge.lean) gives a separate route from Dirichlet nonvanishing to uniform prime estimates. [Hybrid.lean](PrimeVariance/Hybrid.lean) uses them to obtain the first term alone in Lemma 10.1.

**[Lemma 10.1](PrimeVariance/DirectHybrid.lean) has a direct proof.** A discrete hybrid large sieve, Poisson summation, the fivefold Heath-Brown identity and a finite Fejér cutoff give the three terms in the paper. The result is uniform over subfamilies, includes both endpoints of the conductor band and holds for arbitrary complex weights of bounded variation.

**[Theorem 1.5](PrimeVariance/StripLower.lean) is proved for both the class variance and each available primitive parity.** The [direct mixed estimate](PrimeVariance/StripMixed.lean) gives any exponent below $\lambda/3$ without zero estimates. The [only prime input](PrimeVariance/StripDiagonal.lean) in the final step concerns unweighted increments in $(X,X+Z]$. The [proof of that input](PrimeBridge/Zeta.lean) uses nonvanishing for the zeta function alone. A separate [argument using all Dirichlet characters](PrimeVariance/Short.lean) proves the lower bound with coefficient $\frac32\log(q/(XZ)^{1/3})$ for $(XZ)^{1/3} X^\delta\le q\le Z\le X$. It is uniform in the origin of the interval inside $[0,2X]$. The [translated test cost](PrimeVariance/ShiftCost.lean) itself needs no hypothesis on primes.

**Proposition 2.2 is proved.** [The cost of the test](PrimeVariance/Cost.lean) is bounded by $XH_I\|\Phi\|_2^2 + X^{1-\lambda+\varepsilon}$ for every fixed $\varepsilon>0$ and all sufficiently large $X$, uniformly on the full band of §2. The same estimate holds for arbitrary squarefree subsets, with the corresponding mass. Lemma 6.1 supplies the second moment bound.

**Lemma 4.1 is proved.** [The large sieve](PrimeVariance/LargeSieve.lean) holds with constant $28M+16 S^2 e$ for both the operator and its adjoint. The proof uses a finite Fourier grid and primitive Gauss sums.

**Lemma 5.1 is proved.** [The paired moment estimate](PrimeVariance/Paired.lean) applies to all positive lengths and all Schwartz weights. The argument allows the dual scale to vary with the conductor.

**Lemma 6.1 is proved.** [The proof](PrimeVariance/FractionMoment.lean) gives a finite bound with explicit constant before normalisation. The total error is at most $2UJ\tau(q)\sum_x |c_x|^2$ for the sum over primitive characters of either parity. A geometric count handles both signs in one interval. The [derivation](docs/changes.md) explains the improvement over the dyadic estimate in §6.

[Variance.lean](PrimeVariance/Variance.lean) defines the sum of squares around the empirical mean. For any real weights on a finite set of integers, it proves the exact cost of moving the centre. In the case of the paper, the additional term for centring at $X/\varphi(q)$ is $(X-\psi_q(X))^2/\varphi(q)$.

[Character.lean](PrimeVariance/Character.lean) proves Parseval with the principal character removed, and [Primitive.lean](PrimeVariance/Primitive.lean) proves the exact conductor and parity projection in (3.1).

[The mass of the closed band](PrimeVariance/BandError.lean) differs from its logarithmic width by a bounded amount. The proof uses a finite convolution identity.

[Coverage](docs/coverage.md) tracks which results are proved and which analytic inputs each proof uses. [Research notes](docs/changes.md) record changes to arguments, corrections and obstacles relative to the published version.

The Lean development and documentation are licensed under [Apache 2.0](LICENSE). See [NOTICE](NOTICE) for attribution. The [published paper](https://doi.org/10.5281/zenodo.25442185) has its own CC BY 4.0 licence.
