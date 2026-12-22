# The law of the test after Proposition 12.3

For the unnumbered example in §12 of [Brice Pouly’s paper](https://doi.org/10.5281/zenodo.25442185), [ExponentialLaw.lean](../ProofNotes/ExponentialLaw.lean) proves weak convergence of probability measures on $\mathbb R$. Proposition 12.3 is already a target of the [single comparison](https://github.com/Vulkin-prog/prime-variance-lean/tree/ee507c1dca1c2d8ad825ade691d9069d1abea1ce). This note supplies the subsequent probabilistic deduction separately.

Choose $X_i\to\infty$ and positive integers $q_i\le X_i$ with $q_i\not\equiv2\bmod4$ and $\log q_i/\log X_i\to1$. Write $L=\log X$, $Y=X/q$ and
$$
H=\sqrt{L(1+\log Y)}.
$$
Fix nonzero smooth weights $w,\Phi$ compactly supported in $(0,1)$ and $(0,2)$ respectively. Use the smooth band (12.2) of the paper. For each index take a uniform primitive character of the chosen parity modulo $q_i$. Then
$$
\frac{|B_\chi|^2}{XH\|w\|_2^2\|\Phi\|_2^2}
\quad\Longrightarrow\quad
\mathrm{Exp}(1).
$$
The limit has density $e^{-t}$ on $t>0$. The choice of parity may vary with the index. This result is about the Ramanujan test $B_\chi$ alone. The transfer to primes in Theorem 12.1 is an inequality for moments.

## Checking the range

Fix $k\ge1$ and put $V=\log Y$. Eventually $1+V\le L/(8(k+1))^2$. Thus
$$
L^{1/4}\le H,\qquad V\le H\le L/(8(k+1)),\qquad
k(V+2H)\le\log q-L/4.
$$
This verifies the parameters $C=1$ and $\lambda=1/4$ at every fixed order. The threshold may depend on $k$. The proof uses the eventual nonemptiness of both parity families. The default mass at zero in the definition of the empirical law on an empty family has no effect on the limit.

## From the moments to the law

[MomentMethod.lean](../ProofNotes/MomentMethod.lean) derives a general implication using Mathlib's Taylor estimate and Lévy convergence theorem. Suppose the ordinary and absolute moments of each fixed order $k$ converge to $k!$. These are the moments of the exponential law, by the gamma integral. For nonnegative variables the two moment conditions agree.

At zero the derivatives of the characteristic functions converge in all orders. To move from $a$ to $a+t$, where $0<t<1/2$, Taylor expand the derivative of fixed order $k$ through degree $n$. The remainder has absolute value at most
$$
\mathbb E |W|^{n+k+1}\frac{t^{n+1}}{n!}.
$$
For fixed $n$, the limit of this upper bound is at most $2^{k+1}(k+1)!(2t)^n$. Choose $n$ first, then take the sequence index sufficiently large. This proves convergence of every derivative at the next point. Finitely many such steps reach any positive argument and complex conjugation gives the characteristic function at negative arguments. Lévy’s theorem now applies.

The Lean declarations are **PrimeVariance.Law.FactorialLimit.tendsto**, **PrimeVariance.Gaussian.limit_distribution** and **PrimeVariance.Gaussian.exponential_example**. The first is a criterion for measures, the second is valid in every band eventually admissible at every fixed order, and the third verifies the example with the stated width.

## Reproduction on this branch

For the complete check, including the composition with half-plane nonvanishing, use Lean 4.37.1 in the repository root.

    lake exe cache get
    lake build PrimeResults
    lake env python3 scripts/check_proof_notes.py

For the 842 proofs and implications that can be compiled without `PrimeResults` use the shorter build below. The switch omits just the nineteen final applications in [LocalMain.lean](../ProofNotes/LocalMain.lean), [JointMain.lean](../ProofNotes/JointMain.lean) and [WindowZeta.lean](../ProofNotes/WindowZeta.lean).

    lake exe cache get
    lake build PrimeVariance.ShiftCost PrimeVariance.MomentLimit PrimeVariance.ConductorDensity PrimeVariance.Cost PrimeVariance.PrimeDivisors PrimeVariance.BandError PrimeVariance.DirectLower PrimeVariance.Tradeoff PrimeVariance.Fractional PrimeVariance.FirstMoment PrimeVariance.Short PrimeVariance.Variance PrimeVariance.WeightBound PrimeVariance.Count PrimeVariance.Divisors PrimeVariance.StripDiagonal PrimeVariance.DirectVariance PrimeVariance.Subpower
    lake env python3 scripts/check_proof_notes.py --without-composition

In the complete check the script compiles all the files in [ProofNotes](../ProofNotes) in a temporary directory, then checks the axioms of all 861 theorems. They cover the distributional limit, [counting by parity](parity-count.md), the [translated test](translated-sampling.md), the [main term on sharp bands](sharp-moment.md), [ordinary prime counts](prime-counts.md), [moving intervals](interval-counts.md), the [pair expansion](pairs.md), [arbitrary sets of moduli](sparse-sets.md), [the upper endpoint in moving intervals](endpoints.md), [the first moment at a single modulus](first-individual.md), [the conductor sieve](conductor-sieve.md), [simultaneous perturbations](weight-lists.md) and [explicit constants](endpoint-constants.md). The only permitted axioms are propext, Classical.choice and Quot.sound. OpenAI Codex (GPT-6) developed and checked these proofs.
