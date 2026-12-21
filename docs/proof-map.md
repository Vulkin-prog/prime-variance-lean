# From the paper to the twenty-one comparison targets

The table follows the numbering of [the first edition](https://doi.org/10.5281/zenodo.25442185). Each name links to the claim in [VarianceChallenge.lean](../VarianceChallenge.lean). The [solution](../VarianceSolution.lean) supplies a proof of each claim in the namespace `PrimeVariance.Registration`. The sole [configuration](../comparator.json) includes every row, including the five marked as extensions. The final column records the use of half-plane nonvanishing in the proof chosen for this comparison.

| Source | Target | Main argument | Input |
|---|---|---|---|
| Theorem 1.1 | [individual](../VarianceChallenge.lean#L37) | [Transfer from primitive families](../PrimeVariance/DirectLower.lean) | Direct |
| Theorem 1.2 | [primitiveParity](../VarianceChallenge.lean#L67) | [Optimise the band](../PrimeVariance/DirectPrimitive.lean) | Direct |
| Theorem 1.3 | [exceptions](../VarianceChallenge.lean#L99) | [One set for the two inequalities](../PrimeVariance/DirectVariance.lean) | Direct |
| Corollary 1.4 | [nearThreshold](../VarianceChallenge.lean#L111) | [Choose the lower endpoint](../PrimeVariance/DirectVariance.lean) | Direct |
| Theorem 1.5 | [shortIntervals](../VarianceChallenge.lean#L139) | [Translated test](../PrimeVariance/StripLower.lean) and [ordinary prime count](../PrimeBridge/Zeta.lean) | Zeta |
| Proposition 2.1 | [mixedMoment](../VarianceChallenge.lean#L182) | [Individual mixed moment](../PrimeVariance/DirectMixed.lean) | Direct |
| Proposition 2.2 | [testCost](../VarianceChallenge.lean#L189) | [Second moment of the test](../PrimeVariance/Cost.lean) | Direct |
| Lemma 4.1 | [fixedFactor](../VarianceChallenge.lean#L204) | [Primitive large sieve](../PrimeVariance/LargeSieve.lean) | Direct |
| Lemma 5.1 | [paired](../VarianceChallenge.lean#L213) | [Short sum paired with a polynomial](../PrimeVariance/Paired.lean) | Direct |
| Lemma 6.1 | [fractions](../VarianceChallenge.lean#L223) | [Gram matrix on fractions](../PrimeVariance/FractionMoment.lean) | Direct |
| Equation (7.3) | [spectral](../VarianceChallenge.lean#L238) | [Explicit formula for a translated weight](../PrimeSpectral/Main.lean) | Direct |
| Proposition 8.1 | [mixedExceptions](../VarianceChallenge.lean#L246) | [Uniform exceptional estimate](../PrimeVariance/DirectExceptional.lean) | Direct |
| Lemma 10.1 | [hybrid](../VarianceChallenge.lean#L254) | [Three-term first moment](../PrimeVariance/DirectHybrid.lean) | Direct |
| Theorem 12.1 | [fractional](../VarianceChallenge.lean#L269) | [Hölder duality](../PrimeVariance/Fractional.lean) | Direct |
| Corollary 12.2 | [firstMoment](../VarianceChallenge.lean#L278) | [Interpolation and counting](../PrimeVariance/FirstMoment.lean) | Direct |
| Proposition 12.3 | [evenMoment](../VarianceChallenge.lean#L288) | [Uniform moment limit](../PrimeVariance/MomentLimit.lean) | Direct |
| Extension of §§1, 8 | [compareExponents](../VarianceChallenge.lean#L82) | [Existence and uniqueness](../PrimeVariance/ExceptionalRange.lean) and [comparison](../PrimeVariance/DensityScale.lean) | Direct |
| Extension of 1.3 | [smallerSet](../VarianceChallenge.lean#L105) | [Uniform bounds for twisted sums](../PrimeVariance/Exceptional.lean) | Dirichlet |
| Extension of 1.4 | [directRate](../VarianceChallenge.lean#L123) | [Two direct exponents](../PrimeVariance/Tradeoff.lean) | Direct |
| Extension of 1.4 | [improvedRate](../VarianceChallenge.lean#L127) | [A prescribed coefficient](../PrimeVariance/Tradeoff.lean) | Dirichlet |
| Extension of 1.5 | [movingIntervals](../VarianceChallenge.lean#L146) | [A wider translated band](../PrimeVariance/Short.lean) | Dirichlet |

**Direct** means that the proof does not depend on `New.grh`. The proofs in §12 do use classical analytic estimates near the line of real part one. **Zeta** uses the specialization to the character of conductor one for the prime count. **Dirichlet** uses estimates uniform in the character. Both specializations are supplied from the included [proof of nonvanishing](../AffineGRH/New/Reduction/OneSidedBound.lean) in [PrimeResults.lean](../PrimeResults.lean). Run `python3 scripts/routes.py --json` after building to see the paths in the compiled proofs. The script follows the types and values of declarations in the project, including the vendored code, down to `New.grh`. The axiom audit also checks `New.grh` itself.

## Common conventions

* The real scale $X$ tends to positive infinity. An arbitrary positive error is fixed before the threshold for $X$. Uniformity covers all parameters quantified after that threshold, including the choices of the modulus and parity. A forced positive integer may have an explicit `NeZero` argument. For example $X^{2/3+\delta}\le q$ forces $q>0$ for large $X$.
* `window x Z` contains the integers in $(x,x+Z]$ when $x\ge0$. Every window used for the prime weights has nonnegative origin in the eventual range. We evaluate $f$ only on its designated interval. No value at a jump of $f$ is changed. The squared norm is the Lebesgue integral of $|f|^2$ on $(0,J]$, with $J=2$ for the long sums and $J=1$ for the short sums.
* `family` filters the Dirichlet characters of exact conductor $q$ by the value at $-1$. The Boolean flags true and false mean even and odd respectively. `avg` divides by the cardinality of this family. For all sufficiently large $q\not\equiv2\bmod4$, both families are nonempty, as the first assertion of `fractions` shows. The [counting argument](../PrimeVariance/Count.lean) also proves emptiness in the excluded congruence class. The mixed sum divided by $q$ still makes sense for the empty family.
* Smooth compactly supported weights are represented by complex Schwartz functions. `Cut` requires vanishing outside $(0,J]$, which also allows support to reach an endpoint continuously. Every smooth weight compactly supported in the open interval qualifies. The integer sums for the test include negative integers and zero, where its weight vanishes.
* In the source an error described as a small power loss may absorb a fixed implied constant. The quantified inequalities use arbitrarily small positive losses with a sufficiently large threshold. Throughout, $L=\log X$.

## Individual moduli

The variance is **a sum over units**, centred at $\psi_q(X)/\varphi(q)$. The exact cost of moving to $X/\varphi(q)$ is $(X-\psi_q(X))^2/\varphi(q)$. Theorem 1.1 gives both bounds with one threshold. Theorem 1.2 gives the lower bound for the mean square of $A_\chi=\sum_{n\ge1}\Lambda(n) f(n/X)\chi(n)$ with leading term $X\|f\|_2^2\log(q^{3/2}/X)$. Both statements allow every fixed $\delta>0$. The paper restricts to $\delta<1/3$, the range with room to vary $q$ by powers of $X$.

For Theorem 1.3, suppose $X^{1/2+\delta}\le Q\le X$ and $(X/Q)X^\delta\le P\le X^{1/2-\delta}$. Outside a single finite set, both lower bounds hold with $\log(PQ/X)$ in place of $\log(q^{3/2}/X)$ and an additive error $\varepsilon XL$. The conclusion applies to $Q\le q\le X$, including the entire block in v1. The exceptional set can depend on the scales, the fixed function and the losses. The two parities and the empirical variance share that set.

For any $\nu>0$ the direct bound is $PX^\nu$ and, for $P\le X^v$ with $v\ge1/3$, also $X^{F(v)+\nu}$, where $F(v)=\max(2v-1/2,4v-6/5)$. The parameter $\tau$ of v1 is the unique solution in $[2/3,4/5]$ of

$$
\tau+\left(\frac{6(1-\tau)}{2-\tau}-\frac12\right)v=1.
$$

On $1/3\le v\le2/5$, `compareExponents` proves $F(v)\le E(v)=3v/2+\tau-1$, strictly in the interior. This recovers the published count, with $\nu=\varepsilon$ if desired. The direct proof uses fourth moments instead of the density argument in §9. The alternative `smallerSet` gives $X^\nu(1+P^2/Q)$.

Corollary 1.4 supplies positive $\eta,c$ for every $\xi>0$. Across $X^{2/3-\eta}\le q\le X$ it allows at most $X^{1/6+\xi}$ failures of $V(X,q)\ge cXL$. The extensions allow **prescribed** $\eta\ge0$ and $c>0$ with $s=\eta+c<1/6$. The exponent before an arbitrary loss $\nu$ is $\min(1/3+s,\max(1/6+2s,2/15+4s))$ by the direct method and $3\eta+2c$ by the second method. See [the choice of the scales](changes.md#prescribing-the-coefficient-in-corollary-14).

## The test and the sieves

The Ramanujan sum is written as $\sum_{d\mid(\ell,n)}d\mu(\ell/d)$, with the [additive formula](../PrimeVariance/Ramanujan.lean) checked separately. For a finite set of squarefree integers in $[P_0,P]$, put $B(n)=\Phi(n/X)\sum_\ell b_\ell c_\ell(n)$ and $B_\chi=\sum_n B(n)\chi(n)$. The condition $|b_\ell|\le L^3/\ell$ need only hold on the summation set. The residual is the absolute difference between the two sides of the mixed identity before the error term, with $1/q$ on the character sum and $m_{q,\sigma}/q$ on the integer diagonal. The conjugation is on $B$.

* Proposition 2.1 gives residual at most $X^{1-\kappa}$ for any fixed $0<\kappa<\lambda/16$ when $(X/q)X^\lambda\le P_0\le P\le\sqrt q X^{-\lambda}$. All allowed coefficient choices can depend on $q$.
* Proposition 2.2 takes $b_\ell=\mu(\ell)/\varphi(\ell)$ on the closed band and allows $P\le\sqrt X X^{-\lambda}$. The normalized mean square of $B_\chi$ is at most $XH_I\|\Phi\|_2^2+\varepsilon XL$, where $H_I$ is the sum of $1/\varphi(\ell)$ over the squarefree members. This is the exact mass, including both endpoints.
* Lemma 4.1 treats any subfamily of primitive characters at distinct indexed moduli $sa$ with $s\le2S$ and $a\mid e$. It allows several characters per modulus. The squared operator norm and that of the adjoint are at most $28M+16S^2 e$ for coefficients in an interval of length $M\ge1$. Rounding its left endpoint up to an integer preserves the bound on the length.
* Lemma 5.1 bounds the squared moment of the product with $\sum_{j\in\mathbb Z}\overline{\omega(j)}W(j/H)$ for all $H>0$. The bound retains $\sum_n |z_n|^2$ and has a loss $(N\sqrt{Sa})^\delta$ for any $0<\delta\le1$. For the dyadic polynomial of the paper use its upper endpoint for $N$, which changes the bound by a fixed factor. The coefficient norm is at most $N X^{o(1)}$, the parameters have polynomial size and $a\le e$. Taking a square root gives the stated estimate. The character of conductor one is excluded, as it is in the application where $S$ grows by a fixed power.
* Lemma 6.1 permits any distinct positive fractions whose numerators and denominators are prime to $q$. Distinctness is tested by cross multiplication. The absolute error is bounded by $UJq^{-1+\varepsilon}\sum |c_i|^2$ in the probability mean. The proof also covers $UJ>q$.
* Proposition 8.1 selects **one coefficient sequence before the exceptional set**. It gives a positive saving uniform for $\delta\ge\theta>0$ with $P_0=(X/Q)X^\theta$ and the same two direct counts as Theorem 1.3. The quantifiers do not claim a set valid for all sequences simultaneously.

## Zeros of a single character

For $F$ of class $C^2$ with compact support in $(0,\infty)$ put $\widetilde F(s)=\int_0^\infty F(t)t^{s-1}dt$. At $X=q^u$ the sum inside (7.3) is

$$
Z_\chi(F,X)=\sum_{0<\Re\rho<1,\ L(\rho,\chi)=0}
\operatorname{ord}_{\rho} L(s,\chi)\,\widetilde F(\rho) X^{\rho-1/2}.
$$

The formal sum runs over the distinct nontrivial zeros. The multiplicity is the order of vanishing of the character's L-function at that point. The proof uses the [explicit formula for primitive characters](../Zeta23/ThmE/MainChi.lean) from Zeta23. It checks summability and the lower bound for the mean of $|Z_\chi|^2$ over each parity separately, uniformly in $1\le u\le 3/2-\delta$. This applies to every smooth test in (7.3) and uses no hypothesis on the real parts of zeros. The square is taken before the average. No pair formed from two independently chosen characters occurs.

## Intervals

Theorem 1.5 uses $R=\max(X^{3/5},(XZ)^{1/3})$ and $RX^\delta\le q\le Z\le X$. On $(X,X+Z]$ the sum of squared complex deviations and the primitive mean square for each available parity are at least $Z(\|f\|_2^2\log(q/R)-\varepsilon L)$. The exact convention at both endpoints is shared by the two conclusions.

The short-interval proof is reduced to an ordinary prime count. The library [states and uses](../PrimeVariance/PrimeIncrement.lean) the estimate in [Guth and Maynard, Corollary 1.3](https://arxiv.org/abs/2405.20552v2). It [proves the count](../PrimeVariance/PrimeCount.lean) using the zeta case of verified nonvanishing. This covers the needed prime input without formalizing their density proof. The extension `movingIntervals` holds for every $0\le x\le2X-Z$ in place of $X$ as origin. Its threshold is $(XZ)^{1/3}$ before $X^\delta$ and its logarithm is $\frac32\log(q/(XZ)^{1/3})$.

Lemma 10.1 is the three-term estimate for the sum of absolute twisted interval sums over nonprincipal primitive characters of conductor $sa$, $S\le s\le2S$ and $Sa\le X^2$. For $1\le Z\le X$ and $D=S^2a$, the bound is

$$
4\big(|f(0)|+\mathrm{Var}_{[0,1]} f\big)X^\delta
\left(D\sqrt X+\sqrt D\,X^{4/5}\sqrt{Z/X}+Z\right).
$$

The upper endpoint of the conductor band is included. This argument uses a discrete hybrid sieve and finite trigonometric cutoffs. The statement remains valid for subfamilies.

## Lower moments

For Theorem 12.1, let $k\ge2$ be fixed, $p=2k/(2k-1)$ and $h=((1+1/k)\log q/\log X-1)/2$. For $q\le X$, $q\not\equiv2\bmod4$ and $h\ge\delta>0$ the $L^p$ norm of $A_\chi$ on either primitive family is at least

$$
\sqrt{XL}\left(\frac{\sqrt h}{(k!)^{1/(2k)}}\|f\|_2-\varepsilon\right).
$$

This includes the four-thirds moment at $k=2$. In Corollary 12.2 assume $\|f\|_2>0$ and $X^{2/3+\delta}\le Q\le X/2$. For either parity the sum of $|A_\chi|$ over $Q<q\le2Q$ divided by $Q^2$ has order $\sqrt{XL}$. At least $cQ^2$ characters reach $c\sqrt{XL}$. The count uses pairs of modulus and character.

For Proposition 12.3 put $Y=X/q$, $P=Y\exp H$ and insert the factor $w((\log\ell-\log Y)/H)$ in the sharp coefficients. For fixed $k\ge1$, the mean of $|B_\chi|^{2k}$ divided by $(XH)^k$ tends to $k!\|w\|_2^{2k}\|\Phi\|_2^{2k}$ uniformly under $L^\lambda\le H$, $\log Y\le CH$ and $(P^2/Y)^k\le qX^{-\lambda}$ for each fixed $C,\lambda>0$, $q\le X$, $q\not\equiv2\bmod4$. The comparison does not require the separate upper bound $H\le L$ of v1. This is an upper and lower asymptotic for the test. It gives no upper bound for fourth moments of $A_\chi$.

## Provenance and review

The [source and automation record](../formalization.yaml) identifies the paper, the input on short prime counts and the earlier code. The comparison covers the mathematical statements. It does not certify every intermediate argument printed in the paper. [Research notes](changes.md) distinguish the direct proofs, alternative estimates, changes in the proof of the diagonal and technical corrections. The source-to-statement review and code were prepared by OpenAI Codex (GPT-6) under the author's direction. No separate human review is claimed.
