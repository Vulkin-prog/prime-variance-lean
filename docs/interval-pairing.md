# A wider band on the interval $(X,X+Z]$

In [Theorem 1.5](https://doi.org/10.5281/zenodo.25442185) put

$$
T=\max(X^{3/5},(XZ)^{1/3}),\qquad
Q_*=\frac{X^{7/12}T}{\sqrt Z},\qquad
U=\min\left(\sqrt{\frac{qZ}{X}},\frac{q\sqrt Z}{X^{9/10}}\right).
$$

For fixed $\delta>0$ take $Q_* X^\delta\le q\le Z\le X$. For every fixed complex weight $f$ of bounded variation on $[0,1]$ the lower bound is

$$
Z\|f\|_2^2\log \frac{U}{Z/q}-o(Z\log X).
$$

It holds for the sum of squared deviations from the observed mean on the reduced classes, and for the probability mean square on each primitive parity family when $q\not\equiv2\bmod 4$. The little-oh is uniform in $q,Z$. The origin here is $X$. See [WideLower](../ProofNotes/IntervalLower.lean) and the [piecewise expressions](../ProofNotes/IntervalForms.lean).

* For $q\ge X^{4/5}$ the logarithm equals $\tfrac32\log(q/(XZ)^{1/3})$. The size assumptions reduce to $X^{4/5}\le q\le Z\le X$, including equality. Indeed $Q_*\le X^{47/60}$, so one can take $\delta=1/60$.
* For $q\le X^{4/5}$ the logarithm equals $2\log q-\tfrac9{10}\log X-\tfrac12\log Z$. For example at $Z=X$ the entry is $X^{3/4}$. At $q$ of order $X^{7/9}$ the new coefficient of $\log X$ is $7/45$, compared with $1/9$ in the paper.
* Throughout the new range $U\ge (Z/T)X^{1/60}$ by [endpoint_gain](../ProofNotes/IntervalEntry.lean). The original logarithm is $\log(q/T)$. The gain in width alone holds already at $q=Q_*$, whereas the general asymptotic statement uses a power margin.

## Which analytic input is needed?

[extended_mixed](../ProofNotes/IntervalMixed.lean) proves a power saving for every supported coefficient sequence in §11. Given $0<2\lambda\le\delta$, the band runs from $(Z/q)X^\lambda$ to $U X^{-\lambda}$ and the error in the probability average is at most $ZX^{-\kappa}$ for any fixed $\kappa<\lambda/3$. The theorem allows arbitrary subsets of squarefree integers in the band and $|b_\ell|\le(\log X)^3/\ell$, as in [Support](../PrimeVariance/WeightBound.lean). It is independent of any hypothesis on zeros and of the prime number theorem in short intervals.

The diagonal uses only [ShortPNT](../PrimeVariance/StripDiagonal.lean), an estimate for the untwisted von Mangoldt sum. [by_prime_count](../ProofNotes/IntervalForms.lean) isolates the formulation of the ordinary prime count in [Corollary 1.3 of Guth and Maynard](https://arxiv.org/abs/2405.20552v2). [section_eleven](../ProofNotes/IntervalMain.lean) supplies it with the proof from [PrimeResults](../PrimeResults.lean), which uses the zeta case of `New.grh`. The stronger [moving-interval theorem](../PrimeVariance/Short.lean) on the main branch treats all $(x,x+Z]\subset[0,2X]$ above $(XZ)^{1/3} X^\delta$ using a uniform estimate for character twists. The [single comparison](https://github.com/Vulkin-prog/prime-variance-lean/tree/ee507c1dca1c2d8ad825ade691d9069d1abea1ce) continues to use the original 21 statements.

## A four-thirds moment for the prime sum

Write $u=Z/X$, $Y=Z/q$, $\Delta=q/r$ for $r\mid q$, and let $e\mid\Delta$. In one block the conductors have the form $sa$ with $S\le s\le 2S$ and $a\mid e$. Take $R=X^{\lambda/3}$. For $S R^3\le Z/T$ keep the estimate in [BandSavings](../PrimeVariance/BandSavings.lean). Otherwise set

$$
V=\max\left((2X)^{1/3},\sqrt{S^2/u}\right),\qquad
W=\frac{S^2q^2}{XZR^4}.
$$

With $B=2X$ the [capacity calculation](../ProofNotes/IntervalRoom.lean) gives

$$
B\le V^3,\quad V^6\le B^2W,\quad V^2\le\sqrt B W,\quad V^4 B^{4/5}\le B^2W.
$$

These four inequalities are precisely what the [grouping of the factors](../ProofNotes/IntervalRegroup.lean) needs. For the branch $V=B^{1/3}$ it suffices to have $W\ge B^{1/6}$. The first inequality of [sufficient_low](../ProofNotes/IntervalSlack.lean) uses $S\ge Z/(T R^3)$ and $q\ge Q_* X^{2\lambda}$. For the other branch, the last constraint is where the second term in $U$ is used.

For each sharp prefix $P_\chi=\sum_{X<n\le j}\Lambda(n)\chi(n)$ with $j\le X+Z$ and all nonnegative weights $w_\chi$, [sharp_prime](../ProofNotes/IntervalPrefix.lean) gives

$$
\left(\sum_\chi w_\chi |P_\chi|\right)^4
\ll X^{4+o(1)} W(eu)^3 \sum_\chi w_\chi^4.
$$

The implied small power can be made arbitrarily small. The sum is over the primitive rows in the block. The [fixed-height estimate](../ProofNotes/IntervalBox.lean) uses three second moments on the products of pairs, or one fourth and two second moments when the grouping permits. A long smooth factor is handled by the smooth fourth moment from [WindowBox](../PrimeVariance/WindowBox.lean).

On an octave of size $J$, inflate $e$ to $e\max(1,Ju)$. Each weight occurs $O(J)$ times and the coefficient is $O(\min(u,1/J))$. The exact cancellation

$$
J\min(u,1/J)^4\max(1,Ju)^3\le u^3
$$

is [octave_loss](../ProofNotes/IntervalScale.lean). Summing the octaves costs only powers of the small factor. [The proof for the sharp prefix](../ProofNotes/IntervalPrefix.lean) puts $w_\chi$ on the row before using the Heath-Brown identity.


## The moment on the other side

Set $w_\chi=|K_\chi|$ for the shifted sum, normalized by the variation bound of one edge. The change of sign splits the sum into two polynomials. For one sign put $H=X/(r\ell)$, where $\ell\ge1$ is a divisor introduced by the lifting step. The [support](../ProofNotes/IntervalSupport.lean) lies in $[1,4H]$ and has diameter at most $4Hu$. In particular the [coefficient mass](../ProofNotes/IntervalMass.lean) is $O(Y\Delta)$ up to the small loss, since $Y\Delta=Z/r\ge1$.

The support of the square has diameter at most $32 H^2u$. To see this, write $ij-kl=(i-k)j+k(j-l)$. The [local sieve](../ProofNotes/IntervalProducts.lean) therefore costs $S^2 e+H^2u$ up to absolute constants. Now $H^2u\le XZ/r^2\le S^2\Delta^2$ because $W\ge1$ and $R\ge1$. Combining the signs gives [weight_moment](../ProofNotes/IntervalFourth.lean),

$$
\sum_\chi |K_\chi|^4 \ll X^{o(1)} S^2\Delta^4Y^2.
$$

The [pairing](../ProofNotes/IntervalPairing.lean) has fourth power at most

$$
X^{o(1)} X^4 W (eu)^3 S^2\Delta^4 Y^2
= X^{o(1)} \frac{S^4e^3\Delta^4 Z^4}{R^4}.
$$

Since $e\ge1$, the fourth root is at most $X^{o(1)}Se\Delta Z/R$. The divisor lift and the coefficient bound pay for $Se$. [IntervalBand](../ProofNotes/IntervalBand.lean) joins the two bounds, [IntervalTotal](../ProofNotes/IntervalTotal.lean) includes the principal character and the small conductors, and [IntervalAverage](../ProofNotes/IntervalAverage.lean) gives the probability average.

The [primitive assertion](../ProofNotes/IntervalPrimitive.lean) follows by projection and the ordinary diagonal. When passing from $q$ to $d\mid q$ with $d\ge q/G$, $G\ge1$, the lower endpoint grows by a factor at most $G$ while the upper endpoint shrinks by a factor at most $G$. The [transfer](../ProofNotes/IntervalLift.lean) thus loses at most $2\log G$ in the logarithmic width even if the endpoints use different branches of the minimum.

See [reproduction instructions](exponential-law.md#reproduction-on-this-branch) for the two Lean 4.37.1 checks.
