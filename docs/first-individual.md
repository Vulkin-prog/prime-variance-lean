# First moments at an individual modulus

Put $L=\log X$, $N=\sqrt{XL}$ and use the three complex sums

$$
 A_\chi=\sum_{n\le X}\Lambda(n)\chi(n),\qquad
 T_\chi=\sum_{p\le X}\log p\,\chi(p),\qquad
 U_\chi=L\sum_{p\le X}\chi(p).
$$

Write $m_\chi$ and $B_\chi$ for the minimum and maximum of their absolute values. All inequalities are uniform for sufficiently large real $X$ and for the two choices of parity $\sigma$. In the table $\rho>0$ is fixed. The two rows represent separate alternatives.

| Family $F$ at modulus $q$ | Mass $M$ | Range for the estimates below |
| --- | --- | --- |
| Nonprincipal characters of parity $\sigma$ | $\varphi(q)/2$ | $X\le qL^{1-\rho}$ and $q\le X$ |
| Primitive characters of parity $\sigma$ | $\#F$ | $X2^{\omega(q)}\le qL^{1-\rho}$, $q\le X$ and $q\not\equiv2\bmod4$ |

In the first row $\#F=M$ for odd characters and $\#F=M-1$ for even characters. Hence the lower bounds remain valid with the actual cardinality. In the second row, for $\log 2<\beta$ and $\beta+\gamma<1$ the estimates apply throughout $X/L^\gamma\le q\le X$ with $q\not\equiv2\bmod4$ after excluding $\{q\le X:2^{\omega(q)}>L^\beta\}$. The [same exceptional set](endpoints.md) has size $O_\beta(Y/L^{z\log z-z+1})$ up to any $Y\in[\sqrt X,X]$, with $z=\beta/\log 2$.

For a primitive family **without any condition on the number of prime factors**, the [conductor sieve](conductor-sieve.md) gives the same order of magnitude for the entire logarithmic range. The constants for the first moment and the proportion of large values then depend on $\rho$.

## Simultaneous lower bounds

For every fixed $\varepsilon>0$ one has

$$
 \left(\frac1{4\sqrt2}-\varepsilon\right) MN
 \le \sum_{\chi\in F} m_\chi
 \le \sum_{\chi\in F} B_\chi
 \le (1+\varepsilon) MN .
$$

For $0<t<2^{-5/4}$, fixed,

$$
 \#\{\chi\in F:m_\chi\ge tN\}\ \ge\
 M\left((2^{-5/3}-t^{4/3})^3-\varepsilon\right).
$$

In particular the first sum is at least $MN/6$ and at least $M/64$ of the characters have $m_\chi\ge N/8$. The threshold for the ordinary prime sum on these characters is $\sqrt{X/\log X}/8$. See [individual_first, numerical_first and typical_first](../ProofNotes/IndividualFirst.lean). The strict numerical margins and the limiting constants are [checked in Lean](../ProofNotes/FirstConstants.lean).

Corollary 12.2 covers dyadic blocks much farther from $X$. The point here is that the same characters give all three bounds at a specified modulus in a shorter range.

## The fractional moment on all nonprincipal characters of one sign

Take $k\ge2$ fixed, $p=2k/(2k-1)$ and $h=((1+1/k)\log q/L-1)/2$. For the **first** row the following holds on the wider range $q\le X$, $h\ge\delta>0$. For fixed complex $f$ of bounded variation on $[0,2]$, put $A_\chi(f)=\sum_{n\le2X}\Lambda(n) f(n/X)\chi(n)$. Then

$$
 \left(\frac1M\sum_{\chi\in F}|A_\chi(f)|^p\right)^{1/p}
 \ge N\left(\frac{\sqrt h}{(k!)^{1/(2k)}}\|f\|_{L^2[0,2]}-\varepsilon\right).
$$

The formula holds separately for $A_\chi,T_\chi,U_\chi$ with the energy factor equal to one. No congruence class of $q$ is removed in this statement. The [four applications](../ProofNotes/InducedWeights.lean) retain the original factor in Theorem 12.1.

To see this, [partition by conductor](../ProofNotes/InducedSigns.lean) at fixed parity. For a sufficiently small fixed $\kappa>0$ the terms with $d<q/X^{3\kappa}$ cost at most $2X^{-\kappa}$ of the mass. Here the estimate is on the missing **characters**, since the discarded summands are nonnegative. At larger $d$ the [height loss](../ProofNotes/InducedHeight.lean) is at most $3\kappa$. Lifting changes the sums by $O_f(\sqrt X)$, which can be absorbed in the [normalized norm](../ProofNotes/InducedNorm.lean).

## Passage to the first moment

At $k=2$ the [four-thirds constant](../ProofNotes/FourthThirdSign.lean) tends to $b_0=2^{-5/4}$ as $\log q/L\to1$. The upper bound on the second moment in the primitive row follows from the [endpoint comparison](endpoints.md). For all nonprincipal characters of a given parity the [parity projector](../ProofNotes/SignGram.lean) uses only the congruences $n\equiv m$ and $n\equiv-m$ at $q$. Its cost before normalization is $O(X^2(1+\log\log X))$, without a sum over divisors. This yields the [same asymptotic formula](../ProofNotes/SignEstimate.lean) in the first row.

The weights of $A,T,U$ and their pairwise arithmetic means satisfy the same inequalities at primes and at nonprimes. Applying the parallelogram identity to the second moments gives

$$
 \sum_{\chi\in F} (|A_\chi-T_\chi|+|A_\chi-U_\chi|)^2=o(MN^2).
$$

The [mean-square argument](../ProofNotes/SignAgreement.lean) is uniform for each pair of admissible choices. One fixes the pair before summing over the characters. By the triangle inequality in the four-thirds norm and Cauchy–Schwarz, [the minimum](../ProofNotes/LimitSample.lean) still has four-thirds norm at least $bN$ for every fixed $0<b<b_0$ when normalized by $M$. Its second moment is at most $(1+o(1))N^2$ in the same normalization.

Finally $(\sum v^{4/3})^3\le(\sum v)^2\sum v^2$ for nonnegative $v$. First use the whole family. Then restrict the four-thirds sum to $m_\chi\ge tN$, losing at most $M(tN)^{4/3}$, and apply Cauchy–Schwarz to the restricted first moment. This gives the [stated proportions](../ProofNotes/StableThird.lean). The constants quantify this argument. No optimality claim is made for the sums over primes.

All these implications use the direct estimates and the ordinary prime number theorem. They are separate from the 21 statements in the comparison.
