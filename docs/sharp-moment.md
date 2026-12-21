# The norm of the sharp test, including the loss at the endpoints

Proposition 2.2 bounds the cost of the test used in Theorem 1.1. The accompanying proof gives a two-sided estimate. For a full interval, the difference between the upper bound and the main term grows at most doubly logarithmically in $X$. For an arbitrary subset, the correct main term depends on intersections of the slices in §6.

## Uniform estimate

Write $Y=X/q$, $E=\|\Phi\|_2^2$. Fix $\lambda,\varepsilon>0$ and a complex Schwartz function $\Phi$ vanishing on the nonpositive half-line. Take $q\le X$, $q\not\equiv2\bmod 4$, either parity, and
$$
 YX^\lambda\le U\le P\le\sqrt X\,X^{-\lambda}.
$$
For the coefficients $\mu(\ell)/\varphi(\ell)$ on $I=[U,P]$, put $H_I=\sum_{\ell\in I}\mu^2(\ell)/\varphi(\ell)$ and $V_B=X^{-1}\mathbb E_{q,\sigma}|B_\chi|^2$. For all sufficiently large $X$, uniformly in those parameters,
$$
 EH_I-E(C+2\log\log X)-X^{-\lambda+\varepsilon}
  \le V_B\le EH_I+X^{-\lambda+\varepsilon}.
$$
Here $C$ is an absolute constant. In particular $V_B\sim E\log(P/U)$ if $E>0$ and $\log(P/U)/\log\log X\to\infty$. The two-sided estimate itself also holds on shorter bands. This is [**sharp_asymptotic**](../ProofNotes/SharpMoment.lean). It concerns the Ramanujan test. A lower bound for its norm gives no corresponding upper bound for the variance of primes.

## A formula for arbitrary supports

Let $s$ be any subset of the squarefree integers in the band and restrict the test accordingly. For squarefree $a\mid q$ write
$$
 w_a=\frac1{\varphi(a)},\qquad T=\sum_a w_a=\frac q{\varphi(q)},\qquad
 S_a=\{d:(d,q)=1,\ ad\in s\}.
$$
Set $H(A)=\sum_{d\in A}1/\varphi(d)$. Then
$$
 M(s,q)=\frac1T\sum_{a,b}w_aw_bH(S_a\cap S_b),\qquad
 \big|V_B-E M(s,q)\big|\le X^{-\lambda+\varepsilon}.
$$
This is [**sharp_overlap**](../ProofNotes/SharpMoment.lean). The power saving is uniform even if the subset varies with $q$ and $X$. For example, take only indices coprime to $q$. All slices except $S_1$ disappear, giving the factor $\varphi(q)/q$ in front of $H(s)$. A bound for the loss on a full band cannot simply be transferred to an arbitrary subset.

[LowerSampling](../ProofNotes/LowerSampling.lean) estimates the same finite rectangle as the upper bound. Poisson summation on the whole line gives a two-sided estimate for the sum of the squares over coprime positive frequencies. Truncating this sum now costs a tail. Applying the rapid decay estimate to the squared transform disposes of it. [LowerSlice](../ProofNotes/LowerSlice.lean) uses the lower side of the spacing estimate in Lemma 6.1 and bounds the tail of the test itself a second time.

The test is a sum of the slice tests with coefficients $w_a$. For any two slices $A,B$, write $X_A$ for the sum indexed by $A$. The identity
$$
 2\Re(X_A\overline{X_B})
 = |X_{A\cup B}|^2+|X_{A\cap B}|^2-|X_{A\setminus B}|^2-|X_{B\setminus A}|^2
$$
reduces the cross terms to the same quadratic estimate. Replacing the four squared norms on the right by the corresponding masses gives $2H(A\cap B)$. In [Polarization](../ProofNotes/Polarization.lean) the error on each of the four sets is bounded using $a+b$ in place of the individual divisor. The factor $a+b$ is affordable because $a/\varphi(a)\le\tau(a)$ and $q$ has $X^{o(1)}$ divisors.

## Why the endpoints suffice

For a full band, expand the loss
$$
 H(s)-M(s,q)=\frac1T\sum_{a,b}w_aw_b H(S_a\setminus S_b).
$$
If $d\in S_a\setminus S_b$, then $bd$ is also squarefree. There are just two cases.

* If $bd>P$, then $P/b<ad\le P$. Keep $b$ fixed and sum over $a,d$. The decomposition into a common factor and a factor coprime to $q$ is unique, so this costs at most $\log b+C_0$.
* If $bd<U$, then $U/a\le bd<U$. Keep $a$ fixed and sum over $b,d$, now counting indices just **outside** the lower endpoint. This costs at most $\log a+C_0$.

Both bounds use the absolute remainder in the band mass formula, with the left endpoint raised to one if necessary. This argument in [BandOverlap](../ProofNotes/BandOverlap.lean) leaves no extra factor $q/\varphi(q)$. The average of $\log a$ with respect to $w_a/T$ is exactly
$$
 \frac1T\sum_a w_a\log a=\sum_{p\mid q}\frac{\log p}{p}\le 2+\log\log X.
$$
Indeed, adjoining $p$ to a squarefree divisor avoiding $p$ divides its weight by $p-1$. Thus the chance that $p$ occurs is $1/p$. The bound for the sum is the elementary factorial argument of §13. See [DivisorDrift](../ProofNotes/DivisorDrift.lean).

## Verification

These supplementary proofs use Lean 4.37.1 and the same Mathlib revision as the development. See the [reproduction commands](exponential-law.md#reproduction-on-this-branch). The proof uses no nonvanishing theorem. OpenAI Codex (GPT-6) developed and checked it while reviewing §6. The 21 declarations selected for the single comparison are unchanged.
