# Counting primes in moving intervals

Let $Y$ be the right endpoint and $Z$ the length. Write $\pi_I(q,a)$ for the number of primes in $I=(Y-Z,Y]$ congruent to $a\bmod q$. Fix $\delta>0$. Uniformly for
$$
 (YZ)^{1/3}Y^\delta \le q\le Z\le Y
$$
and for **every** $c\in\mathbb R$,
$$
 \sum_{a\bmod q}^*(\pi_I(q,a)-c)^2
 \ \ge\ \frac{Z}{\log Y}\left(
  \frac{3\log(q/(YZ)^{1/3})}{2\log Y}-o_\delta(1)\right).
$$

For $q\not\equiv 2\bmod 4$ the same lower bound holds for the mean square of $\sum_{p\in I}\chi(p)$ over each primitive parity family. The sums with weights $\log p$ and $\Lambda(n)$ have the same bracket and prefactor $Z\log Y$. When $Z=Y$, the prime-counting coefficient reduces to $\log(q^{3/2}/Y)/\log Y$.

[LocalMain.lean](../ProofNotes/LocalMain.lean) gives `counts_ending_at` and the more general `moving_intervals`. For an interval $(x,x+Z]\subset[0,2X]$ in the latter result, the weighted bound is
$$
 M=Z\left(\frac32\log\frac{q}{(XZ)^{1/3}}-\varepsilon\log X\right)
$$
whenever $(XZ)^{1/3}X^\delta\le q\le Z\le X$. Divide $M$ by $\log^2(x+Z)$ for the prime counts. The interval may depend on the modulus. The twisted-sum estimate here uses the proof of half-plane nonvanishing imported by `PrimeResults`. It is the same input as for the moving-interval extension in the comparison. The auxiliary bound for powers below uses only Mathlib.

## The cost of the proper powers

The global estimate $\psi(x+Z)-\theta(x+Z)\ll\sqrt{x+Z}$ can exceed the scale of the sums in a short interval. [LocalPowers.lean](../ProofNotes/LocalPowers.lean) proves
$$
 \sum_{\substack{x<p^k\le x+Z\\ k\ge2}}\log p
 \ll \sqrt Z\qquad (x\ge0,\ Z\ge1,\ x+Z\le2Z^2)
$$
with an absolute constant. Its only mathematical import is Chebyshev's theory in Mathlib.

To see why the estimate is local, let $Y=x+Z$. Use the upper Costa–Pereira inequality at $Y$ and the lower one at $x$. Discard the term $-\psi(x^{1/7})$. The sum is bounded by
$$
 \psi(Y^{1/2})-\psi(x^{1/2})
 +\psi(Y^{1/3})-\psi(x^{1/3})+\psi(Y^{1/5}).
$$
The fifth-root term is $O(\sqrt Z)$ by Chebyshev. Each difference is of the form $\psi(b)-\psi(a)$ where $0\le a\le b\le 2Z$ and $b(b-a)\le Z$. Replacing $\psi$ by $\theta$ in this upper bound costs $O(\sqrt b)$.

For $m=\lfloor a\rfloor$, $n=\lfloor b\rfloor$ and $r=n-m$, the remaining prime sum is at most $6\sqrt{nr}$. Indeed, if $0<r\le m$, all the primes between $m$ and $n$ divide $\binom{n}{r}$. Put $t=r/n$ in $\binom{n}{r}t^r\le(1+t)^n$. The logarithm of the binomial coefficient is bounded by $r+r\log(n/r)\le3\sqrt{nr}$. For $r>m$ use the primorial bound $4^n$, and for $r=0$ the interval contains no integer. Finally $nr\le b(b-a+1)\le3Z$.

## The moving weight

Put $r_Y(u)=\log Y/\log\max(Y^{1/4},u)$ as in the [initial interval](prime-counts.md). Use $f(t)=r_Y(x+tZ)$ for $0\le t\le1$. This weight is nonincreasing and bounded by four. For every character,
$$
 \left|\sum_{n\in I}\Lambda(n)r_Y(n)\chi(n)
     -\log Y\sum_{p\in I}\chi(p)\right| \ll\sqrt Z .
$$
The proper powers satisfy the bound just proved. If $Y>4Z$ all primes in $I$ exceed $Y^{1/4}$. Otherwise the total cost of the smaller primes is at most $Y^{1/4}\log Y\le4\sqrt Y\le8\sqrt Z$. See [LocalCounts.lean](../ProofNotes/LocalCounts.lean).

A single smooth cutoff $\Phi$ approximating the constant function $1$ works at every origin. Since $x+tZ\ge tY$ and $\Phi(0)=0$, for $0<t\le1$ we have
$$
 0\le t(f(t)-1)\le\frac{4t\log(1/t)}{\log Y}\le\frac4{\log Y},
 \qquad |(f(t)-1)\Phi(t)|\le\frac{4\,\mathrm{Lip}(\Phi)}{\log Y}.
$$
Thus the pairing tends uniformly to the pairing for the constant weight. [LocalSignal.lean](../ProofNotes/LocalSignal.lean) verifies this bound and the uniform variation of the product. [LocalPair.lean](../ProofNotes/LocalPair.lean) makes the order of quantifiers explicit in the mixed estimate. [LocalLower.lean](../ProofNotes/LocalLower.lean) projects onto the translated test and transfers the bound through the large conductors. [LocalVariance.lean](../ProofNotes/LocalVariance.lean) removes the proper powers, divides by the logarithm of the right endpoint and identifies the residue-class counts.

These supplementary proofs were developed and checked by OpenAI Codex (GPT-6) while reviewing Theorem 1.5. See the [reproduction instructions](exponential-law.md#reproduction-on-this-branch). The comparison of the paper still uses one set of 21 declarations.
