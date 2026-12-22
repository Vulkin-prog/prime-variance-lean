# Variances near the length of the interval

Fix $\delta>0$. For $Z\ge X^{1/2+\delta}$, $x\ge0$, $x+Z\le2X$, consider the numbers of primes in $(x,x+Z]$ in the reduced residue classes modulo $q$. Write $\overline\pi$ for their empirical mean. For each fixed $\rho>0$, uniformly when $Z/(\log Z)^{1-\rho}\le q\le Z$,

$$
 \sum_{a\bmod q}^\ast \big(\pi(x+Z;q,a)-\pi(x;q,a)-\overline\pi\big)^2
    =(1+o(1))\frac{Z}{\log(x+Z)}.
$$

There is no exceptional set in this assertion. The leading coefficient is one. The interval can move and the logarithm involves the **right endpoint**. For the primitive-character analogue the number of prime divisors of $q$ enters the error. The results here concern the upper end of the range of Theorem 1.5. They do not address a modulus smaller than $Z$ by a fixed power.

## The formulas

Write $Y=x+Z$, $L=\log Y$ and $H=ZL$. For complex $f$ of bounded variation on $[0,1]$, take coefficients
$$
 c_n=w(n)f((n-x)/Z),\qquad x<n\le x+Z.
$$
The real weight $w$ may equal $\Lambda$, $\log p$ on primes only, or $L$ on primes only. More generally the value at a prime may be anywhere in $[\log p,L]$ and at a nonprime anywhere in $[0,\Lambda(n)]$.

Take the sum of squared deviations of the residue-class sums from their empirical mean over the units modulo $q$. Equivalently, take the sum of the squared character sums over nonprincipal characters and divide by $\varphi(q)$. The estimate is

$$
 H\int_0^1 |f(t)|^2\,dt + o_f(H).
$$

It remains valid with the same additive error if the integral vanishes. For the count formula above take $f=1$, $w(p)=L$ on primes only and divide both sides by $L^2$. The [specializations](../ProofNotes/WindowVariants.lean) check this normalization, the two real logarithmic weights and the complex variance `Dvariance`.

For either primitive parity average the same formula holds whenever $q\not\equiv2\bmod4$, $q\le Z$ and

$$
 Z\,2^{\omega(q)}\le q(\log Z)^{1-\rho},
$$

where $\omega(q)$ counts the distinct prime divisors of $q$. This covers, for example, prime moduli throughout $Z/(\log Z)^a\le q\le Z$ for any fixed $a<1$, by taking a smaller positive margin. It also covers all admissible moduli in that range with a bounded number of distinct prime factors.

The primitive conclusion holds for almost all admissible $q$ in the following precise sense. Fix $\gamma<1-\log 2$ and $\log 2<\beta<1-\gamma$. For $Z/(\log Z)^\gamma\le q\le Z$ discard the set

$$
 E_Z=\{q\in\mathbb N:1\le q\le Z,\ 2^{\omega(q)}>(\log Z)^\beta\}.
$$

With $u=\beta/\log 2$, we have $r=u\log u-u+1>0$. Uniformly for $\sqrt Z\le U\le Z$,

$$
 \#(E_Z\cap[1,U])\ll_\beta U/(\log Z)^r.
$$

The set depends on $Z,\beta$ alone, even for the translated intervals. Both signs, all eligible origins, all the displayed weights and every fixed $f$ use this same set. The threshold in $X$ may depend on $f$. As usual, omit the empty primitive families at $q\equiv2\bmod4$. The class formula continues to include these moduli.


## Why the comparison is two-sided

First assume only $Z$ is sufficiently large, $0\le x$, $Y\le2Z^2$ and $1\le q\le Z$. Replace $f$ by **any** sequence $a_n$ with $|a_n|\le A$. In place of the integral use the actual mass
$$
 R=L\sum_{x<n\le x+Z}\Lambda(n)|a_n|^2.
$$

The [class variance](../ProofNotes/WindowMainTerm.lean) differs from $R$ by at most $C A^2 Z^2/\varphi(q)$. The mean square on a nonempty primitive parity family of size $m_{q,\sigma}$ differs from $R$ by at most
$$
 C A^2 Z^2\,\frac{2^{\omega(q)}(1+\log\log Z)}{m_{q,\sigma}} .
$$

Here $C$ is an absolute constant. Neither comparison needs a prime number theorem for this interval.

1. For a fixed $h>0$, sieve pairs with $n=h+m$ or $n+m=h$. In both cases the residue of $n$ must avoid $0$ and $h$ modulo small primes, apart from the cases where one entry is small or a proper prime power. The [translated sieve](../ProofNotes/WindowSieve.lean) starts the finite sum at $\lfloor x\rfloor+1$ and estimates its exact length. The proof of the [positive shift bound](pairs.md) works with the same local factors. Together with the [prime-power estimate](../ProofNotes/WindowWeights.lean) it yields a bound $\ll Zh/\varphi(h)$ for the weighted pairs.
2. Summing over [positive shifts](../ProofNotes/WindowShifts.lean) divisible by $d$ gives $\ll Z^2/\varphi(d)$. With $d=1$ the same argument controls the principal character. For [reflected pairs](../ProofNotes/WindowReflection.lean) the multiples lie in $(2x,2x+2Z]$ and can be far from zero. The bound $h/\varphi(h)\ll 1+\log\log Z$ for $h\le4Z^2$ costs a double logarithm.
3. [Orthogonality](../ProofNotes/WindowGram.lean) gives exactly the diagonal on units. In the [primitive calculation](../ProofNotes/WindowParity.lean), equation (3.1) weights a level $d\mid q$ by $\varphi(d)\mu(q/d)$. At most $2^{\omega(q)}$ levels remain. Each surviving level costs $\ll A^2Z^2(1+\log\log Z)$.
4. The diagonal differs from $R$ by $O(A^2 Z)$. In particular [WindowLog.lean](../ProofNotes/WindowLog.lean) proves
   $$\sum_{x<p\le Y} L(L-\log p)\le 80Z.$$
   Split the summand as $(\log p)(L-\log p)+(L-\log p)^2$. For the first term, $L-\log p\le\sum_{p\le j\le Y}1/j$ and the ordinary Chebyshev bound give the result after interchanging sums. For the second, separate $x\le Z$ and $x>Z$. Proper powers and primes dividing $q$ have a combined cost at most $49Z$ before multiplying by $A^2$.
5. The [primitive-count estimate](../ProofNotes/PrimitiveFraction.lean) is $\varphi(q)^2\le2q\varphi^*(q)$ for $q\not\equiv2\bmod4$. At each odd prime occurring just once the correction factor is $1-1/(p-1)^2$. The product stays at least $1/2$ by including all integers in place of primes and telescoping. This and $|2m_{q,\sigma}-\varphi^*(q)|\le2$ reduce the parity estimate to the displayed condition on $2^{\omega(q)}$. See also the [sharp finite bounds](parity-count.md#exact-support-and-optimal-constants-in-3) available for that step.
6. [FactorBudget.lean](../ProofNotes/FactorBudget.lean) applies the bound on $n/\varphi(n)$ to a primorial. It gives $\sum_{p\le U}1/p\le\log\log U+O(1)$. Expanding over subsets of the prime divisors gives $\sum_{n\le U}2^{a\omega(n)}\ll_a U(\log U)^{2^a-1}$ for fixed $a>0$. Taking $a=\log(u)/\log 2$ gives the [exception estimate](../ProofNotes/SparseConductors.lean).


## The prime number theorem in the proof

In [WindowPNT.lean](../ProofNotes/WindowPNT.lean), `localPrefix` requires that each partial sum of $\Lambda(n)-1$ from the left endpoint be $o(Z)$. Abel summation and the Riemann sum for $|f|^2$ then give $R=H\int_0^1 |f|^2+o_f(H)$. All the following Lean declarations are in `PrimeVariance.Endpoints`.

* [WindowResults.lean](../ProofNotes/WindowResults.lean) gives `initial_top` and `initial_typical` at $x=0$ by the ordinary prime number theorem. The same file gives `original_top` for $x=X$ and $X^{3/5+\delta}\le Z\le X$, from the precise short-interval input `Height.ShortPNT` isolated in §11.
* [WindowZeta.lean](../ProofNotes/WindowZeta.lean) supplies the latter input for `short_top`. For arbitrary origins, `square_root_mass_of_zeta` bounds the global partial sums up to $2X$ by $O_\eta(X^{1/2+\eta})$, for any $\eta>0$. It uses the conductor-one case of the [nonvanishing proof](../PrimeBridge/Zeta.lean) included in the repository. The final compositions `translated_top` and `translated_typical` have no outstanding prime-count or nonvanishing hypothesis.

For the comparison at $x=0$ and its classical context, see [the note on the pair expansion](pairs.md). No priority claim is intended. These proofs are supplementary to the single comparison for this paper. See the [build instructions](exponential-law.md#reproduction-on-this-branch). OpenAI Codex (GPT-6) developed and checked the Lean proofs.
