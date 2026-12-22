# Explicit bounds in the individual first moment

## Size and frequency at one modulus

Let $0<\rho\le1$ and $X/(\log X)^{1-\rho}\le q\le X$ with $q\not\equiv2\bmod4$. Fix a parity and let $F$ be the primitive characters of that sign modulo $q$, $M=\#F$. For a fixed complex function $f$ of bounded variation on $[0,2]$, with $\|f\|_2>0$, write

$$
 A_\chi=\sum_{n\le2X}\Lambda(n) f(n/X)\chi(n),\qquad
 N=\|f\|_2\sqrt{X\log X}.
$$

For all sufficiently large $X$,

$$
 \frac{\sqrt\rho}{12}MN\le\sum_{\chi\in F}|A_\chi|
 \le\frac3{\sqrt\rho}MN,\qquad
 \#\{\chi\in F: |A_\chi|\ge N/8\}\ge\frac{\rho^2}{1024}M .
$$

These bounds hold for every eligible modulus. They also hold for the [ball of perturbations](weight-lists.md) from any list with at most $\delta(\log X)^2$ members, for a sufficiently small $\delta>0$ depending on $\rho,f$. In the first moment, each character can use its own vector of coefficients. In the counting result **the same characters work for the entire ball**. The original sums correspond to taking the zero vector.

The precise [Lean theorem](../ProofNotes/ExactRange.lean) is **explicit_ball**. Given positive margins, **explicit_range** allows the first moment constants to approach $\sqrt\rho/(2\sqrt{32})$ from below and $2/\sqrt\rho$ from above. At any fixed threshold $tN$ with $0\le t<2^{-5/4}$ the lower proportion can approach

$$
 \frac{\rho^2}{16}\left(2^{-5/3}-t^{4/3}\right)^3
$$

from below. The list multiplier and the threshold for $X$ can depend on the margins. The exponent two for the size of the ball is optimal in the sense explained [here](weight-lists.md#why-the-whole-ball-has-exponent-two). Optimal values of the moment constants are unknown in this argument.

## A quadratic error at the sieve level

Recall the [sieve on the conductor](conductor-sieve.md). For $s$ a set of primes dividing $q$ write $d_s=\prod_{p\in s}p$, $r_s=1/\varphi(d_s)$, $b_p=p$ if $p^2\mid q$, and $b_p=p-1$ otherwise. Put $J_p(\chi)=1_{p\mid q/\operatorname{cond}\chi}$. The row $W_s=r_s\prod_{p\in s}(1-b_pJ_p)$ costs at most

$$
 r_s\prod_{p\in s}(1+b_p)
 \le\prod_{p\in s}\left(1+\frac2{p-1}\right)
$$

in absolute coefficients. Expand the product and interchange the sums. Among the rows with $d_s\le R$, the set $t$ occurs at most $R/d_t$ times since each corresponding $d_s$ is a distinct multiple of $d_t$. Thus the [total cost](../ProofNotes/RowAverage.lean) is at most

$$
 R\prod_{p\mid q}\left(1+\frac2{p(p-1)}\right)
 \le R\exp\left(\sum_{n\ge2}\frac2{n(n-1)}\right)=e^2 R .
$$

The [square](../ProofNotes/RowSquare.lean) costs $e^4R^2 E$ for a uniform error $E$ in the measurements. The earlier estimate was $R^6 E$.

## Retaining mass below the cutoff

For a finite set $u$ of primes let $T(u)=\prod_{p\in u}p/(p-1)=\sum_{s\subseteq u}r_s$ and $G(u,R)=\sum_{s\subseteq u,\ d_s\le R}r_s$. Write $\mathcal P(q)$ for the prime divisors of $q$. For $q\le Z$ and $u=\mathcal P(q)$, the weighted mean of $\log d_s$ with weights $r_s$ is at most $H=2+\log\log Z$. For an integer $n\ge1$ we have

$$
 n\le\log d_s+\sum_{j=1}^n 1_{d_s\le e^j}.
$$

The estimate for the band in §6 gives $G(u,e^j)\le j+O(1)$. Now [sum over the cutoffs](../ProofNotes/MassLayers.lean) and take $n=\lceil 2H\rceil$. It follows that

$$
 (n-H)T(u)\le n(n+1)/2+O(n),\qquad
 q/\varphi(q)=T(u)\le 2\log\log Z+O(1).
$$

The [proportion](../ProofNotes/MassInclusion.lean) $G(u,R)/T(u)$ can only decrease on adding primes. Take $R=(\log Z)^\kappa$ with $0<\kappa\le1$ and add all primes up to $R$. In the enlarged set $u'$ one has $G(u',R)\ge\log R-O(1)$ by the other side of the band estimate. The integer $q\prod_{p\le R}p$ has this set of prime divisors and is at most $Z^4$ by Chebyshev’s bound. Hence $T(u')\le2\log\log Z+O(1)$ and, uniformly for $u\subseteq\mathcal P(q)$,

$$
 \frac{G(u,R)}{T(u)}\ge\frac\kappa2-o(1).
$$

See [linear_cutoff](../ProofNotes/MassLimit.lean) and its use for subsets in [top_cutoff](../ProofNotes/ExactMain.lean).

## Exact treatment of the sign and of the small primes

Take $x\ge0$, $I=(x,x+Z]$, $Y=x+Z\le2Z^2$ and $Z\le2q(\log Z)^{1-\rho}$ with $q\le Z$. Let $|z_n|\le B\log Y$ in $I$, with $|z_n|\le B\Lambda(n)$ on nonprimes. Put

$$
 H(\chi)=\left|\sum_{n\in I}z_n\chi(n)\right|^2,\qquad
 \mathcal D=\sum_{\substack{n\in I\\(n,q)=1}}|z_n|^2.
$$

Start from all characters modulo $q$ of the given parity, including the principal character if even. A measurement on $s$ sums $H(\chi)$ over those for which $J_p(\chi)=1$ at every $p\in s$. Its value is

$$
 \frac{\varphi(q)}2\mathcal D\prod_{p\in s}b_p^{-1}
 +O\!\left(B^2 Z^2(1+\log\log Z)\right).
$$

Indeed the two congruences from the sign projector are handled by the [pair estimates](endpoints.md) at $q/d_s$. The original coprimality condition is retained. The [sign calculation](../ProofNotes/ExactSigns.lean) absorbs the diagonal discrepancy at levels $q/d_s=1,2$ into the error.

Fix an integer $k\ge2$ and split $\mathcal P(q)=v\sqcup u$ at $k$, with the primes up to $k$ in $v$. Put $P(t)=\prod_{p\in t}(1-1/b_p)$. Impose $J_p=0$ for $p\in v$ by [inclusion and exclusion](../ProofNotes/ExactSmall.lean). This multiplies the main term by $P(v)$ and costs at most $2^{\#v}$ times the error. For the other primes,

$$
 P(u)T(u)\ge\prod_{p\in u}\left(1-\frac1{(p-1)^2}\right)\ge1-\frac1k,
$$

by telescoping over all integers exceeding $k$. Applying the exact count to all primes gives $\varphi^*(q)=\varphi(q)P(v)P(u)$, where $\varphi^*(q)$ counts the primitive characters. See the [product calculation](../ProofNotes/ExactSurvival.lean). Since $2M=\varphi^*(q)+O(1)$, applying the square on $u$ gives a coefficient on $\mathcal D$ of at most

$$
 \frac{\varphi(q)P(v)}{2M\,G(u,R)}
 \le (1+o(1))\frac{T(u)}{(1-1/k)G(u,R)}
 \le \frac{2/\kappa+o(1)}{1-1/k}.
$$

Divide the error by $MG(u,R)^2$. The [mass bounds](parity-count.md) give $q/M\ll(\log\log Z)^2$, so every fixed $\kappa<\rho/2$ gives error $o(B^2 Z\log Z)$. Taking $\kappa$ sufficiently close to $\rho/2$ and $k$ sufficiently large, the [conclusion](../ProofNotes/ExactError.lean) for any $D>4/\rho$ and any $\varepsilon>0$ is

$$
 \frac1M\sum_{\chi\in F}H(\chi)\le D\mathcal D+\varepsilon B^2 Z\log Z
$$

for all sufficiently large $Z$.

Finally take $x=0$, $Z=2X$ and $z_n=\Lambda(n) f(n/X)$. The ordinary prime number theorem gives $\mathcal D\le(1+o(1))N^2$. The [upper second moment](../ProofNotes/ExactMoment.lean) now permits any $C>4/\rho$ in the proof of the first moment. Letting $C$ approach that value within the strict margins gives the stated bounds.

These proofs are independent of nonvanishing and leave the single comparison on the main branch unchanged.
