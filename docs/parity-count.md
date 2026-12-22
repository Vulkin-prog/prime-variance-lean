# Counting primitive characters of either parity

## Exact support and optimal constants in §3

Write $m_\sigma$ for the cardinality at $q>0$ and $N=\varphi^*(q)$. Equation (3.1) at $n=m=1$ gives

$$
  2m_\sigma=N+\sigma\sum_{d\mid(q,2)}\mu(q/d),\qquad |2m_\sigma-N|\le1.
$$

For odd $q$, just one term occurs. If $4\mid q$, the term $\mu(q)$ vanishes. At $q\equiv2\bmod4$, both families are empty. The error in (3.2) is therefore at most half a character. The [exact criterion](../ProofNotes/ExactParity.lean) is as follows.

| Modulus | Even | Odd |
| --- | ---: | ---: |
| $q\equiv 2\bmod4$ | 0 | 0 |
| $1,12$ | 1 | 0 |
| $3,4$ | 0 | 1 |
| Every other positive integer | positive | positive |

Indeed $N=1$ exactly at the four singletons, by multiplication of the local factors $p-2$ at $p$ and $p^{j-2}(p-1)^2$ at $p^j$, $j\ge2$.

At any sign with $m_\sigma>0$ one has

$$
 \frac q{m_\sigma}\le\frac54\tau(q)^2,\qquad
 \frac{15}{64}\varphi(q)^2\le q m_\sigma\le\varphi(q)^2.
$$

All three constants are optimal. They are attained at $q=5$ even, $q=15$ odd and $q=4$ odd, respectively. The [divisor bound](../ProofNotes/DivisorConstant.lean) refines the cost of division in §3. The [totient bound](../ProofNotes/TotientConstant.lean) sharpens the normalization in the [endpoint comparison](endpoints.md). These are finite statements. The estimates for sufficiently large $q$ in the first edition remain valid.

For $N\ge2$ one has $3m_\sigma\ge N$. In $N\tau(q)^2/q$ each local factor is at least one. At least one prime power other than $3$ and $4$ occurs. Its factor is at least $12/5$, since the factors are $4(p-2)/p$ at $p$ and $(j+1)^2(1-1/p)^2$ at $p^j$ with $j\ge2$. This gives the divisor bound. For $N=1$ use $q\le N\tau(q)^2$ directly.

For the other bounds the [exact product](../ProofNotes/PrimitiveProduct.lean) is

$$
 \frac{qN}{\varphi(q)^2}=
 \prod_{p\parallel q}\left(1-\frac1{(p-1)^2}\right).
$$

If $1\le N\le3$, only $3,5$ can occur to exponent one. The product is at least $45/64$. Use $m_\sigma\ge N/3$. For $N\ge4$ integrality gives $m_\sigma\ge2N/5$. Include every integer $p\ge3$ except $4,6$ in the product. The full product telescopes to $1/2$, so the omissions raise its limit to $(1/2)(9/8)(25/24)=75/128$. Multiplication by $2/5$ gives the lower constant $15/64$ again.

## The dyadic block in Corollary 12.2

The count in [§12](https://doi.org/10.5281/zenodo.25442185) gives each primitive character the same mass, across all conductors in a dyadic block. A uniform probability distribution on conductors would give different weights.

For $Q\ge1$ real, let $N_\sigma(Q)$ be the sum of the cardinalities of the primitive families of parity $\sigma$ over the integers $Q<q\le 2Q$. In [ParityCount.lean](../ProofNotes/ParityCount.lean), **PrimeVariance.Fractional.parity_mass** proves
$$
\left|N_\sigma(Q)-\frac{3Q^2}{4\zeta(2)^2}\right|
        \le 10Q(1+\log(2Q))^2.
$$
Here $1/\zeta(2)=6/\pi^2$. The limit of $N_\sigma(Q)/Q^2$ is **parity_mass_limit**. The formula applies to either sign, including the empty families at $q\equiv2\bmod4$.

## Two inversions

Put $S_u(x)=\sum_{n\le x}u(n)$ over positive integers. If $|A|\le1$ and $|S_u(y)-Ay^2|\le Cy$ for $1\le y\le x$, then
$$
 \left|S_{\mu*u}(x)-\frac{A x^2}{\zeta(2)}\right|
 \le x\big(C(1+\log x)+2\big).
$$
Indeed, the sum equals $\sum_{d\le x}\mu(d)S_u(x/d)$. The contribution from the error costs at most $Cx\sum_{d\le x}1/d$. Extending the main term to infinity costs at most $x^2/\lfloor x\rfloor\le2x$, by telescoping the reciprocals of consecutive integers. Mathlib gives the value of the series for $\mu$ at 2.

Start with $u(n)=n$ and $A=1/2$, $C=1$. The first inversion gives $\varphi$, with error at most $x(3+\log x)$. The second gives the number of primitive characters, with error at most $5x(1+\log x)^2$. Subtract at $2Q$ and $Q$, then use the parity error of at most one character per conductor from §3.

The [comparison proof of Corollary 12.2](../PrimeVariance/ConductorDensity.lean) only needs two-sided bounds up to absolute constants. It obtains them by counting a subset of the conductors. The present note recovers the leading term in the written argument and supplies a finite error. OpenAI Codex (GPT-6) developed and checked it on the same Lean version as the paper project. For reproduction see the [commands](exponential-law.md#reproduction-on-this-branch).
