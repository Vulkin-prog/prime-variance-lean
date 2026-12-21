# Counting by parity in Corollary 12.2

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
