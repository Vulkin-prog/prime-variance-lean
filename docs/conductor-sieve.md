# A first moment at every primitive modulus near the endpoint

## The sum in Corollary 12.2

Fix $\rho>0$. Let $f$ be complex and of bounded variation on $[0,2]$, with $\|f\|_2>0$. Write $L=\log X$ and

$$
 A_\chi(f)=\sum_{n\le 2X}\Lambda(n) f(n/X)\chi(n),\qquad N=\|f\|_2\sqrt{XL}.
$$

Let $F$ consist of the primitive characters of either prescribed parity at a single modulus $q$, and put $M=\#F$. There exists $C=C_\rho\ge1$ independent of $f$ such that, for all sufficiently large $X$ depending on $\rho,f$, uniformly for

$$
 X/L^{1-\rho}\le q\le X,\qquad q\not\equiv 2\bmod4,
$$

one has $M>0$ and

$$
 \frac{N}{6\sqrt C}\le
 \frac1M\sum_{\chi\in F}|A_\chi(f)|\le (\sqrt C+1)N,
 \qquad
 \#\{\chi\in F: |A_\chi(f)|\ge N/8\}\ge\frac{M}{64 C^2}.
$$

See [at_one_modulus](../ProofNotes/ConductorWeights.lean). Neither an average over $q$ nor an upper bound on $\omega(q)$ is required. The argument gives no fixed $q$ of order $X^\lambda$ with $\lambda<1$. The original Corollary 12.2 covers dyadic blocks beginning at $X^{2/3+\delta}$.

In the special case $f=\mathbf1_{[0,1]}$, [every_primitive and primitive_example](../ProofNotes/ConductorFirst.lean) give simultaneous bounds for the three sums up to $X$ in the [first moment note](first-individual.md). The minimum of their absolute values is averaged in the lower bound. On the subrange where $2^{\omega(q)}X\le qL^{1-\rho}$ the first note gives sharper explicit constants.

## A varying list of weights

The [sharper comparison](weight-lists.md) below the level of the main term allows any $\alpha<2$, and even a sufficiently small positive multiple of $L^2$. The shorter proof here explains the initial range.

Fix $0\le\alpha<\min(1,\rho)$. At a given $X,q,\sigma$, select any list $G$ of at most $L^\alpha$ distinct real functions $g$ on the positive integers. Require $\log p\le g(p)\le\log(2X)$ at primes and $0\le g(n)\le\Lambda(n)$ at other integers up to $2X$. Replace $\Lambda$ by $g$ in $A_\chi(f)$ to obtain $A_{\chi,g}(f)$. Include the original $A_\chi(f)$ alongside this list. Write $m_\chi,B_\chi$ for the least and greatest of their absolute values.

For a constant $C=C_{\rho,\alpha}\ge1$, every $\varepsilon>0$ and every fixed $0\le t<2^{-5/4}$, uniformly in the choice of list,

$$
 \frac{1/\sqrt{32}-\varepsilon}{\sqrt C} MN
 \le \sum_{\chi\in F}m_\chi
 \le \sum_{\chi\in F}B_\chi
 \le (\sqrt C+\varepsilon) MN,
$$

$$
 \#\{\chi\in F:m_\chi\ge tN\}\ \ge\
 \frac M{C^2}\left((2^{-5/3}-t^{4/3})^3-\varepsilon\right).
$$

Moreover $\sum_{\chi\in F}\sum_{g\in G}|A_\chi(f)-A_{\chi,g}(f)|^2=o(MN^2)$. The list is selected before summing over the characters. [individual_simultaneous](../ProofNotes/ConductorWeights.lean) bounds the two moments using [explicit envelopes](../ProofNotes/ConductorMany.lean), so each character may use a different member of the chosen list.

The [explicit version](endpoint-constants.md) permits every $C>4/\rho$ when $0<\rho\le1$. It uses the error $e^4 R^2 E$ and treats the small primes and the parity exactly before applying the sieve.

## Why the number of prime factors drops out

For $s$ a subset of the prime divisors of $q$ put $d_s=\prod_{p\in s}p$. The condition $J_s(\chi)=1$ that $d_s\mid q/\operatorname{cond}\chi$ selects exactly the [lifts](../ProofNotes/ConductorLevel.lean) from $q/d_s$. Under the uniform law on all characters modulo $q$, its probability is

$$
 \frac{\varphi(q/d_s)}{\varphi(q)}=\prod_{p\in s}b_p^{-1},
 \qquad b_p=\begin{cases}p & p^2\mid q,\\ p-1 & p\parallel q.\end{cases}
$$

Put $r_s=1/\varphi(d_s)$ and $W_s=r_s\prod_{p\in s}(1-b_pJ_{\{p\}})$. The product law makes these rows [orthogonal](../ProofNotes/ConductorBasis.lean). The second moment of row $s$ equals $r_s^2\prod_{p\in s}(b_p-1)\le r_s$. On primitive characters $W_s=r_s$.

Suppose a nonnegative function $H$ on the characters satisfies

$$
 \left|\sum_\chi J_s(\chi)H(\chi)-D\prod_{p\in s} b_p^{-1}\right|\le E
$$

for all $s$, with $D,E\ge0$. Square the sum of the rows for $d_s\le R$ and put $G_R=\sum_{d_s\le R}r_s$. On the primitive family the square is exactly $G_R^2$. Expanding row $s$ into indicators costs at most $r_s\prod(1+b_p)\le d_s^2$ in absolute values. At most $R$ rows occur. Thus the [finite upper bound](../ProofNotes/ConductorProbe.lean) is

$$
 G_R^2\sum_{\chi\in F}H(\chi)\ \le\ D G_R+R^6 E .
$$

For $q\le Z$, $Y=(\log Z)^\kappa$ and $R=Y^8$, with $\kappa>0$ fixed and $Z$ sufficiently large, one has

$$
 \frac q{\varphi(q)}\le 2\exp(4/\kappa)\,G_R.
$$

Indeed the logarithmic cost of removing primes $p>Y$ is at most $2\sum_{p\mid q}(\log p)/p$ divided by $\log Y$. The sum is at most $2+\log\log Z$. For the remaining primes the $r_s$-weighted mean of $\log d_s$ is at most $4+\log Y$. The [truncation](../ProofNotes/CutoffProduct.lean) keeps at least half the mass.

## The diagonal does not change with the level

For $x\ge0$, let $I=(x,x+Z]$ with $x+Z\le2Z^2$. Let $H(\chi)=|\sum_{n\in I}z_n\chi(n)|^2$, where $|z_n|\le B\log(x+Z)$ and $|z_n|\le B\Lambda(n)$ on nonprimes. In the sum over lifts, keep only integers coprime to the original modulus $q$. Thus

$$
 D=\varphi(q)\mathcal D,\qquad
 \mathcal D=\sum_{\substack{n\in I\\(n,q)=1}}|z_n|^2
$$

works at every level. The [pair bound](endpoints.md) gives $E\ll B^2 Z^2$ uniformly, since the $\varphi(q/d_s)$ from orthogonality cancels the denominator in the estimate for equal residues. Divide the sieve inequality by $G_R^2 M$. For any nonempty primitive parity the [sharp lower bound](parity-count.md) $qM\ge15\varphi(q)^2/64$ cancels both powers of $q/\varphi(q)$ in the error. This gives, for fixed $\eta>0$ and all $q\le Z$ with $M>0$,

$$
 \frac1M\sum_{\chi\in F} H(\chi)
 \ll_\eta \mathcal D+\frac{B^2 Z^2}{q}(\log Z)^\eta .
$$

See [energy_bound](../ProofNotes/ConductorEnergy.lean) with $\kappa=\eta/48$. This is a one-sided estimate with a constant on the diagonal. The [earlier two-sided estimate](endpoints.md) retains the leading constant one under its stronger restriction on $q$.

To conclude, set $x=0,Z=2X$ and take $z_n=\Lambda(n) f(n/X)$. The ordinary prime number theorem gives the required [upper bound for the diagonal](../ProofNotes/ConductorWeight.lean). For the difference of two admissible weights one has $\mathcal D\ll_f X$ by the [gap estimate](../ProofNotes/ConductorGap.lean). Choosing $\eta<\rho-\alpha$ [absorbs the sum of the errors](../ProofNotes/ConductorScale.lean) for the entire list. The [four-thirds argument](first-individual.md) then applies to the common lower envelope.

All of these deductions are independent of the nonvanishing input. They are separate from the single comparison on the main branch.
