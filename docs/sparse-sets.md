# Exceptional sets in §9 and arbitrary families of moduli

Consider any set of at least $X^{3/10}$ distinct integers between $X^{3/5}$ and $X$. Averaged over that set, $V(X,q)$ is at least $(1/20-o(1))X\log X$. For each fixed $\varepsilon>0$ and $0<b<2\varepsilon$ the lower bound $(1/20-\varepsilon)X\log X$ holds individually except on a fraction at most $X^{-b}$ of the set. Both estimates hold uniformly in the choice of the set. They allow prime moduli, composite moduli, a mixture, or a selection made using the variances themselves.

This example illustrates how the last paragraph of §9 and the individual results combine. The argument through nonvanishing gives other coefficients for other set sizes and works with arbitrary probability weights.

## Simultaneous estimates

Put $L=\log X$. Use the three class variances at their empirical centres, for the weights $\Lambda(n)$, $\log p$ on primes only and $L$ on primes only. The last variance is $L^2$ times the variance of the prime counts. When $q\not\equiv2\bmod4$, also use the averages of the squared character sums at these three weights over each primitive parity family. Write $M(q)$ for the **least** of the available numbers.

Fix any complex $f$ of bounded variation on $[0,2]$, with $D=\int_0^2 |f(t)|^2\,dt$. Let $J(q,u)$ denote the conjunction of

* $M(q)\ge Xu$,
* the nonprincipal sum of $|A_\chi(f)|^2$ divided by $\varphi(q)$ is at least $XDu$,
* each primitive parity average of $|A_\chi(f)|^2$ is at least $XDu$ if $q\not\equiv2\bmod4$.

Here $A_\chi(f)=\sum_{n\le 2X}\Lambda(n)\chi(n) f(n/X)$. The formal predicate is [`joint f q X u 0`](../ProofNotes/JointBounds.lean). The second assertion still applies to moduli congruent to two modulo four. All estimates below hold for sufficiently large real $X$. The threshold may depend on $f,\varepsilon,b$.

## The full range, including the integer cutoff

Under the hypotheses of Theorem 1.3, the estimates (1.6) and (1.7) hold with their original additive loss $\varepsilon L$ inside the brackets. There exists $b=b(\varepsilon,f)>0$ for which the same exceptional set in $Q\le q\le X$ has size

$$
 \#E \le \frac{P^2}{QX^b}\le \frac{P^3}{X^{1+\delta+b}}.
$$

In particular the set is empty if $P^3\le X$. This proves the final comparison of §9, including the range where retaining an additive one in the count would be insufficient. The second inequality uses $PQ\ge X^{1+\delta}$.

In the normalized version one can take **any** $0<b<2\varepsilon$. For every $0<Q\le X$ and $0<P\le\sqrt X$, the assertion

$$
 J(q,\log(PQ/X)-\varepsilon L)
$$

holds throughout $[Q,X]$ with at most $P^2/(QX^b)$ exceptions. The loss for the weighted sums is now $D\varepsilon L$. Replacing $\varepsilon$ here by $\varepsilon/(1+D)$ gives the original additive convention.

[JointTail.lean](../ProofNotes/JointTail.lean) starts with the common bound $X^\nu(1+P^2/Q)$ in the range of Theorem 1.3. If $P^2\le Q$ then $q^{3/2}\ge PQ\ge X^{1+\delta}$ and the individual estimates settle every modulus. Otherwise the factor in parentheses is at most $2P^2/Q$. Absorbing the two into a smaller power loss removes the additive one.

Set $a=(2\varepsilon-b)/4$ and $P'=P/X^{\varepsilon-a}$. The case $PQ\le X^{1+\varepsilon}$ follows from nonnegativity. In the other case $P',Q$ satisfy the hypotheses with margin $a$. Use the bound just proved, with width loss $aL$ and count loss $X^{2a}$. The width is the one requested and $X^{2a}(P')^2=P^2/X^b$. Normalizing the width when $D=0$ uses only nonnegativity of the weighted moments.

## Width depending on the modulus

For a real parameter $B>0$ define
$$
 W(q,B)=\min\left(\log q-\tfrac12L,\ \tfrac32\log q+\tfrac12\log B-L\right).
$$

For every $B$, the assertion $J(q,W(q,B)-\varepsilon L)$ holds on $1\le q\le X$ with at most $B/X^b$ exceptions. The set may depend on $B$, while the threshold in $X$ is uniform in $B$. To prove it, put $P=\sqrt{\min(X,BQ)}$. The width at the point $Q$ is $W(Q,B)$. Taking $Q$ through the powers of $X^a$ with $a=(2\varepsilon-b)/8$ suffices. The width changes by at most $2aL$ between adjacent points. Apply the previous estimate with loss $(\varepsilon-2a)L$ and exponent $b+a$, then absorb the constant number of sets into $X^a$. See [JointGrid.lean](../ProofNotes/JointGrid.lean).

Choosing $B=k$ for an arbitrary set $S$ of $k$ distinct moduli gives the fraction $X^{-b}$ above. More generally, suppose $k\ge X^r$ and each $q\in S$ satisfies $X^\alpha\le q\le X$. Then

$$
 \frac1k\sum_{q\in S}M(q)\ge
 X L\left(\min\left(\alpha-\tfrac12,\tfrac{3\alpha+r}{2}-1\right)-\varepsilon\right).
$$

The individual version with the same coefficient loses at most the fraction $X^{-b}$. For $\alpha=3/5$ and $r=3/10$ the two coefficients before taking the minimum are $1/10$ and $1/20$, respectively. For a singleton the width reduces to the individual one. For $k\ge X^{1-\alpha}$ it reaches the first term.

## Probability weights

Let $w_q>0$ on $S$, with $\sum_{q\in S}w_q=1$. Then
$$
 \sum_{q\in S} w_q M(q) \ge
 X\left(\sum_{q\in S}w_q W(q,1/w_q)-\varepsilon L\right).
$$
The width is $\log q-L/2-\tfrac12\max(0,\log(Xw_q/q))$. Thus the correction only occurs where $w_q>q/X$.

The total probability of failure of $J(q,W(q,1/w_q)-\varepsilon L)$ is at most $X^{-b}$. To see why variable thresholds are possible, fix $b<b'<2\varepsilon$. In any nonempty subset of $j$ failures take $B$ to be the largest $1/w_q$ there. Since the width increases with $B$, these are all failures at the common $B$. Thus $j\le B/X^{b'}$. Removing an element with weight $1/B$ costs at most $1/(jX^{b'})$. Summing this harmonic bound proves the assertion. [JointWeights.lean](../ProofNotes/JointWeights.lean) handles all finite supports. [JointAverage.lean](../ProofNotes/JointAverage.lean) uses half the initial loss and nonnegativity on the failures to obtain the average.

## The direct sieve on the same sets

For a comparison **without any nonvanishing input**, take $k\ge X^{3/10}$ distinct moduli between $X^{13/20}$ and $X$. The direct sieve gives coefficient $1/40$ and the argument through nonvanishing gives $1/8$. The direct calculation takes $P$ just below $X^{3/8}$. Indeed $4(3/8)-6/5=3/10$, and $13/20+3/8-1=1/40$. With $X^{1/5}$ moduli starting at $X^{2/3}$ the direct coefficient is $1/60$.

For arbitrary $X^\alpha\le q\le X$ in a set of size $k\ge X^r$, define
$$
 v(r)=\min\left(\tfrac12,\max\left(r,\min\left(\tfrac14+\tfrac r2,\tfrac3{10}+\tfrac r4\right)\right)\right),
 \qquad
 C(\alpha,r)=\max\left(\tfrac32\alpha-1,\alpha+v(r)-1\right).
$$

For any $\varepsilon>0$, any $0<b<\varepsilon$ and all sufficiently large $X$ the direct proof gives
$$
 \frac1k\sum_{q\in S}M(q)\ge X L\big(C(\alpha,r)-\varepsilon\big).
$$
It also gives $J(q,(C(\alpha,r)-\varepsilon)L)$ individually, with at most $k/X^b$ exceptions inside $S$. The parameters $\alpha,r$ can vary with $X$. For probabilities $w_q$ use the same formula as above with the width
$$
 W_d(q,B)=L C\left(\frac{\log q}{L},\frac{\log B}{L}\right)
$$
in place of $W(q,B)$. The weighted conclusion holds with the same restriction $0<b<\varepsilon$.

To check the inverse formula for $v(r)$, use [SieveWidth.lean](../ProofNotes/SieveWidth.lean). In units of $L$, an exponent $t\ge1/3$ costs
$$
 \min\big(t,\max(2t-1/2,4t-6/5)\big)
$$
in the [direct count](../PrimeVariance/OptimalSize.lean). This is at most $r$ and $t\le1/2$ precisely when $t\le v(r)$. Lowering $t$ by $h>0$ lowers the displayed cost by at least $h$. If this takes the exponent below $1/3$, the condition $P^3\le X<PQ$ implies $P^2<Q$ and the individual argument applies. The other case $PQ\le X$ already has nonpositive width.

More precisely set $a=(\varepsilon-b)/2$ and $P=X^{v(\log B/L)}$. If $PQ>X^{1+\varepsilon}$ take $P'=P/X^{\varepsilon-a}$. The shifted cutoff and $Q$ satisfy the hypotheses with margin $a$. The loss of $aL$ in the conclusion leaves the desired width, and even with a loss of $X^a$ in the count we get at most $B/X^b$ exceptions. This result is uniform in $B>0$. The grid and harmonic sum arguments are common to both methods.

[SieveProfile.lean](../ProofNotes/SieveProfile.lean) gives the uniform bound and the weighted exceptions. [SieveAverage.lean](../ProofNotes/SieveAverage.lean) gives the averages, `power_exceptions` and the example values. For $1/2\le\alpha\le1$ and $r\ge0$, `comparison` proves
$$
 C(\alpha,r)\le\min(\alpha-1/2,(3\alpha+r)/2-1).
$$
The two methods give the same coefficient $\alpha-1/2$ for every $r\ge1/2$ in this range. Their available rates for the exceptional fraction still differ. The direct proof uses the ordinary prime number theorem, Vaughan's identity and the large-value estimates of the direct route.

## Scope and verification

[JointMain.lean](../ProofNotes/JointMain.lean) closes the eight results of the first method using the included proof of nonvanishing via `uniform_prime_twists`. The intervening files state their reliance on this input explicitly. The direct individual argument only uses the ordinary prime number theorem. The direct exception estimate of [the original comparison](https://github.com/Vulkin-prog/prime-variance-lean/tree/ee507c1dca1c2d8ad825ade691d9069d1abea1ce) remains available independently of nonvanishing. The 21 targets are unchanged.

These extensions concern [Brice Pouly’s first edition](https://doi.org/10.5281/zenodo.25442185). No priority claim is intended. OpenAI Codex (GPT-6) developed and checked these proofs in Lean 4.37.1. See the [reproduction instructions](exponential-law.md#reproduction-on-this-branch).
