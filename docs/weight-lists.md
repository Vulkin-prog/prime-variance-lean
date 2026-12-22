# Simultaneous changes of prime weights

## One set of large characters

Write $L=\log X$ and fix $0<\rho\le1$. Consider one modulus

$$
 \frac X{L^{1-\rho}}\le q\le X,\qquad q\not\equiv2\bmod4.
$$

Write $F$ for the primitive characters of either prescribed parity and $M=\#F$. Let $f$ be complex and of bounded variation on $[0,2]$, with $\|f\|_2>0$. Put $N=\|f\|_2\sqrt{XL}$.

Choose a finite set $G$ of real functions. For $n\le2X$ require

$$
 \log n\le g(n)\le\log(2X)\quad(n\text{ prime}),\qquad
 0\le g(n)\le\Lambda(n)\quad(n\text{ composite or } n=1).
$$

For complex coefficients in the ball $\sum_{g\in G}|r_g|^2\le1$, put

$$
 u_r(n)=\Lambda(n)+\sum_{g\in G}r_g(g(n)-\Lambda(n)),\qquad
 A_\chi(r)=\sum_{n\le 2X}u_r(n) f(n/X)\chi(n).
$$

The zero vector gives the sum in the paper. Each coordinate vector gives a member of the list. The ball also contains all convex combinations of these weights. The combined weight $u_r$ may be complex and need not satisfy the original bounds on $g$.

There exists $C=C_\rho\ge1$ independent of $f$. For each such $f$ there is $\delta=\delta_{\rho,f}>0$ such that for every sufficiently large $X$, every eligible $q$ and every list of size at most $\delta L^2$,

$$
 \frac{MN}{6\sqrt C}
 \le \sum_{\chi\in F}\inf_r |A_\chi(r)|
 \le \sum_{\chi\in F}\sup_r |A_\chi(r)|
 \le (\sqrt C+1) MN,
$$

$$
 \#\{\chi\in F: |A_\chi(r)|\ge N/8\text{ for every }r\}\ge M/(64 C^2).
$$

The list may depend on $X,q$ and the parity. Once the list has been fixed, the coefficients may depend on the character. In particular any fixed exponent $\alpha<2$ is allowed in the list size $L^\alpha$.

The [Lean statement](../ProofNotes/LateMixtures.lean) bounds explicit lower and upper envelopes for each character. Use **whole_ball** with **sixth**, **eighth** and **sixty_fourth** from [FirstConstants](../ProofNotes/FirstConstants.lean). More generally $1/6$ can be any $a<1/\sqrt{32}$ and $1/8$ any $0\le t<2^{-5/4}$, with $1/64$ replaced by any $c<(2^{-5/3}-t^{4/3})^3$. The one in the upper bound may be replaced by any positive error tolerance. The size multiplier $\delta$ and the threshold on $X$ may then depend on these choices. See [powers_below_two](../ProofNotes/LateResults.lean) for the list alone.

The [explicit constants](endpoint-constants.md) give the first moment between $\sqrt\rho/12$ and $3/\sqrt\rho$ times $MN$, with a common set of at least $\rho^2 M/1024$ characters at threshold $N/8$.

## Cost of changing one weight

Let $I=(x,Y]$ where $x\ge0$, $Z=Y-x$, $Y\le2Z^2$ and $\ell=\log Z$. For two weights $g,h$ as above with $Y$ in place of $2X$, and arbitrary $|z_n|\le B$, the [mean square estimate](../ProofNotes/LateEnergy.lean) is

$$
 \frac1M\sum_{\chi\in F}
 \left|\sum_{n\in I}(g(n)-h(n))z_n\chi(n)\right|^2
 \ll_\rho B^2 Z/\ell .
$$

Here $Z\le2q\ell^{1-\rho}$, $q\le Z$, $q\not\equiv2\bmod4$, and $Z$ is sufficiently large. No estimate for the number of primes in a short interval is needed.

1. For a prime $p\in I$ put $\Delta_p=\log(Y/p)$. Then

$$
 \log Y\sum_{p\in I}\Delta_p^2\le1376 Z .
$$

If $x\ge Z$, use $\Delta_p\le1$ and the earlier [first-power bound](../ProofNotes/WindowLog.lean). If $x\le Z$, use $\log Y=\log p+\Delta_p$. Chebyshev’s inequality for the sum of $\Lambda$ and summation by parts give $\sum_{n\le Y}\Lambda(n)\log^2(Y/n)\le256Y$. Summing $\log^3(Y/n)$ over all positive integers up to $Y$ costs at most $432Y$. These two estimates give the [bound on the diagonal](../ProofNotes/LateDiagonal.lean).

2. Retain the primes with $Y\le p\ell^8$. On this part $|g(p)-h(p)|\le 8\log\ell\le\ell^{\rho/3}$ eventually. Apply the [conductor sieve](conductor-sieve.md) with exponent $\rho/3$ and coefficient bound $B\ell^{\rho/3}/\ell$ times $\log Y$. The term beyond the diagonal costs at most a constant times

$$
 B^2\ell^{\rho-2} Z^2/q\le 2 B^2 Z/\ell .
$$

3. Each [discarded prime](../ProofNotes/LateTerms.lean) is at most $2Z/\ell^8$. The total Mangoldt weight of the proper powers in $I$ is $O(\sqrt Z)$ by the [local estimate](../ProofNotes/LocalPowers.lean). The discarded coefficients therefore have sum of squares at most $19 B^2 Z/\ell^6$ eventually. At the single modulus the [large sieve of Lemma 4.1](../ProofNotes/LateRemainder.lean) costs at most $60Z$. Since $Z\le16\ell^3 M$ eventually, division by $M$ makes this contribution negligible on the scale $B^2 Z/\ell$.

Take $Z=2X$, $x=0$, $z_n=f(n/X)$ and $h=\Lambda$. The [sum of the errors](../ProofNotes/LateLists.lean) over the list satisfies

$$
 E_\chi^2=\sum_{g\in G}|A_\chi(e_g)-A_\chi(0)|^2,\qquad
 \sum_{\chi\in F} E_\chi^2\ll_{\rho,f} M N^2\,\#G/L^2 .
$$

Here $e_g$ denotes the coordinate vector of $g$. Cauchy’s inequality gives $|A_\chi(r)-A_\chi(0)|\le E_\chi$ on the whole ball. Apply the [four-thirds argument](first-individual.md) to the lower envelope $\max(0,|A_\chi(0)|-E_\chi)$, choosing $\delta$ small enough for the prescribed margins.

## Why the whole ball has exponent two

Take $f$ to be the indicator of $[0,1]$. Write $d=1/(2L)$ and $k=\lceil 8L^2\rceil$. Choose $k$ distinct real numbers $s$ in $[0,d/4]$. For each $s$ use the pair

$$
\begin{array}{c|cc}
 n\le X &g_{s,+}(n)&g_{s,-}(n)\\ \hline
 n\text{ prime} & (1+s+d)\Lambda(n)&(1+s)\Lambda(n)\\
 n\text{ otherwise} & \Lambda(n)&(1-d)\Lambda(n).
\end{array}
$$

For $n>X$ both weights equal $\Lambda(n)$. The largest increase on primes is at most $5/8<\log 2$, so both weights are admissible. All $2k$ values at the prime 2 are [distinct](../ProofNotes/LateDirections.lean). For every $n\le X$ the difference of each pair is $d\Lambda(n)$. Give the first member coefficient $-2L/k$ and the second $2L/k$. The squared norm is $8L^2/k\le1$, and their total change is $-\Lambda(n)$. Thus **one coefficient vector gives zero for every character**.

The [construction](../ProofNotes/LateZero.lean) uses fewer than $16L^2+2$ weights. It rules out a larger exponent for the entire ball. The exact best multiplier of $L^2$ and the largest possible size of a plain list of admissible weights remain undetermined here.

All statements above use the direct argument. They are separate from the single comparison on the main branch.
