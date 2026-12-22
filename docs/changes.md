# Research notes for a future revision

Reference text [Zenodo v1](https://doi.org/10.5281/zenodo.25442185), PDF SHA-256
`981f8b3803a1526e608da13a029c9e6295448ff171f4d2e7d7247eedab1231d9`.

## §1 · Exact cost of a change of centre

The proof of the second assertion of Theorem 1.1 uses minimality of the empirical mean. The identity proved in **shift_to_X** gives the precise difference

$$
\sum_a^* (\psi(X;q,a)-X/\varphi(q))^2
= V(X,q) + \frac{(X-\psi_q(X))^2}{\varphi(q)}.
$$

This also follows for arbitrary real weights and either cutoff from **varianceAt_eq**. It clarifies why no estimate for the mean is needed here. This is an optional clarification. The original argument is correct.

## Analytic dependencies

Expanding the squares leaves a subtractive term of order at least $X^2/q$ on the main scale. The positive diagonal on its own cannot give the claimed bound. The mixed moment and the cost of the Ramanujan test in §2 supply a positive contribution. The cardinality estimates for each parity give the required normalisation in Theorem 1.2.

The alternative proof uses the half-plane nonvanishing of Dirichlet L-functions. [PrimeResults.lean](../PrimeResults.lean) proves **uniform_prime_twists** by applying the analytic bridge to **New.grh**. This discharges the input in the statements of the paper. The dependencies are much larger than in v1, which uses a different analysis of the mixed sum. The copy of the external proof, its authors and the exact revisions are documented in [NOTICE](../NOTICE).

## §3 · Counts with explicit errors

For $q>0$ the two counts obey

$$
2m_{q,\sigma}=\varphi^*(q)+\sigma\left(\mu(q)+\mathbf 1_{2\mid q}\mu(q/2)\right).
$$

The formula is **twice_card_family**. It follows by applying the parity projection at 1. Only $r=1,2$ can divide the difference $1-(-1)$. The error in (3.2) is therefore at most one for each parity.

Write $\tau(q)$ for the number of divisors. For $q\not\equiv 2\pmod4$, the local factors give $q\le \varphi^*(q)\tau(q)^2$ by multiplication over coprime factors (**phiStar_lower**). For all sufficiently large such $q$, both families are nonempty and $q\le4m_{q,\sigma}\tau(q)^2$ (**eventually_family_lower**). These finite inequalities make the loss from normalisation explicit.

## §6 · A finite bound for the fraction moment

**Proved in Lean.** Write $F=\mathcal F_{q,\sigma}$ and $E=\sum_i |c_i|^2$. For pairwise distinct positive rational numbers $x_i=d_i/j_i$ with $d_i\le U$, $j_i\le J$ and both entries units modulo $q$, **FractionBox.second_moment** proves

$$
\left|\sum_{\chi\in F}\left|\sum_i c_i\chi(x_i)\right|^2-|F|E\right|
\le 2 UJ \tau(q) E .
$$

This holds for every positive modulus including those with an empty family. The normalised statement requires a nonempty family. Presentations of the fractions need not be reduced. The estimate holds without $UJ\le q$, though only some ranges give a small relative error. The asymptotic statement **lemma_6_1** bounds the absolute error of the mean by $UJq^{-1+\varepsilon}E$ for each $\varepsilon>0$ and all sufficiently large $q\not\equiv2\pmod4$, uniformly in both signs, the rectangle, and the coefficients.

### A direct count for both signs

For one fixed residue modulo $r\mid q$, include both signs of each fraction that give this residue. Two distinct signed fractions $d/j,d'/j'$ in the fibre have $r\le |dj'-jd'|$. Send them to the points where the rays through $(dJ,jU)$ and $(d'J,j'U)$ meet the top and the two vertical sides of $[-1,1]\times[0,1]$. Each vector has maximum norm at most $UJ$. Hence the two boundary points have determinant of absolute value at least $r/(UJ)$.

Parametrise these three sides by distance along the boundary, starting at the midpoint of the top and using negative coordinates to the left. The coordinates run from $-2$ to $2$. Moving one coordinate of a boundary point by $h$ changes its determinant against a fixed boundary point by at most $|h|$. The distance along the boundary is thus at least $r/(UJ)$. Packing in this interval gives at most $1+4UJ/r$ signed fractions. This replaces the split into dyadic denominator ranges and removes the additive logarithm in the fibre bound.

### Passing to the moment

For a fixed row $i$, the positive copy of $x_i$ accounts for at least one of the points. The sum of both multiplicities over $j\ne i$ is therefore at most $4UJ/r$. In (3.1), use $|\mu|\le1$ and $\varphi(r)\le r$. The sum of the absolute values of the off-diagonal entries in each row is at most $2UJ\tau(q)$. The diagonal is exactly $|F|$. The kernel has symmetric absolute values, so $2|c_i c_j|\le |c_i|^2+|c_j|^2$ gives the finite bound. This proof includes the case when the two signs agree modulo $r$.

## §4 · A discrete large sieve with a fixed factor

**Proved in Lean.** For arbitrary subsets of the primitive characters with moduli $sa$, where $1\le s\le 2S$ and $a\mid e$, **lemma_4_1** gives the constant $28M+16S^2 e$ for (4.1) and the adjoint. The original proof uses a derivative and integrals over arcs. A finite alternative suffices for the rational frequencies that occur here. The numerical constant is larger.

Suppose $x_i$ have common denominator $L$ and circular spacing at least $1/B$. Set $A=\lceil 6M+B\rceil$ and $N=AL$. After moving the frequencies of a polynomial to $[0,M]$, multiply its adjoint sum at $m$ by

$$
\sum_{0\le h<L} e(mh/N).
$$

All terms have real part at least $1/2$. The new frequencies $x_i+h/N$ are distinct modulo 1 and lie on the grid of denominator $N$. After extending the nonnegative sum of squares to a full period, orthogonality gives $NL\sum_i |b_i|^2$. Dividing by $L^2/4$ leaves the bound $4A\le 28M+4B$ for $M\ge1$. Finite duality gives the direct inequality as well.

Two reduced fractions with denominators $sa$ and $s'a$ have a common denominator $ss'a\le 4 S^2 e$. One may therefore take $B=4 S^2 e$. For a primitive character the Gauss sum has absolute value $\sqrt{sa}$. After the Gauss expansion, extending the sum to all characters and using Parseval costs a factor $\varphi(sa)/(sa)\le1$. This keeps the linear dependence on $e$.

The intermediate result **LargeSieve.sieve** allows any injectively indexed list of moduli such that each pair, including equal pairs, has some common multiple at most $B$.

## §5 · A paired moment without separating the conductors by Fourier inversion

**Proved in Lean.** In the notation of Lemma 5.1 put $T=Sa$, $D=S^2e$, $E=\sum |z_n|^2$. For any Schwartz function $W$ and $0<\delta\le1$, **lemma_5_1** proves

$$
\sum_{\omega\in F}|D_N(\omega)K_\omega|^2
\le C_{\delta,W}(N\sqrt T)^\delta E H(N\sqrt T+D).
$$

Here $N$ is an upper support bound, so use $2N$ for a dyadic block $[N,2N]$. The estimate holds for every $H>0$. The family may be restricted arbitrarily within the primitive characters of the indicated conductors, all greater than one. In the paper $S\ge X^{\lambda/8}$ and this restriction is automatic. Since $a\mid e$, taking square roots and using $E\le NX^{o(1)}$ on polynomial scales gives (5.4) in the notation of v1.

### Variable-length summation by parts

The core estimate **Paired.variable_moment** handles a different length $h_\omega\in[R,2R]$ in each row. Let $j\ge1$, put $v_j=1+j/R$ and $w_j=1/(Rv_j^2)$. The inequality $\sum w_j\le1$ follows by comparison with the telescoping differences of $R/(R+j)$. The first derivative bound for a Schwartz function gives

$$
|W(j/h_\omega)-W((j+1)/h_\omega)|\le C_W w_j/v_j^2.
$$

Apply Abel summation and weighted Cauchy with $w_j$. The resulting square is bounded by the weighted sum of the squares of the products of $D_N$ with the ordinary character prefixes, with weights $C_W^2 w_j/v_j^4$. For each prefix multiply out the polynomials. Grouping by products and applying Cauchy on the divisors bounds the squared coefficient norm by $jE\max_{n\le Nj}\tau(n)$. Lemma 4.1 now applies. With $X_0\ge NR$, use $j\le Rv_j$, $Nj+D\le (NR+D)v_j$ and $\tau(n)\ll_\delta X_0^\delta v_j$. Together these cost at most three powers of $v_j$. This argument works even for $R<1$.

For $H\le\sqrt T$ conjugate the short sum and use $R=H$. Otherwise exact Poisson summation (**Smooth.poisson_character**) replaces the length by $sa/H$ and introduces a factor of squared absolute value $H^2/(sa)$. Take $R=T/H$ so that this factor times $R$ is at most $H$. This removes the dyadic separation of the dual weight and the truncation at a large power of $X$ in the proof of Lemma 5.1. It does not change the main power saving.

## §6 · The cost of the test

**Exact reduction proved in Lean.** Write each squarefree index uniquely as $\ell=ad$ with $a\mid q$ and $(d,q)=1$. On units modulo $q$ we have $c_{ad}(n)=\mu(a)c_d(n)$. Let $B_a$ denote the test restricted to the remaining indices $d$ with $ad\in I$, with coefficients $\mu(d)/\varphi(d)$. Then

$$
B=\sum_{a\mid q}\frac{\mu(a)^2}{\varphi(a)}B_a,
\qquad
|B|^2\le\frac{q}{\varphi(q)}
\sum_{a\mid q}\frac{\mu(a)^2}{\varphi(a)}|B_a|^2.
$$

This applies Cauchy before estimating the mean. The factor is exact by **local_mass**. The test on every slice has the same transformation. For each denominator, expand the Ramanujan sum over divisors, apply Poisson to the multiples and invert the divisor sum to impose coprimality of the new numerator. Combining the positive and negative frequencies in one parity family gives **test_dual_norm**. For $Y=X/q$ we get

$$
|B_a|^2=XY\left|\sum_d\frac{\mu(d)}{\varphi(d)}
\sum_{\substack{j>0\\(j,dq)=1}}
G_\sigma(jY/d)\chi(d)\overline{\chi(j)}\right|^2.
$$

### A single range for the diagonal

**Proved in Lean.** Put $D=X^\lambda$. For every fixed $\varepsilon>0$, **Cost.subset** and **cost_power** give, uniformly in the parameters of Proposition 2.2,

$$
\mathbb E|B_\chi|^2
\le XH_I\|\Phi\|_2^2+X^{1-\lambda+\varepsilon}
$$

for all sufficiently large $X$. This also holds for a subset of the squarefree indices of $I$, using its own mass. It is an upper bound. The proof allows any Schwartz function vanishing on the nonpositive half-line. The paper's compactly supported test is a special case.

For any Schwartz function $W$, Poisson and the quadratic decay bound applied to the nonzero frequencies give

$$
\sum_{n\in\mathbb Z} W(nt)=t^{-1}\int W+O_W(1)
\quad (t>0).
$$

For $t\ge1$ estimate the samples directly by the same decay bound. Use $W=|G_\sigma|^2$. The positive and negative samples have equal absolute values. Plancherel applied to $\Phi(x)+\sigma\Phi(-x)$ gives $2\|\Phi\|_2^2$ since the summands have disjoint nonzero sets. Möbius inversion for $(j,dq)=1$ now yields, for any subset of the positive frequencies,

$$
\sum_{j}|G_\sigma(jY/d)|^2
\le \frac{\varphi(dq)}{dq}\frac{d}{Y}\|\Phi\|_2^2+C_\Phi\tau(dq).
$$

There is no zero term because $dq>1$. The density cancels one factor $\varphi(d)$ and the local factor $q/\varphi(q)$ from Cauchy. The remaining main term sums to the claimed mass by **bandMass_slices**.

For the error it suffices to keep the common factor $a$ until the last sum. In the slice $ad\ge YD$,

$$
\frac{Y}{\varphi(d)}\le \frac{a}{D}\tau(d).
$$

Thus every row of the sampling error is bounded by $C_\Phi\tau(dq)\tau(d)a/(D\varphi(d))$. The factor $a$ is harmless since its outside weight is $1/\varphi(a)$ and $a/\varphi(a)\le\tau(a)$. This removes the split at $YX^{\lambda/2}$ in v1. The error from sampling improves from $X^{-\lambda/2+o(1)}$ to $X^{-\lambda+o(1)}$ after division by $X$.

### Finite estimate and truncation

For $J=PD/Y$, all remaining fractions are distinct and $PJD\le q$. Lemma 6.1 in its finite form controls the relative error by $2PJ\tau(q)/m_{q,\sigma}$. Beyond $J$, reserve two powers of Schwartz decay for summability and take arbitrarily many more powers of $D^{-1}$. The normalized squared tail is eventually at most $D^{-2}$. The elementary inequality for the square of a sum with factors $1+1/D$ and $1+D$ absorbs the cross term.

Let $K$ bound the divisor counts up to $X^2$, the masses of subsets of $[1,X]$, the energy and the sampling constant. Under the explicit size and tail conditions in **Cost.finite**, the error after division by $X$ is at most $37K^{10}/D$. Taking $K=X^{\varepsilon/11}$ works for large $X$ and absorbs the constant. This argument sharpens the auxiliary estimate. The width of the band used in Proposition 2.1 remains a separate constraint on the final lower bound.

## §3 · A single conductor sum for each translate

**Proved in Lean.** Write $x=\pm n$, $w=-kr$, $\ell=uv$ squarefree, $u\mid e$ and $(v,e)=1$. Assume $(x,ve)=1$. Write $C_c(x,w)$ for the sum of $\chi(x)\overline{\chi(w)}$ over the primitive characters of conductor $c$. The identity **Translate.expand_full** gives

$$
\mathbf1_{e\mid x-w}c_{uv}(x-w)=
\frac{\varphi(u)\mathbf1_{(w,e)=1}}{\varphi(e)}
\sum_{st=v}\frac{s}{\varphi(s)}
     \frac{\mu(t)c_t(w)}{\varphi(t)}
     \sum_{a\mid e} C_{sa}(x,w).
$$

On the support of the divisibility condition the factor for $u$ equals $\varphi(u)$. Expand $c_v$ over $b\mid v$ and apply one orthogonality identity modulo $be$. Group its characters by their exact conductor, uniquely $sa$ with $s\mid b$, $a\mid e$. For fixed $s$ the remaining sum over $b/s$ is exactly **moebius_ramanujan**. The principal case $sa=1$ is included. This performs the separation and conductor inversion together. It avoids introducing a pair of characters and then checking the multiplicity of their product. The outside unit condition at $e$ remains necessary after passing to smaller conductors.

### Restoring nonunits

**Proved in Lean.** A prime power $p^j\le X$ with $(p^j,c)>1$ divides $c^{\lfloor\log X/\log 2\rfloor}$. Summing the nonnegative function $\Lambda$ over the divisors of this one integer gives

$$
\sum_{\substack{n\le X\\(n,c)>1}}\Lambda(n)
\le \frac{\log X}{\log 2}\log c.
$$

The result **excluded_mass** also covers arbitrary subsets. The error for $c=q\ell$ is controlled separately for each index. Before restoring the omitted terms, the expression obtained by extending the sum over characters is defined at every integer. Its absolute value is at most $\ell K^3$ by **Mixed.model_bound**, where $K$ bounds the relevant divisor counts. The factor $\ell$ cancels against the coefficient. For at most $M q/r$ shifts, **Mixed.shifts_error** gives an aggregate error at most $P K^8 M q/r$ when $K$ also covers the other elementary and weight factors.

**Mixed.reduction** keeps the two signs separate until the last sum. In its notation $X$ is an upper bound on the integers in the prime sum, so it can be taken twice as large as the scale of the paper. If each expanded sum is bounded by $(q/r)R$, the absolute error before division by $q$ is bounded by

$$
 qK^2(P K^8 M +R)+2X K^6 .
$$

This is a finite reduction. It does not by itself estimate $R$.

### Principal and small conductors in §§3, 7 and 11

For $\ell=ust$, $u=(e,\ell)$ and conductor $sa$ with $a\mid e$, **Mixed.small_scalar** uses
$1/t \le us/P_0$ before summing over $t$. The remaining sum of $(t,w)/t$ costs at most $K^2$ for $w=-kr\ne 0$. This proof works at an arbitrary origin of the shift interval. The principal conductor has $s=a=1$, so $u/e\le 1$ eliminates the dependence on the outer divisor in **Mixed.Block.principal**.

### A consequence of Lemma 4.1

For $\#T\le M$, with $T$ in an interval of length $M\ge 1$ and $|z_k|\le C$, **Mixed.Window.mean_abs** gives

$$
\sum_{\chi\bmod m}^{*}\left|\sum_{k\in T}z_k\overline{\chi(k)}\right|
\le 6 C (m\sqrt M + \sqrt m\, M).
$$

The single-modulus large sieve costs $28M+4m$ in the second moment. This application allows all bounded shift weights including the Ramanujan factors.

### An alternative route to the mixed estimate

Suppose every nonprincipal primitive twist of the Mangoldt weight on every prefix of the integer interval has absolute value at most $B$, for conductors up to $X^2$. Here $X$ bounds the largest integer in that interval. Let $L$ be an upper bound on the absolute mass of the prime weight and let $M q/r$ bound each shift window. Take $K$ large enough to control the variation costs and the usual elementary losses. For $0\le M\le P\le X$, **Mixed.finite_mixed** bounds the discrepancy in the unnormalised sum by

$$
q\left(K^{10}PM + K^{11} L M/P_0 +
12 K^{10} B P\sqrt M\right)+ 2X K^6 .
$$

Indeed, write the joint weight as a sum of prefixes in the prime variable, with coefficients that still depend on the shift. After separation, apply the prime bound and **Mixed.Window.mean_abs** to each prefix. Summing over the factorisations uses only the harmonic bound and $\sqrt{sa}\le e\sqrt P$. The second term of the sieve is absorbed by the first at the final scale since $\sqrt P\, M\le P\sqrt M$ and $q/r\ge 1$.

This route trades the bilinear argument of §§4–7 for a strong uniform estimate on individual prime twists. The finite inequality is proved independently of how one obtains that estimate. Any use of a zero-free half-plane in a subsequent proof must be distinguished from the method of the paper.

### Avoiding frequency separation for the alternative argument

Let $x\ge 0$, $Z\ge 1$ and $0\le J\le 2$. On $(x,x+JZ]$ use the samples $f((n-x)/Z)$ for $f$ of bounded variation on $[0,J]$ and a smooth test $\Phi((m-x)/Z)$ supported there. With the prime bound available on each prefix, only variation in $n$ is needed. The last sample is kept separately. Interior differences have total cost bounded by the variation of $f$ times the supremum of $\Phi$, plus at most $3\sup |f|\sup |\Phi'|$. In particular no reinterpretation of point values at jumps is needed.

For $r\mid q$, $q\le Z$, the shifts $k\ne 0$ in $m=\pm n+kr$ lie in two windows of length at most $6Z/r$, starting at the floors of $-2Z/r$ and $2x/r$. The real number $M$ in the preceding bound can therefore be taken to be $6Z/q$. The height $X$ need only dominate $2,Z,x+JZ$.

### The prime estimate and the hybrid first moment

The unit forward difference of the integrated sum at an integer $j$ selects exactly the summands through $j$. For the principal character the pole term of the difference is $j-1/2$. Replacing that term by $j$ incurs an error of $1/2$.

Assuming Dirichlet nonvanishing for real part greater than $1/2$ away from the pole, **Mixed.uniform_of_nonvanishing** gives, for any fixed $\delta>0$ and all sufficiently large $X$,

$$
\left|\sum_{n\le j}\big(\Lambda(n)\chi(n)-\mathbf{1}_{\chi=\chi_0}\big)\right|
 \le \sqrt X\,X^\delta
 \quad (j\le 2X,\ m\le (2X)^2).
$$

Two endpoints and partial summation then give the first moment in §10 with just $16(\lvert f(0)\rvert+\mathrm{Var}(f)) X^\delta S^2a\sqrt X$. This proof does not need primitivity, only nonprincipality. It depends on the stronger analytic input above. The original hybrid polynomial argument remains a distinct route.

### A common range for the two mixed moments

The alternative argument yields a larger range for the translated mixed moment. Let $q\le Z\le X$. With $H=X^\lambda$ it suffices to have

$$
 \frac Zq H\le P_0\le P,\qquad X(PH)^2\le qZ.
$$

The second inequality gives both $PH\le q$ and $\sqrt X\,P\sqrt{Z/q}\,H\le Z$. The lower bound forces $P\ge 1$ and hence $XH\le qZ$, which absorbs the diagonal corrections. After division by $q$, **Mixed.UniformTwists.pairing** gives an error bounded by $ZX^{-\lambda+\varepsilon}$ for arbitrary fixed $\varepsilon>0$.

For $Z=X$ the range is exactly the one in Proposition 2.1. In §11, $PH\le Z/R$, $R^3\ge XZ$ and $R\le q$ imply the new upper bound. In particular the term $X^{3/5}$ in the definition of $R$ is unnecessary for this mixed sum under the prime estimate. The variance conclusion also needs the cost of the translated test and the estimates on the diagonal.

### A finite proof of the band mass in §2

Write $h(y)=\sum_{m\le y}1/m$. For $X\ge1$ the formula in **BandEstimate.formula** is

$$
\sum_{\substack{n\le X\\n\ {\rm squarefree}}}\frac{1}{\varphi(n)}
=
\sum_{\substack{d\le X\\d\ {\rm squarefree}}}
\frac{1}{d\varphi(d)}\sum_{k\mid d}\mu(k)h(X/(dk)).
$$

To see the identity, collect terms with $dkm=n$ and multiply by $n$. For a fixed squarefree $d\mid n$ and $k\mid d$, the condition $dk\mid n$ is equivalent to $k^2\mid n$. Thus the local factor at each $p\mid n$ is
$1+(1-p\mathbf{1}_{p^2\mid n})/(p-1)$. This vanishes if $p^2\mid n$ and equals $p/(p-1)$ otherwise.

Replace $h(X/(dk))$ by $\log X$. Only $d=1$ survives. The total absolute error is bounded by the convergent sum of $\tau(d)^2(1+2\log d)/d^2$. Subtract at the two endpoints and account for a possible term at the lower endpoint, at most one. This proves the claimed uniform $O(1)$ without extending a Dirichlet series.

For the diagonal, the sharp Ramanujan summand equals $1/\varphi(d)$ on units and has modulus at most one everywhere. Charging the excluded prime powers separately for each $d$ works also for intervals not starting at zero.

### Projection without a quotient in §7

On each cell of a grid, the error of the left endpoint rule is bounded by the variation on that cell times its length. Adding the two incomplete end intervals and the last sample gives an error at most $4(|f(0)|+\mathrm{Var}(f))$ in the unnormalised Riemann sum. The estimates preserve point values at jumps.

In the notation of the paper write $A$ for the prime sum and $B$ for the test. The inequality

$$
\mathbb E |A|^2\ \ge\ 2\Re \mathbb E(A\overline B)-\mathbb E|B|^2
$$

is sufficient. The coefficient from this inequality is exactly $\|f\|_2^2-\|f-\Phi\|_2^2$. Smooth approximation followed by multiplication by a cutoff supported strictly inside the open interval makes the last squared norm arbitrarily small. There is no need to divide by $\|\Phi\|_2^2$ or to separate the case $\|f\|_2=0$.

For example, an error at most $2Z$ in the mixed moment after division by the family size and an additive error at most $Z$ in the second moment of the test give

$$
 \mathbb E|A|^2\ \ge\
 Z H_I(\|f\|_2^2-\|f-\Phi\|_2^2)-5Z.
$$

Mixed.UniformTwists.main proves this mixed input for both interval origins from the uniform prime estimate. Mixed.main_project is independent of that method.

### Transfer to all moduli in §7

The induced sum $B$ differs from its primitive counterpart $A$ only at powers of primes dividing $q$. Let $K\ge1$ control the coefficients, the sum of von Mangoldt weights on these powers (at most $2K$), the divisor count and $q/\varphi(q)$. Young's inequality gives

$$
 (K-1)|A|^2\le K(|B|^2+4K^5).
$$

If the target $M$ is at most $EK$ and $1<q/T$ with $T\ge K^3$, it suffices to prove a mean lower bound $M$ at each parity and each possible primitive conductor $d\mid q$, $d\ge q/T$. Missing primitive families contribute zero. The resulting lower bound for the sum over nonprincipal characters divided by $\varphi(q)$ is $M-2E-4K^5$. One $E$ accounts for the multiplicative loss above. The other pays for all smaller conductors using $\tau(q)(q/T)EK\le\varphi(q)E$. Mixed.transfer applies equally to translated intervals.

### Translated tests and the range of Theorem 1.5

Write $T=x/Z$, $Y=Z/q$ and $D=X^\lambda$. With $0\le x\le 2X$ the second moment of the translated test is at most
$Z(H_I\|\Phi\|_2^2+X^{-\lambda/10})$ for sufficiently large $X$ for $q\le Z\le X$, $q\not\equiv2\pmod4$, whenever $YD^2\le P$, $PD\le\sqrt Z$ and the squarefree support lies inside $[YD^2,P]$. This estimate is independent of the prime sum argument.

For the proof put $F(t)=\Phi(t-T)+\sigma\Phi(-t-T)$ and $W=\widehat F$. Plancherel gives

$$
 \widehat{|W|^2}(v)=\int\overline{F(t)} F(t-v)\,dt.
$$

This vanishes outside the three windows of radius two centred at $0,2T,-2T$. Keeping both signs in the same square also gives the exact central mass $2\|\Phi\|_2^2$. After Möbius inversion, retain the zero sample throughout. For a divisor $b>D$ the uniform envelope $|\widehat\Phi(v)|+|\widehat\Phi(-v)|$ bounds the contribution at step $bY/d$ by $O_\Phi(1+d/(DY))$.

For $b\le D$ count the nonzero products $nd$ in the three windows dilated by $bY$. There are at most $18bY$ possible products. Each has at most $X^{o(1)}$ representations with $d$ positive. The factor $1/b$ removes the dependence on $b$ in this count. The band on the local slice $a$ implies $YD^2\le ad$. Thus $1/d\le a/(YD^2)$, which pays for the sum over $b\le D$ and leaves an error $a X^{o(1)}/D$. There is no separate cutoff on small $d$.

The mixed estimate from the uniform twist input permits the upper scale $U=\sqrt{qZ/X}$ before shrinking the band. Its width is exactly

$$
 \log\frac{U}{Z/q}=\frac32\log\frac{q}{(XZ)^{1/3}} .
$$

The resulting bound holds for every $0\le x\le 2X-Z$ and $(XZ)^{1/3} X^\delta\le q\le Z\le X$, for the complex empirical variance and each available primitive parity. In the example $Z=X^{4/5}$ and $q=X^{5/8+o(1)}$, the coefficient of $Z\log X$ for the unit weight increases from $1/40$ to $3/80$. This is an extension of the published theorem. It does not assert optimality.

### Nonprincipal conductors in §8

For each fixed $e\mid d$, $a\mid e$ and cofactor $t$, group the nonzero shifts by sign and by $h=(k,et)$. Since $(l,hr)=(l,kr)$ for $l\mid et$, all factors coming from $e$ and $t$ outside the character depend only on $h,r$. The restriction $(k,et)=h$ is a linear combination of divisibility conditions $gh\mid k$ with $g\mid et/h$.

For a nonprincipal primitive character modulo $m$, remove complete periods from the resulting progression sum. Its second moment over these characters is at most $32mH$ before taking the combination, for any positive prefix of length at most $H$. This removes the quadratic term in $H$ when $H$ exceeds $m$.

For the smooth weight apply finite partial summation successively in the prime variable, in $r$ and in $k$. The mixed differences of $W(\pm kr/X)$ are controlled by two bounded derivatives when $RH\le8X$. The first partial summation uses one additional derivative and the variation of $f$. This separates the variables without a three-dimensional Fourier integral. Lemma 4.1 in the adjoint direction applies to the whole set of $s$ at once. The remaining conductor sum costs $\sum_{s\le P}1/s$.

With a prime prefix bound $B$ and a common arithmetic and smoothness bound $K$, Mixed.Exc.Data.squared gives the explicit estimate $96\,000\,000 K^{19}B^2 H(R+P^2)$ for the sum of squares in $r\le R$ of the nonprincipal remainder at each fixed $e$. Mixed.Exc.Data.remove_principal controls the other part pointwise.

### A smaller exceptional set in Proposition 8.1

With the prime estimate from the nonvanishing proof, put $K=X^\kappa$ where $\kappa=\min(\theta/16,\nu/40)$. For the fixed test coefficients the two signs and the entire range $Q\le q\le X$ use a single set of size at most
$$
 X^\nu(1+P^2/Q).
$$
The normalized discrepancy outside this set is at most $X^{1-\kappa}$. In the finite proof the second moment above applies with $R=2Q/d$, $H=4Xd/Q$ and $B=2\sqrt X K$. Remove large values above $dX/K^4$ and sum over divisors and signs. The final union over powers of two costs at most $K^2$.

Since $P\le Q$ and $X\le PQ$, the scale $1+P^2/Q$ is at most $2P$ and also at most $1+P^3/X$. For $P\le X^v$ in the range of (1.8), $0\le 3v-1<\frac32v+\tau-1$. Thus the second estimate of Proposition 8.1 follows without the density argument in §9. The alternative route uses more information on twisted prime sums than the original proof. The code deriving both published estimates is independent of the details of the nonvanishing proof.

### Transfer to the variance in Theorem 1.3

The proof of Mixed.Exc.primitive_lower uses the same smooth approximation for all $Q\le q\le X$. To reach the full variance with a prescribed loss $\nu$ in the count, first apply the primitive result on the slightly larger range starting at $Q/X^\gamma$, with loss $\nu/3$ and $0<\gamma\le\nu/3$ sufficiently small in terms of the other margins. Delete the multiples $jd$ of the excluded conductors with $j\le X^\gamma$. Extending the range costs a factor of at most $X^\gamma$ in the exceptional count. Deleting multiples costs at most another $X^\gamma$. The conductor transfer now uses all remaining divisors $d\ge q/X^\gamma$, with the loss in logarithmic width at most $\gamma\log X$.

The proof gives the lower bound with coefficient $\|f\|_2^2$ for the full weighted nonprincipal second moment in addition to the primitive averages. To obtain the unweighted statement insert the indicator of $[0,1]$ on $[0,2]$. Taking a union with half of the prescribed count loss for each weight gives both results with one set of size at most $X^\nu(1+P^2/Q)$.

### Corollary 1.4 with explicit exponents

For $0<\eta\le1/18$ take $Q=X^{2/3-\eta}$, $P=X^{1/3+2\eta}$ and $\delta=\nu=\eta$, with lower bound loss $\varepsilon=\eta/2$. Then $P^2/Q=X^{5\eta}$ and $\log(PQ/X)=\eta\log X$. For all sufficiently large $X$ the variance is at least $(\eta/2)X\log X$ for all $Q\le q\le X$ with at most $X^{7\eta}$ exceptions. Choosing $\eta=\min(\xi/7,1/18)$ gives at most $X^\xi$ exceptions, improving the exponent in v1.

### Real integral for one pairing in §14

The proof of Gaussian.one_pair works for every $H\ge 2$ and $Y\ge 1$. Write $a=s-t$, $b=t$, using the signs of the Fourier convention and actual conjugates on the second side. For the paired polar part insert
$$
 \frac{1}{(a+\overline{a'})(b+\overline{b'})} =
 \int_{d,j>0} e^{-(a+\overline{a'})d-(b+\overline{b'})j}\,dd\,dj .
$$
Here $d,j$ are continuous logarithmic variables. Both real parts in the exponential are $2/H$. The two frequency integrals factor and Fourier inversion evaluates each. With $W=G_\sigma$ in the notation of the article, the integral of the paired poles including the weights is exactly
$$
 H \int_{\mathbb R}|w(t)|^2 \int_{e^{-Ht}}^\infty |W(v)|^2\,dv\,dt .
$$
The substitution $d=\log Y+Ht$ leaves no dependence on $Y$, since $w$ vanishes for $t\le0$. Dominated convergence and the parity projection in Plancherel give the limit after division by $H$. This computation dispenses with the residue calculation and the subsequence for $\log Y/H$. The sum over bijections gives the factorial. The comparison with the full Euler product is a separate step.

### A transposition argument for the matching bound

Let $D_{ij}=H^{-1}+|x_i-y_j|$. Choose a bijection $\pi$ maximizing $\sum_i D_{i,\pi(i)}^{-1}$. Interchanging two partners gives
$$
 \min(D_{i,\pi(i)},D_{j,\pi(j)})\le 2\min(D_{i,\pi(j)},D_{j,\pi(i)}).
$$
Two triangle inequalities then bound the product of the within-side distances for $i,j$ and for $\pi(i),\pi(j)$ by $9D_{i,\pi(j)}D_{j,\pi(i)}$. Multiplication over ordered pairs gives the required bound, including ties. This argument trades a larger constant for a single finite optimization in place of greedy recursion.

For the zeta quotient we use the entire factor $z\zeta(1+z)$. The classical zero-free estimate in the vendored analytic library gives a common polynomial bound of degree 22 for this function and its reciprocal on $\Re z\ge0$. This part of the proof does not use the half-plane nonvanishing theorem.

### Integrating through collisions

In the coordinates using conjugates on the second side, define
$$
 G_\pi=\prod_i(H^{-1}+|u_i-u'_{\pi(i)}|)^{-2},\qquad
 p_\pi=G_\pi/\sum_\tau G_\tau .
$$
These positive weights sum to one. They replace the selection of a maximizing permutation in the integral. The substitution $u'_{\pi(i)}=u_i+z_i/H$ gives $H^{-2k}G_\pi=\prod_i(1+|z_i|)^{-2}$ exactly. One power $H^{-k}$ comes from the Jacobian and the other from the normalization. The proof of Gaussian.compare allows the correction to the zeta quotient to grow like the square root of the product of $1+|t|$ over all the new coordinates $t$. The final majorant has exponent $-3/2$ in each variable and is integrable.

### Local expansion off the modulus

For a finite set of primes use independent uniform phases on the $m$-th roots of unity. Discrete and circular averages coincide on the needed monomials when the exponents on either side are strictly less than $m$. In the quadratic calculation $m>2$ suffices. For $p\nmid q$ truncate the geometric series after exponent $n\ge2$. With $a=p^{-1/2-s+t}$ and $b=p^{-1/2-t}$ the terms of degrees one and two in $p^{-1/2}$ are
$$
 \bar z b-za,\qquad (\bar z b)^2 .
$$
The correction to the coefficient of $za$ is included in the error. After averaging, the quadratic contribution from the product is exactly the negative of that from the inverse zeta factors. This proves an explicit summable bound $C_k p^{-3/2}$ for the normalized error uniformly in the truncation and the frequencies. It suffices to control the third-order remainder without computing the average of all cubic terms.

### Uniformity at each fixed prime

The limiting local expression at the matched pair has the form
$$
 \frac p{p-1}\frac{1-u}{1-\bar u},\qquad |u|^2=1/p
$$
away from the modulus. Its squared modulus is exactly $(p/(p-1))^2$. The same squared modulus occurs at the primes dividing $q$. The inverse zeta quotient cancels this common value after the off-diagonal factors cancel. The finite estimate in Gaussian.matched_bound allows any sequence of moduli and root orders. Its additional term $(3/4)^{n+1}$ comes from the truncation of the geometric series. At primes dividing $q$ the sharper Gaussian.bad_bound has a factor $1/p$ and no truncation error.

### Avoiding a prime asymptotic for the exceptional Euler factors

For any set of primes $S$ dividing $q$ and positive integer $n$,
$$
  \prod_{p\in S}p^{\lfloor n/p\rfloor+1}\mid n!\,q.
$$
With $n=\lceil\log X\rceil$, taking logarithms and using $n!\le n^n$ gives
$$
 \sum_{p\in S}\frac{\log p}p\le 1+\log n\le 2+\lambda^{-1}\log H
$$
for $\log X\ge1$ and $H\ge(\log X)^\lambda$. Splitting off the primes below $\exp(1/\varepsilon)$ bounds $\sum_{p\in S}1/p$ by a constant plus $\varepsilon$ times the last display. Applying the two estimates to the same sum $d$ of local absolute errors, and using $(e^d-1)^2\le d e^{2d}$, gives precisely the square-root majorant required by the integral. The argument works for arbitrary subsets, including those varying with the parameters.

### Finite cutoffs in the diagonal

For each width $H$ one can take a finite set of primes so large that any finite subset of its complement contributes at most $1/H$ to the sum of absolute errors of the inverse zeta factors. The majorant has exponent $1+2/H$ in the prime and is uniform in all frequencies. The set may subsequently be enlarged. This gives a relative error bounded by $\exp(1/H)-1$ from omitted primes and allows the proof of the diagonal limit to work with finite probability spaces throughout.

### Inversion and phase order

Let $R$ be the product of the selected primes coprime to $q$. The model denominators divide $R^n$. This preserves the Euler structure and includes every eligible denominator up to $n$ once the selected primes contain all primes up to $n$. After the inversion, the arguments of the two weights are exactly $(\log(ad)-\log Y)/H$ and $jY/d$. The positive square-root factor reduces to $\sqrt Y$. For a product of $k$ terms, prime exponents of the numerator and denominator are bounded by $k$ and $nk$. Thus a phase order strictly above $k+nk$ ensures that finite orthogonality detects equality of rational products.

### Grouping products

Group products by their rational values and keep any one representative in each nonempty fibre. The strengthened finite Lemma 6.1 only requires distinct values for different representatives, so there is no need to reduce the products to lowest terms. In particular the coefficient in the second moment is the squared norm of the **sum** on the fibre. This keeps all signs when unrelated tuples give the same rational product.

### Scope of the even moment

The proof takes $J=e^H X^{\lambda/(3k)}$ and uses the finite Lemma 6.1 with loss $q^{\lambda/3}$. Its contribution is at most $X^{-\lambda/3}$ times the truncated model moment. Rapid decay removes the frequency cutoff on the model and character sides. The selection of the prime set and of the order of the roots of unity is internal to the proof.

The admissibility definition omits $H\le\log X$. For $H\ge 0$, $P=Ye^H$ and $Y=X/q\ge1$ we have $e^H\le P\le P^2/Y\le(P^2/Y)^k$. The size constraint bounds the last expression by $X$. The smooth weights are allowed to have support in the closures of the stated intervals as long as they vanish outside the corresponding half-open intervals. This includes the published test functions. See Gaussian.MomentRange.width_upper and Gaussian.proposition_12_3.

### Real weights in the mixed moment

The proof of Mixed.UniformTwists.main_on gives the same error bound for each subset of the squarefree band. Write $D_d$ for the real error for a single index. For arbitrary $0\le u_d\le1$ it follows that

$$\sum_d u_d D_d\ \ge\ \sum_{d\, :\, D_d<0,\ u_d\ne0} D_d\ \ge\ -2X.$$

Only the support of $u$ must lie in the admissible band. For a smooth weight equal to one on $[\eta,1-\eta]$ and supported inside $(\eta/2,1)$, the mass differs from $H$ by at most $2\eta H+C$. This avoids a separate partial summation for the smooth main term. The dependence on derivatives in the even moment remains.

The other test $\Phi$ approximates $f$ in squared norm to accuracy $a$. Combining the overlap identity with Hölder and the even moment gives

$$\left((k!)^{1/(2k)}\,\|A\|_{p_k}\right)^2\ \ge\ XH\,(\|f\|_2^2-6a)$$

once the width is large enough and the mixed and even moment ranges overlap. The argument does not divide by the norm of either test. See Fractional.fractional_test.

For $H=(h_k-\zeta)\log X$, the identity $(P^2/Y)^k=qX^{-2k\zeta}$ holds exactly. One may take $\lambda=\min(\zeta,1/2)$ and use a slack of $X^{\min(\zeta,\eta\delta/4)}$ in the mixed estimate. Taking $0<\zeta\le\delta/2$ and then absorbing the two losses gives the same leading coefficient as Theorem 12.1.

### Block size in Corollary 12.2

An elementary comparison suffices in place of the mean-value formula with its Euler product. Put $D(q)=\sum_{d\mid q}1/d$. For $q\not\equiv2\pmod4$ one has

$$q\le \varphi^*(q)D(q)^4.$$

Both sides are multiplicative and the prime and prime-power cases follow from $p\le(p-2)(1+1/p)^4$ for $p\ge3$ and $p\le(p-1)(1+1/p)^2$ for $p\ge2$. Reversing the divisor sum gives $\sum_{q\le 2Q}D(q)\le 2Q\zeta(2)$. With $T=1+32\zeta(2)$ and $Q\ge8$, at least $Q/16$ multiples of four in $(Q,2Q]$ have $D(q)\le T$. For $Q\ge4T^4$, the exact parity correction gives at least $Q/(4T^4)$ primitive characters of either sign at each such modulus. The constants are deliberately coarse.

For the upper bound it suffices to use Chebyshev's estimate for the sum of von Mangoldt over the integers up to $2X$. If $R=|f(0)|+\operatorname{Var}_{[0,2]} f$, the proof gives a second moment at most $(1+2304R^2)Q^2 X\log X$. No prime number theorem enters this estimate. Hölder gives the finite inequality $(\sum |A|^{4/3})^3\le (\sum |A|)^2\sum |A|^2$. The positive proportion claim follows with one constant for both the size and the count thresholds.

## Toward the argument of §§3–5 without GRH

### Exact separation of a hyperbola

Let $w_i\ge0$ and suppose that for all subsets $A,B$ of the two index sets one has

$$\sum_i w_i\left|\sum_{m\in A}\sum_{n\in B} J_i(m,n)\right|
    \le C\sqrt{|A||B|}.$$

If the column indices occupy an interval of $2^h$ consecutive integers, the same inequality with an additional restriction $n\le d(m)$ holds with constant $(h+1)C$. This applies to every row cutoff, in particular $d(m)=\lfloor z/m\rfloor$ for $m>0$.

Bisect the column interval. Rows reaching the upper half give one complete rectangle against the lower half. They leave a prefix problem on the upper half. All other rows give a prefix problem on the lower half. The two residual problems have disjoint row sets and disjoint column sets. Thus the sum of their square-root factors is bounded by the original one by Cauchy. Iterating costs one rectangle bound per level, including the final one-column level.

This replaces the truncated Perron formula at the end of §4 for applications in which the large sieve bounds hold on arbitrary subsets. No cutoff error or half-integer displacement is needed. The phase and the modulus may vary with the family index. The sets of rows, columns and the cutoff must be common to the family. See Vaughan.rectangle.cut and Vaughan.hyperbola_cut.

### A common auxiliary cutoff for the Vaughan factors

Use $T$ for the ambient length, $Z$ for the cutoff in Vaughan's identity and $U$ for the dividing line between Types I and II. The proof of Vaughan.Method.estimate only requires

$$1\le U\le Z,\qquad UZ^2\le T.$$

In both Type I candidates, the pieces with first variable at most $U$ use partial summation on the second variable. In the rest the second variable is at most $T/U$ and the grouped first variable is at most $Z^2\le T/U$. In the last term of the identity both variables exceed $Z$. The short Mangoldt term itself is a product with the convolution unit, so all four Type II estimates have the same form.

More precisely, suppose that $K\ge4$ bounds $\log T$, $B$ bounds the character prefixes and $C\sqrt{|A||B'|}$ bounds the weighted sum of absolute values over each rectangle $A\times B'$ in the indicated dyadic ranges for coefficients bounded by $K$. Then at every endpoint $j\le T$ the weighted sum of absolute prime twists is bounded by

$$4K^2 UB\sum_i w_i + 8K^6 C\sqrt T.$$

The norm on the prime twists is outside each single character sum. The estimates use absolute values before summing over the family.

### Selecting the short factor

Take $T=Z^3$, with $Y$ the shift length before multiplication by the outer divisor $d$, and let $R$ be a desired power saving. Suppose $Y R^8\le Z$ and $YS^2R^{12}\le T$. For $S\ge R^2$ the two ranges admit a common bound.

* When $SR^2\le Z$, take $U=Z$. Use a pointwise estimate for the short character sum and two ordinary large sieve estimates. With $D=S^2 e$, $1\le N\le M\le T/U$ and $MN\le T$ the inequality needed is $(M+D)(N+D)R^2\le4TSe d^2$.
* When $Z\le SR^2$, take $U=Y R^8$. Use the paired estimate on the shorter polynomial. The two corresponding bounds are $N\sqrt{Se}+D\le2DR^3$ and $(M+D)YR^8\le2Te$.

The inequality for Type I in the second range uses $(YS)^3R^{18}\le T^2$, obtained by multiplying the cube of the second scale condition by $Y^3\le T$ and taking square roots. The remaining small values of $S$ admit a trivial estimate for the prime sum when $d\ge R^8$. The small-divisor case calls for the separate arithmetic estimate from §3.

### Uniformity in the smooth weight

The proof of Lemma 5.1 now exposes its constant. Suppose the positive and reflected differences of both $\overline W$ and $\widehat W$ satisfy the step bound with constant $A$, and $\tau(n)\le B n^\delta$ with $B\ge1$. Then the constant multiplying the mass, $H$, the subpower and the sieve factor in the paired estimate can be taken to be $224BA^2$. The same step bound for $\overline W$ gives $|K|\le 2A\sqrt q(1+\log q)$ by partial summation for primitive characters of conductor greater than one. The proof of the primitive prefix estimate uses the finite Fourier transform on $\mathbb Z/q\mathbb Z$.

For shifts $u,v$ in $[-2,2]$, the translated cutoff and the difference of two translates have constants bounded by $A$ and $A|u-v|$, respectively. On the Fourier side, differentiating the modulation and using the first two seminorms with fifth power decay suffices. On the direct side, the two derivatives of the cutoff suffice by compact support. This gives a uniform bound even when the translation varies with the prime endpoint.

### Prime sums in a single band

Theorem `Vaughan.Band.pairing_le` applies these estimates and both large sieves to the actual primitive characters of conductor $sa>1$, with $S\le s\le 2S$ and $a\mid e\mid d$. For $H\le Yd$, $j\le T$ and either $R^2\le S$ or $R^8\le d$, the resulting bound under the above scale and size conditions is

$$
\sum_s\ \sum_{\chi\bmod sa}^{*}
\left|\sum_{n\le j}\Lambda(n)\chi(n)\right|\,
|K_W(H,\chi)|\le K^{16}\frac{TSde}{R}.
$$

The quantity $K$ absorbs the logarithm, the weight constants and a small divisor loss. The normalized estimate `Vaughan.Band.pairing_scaled` retains the linear factor for a difference of two translates. Both theorems use only elementary and large sieve estimates for the prime sums.

The arithmetic conditions in §3 can be reinserted on the full signed interval of shifts. For $r=q/d$ this interval is $0<|k|\le 4X/r$. Its two sides are treated together. The shift $k=0$ makes no contribution on extending the sum when the conductor exceeds one. A gcd condition on $k$ is then a finite Möbius combination of conditions $l\mid k$. Each contributes a short sum at scale $H/l$ with an extra character value of absolute value at most one. Partial summation costs at most four times the bound on the magnitude and variation of the sampled prime weight.

For $T=2X$ and $Y=X/q$ we use $P_0\ge YR^{16}$. When $d\le R^8$ and $S\le R^2$ the factor $e(2S)^2$ of the elementary small-conductor estimate is at most $4R^{12}$. The principal conductor is estimated separately for all $d$. After summing all dyadic ranges and the two local divisors the bound on the expanded cell sum for fixed $d,e$ is $32dK^{27}T/R$.

### Direct exponent in Proposition 2.1

Take $R=X^{\lambda/16}$. The original band hypotheses imply $YR^8\le(2X)^{1/3}$ and $YP^2R^{12}\le 2X$. The normalized error in the direct argument is bounded by $XK^{32}/R$ once $K$ exceeds the harmless losses. For any $\kappa<\lambda/16$ take $K=X^{(\lambda/16-\kappa)/32}$. This makes the error at most $X^{1-\kappa}$ for all sufficiently large $X$, uniformly in both signs, the modulus, the two endpoints and the coefficients. No hypothesis on zeros is used. The auxiliary estimate also works with the initial summation truncated at $DX$ for $1\le D\le 2$.

### Which prime number theorem suffices?

For the main lower bounds the diagonal can be kept in the form
$$M(I)\sum_{n\le DX}\Lambda(n) f(n/X)\overline{\Phi(n/X)},$$
where $M(I)$ is the mass of the squarefree set $I$ and $1\le D\le2$. The error in the pairing averaged over a primitive parity family is at most $2X$, uniformly on all subsets of the band. Only after this step do we replace the sum over primes by the integral. The ordinary prime number theorem, in its qualitative form $\psi(x)/x\to 1$, suffices. For any $\eta>0$ the replacement costs at most $\eta X M(I)$ for large $X$. This is absorbed by adding $2\eta$ to the squared approximation error at the projection step. This argument gives both Theorems 1.1 and 1.2 without any estimate for zeros of Dirichlet $L$-functions off the one-line.

This treatment also avoids any need for a quantitative prime number theorem in Theorem 12.1. The error over arbitrary subsets is taken before smoothing the band coefficients. The common prime signal is then replaced by its integral with a fixed loss in the plateau approximation. The original factor involving the factorial is preserved. Corollary 12.2 now follows the same direct route.

### A sufficient criterion for a direct proof in §9

For a finite family $A_i$, a bound $(\sum_i w_i |A_i|)^4\le B\sum_i w_i^4$ for nonnegative weights follows if $|A_i|^2=|P_i Q_i R_i|$ and the three second moments have product at most $B$. Two applications of Cauchy–Schwarz suffice. Theorem `Sift.split_values` gives the corresponding truncation estimates. If $B=KT^4We^3$, truncation at $L=KR^3TW/S^{3/2}$ leaves an absolute sum at most $Te\sqrt S/R$ above $L$ and a second moment at most $KR^2T^2We/S$ below or at $L$.

The candidate $W=T^{\max(2v-1/2,4v-6/5)}$ satisfies the scale conditions in `Sift.Capacity`. Its exponent is strictly below $E(v)$ for $1/3<v<2/5$ and agrees at the two endpoints. These are finite reductions. Applying the moment criterion to the prime sums is a separate step.

### A shifted fourth moment for short intervals

For $m^2\le q$, `Sift.short_fourth` gives
$$
\sum_{\chi\bmod q}^*\left|\sum_{i=1}^m f(i)\chi(a+i)\right|^4\le 34K^2qm^2,
\qquad |f(i)|\le 1.
$$
Here $a$ is an arbitrary nonnegative integer. The arithmetic bound $K$ controls the divisor function and harmonic sums up to $m$.

Separate the upper triangle in the square, then enlarge the family to all characters for its second moment. Orthogonality leaves $h(a+j)\equiv k(a+i)\pmod q$ with $1\le h,k,i,j\le m$. The quotient of $hj+q-ki$ by $q$ is either zero or one. Given this quotient, the value of $hj-ki$ is determined. The quotient of $i$ by $h/\gcd(h,k)$ then determines both $i$ and $j$. Summation uses $\sum_{k\le m}\gcd(h,k)\le m\tau(h)$. The proof applies to composite moduli.

### Completion and the smooth factor

For every $q>1$ and every length $m$, `Sift.shifted_fourth` proves
$$
\sum_{\chi\bmod q}^*\left|\sum_{i=1}^m \chi(a+i)\right|^4\le 8192 K^9 q m^2.
$$
Here $K\ge 4$ is an arithmetic bound at a scale at least $2q$. For $m^2\ge q$ expand the primitive character by Fourier inversion. On a dyadic range of absolute frequencies $L\le\ell\le2L$, the transform of the interval has magnitude at most $C=\min(m,q/L)$. Apply the one-modulus sieve to the square of the dual polynomial before normalizing the Gauss sum. Its cost is at most
$$(112 L^2+16 q)K(2LC^2)^2\le 512 K q^3 m^2.$$
This uses $LC\le q$ and $q\le m^2$. The two signs are summed separately. The fourth power of the Gauss normalization contributes $q^{-2}$.

Partial summation handles weights with bounded magnitude and total variation. In particular this covers $1$ and $\log$. For a family of conductors $sa>1$ with $S\le s\le 2S$, $S\le V$ and $a\mid e$, `Sift.frame_band` puts the estimate in the form $K^{16}V^2 e\,m^2$. It retains a single power of the fixed factor $e$ and permits further restriction of the smooth variable to any subinterval.

### Prefix restrictions with a smooth variable

The bisection argument for §6 now works for any condition on the column set preserved by splitting it at an integer. In particular a smooth factor may be tested only on intervals. At each level the cost of summing the remaining rectangles is bounded by the initial square root of the product of the cardinalities. This gives `Sift.Frame.long_box` for a smooth factor at scale $M\ge V$ and any complementary polynomial at scale $N$ with $NM\le T$. The latter has length $O(V^2)$ as $T\le V^3$. Its second moment enters twice. The fourth moment of the smooth factor enters once.

### Exact separation for three factors

The grouped Dirichlet polynomials can be kept short while imposing the cutoff $abc\le j$ exactly. Put $b_T(n)=\lfloor 8T\log n\rfloor$. For $1\le j\le T$ and positive integers $a,b,c$, `Sift.bucket_iff` proves
$$
abc\le j \iff b_T(a)+b_T(b)+b_T(c)\le b_T(j).
$$
Indeed $8T\log(1+1/j)\ge 4$ is greater than the loss from the three floors. Restricting $a,b,c$ individually to $[1,j]$, both sides of the comparison of the codes are strictly below $\lfloor32T^2\rfloor+1$. Expand the prefix on the cyclic group of order $\lfloor32T^2\rfloor+2$. Each term now factors into three one-variable phases. The sum of the absolute values of the Fourier coefficients is at most twice the harmonic allowance. This argument uses neither contour integration nor a boundary error. See `Sift.triple_cut` and `Sift.FourthDual.cut`.

### Grouping the short factors

Each input is used twice among the three second moments. Write $M,N,L$ for the lower endpoints of three grouped factors and $Y=MNL\le T$. Apart from the common divisor costs a product of length $D$ costs $eD\max(V^2,D)$ in its second moment. To reach the target one only has to bound the product of the three maxima by $T^2W$.

* If $M\le V$ and $NL\le V^2$, use $M^2,NL,NL$. The product of the maxima is $V^6$.
* For four factors of sizes at most $V$, take the two largest $M\ge N$ and combine the two smallest into $L$. If $NL>V^2$, use $MN,ML,NL$. The cost of the maxima is $V^2YL\le V^2T^{3/2}$.
* For five factors when no two can be merged below $V$, let $L$ be the largest and take two pairs $M,N$ from the others. Then $ML,NL\le V^2$ since $T\le V^3$. Also $MN\le T^{4/5}$. The cost is at most $V^4T^{4/5}$.
* Six factors with every pair product greater than $V$ are impossible since their product would exceed $V^3$.

Theorems `Sift.Frame.small_box` and `Sift.Capacity.four_groups` through `Sift.Capacity.six_groups` verify these tests, including the cost of the cutoff in the first theorem.

The regrouping algorithm sorts by the lower endpoint. As long as the product of the two smallest endpoints is at most $V$, it replaces those two factors by their Dirichlet convolution. The number of factors decreases. A degree $d$ records an upper endpoint multiplier $2^d$ and coefficient bound $K^d$. Convolution sends $d_1,d_2$ to $d_1+d_2+1$ by the divisor bound. Thus the sum of the degrees plus the number of factors is preserved, and is at most twelve for the six starting variables. Theorem `Sift.regroup` verifies termination and the required estimates, including empty and singleton products.

### A direct four-thirds moment of prime sums

Let $1/3\le v\le 2/5$, $V=T^v$, $S\le V$, $Se\le T^2$, $a\mid e$, and let $s$ run over any subset of $[S,2S]$ with $sa>1$. For every $\epsilon>0$ the theorem `Sift.prime_moment` gives, uniformly for $j\le T$ and sufficiently large $T$,
$$
\left(\sum_s\ \sum_{\chi\bmod sa}^*
  \left|\sum_{n\le j}\Lambda(n)\chi(n)\right|^{4/3}\right)^3
\le e^3 T^{4+\max(2v-1/2,4v-6/5)+\epsilon}.
$$

With $M=\mu\,1_{[1,V]}$ and products denoting Dirichlet convolution, the depth-three identity of Heath-Brown gives
$$
\Lambda=3 M\log -3M^2\mathbf{1}\log+M^3\mathbf{1}^2\log
\qquad (n\le T).
$$
Indeed $(1-M\mathbf{1})^3\Lambda$ is supported above $V^3$. The symbol $1$ in the difference denotes the convolution identity and $\mathbf{1}$ is the constant arithmetic function. Each remaining term has at most six factors. Split each into dyadic pieces, discarding products whose lower endpoints already exceed $T$. A piece above $V$ comes from a smooth factor, so the interval estimate applies. In all other cases regroup as above. Summing the pieces gives the fourth-dual estimate with $K^{252}$ in place of the factor $T^\epsilon$. Take $K=T^{\epsilon/252}$, which eventually covers the divisor and logarithmic costs. This proof uses neither zero-density estimates nor half-plane nonvanishing. The application to exceptional moduli requires an additional argument.

### Localizing the geometric restriction

In the direct proof of Proposition 2.1 the inequality $YR^8\le Z$ was previously supplied up front, with $Z^3=T$. It is only needed when $Z\le SR^2$. There it follows from
$$
YR^8 Z^2\le YS^2R^{12}\le T.
$$
The estimate for one conductor band now requires the endpoint inequality at $S$ alone. The bound for the sum over all bands still follows by imposing it at $P$.

### Large and small prime sums in the adjoint estimate

The prime sums can be split anew at each upper limit $j$. For any finite set of rows $U$, apply the triangle inequality to the large values and Cauchy with the adjoint sieve to the small values. This only uses a first absolute moment over the rows. It avoids a loss when the upper limit or a column weight varies. The large part is charged proportionally to $|U|/K^{40}$ and the small part to $K^{420}\sqrt{W|U|}$, with common factors recorded in `Sift.Moving.smooth_packet`. Here $K$ absorbs fixed constants and logarithmic and divisor losses. The two available values of $W$ come from `quality_sieve` and `quality_moment`. The pointwise estimate for a short sum retains the prescribed gcd, by Möbius inversion before applying the character estimate.

### Transition at the square root of the modulus

For a fixed $d$ take any set $U$ of rows $r$ with $Q\le dr\le\min(2Q,X)$. The exact shift window in each row can be replaced by a common window of length parameter $4Xd/Q$. For conductor bands with $K^{480} S^2 \le Q$ the individual estimate applies with the internal parameter $K^{40}$. Above the transition one uses the adjoint estimate and the prime sum decomposition. The principal part remains bounded individually. The same choice of the arithmetic weights, both orientations of the shift and all complementary divisors are included in `Sift.Setup.absolute_rows`. Its bound for the sum of absolute values over $U$ is

$$
2X K^{28}\left(d|U|/K^{40}+K^{420}\sqrt{d W |U|}\right).
$$

The exponents on $K$ here are bookkeeping costs. The argument allows an arbitrarily small fixed power of $X$ for $K$.

### Counting the exceptional rows

Take $U$ to consist of rows with absolute value greater than $dX/K^4$. Writing $x=d|U|$ gives
$$
x\le 2K^{32}\left(x/K^{40}+K^{420}\sqrt{xW}\right).
$$
For $K\ge128$ the first term is at most $x/2$. This gives $|U|\le K^{906}W/d$, so a harmonic sum suffices for the $d$-variable. The two orientations, divisor choices and all blocks up to the full height give a single exceptional set of size at most $K^{911}W$ in `Sift.finite_tail`. Outside this set the error before normalization is at most $qX/K$. No information about zeros enters this estimate.

### Direct improvement to Proposition 8.1

The estimate `Sift.proposition_8_1` has no input about zeros. Use $\kappa=\min(\theta/640,\nu/912)$ for the mixed saving and choose $K=X^\kappa$. For fixed coefficients in the band, one exceptional set works throughout $Q\le q\le X$, for both parities. It satisfies

$$
|E|\le P X^\nu,\qquad
|E|\le X^{F(v)+\nu}\quad(P\le X^v,\ 1/3\le v\le 2/5),
\qquad F(v)=\max(2v-1/2,4v-6/5).
$$

The choice of the set is independent of $v$. First take $v_0=\max(1/3,\log P/\log X)$. If $P\le 2X^{F(v_0)}$, the ordinary large sieve suffices. Otherwise $v_0<2/5$ and the moment estimate applies. The factor 2 from the height $2X$ is absorbed in $X^\nu$. The comparison `Sift.linear_lt` shows $F(v)<E(v)$ for every interior point, where $E$ denotes (1.8) of v1. The endpoint values agree, respectively $1/6$ and $2/5$. The separate route through half-plane nonvanishing gives an even smaller count in this range.

### Direct improvement to Theorem 1.3 and explicit Corollary 1.4

The unweighted and weighted estimates hold with the same direct count as Proposition 8.1, with independently chosen positive losses in the variance and in the count. Keep the sum with the product of the original weight and the smooth test unevaluated until projecting. This reduces the analytic input to the ordinary prime number theorem. The descent to all nonprincipal characters discards multiples of bad conductors, charging only their number of possible cofactors. See `Sift.theorem_1_3`.

With $0<\eta\le1/30$ one can take $P=X^{1/3+2\eta}$ and $Q=X^{2/3-\eta}$. For any $\nu>0$ the lower bound $(\eta/2)X\log X$ then holds up to $X$ with at most
$$
X^{\max(1/6+4\eta,2/15+8\eta)+\nu}
$$
exceptions. The choice $\eta=\min(\xi/5,(\xi+1/30)/9,1/30)$ and $\nu=\eta$ proves the original exponent $1/6+\xi$. See `Sift.near_direct` and `Sift.corollary_1_4`.

## A discrete alternative for the hybrid large sieve in §10

At integral heights $m$ the twists are $e(m\log n/128)$, where $e(x)=\exp(2\pi i x)$. First take $0\le m<U$ and a single dyadic interval of integers $n\le M$. After removing a common phase put $x_n=(\log n-\log N)/128\in[0,1)$, with $N$ the lower endpoint. Group by $j=\lfloor Ux_n\rfloor$. Each group lies in an interval of length at most $1+128M/U$. For the phase $e(mj/U)$, finite Fourier orthogonality leaves the sum of the energies over the groups multiplied by $U$. Lemma 4.1 on these short intervals gives the cost $O(UD+M)$, with $D=S^2a$.

To restore the exact phase, expand $\exp(2\pi i(m/U)(Ux_n-j))$. Each term factors into a row weight and a column weight, with total norm cost at most $\exp(2\pi)$. The estimate `Height.sieve_exp` makes this passage by a limit of finite sums. [HybridSieve.lean](../PrimeVariance/HybridSieve.lean) treats the symmetric height interval, arbitrary coefficients and the fourth moment of a product via the divisor bound. These steps require no integral in the height variable.

### A real-variable estimate for the transformed weight in §10

Let $F$ be smooth with support in $(1/2,2)$ and set
$$
K_F(t,y)=\int F(x)e(t\log x-yx)\,dx .
$$
For $y\ne0$, put $d=t-yx$ and $Y=|y|$. Integrate by parts with $xd/(d^2+Y)$, leaving the remainder $Y/(d^2+Y)$. This remainder integrates to at most $\pi/\sqrt Y$ by an arctangent primitive. The same expression controls the nonconstant part of the derivative of the multiplier. It follows that $K_F(t,y)\ll_F Y^{-1/2}$ uniformly, with $O_F(Y^{-1})$ when $4|t|\le Y$.

Removing the phase gives the exact identity
$$
y\,\partial_y\big(e(t\log |y|)K_F(t,y)\big)
=-e(t\log |y|)K_{(xF)'}(t,y).
$$
Hence on dyadic blocks the same bounds hold for total variation after the phase is removed. A second application, to $F/x$, gives $O_F((1+|t|)/Y^2)$ in the far range. See `Height.factorOut_deriv`, `Height.wave_tail` and `Height.Price.variation`. The estimates allow us to retain the height as a multiplicative twist in the Poisson formula.

### A discrete smooth fourth moment at a single conductor

For a fixed smooth function supported in $(1/2,2)$, the sum of fourth powers over primitive characters of conductor $q>1$ and integer heights $|m|\le J$ is at most $K^{27}JqN^2$. The loss $K$ bounds the derivative norms and the logarithmic and divisor factors at a polynomially enlarged scale. See [SmoothHybrid.lean](../PrimeVariance/SmoothHybrid.lean), `Height.Narrow.hybrid_fourth`. This gives the discrete estimate needed in the alternative argument. The continuous height integral of the paper is a separate formulation.

For $N^2\le Jq$ we square and use the hybrid sieve. Otherwise Poisson summation gives the two signed sums with frequencies $\pm jN/q$. On $M\le j\le 2M$ put $Y=NM/q$. The phase identity above leaves a conjugate multiplicative twist at the original height, with a weight whose supremum and variation are both $O_F(Y^{-1/2})$. The common bound for each successive difference matters here because the weights depend on the height. In [LayerFourth.lean](../PrimeVariance/LayerFourth.lean) it lets us apply the fourth moment of every partial sum with the same coefficients for all rows.

For $Y<4J$ we have $M^2\le 16Jq$. Above that transition, using $O_F(Y^{-1})$ in place of $O_F(Y^{-1/2})$ pays for longer dual blocks. Both bounds include the Poisson multiplier. For $j>4Jq^2$ the stronger pointwise decay gives an absolute tail of at most $256K/N^2$ on each ray before the multiplier, by telescoping. This proof avoids the use of Mellin inversion, the functional equation of a Dirichlet $L$-function and Stirling's formula in this step.

### Grouping at the fifth root

Write $H^5=2X$. [WindowCases.lean](../PrimeVariance/WindowCases.lean) only asks that every scale be at least one, the product of the scales be at most $H^5$, and every variable of scale strictly above $H$ admit a smooth estimate when needed. This permits five copies of the truncated Möbius factor in place of ten. No endpoint changes are needed for products of very short variables.

If there are at most two scales above $H$, take one at each end and put the small factors in between. A single scale at least $H^2$ leaves a complement of scale at most $H^3$. Otherwise move small factors to the left until the left product reaches $H^2$ or all have been used. Both resulting products are at most $H^3$. If there are three or more large factors, test any three pairs among the first three. A pair of product at most $H^3$ gives a balanced partition. If all three pair products exceed $H^3$, multiplying the three inequalities shows that the square of the remaining product is at most $H$.

The family estimate [Height.band_family](../PrimeVariance/HybridFamily.lean) sums the smooth estimate over the conductors. After Cauchy or Hölder, [Height.AtHeight.box](../PrimeVariance/WindowBox.lean) gives, with $U=JD$,
$$
K^{144}\left(U\sqrt{H^5}+2\sqrt U\,H^4+H^5\right)
$$
for the sum of absolute values over the whole frequency window and the character family. This estimate concerns complete products before restricting the product to the short interval.

### Realizing the fivefold decomposition

The identity [Height.heath_brown_five](../PrimeVariance/WindowHeathBrown.lean) is exact in the ring of arithmetic functions. The remainder $(\mu_{>H}*1)^{*5}*\Lambda$ vanishes for $n\le H^5$ including the endpoint. The absolute binomial coefficients in the retained terms sum to $31$.

The truncated Möbius variables use disjoint dyadic intervals. For the other variables choose a smooth step $\Psi$ equal to one up to $2/3$ and zero from $8/9$ onwards. The difference $W(x)=\Psi(x/2)-\Psi(x)$ has support in $[2/3,16/9]$. The sum of $W(n/2^i)$ telescopes to one, starting at $i=0$ and ending with the first scale above $H^5$. For logarithmic terms use the two fixed weights $W(x)\log x$ and $W(x)$ with scalar multipliers $1$ and $\log(2^i)$. In particular the fourth moment never requires a varying support or a sharp cutoff of a smooth factor. See [WindowDecomposition.lean](../PrimeVariance/WindowDecomposition.lean) and [WindowExpansion.lean](../PrimeVariance/WindowExpansion.lean).

### A finite substitute for truncated Perron inversion

[IntervalModes.lean](../PrimeVariance/IntervalModes.lean) treats every prefix $(\lfloor X\rfloor,p]$ of the integer interval, with $p\le X+Z$. Use the coordinates
$$
\theta(x)=\tfrac12+(\log x-\log X)/128
$$
and take the grid of $2L$ points spaced by $1/(2L)$. Retain the grid points in the half-open interval with endpoints $\theta(\lfloor X\rfloor+1/2)$ and $\theta(p+1/2)$. At $\theta(n)$ sum the kernel
$$
\frac1{2L^2}\left|\sum_{0\le i<L} e(i(\theta(n)-j/(2L)))\right|^2
$$
over these points. Finite orthogonality makes the full grid sum exactly one. For integers in the range $X/2^{31}\le n\le 2^{31}X$, every grid point counted on the wrong side is at distance at least $1/(2^{40}X)$. Hence the uniform error is at most $2^{82}X^2/L$.

The finite Fourier coefficients have modulus at most $\min(2Z/X,4/(1+|m|))$ for $L\ge X$. The first estimate counts grid points. The second uses a geometric progression. The multiplication of the factors can therefore use precisely the integer heights already covered by the discrete sieve. The kernel approximates the indicator. Its Fourier expansion is exact.

### The direct short first moment

For $D=S^2a$, every fixed $\delta>0$ and all sufficiently large $X$, the proof gives
$$
\sum_{\chi\in\mathcal F}|D_\chi|
\le 4(\|f(0)\|+\operatorname{Var}_{[0,1]} f)X^\delta
\left(D\sqrt X+\sqrt D\,X^{4/5}\sqrt{Z/X}+Z\right).
$$
The endpoints $S,2S$ are both allowed. For the finite grid take $L=\lceil(2X)^{10}\rceil$. Each dyadic group of frequencies inside $[-J,J]$ costs at most $8\min(Z/X,1/J)$ times the sum over that whole window. The middle term follows from $J\min(Z/X,1/J)^2\le Z/X$. The total error of the cutoff over a retained box is absorbed by the first term. There are at most logarithmically many frequency groups. Only then do we restore the weight using a single majorant for the variation across the family. See [Height.lemma_10_1](../PrimeVariance/DirectHybrid.lean) and [Height.uniform_band](../PrimeVariance/WindowStatement.lean). Neither proof imports the nonvanishing library.

### Translated character sums in Section 11

The same partial summation can replace Fourier separation for both signs in the short interval. For a finite monotone sequence of sample points, clamping the arguments to $[-1,3]$ bounds the variation of $\Phi$ by $4C$ and of $\Phi(\cdot)-\Phi(\cdot+u)$ by $4C|u|$ when $|u|\le1$. Here $C$ bounds both the first and second derivatives. Only the support in $(0,1]$ is used. Consecutive terms have $|u|=1/Z$. Summing their costs and the final boundary term costs at most $20C$ times a common bound for the supremum and variation of the sampled weight.

In particular the Pólya–Vinogradov estimate for each divided lattice is uniform in the centre and the mesh. The replacement of the actual strip by a symmetric box is an equality before partial summation. The short strip is kept for small conductors. [BandSavings.lean](../PrimeVariance/BandSavings.lean) checks separately how the two pieces of the threshold control the first two terms of the hybrid estimate.

### A quantitative saving in the short mixed estimate

[Height.short_mixed](../PrimeVariance/StripMixed.lean) gives $Z X^{-\kappa}$ for **every** $\kappa<\lambda/3$ after division by the exact size of the parity family. This includes arbitrary squarefree test supports in the prescribed band with the logarithmic coefficient bound. Section 11 asked for some positive exponent. No estimate on zeros or on prime counts is used here.

The improvement over the first implementation (commit e13d5a9) is in the treatment of small conductors. In [ResidueMean.lean](../PrimeVariance/ResidueMean.lean) apply primitive orthogonality a second time before taking the trivial bound for the prime weights. For $m\le 2Z$, and either sign, this gives
$$
\sum_{X<n\le X+Z}\left|\sum_{\chi\bmod m}^{*}\chi(\pm n)\overline{\chi(w)}\right|
\le \sum_{d\mid m} d\left(\frac{\#((X,X+Z]\cap\mathbb N)}d+1\right)
\le 5Z\tau(m).
$$
Indeed, the possible indices in each residue class occupy different blocks of length $d$. The estimate is independent of the location of $w$. The sum of the scalar factors over the remaining partner is bounded by $X^{o(1)}/P_0$. Thus the price after summing the conductor factor is linear in the scale $S$, instead of quadratic with an extra fixed divisor.

Set $R=X^{\lambda/3}$ here (an auxiliary saving, distinct from the threshold called $R$ in the paper). For $Se<R^2$ the new estimate pays at most $S/R^3$ up to subpower factors, and $ia\le 2Se\le 2Z$ as required. Otherwise the final term of the hybrid estimate saves $1/\sqrt{Se}\le 1/R$, and the two upper cutoffs control the other terms. The principal character is handled separately.

### Where the short interval prime number theorem enters

For Theorem 1.5 the direct proof needs only
$$
\sum_{X<n\le X+Z}(\Lambda(n)-1)=o(Z)
\qquad (X^{3/5+\delta}\le Z\le X).
$$
The sum is centred at the actual number of integers. This differs from centring at the real length by less than one. For a prefix longer than $X^{3/5+\delta/2}$ use the same statement with $\delta/2$. For the shorter prefixes the trivial logarithmic bound suffices. Abel summation now gives the result for bounded variation, including complex weights. On passing from $q$ to an inducing modulus $d$, the upper endpoint stays fixed and the logarithmic cost is exactly $\log(q/d)$.

The formal discharge of this input goes through a stronger global error bound for the principal character of conductor one. The integrated explicit formula uses only nonvanishing of the Riemann zeta function to the right of the critical line. The final composition uses the corresponding instance of the imported theorem New.grh. The proofs of both the mixed sum and the translated cost are independent of this input. The original paper instead uses the short interval theorem of Guth and Maynard. No claim is made here to have formalized their proof.

### Comparing with Corollary 1.3 of Guth and Maynard

[PrimeIncrement.lean](../PrimeVariance/PrimeIncrement.lean) states the prime-count estimate in [arXiv:2405.20552v2](https://arxiv.org/abs/2405.20552v2), Corollary 1.3. The lower exponent is $17/30+\delta$, the upper exponent is $99/100$, and the absolute remainder is at most $C_\delta y\exp(-(\log x)^{1/4})$. We prove its implication for Theorem 1.5 separately from our proof of the estimate itself.

For $\delta=1/60$ the lower exponent is $7/12$. Replacing $\log x$ by $\log p$ costs at most $y/x$ per prime. [Subdivision.lean](../PrimeVariance/Subdivision.lean) bisects intervals longer than $2X^{3/5}$ until every length lies in $[X^{3/5},2X^{3/5}]$. For sufficiently large $X$ these lengths lie between $x^{7/12}$ and $x^{99/100}$ for **all** the new origins $X\le x\le 2X$. The relative errors add with the lengths. The bound for prime powers follows once on the full interval from Mathlib's estimate for $\psi-\theta$.

[PrimeCount.lean](../PrimeVariance/PrimeCount.lean) proves the same prime count from a global error at most $X^{11/20}$ for each prefix up to $2X$, which [PrimeBridge/Zeta.lean](../PrimeBridge/Zeta.lean) supplies via nonvanishing. This distinguishes the cited theorem from the route that establishes it in this repository.

### Prescribing the coefficient in Corollary 1.4

The proof of the corollary can be run with independent parameters. Fix $\eta\ge0$, $c>0$ with $s=\eta+c<1/6$, and $\nu>0$. On $X^{2/3-\eta}\le q\le X$ the number of failures of $V(X,q)\ge cX\log X$ is at most $X^{r+\nu}$ for sufficiently large $X$.

* [Tradeoff.direct](../PrimeVariance/Tradeoff.lean) gives $r=\min(1/3+s,\max(1/6+2s,2/15+4s))$, independently of half-plane nonvanishing.
* [prescribed_rate](../PrimeResults.lean) gives $r=3\eta+2c$ by the verified nonvanishing argument. For instance $c=\eta/2$ gives $4\eta$ before the loss when $0<\eta<1/9$. This sharpens the earlier convenient $7\eta$ and allows a larger interval of values of $\eta$.

Take $Q=X^{2/3-\eta}$ and $P=X^{1/3+s+\delta}$ with $\delta>0$ small enough for $s+2\delta\le1/6$ and $5\delta\le\nu$. With both losses set to $\delta$, the lower bound is exactly $cX\log X$. The direct estimate uses the two pieces of the new exponent at $1/3+s+\delta$. The second argument uses $P^2/Q=X^{3\eta+2c+2\delta}$ and absorbs the factor two into $X^\delta$. Both counts apply to the entire interval.

## Equation (7.3) without moving a contour a second time

The prime sums in Theorem 1.2 are already normalised to give a lower bound of order $\log q$ for the square after division by $\sqrt X$. Thus a uniformly bounded absolute error after this division has negligible cost. We can use the compact-support explicit formula directly. The verification needs only $C^2$ regularity and compact support in the open positive half-line.

Put $k(v)=e^{v/2}F(e^v)$ and $k_X(v)=k(v-\log X)$. For the Fourier convention $\widehat k(z)=\int k(v)e^{izv}dv$ one has

$$
\widehat k_X((\rho-1/2)/i)=X^{\rho-1/2}\widetilde F(\rho).
$$

For sufficiently large $X$, $k_X$ vanishes for $v\le0$. This removes both the term at $-\log n$ in the prime sum and the conductor term, whose coefficient is $k_X(0)$ by Fourier inversion. The positive leg gives $X^{-1/2}\sum_n\Lambda(n)\chi(n)F(n/X)$ with a minus sign in the formula. The gamma integral remaining after the conductor is set to one has absolute value bounded by the integral of the modulus with the original test $k$. Translation alters only the phase on the real line. Take the larger of the two constants for the two parities. The explicit formula proves absolute convergence as well.

Suppose the support lies in $[a,2C]$ with $a>0$ and $C\ge1$. Apply Theorem 1.2 at $CX$ to $f(t)=F(Ct)$. Then $C\|f\|_2^2=\|F\|_2^2$. Both the margin for the theorem and $aX>1$ hold uniformly for $1\le u\le 3/2-\delta$ and $X=q^u$. The loss in the logarithmic width is exactly $\log C$. For any $D>0$ the elementary estimate

$$
|U|^2\le (1+1/D)|V|^2+(1+D)|U-V|^2
$$

applies to the normalised prime sum and the negative of the sum over zeros. Choose $D$ large for the prescribed relative loss and then take $q$ large for the bounded error. This gives (7.3) for composite conductors too. The full argument appears in [PrimeSpectral](../PrimeSpectral), with the external proof of the explicit formula identified [here](../THIRD_PARTY/zeta23/CHANGES.md).

## Additional calculation in §11

[Translated sampling](translated-sampling.md) gives the same power in the error term for the second moment of the test as at origin zero. Splitting a divisor of $dq$ before counting the dual frequencies removes the need to cut the divisor sum in two. The proof note is supplementary to the fixed comparison and uses only the existing analytic estimates for the test.

## The distributional example in §12

[The law of the test](exponential-law.md) checks the unnumbered consequence following Proposition 12.3, including the stated width. The limit holds for any choice of parity at each step. The proof uses Taylor estimates on short intervals for the derivatives of the characteristic functions. The argument controls the order of the two limits and requires no uniformity in the moment order. The paper's method of moments is valid as stated.

## Size of the families in the proof of Corollary 12.2

[Counting by parity](parity-count.md) computes the exact leading coefficient for a whole block with real endpoints. It gives the explicit error $10Q(1+\log(2Q))^2$ for every $Q\ge1$. The argument in the comparison proof already gives upper and lower bounds on the correct scale without evaluating the coefficient.

## A matching lower bound for the cost in §6

[The sharp test](sharp-moment.md) has a second moment with an explicit main term given by the overlap of the coprime slices. For a full band the difference between this term and the upper bound of Proposition 2.2, after dividing by the energy and by $X$, is at most $C+2\log\log X$. For arbitrary subsets a power saving holds relative to the formula with the intersections retained, in the form of an additive error $X^{-\lambda+\varepsilon}$ after dividing by $X$. This result addresses the norm of the test used in the proof. It makes no prediction of equality for the variance of primes.

## Counting primes without logarithmic weights

[The prime-counting variant](prime-counts.md) proves the lower bound for the actual numbers of primes in the reduced classes, with the coefficient in 1.1 on the scale $X/\log X$. It also treats both primitive parity families. The proof uses a moving weight bounded by four, then removes the small primes and proper powers at a total cost of $O(\sqrt X)$ per character. The uniformity comes from the finite estimates behind Proposition 2.1. Simply substituting a varying weight in the published fixed-weight theorem would leave a gap.

### One exceptional set and simultaneous large values

[The same estimates](prime-counts.md#a-single-exceptional-set) extend to the direct exceptional set of 1.3, the prescribed tradeoff in §9 and the fractional moments of 12.1. The proof of 12.2 gives an additional conclusion. In each block, a positive proportion of the primitive characters of either prescribed parity give large complex sums **simultaneously** for $\Lambda$, $\log p$ and prime counts scaled by $\log X$. On this subfamily the sums even agree to within $O_\delta(\sqrt X)$, whereas their magnitudes are at least $c_\delta\sqrt{X\log X}$. The extra input is the estimate $\sum_{p\le X}\log^2(X/p)\le32X$, followed by the large sieve already used in the paper.

### Local removal of prime powers

[The interval argument](interval-counts.md) isolates an elementary bound for the weight of the proper powers in $(x,x+Z]$. For $Z\ge1$ and $0\le x\le2Z^2-Z$ their total von Mangoldt weight is $O(\sqrt Z)$, uniformly in the origin. The proof subtracts the two Costa–Pereira inequalities at different endpoints, then estimates the two resulting short prime sums with binomial coefficients. This avoids applying an estimate of size $O(\sqrt{x+Z})$ to the shortest intervals of §11.

The [composition with nonvanishing](../ProofNotes/LocalMain.lean) extends the moving-interval lower bound and the stronger exceptional-set count to ordinary prime counts. The interval weight uses $\log(x+Z)$ even at small origins. The logarithmic loss at the left endpoint is offset by the vanishing of the test there. All three weights have one exceptional set of size at most $X^\nu(1+P^2/Q)$ in Theorem 1.3. The paper’s 21 comparison targets are unaffected.

## §1 · Direct expansion and the range near X

[The pair formula](pairs.md) proves (1.3) with the strict restriction $1\le h<X/q$. The argument extends to any interval with real endpoints and any signed real weights. For $q\le A X^{3/4}$, the subtraction is at least $X^{5/4}/(4A)$ once $X$ is large. The diagonal is asymptotic to $X\log X$ throughout $1\le q\le X$. The exact identity $\varphi^*(r^2)=\varphi(r)^2$ gives the sequence $q=(n!)^2$ of admissible moduli for which the primitive proportion tends to zero.

For $1\le q\le X$, an elementary upper bound sieve for pairs gives
$$
 |V_w(X,q)-X\log X|\le\varepsilon X\log X+C X^2/\varphi(q)
$$
with an absolute $C$ for every $\varepsilon>0$ and all sufficiently large $X$. It applies to the Mangoldt weight, the weight $\log p$ on primes only, and the weight $\log X$ on primes only. In particular the unweighted prime counts have variance asymptotic to $X/\log X$ when $X/\varphi(q)=o(\log X)$. This supplements the lower bounds at the top of the range. The proof uses the ordinary prime number theorem. The 21 targets for comparison are unchanged.

## §9 · The endpoint of the comparison and sparse sets of moduli

The [refinement of the count through nonvanishing](sparse-sets.md) gives at most $P^2/(QX^b)$ exceptions to (1.6) and (1.7) for some $b=b(\varepsilon,f)>0$. The count is zero for $P^3\le X$. In particular, when the signal is small the proof uses the individual bounds to remove the additive one. The normalized estimate also applies with $P=\sqrt X$.

For any set of $k\ge X^r$ distinct moduli in $[X^\alpha,X]$, the average lower coefficient for $V(X,q)/(X\log X)$ is at least $\min(\alpha-1/2,(3\alpha+r)/2-1)-o(1)$. The estimate applies even to the minimum of the three class variances and both available primitive parity averages at the corresponding scales. The same coefficient with fixed loss $\varepsilon$ holds off a fraction $X^{-b}$ for any fixed $0<b<2\varepsilon$. The proof also gives a version for probability weights on the moduli.

## §§1, 3 and 11 · The upper endpoint for moving intervals

[The comparison with the diagonal](endpoints.md) applies to any bounded complex sequence on $(x,x+Z]$, with $x\ge0$, $x+Z\le2Z^2$ and $1\le q\le Z$. It costs $O(Z^2/\varphi(q))$ for the variance over classes with the observed mean. For each primitive parity it costs $O(Z^2\,2^{\omega(q)}(1+\log\log Z)/m_{q,\sigma})$, where $m_{q,\sigma}$ is the size of the nonempty family. The constants for sequences bounded by one are absolute. Reflected pairs now have to be sieved as well as positive shifts.

For bounded variation samples the main term is $Z\log(x+Z)\int_0^1|f|^2$ when the partial sums of $\Lambda-1$ on the interval are $o(Z)$. For classes this gives an asymptotic formula, with additive error $o_f(Z\log(x+Z))$, throughout $Z/(\log Z)^{1-\rho}\le q\le Z$ for any fixed $\rho>0$. Ordinary prime counts have the scale $Z/\log(x+Z)$. The formulas hold at both primitive parities for admissible moduli if $Z\,2^{\omega(q)}\le q(\log Z)^{1-\rho}$, and for almost all admissible moduli in $Z/(\log Z)^\gamma\le q\le Z$ if $\gamma<1-\log 2$. The exceptional set is independent of the origin and of the weight.

The initial interval uses the ordinary prime number theorem. For $x+Z\le2X$ and $Z\ge X^{1/2+\delta}$, with fixed $\delta>0$, the only nonvanishing input is for zeta. The repository supplies this proof. The changes above belong to the proof notes. The comparison targets on the main branch are unchanged.

## §§8 and 9 · Inverting the direct estimate

The [direct variant for arbitrary sets](sparse-sets.md#the-direct-sieve-on-the-same-sets) inverts the two estimates on a single exceptional set. For any $k\ge X^{3/10}$ distinct moduli between $X^{13/20}$ and $X$, the joint lower coefficient is $1/40$ by the direct proof and $1/8$ with the nonvanishing proof. For $k\ge\sqrt X$ both give $\alpha-1/2$ when the moduli are at least $X^\alpha$, $1/2\le\alpha\le1$. The proof covers arbitrary probability weights on the moduli. It shares the grid and harmonic sum arguments with the earlier method. The direct proof uses the ordinary prime number theorem.

## §3 · Exact parity support and sharp normalization

The [finite classification](parity-count.md#exact-support-and-optimal-constants-in-3) tightens the error in (3.2) to $1/2$. Outside $q\equiv2\bmod4$ both signs occur except at $1,3,4,12$. For every nonempty parity family of size $m$ the bounds $4q\le5m\tau(q)^2$ and $15\varphi(q)^2\le64qm\le64\varphi(q)^2$ are sharp. Equality examples are checked in Lean. In particular the factor $4$ in the eventual upper bound on $q/(m\tau(q)^2)$ can be replaced by $5/4$ whenever the quotient is defined.

## §§7 and 12 · First moments at one modulus

The [single-modulus estimates](first-individual.md) combine the lower fractional moments with the upper bounds near the endpoint. They apply the minimum before averaging, so the characters in the large-values conclusion are common to $\psi$, $\theta$ and $(\log X)\pi$. The family in Theorem 12.1 can also be replaced by all nonprincipal characters of one parity with mass $\varphi(q)/2$, including at even moduli with no primitive characters. The first-moment argument for a fixed modulus has a narrower range than the block argument of Corollary 12.2. The single comparison on the main branch is unchanged.

## §12 · All primitive families near the endpoint

The [conductor sieve](conductor-sieve.md) gives an individual version of Corollary 12.2 on $X/(\log X)^{1-\rho}\le q\le X$ for both primitive parities at every $q\not\equiv2\bmod4$. It removes the condition on $2^{\omega(q)}$ at the cost of a constant depending on $\rho$. The threshold for a positive proportion is any fixed $t<2^{-5/4}$ in units of $\|f\|_2\sqrt{X\log X}$. The comparison of weights also extends to lists of growing length. The proof uses a square of a truncated divisor sum over the missing prime factors in the conductor. The leading diagonal is the same at every level because the original coprimality condition is retained.

## §§11 and 12 · Simultaneous changes of prime weights

The [comparison of two weights](weight-lists.md) now costs $O_\rho(B^2 Z/\log Z)$ in mean square over either primitive parity in the logarithmic range. It holds in translated intervals. In the individual first moment the admissible size of the list increases from a power of $\log X$ below $\min(1,\rho)$ to a sufficiently small positive multiple of $(\log X)^2$. The same characters work for the whole ball of complex perturbations in the prescribed directions. A construction using distinct weights proves that the exponent two cannot be increased for this ball. The obstruction uses signed coefficients and leaves the optimal length of a list considered on its own undecided. The proof uses the pair bound, Lemma 4.1 and the conductor sieve. The comparison targets and submission metadata remain unchanged.

## §§3 and 12 · Explicit dependence on the margin

The [refined conductor sieve](endpoint-constants.md) replaces the sixth power of the level by its square, at cost $e^4$. Summing the mass below a variable cutoff gives $q/\varphi(q)\le2\log\log Z+O(1)$ for $q\le Z$. For $0<\kappa\le1$ the sieve retains at least $\kappa/2-o(1)$ of this mass at level $(\log Z)^\kappa$. Excluding a fixed initial set of primes exactly and projecting to the sign before applying the sieve give an upper second moment with limiting coefficient at most $4/\rho$ for $X/(\log X)^{1-\rho}\le q\le X$. This gives explicit constants in the first moment and in the common proportion for a ball of perturbations. The multiplier on the size of the list and the cutoff on $X$ still depend on the weight. No optimality claim is made for the coefficient $4/\rho$ or for the dependence on $\rho$.

## §9 · The original density argument

The [second count in Proposition 8.1](density-route.md) now also follows from the estimate on zeros in (9.1) for primitive nonprincipal characters. The proof gives a common nonnegative majorant for all prefix sums, using a smooth function whose transitions fit strictly between consecutive sample points. Its spectral sum converges absolutely. This removes the height selection in the contour argument and permits an elementary split of each complex sum by its norm. The proof groups conductors before applying density and sums the resulting cost over divisors. A separate application of `New.grh` supplies the required zero count. The classical proof of the grand density theorem is outside this deduction. The single comparison continues to use the stronger direct fourth-moment bound, independent of `New.grh`.

## §11 · A second proof of the larger logarithmic coefficient at the original origin

The [wider band](interval-pairing.md) gives the factor $3/2$ for $X^{4/5}\le q\le Z\le X$ using only an ordinary short prime count. This includes the boundary. The argument also covers part of the range below $X^{4/5}$ with a different coefficient. The gain comes from using the four-thirds moment of the prime sum against the fourth moment of the signed shifts. The squared shift polynomial is supported in a translated interval of length $O(XZ/r^2)$ even when its largest index is of order $X^2/r^2$. Both statements apply at origin $X$. The existing result with moving origin uses a uniform bound on twists and covers a larger range. The 21 targets in the one comparison remain unchanged.
