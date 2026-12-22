# The two ends of the pair expansion in §1

The introductory calculation [(1.3)](https://doi.org/10.5281/zenodo.25442185) explains why positivity alone is ineffective at $q\asymp X^{3/4}$. It also suggests a different argument near $q=X$. This note proves the identity, the orders of its terms and a matching upper bound in that last range. The results are supplementary. The paper has one comparison with the same 21 targets.

## Three variances

Write $L=\log X$. For the weights $\Lambda(n)$, $\mathbf 1_{n\ \mathrm{prime}}\log n$ and $\mathbf 1_{n\ \mathrm{prime}}L$, let $V_w$ denote the unnormalised sum of squared deviations of their reduced class sums from the empirical mean. For the third choice $V_w=L^2 V_\pi$, where $V_\pi$ uses ordinary prime counts. There is an **absolute** $C$ such that, for every $\varepsilon>0$ and all sufficiently large $X$, uniformly in $1\le q\le X$,

$$
 \left|V_w(X,q)-X L\right|
 \le \varepsilon X L+C\frac{X^2}{\varphi(q)}.
$$

This is [`whole_range`](../ProofNotes/PairAsymptotic.lean) in the namespace `PrimeVariance.Pairs`. Thus if $X/\varphi(q)=o(L)$ the three variances are asymptotic to $X L$ with the normalizations just given. For every fixed $\delta>0$ this holds throughout

$$
 \frac{X}{(\log X)^{1-\delta}}\le q\le X.
$$

Here $\log q\sim\log X$. The asymptotic for the Mangoldt weight therefore has the form of [Fiorilli, (4)](https://arxiv.org/abs/1301.5663v2). This is the elementary regime in which the occupied classes account for a vanishing fraction of the available classes. At $q=X^\alpha$ with fixed $0<\alpha<1$ the second term on the right is too large to imply that asymptotic. In particular it cannot replace the proof of Theorem 1.1 at $q\asymp X^{3/4}$. No claim of historical priority is intended.

## The exact pair identity

Put $D_q=\sum_{n\le X,\ (n,q)=1}\Lambda(n)^2$. The [finite calculation](../ProofNotes/PairFormula.lean) works in any interval $(x,x+Z]$ with nonnegative origin, real endpoints and arbitrary signed real weights. In particular `equation_1_3` states

$$
 V(X,q)=D_q+
  2\sum_{1\le h<X/q}\ \sum_{\substack{n\le X-hq\\(n,q)=1}}
       \Lambda(n)\Lambda(n+hq)
  -\frac{\psi_q(X)^2}{\varphi(q)}.
$$

The outer inequality is strict even when $X/q$ is an integer. The kernel from the residue sums is symmetric. On its strict upper triangle the second index has a unique representation $m=n+hq$. This yields the factor two.

The [diagonal estimate](../ProofNotes/PairSize.lean) uses the ordinary prime number theorem. The sum of $\log p$ over primes dividing $q$ is at most $\log q$. On the remaining primes above $X^{1-\eta}$, one factor of $\log p$ is at least $(1-\eta)L$. Consequently, uniformly for $1\le q\le X$,

$$
  D_q\sim XL,\qquad \psi_q(X)\sim X.
$$

If $q\le A X^{3/4}$, for fixed $A>0$, then $\psi_q(X)^2/\varphi(q)\ge X^{5/4}/(4A)$ for all sufficiently large $X$. This is larger than the diagonal. At the opposite end the [diagonal alone](../ProofNotes/PairEndpoint.lean) gives a coefficient tending to one as $X/(\varphi(q)L)\to0$. For counts we use $L$ times the number of primes coprime to $q$. The [bounded cutoff](prime-counts.md#why-changing-the-weight-needs-an-argument) makes this mass asymptotic to $X$ as well.

## A finite upper bound sieve for the pairs

Let $d\ge1$ be an integer. At a prime $p$ forbid the residue $0$ and also $d\bmod p$ if $p>2$ and $p\nmid d$. Let $\kappa_p$ be the size of this set, and put $g_p=\kappa_p/(p-\kappa_p)$. The [local function](../ProofNotes/PairLocal.lean) $u_p$ is $-1$ on the forbidden residues and $g_p$ elsewhere. Its mean is zero and its mean square is $g_p$.

Take the primes up to $Y=X^{1/64}$ and let $s$ run over their subsets with $m_s=\prod_{p\in s}p\le Z=Y^8$. Define

$$
 F(x)=\sum_s\prod_{p\in s}u_p(x),\qquad
 M=\sum_s\prod_{p\in s}g_p.
$$

If $n$ and $n+d$ are both prime and $n>Y$, then $F(n+d)=M$. In a product indexed by $s,t$ the [complete period](../ProofNotes/PairPeriod.lean) has length $m_{s\cup t}$. The [average](../ProofNotes/PairGram.lean) vanishes for $s\ne t$ because a prime occurs on only one side. For $s=t$ it is $\prod_{p\in s}g_p$. There are at most $Z$ subsets by unique factorisation, each wave has size at most $Z$, and the joint period is at most $Z^2$. The [incomplete periods](../ProofNotes/PairSieve.lean) therefore cost at most $Z^6$, giving

$$
  \sum_{n\le X} F(n+d)^2\le X M+Z^6\le 2 X M.
$$

To see how much mass remains, first include every subset. The total is $W=\prod_{p\le Y}(1+g_p)$. The inclusion probability of $p$ is $\kappa_p/p$. Thus the [mean of $\log m_s$](../ProofNotes/PairLog.lean) is bounded by

$$
  2\sum_{p\le Y}\frac{\log p}{p}\le 2(4+\log Y)\le4\log Y
$$

for $\log Y\ge4$. Hence $M\ge W/2$. Write $T(d)=d/\varphi(d)$. Let $P$ be the product of the primes up to $Y$. The [local inequality](../ProofNotes/PairEuler.lean)

$$
  \left(\frac p{p-1}\right)^2
    \le (1+g_p)
       \begin{cases}
         p/(p-1), &p\mid 2d,\\
         1, &p\nmid 2d
       \end{cases}
$$

gives $T(P)^2\le W T(2d)$. Every squarefree integer up to $Y$ divides $P$, so the band estimate from the paper yields $T(P)\ge\log Y-O(1)$. Since $T(2d)\le2T(d)$, we obtain $(\log Y)^2\le16 M T(d)$ for large $Y$. This proves, uniformly in $d\ge1$,

$$
 L^2\#\{Y<n\le X : n,\ n+d\text{ prime}\}\le 131072 X T(d).
$$

## Returning to the variance

The [weight comparison](../ProofNotes/PairWeights.lean) allows $0\le w(n)\le L$ on the chosen finite support and $w(n)\le\Lambda(n)$ on nonprimes. Proper powers and primes up to $Y$ cost $O(\sqrt X)$ in total mass. Multiplying by $L$ at the other entry costs at most $X$ for all sufficiently large $X$, for each of the two orderings. This raises the last constant to 131074 for any subcollection of the pairs with both endpoints in $[1,X]$.

Finally $T(hq)\le T(h)T(q)$, and [summing the shift factor](../ProofNotes/PairShifts.lean) gives

$$
 \sum_{h<X/q} T(hq)\ll\frac{X}{\varphi(q)}
$$

where $h$ is positive. Indeed $T(h)=\sum_{a\mid h}\mu^2(a)/\varphi(a)$ and $\sum_a 1/(a\varphi(a))$ converges. Thus the positive pair contribution and the centring term are each $O(X^2/\varphi(q))$. This finishes the proof.

## Primitive families and the size of the totient

[PairFamilies.lean](../ProofNotes/PairFamilies.lean) proves two other facts used to interpret §1.

* $\varphi^*(r^2)=\varphi(r)^2$, so the primitive proportion at $q=(n!)^2$ equals $\varphi(n!)/n!$. It tends to zero because every squarefree integer up to $n$ divides $n!$. These moduli tend to infinity and none is $2\bmod4$.
* For every $q\le X$, $T(q)\le C_0+4\log\log X$ once $\log X\ge1$. Give each squarefree divisor $a$ of $q$ mass $1/\varphi(a)$. The [mean of $\log a$](../ProofNotes/DivisorDrift.lean) is at most $2+\log\log X$. At least half the mass has $\log a$ at most twice this quantity. The estimate for the band up to that cutoff proves the claim. This gives the stated range of the asymptotic.

See the [build instructions](exponential-law.md#reproduction-on-this-branch). The new proofs were developed and checked by OpenAI Codex (GPT-6). They use the ordinary prime number theorem and do not import the proof of half-plane nonvanishing.
