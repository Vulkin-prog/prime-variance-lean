# From (9.1) to Proposition 8.1

The second estimate of [Proposition 8.1](https://doi.org/10.5281/zenodo.25442185) bounds the number of exceptional moduli by $X^{E(v)+\nu}$. The split in §9 of the paper leads to this exponent. Here is a proof with the same split and an exact smooth cutoff. It works for both signs together on the whole interval $Q\le q\le X$.

## What is used

* [SliceInput.lean](../ProofNotes/SliceInput.lean), `density_route`, proves the estimate from the density bound alone, under the size and weight conditions of the proposition.
* [SliceMain.lean](../ProofNotes/SliceMain.lean), `by_density`, supplies the bound through a separate proof of half-plane nonvanishing. The [intermediate implication](../ProofNotes/SliceLine.lean) needs only primitive nonprincipal characters. At $\beta=1/2$ it uses the local bound for the number of zeros. Above $1/2$ the count vanishes.
* The [single comparison](https://github.com/Vulkin-prog/prime-variance-lean/tree/ee507c1dca1c2d8ad825ade691d9069d1abea1ce) proves the proposition by a [direct fourth-moment argument](../PrimeVariance/DirectExceptional.lean), independent of both density and half-plane nonvanishing. The discussion below concerns a supplementary proof. The 21 comparison targets and their proofs remain unchanged.

Write $b(\beta)=3(1-\beta)/(2-\beta)$. For primitive characters of conductor $m>1$, let $N_\chi(\beta,U)$ count zeros with $0<\Re\rho<1$, $\Re\rho\ge\beta$ and $|\Im\rho|\le U$, with their analytic multiplicities. [GrandDensity](../ProofNotes/SliceZeros.lean) asks, for each $\eta>0$, for a constant uniform in $1/2\le\beta\le1$ and $M,U\ge2$ such that
$$
\sum_{1<m\le M}\ \sum_{\chi\bmod m}^{*} N_\chi(\beta,U)
 \ll_\eta (M^2U)^{b(\beta)+\eta}.
$$
The principal character has its own term in the sieve. The [exponent calculation](../ProofNotes/SliceExponent.lean) also checks the two powers for the detection lengths of §9. The classical analytic proof of this density theorem via zero detection is a separate problem.

## A sharp sum from a smooth test

Take $X\ge1$ and an integer $1\le j\le 2X$. Let $p$ be a smooth increasing step with $p(t)=0$ for $t\le0$ and $p(t)=1$ for $t\ge1$. Set
$$
a=\log(3/2),\qquad c=\log(j+1/2),\qquad
g(t)=p(8X(t-a))-p(8X(t-c)).
$$
The [two transitions](../ProofNotes/SharpLog.lean) have width $1/(8X)$, so $g(\log n)=\mathbf{1}_{2\le n\le j}$ at each positive integer $n$. Indeed the first integer after $j+1/2$ is separated from it on the logarithmic scale by at least $1/(2j+2)$. This also works for $j=1$, when the two steps coincide. The prefix for $j=0$ vanishes separately.

Use $k(t)=e^{t/2}g(t)$ in the [explicit formula for primitive characters](../Zeta23/ThmE/MainChi.lean). The support is contained in $[a,\log(4X)]$. There is no negative half-line contribution and the term proportional to $\log m$ vanishes since $k(0)=0$. Write
$$
H(s)=\int_{\mathbb R} g(t)e^{st}\,dt .
$$
[SharpFormula.lean](../ProofNotes/SharpFormula.lean) gives the identity
$$
\sum_{n\le j}\Lambda(n)\chi(n)
 = A_{\chi,X,j} - \sum_\rho \operatorname{ord}_\rho L(s,\chi)\,H(\rho)
$$
with absolute convergence. The [archimedean integral](../ProofNotes/SharpArch.lean) satisfies $|A_{\chi,X,j}|\ll_\epsilon X^{1/2+2\epsilon}$ uniformly in both parities.

For $0<\epsilon\le1$ the [transform bound](../ProofNotes/SharpDecay.lean) on the whole closed strip $0\le \sigma\le1$ is
$$
 |H(\sigma+it)|\ll_\epsilon X^{\sigma+2\epsilon}(1+|t|)^{-1-\epsilon}.
$$
Indeed the [$L^1$ norms](../ProofNotes/SharpNorms.lean) of $g'$ and $g''$ are $O(1)$ and $O(X)$ because the derivatives are supported on [two short intervals](../ProofNotes/SharpEdges.lean). Use [integration by parts](../ProofNotes/SharpIntegral.lean) once or twice for large ordinates and the trivial integral bound near zero. The [gamma factor](../ProofNotes/SharpGamma.lean) on the central line grows at most as $(1+|t|)^{\epsilon/2}$ after removing the conductor term. No lower bound on $|\rho|$ or choice of truncation height enters.

## A single majorant for every prefix

Put $K=X^z$ for fixed $z>0$ and choose $\epsilon=\min(1,z/6)$. On a [grid](../ProofNotes/SliceLevels.lean) of step $\epsilon$ starting at $1/2$, assign $\rho$ to the last level $\beta$ at or below $\max(1/2,\Re\rho)$. Write $\beta'=0$ for the first level and $\beta'=\beta$ otherwise. The [weighted count](../ProofNotes/SliceHeight.lean)
$$
 Z_\epsilon(\beta',\chi)=\sum_{i\ge0}\frac{N_\chi(\beta',2^{i+1})}{(2^i)^{1+\epsilon}}
$$
dominates the sum of the ordinate weights. For each zero use the [unique index](../ProofNotes/SliceHeightEdge.lean) with $2^i\le1+|\Im\rho|<2^{i+1}$. A zero on the edge of a counting rectangle is included.

[Counting in unit intervals](../ProofNotes/SliceLocal.lean) gives $Z_\epsilon(\beta',\chi)\ll_\epsilon m^{\epsilon/2}$. Above the first level, (9.1) with $\eta=\epsilon/2$ bounds the sum over $m\le M$ and primitive characters by $O_\epsilon(M^{2b(\beta)+\epsilon})$. Both series are bounded using the geometric ratio $2^{-\epsilon/2}$. At $1/2$ use the individual estimate and the trivial bound for the number of characters.

Thus a [common majorant](../ProofNotes/SliceMajorant.lean) for a level is a constant times $X^{\beta+3\epsilon}Z_\epsilon(\beta',\chi)$, plus the archimedean bound at the first level. For $M\le4X^2$ the [extra losses](../ProofNotes/SliceCost.lean) cost at most $O_\epsilon(X^{5\epsilon})$ including the mesh. Since $5\epsilon<z$, for large $X$ these majorants $J_\beta$ satisfy the [slice bounds](../ProofNotes/SliceData.lean)
$$
 \max_{j\le2X}\left|\sum_{n\le j}\Lambda(n)\chi(n)\right|\le\sum_\beta J_\beta(\chi),
 \qquad 0\le J_\beta(\chi)\le KX^\beta,\qquad
 \sum_{m\le M}\sum_{\chi\bmod m}^* J_\beta(\chi)
 \le K X^\beta M^{2b(\beta)} .
$$
Here $m>1$ in the prefix bound, $m\le4X^2$ and $2\le M\le 4X^2$. The number of levels depends only on $z$ and is eventually at most $K$. This is a version of (9.2) with positive majorants. It suffices to split complex sums after taking absolute values. Given $|w|\le A+B$, take the part of modulus $\min(|w|,A)$ in the direction of $w$ and put the rest in the other part. At $w=0$ take both parts zero. [SliceSplit.lean](../ProofNotes/SliceSplit.lean) checks this construction without choosing an argument.

## Counting before applying the large sieve

Suppose $P\le X^v$, $1/3\le v\le2/5$. Let $\tau\in[2/3,4/5]$ solve $\tau+(2b(\tau)-1/2)v=1$ and put $E(v)=3v/2+\tau-1$. Use $z=\min(\theta/640,\nu/1824,1/10000)$ and split at $u=\tau+384z$. Here $\theta$ is the fixed margin in the lower cutoff of the test and $\nu$ is the permitted loss in the count.

For the large bands we have $Q\le K^{480} S^2$ and $Q\ge\sqrt X$, hence $X^{1/5}\le S\le P$. The [sparse terms](../ProofNotes/SliceSparse.lean) have $\beta>u$. If $2b(\beta)\ge1/2$, the function $\beta+(2b(\beta)-1/2)v$ decreases by at least one eighth of each increment on $[2/3,1]$. Otherwise use the lower bound on $S$. This case begins at $10/11$ and $\beta+(2b(\beta)-1/2)/5\le10/11$. Both cases give
$$
 X^\beta S^{2b(\beta)-1/2}\le X/K^{48}.
$$
The [dense terms](../ProofNotes/SliceRange.lean) have $\beta\le u$. Up to $\tau$ the function $2\beta+(1+2b(\beta))v$ increases by at least a third of each increment. At $\tau$ its value is $2+E(v)$. From $\tau$ to $u$ the increase is at most $768z$.

Define $D(m)=\sum_{\chi\bmod m}^*(\sum_{\beta\le u}J_\beta(\chi))^2$. For $a\mid e\mid d$, the [cost at the inner divisor](../ProofNotes/SliceWeights.lean) is
$$
 W(e)=1+\frac{P}{(2X)^2e}\sum_{a\mid e}\sum_{i\le2P}D(ia).
$$
For $A\le a\le2A$, [count each conductor](../ProofNotes/SliceFactors.lean) $m=ia\le4PA$ by first choosing $a\mid m$. Then $i$ is fixed. With $A\le2X$ the modulus $m$ stays within $4X^2$. Using both bounds on the majorants, then summing dyadic blocks and the two harmonic sums over multiples, gives
$$
 \sum_{d\le2X}\frac1d\sum_{e\mid d}W(e)
 \le K^{11} X^{E(v)+768z}.
$$
The [bound in each band](../ProofNotes/SliceSplit.lean) for $S\le i\le2S$ is an absolute sum at most $2X\sqrt S\,e^{3/2}/K^{40}$ for the sparse part and a sum of squares at most $K^{332}(2X)^2 W(e)e/S$ for the dense part. Both are uniform in the same cutoffs. The [extra factor](../ProofNotes/SliceResponse.lean) $\sqrt e$ in the sparse estimate combines with $\sqrt e$ in the sieve and is absorbed by $d$.

The [column](../ProofNotes/SliceColumns.lean), [band](../ProofNotes/SliceBands.lean) and [row](../ProofNotes/SliceRows.lean) estimates now use $W(e)$ in the dense term. The ordinary large sieve suffices to initialize the proof. [Summing the two signs](../ProofNotes/SliceTail.lean) and using the [final power calculation](../ProofNotes/SliceTheorem.lean) bounds the exceptional set by
$$
 K^{920} X^{E(v)+768z}\le X^{E(v)+\nu}.
$$
Away from it the error in the mixed moment after division by $q$ is at most $X^{1-z}$. This proves the claimed count with a uniform positive saving.
