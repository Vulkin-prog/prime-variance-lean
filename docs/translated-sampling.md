# One power margin in the translated second moment

This proof note refines the estimate used in §11 of [the paper](https://doi.org/10.5281/zenodo.25442185). The proof is [TranslatedCost.lean](../ProofNotes/TranslatedCost.lean). It supplements the [fixed comparison of 21 statements](https://github.com/Vulkin-prog/prime-variance-lean/tree/ee507c1dca1c2d8ad825ade691d9069d1abea1ce). That comparison already proves Theorem 1.5 and the moving interval extension, using a different bound for the cost. The note changes none of the comparison statements or their dependencies.

## Estimate

Fix a smooth cutoff $\Phi$ compactly supported in $(0,1)$, $\lambda>0$ and $\varepsilon>0$. Let $0<q\le Z\le X$, $q\not\equiv2\bmod 4$, $0\le x\le2X$ and $Y=Z/q$. Let $I$ be any subset of the squarefree integers in the band
$$
YX^\lambda\le\ell\le P\le\sqrt Z X^{-\lambda}.
$$
Write $H_I=\sum_{\ell\in I}1/\varphi(\ell)$ and
$$
B_\chi=\sum_{m\ge1}\chi(m)\Phi((m-x)/Z)
          \sum_{\ell\in I}\frac{\mu(\ell)}{\varphi(\ell)}c_\ell(m).
$$
For each primitive parity family and all sufficiently large $X$, the probability mean satisfies
$$
\mathbb E_{q,\sigma}|B_\chi|^2
  \le Z\left(H_I\|\Phi\|_2^2+X^{-\lambda+\varepsilon}\right).
$$

The threshold is uniform in $x,Z,q,I,P$ and the parity. The previous translated estimate used $YX^{2L}$ and $\sqrt Z X^{-L}$ with error $X^{-L/10}$ in the parentheses. On the displayed band, $L=\lambda/2$ was admissible there. The improvement concerns an upper bound for the test. It makes no claim about the error in the prime number theorem for short intervals.

## Counting the frequencies

For a reduced numerator $d$ prime to $q$, inclusion and exclusion over the sampled frequencies introduces $i\mid dq$. Write $i=cb$ with $c\mid d$, $b\mid q$, and put $d'=d/c$. The step in the sample becomes $iY/d=bY/d'$. This identity makes the location of each window independent of $c$.

In the notation of [Peaks.lean](../PrimeVariance/Peaks.lean), put $T=x/Z$. The nonzero dual products $nd'$ lie in three windows of radius $2bY$ centred at $0,2TbY,-2TbY$. There are at most $18bY$ integers in their union since $bY\ge1$. They have size $O(X)$ because $b\le q$. Each has at most $K$ positive divisors, where $K=X^{o(1)}$ also bounds the harmonic sums and the local divisor factors. For fixed $c$, the map from the multiples of $c$ to the possible $d'$ is injective.

The normalisation leaves the weight $1/(cb)$. Thus summing over all the divisors and the reduced numerators together costs at most
$$
18YK\sum_{b\mid q}\sum_{c\le X}\frac1c\le18YK^3.
$$
This is **dividedPeaks_sum**. No separate cutoff is needed for either divisor. For each local part $a\mid\operatorname{rad}(q)$ of the original period, the lower endpoint gives $1/d\le a/(YX^\lambda)$. This pays for the $Y$ in the count. The factor $a$ is harmless when multiplied by the local weight $1/\varphi(a)$. The rest of the proof uses the same fraction moment and Fourier tail as the original translated estimate. See **divided_diagonal**, **finite_divided** and **one_margin**.

## Check

Use Lean and Mathlib 4.37.1 on this branch. From the repository root run

    lake exe cache get
    lake build PrimeVariance.ShiftCost
    lake env lean -DautoImplicit=false ProofNotes/TranslatedCost.lean

The final command also reports the axioms of **PrimeVariance.Cost.one_margin**. They are propext, Classical.choice and Quot.sound. OpenAI Codex (GPT-6) developed and checked this argument during the review of §11.
