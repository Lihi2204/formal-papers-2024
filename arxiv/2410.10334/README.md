# Component Spectrum of Large Sparse Uniformly Random Magical Squares (`arXiv:2410.10334v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This file records the mathematical statement discrepancies identified in the compiled LaTeX
source `main.tex` (`arXiv:2410.10334v1`, submitted 2024-10-14)
of Souvik Ray, *Component Spectrum of Large Sparse Uniformly Random Magical Squares*, together
with the exact amended statements formalized in Lean 4 and compiling counterexamples in
[`ErrataCounterexamples.lean`](Papers/arxiv_2410_10334/ErrataCounterexamples.lean) and
[`ErrataSheppLloyd.lean`](Papers/arxiv_2410_10334/ErrataSheppLloyd.lean).

1. **Section 2 Proposition (`main.tex`, line 188) — missing $r = 2$ specialization and index typo**:
   - *Compiled source*: States that for $N_x \sim \mathbb{P}_x$ and
     $\mathcal{A} \mid (N_x = n) \sim \mathrm{Uniform}(\mathcal{M}(n, r))$ (with free $r$),
     $\{\chi_i(\mathcal{A}) : n \ge 1\}$ is a collection of independent Poisson variables with
     $\chi_1(\mathcal{A}) \sim \mathrm{Poisson}(x)$ and $\chi_i(\mathcal{A}) \sim \mathrm{Poisson}(x^i / (2i))$
     for all $i \ge 2$.
   - *Discrepancy & repair*: Both the preceding paragraph (`main.tex`, lines 183–184) and the
     proof (`main.tex`, lines 198–200) specialize to $r = 2$, and the index set prints `n ≥ 1`
     instead of `i ≥ 1`. For $r = 1$ and $x = 1/2$, every $A \in \mathcal{M}(n, 1)$ satisfies
     $\chi_2(A) = 0$ and $\chi_1(A) = n$, so $\mathbb{P}(\chi_2(\mathcal{A}) = 0) = 1 \neq e^{-1/16}$
     and $\mathbb{P}(\chi_1(\mathcal{A}) = 0) = \sqrt{1/2}\, e^{-1/4} \neq e^{-1/2}$; for $r = 3$ and
     $x = 1/4$, $\mathbb{P}(\chi_2(\mathcal{A}) = 1) \ge \frac{3\sqrt{3}}{256} e^{-1/8} > \frac{1}{64} > \mathrm{Poisson}(1/64)(\{1\})$.
     Formalized for `MagicSquare n 2` in `MagicSquarePoissonized.hasLaw_componentCount_poissonizedMagicSquareMeasure`
     and `iIndepFun_componentCount_poissonizedMagicSquareMeasure`; disproved for $r = 1$ and $r = 3$ in
     `ErrataCounterexamples.erratum_L188_false_for_r_eq_one` and
     `ErrataCounterexamples.erratum_L188_false_for_r_eq_three`.

2. **Section 2 Central Limit Theorem (`main.tex`, lines 331–334) — missing $r = 2$ specialization**:
   - *Compiled source*: States that for $\mathcal{A}_n \sim \mathrm{Uniform}(\mathcal{M}(n, r))$
     and $C_n = C(\mathcal{A}_n) := \sum_{i=1}^n \chi_i(\mathcal{A}_n)$,
     $(C_n - \frac{1}{2}\log n) / \sqrt{\frac{1}{2}\log n} \xrightarrow{d} N(0, 1)$ without
     restricting $r$.
   - *Discrepancy & repair*: Both the motivating paragraph (`main.tex`, lines 326–330) and the
     entire proof (`main.tex`, lines 337–378) assume $r = 2$. For $r = 1$, $C(\mathcal{A}_n) = n$
     deterministically; for every $r \ge 3$, $\mathbb{P}(C(\mathcal{A}_n) = 1) \to 1$.
     Formalized for `uniformMagicSquare n 2` in
     `TotalComponentsCLT.tendstoInDistribution_centeredScaledTotalComponents`; disproved for
     $r = 1$ and all $r \ge 3$ in `ErrataCounterexamples.erratum_L332_false_for_r_eq_one` and
     `ErrataCounterexamples.erratum_L332_false_for_r_ge_three`.

3. **Section 2 CLT Proof (`main.tex`, lines 369–376) — $\sigma_n^2 = \log n$ vs. $\frac{1}{2}\log n$**:
   - *Compiled source*: Sets $t_n = \exp(\sigma_n^{-1} s)$ with $\sigma_n^2 = \log n$ and derives
     limiting log-MGF $s^2 / 4$ (the cumulant of $N(0, 1/2)$), whereas the theorem statement (line 333)
     divides by $\sqrt{\frac{1}{2}\log n}$ to obtain $N(0, 1)$.
   - *Discrepancy & repair*: Using $\sigma_n = \sqrt{\frac{1}{2}\log n}$ yields limiting log-MGF
     $s^2 / 2$ and weak limit `gaussianReal 0 1` (`TotalComponentsCLT.tendsto_integral_exp_centeredScaledTotalComponents`);
     the $\sqrt{\log n}$ normalization is verified to give limiting MGF $\exp(s^2 / 4) \neq \exp(s^2 / 2)$
     for $s \neq 0$ in `ErrataCounterexamples.erratum_L376_cumulant_at_sqrt_log`.

4. **Section 3 Tauberian Difference Formula (`main.tex`, line 503) — sign in exponent $2^{2(n-k)}$**:
   - *Compiled source*: Writes
     $$\mathbb{E}\left[2^{-c_{-1}(\Pi_n)}\left(1 - \frac{1}{2} c_1(\Pi_n)\right)\right] = 2^{-2n}\binom{2n}{n} - \sum_{k=1}^n \frac{(k - 1) 2^{2(n-k)}}{2^k k!} \binom{2(n-k)}{n-k},$$
     with $2^{2(n-k)}$ instead of $2^{-2(n-k)}$ from the power series $(1 - x)^{-1/2} = \sum_{m \ge 0} 2^{-2m} \binom{2m}{m} x^m$.
   - *Discrepancy & repair*: At $n = 3$ on `Equiv.Perm (Fin 3)`, the expectation equals $5/24$,
     whereas the printed right-hand side evaluates to $-35/48$. Formalized with the exact
     coefficient identity in `PermutationTauberian.integral_two_rpow_neg_nonFixed_mul_one_sub_half`;
     disproved at $n = 3$ in `ErrataCounterexamples.erratum_L503_false_at_three`.

5. **Section 3 Largest-Component Limit Theorem (`main.tex`, line 512) — $\sqrt{e}$ vs. $\sqrt{\pi}$ prefactor**:
   - *Compiled source*: States that $L(\mathcal{A}_n)/n$ converges weakly to a probability measure
     $\mathcal{L}$ on $(0, 1)$ with moments
     $$\int_{(0,1)} u^m \, d\mathcal{L}(u) := \frac{\sqrt{e}}{2\Gamma(m + 1/2)} \int_0^\infty \exp\left(-\frac{1}{2}\int_u^\infty \frac{e^{-v}}{v}\,dv - u\right) u^{m-1}\,du, \quad \forall m \ge 1.$$
   - *Discrepancy & repair*: Combining $(n!)^2 / H(n, 2) \sim \sqrt{\pi / e}\, n^{1/2}$ (`main.tex`,
     line 519) with $\upsilon_{n,m} \sim (\gamma_m / \Gamma(m + 1/2)) n^{m - 1/2}$ where
     $\gamma_m = \frac{\sqrt{e}}{2} \int_0^\infty \dots$ (`main.tex`, line 575) cancels $\sqrt{e}$
     and leaves $\sqrt{\pi} / (2\Gamma(m + 1/2))$. In particular, at $m = 0$ the amended formula
     has total mass $\frac{\sqrt{\pi}}{2\Gamma(1/2)} \int_0^\infty e^{-f(u)/2 - u} u^{-1}\,du = 1$,
     whereas the printed formula has total mass $\sqrt{e / \pi} < 1$, and no probability measure
     on $(0, 1)$ can satisfy the printed moment formula for all $m \ge 1$. Formalized with
     $\sqrt{\pi}$ in `SheppLloydAnalytic.tendsto_integral_largestComponentSize_div_pow` and
     `LargestComponentLimit.setIntegral_Ioo_pow_largestComponentLimitMeasure`; disproved in
     `ErrataSheppLloyd.erratum_L512_moment_ne_limit` and
     `ErrataSheppLloyd.erratum_L512_no_prob_measure_on_Ioo`.

6. **Section 3 Poissonized Series (`main.tex`, lines 532–535 and line 563) — $j = 1$ summand**:
   - *Compiled source*: Asserts that the $j \ge 2$ summand formula
     $j^m e^{x/2} \exp(-\sum_{k > j} x^k/k - \sum_{k=1}^j x^k/(2k))(1 - e^{-x^j/(2j)})$ in `\label{express}`
     also holds for $j = 1$, and writes $(-\log x)^m (1 - x)^{-1/2} \mathbb{E}[L(\Pi_x)^m 2^{-c_{-1}(\Pi_x)}] \le S_U(x)$
     on line 563.
   - *Discrepancy & repair*: Because $c_{-1}(\Pi_x) = \sum_{k \ge 2} c_k(\Pi_x)$ excludes $1$-cycles,
     $2^{-c_{-1}(\Pi_x)} = 1$ on $\{L(\Pi_x) = 1\}$, giving $(1 - x)(e^x - 1)$ at $j = 1$ rather
     than $(1 - x)(e^x - e^{x/2})$ (an additive difference of $(1 - x)(e^{x/2} - 1) > 0$). Thus the
     unadjusted upper bound $\le S_U(x)$ on line 563 fails as well (for example at $m = 1$, $x = e^{-4}$).
     The extra term $(-\log x)^m (1 - x)^{1/2} (e^{x/2} - 1)$ vanishes as $x \to 1^-$, so the limiting
     value $\gamma_m$ is unaffected. Formalized with the exact $j = 1$ contribution in
     `SheppLloydAnalytic.integral_largestCycleLength_pow_mul_geomPermMeasure_eq_express` and
     `sheppLloyd_squeeze_bounds`; disproved at general $x \in (0, 1)$, at $x = 1/2$, and at $x = e^{-4}$ in
     `ErrataSheppLloyd.erratum_L534_j_eq_one_false`,
     `ErrataSheppLloyd.erratum_L534_j_eq_one_false_at_half`, and
     `ErrataSheppLloyd.erratum_L563_false_at_exp_neg_four`.

7. **Section 3 Tauberian $t = 1$ Substitution (`main.tex`, lines 590–595) — sign in $e^{x/2}$ and alternating bound**:
   - *Compiled source*: Substitutes $t = 1$ into `\label{diff}` ($x e^{(t - 1/2)x}(1 - x)^{-1/2}$)
     and writes $e^{-x/2} x (1 - x)^{-1/2}$, yielding the alternating sum
     $\mathbb{E}[2^{-c_{-1}(\Pi_n)} c_1(\Pi_n)] = \sum_{k=1}^n \frac{(-1)^{k-1}}{2^{k-1}(k-1)!} 2^{-2(n-k)}\binom{2(n-k)}{n-k} \le 2^{-2(n-1)}\binom{2(n-1)}{n-1}$.
   - *Discrepancy & repair*: At $t = 1$, `\label{diff}` evaluates to $e^{+x/2} x (1 - x)^{-1/2}$
     (all positive coefficients). At $n = 2$ on `Equiv.Perm (Fin 2)`,
     $\mathbb{E}[2^{-c_{-1}(\Pi_2)} c_1(\Pi_2)] = 1$, whereas the printed alternating sum is $0$
     and the printed upper bound is $1/2 < 1$. The needed uniform bound
     $\inf_{n \ge 1} n^{3/2 - m}(\upsilon_{n,m} - \upsilon_{n-1,m}) > -\infty$ is proved directly
     via the $t = 1$ generating function $e^{x/2} x (1 - x)^{-1/2}$ in
     `PermutationTauberian.exists_bound_weightedLargestCycleMoment_diff`; disproved at $x = 1/2$ and
     $n = 2$ in `ErrataCounterexamples.erratum_L590_gf_ne_at_half` and
     `ErrataCounterexamples.erratum_L593_false_at_two`.

8. **Zero-exponent edge case in `\label{res1}` (`main.tex`, lines 258–263)**:
   - *Compiled source*: The $r \ge 3$ branch of `\label{res1}` (`main.tex`, line 261) writes limit $0$
     without excluding the empty-product case $r_1 = \dots = r_k = 0$.
   - *Discrepancy & repair*: When every exponent vanishes, $(\chi_i)_{(0)} = 1$ gives finite-$n$
     expectation $1$ for every $n$ and limit $1 \ne 0$. Formalized with the exact condition in
     `SmallComponentsLimit.tendsto_integral_prod_descPochhammer_componentCount` (and the $0$-limit
     under `∃ i ∈ Icc 1 k, 0 < m i` in `tendsto_integral_prod_descPochhammer_componentCount_of_three_le`);
     disproved for `r ≥ 3` and zero exponents in
     `ErrataCounterexamples.erratum_L261_zero_exponents_false`.

## Source & Attribution

- **Title**: *Component Spectrum of Large Sparse Uniformly Random Magical Squares*
- **Author(s)**: Souvik Ray
- **Copyright**: Copyright © 2024 Souvik Ray (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.10334 (`arXiv:2410.10334v1`); arXiv math.PR (2024, submitted 2024-10-14)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, algorithms,
and remarks in the compiled LaTeX source `main.tex`
(`arXiv:2410.10334v1`). All results are proved in Lean 4 (`v4.36.0`) **under standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external
axioms.

All paper-specific declarations live inside `namespace Papers.arxiv_2410_10334` (with sub-namespace
`Papers.arxiv_2410_10334.MagicSquare`) and are exported through the root umbrella module
[`Papers/arxiv_2410_10334.lean`](Papers/arxiv_2410_10334/). A reusable one-sided Hardy–Littlewood–Karamata
Tauberian theorem for power series with slowly varying / power-law asymptotics was promoted to
[`PaperLib/Analysis/Asymptotics/OneSidedTauberian.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Asymptotics/OneSidedTauberian.lean).

Several literal statement typos and algebraic slips in `arXiv:2410.10334v1` (most notably the
missing $r = 2$ hypothesis in the Section 2 Poissonized Proposition and CLT Theorem, and the
$\sqrt{e}$ vs. $\sqrt{\pi}$ prefactor in the Section 3 largest-component moment formula) are
repaired in the main theorems and accompanied by machine-checked counterexamples on canonical
carriers; see [Formalization Notes](#formalization-notes) for the complete list.

## Module Architecture

| Module | Role |
|:--- |:--- |
| [`MagicSquare.lean`](Papers/arxiv_2410_10334/MagicSquare.lean) | $r$-regular magical squares $\mathcal{M}(n, r)$ on `Matrix (Fin n) (Fin n) ℕ`, counts $H(n, r)$, $r = 1$ equivalence with `Equiv.Perm (Fin n)`, and `uniformMagicSquare n r`. |
| [`Components.lean`](Papers/arxiv_2410_10334/Components.lean) | Bipartite biadjacency multigraph `MagicSquare.toGraph`, combinatorial vs. graph-connected irreducible components, and `isIrreducible_iff_connected_toGraph`. |
| [`Spectrum.lean`](Papers/arxiv_2410_10334/Spectrum.lean) | Component counts $\chi_k(A)$, $f(n, r)$, $C(A)$, $S_n(A)$, $L(A)$, size-sum identity $\sum_{k=1}^n k \chi_k(A) = n$, $r = 1$ formulas, and `Fin 2` witnesses. |
| [`PermutationCycleIndex.lean`](Papers/arxiv_2410_10334/PermutationCycleIndex.lean) | Symmetric-group cycle counts $c_i(\pi)$, $c_{-1}(\pi)$, $L(\pi)$, cycle index series, and falling-factorial moments. |
| [`PoissonizedPermutation.lean`](Papers/arxiv_2410_10334/PoissonizedPermutation.lean) | Geometric-size Poissonized random permutation $\Pi_x$, independent Poisson cycle counts, and weak convergence. |
| [`PermutationPoissonLimit.lean`](Papers/arxiv_2410_10334/PermutationPoissonLimit.lean) | Logarithmic class and verification for uniform permutations (`\label{cycleindex3}` completion). |
| [`BipartiteConfig.lean`](Papers/arxiv_2410_10334/BipartiteConfig.lean) | Bipartite configuration model, fiber counts, and derangement-matrix expansion of $((r!)^{2n}/(nr)!) H(n, r)$. |
| [`MagicSquareGenerating.lean`](Papers/arxiv_2410_10334/MagicSquareGenerating.lean) | Marked-component bijection, bivariate cycle index series, $r = 2$ FPS, and falling-factorial moments. |
| [`MagicSquarePoissonized.lean`](Papers/arxiv_2410_10334/MagicSquarePoissonized.lean) | Analytic sum $\sum_{n \ge 0} H(n,2)x^n/(n!)^2 = \sqrt{e^x/(1-x)}$, Poissonized $r = 2$ component spectrum, conditional-Poisson law (`main.tex` L206), and logarithmic condition for $r = 2$ (`main.tex` L207). |
| [`MagicSquareDefectSum.lean`](Papers/arxiv_2410_10334/MagicSquareDefectSum.lean) | Isolated-`2` matching vs. defect-core decomposition of derangement matrices and bipartite component inequality. |
| [`MagicSquareMatching.lean`](Papers/arxiv_2410_10334/MagicSquareMatching.lean) | Pure-matching sum $O(1/n)$ asymptotic $\exp((r - 1)^2 / 2)$ for `matchingSum n r`. |
| [`MagicSquareDefectBounds.lean`](Papers/arxiv_2410_10334/MagicSquareDefectBounds.lean) | Defect-core $O(1/n)$ bound on `defectWeightSum n r` for $r \ge 2$. |
| [`MagicSquareAsymptotics.lean`](Papers/arxiv_2410_10334/MagicSquareAsymptotics.lean) | Asymptotic formula for $H(n, r)$, zero radius of convergence for $r \ge 3$, $r = 2$ Stirling scaling, and shift asymptotics (`main.tex` L256). |
| [`SmallComponentsLimit.lean`](Papers/arxiv_2410_10334/SmallComponentsLimit.lean) | Joint falling-factorial moment limits, component spectrum limits, smallest component limit for $r = 2$, and typical irreducibility for $r \ge 3$. |
| [`TotalComponentsCLT.lean`](Papers/arxiv_2410_10334/TotalComponentsCLT.lean) | Central Limit Theorem for total component count $C_n$ at $r = 2$ (`main.tex` L331–334). |
| [`EdgeColoring.lean`](Papers/arxiv_2410_10334/EdgeColoring.lean) | Kőnig $r$-edge-coloring, $2$-colored fiber count $2^{C(A) - \chi_1(A)}$, $f(n, 2) = \frac{1}{2}(n-1)!n!$, importance sampling, and expectation identity. |
| [`PermutationTauberian.lean`](Papers/arxiv_2410_10334/PermutationTauberian.lean) | Cycle-deletion coupling $\omega_n$, generating function `\label{diff}`, $\sqrt{n}\beta_n \to \sqrt{e/\pi}$, and uniform Tauberian difference bound on $\upsilon_{n,m}$. |
| [`SheppLloydIntegral.lean`](Papers/arxiv_2410_10334/SheppLloydIntegral.lean) | Exponential integral $E_1(y) = \int_y^\infty z^{-1} e^{-z}\,dz$, harmonic partial sums, implicit Shepp–Lloyd nodes $u_j(x)$, and squeeze integrals $S_L(x) \le S_M(x) \le S_U(x)$. |
| [`SheppLloydAnalytic.lean`](Papers/arxiv_2410_10334/SheppLloydAnalytic.lean) | Poissonized largest-cycle identities, Tauberian moment limit for $\upsilon_{n,m}$, and normalized moment convergence $\mathbb{E}[(L(\mathcal{A}_n)/n)^m]$. |
| [`LargestComponentLimit.lean`](Papers/arxiv_2410_10334/LargestComponentLimit.lean) | Limiting probability measure $\mathcal{L}$ on $(0, 1)$, repaired $\sqrt{\pi}$ moment identity, and weak convergence $L(\mathcal{A}_n)/n \xrightarrow{d} \mathcal{L}$ (`main.tex` L510–513). |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2410_10334/ErrataCounterexamples.lean) | Machine-checked counterexamples on canonical carriers for Section 2 (`L188`, `L261`, `L331–334`, `L369–376`) and permutation Tauberian (`L503`, `L590–595`) discrepancies in `## Formalization Notes`. |
| [`ErrataSheppLloyd.lean`](Papers/arxiv_2410_10334/ErrataSheppLloyd.lean) | Machine-checked counterexamples on canonical carriers for Section 3 Shepp–Lloyd discrepancies (`L512`, `L532–534`, `L563`) in `## Formalization Notes`. |

## Source-to-Lean Correspondence

| Source Reference (`main.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Section 1 (`L85–114`): $\mathcal{M}(n, r)$, irreducibility, $\chi_k$, $f(n, r)$, $C$, $S_n$, $L$ | `MagicSquare.IsMagicSquare`, `MagicSquare.IsIrreducible`, `MagicSquare.isIrreducible_iff_connected_toGraph`, `MagicSquare.componentCount`, `MagicSquare.irreducibleCount`, `MagicSquare.totalComponents`, `MagicSquare.smallestComponentSize`, `MagicSquare.largestComponentSize` |
| Section 2, Theorem `\label{cycleindex3}` (`L133–144`) | `iIndepFun_permCycleCount_geomPermMeasure`, `tendstoInDistribution_permCycleCount`, `tendstoInDistribution_permCycleCount_infinitePi` |
| Section 2, Definition `\label{log}` (`L149–155`) | `SatisfiesLogarithmicCondition`, `permCycleCount_satisfiesLogarithmicCondition` |
| Section 2, Eq. `\label{cycleindex}`–`\label{cycleindex2}` (`L124–130`) | `permCycleIndexSeries_eq_exp_subst`, `permCycleIndexSeries_eq_sum_counts` |
| Section 2, Eq. `\label{cycindexm}`, `\label{cycleindexm2}` (`L162–173`) | `MagicSquare.magicSquareCountWithSpectrum_mul_eq`, `MagicSquare.magicSquareCycleIndexSeries_eq_exp_subst`, `MagicSquare.magicSquareCycleIndexSeries_const_one` |
| Section 2, Eq. `\label{cycleindexm3}` (`L175–178`) | `MagicSquare.magicSquareCycleIndexSeries_two_eq`, `MagicSquare.hasSum_magicSquareCount_two_div_sq_factorial` |
| Section 2, Eq. `\label{asymp}` & corollaries (`L180–183`) | `MagicSquare.magicSquareCount_factorial_ratio_bound`, `MagicSquare.magicSquareCount_isEquivalent_stirling`, `MagicSquare.eventually_exp_lt_magicSquareCount_div_sq_factorial`, `MagicSquare.not_summable_magicSquareCount_div_sq_factorial_mul_pow`, `MagicSquare.tendsto_sqrt_mul_magicSquareCount_two_div_sq_factorial` |
| Section 2, Proposition (`L185–189`, repaired for $r = 2$) | `MagicSquare.hasLaw_componentCount_poissonizedMagicSquareMeasure`, `MagicSquare.iIndepFun_componentCount_poissonizedMagicSquareMeasure` |
| Section 2, Conditional-Poisson & Log Class (`L205–207`) | `MagicSquare.cond_infinitePi_poissonMeasure_eq_uniformMagicSquare`, `MagicSquare.magicSquareTwo_satisfiesLogarithmicCondition` |
| Section 2, Theorem `\label{ascomp}` (`L223–231`) | `MagicSquare.tendstoInDistribution_componentCount_fin_two`, `MagicSquare.tendstoInDistribution_componentCount_two`, `MagicSquare.tendstoInDistribution_componentCount_fin_of_three_le`, `MagicSquare.tendstoInDistribution_componentCount_of_three_le` |
| Section 2, Eq. `\label{frac}`, Shift & Eq. `\label{res1}` (`L253–263`) | `MagicSquare.integral_prod_descPochhammer_componentCount`, `MagicSquare.tendsto_magicSquareCount_div_shift`, `MagicSquare.tendsto_integral_prod_descPochhammer_componentCount` |
| Section 2, Corollary `\label{assmall2}` (`L270–277`) | `MagicSquare.smallestComponentLimitMeasure`, `MagicSquare.tendstoInDistribution_smallestComponentSize_two` |
| Section 2, Theorem `\label{rgeq3}`, Remark & $C_n \to 1$ (`L291–328`) | `MagicSquare.tendsto_probReal_smallestComponentSize_eq_n`, `MagicSquare.tendsto_probReal_isIrreducible`, `MagicSquare.tendsto_irreducibleCount_div_magicSquareCount`, `MagicSquare.tendsto_prob_totalComponents_eq_one`, `MagicSquare.tendstoInDistribution_totalComponents_of_three_le` |
| Section 2, CLT Theorem (`L331–334`, repaired for $r = 2$) | `MagicSquare.tendstoInDistribution_centeredScaledTotalComponents` |
| Section 3, Lemmas `\label{card}`, `\label{card2}` (`L398–427`) | `MagicSquare.card_coloredMagicSquare`, `MagicSquare.equivPermPair`, `MagicSquare.card_fiber_forgetColors`, `MagicSquare.irreducibleCount_two` |
| Section 3, Algorithm `\label{alg}` & Result `\label{resimport}` (`L439–456`) | `MagicSquare.coloredPushforwardMeasure`, `MagicSquare.isEstimator`, `MagicSquare.integral_uniformMagicSquare_eq_perm_weighted` |
| Section 3, Eq. `\label{diff}` & Tauberian Bound (`L478–505`) | `deleteLastPerm`, `hasSum_integral_permCycleCount_one_mul_pow`, `tendsto_sqrt_mul_magicSquareBeta`, `exists_bound_weightedLargestCycleMoment_diff` |
| Section 3, Largest-Component Limit Theorem (`L510–513`, repaired $\sqrt{\pi}$) | `largestComponentLimitMeasure`, `largestComponentLimitMeasure_Ioo_eq_one`, `setIntegral_Ioo_pow_largestComponentLimitMeasure`, `eq_largestComponentLimitMeasure_of_forall_integral_pow_eq`, `tendstoInDistribution_largestComponentSize_div` |
| Section 3, Eq. `\label{express}`–`\label{express3}` & Squeeze (`L520–596`) | `integral_largestCycleLength_pow_mul_geomPermMeasure_eq_express`, `_eq_express2`, `_eq_express3`, `sheppLloyd_squeeze_bounds`, `tendsto_weightedLargestCycleMoment_div_rpow`, `tendsto_integral_largestComponentSize_div_pow` |
| Section 3, Remark (`L600–602`) | `MagicSquare.equivPermTuple`, `MagicSquare.card_coloredMagicSquare`, `MagicSquare.forgetColors_surjective` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2410_10334'
lake exe axioms --module 'Papers.arxiv_2410_10334'
```
