# Average Sizes of Mixed Character Sums (`arXiv:2411.14181`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Victor Y. Wang and Max Wenqiang Xu, *Average sizes of mixed character
sums* (`arXiv:2411.14181`, DOI `10.1017/prm.2026.10123`,
`main.tex`).

## Source & Attribution

- **Title**: *Average sizes of mixed character sums*
- **Author(s)**: Victor Y. Wang, Max Wenqiang Xu
- **Copyright**: Copyright © 2026 Victor Y. Wang, Max Wenqiang Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.14181 (`arXiv:2411.14181v3`); DOI: https://doi.org/10.1017/prm.2026.10123; Cambridge University Press Mathematics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: All compiled definitions, estimates, lemmas, propositions, theorems, and the
  Section 1 Remark in `main.tex` are formalized inside
  `namespace Papers.arxiv_2411_14181`, together with a joint intended-domain non-vacuity
  witness (`exists_charAvg_norm_weightedMixedCharSum_bounds_sqrt_two_smoothUnitBump` at
  $\theta = \sqrt{2}$ and `smoothUnitBump`). Three minor discrepancies in the source
  (`main.tex:228`, `main.tex:293`, and `main.tex:511`) are refuted by compiling counterexamples
  under standard Lean axioms and replaced by their intended sharp repairs; see [Formalization Notes](#formalization-notes).
- **Notes on Section 1 remarks and questions**:
  - In the Section 1 Remark (`main.tex:235`), the necessity argument for $x \le r$ takes a step
    $c \ge 2$ with infinitely many prime pairs $(p, p + c)$ as an explicit hypothesis; the formal
    statement `remark_exists_infinitely_many_primes_unweighted_mul_le` preserves these exact
    hypotheses `(hc : 2 ≤ c) (hinf : ∀ N, ∃ p ≥ N, p.Prime ∧ (p + c).Prime)` unconditionally.
  - Question 1.2 (`main.tex:249-262`) is an open-ended distributional problem
    asking for the parameter ranges in which $x^{-1/2} \sum_{1 \le n \le x} \chi(n) e(\sqrt{2}n)
    \xrightarrow{d} \mathcal{CN}(0, 1)$, for which the authors already note a negative answer at
    $x = r$ due to Bober, Klurman, and Shala (`arXiv:2510.06161`).

## Module Structure

All files live under `Papers/arxiv_2411_14181/` and are re-exported by
`Papers/arxiv_2411_14181.lean`:

| Module | Source section / references | Key declarations |
| :--- | :--- | :--- |
| `Defs.lean` | §1 ((1.4), (1.6), (1.9)) | `mixedCharSum`, `weightedMixedCharSum`, `charAvg`, `charAvg_norm_weightedMixedCharSum_sq`, `exists_charAvg_norm_weightedMixedCharSum_sq_bounds`, `charAvg_sq_pow_three_le_mul_pow_four`, `charAvg_norm_mixedCharSum_pow_four_of_le_sqrt`, `exists_weightedMixedCharSum_pow_four_partial_summation`, `smoothUnitBump`, `irrational_and_exists_exp_le_distInt_sqrt_two` |
| `ShortSum.lean` | §2 (Lemma 2.2, (2.3), (2.4)) | `diophantineSpacingSet`, `zero_mem_diophantineSpacingSet`, `exists_spacing_diophantineSpacingSet`, `sum_offDiagMulQuads_eq_sum_params`, `sum_coprime_stdExp_eq_moebius` |
| `ShortSumBound.lean` | §2 (Proposition 2.1, (2.1), (1.7)) | `short_offDiag_sum_bound`, `tendsto_inv_sq_mul_short_offDiag_sum`, `prop_short_sum_literal_counterexample`, `exists_charAvg_norm_mixedCharSum_pow_four_le_of_le_sqrt` |
| `PoissonDual.lean` | §3 ((3.1), (3.2), Lemma 3.1, (3.3)) | `approxNum`, `approxRem`, `modTwistFourier`, `archTwistFourier`, `exists_norm_archTwistFourier_le`, `exists_norm_archTwistFourier_rpow_le`, `weightedMixedCharSum_eq_tsum_fourier`, `modTwistFourier_eq_of_not_dvd`, `exists_norm_tsum_congr_neg_approxNum_le`, `exists_norm_tsum_congr_neg_approxNum_rpow_le`, `exists_norm_tsum_congr_neg_approxNum_rpow_div_sub_one_le`, `eqn_m_eq_k_literal_counterexample` |
| `DyadicShells.lean` | §3 ((3.4), (3.5)) | `dyadicFreqScale`, `dyadicFreqSet`, `dualQuadCongCount`, `norm_weightedMixedCharSum_pow_four_le_dyadic`, `charAvg_dyadicShell_pow_four_le`, `exists_charAvg_norm_weightedMixedCharSum_pow_four_le_dyadic` |
| `PointCounting.lean` | §4 ((4.2), Lemma 4.1, (4.3), Lemma 4.2, Lemma 4.3, Lemma 4.5) | `pointCountSP`, `congrMulCount`, `exists_hyperbola_congr_card_le`, `exists_pointCountSP_le_congrMulCount`, `congrMulCount_le_divisor_mul`, `pigeonhole_diophantine_bound`, `exists_congr_line_card_le_of_exp_rpow`, `exists_tsum_dyadicGNumerics_le` |
| `CleanCountingPrep.lean` | §3–4 (Lemma 3.2, §4 reduction) | `quadParamMap`, `quadParamMap_mapsTo`, `quadParamMap_injOn`, `dualQuadCongCount_le_sum_pointCountSP`, `exists_sum_pointCountSP_zero_le`, `exists_sum_dvd_r_le` |
| `CleanCounting.lean` | §4 (Theorem 4.4) | `exists_sum_pointCountSP_le`, `exists_dualQuadCongCount_le` |
| `MainTheorem.lean` | §1, §4 ((1.8), Theorem 1.1, (1.5), §1 Remark) | `exists_charAvg_norm_weightedMixedCharSum_pow_four_le_of_sqrt_le`, `exists_charAvg_norm_weightedMixedCharSum_pow_four_le`, `exists_charAvg_norm_weightedMixedCharSum_bounds`, `exists_charAvg_norm_weightedMixedCharSum_bounds_sqrt_two_smoothUnitBump`, `charAvg_norm_mixedCharSum_mul_nat`, `charAvg_norm_mixedCharSum_mul_nat_le`, `remark_periodicity_literal_counterexample`, `remark_exists_infinitely_many_primes_unweighted_mul_le` |

## Formalization Notes

This section records minor statement discrepancies identified while formalizing Victor Y. Wang and
Max Wenqiang Xu, *Average sizes of mixed character sums* (`arXiv:2411.14181`, DOI
`10.1017/prm.2026.10123`, `main.tex`). All counterexamples and
repairs below are proved in Lean 4 strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

### 1. Off-diagonal quadruple condition in Proposition 2.1 (`main.tex:293`)

- **Source location**: `main.tex:290-295` (Proposition 2.1, display (2.1) in `arXiv:2411.14181`).
- **Printed statement**: The summation range in (2.1) is printed as
  $$1 \le m_1, m_2, n_1, n_2 \le x, \quad m_1 m_2 = n_1 n_2, \quad \{m_1, n_1\} \neq \{m_2, n_2\}.$$
- **Discrepancy**: With the unordered-pair condition $\{m_1, n_1\} \neq \{m_2, n_2\}$, the genuine
  diagonal quadruples $(m_1, m_2, m_1, m_2)$ with $m_1 \neq m_2$ satisfy $m_1 m_2 = m_1 m_2$ and
  $\{m_1, m_1\} = \{m_1\} \neq \{m_2\} = \{m_2, m_2\}$, and each contributes $e(0) = 1$. Hence the
  printed sum includes $\lfloor x \rfloor (\lfloor x \rfloor - 1)$ unit terms that are not $o(x^2)$
  as $x \to \infty$ (the normalized absolute value stays above $1/2 - o(1)$ for large $x$).
- **Counterexample**: `Papers.arxiv_2411_14181.prop_short_sum_literal_counterexample` in
  `Papers/arxiv_2411_14181/ShortSumBound.lean` refutes the literal statement at
  $\theta = \sqrt{2}$, verifying that $\sqrt{2}$ is irrational and satisfies the Diophantine
  condition (1.4) while the literal normalized sum fails to converge to $0$.
- **Sharp repair**: Replacing $\{m_1, n_1\} \neq \{m_2, n_2\}$ with $\{m_1, m_2\} \neq \{n_1, n_2\}$
  matches the paper's parametrization $m_1 = ga$, $m_2 = hb$, $n_1 = gb$, $n_2 = ha$ with
  $a \neq b$ and $g \neq h$ in (2.3) (`main.tex:314-320`). Both the quantitative bound
  `Papers.arxiv_2411_14181.short_offDiag_sum_bound` and the $o(x^2)$ convergence statement
  `Papers.arxiv_2411_14181.tendsto_inv_sq_mul_short_offDiag_sum` hold under this repaired
  condition and establish all downstream short-range fourth-moment and Theorem 1.1 estimates.

### 2. Periodicity numerator for $x \equiv 0 \pmod{r}$ in Section 1 Remark (`main.tex:228`)

- **Source location**: `main.tex:225-232` (Section 1 Remark in
  `arXiv:2411.14181`).
- **Printed statement**: For $x \equiv 0 \pmod{r}$, the unnumbered display writes
  $$\mathbb{E}_\chi \left|\sum_{1 \le n \le x} \chi(n) e(n\theta)\right| = \frac{|1 - e((x - r)\theta)|}{|1 - e(r\theta)|} \mathbb{E}_\chi \left|\sum_{1 \le n \le r} \chi(n) e(n\theta)\right|.$$
- **Discrepancy**: Writing $x = m r$ ($m \in \mathbb{N}$), periodicity $\chi(qr + j) = \chi(j)$
  and $e((qr + j)\theta) = e(r\theta)^q e(j\theta)$ factorizes the sum as
  $\sum_{q=0}^{m-1} e(r\theta)^q \sum_{1 \le j \le r} \chi(j) e(j\theta) = \frac{1 - e(m r \theta)}{1 - e(r\theta)} \sum_{1 \le j \le r} \chi(j) e(j\theta)$,
  so the true numerator is $|1 - e(x\theta)|$, not $|1 - e((x - r)\theta)|$ (for $x = 2r$,
  $|1 - e((x - r)\theta)| / |1 - e(r\theta)| = 1$ whereas $|1 - e(2r\theta)| / |1 - e(r\theta)| =
  |1 + e(r\theta)| \neq 1$ unless $e(3r\theta) = 1$, which is impossible for irrational $\theta$).
- **Counterexample**: `Papers.arxiv_2411_14181.remark_periodicity_literal_counterexample` in
  `Papers/arxiv_2411_14181/MainTheorem.lean` refutes the literal identity at $\theta = \sqrt{2}$
  (verifying irrationality and (1.4)), prime $r = 3$, and $m = 2$ ($x = 6$).
- **Sharp repair**: `Papers.arxiv_2411_14181.charAvg_norm_mixedCharSum_mul_nat` establishes the
  exact identity with numerator $|1 - e(mr\theta)|$, and
  `Papers.arxiv_2411_14181.charAvg_norm_mixedCharSum_mul_nat_le` deduces the intended bound
  $\frac{2}{|1 - e(r\theta)|}\sqrt{r}$, preserving the full remainder of the Section 1 Remark.

### 3. Congruent residue-class coefficient in (3.3) (`main.tex:511`)

- **Source location**: `main.tex:509-514` ((3.3) in
  `arXiv:2411.14181`, inside Section 3's standing regime $\sqrt{r} \le x \le r$ from
  `main.tex:402`).
- **Printed statement**: Provided $A > 1$, the display writes
  $$\sum_{m \equiv -k \bmod r} \hat{f}_{r,\chi}\!\left(\frac{m}{r}\right) \hat{f}_\infty\!\left(\frac{m}{r}\right) = \frac{\mathbf{1}_{\chi = \chi_0}}{r - 1} \sum_{m \equiv -k \bmod r} \hat{f}_\infty\!\left(\frac{m}{r}\right) \ll \frac{x^{1 - A}}{r - 1}.$$
- **Discrepancy**: For the principal character $\chi = 1$ modulo a prime $r$, direct evaluation of
  the discrete Fourier sum gives $\hat{f}_{r,1}(m/r) = \frac{1}{r} \sum_{t \in (\mathbb{Z}/r\mathbb{Z})^\times} 1 = \frac{r - 1}{r}$,
  not $\frac{1}{r - 1}$. Using Poisson summation on $w = \mathrm{smoothUnitBump}$, $x = 2$, and
  $\theta = \sqrt{2} - 1 \in (0, 1)$, only $n = 1$ contributes to $\sum_{n \in \mathbb{Z}} w(n/2) e(n\theta) = e(\theta) \neq 0$,
  so $\sum_{m \equiv -k \bmod r} \hat{f}_\infty(m/r) = e(\theta)$. At $r = 3$, $x = 2$ (which
  satisfies Section 3's standing assumption $\sqrt{3} \le 2 \le 3$), the middle equality fails:
  $\frac{2}{3} e(\theta) \neq \frac{1}{2} e(\theta)$. (On the other hand, the right-hand bound
  $\ll \frac{x^{1 - A}}{r - 1}$ for $A > 1$ remains true under the standing Section 3 condition
  $\sqrt{r} \le x$, because applying Lemma 3.1 at exponent $A + 2$ gives
  $O(x^{1 - A - 2}) = O(x^{1 - A}/x^2) \le O(x^{1 - A}/(r - 1))$, and `main.tex:940` uses
  $(x^{1 - A})^4$.)
- **Counterexample**: `Papers.arxiv_2411_14181.eqn_m_eq_k_literal_counterexample` in
  `Papers/arxiv_2411_14181/PoissonDual.lean` refutes the printed $\frac{1}{r - 1}$ equality at
  $\chi = 1$, $r = 3$, and $x = 2$ under all standing Section 3 assumptions ($w = \mathrm{smoothUnitBump}$
  smooth on $[0, 1]$ with $\int_0^1 w^2 > 0$, irrational $\theta = \sqrt{2} - 1 \in (0, 1)$
  satisfying (1.4), prime $r$, and $\sqrt{r} \le x \le r$).
- **Sharp repair**: `Papers.arxiv_2411_14181.modTwistFourier_one_eq_of_dvd` establishes the
  exact principal-character value $\hat{f}_{r,1}(m/r) = (r - 1)/r$ for $m \equiv -k \pmod{r}$,
  `Papers.arxiv_2411_14181.exists_norm_tsum_congr_neg_approxNum_rpow_div_sub_one_le` verifies the
  printed $O(x^{1 - A} / (r - 1))$ bound for $\sqrt{r} \le x$ ($A > 1$), and
  `Papers.arxiv_2411_14181.exists_norm_tsum_congr_neg_approxNum_le` together with
  `Papers.arxiv_2411_14181.exists_norm_tsum_congr_neg_approxNum_rpow_le` prove the bound
  $\le C_k x^{1 - A}$ used in `main.tex:940` for all $x \ge 1$.
