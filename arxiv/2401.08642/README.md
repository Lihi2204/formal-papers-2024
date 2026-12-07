# Prediction Problem for Continuous-Time Processes with Periodically Correlated Increments Observed with Noise

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **arXiv:2401.08642v1**, *"Prediction problem for continuous time stochastic processes with periodically correlated increments observed with noise"*, by Maksym Luz and Mikhail Moklyachuk (`main.tex`).

## Scope

- **Coverage**: All compiled mathematical definitions, constructions, lemmas, theorems, and corollaries across Sections 1–5 and the Appendix of `arXiv:2401.08642v1` are formalized inside `namespace Papers.arxiv_2401_08642` across 22 modules under `Papers/arxiv-2401.08642/` and exported from `Papers/arxiv-2401.08642.lean`.
- **Statement Repairs & Counterexamples**: Several printed equations and technical statements in the preprint contain typographical or sign/exponent/transpose slips (including Theorem 3.1's `4n` vs. `4d` exponent, Theorem 4.1's algebraic factored MSE in Eq. (23), Lemma 5.4's objective, and missing transposes or rank-one equalities in Section 5 KKT conditions). Each discrepancy is repaired sharply and accompanied by explicit compiling counterexamples on concrete spaces (`HVec (Fin 2)`, `HVec (ℕ × ℤ)`, `WithLp 2 ...`) in [Formalization Notes](#formalization-notes).
- **Non-Vacuity**: Standing hypotheses are explicitly witnessed on non-degenerate processes and spectral density classes (including `boolPCProcess`, `maWitness`, `constWitness`, `mixedWitness`, `fr_witness_corollary_3_2`, `witness_optimality_and_mse`, `cex_admissible_and_optimal`, `witness_D0_D1Delta_saddlePoint_minimaxRobust`, and `witness_DEps_DVU_saddlePoint_minimaxRobust`).

## Source & Attribution

- **Title**: *Prediction problem for continuous time stochastic processes with periodically correlated increments observed with noise*
- **Author(s)**: Maksym Luz, Mikhail Moklyachuk
- **Copyright**: Copyright © 2023 Maksym Luz, Mikhail Moklyachuk (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.08642 (`arXiv:2401.08642v1`); arXiv math.ST (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

| Module | Sections / Content | Key Declarations |
| :--- | :--- | :--- |
| `Defs.lean` | Core Hilbert sequence space, operators, traces, Loewner order, increment weights | `HVec`, `HOp`, `gladyshevFreq`, `gladyshevSwap`, `nthIncrement`, `incWeight`, `incFactor`, `transposeOp`, `spectralPairing`, `HasFiniteTrace`, `opTrace`, `opInner`, `LoewnerLe` |
| `PeriodicallyCorrelated.lean` | Sec. 1 & 2A: Gladyshev basis, PC processes, $d$-th increment sequences, operator spectral densities | `gladyshevHilbertBasis`, `IsPeriodicallyCorrelated`, `HasOpSpectralDensity`, `HasPeriodicallyCorrelatedIncrements`, `HasOpIncrementSpectralDensity`, `boolPCProcess` |
| `WoldDecomposition.lean` | Sec. 2B: Wold decomposition (Thm. 2.1) and canonical moving average (Thm. 2.2) | `IsHilbertStationary`, `singularPart`, `regularPart`, `wold_decomposition_unique`, `isRegularSeq_iff_exists_innovation_movingAverage`, `isRegularSeq_fin_movingAverage` |
| `MovingAverageSpectral.lean` | Sec. 2B: Moving-average spectral factorizations, witnesses, Wold/multiplicity counterexamples | `spectralFactorization`, `incrementSpectralFactorization`, `spectralFactorization_fin`, `cex_wold_nonunique_without_subordination`, `cex_regular_traceClass_infinite_innovation_rank` |
| `FunctionalReduction.lean` | Sec. 3A: Functional reduction & Gladyshev Fourier series (Lemmas 3.1–3.2, Cor. 3.2–3.3) | `lemma_3_1_functional_reduction`, `corollary_3_2_finite_horizon_reduction`, `lemma_3_2_series_representation`, `corollary_3_3_finite_series_representation` |
| `HilbertProjection.lean` | Sec. 3B: Spectral projection & infinite-horizon prediction (Remark 3.1, Thm. 3.1) | `combinedDensity`, `predictionMSE`, `IsOrthogonalToPast`, `IsPastAdmissible`, `optimalSpectralChar`, `remark_3_1_stochastic_mse_eq_spectral`, `theorem_3_1_isOrthogonalToPast`, `theorem_3_1_pythagorean_optimality` |
| `ComponentProjection.lean` | Sec. 3B: Signal/noise separation (Cor. 3.1) & `4n` vs `4d` discrepancy | `corollary_3_1_optimalB`, `corollary_3_1_optimalA`, `printedTheorem31MSE`, `cex_theorem_3_1_printed_4n_ne_4d` |
| `FiniteHorizonProjection.lean` | Sec. 3C: Finite-horizon projection (Thm. 3.2) and concrete witness | `optimalSpectralCharN`, `theorem_3_2_optimality`, `theorem_3_2_mse_operator_eq`, `witness_optimality_and_mse` |
| `OperatorFactorization.lean` | Sec. 4A: Spectral factorizations & operator identities (Remarks 4.1–4.2, Lemmas 4.1–4.2) | `remark_density_adjoint`, `causalSeries`, `pBlockFactored`, `pInvBlockFactored`, `tBlockFactored`, `pInvAction_tAction_eq_thetaBarAction_zAction` |
| `SpectralFactorization.lean` | Sec. 4B: Factored coefficient operators, two-sided Parseval, residual series | `rTauCoeff`, `cTauGCoeff`, `factoredIntegralMse`, `repairedAlgebraicMse`, `predictionMSE_eq_factoredIntegralMse` |
| `FactoredSpectralMSE.lean` | Sec. 4B: Algebraic MSE identity, Theorem 4.1, and Eq. (23) discrepancy | `factoredIntegralMse_eq_repairedAlgebraicMse`, `theorem_4_1_factored_prediction`, `printedEq25Mse`, `cex_printedEq25Mse_ne_true_mse` |
| `MinimaxDefs.lean` | Sec. 5: Least favorable densities, saddle points, subdifferential optimization, Lemma 5.1 | `IsLeastFavorable`, `IsMinimaxRobust`, `IsSaddlePointOn`, `inSubdifferentialOn`, `lemma_5_1_saddlePoint_and_minimaxRobust`, `linearErrorF`, `linearErrorG` |
| `MinimaxClassesD0D1.lean` | Sec. 5.1: Admissible classes $\mathcal{D}_0^k \times \mathcal{D}_{1\delta}^k$ & KKT characterizations | `classD0_1`–`classD0_4`, `classD1Delta_1`–`classD1Delta_4`, `optimality_D0_1`–`optimality_D0_4`, `optimality_D1Delta_1`–`optimality_D1Delta_4` |
| `MinimaxClassesDEpsDVU.lean` | Sec. 5.2: Admissible classes $\mathcal{D}_\varepsilon^k \times \mathcal{D}_V^{Uk}$ & KKT characterizations | `classDEps_1`–`classDEps_4`, `classDVU_1`–`classDVU_4`, `optimality_DEps_1`–`optimality_DEps_4`, `optimality_DVU_1`–`optimality_DVU_4` |
| `MinimaxTheorem51.lean` | Sec. 5.1: Unfactored minimax characterizations for $\mathcal{D}_0^k \times \mathcal{D}_{1\delta}^k$ ($k=1\dots 4$) | `theorem_5_1_unfactored_D0_D1Delta_k1`–`theorem_5_1_unfactored_D0_D1Delta_k4` |
| `MinimaxTheorem54.lean` | Sec. 5.2: Unfactored minimax characterizations for $\mathcal{D}_\varepsilon^k \times \mathcal{D}_V^{Uk}$ ($k=1\dots 4$) | `theorem_5_4_unfactored_DEps_DVU_k1`–`theorem_5_4_unfactored_DEps_DVU_k4` |
| `MinimaxFactoredBridge.lean` | Sec. 5: Factored rank-one Loewner equivalences and Lemmas 5.2–5.4 | `factoredUF`, `factoredUG`, `lemma_5_2_factored_leastFavorable`, `lemma_5_3_factored_leastFavorable_knownF`, `lemma_5_4_factored_leastFavorable_knownG` |
| `MinimaxFactoredD0D1.lean` | Sec. 5.1: Factored minimax characterizations (joint & known-$g$) for $\mathcal{D}_0^k \times \mathcal{D}_{1\delta}^k$ | `theorem_5_2_factored_D0_D1Delta_k1`–`k4`, `theorem_5_3_factored_knownG_D0_k1`–`k4` |
| `MinimaxFactoredDEpsDVU.lean` | Sec. 5.2: Factored minimax characterizations (joint & known-$g$) for $\mathcal{D}_\varepsilon^k \times \mathcal{D}_V^{Uk}$ | `theorem_5_5_factored_DEps_DVU_k1`–`k4`, `theorem_5_6_factored_knownG_DEps_k1`–`k4` |
| `MinimaxWitnessD0D1.lean` | Non-vacuity witness on $\mathcal{D}_0^1 \times \mathcal{D}_{1\delta}^1$ (`Fin 2`) | `witness_D0_D1Delta_saddlePoint_minimaxRobust` |
| `MinimaxWitnessDEpsDVU.lean` | Non-vacuity witness on $\mathcal{D}_\varepsilon^1 \times \mathcal{D}_V^{U1}$ (`Fin 2`) | `witness_DEps_DVU_saddlePoint_minimaxRobust` |
| `MinimaxCounterexamples.lean` | Sec. 5: Counterexamples for KKT transpose omissions, $k=2$ scalar equality, and Lemma 5.4 | `cex_unfactored_k1_repaired_vs_omitted_transpose`, `cex_rankOne_ne_scalar_fin2`, `cex_factored_k4_repaired_vs_omitted_transpose`, `cex_lemma_5_4_printed_reverses_leastFavorable` |
| `../arxiv-2401.08642.lean` | Top-level paper entry module re-exporting all 22 submodules | Imports all `Papers.arxiv_2401_08642.*` leaves |

## Verification

- Verified on Lean `v4.36.0` via scoped `lake build`, `lake exe runLinter --no-build`, `lake exe module-system 'Papers.arxiv_2401_08642'`, and `lake exe axioms --module 'Papers.arxiv_2401_08642'`.

## Formalization Notes

This document records minor statement discrepancies, index omissions, and typographical slips identified while formalizing Maksym Luz and Mikhail Moklyachuk, *"Prediction problem for continuous time stochastic processes with periodically correlated increments observed with noise"* (`arXiv:2401.08642v1`, `main.tex`). All items below are repaired in the Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and paired with explicit counterexamples where a literal printed expression differs from the true mathematical identity or characterization.

### Summary of Discrepancies and Repairs

### 1. Structural Function Index Typo and Appendix Gladyshev Frequency Pairing
- **Location**: Definition 2.1 (`main.tex:283`) and Appendix (`main.tex:2235–2239`).
- **Printed statement**:
  - `main.tex:283` writes $D^{(d)}(t+T, s+T; \tau_1 T, v_2 T)$ instead of $\tau_2 T$.
  - `main.tex:2238–2239` lists solutions of $(-1)^k \lfloor k/2 \rfloor + (-1)^m \lfloor m/2 \rfloor = 0$ as $(1,1)$, $(2l+1, 2l)$, and $(2l, 2l+1)$ for $l = 2, 3, \dots$, omitting $l = 1$, i.e., $(3, 2)$ and $(2, 3)$ (and `main.tex:2257` subsequently writes $b^\tau_{kj} \zeta^{(d)}_{kj}$ instead of the conjugate swap $b^\tau_{kj} \zeta^{(d)}_{mj}$).
- **Repair**: `HasPeriodicallyCorrelatedIncrements` (`PeriodicallyCorrelated.lean`) uses $\tau_2 T$, and `gladyshevFreq_add_eq_zero_iff` / `gladyshevSwap` (`Defs.lean`) cover all $l \ge 1$ (including the conjugate pair $(2, 3)$ / 0-indexed `(1, 2)`).

### 2. Wold Decomposition Uniqueness Condition and Infinite Innovation Multiplicity
- **Location**: Theorem 2.1 (`main.tex:422–440`) and Theorem 2.2 (`main.tex:451–469`).
- **Discrepancy**:
  - Theorem 2.1 omits the explicit subspace subordination condition $\xi^{(d)}_{S,kj} \in S(\vec{\xi}^{(d)})$ and $\xi^{(d)}_{R,kj} \in R(\vec{\xi}^{(d)})$, asking only for orthogonality of the singular and regular components across $j \in \mathbb{Z}$. Without subordination, a stationary sequence can decompose into non-canonical orthogonal singular and regular parts (`X = S + R` with `X` itself regular and `S ≠ 0`).
  - Theorem 2.2 restricts the innovation family in its moving-average representation to finite rank $m = 1, \dots, M$ (and `main.tex:464` prints $\sum_{m=0}^M$), even though trace-class infinite-dimensional regular sequences ($\sum_{k=1}^\infty \|\xi^{(d)}_{k,0}\|^2 < \infty$) can require countably infinite innovation rank.
- **Counterexamples & Repairs** (`WoldDecomposition.lean`, `MovingAverageSpectral.lean`):
  - `Papers.arxiv_2401_08642.cex_wold_nonunique_without_subordination` exhibits orthogonal stationary `S` (singular, `S 0 0 ≠ 0`) and `R` (regular) whose sum `X = S + R` is regular (`singularPart X 0 0 = 0 ≠ S 0 0`), while `wold_decomposition_unique` proves uniqueness under subspace subordination.
  - `Papers.arxiv_2401_08642.cex_regular_traceClass_infinite_innovation_rank` constructs a regular trace-class stationary sequence on `HVec (ℕ × ℤ)` admitting no finite-rank innovation family `Fin M → ℤ → HVec (ℕ × ℤ)`. The general characterization `isRegularSeq_iff_exists_innovation_movingAverage` uses an arbitrary innovation index type `ι : Type*`, alongside `isRegularSeq_fin_movingAverage` for the finite-multiplicity specialization.

### 3. Theorem 3.1 Printed Exponent `4n` vs. True `4d`
- **Location**: Theorem 3.1 (`main.tex:799`, second MSE integral).
- **Printed statement**: The prefactor of the second MSE integral at `main.tex:799` prints $\frac{\lambda^{4n}}{|1-e^{i\lambda\tau}|^{4n}}$ instead of $\frac{\lambda^{4d}}{|1-e^{i\lambda\tau}|^{4d}}$ (compare Appendix `main.tex:2405`, which has $4d$).
- **Counterexample & Repair** (`ComponentProjection.lean`, `HilbertProjection.lean`):
  - `Papers.arxiv_2401_08642.cex_theorem_3_1_printed_4n_ne_4d` demonstrates on `HVec (Fin 2)` with `n = 2`, `d = 1`, `τ = 1` that `printedTheorem31MSE` disagrees strictly with `predictionMSE`.
  - `theorem_3_1_mse_integral_eq` proves the true $4d$ integral representation.

### 4. Theorem 4.1 / Eq. (23) Algebraic Factored MSE Formula (and Inheritance in Lemmas 5.2–5.3)
- **Location**: Theorem 4.1 (`main.tex:1156–1171`, Eq. (23)), inherited by Lemma 5.2 (`main.tex:1254–1274`) and Lemma 5.3 (`main.tex:1276–1294`).
- **Printed statement**: Printed Eq. (23) uses $\mathbf{a}^\tau$ inside $\|\Phi^\top \mathbf{a}^\tau\|^2$ (instead of $\mathbf{a}$), omits the shift on $\mathbf{C}_{\tau,g}$, and alters signs/terms in the cross inner products.
- **Counterexample & Repairs** (`FactoredSpectralMSE.lean`, `MinimaxFactoredBridge.lean`):
  - `Papers.arxiv_2401_08642.cex_printedEq25Mse_ne_true_mse` evaluates both quantities on a concrete `HVec (Fin 2)` model satisfying all Theorem 4.1 hypotheses, obtaining `printedEq25Mse = 26` against true `predictionMSE = 24`.
  - `repairedAlgebraicMse`, `factoredIntegralMse_eq_repairedAlgebraicMse`, and `theorem_4_1_factored_prediction` establish the exact Parseval-verified algebraic MSE identity.
  - Lemmas 5.2 and 5.3 (`lemma_5_2_factored_leastFavorable` and `lemma_5_3_factored_leastFavorable_knownF` in `MinimaxFactoredBridge.lean`) explicitly inherit `repairedAlgebraicMse` in place of the flawed printed algebraic MSE expression.

### 5. Lemma 5.4 Constrained Optimization Objective for Known Noise Density `g`
- **Location**: Lemma 5.4 (`main.tex:1303–1308`).
- **Discrepancy**: The printed constrained optimization objective in Lemma 5.4 drops the norm term $\|c_{\tau,g}\|_1^2$ (`‖cTauGCoeff ...‖²`) and alters signs in the inner-product objective, reversing the least-favorability ordering between admissible spectral densities.
- **Counterexamples & Repair** (`MinimaxFactoredBridge.lean`, `MinimaxCounterexamples.lean`):
  - `Papers.arxiv_2401_08642.cex_repairedKnownGMse_ne_printedSimpleMinimax3` shows `23 ≠ 24` on an explicit `HVec (Fin 2)` model.
  - `Papers.arxiv_2401_08642.cex_lemma_5_4_printed_reverses_leastFavorable` constructs a two-element factored density class `{l54F 7, l54F 8}` where the true MSE selects `l54F 8` as uniquely least favorable (`-10019 / 49 < -689 / 4`), whereas `printedSimpleMinimax3` reverses the ordering (`467 / 8 < 3391 / 49`) and selects `l54F 7`.
  - `lemma_5_4_factored_leastFavorable_knownG` establishes the sharp characterization using `repairedKnownGMse`.

### 6. Unfactored Section 5 KKT Equations Missing Transpose on `p⁰`
- **Location**: Section 5.1 unfactored KKT equations (`main.tex:1478–1622`) and Section 5.2 unfactored KKT equations (`main.tex:1872–2017`).
- **Discrepancy**: Because the residual operator factor acts via $(p^0(\lambda))^\top$ in the transpose-paired vector representation, the sandwich factors surrounding the Lagrange multiplier matrix in the KKT conditions are $(p^0(\lambda))^\top (\cdots) (p^0(\lambda))^\top$ rather than $p^0(\lambda) (\cdots) p^0(\lambda)$ when $p^0(\lambda)$ is Hermitian with nonzero imaginary off-diagonal entries ($p^0 = (p^0)^* \neq (p^0)^\top$).
- **Counterexamples & Repairs** (`MinimaxClassesD0D1.lean`, `MinimaxClassesDEpsDVU.lean`, `MinimaxCounterexamples.lean`):
  - `Papers.arxiv_2401_08642.cex_unfactored_k1_repaired_vs_omitted_transpose` and `Papers.arxiv_2401_08642.cex_unfactored_k4_repaired_vs_omitted_transpose` witness on `HVec (Fin 2)` with `cexUnfP0 = [[3, i], [-i, 3]]` that the repaired equations hold while the untransposed equations fail.

### 7. Section 5 KKT Conditions (`k = 1, 2, 3, 4`): Loewner Inequalities/Bounds, Complementary Slackness, and Inactive-Multiplier Disjunctions
- **Location**: Section 5.1 and 5.2 KKT equations (`main.tex:1478–1764`, `main.tex:1872–2160`), especially the second-class (`k = 2`) equations (`main.tex:1520–1538`, `1678–1694`, `1911–1932`, `2075–2093`) and the `k = 1, 3, 4` KKT conditions across Theorems 5.1–5.6.
- **Discrepancy**:
  - For `k = 2`, the printed equations equate a rank-at-most-1 outer product ($\mathbf{C}^{f0}_\tau (\mathbf{C}^{f0}_\tau)^*$ or $\mathbf{r}^0_{\tau,f} (\mathbf{r}^0_{\tau,f})^*$) to a scalar multiple of a full-rank positive operator ($\alpha_f^2 (p^0)^2$ or $\alpha_f^2 \Theta_\tau^\top \overline{\Theta_\tau}$), which is impossible whenever $\dim H \ge 2$ and the multiplier is nonzero.
  - Across all four classes (`k = 1, 2, 3, 4`) in Section 5 (Theorems 5.1–5.6), the formalization replaces impossible rank-one equalities with Loewner inequalities (`LoewnerLe (rankOne ...) ...`) or entrywise norm bounds (`‖opEntry (rankOne ...) i j‖ ≤ β i j`) together with complementary slackness, and replaces active-only boundary/multiplier equalities with inactive-constraint disjunctions (such as `β = 0 ∨ ... = δ` for $\mathcal{D}_{1\delta}^k$ and slackness disjunctions `Γ = 0` / `γ = 0` when inequality constraints in $\mathcal{D}_\varepsilon^k$ or $\mathcal{D}_V^{Uk}$ are inactive).
- **Counterexamples & Repairs** (`MinimaxClassesD0D1.lean`, `MinimaxClassesDEpsDVU.lean`, `MinimaxFactoredBridge.lean`, `MinimaxCounterexamples.lean`):
  - `Papers.arxiv_2401_08642.cex_rankOne_ne_scalar_fin2`, `Papers.arxiv_2401_08642.cex_rankOne_ne_conj_scalar_fin2`, and `Papers.arxiv_2401_08642.cex_d0_2_optimal_and_rankOne_ne_printed_rhs` construct an optimal density in $\mathcal{D}_0^2$ where the repaired Loewner inequality + complementary slackness holds and the printed rank-one equality fails.

### 8. Factored Fourth-Class (`k = 4`) KKT Equations Missing Transpose on `B₁, B₂` and Upper-Limit Typo `T`
- **Location**: Section 5.1 and 5.2 factored fourth-class (`k = 4`) KKT equations (`main.tex:1741–1764`, `main.tex:2136–2160`), and matrix upper index `T` instead of `\infty` at `main.tex:1664, 1715, 1726`.
- **Discrepancy**: Unlike the unfactored `k = 4` equations (which write $B_1^\top, B_2^\top$), the factored fourth-class equations omit `(·)^⊤` on $B_1$ and $B_2$, writing $\Theta_\tau^\top B_i \overline{\Theta_\tau}$ rather than $\Theta_\tau^\top B_i^\top \overline{\Theta_\tau}$.
- **Counterexample & Repair** (`MinimaxFactoredD0D1.lean`, `MinimaxFactoredDEpsDVU.lean`, `MinimaxCounterexamples.lean`):
  - `Papers.arxiv_2401_08642.cex_factored_k4_repaired_vs_omitted_transpose` constructs a positive Hermitian weight `cexFactB = [[2, i], [-i, 2]]` on `HVec (Fin 2)` where the repaired condition with `transposeOp cexFactB` holds and the untransposed form fails `LoewnerLe`.
