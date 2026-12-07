# A Short Memory Condition for Infinitely Divisible Random Fields

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *A short memory condition for infinitely divisible random fields* (`arXiv:2407.09205v2`) by Vitalii Makogin and Evgeny Spodarev.

## Formalization Notes

Source: Vitalii Makogin and Evgeny Spodarev, *A short memory condition for infinitely divisible random fields*, `arXiv:2407.09205v2` (`main.tex`).

### 1. Complex conjugation in the `x - y` branch of Lemma 1 (Section 4)

- **Source statement** (Section 4, Lemma 1, second bullet):
  $$\left|\psi(x) + \psi(y) - \psi(x \pm y)\right| \le 2\sqrt{\mathrm{Re}\{\psi(x)\}}\sqrt{\mathrm{Re}\{\psi(y)\}}$$
  for any continuous negative definite function $\psi : \mathbb{R}^d \to \mathbb{C}$ and $x, y \in \mathbb{R}^d$.
- **Statement note**: While the $x + y$ branch $|\psi(x) + \psi(y) - \psi(x + y)| \le 2\sqrt{\mathrm{Re}\,\psi(x)}\sqrt{\mathrm{Re}\,\psi(y)}$ holds as written, substituting $-y$ for $y$ uses Hermitian symmetry $\psi(-y) = \overline{\psi(y)}$ rather than $\psi(-y) = \psi(y)$, giving $\overline{\psi(y)}$ in the $x - y$ branch (matching R. L. Schilling, R. Song, and Z. Vondraček, *Bernstein Functions*, 2nd ed., De Gruyter, 2012):
  $$\left|\psi(x) + \overline{\psi(y)} - \psi(x - y)\right| \le 2\sqrt{\mathrm{Re}\{\psi(x)\}}\sqrt{\mathrm{Re}\{\psi(y)\}}.$$
  Note that only the $x + y$ branch is invoked downstream in the proof of Lemma 3 (Section 4), so no subsequent result in `arXiv:2407.09205v2` is affected.
- **Counterexample & amended statement in Lean**:
  - Counterexample on `EuclideanSpace ℝ (Fin 1)` with $\psi(x) = -\mathrm{i} x_0$, $x = 0$, $y = e_0$: `Papers.arxiv_2407_09205.lemma1_schilling_sub_counterexample` (`Papers/arxiv_2407_09205/LevyExponent.lean`).
  - Amended statement: `Papers.arxiv_2407_09205.lemma1_schilling` (`Papers/arxiv_2407_09205/LevyExponent.lean`).

### 2. Second summand in the real-part branch of Lemma 1 (Section 4)

- **Source statement** (Section 4, Lemma 1, third bullet):
  $$\left|\mathrm{Re}\{\psi(x)\} + \mathrm{Re}\{\psi(x)\} - \mathrm{Re}\{\psi(x \pm y)\}\right| \le 2\sqrt{\mathrm{Re}\{\psi(x)\}}\sqrt{\mathrm{Re}\{\psi(y)\}}.$$
- **Statement note**: The second summand $\mathrm{Re}\{\psi(x)\}$ on the left-hand side is a typographical repetition for $\mathrm{Re}\{\psi(y)\}$, as confirmed immediately in the proof of Lemma 2 (Section 4), which writes $\mathrm{Re}\{\psi(x)\} + \mathrm{Re}\{\psi(y)\} - \mathrm{Re}\{\psi(x + y)\}$.
- **Counterexample & amended statement in Lean**:
  - Counterexample on `EuclideanSpace ℝ (Fin 1)` with $\psi(x) = \|x\|^2$, $x = e_0$, $y = 0$: `Papers.arxiv_2407_09205.lemma1_schilling_re_typo_counterexample` (`Papers/arxiv_2407_09205/LevyExponent.lean`).
  - Amended statement: `Papers.arxiv_2407_09205.lemma1_schilling` (`Papers/arxiv_2407_09205/LevyExponent.lean`).

### 3. Integrability guard for the real-valued Bochner integral in Lemma 4 (Section 4)

- **Source statement** (Section 4, Lemma 4): For $\tilde{\rho} < 1$ with $|A_{\tilde{\rho}}| > 0$ and any $t \in A_{\tilde{\rho}}$,
  $$\int_\mathbb{R}\int_\mathbb{R} \left|\mathbf{Cov}(\mathbbm{1}\{X(t)>u\},\mathbbm{1}\{X(0)>v\})\right|\mu(du)\mu(dv) \le \frac{2}{\pi^2}\left(\int_{\mathbb{R}_+}\frac{\sigma_f(s)}{s}e^{-(1-\tilde{\rho})\sigma_f^2(s)}\,ds\right)^2 \tilde{\rho}_t.$$
- **Statement note**: In `[0, ∞]` measure theory, this bound holds unconditionally without assuming finiteness of the $\mathbb{R}_+$ integral, whereas Mathlib's real-valued Bochner integral `∫` evaluates to `0` on non-integrable functions. The package formalizes both:
  - Unconditional extended-real (`ℝ≥0∞`) statement (no integrability hypothesis): `Papers.arxiv_2407_09205.lintegral_levelSetCovThresholdAvg_le` (`Papers/arxiv_2407_09205/MainTheorem.lean`).
  - Real-valued Bochner-integral specialization (used in Theorem 1, which already assumes finiteness of the $\mathbb{R}_+$ integral): `Papers.arxiv_2407_09205.levelSetCovThresholdAvg_le` (`Papers/arxiv_2407_09205/MainTheorem.lean`), carrying the explicit `Integrable` hypothesis `hint`.

## Source & Attribution

- **Title**: *A short memory condition for infinitely divisible random fields*
- **Author(s)**: Vitaly Makogin, Evgeny Spodarev
- **Copyright**: Copyright © 2024 Vitaly Makogin, Evgeny Spodarev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.09205 (`arXiv:2407.09205v2`); arXiv math.PR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, lemma, theorem, and example in `main.tex` (`arXiv:2407.09205v2`) is formalized inside `namespace Papers.arxiv_2407_09205` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero additional megatheorem axioms or unproved hypotheses.

Reusable paper-independent foundations developed alongside this formalization live in:
- `PaperLib.Analysis.PositiveDefinite.NegativeDefinite`: complex-valued negative definite functions on additive commutative groups, Schoenberg's exponential characterization, continuity from the origin, and Schilling's Cauchy–Schwarz inequalities.
- `PaperLib.Probability.Moments.QuadrantCovariance`: exact bivariate Fourier representations and $L^1$-Fourier upper bounds for level-set indicator covariances $\mathrm{cov}(\mathbf{1}_{\{X > u\}}, \mathbf{1}_{\{Y > v\}})$ without atomless marginal assumptions.
- `PaperLib.Probability.StochasticProcess.MeasurableField`: Doob's jointly measurable modification theorem for stochastically continuous random fields on `EuclideanSpace ℝ (Fin d)` and Borel measurability of double threshold covariance averages.

## Module Structure

- `Papers/arxiv_2407_09205/Defs.lean`:
  - `IsMeasurableStationaryField`, `levelSetCovThresholdAvg`, `IsShortRangeDependent`, `IsLongRangeDependent`, `isLongRangeDependent_iff_exists_not_integrable`, `IsMeasurableStationaryField.isLongRangeDependent_iff_not_isShortRangeDependent` (Section 1, Definition 1).
  - `IsLambdaIntegrable` (Section 2, Definition 2).
  - `levyExponent`, `IsIDMovingAverage` (Section 2, spectral representation Eq. (1) and Lévy–Khintchine characteristic function displays).
  - `sigmaSq`, `sigma`, `rho`, `rhoTilde`, `sublevelSet`, `superlevelSet` (Section 3).
- `Papers/arxiv_2407_09205/LevyExponent.lean`:
  - `isNegativeDefiniteFun_levyExponent`, `continuous_levyExponent`, `isNegativeDefiniteFun_re_levyExponent`, `continuous_re_levyExponent` (Section 2).
  - `lemma1_schilling`, `lemma2_schilling_min`, `lemma1_schilling_sub_counterexample`, `lemma1_schilling_re_typo_counterexample` (Section 4, Lemmas 1–2).
  - `integrable_levyExponent_mul`, `rho_le_one`, `rhoTilde_le_one`, `continuous_rho`, `measurable_rhoTilde` (Sections 2–3).
- `Papers/arxiv_2407_09205/MainTheorem.lean`:
  - `norm_exp_neg_sub_exp_neg_le` (Section 4, Eq. (3)).
  - `norm_charFunDiff_le` (Section 4, Lemma 3).
  - `lintegral_levelSetCovThresholdAvg_le`, `levelSetCovThresholdAvg_le` (Section 4, Lemma 4).
  - `isShortRangeDependent_of_idMovingAverage` (Section 3, Theorem 1).
- `Papers/arxiv_2407_09205/StableExample.lean`:
  - `sigmaSq_eq_neg_log_norm_charFun_zero`, `radial_integral_eq_charFun_zero` (Section 3).
  - `isLevyMeasure_symmetricAlphaStable`, `levyExponent_symmetricAlphaStable`, `sigmaSq_symmetricAlphaStable`, `rhoTilde_symmetricAlphaStable`, `exists_sublevel_finite_volume_symmetricAlphaStable`, `integrable_radial_symmetricAlphaStable`, `integrable_rhoTilde_symmetricAlphaStable_iff`, `isShortRangeDependent_symmetricAlphaStable` on `TauCeti.Probability.stableLevyMeasure α 0` (Section 3, Example 1: Stable laws).
  - `exists_nondegenerate_idMovingAverage_srd`: concrete non-degenerate stationary Gaussian moving average random field on `EuclideanSpace ℝ (Fin 1)` jointly satisfying all hypotheses of Theorem 1.
- `## Formalization Notes`: statement notes and counterexample references for two typographical items in Lemma 1 (Section 4) and the Bochner-integral integrability guard / unconditional `ℝ≥0∞` counterpart for Lemma 4 (Section 4).
