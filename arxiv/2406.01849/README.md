# Conditional Uncorrelation Equals Independence (`arXiv:2406.01849`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Dawid Tarłowski, *"Conditional uncorrelation equals independence"*, *Journal of Mathematical Analysis and Applications*, Volume 556, Issue 1, Part 1 (2026), 130175, DOI `10.1016/j.jmaa.2025.130175` (`arXiv:2406.01849`, submitted `2025-09-16`, updated `2025-11-04`).

## Formalization Notes

Source: `arXiv:2406.01849` — Dawid Tarłowski, *"Conditional uncorrelation equals independence"*, *Journal of Mathematical Analysis and Applications*, Volume 556, Issue 1, Part 1 (2026), 130175, DOI `10.1016/j.jmaa.2025.130175`.

All main theorems, lemmas, and observations of `arXiv:2406.01849` (Lemma 1, Observation 2, Lemma 3, Theorem 4, Theorem 5, Remark 2, Lemma 6, and Theorem 7) hold as stated without modification. Two discussion examples in Section 5 contain minor hypothesis discrepancies, documented below alongside compiling Lean 4 counterexamples and amended theorems inside `namespace Papers.arxiv_2406_01849`.

---

### 1. Omitted Integrability Hypothesis in Example 5 (`Mixed variables`, `arXiv:2406.01849`)

1. **Source location**: `arXiv:2406.01849`, Section 5, Example 5 (Mixed variables):
   > *"Assume that $X \in \{a_1, \dots, a_n\} \subset \mathbb{R}$ is a discrete variable and that $Y \in \mathbb{R}$ has a continuous distribution. By Theorem 4, $X$ and $Y$ are independent if and only if for any $i \in \{1, \dots, n\}$ and $t \in \mathbb{R}$ with $\mathbb{P}[Y \le t] > 0$, $E[XY \mid X \le a_i, Y \le t] = E[X \mid X \le a_i, Y \le t] \cdot E[Y \mid X \le a_i, Y \le t]$."*

2. **Explanation & counterexample**:
   Theorem 4 requires $E\lvert X\rvert < \infty$ and $E\lvert Y\rvert < \infty$ when replacing compact intervals $[a, b]$ with half-bounded rays $[t, \infty)$ or $(-\infty, t]$. While finite-valued $X \in \{a_1, \dots, a_n\}$ automatically satisfies $E\lvert X\rvert < \infty$, Example 5 states only that $Y$ has a continuous distribution without carrying over $E\lvert Y\rvert < \infty$ (specifically $E[\max(0, -Y)] < \infty$). Whenever $E[\max(0, -Y)] = \infty$, $\int_{\{Y \le t\}} \lvert Y\rvert\,\mathrm{d}\mathbb{P} = \infty$ for every $t \in \mathbb{R}$ so $E[Y \mid Y \le t]$ does not exist as a finite Lebesgue integral. Moreover, under Bochner integration ($\int f\,\mathrm{d}\mu = 0$ when $f \notin L^1(\mu)$), let $X \in \{-1, 1\}$ be symmetric Rademacher ($\mathbb{P}[X = \pm 1] = 1/2$), let $U \sim \mathrm{Unif}(0, 1)$ be independent of $X$, and set $Y = -X / U$. Then $Y$ has an absolutely continuous atomless distribution with Lebesgue density $(2 y^2)^{-1} \mathbf{1}_{\lvert y\rvert \ge 1}$, and for every $i \in \{1, 2\}$ and $t \in \mathbb{R}$:
   - for $a_1 = -1$, $X = -1$ is constant on $\{X \le -1\}$, so conditional expectation factorization holds identically;
   - for $a_2 = 1$, $\{X \le 1\} = \Omega$, and on $\{Y \le t\}$ both $Y$ and $X Y = -1 / U$ fail to be integrable on $\{X = 1, -1/U \le t\}$, so both Bochner conditional expectations evaluate to $0$.
   Yet $X$ and $Y$ are dependent ($Y > 0 \iff X = -1$ almost surely).

3. **Lean 4 counterexample**:
   - `Papers.arxiv_2406_01849.not_indepFun_of_mixed_condExp_Iic_without_integrable` in `Papers/arxiv_2406_01849/MixedVariables.lean` (constructed on `mixedInvErratumMeasure`, `mixedInvErratumX`, and `mixedInvErratumY`, with atomless Lebesgue density verified in `map_mixedInvErratumY_eq_withDensity`).

4. **Amended Lean 4 theorems**:
   - `Papers.arxiv_2406_01849.indepFun_iff_condExp_mul_Iic_of_finiteRange_left` and `Papers.arxiv_2406_01849.indepFun_iff_condExp_mul_Iic_of_finiteRange_left_of_ne_zero` in `Papers/arxiv_2406_01849/MixedVariables.lean`: restores Theorem 4's hypothesis `Integrable Y P` ($E\lvert Y\rvert < \infty$) while dropping continuity/atomlessness of $Y$.
   - `Papers.arxiv_2406_01849.indepFun_iff_condExp_mul_Iic_of_finiteRange_left_of_negPart_integrable` in `Papers/arxiv_2406_01849/MixedVariables.lean`: one-sided refinement requiring only `Integrable (fun ω ↦ max 0 (-Y ω)) P` ($E[\max(0, -Y)] < \infty$), under which $Y$ and $X Y$ are integrable on every lower quadrant $\{X \le a_i, Y \le t\}$ while positive upper tails of $Y$ may be arbitrarily heavy.
   - `Papers.arxiv_2406_01849.indepFun_iff_condExp_mul_Iic_right_of_twoPoint_left` and `Papers.arxiv_2406_01849.indepFun_iff_condExp_mul_Iic_right_of_twoPoint_left_of_negPart_integrable` in `Papers/arxiv_2406_01849/MixedVariables.lean`: two-point $X \in \{a_1, a_2\}$ marginal-slice reductions (note that the second displayed condition in Example 5 also has a minor typographical $\mathbb{P}[Y \le t] \ge 0$ for $\mathbb{P}[Y \le t] > 0$).

---

### 2. Joint Hidden-Pair vs Four-Way Independence Phrasing in Example 8 (`Unconnected support`, `arXiv:2406.01849`)

1. **Source location**: `arXiv:2406.01849`, Section 5, Example 8 (Unconnected support):
   > *"where $(X_1, X_2)$ is uniformly distributed on the cube $[0, 1]^2$, and $Z = (Z_1, Z_2) \in \{(0, 0), (1, 0), (0, 1), (1, 1)\}$ is not distributed uniformly: $\mathbb{P}_Z(\{(0, 1)\}) = \mathbb{P}_Z(\{(1, 0)\}) = \frac{1}{6}$, $\mathbb{P}_Z(\{(0, 0)\}) = \mathbb{P}_Z(\{(1, 1)\}) = \frac{1}{3}$. Additionally, the variables $(X_1, X_2, Z_1, Z_2)$ are assumed to be mutually independent."*

2. **Explanation & counterexample**:
   Under the prescribed distribution of $Z = (Z_1, Z_2)$, the marginal probabilities are $\mathbb{P}(Z_1 = 0) = \frac{1}{3} + \frac{1}{6} = \frac{1}{2}$ and $\mathbb{P}(Z_2 = 0) = \frac{1}{3} + \frac{1}{6} = \frac{1}{2}$, whereas $\mathbb{P}(Z_1 = 0, Z_2 = 0) = \frac{1}{3} \ne \frac{1}{4} = \mathbb{P}(Z_1 = 0)\,\mathbb{P}(Z_2 = 0)$. Thus $Z_1$ and $Z_2$ are dependent, so no probability space can realize those weights while making all four coordinates $(X_1, X_2, Z_1, Z_2)$ mutually independent (the coupling between $Z_1$ and $Z_2$ is what makes $X = X_1 + 2 Z_1$ and $Y = X_2 + 2 Z_2$ dependent). The intended assumption is mutual independence of $X_1$, $X_2$, and the pair $Z = (Z_1, Z_2)$.

3. **Lean 4 counterexamples**:
   - `Papers.arxiv_2406_01849.not_indepFun_of_hiddenPair_weights` and `Papers.arxiv_2406_01849.not_iIndepFun_of_hiddenPair_weights` in `Papers/arxiv_2406_01849/UnconnectedSupport.lean`.

4. **Amended Lean 4 construction & theorems**:
   - `Papers.arxiv_2406_01849.disconnectedSquareMeasure` on $(\mathbb{R} \times \mathbb{R}) \times (\mathrm{Bool} \times \mathrm{Bool})$ with `disconnectedSquareX`, `disconnectedSquareY`, and `disconnectedSquareZ` in `Papers/arxiv_2406_01849/UnconnectedSupport.lean`, proving:
     - independence of $X_1$ and $X_2$ (`indepFun_fst_snd_disconnectedSquareMeasure`) and independence of $(X_1, X_2)$ from $Z$ (`indepFun_coords_disconnectedSquareZ`),
     - disconnected marginal supports $[0, 1] \cup [2, 3]$ (`support_map_disconnectedSquareX`, `support_map_disconnectedSquareY`, `not_ordConnected_support_map_disconnectedSquareX`, `not_ordConnected_support_map_disconnectedSquareY`),
     - product joint support $\mathrm{supp}(\mathbb{P}_{(X, Y)}) = \mathrm{supp}(\mathbb{P}_X) \times \mathrm{supp}(\mathbb{P}_Y)$ (`support_map_prodMk_disconnectedSquare_eq_prod`),
     - conditional independence given $Z = b$ (`indepFun_disconnectedSquareX_disconnectedSquareY_cond_Z`),
     - local uncorrelation at scale $\varepsilon = 1/2$ (`isLocallyUncorrelated_disconnectedSquare`), and
     - failure of global independence (`not_indepFun_disconnectedSquare`).

---

### Minor Formalization Notes (No Hypothesis Repairs Required)

- **Example 4 (Discrete variables)**: writes $b_j < b_{j+1}$ for *"all $i < n$, $j < n$"* instead of $j < m$; formalized for arbitrary $n, m \in \mathbb{N}$ via `StrictMono (a : Fin n → ℝ)` and `StrictMono (b : Fin m → ℝ)` in `Papers.arxiv_2406_01849.indepFun_iff_condExp_mul_Iic_grid` (`Papers/arxiv_2406_01849/DiscreteVariables.lean`).
- **Section 2 (Besicovitch differentiation)**: `Papers.arxiv_2406_01849.ae_tendsto_measureReal_closedBall_div_rnDeriv` and `Papers.arxiv_2406_01849.ae_tendsto_signedMeasure_closedBall_div_rnDeriv` (`Papers/arxiv_2406_01849/Conditioning.lean`) omit $Q \ll P$ since `Measure.rnDeriv` and `SignedMeasure.rnDeriv` are defined via the Lebesgue decomposition.
- **Lemma 6**: formalized both with explicit `.Nontrivial` marginal supports (`Papers.arxiv_2406_01849.map_eq_of_condExp_Icc_le_eq`) and without `.Nontrivial` so degenerate singleton supports are covered as well (`Papers.arxiv_2406_01849.map_eq_of_condExp_Icc_le_eq_of_ordConnected`, `Papers/arxiv_2406_01849/LocalDeterminacy.lean`).

## Source & Attribution

- **Title**: *Conditional uncorrelation equals independence*
- **Author(s)**: Dawid Tarłowski
- **Copyright**: Copyright © 2026 Dawid Tarłowski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.01849 (`arXiv:2406.01849v4`, submitted `2025-09-16`, updated `2025-11-04`); DOI: https://doi.org/10.1016/j.jmaa.2025.130175; *Journal of Mathematical Analysis and Applications*, Volume 556, Issue 1, Part 1 (2026), 130175
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Shared Library & Paper Module Overview

### Shared `PaperLib` Prerequisites

- `PaperLib/Probability/Moments/TruncatedFirstMoment.lean` (`786` lines): conditional set mean `ProbabilityTheory.condSetMean`, shifted tail-excess layer-cake identity with atoms (`ProbabilityTheory.tailExcess`), Volterra integral uniqueness (`ProbabilityTheory.eq_zero_of_setIntegral_Ioc_volterra`), matching-domain one-dimensional truncated first-moment determinacy on `[t, ∞)`, `(-∞, t]`, and moment-free `[a, b]` (`ProbabilityTheory.eq_of_condSetMean_Ici_eq_of_iff`, `ProbabilityTheory.eq_of_condSetMean_Iic_eq_of_iff`, `ProbabilityTheory.eq_of_condSetMean_Icc_eq_of_iff`), and `ProbabilityTheory.mixedAtomUniformMeasure`.
- Also reuses `PaperLib.Statistics.Dependence.Correlation` (`ProbabilityTheory.pearsonCorr`, `ProbabilityTheory.fairBoolMeasure`, `ProbabilityTheory.rademacherBool`), `PaperLib.Statistics.LinearModel.{SimpleOLS,MultipleOLS}`, `PaperLib.Statistics.Survival.Defs`, `TauCeti.Probability.ConditionalProbability`, `TauCeti.Probability.Distributions.{Cauchy,Uniform}`, `TauCeti.MeasureTheory.Measure.Support`, and `Mathlib.Probability.Distributions.Gaussian.Real`.

### Paper Modules (`Papers/arxiv_2406_01849/`)

| Module | Lines | Source Correspondence (`arXiv:2406.01849`) |
|:--- | ---: |:--- |
| `Conditioning.lean` | 908 | Section 2 (Preliminaries, Radon–Nikodym and Besicovitch differentiation), Section 3 Lemma 3 & Example 2, and Section 4 Remark 1. |
| `DomainRigidity.lean` | 577 | Section 3 Lemma 1 & Observation 2: positivity-domain rigidity from one-way inclusion across `[a, b]`, `[t, ∞)`, and `(-∞, t]` for measures and random variables. |
| `BivariateIndependence.lean` | 811 | Automatic tail `IntegrableOn (X * Y)` from conditional expectation factorization, Section 4 `L²` tail covariance equivalence, Theorem 4, and Cauchy + mixed-atom bivariate witnesses. |
| `MultivariateIndependence.lean` | 935 | Section 4 conditional correlation matrix `condCorrMatrix` with Kronecker-delta degenerate convention, Theorem 5, off-diagonal covariance equivalence, Remark 2, and 3D Cauchy + mixed-atom witnesses. |
| `SequentialSubsampling.lean` | 512 | Section 5 sequential hitting-time subsample law (`hittingIndex`, `hittingSubsample`), conditional pushforward identity, and mutual independence of subsamples. |
| `GaussianRegression.lean` | 820 | Section 5 Example 3 (Gaussian–Rademacher sign-flip model) and Example 6 (OLS fitted-vs-residual global orthogonality vs left-tail conditional correlation). |
| `DiscreteVariables.lean` | 901 | Section 3 Example 1 (`disconnectedUniformMixture` and random-variable mixture realization), Section 5 Example 4 (discrete grid uncorrelation, two-point covariance equivalence, `{0, 1}` event factorization, and injective re-coding), and Example 7 (small-diameter rectangle uncorrelation). |
| `MixedVariables.lean` | 916 | Section 5 Example 5 (Mixed variables): compiling counterexample without `E|Y| < ∞` (`Y = -X / U`) and sharp repaired characterizations under `Integrable Y P` and one-sided `Integrable (fun ω ↦ max 0 (-Y ω)) P`, plus two-point `X` reductions. |
| `LocalDeterminacy.lean` | 883 | Section 5 Part B Lemma 6 (Besicovitch constant-ratio Radon–Nikodym characterization on `[s, t]` including boundary atoms + local scale-`ε` determinacy on `OrdConnected` supports) and Remark 3 (jump-atom witness). |
| `LocalUncorrelation.lean` | 900 | Section 5 Part B joint vs product topological support lemmas, `IsLocallyUncorrelated`, Theorem 7, and Remark 4 (positive joint Lebesgue density specialization). |
| `UnconnectedSupport.lean` | 701 | Section 5 Part B Example 8 (Unconnected support): disproof of four-way independence under the non-uniform weights of `Z = (Z₁, Z₂)`, repaired hidden-variable model `disconnectedSquareMeasure` on `([0, 1] ∪ [2, 3])²`, and mixed-atom witness for Theorem 7. |
| `Papers/arxiv-2406.01849.lean` | 152 | Top-level paper module exporting all eleven modules. |

## Verification Commands

```bash
lake build --no-ansi -q PaperLib.Probability.Moments.TruncatedFirstMoment 'Papers.arxiv_2406_01849'
lake exe runLinter --no-build PaperLib.Probability.Moments.TruncatedFirstMoment 'Papers.arxiv_2406_01849'
lake exe module-system PaperLib.Probability.Moments.TruncatedFirstMoment 'Papers.arxiv_2406_01849'
lake exe axioms --module PaperLib.Probability.Moments.TruncatedFirstMoment
lake exe axioms --module 'Papers.arxiv_2406_01849'
```
