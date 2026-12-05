module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Romain Pic, Clément Dombry, Philippe
   Naveau, Maxime Taillardat, "Proper Scoring Rules for Multivariate Probabilistic Forecasts
   based on Aggregation and Transformation", arXiv:2407.00650 (v1),
   https://arxiv.org/abs/2407.00650v1, DOI: https://doi.org/10.5194/ascmo-11-23-2025. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Prod
public import Papers.arxiv_2407_00650.Framework
public import TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Kernel Scoring Rules, RKHS Mean Embeddings, and Hilbert-Basis Series Decomposition

This module formalizes positive semidefinite scoring kernels, kernel scoring rules, their
reproducing kernel Hilbert space (RKHS) mean-embedding representation (via
`Matrix.PosSemidef.KolmogorovSpace` and `kolmogorovFeature` from
`TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov`), their propriety directly from
`IsScoringKernel`, strict propriety criteria, and their Hilbert-basis series decomposition into
transformed univariate squared errors (both for general index sets and canonically for continuous
kernels on second-countable spaces, together with the non-separable `deltaKernel` counterexample
to literal Proposition 3) from Pic, Dombry, Naveau, and Taillardat, *Proper Scoring Rules for
Multivariate Probabilistic Forecasts based on Aggregation and Transformation*
(`arXiv:2407.00650v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2407_00650.IsScoringKernel`: positive semidefinite measurable kernels
  $\rho : E \to E \to \mathbb{R}$, together with diagonal nonnegativity, finite quadratic-form
  nonnegativity, Cauchy–Schwarz bound (`abs_kernel_le_sqrt_mul_sqrt`), and inner-product
  feature-map construction (`isScoringKernel_of_inner`).
* `Papers.arxiv_2407_00650.kernelAdmissibleClass`: the admissible predictive class
  $\mathcal{P}_\rho = \{F \in \mathcal{P}(E) : \int \sqrt{\rho(x, x)}\,F(\mathrm{d}x) < +\infty\}$.
* `Papers.arxiv_2407_00650.kernelScoringRule` and
  `Papers.arxiv_2407_00650.literalPrintedKernelScore`: the negatively-oriented kernel scoring
  rule $\mathrm{S}_\rho(F, y)$, the literal printed sign variant, the Dirac and finite ensemble
  forecast formulas (`kernelScoringRule_dirac`, `kernelScoringRule_ensemble`), and the CRPS kernel
  bridge (`crpsKernel`, `isScoringKernel_crpsKernel`, `kernelScoringRule_crpsKernel_eq`).
* Kernel propriety & strict propriety directly from `IsScoringKernel`:
  `Papers.arxiv_2407_00650.kernelScoringRule_nonneg_of_isScoringKernel`,
  `Papers.arxiv_2407_00650.expectedScore_kernelScoringRule_self_le_of_isScoringKernel`,
  `Papers.arxiv_2407_00650.isProperScoringRule_kernelScoringRule_of_isScoringKernel`,
  `Papers.arxiv_2407_00650.isProperScoringRule_kernelScoringRule_of_diag_bdd_of_isScoringKernel`,
  and `Papers.arxiv_2407_00650.isStrictlyProperScoringRule_kernelScoringRule_of_continuous_inj`.
* `Papers.arxiv_2407_00650.kernelMeanEmbedding` and canonical series decomposition:
  `Papers.arxiv_2407_00650.kernelScoringRule_eq_half_norm_kolmogorovMeanEmbedding_sub_sq`,
  `Papers.arxiv_2407_00650.expectedScore_kernelScoringRule_sub_kolmogorov`,
  `Papers.arxiv_2407_00650.exists_nat_series_representation_of_continuous_scoringKernel`,
  `Papers.arxiv_2407_00650.deltaKernel`, `Papers.arxiv_2407_00650.isScoringKernel_deltaKernel`,
  and `Papers.arxiv_2407_00650.not_exists_nat_series_representation_deltaKernel`.

## Source correspondence

* Section 3, Eqs. (15)–(16) (`\label{eq:def-S_k}`, lines 331–352):
  `IsScoringKernel`, `kernelAdmissibleClass`, `kernelScoringRule`, `literalPrintedKernelScore`,
  `literalPrintedKernelScore_eq_neg_kernelScoringRule`, `kernelScoringRule_dirac`,
  `kernelScoringRule_ensemble`, `crpsKernel`, `isScoringKernel_crpsKernel`,
  `kernelScoringRule_crpsKernel_eq`, `kernelScoringRule_nonneg_of_isScoringKernel`,
  `expectedScore_kernelScoringRule_self_le_of_isScoringKernel`,
  `isProperScoringRule_kernelScoringRule_of_isScoringKernel`,
  `isProperScoringRule_kernelScoringRule_of_diag_bdd_of_isScoringKernel`.
* Section 3, Proposition 3 (`\label{prop:series-representation}`, lines 354–367) and Appendix C.2
  (`\label{appendix:proof-kernel}`, lines 1070–1095): `kernelMeanEmbedding`,
  `inner_kernelMeanEmbedding_sub_dirac`,
  `kernelScoringRule_eq_half_norm_kolmogorovMeanEmbedding_sub_sq`,
  `expectedScore_kernelScoringRule_sub_kolmogorov`,
  `kernelScoringRule_eq_half_norm_kernelMeanEmbedding_sub_sq`,
  `expectedScore_kernelScoringRule_sub`,
  `exists_nat_series_representation_of_continuous_scoringKernel`,
  `isStrictlyProperScoringRule_kernelScoringRule_of_continuous_inj`,
  `not_exists_nat_series_representation_deltaKernel`.

## Formalization Notes

* In Section 3, Eq. (15) (`\label{eq:def-S_k}`, line 343) and Eq. (16)
  (`\label{eq:def-S_k-ensemble}`, line 347), the kernel scoring rule is printed with the positive
  orientation $\mathbb{E}_F[\rho(X, y)] - \frac{1}{2}\mathbb{E}_F[\rho(X, X')] -
  \frac{1}{2}\rho(y, y)$, which is the negation of the negatively-oriented squared-MMD kernel
  scoring rule $\frac{1}{2}\|\Psi_\rho(F) - \Psi_\rho(\delta_y)\|_{\mathcal{H}_\rho}^2 =
  \frac{1}{2}\mathbb{E}_F[\rho(X, X')] + \frac{1}{2}\rho(y, y) - \mathbb{E}_F[\rho(X, y)]$ used
  in Proposition 3 (line 357) and proved in Appendix C.2 (lines 1082–1084) and Appendix C.3
  (line 1115). `kernelScoringRule` formalizes the negatively-oriented kernel scoring rule matching
  Proposition 3 and Appendix C.2–C.3, while `literalPrintedKernelScore` records the printed sign.
* In Section 3, Proposition 3 (`\label{prop:series-representation}`, lines 354–361) claims a
  countable sequence $(T_l)_{l \ge 1}$ for every measurable symmetric PSD kernel $\rho$, which
  fails when the RKHS $\mathcal{H}_\rho$ is non-separable (`deltaKernel`, proved in
  `not_exists_nat_series_representation_deltaKernel`). Adding joint continuity of $\rho$ yields a
  separable Kolmogorov RKHS on any second-countable topological measurable space and a genuine
  $\mathbb{N}$-indexed series decomposition
  (`exists_nat_series_representation_of_continuous_scoringKernel`).
* In Section 3, line 365, the displayed equation $\mathrm{S}_\rho(F, \bm{y}) = \sum_{l \ge 1}
  (\mathbb{E}_F[T_l(\bm{X})] - T_l(\bm{y}))^2$ omits the prefactor $\frac{1}{2}$ that appears in
  Proposition 3 (`\label{prop:series-representation}`, line 357) and Appendix C.2
  (lines 1087–1088).
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal RealInnerProductSpace Topology lp

namespace Papers.arxiv_2407_00650

/-!
### Section 3 (Lines 332–351): Positive Semidefinite Kernels, Admissible Class, and Kernel Scores
-/

section KernelScoringRules

variable {E : Type*} [MeasurableSpace E]

/-- A positive semidefinite scoring kernel $\rho : E \to E \to \mathbb{R}$ on a measurable space
`E` is a jointly measurable, symmetric, positive semidefinite kernel. -/
structure IsScoringKernel (ρ : E → E → ℝ) : Prop where
  /-- Joint measurability of $(x_1, x_2) \mapsto \rho(x_1, x_2)$ on $E \times E$. -/
  measurable : Measurable (Function.uncurry ρ)
  /-- Symmetry $\rho(x_1, x_2) = \rho(x_2, x_1)$ for all $x_1, x_2 \in E$. -/
  symm : ∀ x₁ x₂, ρ x₁ x₂ = ρ x₂ x₁
  /-- Positive semidefiniteness of $\rho$ viewed as a kernel matrix on $E$. -/
  posSemidef : Matrix.PosSemidef ρ

/-- The diagonal values $\rho(x, x)$ of a positive semidefinite scoring kernel are nonnegative. -/
theorem IsScoringKernel.diag_nonneg {ρ : E → E → ℝ} (hρ : IsScoringKernel ρ) (x : E) :
    0 ≤ ρ x x :=
  hρ.posSemidef.diag_nonneg

/-- Finite quadratic-form nonnegativity
$\sum_{i \in s} \sum_{j \in s} a_i a_j \rho(x_i, x_j) \ge 0$ for any positive semidefinite scoring
kernel $\rho$. -/
theorem IsScoringKernel.sum_mul_mul_nonneg {ι : Type*} {ρ : E → E → ℝ} (hρ : IsScoringKernel ρ)
    (s : Finset ι) (a : ι → ℝ) (x : ι → E) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, a i * a j * ρ (x i) (x j) := by
  have hsub : (Matrix.submatrix ρ (fun i : s ↦ x i) (fun i : s ↦ x i)).PosSemidef :=
    hρ.posSemidef.submatrix (fun i : s ↦ x i)
  have hdot := hsub.dotProduct_mulVec_nonneg (fun i : s ↦ a i)
  simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum,
    Finset.univ_eq_attach] at hdot
  refine le_trans hdot (le_of_eq ?_)
  rw [← Finset.sum_attach s]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  rw [← Finset.sum_attach s]
  refine Finset.sum_congr rfl (fun j _ ↦ ?_)
  dsimp [Matrix.submatrix]
  ring

/-- Any jointly measurable kernel realized as an inner product $\rho(x_1, x_2) =
\langle \Phi(x_1), \Phi(x_2) \rangle$ in a real inner product space is a positive semidefinite
scoring kernel. -/
theorem isScoringKernel_of_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ρ : E → E → ℝ} (Φ : E → H) (hmeas : Measurable (Function.uncurry ρ))
    (hinner : ∀ x₁ x₂, ⟪Φ x₁, Φ x₂⟫ = ρ x₁ x₂) :
    IsScoringKernel ρ where
  measurable := hmeas
  symm x₁ x₂ := by rw [← hinner, ← hinner, real_inner_comm]
  posSemidef := by
    refine ⟨?_, fun c ↦ ?_⟩
    · ext x₁ x₂
      change ρ x₂ x₁ = ρ x₁ x₂
      rw [← hinner, ← hinner, real_inner_comm]
    · have h_eq : (c.sum fun i ci ↦ c.sum fun j cj ↦ star ci * ρ i j * cj) =
          ‖c.sum fun i ci ↦ ci • Φ i‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [Finsupp.sum, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
          star_trivial]
        refine Finset.sum_congr rfl (fun i _ ↦ Finset.sum_congr rfl (fun j _ ↦ ?_))
        rw [← hinner i j, real_inner_comm]
        ring
      rw [h_eq]
      exact sq_nonneg _

/-- The admissible predictive class $\mathcal{P}_\rho = \{F \in \mathcal{P}(E) :
\int \sqrt{\rho(x, x)}\,F(\mathrm{d}x) < +\infty\}$ associated with a kernel $\rho$. -/
def kernelAdmissibleClass (ρ : E → E → ℝ) : Set (Measure E) :=
  {F | IsProbabilityMeasure F ∧ Integrable (fun x ↦ Real.sqrt (ρ x x)) F}

/-- Unfolding lemma for `kernelAdmissibleClass`. -/
theorem kernelAdmissibleClass_def (ρ : E → E → ℝ) :
    kernelAdmissibleClass ρ =
      {F | IsProbabilityMeasure F ∧ Integrable (fun x ↦ Real.sqrt (ρ x x)) F} := by rfl

/-- Characterization of membership in `kernelAdmissibleClass ρ`. -/
@[simp, grind =]
theorem mem_kernelAdmissibleClass_iff {ρ : E → E → ℝ} {F : Measure E} :
    F ∈ kernelAdmissibleClass ρ ↔
      IsProbabilityMeasure F ∧ Integrable (fun x ↦ Real.sqrt (ρ x x)) F := by rfl

/-- Every measure in `kernelAdmissibleClass ρ` is a probability measure in `probClass E`. -/
theorem kernelAdmissibleClass_subset_probClass (ρ : E → E → ℝ) :
    kernelAdmissibleClass ρ ⊆ probClass E :=
  fun _ hF ↦ hF.1

/-- Every Dirac measure $\delta_x$ belongs to `kernelAdmissibleClass ρ` whenever $\rho$ is a
scoring kernel. -/
theorem dirac_mem_kernelAdmissibleClass {ρ : E → E → ℝ} (hρ : IsScoringKernel ρ) (x : E) :
    Measure.dirac x ∈ kernelAdmissibleClass ρ := by
  have hdiag : Measurable (fun u ↦ Real.sqrt (ρ u u)) :=
    Real.continuous_sqrt.measurable.comp (hρ.measurable.comp (measurable_id.prodMk measurable_id))
  exact ⟨Measure.dirac.isProbabilityMeasure,
    integrable_dirac' hdiag.stronglyMeasurable eNorm_lt_top⟩

/-- The negatively-oriented kernel scoring rule
$\mathrm{S}_\rho(F, y) = \frac{1}{2}\int \rho(x_1, x_2)\,(F \otimes F)(\mathrm{d}x_1,\mathrm{d}x_2)
+ \frac{1}{2}\rho(y, y) - \int \rho(x, y)\,F(\mathrm{d}x)$. -/
noncomputable def kernelScoringRule (ρ : E → E → ℝ) (F : Measure E) (y : E) : ℝ :=
  (1 / 2) * (∫ p, ρ p.1 p.2 ∂(F.prod F)) + (1 / 2) * ρ y y - ∫ x, ρ x y ∂F

/-- Unfolding lemma for `kernelScoringRule`. -/
theorem kernelScoringRule_def (ρ : E → E → ℝ) (F : Measure E) (y : E) :
    kernelScoringRule ρ F y =
      (1 / 2) * (∫ p, ρ p.1 p.2 ∂(F.prod F)) + (1 / 2) * ρ y y - ∫ x, ρ x y ∂F := by rfl

/-- The literal printed positively-oriented sign variant of the kernel score,
$\mathrm{S}_\rho^{\mathrm{lit}}(F, y) = \int \rho(x, y)\,F(\mathrm{d}x) -
\frac{1}{2}\int \rho(x_1, x_2)\,(F \otimes F)(\mathrm{d}x_1,\mathrm{d}x_2) -
\frac{1}{2}\rho(y, y)$. -/
noncomputable def literalPrintedKernelScore (ρ : E → E → ℝ) (F : Measure E) (y : E) : ℝ :=
  (∫ x, ρ x y ∂F) - (1 / 2) * (∫ p, ρ p.1 p.2 ∂(F.prod F)) - (1 / 2) * ρ y y

/-- Unfolding lemma for `literalPrintedKernelScore`. -/
theorem literalPrintedKernelScore_def (ρ : E → E → ℝ) (F : Measure E) (y : E) :
    literalPrintedKernelScore ρ F y =
      (∫ x, ρ x y ∂F) - (1 / 2) * (∫ p, ρ p.1 p.2 ∂(F.prod F)) - (1 / 2) * ρ y y := by rfl

/-- The literal printed kernel score expression is the negation of `kernelScoringRule`. -/
theorem literalPrintedKernelScore_eq_neg_kernelScoringRule (ρ : E → E → ℝ) (F : Measure E)
    (y : E) :
    literalPrintedKernelScore ρ F y = -kernelScoringRule ρ F y := by
  rw [literalPrintedKernelScore_def, kernelScoringRule_def]
  ring

/-- Evaluation of `kernelScoringRule` at a Dirac forecast $\delta_x$. -/
theorem kernelScoringRule_dirac {ρ : E → E → ℝ} (hρ : Measurable (Function.uncurry ρ))
    (x y : E) :
    kernelScoringRule ρ (Measure.dirac x) y =
      (1 / 2) * ρ x x + (1 / 2) * ρ y y - ρ x y := by
  have hx : Measurable (fun u ↦ ρ u y) := hρ.comp (measurable_id.prodMk measurable_const)
  rw [kernelScoringRule_def, Measure.dirac_prod_dirac,
    integral_dirac' (fun p : E × E ↦ ρ p.1 p.2) (x, x) hρ.stronglyMeasurable,
    integral_dirac' (fun u ↦ ρ u y) x hx.stronglyMeasurable]

private theorem isFiniteMeasure_finset_sum_dirac {ι : Type*} (s : Finset ι) (x : ι → E) :
    IsFiniteMeasure (∑ m ∈ s, Measure.dirac (x m)) := ⟨by simp⟩

private theorem finset_sum_dirac_prod {ι : Type*} (s : Finset ι) (x : ι → E) :
    (∑ m₁ ∈ s, Measure.dirac (x m₁)).prod (∑ m₂ ∈ s, Measure.dirac (x m₂)) =
      ∑ m₁ ∈ s, ∑ m₂ ∈ s, Measure.dirac (x m₁, x m₂) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hleft : (Measure.dirac (x a)).prod (∑ m ∈ s, Measure.dirac (x m)) =
        ∑ m ∈ s, Measure.dirac (x a, x m) := by
      clear ih ha; induction s using Finset.induction_on with
      | empty => simp
      | @insert b t hb iht =>
        have := isFiniteMeasure_finset_sum_dirac t x
        rw [Finset.sum_insert hb, Measure.prod_add, Measure.dirac_prod_dirac, iht,
          Finset.sum_insert hb]
    have hright : (∑ m ∈ s, Measure.dirac (x m)).prod (Measure.dirac (x a)) =
        ∑ m ∈ s, Measure.dirac (x m, x a) := by
      clear ih ha hleft; induction s using Finset.induction_on with
      | empty => simp
      | @insert b t hb iht =>
        have := isFiniteMeasure_finset_sum_dirac t x
        rw [Finset.sum_insert hb, Measure.add_prod, Measure.dirac_prod_dirac, iht,
          Finset.sum_insert hb]
    have := isFiniteMeasure_finset_sum_dirac s x
    have : IsFiniteMeasure (Measure.dirac (x a) + ∑ m ∈ s, Measure.dirac (x m)) := inferInstance
    rw [Finset.sum_insert ha, Measure.add_prod, Measure.prod_add, Measure.prod_add, ih,
      Measure.dirac_prod_dirac, Finset.sum_insert ha]
    simp only [Finset.sum_insert ha, Finset.sum_add_distrib]; rw [hleft, hright]

private theorem prod_smul_right_finset_dirac {ι : Type*} (μ : Measure E) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (s : Finset ι) (x : ι → E) :
    μ.prod (c • ∑ m ∈ s, Measure.dirac (x m)) =
      c • μ.prod (∑ m ∈ s, Measure.dirac (x m)) := by
  have := isFiniteMeasure_finset_sum_dirac s x
  have : IsFiniteMeasure (c • ∑ m ∈ s, Measure.dirac (x m)) :=
    ⟨by simp [ENNReal.mul_lt_top hc.lt_top]⟩
  ext A hA; rw [Measure.prod_apply hA, smul_apply, Measure.prod_apply hA, smul_eq_mul,
    ← lintegral_const_mul' c _ hc]; rfl

/-- **Ensemble Forecast Formula for Kernel Scoring Rules** (repaired Eq. (10)):
For a finite ensemble forecast $F = \frac{1}{|s|} \sum_{m \in s} \delta_{x_m}$ (`s.Nonempty`),
$\mathrm{S}_\rho(F, y) = \frac{1}{2|s|^2} \sum_{m_1 \in s} \sum_{m_2 \in s} \rho(x_{m_1}, x_{m_2})
+ \frac{1}{2}\rho(y, y) - \frac{1}{|s|} \sum_{m \in s} \rho(x_m, y)$. -/
theorem kernelScoringRule_ensemble {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {ρ : E → E → ℝ} (hρ : Measurable (Function.uncurry ρ)) (x : ι → E) (y : E) :
    kernelScoringRule ρ ((s.card : ℝ≥0∞)⁻¹ • ∑ m ∈ s, Measure.dirac (x m)) y =
      (1 / (2 * (s.card : ℝ) ^ 2)) * (∑ m₁ ∈ s, ∑ m₂ ∈ s, ρ (x m₁) (x m₂)) +
        (1 / 2) * ρ y y - (1 / (s.card : ℝ)) * ∑ m ∈ s, ρ (x m) y := by
  have hc_ne_top : (s.card : ℝ≥0∞)⁻¹ ≠ ∞ :=
    ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hs.card_pos.ne')
  have htoReal : ((s.card : ℝ≥0∞)⁻¹).toReal = (s.card : ℝ)⁻¹ := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]
  have hy_meas : Measurable (fun u ↦ ρ u y) := hρ.comp (measurable_id.prodMk measurable_const)
  have h_single : ∫ u, ρ u y ∂((s.card : ℝ≥0∞)⁻¹ • ∑ m ∈ s, Measure.dirac (x m)) =
      (1 / (s.card : ℝ)) * ∑ m ∈ s, ρ (x m) y := by
    rw [integral_smul_measure, htoReal, smul_eq_mul, one_div, integral_finsetSum_measure
      (fun m _ ↦ integrable_dirac' hy_meas.stronglyMeasurable eNorm_lt_top)]
    congr 1; exact Finset.sum_congr rfl (fun m _ ↦
      integral_dirac' (fun u ↦ ρ u y) (x m) hy_meas.stronglyMeasurable)
  have hρ_sm : StronglyMeasurable (fun p : E × E ↦ ρ p.1 p.2) := hρ.stronglyMeasurable
  have h_double : ∫ p, ρ p.1 p.2 ∂(((s.card : ℝ≥0∞)⁻¹ • ∑ m ∈ s, Measure.dirac (x m)).prod
        ((s.card : ℝ≥0∞)⁻¹ • ∑ m ∈ s, Measure.dirac (x m))) =
      (1 / (s.card : ℝ) ^ 2) * ∑ m₁ ∈ s, ∑ m₂ ∈ s, ρ (x m₁) (x m₂) := by
    have := isFiniteMeasure_finset_sum_dirac s x
    have : IsFiniteMeasure ((s.card : ℝ≥0∞)⁻¹ • ∑ m ∈ s, Measure.dirac (x m)) :=
      ⟨by simp [ENNReal.mul_lt_top hc_ne_top.lt_top]⟩
    rw [Measure.prod_smul_left, prod_smul_right_finset_dirac _ hc_ne_top, finset_sum_dirac_prod,
      integral_smul_measure, integral_smul_measure, htoReal, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      integral_finsetSum_measure (fun m₁ _ ↦ integrable_finsetSum_measure.mpr
        (fun m₂ _ ↦ integrable_dirac' hρ_sm eNorm_lt_top))]
    have h_inner : ∀ m₁ ∈ s, ∫ p, ρ p.1 p.2 ∂(∑ m₂ ∈ s, Measure.dirac (x m₁, x m₂)) =
        ∑ m₂ ∈ s, ρ (x m₁) (x m₂) := fun m₁ _ ↦ by
      rw [integral_finsetSum_measure (fun m₂ _ ↦ integrable_dirac' hρ_sm eNorm_lt_top)]
      exact Finset.sum_congr rfl (fun m₂ _ ↦
        integral_dirac' (fun p : E × E ↦ ρ p.1 p.2) (x m₁, x m₂) hρ_sm)
    rw [Finset.sum_congr rfl h_inner]; ring
  rw [kernelScoringRule_def, h_double, h_single]; ring

/-- The CRPS kernel $\rho(x_1, x_2) = |x_1| + |x_2| - |x_1 - x_2|$ on $\mathbb{R}$. -/
def crpsKernel (x₁ x₂ : ℝ) : ℝ := |x₁| + |x₂| - |x₁ - x₂|

/-- Unfolding lemma for `crpsKernel`. -/
theorem crpsKernel_def (x₁ x₂ : ℝ) : crpsKernel x₁ x₂ = |x₁| + |x₂| - |x₁ - x₂| := by rfl

/-- Diagonal evaluation of `crpsKernel`: $\rho(x, x) = 2|x|$. -/
@[simp, grind =]
theorem crpsKernel_self (x : ℝ) : crpsKernel x x = 2 * |x| := by rw [crpsKernel_def]; simp [two_mul]

/-- Symmetry of `crpsKernel`. -/
theorem crpsKernel_symm (x₁ x₂ : ℝ) : crpsKernel x₁ x₂ = crpsKernel x₂ x₁ := by
  rw [crpsKernel_def, crpsKernel_def, abs_sub_comm]; ring

private theorem indicator_Iic_sub_sq_eq_indicator_Ico (a b z : ℝ) :
    ((Set.Iic z).indicator (fun _ ↦ (1 : ℝ)) a -
      (Set.Iic z).indicator (fun _ ↦ (1 : ℝ)) b) ^ 2 =
      (Set.Ico (min a b) (max a b)).indicator (fun _ ↦ (1 : ℝ)) z := by
  by_cases haz : a ≤ z <;> by_cases hbz : b ≤ z
  · simp [Set.mem_Iic.mpr haz, Set.mem_Iic.mpr hbz,
      Set.indicator_of_notMem (by simp [haz, hbz] : z ∉ Set.Ico (min a b) (max a b))]
  · have hmem : z ∈ Set.Ico (min a b) (max a b) :=
      ⟨(min_le_left a b).trans haz, lt_of_lt_of_le (not_le.mp hbz) (le_max_right a b)⟩
    simp [Set.mem_Iic.mpr haz, Set.notMem_Iic.mpr (not_le.mp hbz), Set.indicator_of_mem hmem]
  · have hmem : z ∈ Set.Ico (min a b) (max a b) :=
      ⟨(min_le_right a b).trans hbz, lt_of_lt_of_le (not_le.mp haz) (le_max_left a b)⟩
    simp [Set.notMem_Iic.mpr (not_le.mp haz), Set.mem_Iic.mpr hbz, Set.indicator_of_mem hmem]
  · have hnot : z ∉ Set.Ico (min a b) (max a b) := fun hz ↦ by
      rcases min_cases a b with ⟨hm, _⟩ | ⟨hm, _⟩ <;> [exact haz (hm ▸ hz.1); exact hbz (hm ▸ hz.1)]
    simp [Set.notMem_Iic.mpr (not_le.mp haz), Set.notMem_Iic.mpr (not_le.mp hbz),
      Set.indicator_of_notMem hnot]

private noncomputable def crpsStep (x z : ℝ) : ℝ :=
  (Set.Iic z).indicator (fun _ ↦ (1 : ℝ)) x - (Set.Iic z).indicator (fun _ ↦ (1 : ℝ)) 0

private theorem integrable_and_integral_crpsStep_mul (x₁ x₂ : ℝ) :
    Integrable (fun z : ℝ ↦ crpsStep x₁ z * crpsStep x₂ z) volume ∧
      2 * (∫ z : ℝ, crpsStep x₁ z * crpsStep x₂ z) = crpsKernel x₁ x₂ := by
  have hsq : ∀ a b : ℝ,
      Integrable (fun z : ℝ ↦
        ((Set.Iic z).indicator (fun _ ↦ (1 : ℝ)) a -
          (Set.Iic z).indicator (fun _ ↦ (1 : ℝ)) b) ^ 2) volume ∧
      (∫ z : ℝ, ((Set.Iic z).indicator (fun _ ↦ (1 : ℝ)) a -
          (Set.Iic z).indicator (fun _ ↦ (1 : ℝ)) b) ^ 2) = |a - b| := fun a b ↦ by
    simp_rw [indicator_Iic_sub_sq_eq_indicator_Ico]
    refine ⟨(integrableOn_const (hs := measure_Ico_lt_top.ne)).integrable_indicator
      measurableSet_Ico, ?_⟩
    rw [integral_indicator_const _ measurableSet_Ico, smul_eq_mul, mul_one, Measure.real,
      Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr min_le_max), max_sub_min_eq_abs,
      abs_sub_comm]
  have h1 := hsq x₁ 0; have h2 := hsq x₂ 0; have h12 := hsq x₁ x₂
  have h12_sum : Integrable (fun z : ℝ ↦
      ((Set.Iic z).indicator (fun _ ↦ (1 : ℝ)) x₁ -
        (Set.Iic z).indicator (fun _ ↦ (1 : ℝ)) 0) ^ 2 +
      ((Set.Iic z).indicator (fun _ ↦ (1 : ℝ)) x₂ -
        (Set.Iic z).indicator (fun _ ↦ (1 : ℝ)) 0) ^ 2) volume := h1.1.add h2.1
  have hrew : (fun z : ℝ ↦ crpsStep x₁ z * crpsStep x₂ z) = fun z ↦
      (1 / 2 : ℝ) * (((Set.Iic z).indicator (fun _ ↦ (1 : ℝ)) x₁ -
          (Set.Iic z).indicator (fun _ ↦ (1 : ℝ)) 0) ^ 2 +
        ((Set.Iic z).indicator (fun _ ↦ (1 : ℝ)) x₂ -
          (Set.Iic z).indicator (fun _ ↦ (1 : ℝ)) 0) ^ 2 -
        ((Set.Iic z).indicator (fun _ ↦ (1 : ℝ)) x₁ -
          (Set.Iic z).indicator (fun _ ↦ (1 : ℝ)) x₂) ^ 2) :=
    funext fun z ↦ by dsimp [crpsStep]; ring
  rw [hrew]
  refine ⟨(h12_sum.sub h12.1).const_mul (1 / 2), ?_⟩
  rw [integral_const_mul, integral_sub h12_sum h12.1, integral_add h1.1 h2.1,
    h1.2, h2.2, h12.2, sub_zero, sub_zero, crpsKernel_def]; ring

/-- The CRPS kernel $\rho(x_1, x_2) = |x_1| + |x_2| - |x_1 - x_2|$ is a positive semidefinite
scoring kernel on $\mathbb{R}$. -/
theorem isScoringKernel_crpsKernel : IsScoringKernel crpsKernel where
  measurable := (by change Continuous (fun p : ℝ × ℝ ↦ |p.1| + |p.2| - |p.1 - p.2|); fun_prop :
    Continuous (Function.uncurry crpsKernel)).measurable
  symm := crpsKernel_symm
  posSemidef := by
    refine ⟨by ext x₁ x₂; exact crpsKernel_symm x₂ x₁, fun c ↦ ?_⟩
    have h_eq : (c.sum fun i ci ↦ c.sum fun j cj ↦ star ci * crpsKernel i j * cj) =
        2 * ∫ z : ℝ, (∑ i ∈ c.support, c i * crpsStep i z) ^ 2 := by
      have hpt : (fun z : ℝ ↦ (∑ i ∈ c.support, c i * crpsStep i z) ^ 2) = fun z : ℝ ↦
          ∑ i ∈ c.support, ∑ j ∈ c.support, (c i * c j) * (crpsStep i z * crpsStep j z) :=
        funext fun z ↦ by
          rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl (fun i _ ↦ ?_)
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ ↦ by ring)
      rw [hpt, integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _
        (fun j _ ↦ (integrable_and_integral_crpsStep_mul i j).1.const_mul (c i * c j)))]
      simp only [Finsupp.sum, star_trivial, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ ↦ ?_)
      rw [integral_finsetSum _
        (fun j _ ↦ (integrable_and_integral_crpsStep_mul i j).1.const_mul (c i * c j)),
        Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ ↦ ?_)
      rw [integral_const_mul, ← (integrable_and_integral_crpsStep_mul i j).2]; ring
    rw [h_eq]; exact mul_nonneg zero_le_two (integral_nonneg (fun _ ↦ sq_nonneg _))

/-- Every probability measure with finite first moment belongs to the admissible class
`kernelAdmissibleClass crpsKernel`. -/
theorem probMomentClass_one_subset_kernelAdmissibleClass_crpsKernel :
    probMomentClass 1 ℝ ⊆ kernelAdmissibleClass crpsKernel := by
  intro F hF; have : IsProbabilityMeasure F := hF.1
  have habs : Integrable (fun x : ℝ ↦ |x|) F := (memLp_one_iff_integrable.mp hF.2).norm
  have hdom : Integrable (fun x : ℝ ↦ 1 + |x|) F := (integrable_const (1 : ℝ)).add habs
  have hmeas : Measurable (fun x : ℝ ↦ Real.sqrt (crpsKernel x x)) := by
    simp_rw [crpsKernel_self]; fun_prop
  refine ⟨hF.1, hdom.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), crpsKernel_self]
  exact Real.sqrt_le_iff.mpr ⟨by linarith [abs_nonneg x], by nlinarith [sq_nonneg |x|]⟩

/-- **CRPS Kernel Bridge**: For any $F \in \mathcal{P}_1(\mathbb{R})$ and $y \in \mathbb{R}$,
$\mathrm{S}_{\mathrm{crpsKernel}}(F, y) = \int |x - y|\,F(\mathrm{d}x) -
\frac{1}{2}\int |x_1 - x_2|\,(F \otimes F)(\mathrm{d}x_1,\mathrm{d}x_2)$. -/
theorem kernelScoringRule_crpsKernel_eq {F : Measure ℝ} (hF : F ∈ probMomentClass 1 ℝ) (y : ℝ) :
    kernelScoringRule crpsKernel F y =
      (∫ x, |x - y| ∂F) - (1 / 2) * ∫ p, |p.1 - p.2| ∂(F.prod F) := by
  have : IsProbabilityMeasure F := hF.1
  have hid : Integrable (fun x : ℝ ↦ x) F := memLp_one_iff_integrable.mp hF.2
  have habs : Integrable (fun x : ℝ ↦ |x|) F := hid.norm
  have hsub_y : Integrable (fun x : ℝ ↦ |x - y|) F := (hid.sub (integrable_const y)).norm
  have h_single : ∫ x, crpsKernel x y ∂F = (∫ x, |x| ∂F) + |y| - ∫ x, |x - y| ∂F := by
    have h1 : Integrable (fun x : ℝ ↦ |x| + |y|) F := habs.add (integrable_const |y|)
    simp_rw [crpsKernel_def]
    rw [integral_sub h1 hsub_y, integral_add habs (integrable_const |y|),
      integral_const, probReal_univ, one_smul]
  have hp1 : Integrable (fun p : ℝ × ℝ ↦ |p.1|) (F.prod F) := by
    simpa using habs.mul_prod (integrable_const (1 : ℝ))
  have hp2 : Integrable (fun p : ℝ × ℝ ↦ |p.2|) (F.prod F) := by
    simpa using (integrable_const (1 : ℝ)).mul_prod habs
  have hp12 : Integrable (fun p : ℝ × ℝ ↦ |p.1| + |p.2|) (F.prod F) := hp1.add hp2
  have hp_diff : Integrable (fun p : ℝ × ℝ ↦ |p.1 - p.2|) (F.prod F) := by
    refine hp12.mono'
      (continuous_abs.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_abs]
    exact (abs_sub p.1 p.2).trans (by linarith [abs_nonneg p.2])
  have hp1_int : ∫ p, |p.1| ∂(F.prod F) = ∫ x, |x| ∂F := by
    simpa using integral_prod_mul (fun x : ℝ ↦ |x|) (fun _ : ℝ ↦ (1 : ℝ)) (μ := F) (ν := F)
  have hp2_int : ∫ p, |p.2| ∂(F.prod F) = ∫ x, |x| ∂F := by
    simpa using integral_prod_mul (fun _ : ℝ ↦ (1 : ℝ)) (fun x : ℝ ↦ |x|) (μ := F) (ν := F)
  have h_double : ∫ p, crpsKernel p.1 p.2 ∂(F.prod F) =
      2 * (∫ x, |x| ∂F) - ∫ p, |p.1 - p.2| ∂(F.prod F) := by
    simp_rw [crpsKernel_def]; rw [integral_sub hp12 hp_diff, integral_add hp1 hp2,
      hp1_int, hp2_int]; ring
  rw [kernelScoringRule_def, h_double, h_single, crpsKernel_self]; ring

/-- Cauchy–Schwarz inequality $|\rho(x_1, x_2)| \le \sqrt{\rho(x_1, x_1)} \sqrt{\rho(x_2, x_2)}$
derived directly from `IsScoringKernel ρ` via the canonical Kolmogorov feature map. -/
theorem IsScoringKernel.abs_kernel_le_sqrt_mul_sqrt {ρ : E → E → ℝ} (hρ : IsScoringKernel ρ)
    (x₁ x₂ : E) : |ρ x₁ x₂| ≤ Real.sqrt (ρ x₁ x₁) * Real.sqrt (ρ x₂ x₂) := by
  let Φ := hρ.posSemidef.kolmogorovFeature
  have hinner : ∀ a b, ⟪Φ a, Φ b⟫ = ρ a b := hρ.posSemidef.inner_kolmogorovFeature
  rw [← hinner x₁ x₂, ← (by rw [norm_eq_sqrt_real_inner, hinner] : ‖Φ x₁‖ = Real.sqrt (ρ x₁ x₁)),
    ← (by rw [norm_eq_sqrt_real_inner, hinner] : ‖Φ x₂‖ = Real.sqrt (ρ x₂ x₂))]
  exact abs_real_inner_le_norm (Φ x₁) (Φ x₂)

/-- For $F, G \in \mathcal{P}_\rho$ and any `IsScoringKernel ρ`, the kernel $(x_1, x_2) \mapsto
\rho(x_1, x_2)$ is $(F \otimes G)$-integrable without external feature-map binders. -/
theorem integrable_kernel_prod_of_isScoringKernel {ρ : E → E → ℝ} (hρ : IsScoringKernel ρ)
    {F G : Measure E} (hF : F ∈ kernelAdmissibleClass ρ) (hG : G ∈ kernelAdmissibleClass ρ) :
    Integrable (fun p : E × E ↦ ρ p.1 p.2) (F.prod G) := by
  refine (hF.2.mul_prod hG.2).mono' hρ.measurable.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs]; exact hρ.abs_kernel_le_sqrt_mul_sqrt p.1 p.2

/-- For $F \in \mathcal{P}_\rho$, $y \in E$, and any `IsScoringKernel ρ`, $x \mapsto \rho(x, y)$
is $F$-integrable without external feature-map binders. -/
theorem integrable_kernel_right_of_isScoringKernel {ρ : E → E → ℝ} (hρ : IsScoringKernel ρ)
    {F : Measure E} (hF : F ∈ kernelAdmissibleClass ρ) (y : E) :
    Integrable (fun x ↦ ρ x y) F := by
  have hx_meas : Measurable (fun x ↦ ρ x y) :=
    hρ.measurable.comp (measurable_id.prodMk measurable_const)
  refine (hF.2.mul_const (Real.sqrt (ρ y y))).mono' hx_meas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]; exact hρ.abs_kernel_le_sqrt_mul_sqrt x y

private theorem integral_pi_eval_pair {ρ : E → E → ℝ} (hρ : IsScoringKernel ρ)
    {M : Measure E} [IsProbabilityMeasure M] {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    ∫ x : Fin n → E, ρ (x i) (x j) ∂(Measure.pi fun _ ↦ M) = ∫ p, ρ p.1 p.2 ∂(M.prod M) := by
  have hmp : MeasurePreserving (fun x : Fin n → E ↦ (x i, x j)) (Measure.pi fun _ ↦ M)
      (M.prod M) := by
    refine ⟨(measurable_pi_apply i).prodMk (measurable_pi_apply j), ?_⟩
    refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
    have hpre : (fun x : Fin n → E ↦ (x i, x j)) ⁻¹' (s ×ˢ t) =
        Set.univ.pi (fun k ↦ if k = i then s else if k = j then t else Set.univ) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi]
      constructor
      · intro ⟨hxi, hxj⟩ k
        by_cases hki : k = i
        · subst hki; simp [hxi]
        · by_cases hkj : k = j
          · subst hkj; simp [hki, hxj]
          · simp [hki, hkj]
      · intro hk
        have hki := hk i
        simp only [ite_true] at hki
        have hkj := hk j
        simp only [Ne.symm hij, ite_false, ite_true] at hkj
        exact ⟨hki, hkj⟩
    rw [Measure.map_apply ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) (hs.prod ht),
      hpre, Measure.pi_pi]
    have hstep : ∀ k ∈ Finset.univ,
        M (if k = i then s else if k = j then t else Set.univ) =
          (if k = i then M s else 1) * (if k = j then M t else 1) := by
      intro k _
      by_cases hki : k = i
      · subst hki; simp [hij]
      · by_cases hkj : k = j
        · subst hkj; simp [hki]
        · simp [hki, hkj, measure_univ]
    rw [Finset.prod_congr rfl hstep, Finset.prod_mul_distrib, Finset.prod_ite_eq',
      Finset.prod_ite_eq']
    simp
  have hmap : Measure.map (fun x : Fin n → E ↦ (x i, x j)) (Measure.pi fun _ ↦ M) = M.prod M :=
    hmp.map_eq
  rw [← hmap]
  exact (integral_map hmp.measurable.aemeasurable hρ.measurable.aestronglyMeasurable).symm

private theorem measurable_kernel_comp {α : Type*} [MeasurableSpace α] {ρ : E → E → ℝ}
    (hρ : IsScoringKernel ρ) {f g : α → E} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun z ↦ ρ (f z) (g z)) := by
  simpa only [Function.comp_def, Function.uncurry_apply_pair] using
    hρ.measurable.comp (hf.prodMk hg)

private theorem integral_sum_pi_same {ρ : E → E → ℝ} (hρ : IsScoringKernel ρ)
    {M : Measure E} [IsProbabilityMeasure M] {C : ℝ} (hC : ∀ x₁ x₂, |ρ x₁ x₂| ≤ C)
    (n : ℕ) :
    ∫ x : Fin n → E, (∑ i : Fin n, ∑ j : Fin n, ρ (x i) (x j)) ∂(Measure.pi fun _ ↦ M) =
      (n : ℝ) * (∫ x, ρ x x ∂M) +
        ((n : ℝ) * (n : ℝ) - (n : ℝ)) * ∫ p, ρ p.1 p.2 ∂(M.prod M) := by
  let μM : Measure (Fin n → E) := Measure.pi fun _ ↦ M
  have hdiag_meas : Measurable (fun x : E ↦ ρ x x) :=
    measurable_kernel_comp hρ measurable_id measurable_id
  have hint_pair : ∀ i j : Fin n, Integrable (fun x : Fin n → E ↦ ρ (x i) (x j)) μM := fun i j ↦
    Integrable.of_bound (measurable_kernel_comp hρ (measurable_pi_apply i)
      (measurable_pi_apply j)).aestronglyMeasurable
      C (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hC _ _)
  rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_pair i j)]
  simp_rw [integral_finsetSum _ (fun j _ ↦ hint_pair _ j)]
  have hval : ∀ i j : Fin n, ∫ x : Fin n → E, ρ (x i) (x j) ∂μM =
      if i = j then ∫ x, ρ x x ∂M else ∫ p, ρ p.1 p.2 ∂(M.prod M) := by
    intro i j
    by_cases hij : i = j
    · subst hij; rw [ite_eq_left rfl]
      have hmp := measurePreserving_eval (fun _ : Fin n ↦ M) i
      have hm : (∫ y : E, ρ y y ∂(Measure.map (Function.eval i) μM)) =
          ∫ x : Fin n → E, ρ (Function.eval i x) (Function.eval i x) ∂μM :=
        integral_map (μ := μM) hmp.measurable.aemeasurable hdiag_meas.aestronglyMeasurable
      rw [hmp.map_eq] at hm; exact hm.symm
    · rw [ite_eq_right hij]; exact integral_pi_eval_pair hρ hij
  simp_rw [hval]
  have hstep : ∀ i : Fin n, (∑ j : Fin n,
        if i = j then ∫ x, ρ x x ∂M else ∫ p, ρ p.1 p.2 ∂(M.prod M)) =
      (∫ x, ρ x x ∂M) + ((n : ℝ) - 1) * ∫ p, ρ p.1 p.2 ∂(M.prod M) := by
    intro i
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), ite_eq_left rfl]
    have hcongr : ∀ j ∈ Finset.univ.erase i,
        (if i = j then ∫ x, ρ x x ∂M else ∫ p, ρ p.1 p.2 ∂(M.prod M)) =
          ∫ p, ρ p.1 p.2 ∂(M.prod M) := fun j hj ↦
      ite_eq_right (Ne.symm (Finset.mem_erase.mp hj).1)
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_erase_of_mem
      (Finset.mem_univ i), Finset.card_fin, nsmul_eq_mul]
    cases n with
    | zero => exact i.elim0
    | succ k =>
      have hk : ((k + 1 - 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) - 1 := by
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; ring
      rw [hk]
  simp_rw [hstep, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring

private theorem integral_prod_self_sub_two_mul_nonneg_of_bounded {ρ : E → E → ℝ}
    (hρ : IsScoringKernel ρ) {F G : Measure E} [IsProbabilityMeasure F] [IsProbabilityMeasure G]
    {C : ℝ} (hC : ∀ x₁ x₂, |ρ x₁ x₂| ≤ C) :
    0 ≤ (∫ p, ρ p.1 p.2 ∂(F.prod F)) + (∫ p, ρ p.1 p.2 ∂(G.prod G)) -
      2 * ∫ p, ρ p.1 p.2 ∂(F.prod G) := by
  have hlim : ∀ n : ℕ, 0 < n →
      0 ≤ (n : ℝ) * (n : ℝ) * ((∫ p, ρ p.1 p.2 ∂(F.prod F)) + (∫ p, ρ p.1 p.2 ∂(G.prod G)) -
          2 * ∫ p, ρ p.1 p.2 ∂(F.prod G)) +
        (n : ℝ) * ((∫ x, ρ x x ∂F) - (∫ p, ρ p.1 p.2 ∂(F.prod F)) +
          (∫ x, ρ x x ∂G) - (∫ p, ρ p.1 p.2 ∂(G.prod G))) := by
    intro n _
    let μF : Measure (Fin n → E) := Measure.pi fun _ ↦ F
    let μG : Measure (Fin n → E) := Measure.pi fun _ ↦ G
    let μFG : Measure ((Fin n → E) × (Fin n → E)) := μF.prod μG
    let S_FF : (Fin n → E) → ℝ := fun x ↦ ∑ i : Fin n, ∑ j : Fin n, ρ (x i) (x j)
    let S_GG : (Fin n → E) → ℝ := fun x ↦ ∑ i : Fin n, ∑ j : Fin n, ρ (x i) (x j)
    let S_FG : (Fin n → E) × (Fin n → E) → ℝ := fun p ↦
      ∑ i : Fin n, ∑ j : Fin n, ρ (p.1 i) (p.2 j)
    have hfn_nn : ∀ p : (Fin n → E) × (Fin n → E), 0 ≤ S_FF p.1 + S_GG p.2 - 2 * S_FG p := by
      intro p
      let x : Fin n ⊕ Fin n → E := Sum.elim p.1 p.2
      let a : Fin n ⊕ Fin n → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)
      have hquad := hρ.sum_mul_mul_nonneg Finset.univ a x
      have hquad_eq : ∑ u : Fin n ⊕ Fin n, ∑ v : Fin n ⊕ Fin n, a u * a v * ρ (x u) (x v) =
          S_FF p.1 + S_GG p.2 - 2 * S_FG p := by
        simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, S_FF, S_GG, S_FG, a, x,
          one_mul, neg_mul, mul_one, neg_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
        have hcross : ∑ x_1 : Fin n, ∑ a₁ : Fin n, ρ (p.2 x_1) (p.1 a₁) =
            ∑ i : Fin n, ∑ j : Fin n, ρ (p.1 i) (p.2 j) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦
            Finset.sum_congr rfl fun i _ ↦ hρ.symm (p.2 i) (p.1 j)
        rw [hcross]; ring
      rw [← hquad_eq]; exact hquad
    have hint_pair_FF : ∀ i j : Fin n,
        Integrable (fun p : (Fin n → E) × (Fin n → E) ↦ ρ (p.1 i) (p.1 j)) μFG := fun i j ↦
      Integrable.of_bound
        (measurable_kernel_comp hρ ((measurable_pi_apply i).comp measurable_fst)
          ((measurable_pi_apply j).comp measurable_fst)).aestronglyMeasurable
        C (Filter.Eventually.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact hC _ _)
    have hint_pair_GG : ∀ i j : Fin n,
        Integrable (fun p : (Fin n → E) × (Fin n → E) ↦ ρ (p.2 i) (p.2 j)) μFG := fun i j ↦
      Integrable.of_bound
        (measurable_kernel_comp hρ ((measurable_pi_apply i).comp measurable_snd)
          ((measurable_pi_apply j).comp measurable_snd)).aestronglyMeasurable
        C (Filter.Eventually.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact hC _ _)
    have hint_pair_FG : ∀ i j : Fin n,
        Integrable (fun p : (Fin n → E) × (Fin n → E) ↦ ρ (p.1 i) (p.2 j)) μFG := fun i j ↦
      Integrable.of_bound
        (measurable_kernel_comp hρ ((measurable_pi_apply i).comp measurable_fst)
          ((measurable_pi_apply j).comp measurable_snd)).aestronglyMeasurable
        C (Filter.Eventually.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact hC _ _)
    have hint1 : Integrable (fun p : (Fin n → E) × (Fin n → E) ↦ S_FF p.1) μFG :=
      integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_pair_FF i j
    have hint2 : Integrable (fun p : (Fin n → E) × (Fin n → E) ↦ S_GG p.2) μFG :=
      integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_pair_GG i j
    have hint3 : Integrable S_FG μFG :=
      integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_pair_FG i j
    have hint_tot : 0 ≤ (∫ p, (S_FF p.1 + S_GG p.2) ∂μFG) - ∫ p, 2 * S_FG p ∂μFG := by
      have hsub := integral_sub (hint1.add hint2) (hint3.const_mul 2)
      exact hsub ▸ integral_nonneg hfn_nn
    rw [integral_add hint1 hint2, integral_const_mul, integral_fun_fst (μ := μF) (ν := μG) S_FF,
      integral_fun_snd (μ := μF) (ν := μG) S_GG] at hint_tot
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at hint_tot
    have hsum_FF := integral_sum_pi_same hρ (M := F) hC n
    have hsum_GG := integral_sum_pi_same hρ (M := G) hC n
    have hsum_FG : ∫ p, S_FG p ∂μFG = (n : ℝ) * (n : ℝ) * ∫ p, ρ p.1 p.2 ∂(F.prod G) := by
      rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_pair_FG i j)]
      simp_rw [integral_finsetSum _ (fun j _ ↦ hint_pair_FG _ j)]
      have hval_FG : ∀ i j : Fin n, ∫ p, ρ (p.1 i) (p.2 j) ∂μFG = ∫ p, ρ p.1 p.2 ∂(F.prod G) := by
        intro i j
        have hmp := (measurePreserving_eval (fun _ : Fin n ↦ F) i).prod
          (measurePreserving_eval (fun _ : Fin n ↦ G) j)
        have hm : ∫ y : E × E, ρ y.1 y.2 ∂(Measure.map
            (Prod.map (Function.eval i) (Function.eval j)) μFG) =
            ∫ p : (Fin n → E) × (Fin n → E), ρ (p.1 i) (p.2 j) ∂μFG :=
          integral_map (μ := μFG) hmp.measurable.aemeasurable hρ.measurable.aestronglyMeasurable
        rw [hmp.map_eq] at hm; exact hm.symm
      simp_rw [hval_FG, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
    dsimp only [S_FF, S_GG] at hint_tot
    rw [hsum_FF, hsum_GG, hsum_FG] at hint_tot; linarith
  have hdiv : ∀ n : ℕ, 0 < n →
      0 ≤ ((∫ p, ρ p.1 p.2 ∂(F.prod F)) + (∫ p, ρ p.1 p.2 ∂(G.prod G)) -
          2 * ∫ p, ρ p.1 p.2 ∂(F.prod G)) +
        ((∫ x, ρ x x ∂F) - (∫ p, ρ p.1 p.2 ∂(F.prod F)) +
          (∫ x, ρ x x ∂G) - (∫ p, ρ p.1 p.2 ∂(G.prod G))) / (n : ℝ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have h1 := div_nonneg (hlim n hn) (mul_nonneg hn_pos.le hn_pos.le)
    have heq : (((n : ℝ) * (n : ℝ) * ((∫ p, ρ p.1 p.2 ∂(F.prod F)) +
          (∫ p, ρ p.1 p.2 ∂(G.prod G)) - 2 * ∫ p, ρ p.1 p.2 ∂(F.prod G)) +
        (n : ℝ) * ((∫ x, ρ x x ∂F) - (∫ p, ρ p.1 p.2 ∂(F.prod F)) +
          (∫ x, ρ x x ∂G) - (∫ p, ρ p.1 p.2 ∂(G.prod G)))) / ((n : ℝ) * (n : ℝ))) =
        ((∫ p, ρ p.1 p.2 ∂(F.prod F)) + (∫ p, ρ p.1 p.2 ∂(G.prod G)) -
          2 * ∫ p, ρ p.1 p.2 ∂(F.prod G)) +
        ((∫ x, ρ x x ∂F) - (∫ p, ρ p.1 p.2 ∂(F.prod F)) +
          (∫ x, ρ x x ∂G) - (∫ p, ρ p.1 p.2 ∂(G.prod G))) / (n : ℝ) := by
      field_simp [hn_pos.ne']
    rwa [heq] at h1
  let A : ℝ := (∫ p, ρ p.1 p.2 ∂(F.prod F)) + (∫ p, ρ p.1 p.2 ∂(G.prod G)) -
    2 * ∫ p, ρ p.1 p.2 ∂(F.prod G)
  let B : ℝ := (∫ x, ρ x x ∂F) - (∫ p, ρ p.1 p.2 ∂(F.prod F)) +
    (∫ x, ρ x x ∂G) - (∫ p, ρ p.1 p.2 ∂(G.prod G))
  have htend : Tendsto (fun n : ℕ ↦ A + B / (n : ℝ)) atTop (𝓝 A) := by
    have h := (tendsto_const_nhds (x := A)).add
      ((tendsto_const_nhds (x := B)).div_atTop tendsto_natCast_atTop_atTop)
    rwa [add_zero] at h
  exact ge_of_tendsto htend (eventually_atTop.mpr ⟨1, fun n hn ↦ hdiv n hn⟩)

private theorem measurableSet_trunc_pair {ρ : E → E → ℝ} (hρ : IsScoringKernel ρ) (R : ℝ) :
    MeasurableSet {p : E × E | Real.sqrt (ρ p.1 p.1) ≤ R ∧ Real.sqrt (ρ p.2 p.2) ≤ R} := by
  have hdiag_meas : Measurable (fun x ↦ Real.sqrt (ρ x x)) :=
    Real.continuous_sqrt.measurable.comp (hρ.measurable.comp (measurable_id.prodMk measurable_id))
  exact (measurableSet_le (hdiag_meas.comp measurable_fst) measurable_const).inter
    (measurableSet_le (hdiag_meas.comp measurable_snd) measurable_const)

private theorem isScoringKernel_restrict_trunc {ρ : E → E → ℝ} (hρ : IsScoringKernel ρ) (R : ℝ) :
    let ρR : E → E → ℝ := fun x y ↦
      if Real.sqrt (ρ x x) ≤ R ∧ Real.sqrt (ρ y y) ≤ R then ρ x y else 0
    IsScoringKernel ρR := by
  intro ρR
  refine ⟨Measurable.ite (measurableSet_trunc_pair hρ R) hρ.measurable measurable_const,
    fun x₁ x₂ ↦ ?_, ⟨?_, fun c ↦ ?_⟩⟩
  · dsimp only [ρR]
    by_cases h : Real.sqrt (ρ x₁ x₁) ≤ R ∧ Real.sqrt (ρ x₂ x₂) ≤ R
    · rw [ite_eq_left h, ite_eq_left ⟨h.2, h.1⟩, hρ.symm]
    · rw [ite_eq_right h, ite_eq_right (fun hc : _ ∧ _ ↦ h ⟨hc.2, hc.1⟩)]
  · ext x₁ x₂; change ρR x₂ x₁ = ρR x₁ x₂; dsimp only [ρR]
    by_cases h : Real.sqrt (ρ x₁ x₁) ≤ R ∧ Real.sqrt (ρ x₂ x₂) ≤ R
    · rw [ite_eq_left h, ite_eq_left ⟨h.2, h.1⟩, hρ.symm]
    · rw [ite_eq_right h, ite_eq_right (fun hc : _ ∧ _ ↦ h ⟨hc.2, hc.1⟩)]
  · let c' : E →₀ ℝ := c.filter (fun x ↦ Real.sqrt (ρ x x) ≤ R)
    have hquad : (c.sum fun i ci ↦ c.sum fun j cj ↦ star ci * ρR i j * cj) =
        c'.sum fun i ci ↦ c'.sum fun j cj ↦ star ci * ρ i j * cj := by
      simp only [Finsupp.sum, c', Finsupp.support_filter, Finset.sum_filter, ρR]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : Real.sqrt (ρ i i) ≤ R
      · simp only [hi, ite_true]
        exact Finset.sum_congr rfl fun j _ ↦
          by by_cases hj : Real.sqrt (ρ j j) ≤ R <;> simp [hi, hj]
      · simp only [hi, false_and, ite_false, mul_zero, zero_mul, Finset.sum_const_zero]
    rw [hquad]; exact hρ.posSemidef.2 c'

/-- Fundamental MMD quadratic nonnegativity directly from `IsScoringKernel ρ` for all
$F, G \in \mathcal{P}_\rho$ (without external feature-map binders). -/
theorem integral_prod_self_sub_two_mul_nonneg_of_isScoringKernel {ρ : E → E → ℝ}
    (hρ : IsScoringKernel ρ) {F G : Measure E} (hF : F ∈ kernelAdmissibleClass ρ)
    (hG : G ∈ kernelAdmissibleClass ρ) :
    0 ≤ (∫ p, ρ p.1 p.2 ∂(F.prod F)) + (∫ p, ρ p.1 p.2 ∂(G.prod G)) -
      2 * ∫ p, ρ p.1 p.2 ∂(F.prod G) := by
  have : IsProbabilityMeasure F := hF.1; have : IsProbabilityMeasure G := hG.1
  let ρn : ℕ → E → E → ℝ := fun n x y ↦
    if Real.sqrt (ρ x x) ≤ (n : ℝ) ∧ Real.sqrt (ρ y y) ≤ (n : ℝ) then ρ x y else 0
  have hbound : ∀ (n : ℕ) (x y : E), |ρn n x y| ≤ (n : ℝ) ^ 2 := fun n x y ↦ by
    dsimp only [ρn]; split_ifs with h
    · exact (hρ.abs_kernel_le_sqrt_mul_sqrt x y).trans
        (by nlinarith [Real.sqrt_nonneg (ρ x x), Real.sqrt_nonneg (ρ y y), h.1, h.2])
    · rw [abs_zero]; positivity
  have htrunc_nn : ∀ n : ℕ, 0 ≤ (∫ p, ρn n p.1 p.2 ∂(F.prod F)) +
      (∫ p, ρn n p.1 p.2 ∂(G.prod G)) - 2 * ∫ p, ρn n p.1 p.2 ∂(F.prod G) := fun n ↦
    integral_prod_self_sub_two_mul_nonneg_of_bounded (isScoringKernel_restrict_trunc hρ (n : ℝ))
      (hbound n)
  have htend_prod : ∀ {M N : Measure E}, M ∈ kernelAdmissibleClass ρ → N ∈ kernelAdmissibleClass ρ →
      Tendsto (fun n : ℕ ↦ ∫ p, ρn n p.1 p.2 ∂(M.prod N)) atTop
        (𝓝 (∫ p, ρ p.1 p.2 ∂(M.prod N))) := by
    intro M N hM hN
    refine tendsto_integral_of_dominated_convergence (fun p : E × E ↦ Real.sqrt (ρ p.1 p.1) *
        Real.sqrt (ρ p.2 p.2)) (fun n ↦ (Measurable.ite (measurableSet_trunc_pair hρ (n : ℝ))
        hρ.measurable measurable_const).aestronglyMeasurable) (hM.2.mul_prod hN.2)
        (fun n ↦ Filter.Eventually.of_forall fun p ↦ ?_) (Filter.Eventually.of_forall fun p ↦ ?_)
    · rw [Real.norm_eq_abs]; dsimp only [ρn]; split_ifs
      · exact hρ.abs_kernel_le_sqrt_mul_sqrt p.1 p.2
      · rw [abs_zero]; positivity
    · obtain ⟨n, hn⟩ := exists_nat_ge (max (Real.sqrt (ρ p.1 p.1)) (Real.sqrt (ρ p.2 p.2)))
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨n, fun k hk ↦ ?_⟩)
      have hk' : Real.sqrt (ρ p.1 p.1) ≤ (k : ℝ) ∧ Real.sqrt (ρ p.2 p.2) ≤ (k : ℝ) :=
        ⟨(le_max_left _ _).trans (hn.trans (Nat.cast_le.mpr hk)),
          (le_max_right _ _).trans (hn.trans (Nat.cast_le.mpr hk))⟩
      dsimp only [ρn]; exact (ite_eq_left hk').symm
  exact ge_of_tendsto (((htend_prod hF hF).add (htend_prod hG hG)).sub
    ((htend_prod hF hG).const_mul 2)) (Eventually.of_forall htrunc_nn)

/-- Nonnegativity of `kernelScoringRule ρ F y` for any `IsScoringKernel ρ`,
$F \in \mathcal{P}_\rho$, and $y \in E$, proved directly without external feature-map binders. -/
theorem kernelScoringRule_nonneg_of_isScoringKernel {ρ : E → E → ℝ} (hρ : IsScoringKernel ρ)
    {F : Measure E} (hF : F ∈ kernelAdmissibleClass ρ) (y : E) :
    0 ≤ kernelScoringRule ρ F y := by
  have hG := dirac_mem_kernelAdmissibleClass hρ y
  have hnn := integral_prod_self_sub_two_mul_nonneg_of_isScoringKernel hρ hF hG
  have hGG : ∫ p : E × E, ρ p.1 p.2 ∂((Measure.dirac y).prod (Measure.dirac y)) = ρ y y := by
    rw [Measure.dirac_prod_dirac]
    exact integral_dirac' (fun p : E × E ↦ ρ p.1 p.2) (y, y) hρ.measurable.stronglyMeasurable
  have hFG : ∫ p : E × E, ρ p.1 p.2 ∂(F.prod (Measure.dirac y)) = ∫ x, ρ x y ∂F := by
    have : IsProbabilityMeasure F := hF.1
    rw [integral_prod (fun p : E × E ↦ ρ p.1 p.2)
      (integrable_kernel_prod_of_isScoringKernel hρ hF hG)]
    congr 1 with x
    exact integral_dirac' (fun u ↦ ρ x u) y
      (hρ.measurable.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable
  rw [hGG, hFG] at hnn; rw [kernelScoringRule_def]; linarith

/-- For $F, G \in \mathcal{P}_\rho$ and any `IsScoringKernel ρ` with $y \mapsto \rho(y, y)$
$G$-integrable, `kernelScoringRule ρ F` is $G$-integrable without external feature-map binders. -/
theorem integrable_kernelScoringRule_of_isScoringKernel {ρ : E → E → ℝ} (hρ : IsScoringKernel ρ)
    {F G : Measure E} (hF : F ∈ kernelAdmissibleClass ρ) (hG : G ∈ kernelAdmissibleClass ρ)
    (hG_diag : Integrable (fun y ↦ ρ y y) G) :
    Integrable (kernelScoringRule ρ F) G := by
  have : IsProbabilityMeasure F := hF.1; have : IsProbabilityMeasure G := hG.1
  have hint_prod : Integrable (fun y ↦ ∫ x, ρ x y ∂F) G :=
    (integrable_kernel_prod_of_isScoringKernel hρ hF hG).integral_prod_right
  have hpt : kernelScoringRule ρ F = fun y ↦
      (1 / 2) * (∫ p, ρ p.1 p.2 ∂(F.prod F)) + (1 / 2) * ρ y y - ∫ x, ρ x y ∂F := by
    ext y; rw [kernelScoringRule_def]
  rw [hpt]; exact ((integrable_const _).add (hG_diag.const_mul (1 / 2))).sub hint_prod

/-- For $F, G \in \mathcal{P}_\rho$ and any `IsScoringKernel ρ`, the score difference
$y \mapsto \mathrm{S}_\rho(F, y) - \mathrm{S}_\rho(G, y)$ is $G$-integrable and nonnegative. -/
theorem integral_kernelScoringRule_sub_nonneg_of_isScoringKernel {ρ : E → E → ℝ}
    (hρ : IsScoringKernel ρ) {F G : Measure E} (hF : F ∈ kernelAdmissibleClass ρ)
    (hG : G ∈ kernelAdmissibleClass ρ) :
    0 ≤ ∫ y, (kernelScoringRule ρ F y - kernelScoringRule ρ G y) ∂G := by
  have : IsProbabilityMeasure F := hF.1; have : IsProbabilityMeasure G := hG.1
  have hint_F : Integrable (fun y ↦ ∫ x, ρ x y ∂F) G :=
    (integrable_kernel_prod_of_isScoringKernel hρ hF hG).integral_prod_right
  have hint_G : Integrable (fun y ↦ ∫ x, ρ x y ∂G) G :=
    (integrable_kernel_prod_of_isScoringKernel hρ hG hG).integral_prod_right
  let c : ℝ := (1 / 2) * (∫ p, ρ p.1 p.2 ∂(F.prod F)) -
    (1 / 2) * (∫ p, ρ p.1 p.2 ∂(G.prod G))
  let diff : E → ℝ := fun y ↦ (∫ x, ρ x y ∂F) - ∫ x, ρ x y ∂G
  have hpt : (fun y : E ↦ kernelScoringRule ρ F y - kernelScoringRule ρ G y) =
      fun y ↦ c - diff y :=
    funext fun y ↦ by rw [kernelScoringRule_def, kernelScoringRule_def]; ring
  have hint_diff : Integrable diff G := hint_F.sub hint_G
  rw [hpt, integral_sub (integrable_const c) hint_diff, integral_const, probReal_univ, one_smul]
  have hFG_swap : ∫ y, (∫ x, ρ x y ∂F) ∂G = ∫ p, ρ p.1 p.2 ∂(F.prod G) :=
    (integral_prod_symm _ (integrable_kernel_prod_of_isScoringKernel hρ hF hG)).symm
  have hGG_swap : ∫ y, (∫ x, ρ x y ∂G) ∂G = ∫ p, ρ p.1 p.2 ∂(G.prod G) :=
    (integral_prod_symm _ (integrable_kernel_prod_of_isScoringKernel hρ hG hG)).symm
  have hdiff_int : ∫ y, diff y ∂G =
      (∫ p, ρ p.1 p.2 ∂(F.prod G)) - ∫ p, ρ p.1 p.2 ∂(G.prod G) := by
    dsimp only [diff]; rw [integral_sub hint_F hint_G, hFG_swap, hGG_swap]
  rw [hdiff_int]
  have hnn := integral_prod_self_sub_two_mul_nonneg_of_isScoringKernel hρ hF hG
  dsimp only [c] at *; linarith

/-- **Expected Kernel Score Inequality** directly from `IsScoringKernel ρ`:
$\mathbb{E}_G[\mathrm{S}_\rho(G, Y)] \le \mathbb{E}_G[\mathrm{S}_\rho(F, Y)]$ for all
$F, G \in \mathcal{P}_\rho$ with $y \mapsto \rho(y, y)$ integrable under $G$ (without external
feature-map binders). -/
theorem expectedScore_kernelScoringRule_self_le_of_isScoringKernel {ρ : E → E → ℝ}
    (hρ : IsScoringKernel ρ) {F G : Measure E} (hF : F ∈ kernelAdmissibleClass ρ)
    (hG : G ∈ kernelAdmissibleClass ρ) (hG_diag : Integrable (fun y ↦ ρ y y) G) :
    expectedScore (kernelScoringRule ρ) G G ≤ expectedScore (kernelScoringRule ρ) F G := by
  have hintF := integrable_kernelScoringRule_of_isScoringKernel hρ hF hG hG_diag
  have hintG := integrable_kernelScoringRule_of_isScoringKernel hρ hG hG hG_diag
  have hnn := integral_kernelScoringRule_sub_nonneg_of_isScoringKernel hρ hF hG
  rw [integral_sub hintF hintG] at hnn; rw [expectedScore_def, expectedScore_def]; linarith

/-- **Propriety of Kernel Scoring Rules Directly from `IsScoringKernel`**:
for any scoring kernel `ρ` and any class $\mathcal{F} \subseteq \mathcal{P}_\rho$ on which
the kernel diagonal $y \mapsto \rho(y, y)$ is integrable, `kernelScoringRule ρ` is proper on
$\mathcal{F}$. -/
theorem isProperScoringRule_kernelScoringRule_of_isScoringKernel {ρ : E → E → ℝ}
    (hρ : IsScoringKernel ρ) {ℱ : Set (Measure E)} (hsub : ℱ ⊆ kernelAdmissibleClass ρ)
    (hdiag : ∀ G ∈ ℱ, Integrable (fun y ↦ ρ y y) G) :
    IsProperScoringRule (kernelScoringRule ρ) ℱ :=
  ⟨fun _ hF _ hG ↦
      integrable_kernelScoringRule_of_isScoringKernel hρ (hsub hF) (hsub hG) (hdiag _ hG),
    fun _ hF _ hG ↦
      expectedScore_kernelScoringRule_self_le_of_isScoringKernel hρ (hsub hF) (hsub hG)
        (hdiag _ hG)⟩

/-- When a scoring kernel `ρ` has bounded diagonal ($\rho(x, x) \le C$ for all $x$),
`kernelScoringRule ρ` is proper on the entire admissible class $\mathcal{P}_\rho$ directly from
`IsScoringKernel ρ`. -/
theorem isProperScoringRule_kernelScoringRule_of_diag_bdd_of_isScoringKernel {ρ : E → E → ℝ}
    (hρ : IsScoringKernel ρ) {C : ℝ} (hC : ∀ x, ρ x x ≤ C) :
    IsProperScoringRule (kernelScoringRule ρ) (kernelAdmissibleClass ρ) := by
  refine isProperScoringRule_kernelScoringRule_of_isScoringKernel hρ Subset.rfl (fun G hG ↦ ?_)
  have : IsProbabilityMeasure G := hG.1
  have hmeas : Measurable (fun y ↦ ρ y y) :=
    hρ.measurable.comp (measurable_id.prodMk measurable_id)
  refine (integrable_const (|C|)).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards with y
  rw [Real.norm_eq_abs, abs_of_nonneg (hρ.diag_nonneg y)]
  exact (hC y).trans (le_abs_self C)

end KernelScoringRules

/-!
### Section 3 (Proposition 3) & Appendix C.2: RKHS Kernel Mean Embedding and Series Representation
-/

section RKHSRepresentation

variable {E H : Type*} [MeasurableSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The RKHS kernel mean embedding $\Psi_\rho(F) = \int \Phi(x)\,F(\mathrm{d}x) \in H$ associated
with a feature map $\Phi : E \to H$. -/
noncomputable def kernelMeanEmbedding (Φ : E → H) (F : Measure E) : H := ∫ x, Φ x ∂F

omit [CompleteSpace H] in
/-- Unfolding lemma for `kernelMeanEmbedding`. -/
theorem kernelMeanEmbedding_def (Φ : E → H) (F : Measure E) :
    kernelMeanEmbedding Φ F = ∫ x, Φ x ∂F := by rfl

/-- The kernel mean embedding of a Dirac measure $\delta_y$ is the feature vector $\Phi(y)$. -/
theorem kernelMeanEmbedding_dirac {Φ : E → H} (hΦ : StronglyMeasurable Φ) (y : E) :
    kernelMeanEmbedding Φ (Measure.dirac y) = Φ y :=
  integral_dirac' Φ y hΦ

omit [MeasurableSpace E] [CompleteSpace H] in
private theorem norm_feature_eq_sqrt {ρ : E → E → ℝ} {Φ : E → H}
    (hρ : ∀ x₁ x₂, ⟪Φ x₁, Φ x₂⟫ = ρ x₁ x₂) (x : E) :
    ‖Φ x‖ = Real.sqrt (ρ x x) := by
  rw [norm_eq_sqrt_real_inner, hρ]

omit [CompleteSpace H] in
/-- A strongly measurable feature map $\Phi : E \to H$ realizing $\rho$ is Bochner integrable with
respect to every measure $F \in \mathcal{P}_\rho$. -/
theorem integrable_feature_of_mem_kernelAdmissibleClass {ρ : E → E → ℝ} {Φ : E → H}
    (hΦ : StronglyMeasurable Φ) (hρ : ∀ x₁ x₂, ⟪Φ x₁, Φ x₂⟫ = ρ x₁ x₂)
    {F : Measure E} (hF : F ∈ kernelAdmissibleClass ρ) :
    Integrable Φ F := by
  rw [← integrable_norm_iff hΦ.aestronglyMeasurable]
  simpa [norm_feature_eq_sqrt hρ] using hF.2

omit [CompleteSpace H] in
/-- For $F \in \mathcal{P}_\rho$ and $v \in H$, the linear functional $x \mapsto \langle \Phi(x),
v \rangle$ is $F$-integrable. -/
theorem integrable_inner_feature {ρ : E → E → ℝ} {Φ : E → H}
    (hΦ : StronglyMeasurable Φ) (hρ : ∀ x₁ x₂, ⟪Φ x₁, Φ x₂⟫ = ρ x₁ x₂)
    {F : Measure E} (hF : F ∈ kernelAdmissibleClass ρ) (v : H) :
    Integrable (fun x ↦ ⟪Φ x, v⟫) F := by
  have h := (innerSL ℝ v).integrable_comp
    (integrable_feature_of_mem_kernelAdmissibleClass hΦ hρ hF)
  simpa [real_inner_comm] using h

/-- Reproducing inner-product identity $\langle \Psi_\rho(F), v \rangle = \int \langle \Phi(x),
v \rangle\,F(\mathrm{d}x)$ for $F \in \mathcal{P}_\rho$ and $v \in H$. -/
theorem inner_kernelMeanEmbedding_left {ρ : E → E → ℝ} {Φ : E → H}
    (hΦ : StronglyMeasurable Φ) (hρ : ∀ x₁ x₂, ⟪Φ x₁, Φ x₂⟫ = ρ x₁ x₂)
    {F : Measure E} (hF : F ∈ kernelAdmissibleClass ρ) (v : H) :
    ⟪kernelMeanEmbedding Φ F, v⟫ = ∫ x, ⟪Φ x, v⟫ ∂F := by
  have h := (innerSL ℝ v).integral_comp_comm
    (integrable_feature_of_mem_kernelAdmissibleClass hΦ hρ hF)
  simpa [kernelMeanEmbedding_def, real_inner_comm] using h.symm

/-- Symmetric reproducing inner-product identity $\langle v, \Psi_\rho(F) \rangle =
\int \langle v, \Phi(x) \rangle\,F(\mathrm{d}x)$ for $F \in \mathcal{P}_\rho$ and $v \in H$. -/
theorem inner_kernelMeanEmbedding_right {ρ : E → E → ℝ} {Φ : E → H}
    (hΦ : StronglyMeasurable Φ) (hρ : ∀ x₁ x₂, ⟪Φ x₁, Φ x₂⟫ = ρ x₁ x₂)
    {F : Measure E} (hF : F ∈ kernelAdmissibleClass ρ) (v : H) :
    ⟪v, kernelMeanEmbedding Φ F⟫ = ∫ x, ⟪v, Φ x⟫ ∂F := by
  have h := (innerSL ℝ v).integral_comp_comm
    (integrable_feature_of_mem_kernelAdmissibleClass hΦ hρ hF)
  simpa [kernelMeanEmbedding_def] using h.symm

/-- **Reproducing Expectation Identity**:
For $F \in \mathcal{P}_\rho$, $y \in E$, and $v \in H$, with $T_v(x) = \langle \Phi(x), v \rangle$,
$\langle \Psi_\rho(F) - \Psi_\rho(\delta_y), v \rangle = \int T_v(x)\,F(\mathrm{d}x) - T_v(y)$. -/
theorem inner_kernelMeanEmbedding_sub_dirac {ρ : E → E → ℝ} {Φ : E → H}
    (hΦ : StronglyMeasurable Φ) (hρ : ∀ x₁ x₂, ⟪Φ x₁, Φ x₂⟫ = ρ x₁ x₂)
    {F : Measure E} (hF : F ∈ kernelAdmissibleClass ρ) (y : E) (v : H) :
    ⟪kernelMeanEmbedding Φ F - kernelMeanEmbedding Φ (Measure.dirac y), v⟫ =
      (∫ x, ⟪Φ x, v⟫ ∂F) - ⟪Φ y, v⟫ := by
  rw [inner_sub_left, inner_kernelMeanEmbedding_left hΦ hρ hF v, kernelMeanEmbedding_dirac hΦ y]

/-- Squared reproducing expectation identity connecting
$\langle \Psi_\rho(F) - \Psi_\rho(\delta_y), v \rangle^2$ to the transformed univariate squared
error `transformScoringRule univariateSE`. -/
theorem sq_inner_kernelMeanEmbedding_sub_dirac_eq_transformScoringRule {ρ : E → E → ℝ} {Φ : E → H}
    (hΦ : StronglyMeasurable Φ) (hρ : ∀ x₁ x₂, ⟪Φ x₁, Φ x₂⟫ = ρ x₁ x₂)
    {F : Measure E} (hF : F ∈ kernelAdmissibleClass ρ) (y : E) (v : H) :
    ⟪kernelMeanEmbedding Φ F - kernelMeanEmbedding Φ (Measure.dirac y), v⟫ ^ 2 =
      transformScoringRule univariateSE (fun x ↦ ⟪Φ x, v⟫) F y := by
  have hmeas : Measurable (fun x ↦ ⟪Φ x, v⟫) := by
    have hsm : StronglyMeasurable (fun x ↦ ⟪v, Φ x⟫) :=
      (innerSL ℝ v).continuous.comp_stronglyMeasurable hΦ
    simpa [real_inner_comm] using hsm.measurable
  have hmap : ∫ u, u ∂(F.map (fun x ↦ ⟪Φ x, v⟫)) = ∫ x, ⟪Φ x, v⟫ ∂F :=
    integral_map hmeas.aemeasurable
      (aestronglyMeasurable_id : AEStronglyMeasurable (fun u : ℝ ↦ u) _)
  rw [inner_kernelMeanEmbedding_sub_dirac hΦ hρ hF y v, transformScoringRule_apply,
    univariateSE_apply, mean1D_def, hmap]

/-- For $F \in \mathcal{P}_\rho$ and $y \in E$, $x \mapsto \rho(x, y)$ is $F$-integrable and
$\int \rho(x, y)\,F(\mathrm{d}x) = \langle \Psi_\rho(F), \Phi(y) \rangle$. -/
theorem integral_kernel_right_eq_inner_kernelMeanEmbedding {ρ : E → E → ℝ} {Φ : E → H}
    (hΦ : StronglyMeasurable Φ) (hρ : ∀ x₁ x₂, ⟪Φ x₁, Φ x₂⟫ = ρ x₁ x₂)
    {F : Measure E} (hF : F ∈ kernelAdmissibleClass ρ) (y : E) :
    ∫ x, ρ x y ∂F = ⟪kernelMeanEmbedding Φ F, Φ y⟫ := by
  rw [inner_kernelMeanEmbedding_left hΦ hρ hF (Φ y)]
  congr 1 with x; exact (hρ x y).symm

omit [CompleteSpace H] in
/-- For $F, G \in \mathcal{P}_\rho$, the kernel $(x_1, x_2) \mapsto \rho(x_1, x_2)$ is integrable
on the product space $(E \times E, F \otimes G)$. -/
theorem integrable_kernel_prod {ρ : E → E → ℝ} {Φ : E → H}
    (hΦ : StronglyMeasurable Φ) (hρ : ∀ x₁ x₂, ⟪Φ x₁, Φ x₂⟫ = ρ x₁ x₂)
    {F G : Measure E} (hF : F ∈ kernelAdmissibleClass ρ) (hG : G ∈ kernelAdmissibleClass ρ) :
    Integrable (fun p : E × E ↦ ρ p.1 p.2) (F.prod G) := by
  have hprod_int : Integrable (fun p : E × E ↦ Real.sqrt (ρ p.1 p.1) * Real.sqrt (ρ p.2 p.2))
      (F.prod G) := hF.2.mul_prod hG.2
  have hsm : StronglyMeasurable (fun p : E × E ↦ ρ p.1 p.2) := by
    simpa [hρ] using StronglyMeasurable.inner (𝕜 := ℝ)
      (hΦ.comp_measurable measurable_fst) (hΦ.comp_measurable measurable_snd)
  refine hprod_int.mono' hsm.aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs, ← hρ p.1 p.2, ← norm_feature_eq_sqrt hρ p.1, ← norm_feature_eq_sqrt hρ p.2]
  exact abs_real_inner_le_norm (Φ p.1) (Φ p.2)

/-- Double-integral identity $\int \rho(x_1, x_2)\,(F \otimes G)(\mathrm{d}x_1,\mathrm{d}x_2) =
\langle \Psi_\rho(F), \Psi_\rho(G) \rangle$ for $F, G \in \mathcal{P}_\rho$. -/
theorem integral_kernel_prod_eq_inner_kernelMeanEmbedding {ρ : E → E → ℝ} {Φ : E → H}
    (hΦ : StronglyMeasurable Φ) (hρ : ∀ x₁ x₂, ⟪Φ x₁, Φ x₂⟫ = ρ x₁ x₂)
    {F G : Measure E} (hF : F ∈ kernelAdmissibleClass ρ) (hG : G ∈ kernelAdmissibleClass ρ) :
    ∫ p, ρ p.1 p.2 ∂(F.prod G) = ⟪kernelMeanEmbedding Φ F, kernelMeanEmbedding Φ G⟫ := by
  have : IsProbabilityMeasure F := hF.1; have : IsProbabilityMeasure G := hG.1
  rw [integral_prod (fun p : E × E ↦ ρ p.1 p.2) (integrable_kernel_prod hΦ hρ hF hG),
    inner_kernelMeanEmbedding_left hΦ hρ hF (kernelMeanEmbedding Φ G)]
  congr 1 with x₁
  rw [inner_kernelMeanEmbedding_right hΦ hρ hG (Φ x₁)]
  congr 1 with x₂; exact (hρ x₁ x₂).symm

/-- **RKHS Norm Representation of Kernel Scoring Rules**:
For $F \in \mathcal{P}_\rho$ and $y \in E$,
$\mathrm{S}_\rho(F, y) = \frac{1}{2}\|\Psi_\rho(F) - \Psi_\rho(\delta_y)\|_H^2$. -/
theorem kernelScoringRule_eq_half_norm_kernelMeanEmbedding_sub_sq {ρ : E → E → ℝ} {Φ : E → H}
    (hΦ : StronglyMeasurable Φ) (hρ : ∀ x₁ x₂, ⟪Φ x₁, Φ x₂⟫ = ρ x₁ x₂)
    {F : Measure E} (hF : F ∈ kernelAdmissibleClass ρ) (y : E) :
    kernelScoringRule ρ F y =
      (1 / 2) * ‖kernelMeanEmbedding Φ F - kernelMeanEmbedding Φ (Measure.dirac y)‖ ^ 2 := by
  rw [kernelScoringRule_def, integral_kernel_prod_eq_inner_kernelMeanEmbedding hΦ hρ hF hF,
    integral_kernel_right_eq_inner_kernelMeanEmbedding hΦ hρ hF y,
    kernelMeanEmbedding_dirac hΦ y, ← hρ y y,
    norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  ring

/-- For $F, G \in \mathcal{P}_\rho$, the score difference $y \mapsto \mathrm{S}_\rho(F, y) -
\mathrm{S}_\rho(G, y)$ is $G$-integrable and its $G$-integral equals
$\frac{1}{2}\|\Psi_\rho(F) - \Psi_\rho(G)\|_H^2$. -/
theorem integral_kernelScoringRule_sub {ρ : E → E → ℝ} {Φ : E → H}
    (hΦ : StronglyMeasurable Φ) (hρ : ∀ x₁ x₂, ⟪Φ x₁, Φ x₂⟫ = ρ x₁ x₂)
    {F G : Measure E} (hF : F ∈ kernelAdmissibleClass ρ) (hG : G ∈ kernelAdmissibleClass ρ) :
    ∫ y, (kernelScoringRule ρ F y - kernelScoringRule ρ G y) ∂G =
      (1 / 2) * ‖kernelMeanEmbedding Φ F - kernelMeanEmbedding Φ G‖ ^ 2 := by
  have : IsProbabilityMeasure G := hG.1
  have hpoint : ∀ y : E, kernelScoringRule ρ F y - kernelScoringRule ρ G y =
      ((1 / 2) * ‖kernelMeanEmbedding Φ F‖ ^ 2 - (1 / 2) * ‖kernelMeanEmbedding Φ G‖ ^ 2) -
        ⟪kernelMeanEmbedding Φ F - kernelMeanEmbedding Φ G, Φ y⟫ := fun y ↦ by
    rw [kernelScoringRule_def, kernelScoringRule_def,
      integral_kernel_prod_eq_inner_kernelMeanEmbedding hΦ hρ hF hF,
      integral_kernel_prod_eq_inner_kernelMeanEmbedding hΦ hρ hG hG,
      integral_kernel_right_eq_inner_kernelMeanEmbedding hΦ hρ hF y,
      integral_kernel_right_eq_inner_kernelMeanEmbedding hΦ hρ hG y,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, inner_sub_left]; ring
  simp_rw [hpoint]
  have hInt_inner :
      Integrable (fun y ↦ ⟪kernelMeanEmbedding Φ F - kernelMeanEmbedding Φ G, Φ y⟫) G := by
    simpa [real_inner_comm] using
      integrable_inner_feature hΦ hρ hG (kernelMeanEmbedding Φ F - kernelMeanEmbedding Φ G)
  rw [integral_sub (integrable_const _) hInt_inner,
    integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul,
    ← inner_kernelMeanEmbedding_right hΦ hρ hG, inner_sub_left,
    norm_sub_sq_real, real_inner_self_eq_norm_sq]
  ring

/-- **Expected Score Divergence Identity for Kernel Scoring Rules**:
For $F, G \in \mathcal{P}_\rho$ with $\rho(y, y)$ $G$-integrable,
$\mathbb{E}_G[\mathrm{S}_\rho(F, Y)] - \mathbb{E}_G[\mathrm{S}_\rho(G, Y)] =
\frac{1}{2}\|\Psi_\rho(F) - \Psi_\rho(G)\|_H^2$. -/
theorem expectedScore_kernelScoringRule_sub {ρ : E → E → ℝ} {Φ : E → H}
    (hΦ : StronglyMeasurable Φ) (hρ : ∀ x₁ x₂, ⟪Φ x₁, Φ x₂⟫ = ρ x₁ x₂)
    {F G : Measure E} (hF : F ∈ kernelAdmissibleClass ρ) (hG : G ∈ kernelAdmissibleClass ρ)
    (hG_diag : Integrable (fun y ↦ ρ y y) G) :
    expectedScore (kernelScoringRule ρ) F G - expectedScore (kernelScoringRule ρ) G G =
      (1 / 2) * ‖kernelMeanEmbedding Φ F - kernelMeanEmbedding Φ G‖ ^ 2 := by
  have : IsProbabilityMeasure F := hF.1; have : IsProbabilityMeasure G := hG.1
  have hint_fn : ∀ {M : Measure E}, M ∈ kernelAdmissibleClass ρ →
      Integrable (kernelScoringRule ρ M) G := fun {M} hM ↦ by
    have hpt : kernelScoringRule ρ M = fun y ↦
        (1 / 2) * (∫ p, ρ p.1 p.2 ∂(M.prod M)) + (1 / 2) * ρ y y -
          ⟪kernelMeanEmbedding Φ M, Φ y⟫ := funext fun y ↦ by
      rw [kernelScoringRule_def, integral_kernel_right_eq_inner_kernelMeanEmbedding hΦ hρ hM y]
    rw [hpt]
    exact ((integrable_const _).add (hG_diag.const_mul (1 / 2))).sub
      (by simpa [real_inner_comm] using integrable_inner_feature hΦ hρ hG (kernelMeanEmbedding Φ M))
  rw [expectedScore_def, expectedScore_def, ← integral_sub (hint_fn hF) (hint_fn hG),
    integral_kernelScoringRule_sub hΦ hρ hF hG]

/-- **Series Representation of Kernel Scoring Rules**:
For any Hilbert basis $b = (b_l)_{l \in \iota}$ of the feature Hilbert space $H$, the coordinate
transformations $T_l(x) = \langle \Phi(x), b_l \rangle$ decompose the kernel scoring rule as
$\mathrm{S}_\rho(F, y) = \frac{1}{2} \sum_{l \in \iota} \mathrm{SE}(T_l(F), T_l(y)) =
\frac{1}{2} \sum_{l \in \iota} (\mathbb{E}_F[T_l(X)] - T_l(y))^2$ for all $F \in \mathcal{P}_\rho$
and $y \in E$, with the series converging unconditionally. -/
theorem kernelScoringRule_eq_half_tsum_transform_univariateSE {ι : Type*}
    {ρ : E → E → ℝ} {Φ : E → H}
    (hΦ : StronglyMeasurable Φ) (hρ : ∀ x₁ x₂, ⟪Φ x₁, Φ x₂⟫ = ρ x₁ x₂)
    (b : HilbertBasis ι ℝ H) {F : Measure E} (hF : F ∈ kernelAdmissibleClass ρ) (y : E) :
    Summable (fun l : ι ↦ transformScoringRule univariateSE (fun x ↦ ⟪Φ x, b l⟫) F y) ∧
      kernelScoringRule ρ F y =
        (1 / 2) * ∑' l : ι, transformScoringRule univariateSE (fun x ↦ ⟪Φ x, b l⟫) F y ∧
      kernelScoringRule ρ F y =
        (1 / 2) * ∑' l : ι, ((∫ x, ⟪Φ x, b l⟫ ∂F) - ⟪Φ y, b l⟫) ^ 2 := by
  let u : H := kernelMeanEmbedding Φ F - kernelMeanEmbedding Φ (Measure.dirac y)
  have hsummable_repr : Summable (fun l : ι ↦ ⟪u, b l⟫ ^ 2) := by
    have hmem : Memℓp (b.repr u) 2 := lp.memℓp (b.repr u)
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at hmem
    refine hmem.congr (fun l ↦ ?_)
    rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, b.repr_apply_apply,
      real_inner_comm]
  have hparseval : HasSum (fun l : ι ↦ ⟪u, b l⟫ ^ 2) (‖u‖ ^ 2) := by
    rw [← real_inner_self_eq_norm_sq u]
    convert b.hasSum_inner_mul_inner u u using 1
    ext l; rw [real_inner_comm (b l) u, sq]
  have hterm_se : (fun l : ι ↦ transformScoringRule univariateSE (fun x ↦ ⟪Φ x, b l⟫) F y) =
      fun l : ι ↦ ⟪u, b l⟫ ^ 2 := funext fun l ↦
    (sq_inner_kernelMeanEmbedding_sub_dirac_eq_transformScoringRule hΦ hρ hF y (b l)).symm
  have hterm_int : (fun l : ι ↦ ((∫ x, ⟪Φ x, b l⟫ ∂F) - ⟪Φ y, b l⟫) ^ 2) =
      fun l : ι ↦ ⟪u, b l⟫ ^ 2 :=
    funext fun l ↦ by rw [inner_kernelMeanEmbedding_sub_dirac hΦ hρ hF y (b l)]
  refine ⟨hterm_se ▸ hsummable_repr, ?_, ?_⟩
  · rw [hterm_se, hparseval.tsum_eq,
      kernelScoringRule_eq_half_norm_kernelMeanEmbedding_sub_sq hΦ hρ hF y]
  · rw [hterm_int, hparseval.tsum_eq,
      kernelScoringRule_eq_half_norm_kernelMeanEmbedding_sub_sq hΦ hρ hF y]

end RKHSRepresentation

section KolmogorovSeriesRepresentation

private theorem stronglyMeasurable_kolmogorovFeature
    {E : Type*} [TopologicalSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    {ρ : E → E → ℝ} (hρ : IsScoringKernel ρ) (hcont : Continuous (Function.uncurry ρ)) :
    StronglyMeasurable hρ.posSemidef.kolmogorovFeature :=
  (hρ.posSemidef.continuous_kolmogorovFeature hcont).stronglyMeasurable

/-- **RKHS Norm Representation Directly from `IsScoringKernel`** (via canonical Kolmogorov space):
for a jointly continuous scoring kernel $\rho$ on a second-countable topological measurable space
$E$, $\mathrm{S}_\rho(F, y) = \frac{1}{2}\|\Psi_{\mathrm{Kol}}(F) -
\Psi_{\mathrm{Kol}}(\delta_y)\|^2$ for all $F \in \mathcal{P}_\rho$ and $y \in E$. -/
theorem kernelScoringRule_eq_half_norm_kolmogorovMeanEmbedding_sub_sq
    {E : Type*} [TopologicalSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    {ρ : E → E → ℝ} (hρ : IsScoringKernel ρ) (hcont : Continuous (Function.uncurry ρ))
    {F : Measure E} (hF : F ∈ kernelAdmissibleClass ρ) (y : E) :
    kernelScoringRule ρ F y = (1 / 2) *
      ‖kernelMeanEmbedding hρ.posSemidef.kolmogorovFeature F -
        kernelMeanEmbedding hρ.posSemidef.kolmogorovFeature (Measure.dirac y)‖ ^ 2 :=
  kernelScoringRule_eq_half_norm_kernelMeanEmbedding_sub_sq
    (stronglyMeasurable_kolmogorovFeature hρ hcont) hρ.posSemidef.inner_kolmogorovFeature hF y

/-- **Expected Score Divergence Directly from `IsScoringKernel`** (via canonical Kolmogorov space):
for a jointly continuous scoring kernel $\rho$ on a second-countable topological measurable space
$E$ and $F, G \in \mathcal{P}_\rho$ with $\rho(y, y)$ $G$-integrable,
$\mathbb{E}_G[\mathrm{S}_\rho(F, Y)] - \mathbb{E}_G[\mathrm{S}_\rho(G, Y)] =
\frac{1}{2}\|\Psi_{\mathrm{Kol}}(F) - \Psi_{\mathrm{Kol}}(G)\|^2$. -/
theorem expectedScore_kernelScoringRule_sub_kolmogorov
    {E : Type*} [TopologicalSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    {ρ : E → E → ℝ} (hρ : IsScoringKernel ρ) (hcont : Continuous (Function.uncurry ρ))
    {F G : Measure E} (hF : F ∈ kernelAdmissibleClass ρ) (hG : G ∈ kernelAdmissibleClass ρ)
    (hG_diag : Integrable (fun y ↦ ρ y y) G) :
    expectedScore (kernelScoringRule ρ) F G - expectedScore (kernelScoringRule ρ) G G = (1 / 2) *
      ‖kernelMeanEmbedding hρ.posSemidef.kolmogorovFeature F -
        kernelMeanEmbedding hρ.posSemidef.kolmogorovFeature G‖ ^ 2 :=
  expectedScore_kernelScoringRule_sub (stronglyMeasurable_kolmogorovFeature hρ hcont)
    hρ.posSemidef.inner_kolmogorovFeature hF hG hG_diag

/-- **Strict Propriety Directly from `IsScoringKernel`** for jointly continuous scoring kernels:
on a second-countable topological measurable space, if $\rho$ is jointly continuous and its
canonical Kolmogorov kernel mean embedding is injective on $\mathcal{F} \subseteq
\mathcal{P}_\rho$ (with diagonal $\rho(y, y)$ integrable under each $G \in \mathcal{F}$), then
`kernelScoringRule ρ` is strictly proper on $\mathcal{F}$ without external feature-map
binders. -/
theorem isStrictlyProperScoringRule_kernelScoringRule_of_continuous_inj
    {E : Type*} [TopologicalSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    {ρ : E → E → ℝ} (hρ : IsScoringKernel ρ)
    (hcont : Continuous (Function.uncurry ρ)) {ℱ : Set (Measure E)}
    (hsub : ℱ ⊆ kernelAdmissibleClass ρ) (hdiag : ∀ G ∈ ℱ, Integrable (fun y ↦ ρ y y) G)
    (hinj : Set.InjOn (kernelMeanEmbedding hρ.posSemidef.kolmogorovFeature) ℱ) :
    IsStrictlyProperScoringRule (kernelScoringRule ρ) ℱ := by
  refine ⟨isProperScoringRule_kernelScoringRule_of_isScoringKernel hρ hsub hdiag,
    fun F hF G hG ↦ ?_⟩
  have hdiff := expectedScore_kernelScoringRule_sub_kolmogorov hρ hcont (hsub hF) (hsub hG)
    (hdiag G hG)
  constructor
  · intro heq
    have hzero : ‖kernelMeanEmbedding hρ.posSemidef.kolmogorovFeature F -
        kernelMeanEmbedding hρ.posSemidef.kolmogorovFeature G‖ ^ 2 = 0 := by linarith
    exact hinj hF hG (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero)))
  · rintro rfl; rfl

/-- **Repaired Proposition 3 (Canonical Kolmogorov + Gram–Schmidt Series Representation)**:
For any jointly continuous positive semidefinite scoring kernel $\rho$ on a second-countable
topological measurable space $E$, there exists an $\mathbb{N}$-indexed sequence of measurable
transformations $T : \mathbb{N} \to E \to \mathbb{R}$ (allowing zero padding when the RKHS is
finite-dimensional) such that for every $F \in \mathcal{P}_\rho$ and $y \in E$,
$\sum_{l=0}^\infty \mathrm{SE}(T_l(F), T_l(y))$ converges unconditionally and
$\mathrm{S}_\rho(F, y) = \frac{1}{2} \sum_{l=0}^\infty \mathrm{SE}(T_l(F), T_l(y))$,
proved directly from `(hρ : IsScoringKernel ρ)` without external feature-map or Hilbert-basis
binders. -/
theorem exists_nat_series_representation_of_continuous_scoringKernel
    {E : Type*} [TopologicalSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    {ρ : E → E → ℝ} (hρ : IsScoringKernel ρ) (hcont : Continuous (Function.uncurry ρ)) :
    ∃ T : ℕ → E → ℝ, (∀ l, Measurable (T l)) ∧
      ∀ F ∈ kernelAdmissibleClass ρ, ∀ y : E,
        Summable (fun l : ℕ ↦ transformScoringRule univariateSE (T l) F y) ∧
        kernelScoringRule ρ F y =
          (1 / 2) * ∑' l : ℕ, transformScoringRule univariateSE (T l) F y := by
  let Φ := hρ.posSemidef.kolmogorovFeature
  let H := hρ.posSemidef.KolmogorovSpace
  have hΦ_cont : Continuous Φ := hρ.posSemidef.continuous_kolmogorovFeature hcont
  have hΦ_sm : StronglyMeasurable Φ := stronglyMeasurable_kolmogorovFeature hρ hcont
  have hinner : ∀ x₁ x₂, ⟪Φ x₁, Φ x₂⟫ = ρ x₁ x₂ :=
    fun x₁ x₂ ↦ hρ.posSemidef.inner_kolmogorovFeature x₁ x₂
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense E
  have hspan_dense : (Submodule.span ℝ (Φ '' D)).topologicalClosure = ⊤ := by
    have htop : (Submodule.span ℝ (Set.range Φ)).topologicalClosure = ⊤ :=
      hρ.posSemidef.kolmogorovFeature_dense
    refine top_unique (htop.symm.le.trans ?_)
    have hle : Submodule.span ℝ (Set.range Φ) ≤
        ((Submodule.span ℝ (Φ '' D)).topologicalClosure : Submodule ℝ H) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨x, rfl⟩
      have hx_cl : Φ x ∈ closure (Φ '' D) :=
        image_closure_subset_closure_image hΦ_cont ⟨x, by simp [hD_dense.closure_eq], rfl⟩
      have hsub : (Φ '' D) ⊆ ((Submodule.span ℝ (Φ '' D)).topologicalClosure : Set H) :=
        fun _ hv ↦ Submodule.le_topologicalClosure _ (Submodule.subset_span hv)
      exact (Submodule.isClosed_topologicalClosure
        (Submodule.span ℝ (Φ '' D))).closure_subset_iff.mpr hsub hx_cl
    exact Submodule.topologicalClosure_minimal (Submodule.span ℝ (Set.range Φ)) hle
      (Submodule.isClosed_topologicalClosure _)
  rcases Set.eq_empty_or_nonempty D with rfl | hD_ne
  · have hE_empty : IsEmpty E := ⟨fun x ↦ by
      have hx := hD_dense x; rw [closure_empty] at hx; exact hx⟩
    exact ⟨fun _ _ ↦ 0, fun _ ↦ measurable_const, fun F hF y ↦ False.elim (hE_empty.false y)⟩
  · have : Nonempty D := hD_ne.coe_sort; have : Countable D := hD_cnt.to_subtype
    obtain ⟨g, hg_surj⟩ := exists_surjective_nat D
    let f : ℕ → H := fun n ↦ Φ (g n).1
    have hf_range : Set.range f = Φ '' D := by
      ext v; simp only [Set.mem_range, Set.mem_image, f]; constructor
      · rintro ⟨n, rfl⟩; exact ⟨(g n).1, (g n).2, rfl⟩
      · rintro ⟨x, hx, rfl⟩; obtain ⟨n, hn⟩ := hg_surj ⟨x, hx⟩; exact ⟨n, by simp [hn]⟩
    let e : ℕ → H := InnerProductSpace.gramSchmidtNormed ℝ f
    let I : Set ℕ := {i : ℕ | e i ≠ 0}
    have he_ortho : Orthonormal ℝ (fun i : I ↦ e i.1) :=
      InnerProductSpace.gramSchmidtNormed_orthonormal' f
    have hsp_e : (Submodule.span ℝ (Set.range (fun i : I ↦ e i.1))).topologicalClosure = ⊤ := by
      have hspan_I : Submodule.span ℝ (Set.range (fun i : I ↦ e i.1)) =
          Submodule.span ℝ (Set.range e) := by
        refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
        · rintro _ ⟨i, rfl⟩; exact Submodule.subset_span ⟨i.1, rfl⟩
        · rintro _ ⟨n, rfl⟩
          by_cases hn : e n = 0
          · rw [hn]; exact Submodule.zero_mem _
          · exact Submodule.subset_span ⟨⟨n, hn⟩, rfl⟩
      rw [hspan_I, InnerProductSpace.span_gramSchmidtNormed_range,
        InnerProductSpace.span_gramSchmidt, hf_range]
      exact hspan_dense
    let bI : HilbertBasis I ℝ H := HilbertBasis.mk he_ortho hsp_e.ge
    let T : ℕ → E → ℝ := fun n x ↦ ⟪Φ x, e n⟫
    have hT_meas : ∀ l, Measurable (T l) := fun l ↦ by
      have hsm : StronglyMeasurable (fun x ↦ ⟪e l, Φ x⟫) :=
        (innerSL ℝ (e l)).continuous.comp_stronglyMeasurable hΦ_sm
      simpa [T, real_inner_comm] using hsm.measurable
    refine ⟨T, hT_meas, fun F hF y ↦ ?_⟩
    obtain ⟨hsumI, hseI, _⟩ :=
      kernelScoringRule_eq_half_tsum_transform_univariateSE hΦ_sm hinner bI hF y
    have hbI_val : ∀ i : I, bI i = e i.1 := fun i ↦ by simp [bI, HilbertBasis.coe_mk]
    let a : ℕ → ℝ := fun l ↦ transformScoringRule univariateSE (T l) F y
    have ha_zero : ∀ l : ℕ, l ∉ I → a l = 0 := by
      intro l hl
      have he0 : e l = 0 := Classical.not_not.mp hl
      have hT0 : T l = fun _ ↦ 0 := funext fun x ↦ by simp [T, he0]
      have : IsProbabilityMeasure F := hF.1; dsimp only [a]
      have hmeas0 : Measurable (fun _ : E ↦ (0 : ℝ)) := measurable_const
      have hmap : ∫ u : ℝ, u ∂(F.map (fun _ : E ↦ (0 : ℝ))) = ∫ _ : E, (0 : ℝ) ∂F :=
        integral_map hmeas0.aemeasurable aestronglyMeasurable_id
      rw [hT0, transformScoringRule_apply, univariateSE_apply, mean1D_def, hmap, integral_zero]
      simp
    have ha_sub : (fun i : I ↦ a i.1) =
        fun i : I ↦ transformScoringRule univariateSE (fun x ↦ ⟪Φ x, bI i⟫) F y := by
      ext i; dsimp only [a, T]; rw [hbI_val i]
    have hsupp : Function.support a ⊆ I := fun l hl ↦ by by_contra hnl; exact hl (ha_zero l hnl)
    have hsum_nat : HasSum a
        (∑' i : I, transformScoringRule univariateSE (fun x ↦ ⟪Φ x, bI i⟫) F y) :=
      (hasSum_subtype_iff_of_support_subset hsupp).mp (ha_sub ▸ hsumI.hasSum)
    exact ⟨hsum_nat.summable, hseI.trans (by rw [hsum_nat.tsum_eq])⟩

/-- The indicator kernel $\delta(x_1, x_2) = \mathbf{1}_{\{x_1 = x_2\}}$ on $\mathbb{R}$. -/
noncomputable def deltaKernel (x₁ x₂ : ℝ) : ℝ := if x₁ = x₂ then 1 else 0

/-- Unfolding lemma for `deltaKernel`. -/
theorem deltaKernel_def (x₁ x₂ : ℝ) : deltaKernel x₁ x₂ = if x₁ = x₂ then 1 else 0 := by
  simp [deltaKernel]

/-- `deltaKernel` is a jointly measurable symmetric positive semidefinite scoring kernel on `ℝ`. -/
theorem isScoringKernel_deltaKernel : IsScoringKernel deltaKernel where
  measurable :=
    Measurable.ite isClosed_diagonal.measurableSet measurable_const measurable_const
  symm x₁ x₂ := by by_cases h : x₁ = x₂ <;> simp [deltaKernel, h, eq_comm]
  posSemidef := by
    refine ⟨?_, fun c ↦ ?_⟩
    · ext x₁ x₂; change deltaKernel x₂ x₁ = deltaKernel x₁ x₂
      by_cases h : x₁ = x₂ <;> simp [deltaKernel, h, eq_comm]
    · have h_eq : (c.sum fun i ci ↦ c.sum fun j cj ↦ star ci * deltaKernel i j * cj) =
          ∑ i ∈ c.support, (c i) ^ 2 := by
        simp only [Finsupp.sum, star_trivial, deltaKernel]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hstep : ∀ j ∈ c.support, c i * (if i = j then (1 : ℝ) else 0) * c j =
            if j = i then (c i) ^ 2 else 0 := fun j _ ↦ by
          by_cases h : i = j
          · subst h; simp [sq]
          · simp [h, Ne.symm h]
        rw [Finset.sum_congr rfl hstep, Finset.sum_ite_eq', ite_eq_left hi]
      rw [h_eq]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Every Borel probability measure on `ℝ` lies in `kernelAdmissibleClass deltaKernel`. -/
theorem kernelAdmissibleClass_deltaKernel :
    kernelAdmissibleClass deltaKernel = probClass ℝ := by
  ext F
  simp only [mem_kernelAdmissibleClass_iff, mem_probClass_iff, deltaKernel, ite_true,
    Real.sqrt_one, and_iff_left_iff_imp]
  intro _; exact integrable_const 1

/-- **Counterexample to Literal Proposition 3 without Separability/Continuity
(`main.tex:354–361`)**: `deltaKernel` is a genuine `IsScoringKernel` on `ℝ`
(`isScoringKernel_deltaKernel`), yet admits NO countable sequence `T : ℕ → ℝ → ℝ` satisfying the
Proposition 3 series identity on all $F \in \mathcal{P}_{\delta}$. -/
theorem not_exists_nat_series_representation_deltaKernel :
    ¬ ∃ T : ℕ → ℝ → ℝ, (∀ l, Measurable (T l)) ∧
      ∀ F ∈ kernelAdmissibleClass deltaKernel, ∀ y : ℝ,
        Summable (fun l : ℕ ↦ transformScoringRule univariateSE (T l) F y) ∧
        kernelScoringRule deltaKernel F y =
          (1 / 2) * ∑' l : ℕ, transformScoringRule univariateSE (T l) F y := by
  rintro ⟨T, hT_meas, hrep⟩
  have hdiag : ∀ x y : ℝ, x ≠ y → HasSum (fun l : ℕ ↦ (T l x - T l y) ^ 2) 2 := by
    intro x y hxy
    have hx := dirac_mem_kernelAdmissibleClass isScoringKernel_deltaKernel x
    obtain ⟨hsum, hse⟩ := hrep (Measure.dirac x) hx y
    have hkr : kernelScoringRule deltaKernel (Measure.dirac x) y = 1 := by
      rw [kernelScoringRule_dirac isScoringKernel_deltaKernel.measurable x y]
      simp [deltaKernel, hxy]; norm_num
    have hterm : (fun l : ℕ ↦ transformScoringRule univariateSE (T l) (Measure.dirac x) y) =
        fun l : ℕ ↦ (T l x - T l y) ^ 2 := by
      ext l
      have hmap : ∫ z : ℝ, z ∂((Measure.dirac x).map (T l)) = ∫ z : ℝ, T l z ∂(Measure.dirac x) :=
        integral_map (hT_meas l).aemeasurable aestronglyMeasurable_id
      rw [transformScoringRule_apply, univariateSE_apply, mean1D_def, hmap,
        integral_dirac' (T l) x (hT_meas l).stronglyMeasurable]
    rw [hterm] at hsum hse; rw [hkr] at hse
    exact (show ∑' l : ℕ, (T l x - T l y) ^ 2 = 2 by linarith) ▸ hsum.hasSum
  let u : ℝ → ℕ → ℝ := fun x l ↦ T l x - T l 0
  have hu_tail : ∀ x : ℝ, ∃ N : ℕ, 1 ≤ N ∧ ∑' l : ℕ, u x (l + N) ^ 2 < (1 / 4 : ℝ) := by
    intro x
    have htend := tendsto_sum_nat_add (fun l : ℕ ↦ u x l ^ 2)
    obtain ⟨M, hM⟩ :=
      eventually_atTop.mp (htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
    exact ⟨max M 1, le_max_right M 1, hM (max M 1) (le_max_left M 1)⟩
  choose N hN_pos hN_tail using hu_tail
  let code : ℝ → Σ n : ℕ, (Fin n → ℤ) := fun x ↦
    ⟨N x, fun l ↦ Int.floor (u x l.1 * (2 * (N x : ℝ)))⟩
  have hinj : Function.Injective code := by
    intro x y hxy; by_contra hne
    have hN_eq : N x = N y := congrArg Sigma.fst hxy
    have hq_eq : ∀ l : ℕ, l < N x →
        Int.floor (u x l * (2 * (N x : ℝ))) = Int.floor (u y l * (2 * (N y : ℝ))) := by
      intro l hlt
      let proj : (Σ n : ℕ, (Fin n → ℤ)) → ℤ := fun p ↦ if h : l < p.1 then p.2 ⟨l, h⟩ else 0
      have hfun : proj (code x) = proj (code y) := congrArg proj hxy
      dsimp only [proj, code] at hfun
      rw [dite_eq_left hlt, dite_eq_left (hN_eq ▸ hlt)] at hfun; exact hfun
    have hhead : ∑ l ∈ Finset.range (N x), (T l x - T l y) ^ 2 ≤ 1 / (N x : ℝ) := by
      have hterm : ∀ l ∈ Finset.range (N x),
          (T l x - T l y) ^ 2 ≤ (1 : ℝ) / ((N x : ℝ) * (N x : ℝ)) := by
        intro l hl
        have hfl := hq_eq l (Finset.mem_range.mp hl)
        have hNx_pos : (0 : ℝ) < N x := Nat.cast_pos.mpr (hN_pos x)
        have hNy_eq : (N y : ℝ) = (N x : ℝ) := by rw [← hN_eq]
        rw [hNy_eq] at hfl
        have hx1 := Int.floor_le (u x l * (2 * (N x : ℝ)))
        have hx2 := Int.lt_floor_add_one (u x l * (2 * (N x : ℝ)))
        have hy1 := Int.floor_le (u y l * (2 * (N x : ℝ)))
        have hy2 := Int.lt_floor_add_one (u y l * (2 * (N x : ℝ)))
        have hflR : ((Int.floor (u x l * (2 * (N x : ℝ))) : ℤ) : ℝ) =
            (Int.floor (u y l * (2 * (N x : ℝ))) : ℝ) := congrArg Int.cast hfl
        have hdiff_mul : |u x l - u y l| * (2 * (N x : ℝ)) ≤ 1 := by
          have hmul : (u x l - u y l) * (2 * (N x : ℝ)) =
              u x l * (2 * (N x : ℝ)) - u y l * (2 * (N x : ℝ)) := by ring
          have h1 : (u x l - u y l) * (2 * (N x : ℝ)) < 1 := by rw [hmul]; linarith
          have h2 : -1 < (u x l - u y l) * (2 * (N x : ℝ)) := by rw [hmul]; linarith
          have h2N : (0 : ℝ) < 2 * (N x : ℝ) := by positivity
          rw [← abs_of_pos h2N, ← abs_mul]; exact (abs_lt.mpr ⟨h2, h1⟩).le
        have hdiff_le : |u x l - u y l| ≤ 1 / (2 * (N x : ℝ)) :=
          (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (N x : ℝ))).mpr hdiff_mul
        have huxy : (T l x - T l y) ^ 2 = |u x l - u y l| ^ 2 := by
          rw [sq_abs]; dsimp only [u]; ring
        rw [huxy]
        calc |u x l - u y l| ^ 2 ≤ (1 / (2 * (N x : ℝ))) ^ 2 :=
              sq_le_sq' (by linarith [abs_nonneg (u x l - u y l)]) hdiff_le
          _ ≤ 1 / ((N x : ℝ) * (N x : ℝ)) := by
              have : (1 / (2 * (N x : ℝ))) ^ 2 = 1 / (4 * ((N x : ℝ) * (N x : ℝ))) := by ring
              rw [this]; exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
      calc ∑ l ∈ Finset.range (N x), (T l x - T l y) ^ 2
          ≤ ∑ _ ∈ Finset.range (N x), (1 : ℝ) / ((N x : ℝ) * (N x : ℝ)) :=
            Finset.sum_le_sum hterm
        _ = 1 / (N x : ℝ) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            have hNx_ne : (N x : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hN_pos x)).ne'
            field_simp [hNx_ne]
    have hhead_le : ∑ l ∈ Finset.range (N x), (T l x - T l y) ^ 2 ≤ 1 :=
      hhead.trans ((div_le_one (Nat.cast_pos.mpr (hN_pos x))).mpr (Nat.one_le_cast.mpr (hN_pos x)))
    have hu_sum : ∀ z : ℝ, Summable (fun l : ℕ ↦ u z l ^ 2) := fun z ↦ by
      by_cases hz : z = 0
      · subst hz; simp [u]
      · simpa [u] using (hdiag z 0 hz).summable
    have hx_tail : Summable (fun l : ℕ ↦ u x (l + N x) ^ 2) :=
      (hu_sum x).comp_injective (fun _ _ h ↦ Nat.add_right_cancel h)
    have hy_tail : Summable (fun l : ℕ ↦ u y (l + N x) ^ 2) :=
      (hu_sum y).comp_injective (fun _ _ h ↦ Nat.add_right_cancel h)
    have htail_sum : Summable (fun l : ℕ ↦ (T (l + N x) x - T (l + N x) y) ^ 2) :=
      (hdiag x y hne).summable.comp_injective (fun _ _ h ↦ Nat.add_right_cancel h)
    have htail_le : ∑' l : ℕ, (T (l + N x) x - T (l + N x) y) ^ 2 < 1 := by
      have hdom : ∀ l : ℕ, (T (l + N x) x - T (l + N x) y) ^ 2 ≤
          2 * u x (l + N x) ^ 2 + 2 * u y (l + N x) ^ 2 := fun l ↦ by
        have heq : T (l + N x) x - T (l + N x) y = u x (l + N x) - u y (l + N x) := by
          dsimp only [u]; ring
        rw [heq]; nlinarith [sq_nonneg (u x (l + N x) + u y (l + N x))]
      have hle := htail_sum.tsum_le_tsum hdom ((hx_tail.mul_left 2).add (hy_tail.mul_left 2))
      rw [(hx_tail.mul_left 2).tsum_add (hy_tail.mul_left 2), tsum_mul_left, tsum_mul_left] at hle
      have hx_t := hN_tail x; have hy_t := hN_tail y; rw [← hN_eq] at hy_t; linarith
    have hsplit := (hdiag x y hne).summable.sum_add_tsum_nat_add (N x)
    have htot := (hdiag x y hne).tsum_eq
    linarith
  exact not_countable (Function.Injective.countable hinj)

end KolmogorovSeriesRepresentation

end Papers.arxiv_2407_00650
