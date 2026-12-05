module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Battulga Gankhuu, "Derivative Preserving
   Conditions in Conditional Expectation Operator", arXiv:2406.18180,
   https://arxiv.org/abs/2406.18180. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.RiskMeasure
public import TauCeti.Probability.Distributions.Gaussian.PDF
public import TauCeti.Probability.Distributions.Gaussian.Quantile

import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# First-Order Derivatives and Second-Order Discrepancy for Expected Shortfall

This module formalizes the quantile preamble (`\eqref{3.01}`–`\eqref{3.03}`, `\eqref{3.05}`), the
second-order rotational Gaussian counterexample, and the general first-order ($n = 1$) partial
derivative formulas for Expected Shortfall from Section 3 of
Battulga Gankhuu, *Derivative Preserving Conditions in Conditional Expectation Operator*
(`arXiv:2406.18180v1`).

## Main declarations

* **Quantile identities and Expected Shortfall integral representation**:
  `Papers.arxiv_2406_18180.Ioo_lt_subset_quantile_sub_rvValueAtRisk_nonneg`,
  `Ioo_le_subset_quantile_sub_rvValueAtRisk_nonpos`, `inter_le_quantile_nonneg_subset_eq_zero`,
  `Ioo_le_union_quantile_nonneg_eq_Ioo`, `map_quantile_sub_rvValueAtRisk_eq`,
  `measureReal_quantile_sub_rvValueAtRisk_eq_zero`,
  `measureReal_quantile_sub_rvValueAtRisk_nonneg`, `measureReal_quantile_plateau_eq`,
  `rvExpectedShortfall_eq_integral_quantile`, `measureReal_rvValueAtRisk_le_eq_one_sub`,
  `measureReal_rvValueAtRisk_le_eq_one_sub_of_hasPDF`.
* **Second-order rotational Gaussian discrepancy ($n = 2$)**:
  `Papers.arxiv_2406_18180.rotUnitPortfolioDir`, `rotGaussianLoss`, `map_rotGaussianLoss`,
  `hasPDF_rotGaussianLoss`, `integrable_rotGaussianLoss`, `rvValueAtRisk_rotGaussianLoss`,
  `rvExpectedShortfall_rotGaussianLoss`, `monotone_quantile_sub_rvValueAtRisk_rotGaussianLoss`,
  `integrable_norm_multivariateGaussian_zero_one`, `abs_iteratedDeriv_two_rotGaussianLoss_le_norm`,
  `iteratedDeriv_two_rvExpectedShortfall_rotGaussianLoss_eq_zero`,
  `rhs_iteratedDeriv_two_rotGaussianLoss_lt_zero`,
  `iteratedDeriv_two_rvExpectedShortfall_rotGaussianLoss_ne_cor3`,
  `iteratedDeriv_two_rvExpectedShortfall_rotGaussianLoss_ne_prop3`.
* **First-order derivatives ($n = 1$) via Rockafellar--Uryasev duality**:
  `Papers.arxiv_2406_18180.hasDerivAt_rvExpectedShortfall_of_measure_singleton_eq_zero`,
  `deriv_rvExpectedShortfall_of_measure_singleton_eq_zero`,
  `hasDerivAt_rvExpectedShortfall_of_hasPDF`, `deriv_rvExpectedShortfall_of_hasPDF`,
  `hasDerivWithinAt_Ici_rvExpectedShortfall_of_monotoneOn`,
  `hasDerivAt_rvExpectedShortfall_of_ae_deriv_eq_zero`,
  `deriv_rvExpectedShortfall_of_ae_deriv_eq_zero`.

## Source correspondence

* `\label{3.01}`: `Ioo_lt_subset_quantile_sub_rvValueAtRisk_nonneg`,
  `Ioo_le_subset_quantile_sub_rvValueAtRisk_nonpos`.
* `\label{3.02}`, `\label{3.16}`: `inter_le_quantile_nonneg_subset_eq_zero`,
  `measureReal_quantile_plateau_eq`.
* `\label{3.03}`: `map_quantile_sub_rvValueAtRisk_eq`,
  `measureReal_quantile_sub_rvValueAtRisk_eq_zero`,
  `measureReal_quantile_sub_rvValueAtRisk_nonneg`.
* `\label{3.05}`: `rvExpectedShortfall_eq_integral_quantile`.
* `\label{t.02}`, `\label{3.04}` ($n = 1$):
  `hasDerivWithinAt_Ici_rvExpectedShortfall_of_monotoneOn`,
  `hasDerivAt_rvExpectedShortfall_of_ae_deriv_eq_zero`,
  `deriv_rvExpectedShortfall_of_ae_deriv_eq_zero`.
* `\label{c.03}`, `\label{3.19}` ($n = 1$):
  `hasDerivAt_rvExpectedShortfall_of_measure_singleton_eq_zero`,
  `deriv_rvExpectedShortfall_of_measure_singleton_eq_zero`,
  `hasDerivAt_rvExpectedShortfall_of_hasPDF`, `deriv_rvExpectedShortfall_of_hasPDF`.

## Formalization Notes

* **Set operation in $C(x)$ (`arXiv:2406.18180v1`, Section 3, line 323)**: `\label{t.02}` writes
  $\{U \le \alpha\} \cup \{H(x) \ge 0\}$, whereas `\eqref{3.02}`, `\eqref{3.06}`, and `\eqref{3.16}`
  use $\{U \le \alpha\} \cap \{H(x) \ge 0\}$. On $(0, 1)$, the union equals $(0, 1)$
  (`Ioo_le_union_quantile_nonneg_eq_Ioo`) with Lebesgue measure $1$.
* **Higher-order quantile coupling in `\eqref{3.08}` (`arXiv:2406.18180v1`, `\label{t.02}` and
  `\label{c.03}`)**: Equation `\eqref{3.08}` equates the marginal-quantile finite difference
  $\mathbb{E}[m^n \Delta_m^{i,n} q_U(x) 1_{\{H(x) \ge 0\}}]$ with the sample-space finite difference
  $\mathbb{E}[m^n \Delta_m^{i,n} L(x) 1_{\{L(x) \ge q_\alpha(x)\}}]$. First-order derivatives
  ($n = 1$) hold for general nonlinear portfolio losses via Rockafellar--Uryasev convexity, whereas
  for $n = 2$ on bivariate standard Gaussian space with
  $L(x)(\omega) = \cos(x_0)\omega_0 + \sin(x_0)\omega_1$, $\mathrm{ES}_{1/2}(L(x))$ is constant
  (second derivative $0$) while the uncoupled right-hand side at $x = 0$ is
  $2 \int_{\{\omega_0 \ge 0\}} (-\omega_0)\,d\mathbb{P} < 0$
  (`iteratedDeriv_two_rvExpectedShortfall_rotGaussianLoss_ne_cor3`,
  `iteratedDeriv_two_rvExpectedShortfall_rotGaussianLoss_ne_prop3`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2406_18180

/-! ### Section 3 preamble: quantile level sets, plateau measure, and Expected Shortfall -/

section QuantilePreamble

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Quantile monotonicity above `α ∈ Set.Ioo 0 1` on `Set.Ioo 0 1`. -/
theorem Ioo_lt_subset_quantile_sub_rvValueAtRisk_nonneg (P : Measure Ω) {α : ℝ}
    (hα : α ∈ Set.Ioo 0 1) (X : Ω → ℝ) : {u ∈ Set.Ioo 0 1 | α < u} ⊆
      {u ∈ Set.Ioo 0 1 | 0 ≤ (P.map X).quantile u - rvValueAtRisk P α X} := fun _ ⟨hu, hαu⟩ ↦ by
  rw [mem_ofPred_eq, rvValueAtRisk_apply, valueAtRisk_apply]
  exact ⟨hu, sub_nonneg.mpr (Measure.monotoneOn_quantile (P.map X) hα hu hαu.le)⟩

/-- Quantile monotonicity up to `α ∈ Set.Ioo 0 1` on `Set.Ioo 0 1`. -/
theorem Ioo_le_subset_quantile_sub_rvValueAtRisk_nonpos (P : Measure Ω) {α : ℝ}
    (hα : α ∈ Set.Ioo 0 1) (X : Ω → ℝ) : {u ∈ Set.Ioo 0 1 | u ≤ α} ⊆
      {u ∈ Set.Ioo 0 1 | (P.map X).quantile u - rvValueAtRisk P α X ≤ 0} := fun _ ⟨hu, huα⟩ ↦ by
  rw [mem_ofPred_eq, rvValueAtRisk_apply, valueAtRisk_apply]
  exact ⟨hu, sub_nonpos.mpr (Measure.monotoneOn_quantile (P.map X) hu hα huα)⟩

/-- On `Set.Ioo 0 1`, `{u ≤ α} ∩ {0 ≤ q_u(X) - q_α(X)}` lies in `{q_u(X) - q_α(X) = 0}`. -/
theorem inter_le_quantile_nonneg_subset_eq_zero (P : Measure Ω) {α : ℝ}
    (hα : α ∈ Set.Ioo 0 1) (X : Ω → ℝ) :
    {u ∈ Set.Ioo 0 1 | u ≤ α} ∩ {u ∈ Set.Ioo 0 1 | 0 ≤ (P.map X).quantile u - rvValueAtRisk P α X} ⊆
      {u ∈ Set.Ioo 0 1 | (P.map X).quantile u - rvValueAtRisk P α X = 0} := fun _ ⟨hu_le, _, h0⟩ ↦
  ⟨hu_le.1, le_antisymm (Ioo_le_subset_quantile_sub_rvValueAtRisk_nonpos P hα X hu_le).2 h0⟩

/-- On `Set.Ioo 0 1`, `{u ≤ α} ∪ {0 ≤ q_u(X) - q_α(X)}` equals the entire interval `Set.Ioo 0 1`. -/
theorem Ioo_le_union_quantile_nonneg_eq_Ioo (P : Measure Ω) {α : ℝ}
    (hα : α ∈ Set.Ioo 0 1) (X : Ω → ℝ) :
    {u ∈ Set.Ioo 0 1 | u ≤ α} ∪
      {u ∈ Set.Ioo 0 1 | 0 ≤ (P.map X).quantile u - rvValueAtRisk P α X} = Set.Ioo 0 1 :=
  Subset.antisymm (union_subset (fun _ h ↦ h.1) (fun _ h ↦ h.1)) fun u hu ↦
    (le_or_gt u α).elim (fun h ↦ Or.inl ⟨hu, h⟩)
      (fun h ↦ Or.inr (Ioo_lt_subset_quantile_sub_rvValueAtRisk_nonneg P hα X ⟨hu, h⟩))

/-- **Quantile transformation law**: under `volume.restrict (Set.Ioo 0 1)`,
`(P.map X).quantile u - rvValueAtRisk P α X` has the same law as `X - rvValueAtRisk P α X`. -/
theorem map_quantile_sub_rvValueAtRisk_eq {P : Measure Ω} [IsProbabilityMeasure P] (α : ℝ)
    {X : Ω → ℝ} (hX : AEMeasurable X P) :
    (volume.restrict (Set.Ioo (0 : ℝ) 1)).map (fun u ↦ (P.map X).quantile u - rvValueAtRisk P α X) =
      P.map (fun ω ↦ X ω - rvValueAtRisk P α X) := by
  let _ : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hX).mpr ‹_›
  set c := rvValueAtRisk P α X
  rw [show (fun u ↦ (P.map X).quantile u - c) = (· - c) ∘ (P.map X).quantile from rfl,
    ← Measure.map_map (measurable_sub_const c) (Measure.measurable_quantile (P.map X)),
    Measure.map_quantile_volume_Ioo (P.map X), show (fun ω ↦ X ω - c) = (· - c) ∘ X from rfl,
    AEMeasurable.map_map_of_aemeasurable (measurable_sub_const c).aemeasurable hX]

/-- Under `volume.restrict (Set.Ioo 0 1)`, `{u | (P.map X).quantile u - q_α(X) = 0}` has real
measure `P.real {ω | X ω = q_α(X)}`. -/
theorem measureReal_quantile_sub_rvValueAtRisk_eq_zero {P : Measure Ω} [IsProbabilityMeasure P]
    (α : ℝ) {X : Ω → ℝ} (hX : AEMeasurable X P) :
    (volume.restrict (Set.Ioo (0 : ℝ) 1)).real
        {u | (P.map X).quantile u - rvValueAtRisk P α X = 0} =
      P.real {ω | X ω = rvValueAtRisk P α X} := by
  have hmap := congrArg (·.real {(0 : ℝ)}) (map_quantile_sub_rvValueAtRisk_eq α hX)
  simp only [Measure.real, Measure.map_apply ((Measure.measurable_quantile (P.map X)).sub_const _)
    (measurableSet_singleton 0), Measure.map_apply_of_aemeasurable (hX.sub_const _)
    (measurableSet_singleton 0)] at hmap
  exact hmap.trans (by congr 2; ext ω; exact sub_eq_zero)

/-- Under `volume.restrict (Set.Ioo 0 1)`, `{u | 0 ≤ (P.map X).quantile u - q_α(X)}` has real
measure `P.real {ω | q_α(X) ≤ X ω}`. -/
theorem measureReal_quantile_sub_rvValueAtRisk_nonneg {P : Measure Ω} [IsProbabilityMeasure P]
    (α : ℝ) {X : Ω → ℝ} (hX : AEMeasurable X P) :
    (volume.restrict (Set.Ioo (0 : ℝ) 1)).real
        {u | 0 ≤ (P.map X).quantile u - rvValueAtRisk P α X} =
      P.real {ω | rvValueAtRisk P α X ≤ X ω} := by
  have hmap := congrArg (·.real (Set.Ici (0 : ℝ))) (map_quantile_sub_rvValueAtRisk_eq α hX)
  simp only [Measure.real,
    Measure.map_apply ((Measure.measurable_quantile (P.map X)).sub_const _) measurableSet_Ici,
    Measure.map_apply_of_aemeasurable (hX.sub_const _) measurableSet_Ici] at hmap
  exact hmap.trans (by congr 2; ext ω; exact sub_nonneg)

/-- **Lebesgue measure of the lower quantile plateau**: on `Set.Ioo 0 1`, the measure of
`{u | u ≤ α ∧ 0 ≤ (P.map X).quantile u - rvValueAtRisk P α X}` equals
`P.real {ω | rvValueAtRisk P α X ≤ X ω} - (1 - α)`. -/
theorem measureReal_quantile_plateau_eq {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ}
    (hα : α ∈ Set.Ioo 0 1) {X : Ω → ℝ} (hX : AEMeasurable X P) :
    (volume.restrict (Set.Ioo (0 : ℝ) 1)).real
        {u | u ≤ α ∧ 0 ≤ (P.map X).quantile u - rvValueAtRisk P α X} =
      P.real {ω | rvValueAtRisk P α X ≤ X ω} - (1 - α) := by
  set μU := volume.restrict (Set.Ioo (0 : ℝ) 1)
  let _ : IsProbabilityMeasure μU := ⟨by simp [μU]⟩
  set H : ℝ → ℝ := fun u ↦ (P.map X).quantile u - rvValueAtRisk P α X
  let C : Set ℝ := {u | u ≤ α ∧ 0 ≤ H u}
  let A : Set ℝ := {u | α < u ∧ 0 ≤ H u}
  have hA_meas : MeasurableSet A := measurableSet_Ioi.inter
    (measurableSet_Ici.preimage ((Measure.measurable_quantile (P.map X)).sub_const _))
  have hdisj : Disjoint C A := Set.disjoint_left.mpr fun _ huC huA ↦ huC.1.not_gt huA.1
  have hunion : C ∪ A = {u | 0 ≤ H u} := Set.ext fun u ↦ ⟨fun h ↦ h.elim And.right And.right,
    fun h ↦ (le_or_gt u α).elim (fun hle ↦ Or.inl ⟨hle, h⟩) (fun hgt ↦ Or.inr ⟨hgt, h⟩)⟩
  have hA_eq : A ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo α 1 := Set.ext fun u ↦ by
    simp only [A, mem_inter_iff, mem_ofPred_eq, mem_Ioo]
    refine ⟨fun ⟨⟨hαu, _⟩, _, hu1⟩ ↦ ⟨hαu, hu1⟩, fun ⟨hαu, hu1⟩ ↦ ?_⟩
    have hu : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨hα.1.trans hαu, hu1⟩
    exact ⟨⟨hαu, (Ioo_lt_subset_quantile_sub_rvValueAtRisk_nonneg P hα X ⟨hu, hαu⟩).2⟩, hu.1, hu1⟩
  have hμA : μU.real A = 1 - α := by
    rw [measureReal_restrict_apply hA_meas, hA_eq, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_pos.mpr hα.2).le]
  have hsplit : μU.real {u | 0 ≤ H u} = μU.real C + μU.real A := by
    rw [← hunion, measureReal_union hdisj hA_meas]
  rw [measureReal_quantile_sub_rvValueAtRisk_nonneg α hX, hμA] at hsplit; linarith

/-- **Quantile integral formula for Expected Shortfall**. -/
theorem rvExpectedShortfall_eq_integral_quantile (P : Measure Ω) (α : ℝ) (X : Ω → ℝ) :
    rvExpectedShortfall P α X = (1 - α)⁻¹ * ∫ u in Set.Ioo α 1, (P.map X).quantile u := by
  rw [rvExpectedShortfall_apply, expectedShortfall_apply]

/-- When `(P.map X) {rvValueAtRisk P α X} = 0` (`α ∈ Set.Ioo 0 1`),
`P.real {ω | rvValueAtRisk P α X ≤ X ω} = 1 - α`. -/
theorem measureReal_rvValueAtRisk_le_eq_one_sub {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) {X : Ω → ℝ} (hX : AEMeasurable X P)
    (hno_atom : (P.map X) {rvValueAtRisk P α X} = 0) :
    P.real {ω | rvValueAtRisk P α X ≤ X ω} = 1 - α := by
  let _ : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hX).mpr ‹_›
  have hq_eq : rvValueAtRisk P α X = (P.map X).quantile α := by
    rw [rvValueAtRisk_apply, valueAtRisk_apply]
  have hcdf : cdf (P.map X) (rvValueAtRisk P α X) = α := by
    rw [hq_eq]; exact Measure.cdf_quantile' (P.map X) hα.1 hα.2 (hq_eq ▸ hno_atom)
  have hIio : (P.map X).real (Set.Iio (rvValueAtRisk P α X)) = α :=
    (measureReal_congr (Iio_ae_eq_Iic' hno_atom)).trans ((cdf_eq_real (P.map X) _).symm.trans hcdf)
  have hIci : (P.map X).real (Set.Ici (rvValueAtRisk P α X)) = 1 - α := by
    rw [← Set.compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio, hIio]
  rwa [Measure.real, Measure.map_apply_of_aemeasurable hX measurableSet_Ici] at hIci

/-- For `X` with `HasPDF X P` and `α ∈ Set.Ioo 0 1`,
`P.real {ω | rvValueAtRisk P α X ≤ X ω} = 1 - α`. -/
theorem measureReal_rvValueAtRisk_le_eq_one_sub_of_hasPDF {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) {X : Ω → ℝ} [HasPDF X P] :
    P.real {ω | rvValueAtRisk P α X ≤ X ω} = 1 - α :=
  measureReal_rvValueAtRisk_le_eq_one_sub hα (HasPDF.aemeasurable X P volume)
    ((HasPDF.absolutelyContinuous (μ := volume) : P.map X ≪ volume) (measure_singleton _))

end QuantilePreamble

/-! ### Rotational Gaussian model for uncoupled second-order derivatives -/

section RotationalGaussianDiscrepancy

/-- Unit portfolio direction `q(x) = (cos x_0, sin x_0)` in `EuclideanSpace ℝ (Fin 2)`. -/
def rotUnitPortfolioDir (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.cos (x 0), Real.sin (x 0)]

/-- Definitional equality for `rotUnitPortfolioDir`. -/
lemma rotUnitPortfolioDir_def : rotUnitPortfolioDir = fun x : EuclideanSpace ℝ (Fin 1) ↦
    (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.cos (x 0), Real.sin (x 0)] := by rfl

/-- Pointwise evaluation of `rotUnitPortfolioDir`. -/
@[simp, grind =] lemma rotUnitPortfolioDir_apply (x : EuclideanSpace ℝ (Fin 1)) :
    rotUnitPortfolioDir x =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.cos (x 0), Real.sin (x 0)] := by rfl

/-- Smooth rotational portfolio loss `L(x)(ω) = ⟪rotUnitPortfolioDir x, ω⟫`. -/
def rotGaussianLoss (x : EuclideanSpace ℝ (Fin 1)) (ω : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ⟪rotUnitPortfolioDir x, ω⟫

/-- Definitional equality for `rotGaussianLoss`. -/
lemma rotGaussianLoss_def (x : EuclideanSpace ℝ (Fin 1)) :
    rotGaussianLoss x = fun ω : EuclideanSpace ℝ (Fin 2) ↦ ⟪rotUnitPortfolioDir x, ω⟫ := by rfl

/-- Pointwise evaluation of `rotGaussianLoss`. -/
@[simp, grind =] lemma rotGaussianLoss_apply (x : EuclideanSpace ℝ (Fin 1))
    (ω : EuclideanSpace ℝ (Fin 2)) : rotGaussianLoss x ω = ⟪rotUnitPortfolioDir x, ω⟫ := by rfl

private lemma rotGaussianLoss_coord (x : EuclideanSpace ℝ (Fin 1))
    (ω : EuclideanSpace ℝ (Fin 2)) :
    rotGaussianLoss x ω = Real.cos (x 0) * ω 0 + Real.sin (x 0) * ω 1 := by
  have h0 : (rotUnitPortfolioDir x) 0 = Real.cos (x 0) := rfl
  have h1 : (rotUnitPortfolioDir x) 1 = Real.sin (x 0) := rfl
  rw [rotGaussianLoss_apply, PiLp.inner_apply, Fin.sum_univ_two, h0, h1]
  simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma norm_sq_rotUnitPortfolioDir (x : EuclideanSpace ℝ (Fin 1)) :
    ‖rotUnitPortfolioDir x‖ ^ 2 = 1 := by
  have h0 : (rotUnitPortfolioDir x) 0 = Real.cos (x 0) := rfl
  have h1 : (rotUnitPortfolioDir x) 1 = Real.sin (x 0) := rfl
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two, h0, h1]
  simp only [RCLike.inner_apply, conj_trivial]; simpa only [sq] using Real.cos_sq_add_sin_sq (x 0)

/-- Under `multivariateGaussian 0 1`, `rotGaussianLoss x` has law `gaussianReal 0 1`. -/
theorem map_rotGaussianLoss (x : EuclideanSpace ℝ (Fin 1)) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (1 : Matrix (Fin 2) (Fin 2) ℝ)).map
      (rotGaussianLoss x) = gaussianReal 0 1 := by
  rw [rotGaussianLoss_def, TauCeti.Probability.map_inner_multivariateGaussian 0
    (rotUnitPortfolioDir x) Matrix.PosSemidef.one, inner_zero_right,
    show (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin (rotUnitPortfolioDir x) =
      rotUnitPortfolioDir x by ext i; simp,
    real_inner_self_eq_norm_sq, norm_sq_rotUnitPortfolioDir, Real.toNNReal_one]

/-- For every `x`, `rotGaussianLoss x` satisfies `HasPDF` under `multivariateGaussian 0 1`. -/
theorem hasPDF_rotGaussianLoss (x : EuclideanSpace ℝ (Fin 1)) : HasPDF (rotGaussianLoss x)
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (1 : Matrix (Fin 2) (Fin 2) ℝ)) :=
  TauCeti.Probability.hasPDF_of_hasLaw_gaussianReal one_ne_zero
    ⟨by rw [rotGaussianLoss_def]; fun_prop, map_rotGaussianLoss x⟩

/-- For every `x`, `rotGaussianLoss x` is integrable under `multivariateGaussian 0 1`. -/
theorem integrable_rotGaussianLoss (x : EuclideanSpace ℝ (Fin 1)) : Integrable (rotGaussianLoss x)
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (1 : Matrix (Fin 2) (Fin 2) ℝ)) :=
  HasLaw.integrable ⟨by rw [rotGaussianLoss_def]; fun_prop, map_rotGaussianLoss x⟩
    IsGaussian.integrable_id

/-- Value-at-Risk of `rotGaussianLoss x` equals `valueAtRisk (gaussianReal 0 1) α`. -/
theorem rvValueAtRisk_rotGaussianLoss (x : EuclideanSpace ℝ (Fin 1)) (α : ℝ) :
    rvValueAtRisk (multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)) α (rotGaussianLoss x) =
      valueAtRisk (gaussianReal 0 1) α := by rw [rvValueAtRisk_apply, map_rotGaussianLoss]

/-- Expected Shortfall of `rotGaussianLoss x` equals `expectedShortfall (gaussianReal 0 1) α`. -/
theorem rvExpectedShortfall_rotGaussianLoss (x : EuclideanSpace ℝ (Fin 1)) (α : ℝ) :
    rvExpectedShortfall (multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)) α
      (rotGaussianLoss x) = expectedShortfall (gaussianReal 0 1) α := by
  rw [rvExpectedShortfall_apply, map_rotGaussianLoss]

/-- `(P.map (rotGaussianLoss x)).quantile u - rvValueAtRisk P α (rotGaussianLoss x)` is monotone
along coordinate rays for every `u : ℝ`. -/
theorem monotone_quantile_sub_rvValueAtRisk_rotGaussianLoss (x : EuclideanSpace ℝ (Fin 1))
    (α u : ℝ) :
    let P := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (1 : Matrix (Fin 2) (Fin 2) ℝ)
    Monotone fun t : ℝ ↦
      (P.map (rotGaussianLoss (x + t • EuclideanSpace.single 0 1))).quantile u -
        rvValueAtRisk P α (rotGaussianLoss (x + t • EuclideanSpace.single 0 1)) := by
  intro P _ _ _; dsimp only [P]
  rw [map_rotGaussianLoss, map_rotGaussianLoss,
    rvValueAtRisk_rotGaussianLoss, rvValueAtRisk_rotGaussianLoss]

/-- `ω ↦ ‖ω‖` is integrable under `multivariateGaussian 0 1` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem integrable_norm_multivariateGaussian_zero_one :
    Integrable (fun ω : EuclideanSpace ℝ (Fin 2) ↦ ‖ω‖)
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (1 : Matrix (Fin 2) (Fin 2) ℝ)) :=
  (IsGaussian.integrable_id (μ :=
    multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (1 : Matrix (Fin 2) (Fin 2) ℝ))).norm

private lemma iteratedDeriv_two_rotGaussianLoss_eq_neg (x : EuclideanSpace ℝ (Fin 1))
    (ω : EuclideanSpace ℝ (Fin 2)) :
    iteratedDeriv 2 (fun t : ℝ ↦ rotGaussianLoss (x + t • EuclideanSpace.single 0 1) ω) 0 =
      -rotGaussianLoss x ω := by
  have hfun : (fun t : ℝ ↦ rotGaussianLoss (x + t • EuclideanSpace.single 0 1) ω) =
      fun t : ℝ ↦ Real.cos (x 0 + t) * ω 0 + Real.sin (x 0 + t) * ω 1 := by
    ext t; rw [rotGaussianLoss_coord,
      show (x + t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = x 0 + t by
        simp [EuclideanSpace.single]]
  have hd1 : deriv (fun s : ℝ ↦ Real.cos (x 0 + s) * ω 0 + Real.sin (x 0 + s) * ω 1) =
      fun t : ℝ ↦ -Real.sin (x 0 + t) * ω 0 + Real.cos (x 0 + t) * ω 1 := funext fun t ↦ by
    have harg : HasDerivAt (fun s : ℝ ↦ x 0 + s) 1 t := by simpa using (hasDerivAt_id t).const_add _
    exact ((harg.cos.mul_const (ω 0)).add (harg.sin.mul_const (ω 1)) |>.congr_deriv (by ring)).deriv
  have hd2 : HasDerivAt (fun t : ℝ ↦ -Real.sin (x 0 + t) * ω 0 + Real.cos (x 0 + t) * ω 1)
      (-Real.cos (x 0 + 0) * ω 0 - Real.sin (x 0 + 0) * ω 1) 0 := by
    have harg : HasDerivAt (fun s : ℝ ↦ x 0 + s) 1 0 :=
      by simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 0)
    exact (harg.sin.neg.mul_const (ω 0)).add (harg.cos.mul_const (ω 1)) |>.congr_deriv (by ring)
  rw [hfun, iteratedDeriv_succ', iteratedDeriv_one, hd1, hd2.deriv, add_zero, rotGaussianLoss_coord]
  ring

/-- `‖ω‖` dominates the second directional derivative of `rotGaussianLoss` for all `x` and `ω`. -/
theorem abs_iteratedDeriv_two_rotGaussianLoss_le_norm (x : EuclideanSpace ℝ (Fin 1))
    (ω : EuclideanSpace ℝ (Fin 2)) :
    |iteratedDeriv 2 (fun t : ℝ ↦ rotGaussianLoss (x + t • EuclideanSpace.single 0 1) ω) 0| ≤
      ‖ω‖ := by
  have hnorm : ‖rotUnitPortfolioDir x‖ = 1 := by
    nlinarith [norm_sq_rotUnitPortfolioDir x, norm_nonneg (rotUnitPortfolioDir x)]
  rw [iteratedDeriv_two_rotGaussianLoss_eq_neg, abs_neg, rotGaussianLoss_apply]
  exact (abs_real_inner_le_norm (rotUnitPortfolioDir x) ω).trans_eq (by rw [hnorm, one_mul])

/-- At `x = 0` and `α = 1 / 2`, the second derivative of `rvExpectedShortfall` vanishes. -/
theorem iteratedDeriv_two_rvExpectedShortfall_rotGaussianLoss_eq_zero :
    let P := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (1 : Matrix (Fin 2) (Fin 2) ℝ)
    iteratedDeriv 2 (fun t : ℝ ↦
      rvExpectedShortfall P (1 / 2)
        (rotGaussianLoss (0 + t • EuclideanSpace.single 0 1))) 0 = 0 := by
  intro P
  rw [show (fun t : ℝ ↦
      rvExpectedShortfall P (1 / 2) (rotGaussianLoss (0 + t • EuclideanSpace.single 0 1))) =
      fun _ ↦ expectedShortfall (gaussianReal 0 1) (1 / 2) from
    funext fun _ ↦ rvExpectedShortfall_rotGaussianLoss _ _, iteratedDeriv_const]
  simp

/-- On `(EuclideanSpace ℝ (Fin 2), multivariateGaussian 0 1)`,
`2 * ∫ ω in {ω | 0 ≤ ω 0}, (-ω 0) ∂P < 0`. -/
theorem rhs_iteratedDeriv_two_rotGaussianLoss_lt_zero :
    let P := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (1 : Matrix (Fin 2) (Fin 2) ℝ)
    2 * (∫ ω in {ω : EuclideanSpace ℝ (Fin 2) | 0 ≤ ω 0}, (-ω 0) ∂P) < 0 := by
  intro P
  have hmp := measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin 2)))
    (S := (1 : Matrix (Fin 2) (Fin 2) ℝ)) Matrix.PosSemidef.one (i := 0)
  have hmap : P.map (fun ω : EuclideanSpace ℝ (Fin 2) ↦ ω 0) = gaussianReal 0 1 := by
    have hm := hmp.map_eq
    rwa [show (0 : EuclideanSpace ℝ (Fin 2)) 0 = 0 by simp,
      show ((1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0).toNNReal = 1 by simp] at hm
  have heq : (∫ ω in {ω : EuclideanSpace ℝ (Fin 2) | 0 ≤ ω 0}, (-ω 0) ∂P) =
      -(∫ y in Set.Ici (0 : ℝ), y ∂gaussianReal 0 1) := by
    rw [integral_neg, neg_inj, show {ω : EuclideanSpace ℝ (Fin 2) | 0 ≤ ω 0} =
        (fun ω : EuclideanSpace ℝ (Fin 2) ↦ ω 0) ⁻¹' Set.Ici (0 : ℝ) from rfl,
      ← setIntegral_map measurableSet_Ici (f := fun y : ℝ ↦ y) aestronglyMeasurable_id
        hmp.measurable.aemeasurable, hmap]
  have hint : IntegrableOn (fun y : ℝ ↦ y) (Set.Ici 0) (gaussianReal 0 1) :=
    (IsGaussian.integrable_id (μ := gaussianReal 0 1)).integrableOn
  have hsub : Set.Ioo (1 : ℝ) 2 ⊆ Set.Ici (0 : ℝ) := fun _ hy ↦ Set.mem_Ici.mpr (by linarith [hy.1])
  have hle1 := setIntegral_mono_on (integrableOn_const (by simp)) (hint.mono_set hsub)
    measurableSet_Ioo fun _ hy ↦ hy.1.le
  have hle2 := setIntegral_mono_set hint
    (ae_restrict_of_forall_mem measurableSet_Ici fun _ hy ↦ hy) (ae_of_all _ hsub)
  have hpos_meas : 0 < (gaussianReal 0 1) (Set.Ioo (1 : ℝ) 2) := by
    rw [show Set.Ioo (1 : ℝ) 2 = Real.toEReal ⁻¹' Set.Ioo ((1 : ℝ) : EReal) ((2 : ℝ) : EReal) from
      Set.ext fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨EReal.coe_lt_coe_iff.mpr h1, EReal.coe_lt_coe_iff.mpr h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨EReal.coe_lt_coe_iff.mp h1, EReal.coe_lt_coe_iff.mp h2⟩⟩]
    exact TauCeti.Probability.gaussianReal_preimage_Ioo_pos 0 one_ne_zero
      (EReal.coe_lt_coe_iff.mpr one_lt_two)
  have hpos_int : 0 < ∫ y in Set.Ioo (1 : ℝ) 2, (1 : ℝ) ∂gaussianReal 0 1 := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real]
    exact ENNReal.toReal_pos hpos_meas.ne' (measure_ne_top _ _)
  rw [heq]; linarith

/-- **Second-order discrepancy in uncoupled Expected Shortfall differentiation (atomless
formula)**: at `x = 0`, `α = 1 / 2`, `rotGaussianLoss` exhibits a nonzero discrepancy between the
second derivative of `rvExpectedShortfall` (`0`) and the uncoupled tail integral (`< 0`). -/
theorem iteratedDeriv_two_rvExpectedShortfall_rotGaussianLoss_ne_cor3 :
    let P := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let L := rotGaussianLoss
    iteratedDeriv 2 (fun t : ℝ ↦
        rvExpectedShortfall P (1 / 2) (L (0 + t • EuclideanSpace.single 0 1))) 0 ≠
      (1 - (1 / 2 : ℝ))⁻¹ * ∫ ω in {ω | rvValueAtRisk P (1 / 2) (L 0) ≤ L 0 ω},
        iteratedDeriv 2 (fun t : ℝ ↦ L (0 + t • EuclideanSpace.single 0 1) ω) 0 ∂P := by
  intro P L
  have hq0 : rvValueAtRisk P (1 / 2) (L 0) = 0 := by
    rw [rvValueAtRisk_rotGaussianLoss, valueAtRisk_apply,
      TauCeti.Probability.quantile_gaussianReal_zero_one ⟨by norm_num, by norm_num⟩]; norm_num
  have hL0 : ∀ ω, rotGaussianLoss 0 ω = ω 0 := fun ω ↦ by rw [rotGaussianLoss_coord]; simp
  have hrhs : (1 - (1 / 2 : ℝ))⁻¹ * (∫ ω in {ω | rvValueAtRisk P (1 / 2) (L 0) ≤ L 0 ω},
        iteratedDeriv 2 (fun t : ℝ ↦ L (0 + t • EuclideanSpace.single 0 1) ω) 0 ∂P) =
      2 * ∫ ω in {ω : EuclideanSpace ℝ (Fin 2) | 0 ≤ ω 0}, (-ω 0) ∂P := by
    rw [show (1 - (1 / 2 : ℝ))⁻¹ = 2 by norm_num, hq0]
    dsimp only [L]; simp_rw [iteratedDeriv_two_rotGaussianLoss_eq_neg 0, hL0]
  rw [iteratedDeriv_two_rvExpectedShortfall_rotGaussianLoss_eq_zero, hrhs]
  exact rhs_iteratedDeriv_two_rotGaussianLoss_lt_zero.ne'

/-- **Second-order discrepancy in uncoupled Expected Shortfall differentiation (general plateau
formula)**: at `x = 0`, `α = 1 / 2`, the general second-order formula with VaR plateau correction
also evaluates to `2 * ∫ ω in {ω | 0 ≤ ω 0}, (-ω 0) ∂P < 0 ≠ 0`. -/
theorem iteratedDeriv_two_rvExpectedShortfall_rotGaussianLoss_ne_prop3 :
    let P := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let L := rotGaussianLoss
    iteratedDeriv 2 (fun t : ℝ ↦
        rvExpectedShortfall P (1 / 2) (L (0 + t • EuclideanSpace.single 0 1))) 0 ≠
      (1 - (1 / 2 : ℝ))⁻¹ *
        ((∫ ω in {ω | rvValueAtRisk P (1 / 2) (L 0) ≤ L 0 ω},
            iteratedDeriv 2 (fun t : ℝ ↦ L (0 + t • EuclideanSpace.single 0 1) ω) 0 ∂P) -
          iteratedDeriv 2
            (fun t : ℝ ↦ rvValueAtRisk P (1 / 2) (L (0 + t • EuclideanSpace.single 0 1))) 0 *
            (P.real {ω | rvValueAtRisk P (1 / 2) (L 0) ≤ L 0 ω} - (1 - (1 / 2 : ℝ)))) := by
  intro P L
  have hq : iteratedDeriv 2
      (fun t : ℝ ↦ rvValueAtRisk P (1 / 2) (L (0 + t • EuclideanSpace.single 0 1))) 0 = 0 := by
    rw [show (fun t : ℝ ↦ rvValueAtRisk P (1 / 2) (L (0 + t • EuclideanSpace.single 0 1))) =
        fun _ ↦ valueAtRisk (gaussianReal 0 1) (1 / 2) from
      funext fun _ ↦ rvValueAtRisk_rotGaussianLoss _ _, iteratedDeriv_const]; simp
  rw [hq, zero_mul, sub_zero]; exact iteratedDeriv_two_rvExpectedShortfall_rotGaussianLoss_ne_cor3

end RotationalGaussianDiscrepancy

/-! ### First-order derivatives ($n = 1$) via Rockafellar--Uryasev duality -/

section RayHelpers

private lemma abs_max_zero_sub_max_zero_le (a b : ℝ) : |max a 0 - max b 0| ≤ |a - b| := by
  rw [abs_le]; refine ⟨?_, ?_⟩
  · have h : max b 0 ≤ max a 0 + |a - b| := max_le
      (by linarith [neg_abs_le (a - b), le_max_left a 0])
      (add_nonneg (le_max_right a 0) (abs_nonneg (a - b)))
    linarith
  · have h : max a 0 ≤ max b 0 + |a - b| := max_le
      (by linarith [le_abs_self (a - b), le_max_left b 0])
      (add_nonneg (le_max_right b 0) (abs_nonneg (a - b)))
    linarith

private lemma iteratedDeriv_shift_ray {Ω : Type*} {d : ℕ} (n : ℕ)
    (L : EuclideanSpace ℝ (Fin d) → Ω → ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) (ω : Ω)
    (s : ℝ) : iteratedDeriv n
      (fun u : ℝ ↦ L ((x + s • EuclideanSpace.single i 1) + u • EuclideanSpace.single i 1) ω) 0 =
      iteratedDeriv n (fun t : ℝ ↦ L (x + t • EuclideanSpace.single i 1) ω) s := by
  have hshift : (fun u : ℝ ↦
      L ((x + s • EuclideanSpace.single i 1) + u • EuclideanSpace.single i 1) ω) =
      fun u : ℝ ↦ L (x + (s + u) • EuclideanSpace.single i 1) ω := by
    ext u; rw [add_assoc, ← add_smul]
  rw [hshift]; simpa only [add_zero] using congrFun
    (iteratedDeriv_comp_const_add n (fun t : ℝ ↦ L (x + t • EuclideanSpace.single i 1) ω) s) 0

private lemma ray_mvt_bound {Ω : Type*} {d : ℕ} {I : Set (EuclideanSpace ℝ (Fin d))}
    (hI : IsOpen I) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ I) (i : Fin d)
    {L : EuclideanSpace ℝ (Fin d) → Ω → ℝ} {Z : Ω → ℝ}
    (hL_diff : ∀ ω, ContDiffOn ℝ 1 (fun t : ℝ ↦ L (x + t • EuclideanSpace.single i 1) ω)
      {t | x + t • EuclideanSpace.single i 1 ∈ I})
    (hZ_bound : ∀ y ∈ I, ∀ ω,
      |deriv (fun s : ℝ ↦ L (y + s • EuclideanSpace.single i 1) ω) 0| ≤ Z ω) :
    ∃ δ > 0, (∀ t ∈ Metric.ball (0 : ℝ) δ, x + t • EuclideanSpace.single i 1 ∈ I) ∧
      (∀ ω, ∀ s ∈ Metric.ball (0 : ℝ) δ,
        DifferentiableAt ℝ (fun t : ℝ ↦ L (x + t • EuclideanSpace.single i 1) ω) s) ∧
      ∀ t ∈ Metric.ball (0 : ℝ) δ, ∀ ω,
        |L (x + t • EuclideanSpace.single i 1) ω - L x ω| ≤ Z ω * |t| := by
  set e_i := EuclideanSpace.single i (1 : ℝ)
  have hT_open : IsOpen {t : ℝ | x + t • e_i ∈ I} := hI.preimage (by fun_prop)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hT_open 0 (by simp [hx])
  have hdiff : ∀ ω, ∀ s ∈ Metric.ball (0 : ℝ) δ,
      DifferentiableAt ℝ (fun t : ℝ ↦ L (x + t • e_i) ω) s := fun ω s hs ↦
    ((hL_diff ω).differentiableOn_one s (hδ_sub hs)).differentiableAt (hT_open.mem_nhds (hδ_sub hs))
  refine ⟨δ, hδ_pos, fun t ht ↦ hδ_sub ht, hdiff, fun t ht ω ↦ ?_⟩
  have hmvt := (convex_ball (0 : ℝ) δ).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
    (f := fun s : ℝ ↦ L (x + s • e_i) ω) (C := Z ω) (hdiff ω)
    (fun s hs ↦ by
      rw [Real.norm_eq_abs, ← iteratedDeriv_one, ← iteratedDeriv_shift_ray 1, iteratedDeriv_one]
      exact hZ_bound (x + s • e_i) (hδ_sub hs) ω) (Metric.mem_ball_self hδ_pos) ht
  simpa only [zero_smul, add_zero, sub_zero, Real.norm_eq_abs] using hmvt

private lemma tendsto_max_slope_of_lt {l : Filter ℝ} (hl : l ≤ 𝓝 0) {φ : ℝ → ℝ}
    (hcont : ContinuousAt φ 0) (hlt : φ 0 < 0) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * (max (φ t) 0 - max (φ 0) 0)) l (𝓝 0) :=
  tendsto_const_nhds.congr' <| ((hcont.eventually (eventually_lt_nhds hlt)).filter_mono hl).mono
    fun _ ht ↦ by simp only [max_eq_right ht.le, max_eq_right hlt.le, sub_self, mul_zero]

private lemma tendsto_max_slope_of_gt {l : Filter ℝ} (hl : l ≤ 𝓝[≠] 0) {φ : ℝ → ℝ} {d : ℝ}
    (hd : HasDerivAt φ d 0) (hgt : 0 < φ 0) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * (max (φ t) 0 - max (φ 0) 0)) l (𝓝 d) := by
  have hsl : Tendsto (fun t : ℝ ↦ t⁻¹ * (φ t - φ 0)) (𝓝[≠] 0) (𝓝 d) := by
    simpa [slope_def_field, div_eq_inv_mul, zero_add] using hasDerivAt_iff_tendsto_slope_zero.mp hd
  exact (hsl.mono_left hl).congr' <|
    ((hd.continuousAt.eventually (eventually_gt_nhds hgt)).filter_mono
      (hl.trans nhdsWithin_le_nhds)).mono fun _ ht ↦ by
      simp only [max_eq_left ht.le, max_eq_left hgt.le]

end RayHelpers

section FirstOrderExpectedShortfall

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {d : ℕ} {I : Set (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)}
  {α : ℝ} {L : EuclideanSpace ℝ (Fin d) → Ω → ℝ} {Z : Ω → ℝ}

private lemma rvExpectedShortfall_le_ru (hα : α ∈ Set.Ioo 0 1) {X : Ω → ℝ} (hX : Integrable X P)
    (c : ℝ) : rvExpectedShortfall P α X ≤ c + (1 - α)⁻¹ * ∫ ω, max (X ω - c) 0 ∂P := by
  let _ : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr ‹_›
  rw [rvExpectedShortfall_apply]
  refine (expectedShortfall_le_rockafellarUryasevObj
    ((integrable_map_measure aestronglyMeasurable_id hX.aemeasurable).mpr hX) hα c).trans_eq ?_
  rw [rockafellarUryasevObj_apply,
    integral_map hX.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]

private lemma rvExpectedShortfall_eq_ru (hα : α ∈ Set.Ioo 0 1) {X : Ω → ℝ} (hX : Integrable X P) :
    rvExpectedShortfall P α X =
      rvValueAtRisk P α X + (1 - α)⁻¹ * ∫ ω, max (X ω - rvValueAtRisk P α X) 0 ∂P := by
  let _ : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr ‹_›
  rw [rvExpectedShortfall_apply, ← rockafellarUryasevObj_valueAtRisk
    ((integrable_map_measure aestronglyMeasurable_id hX.aemeasurable).mpr hX) hα,
    rockafellarUryasevObj_apply, ← rvValueAtRisk_apply,
    integral_map hX.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]

omit [IsProbabilityMeasure P] in
private lemma integrable_max_sub_zero [IsFiniteMeasure P] {X : Ω → ℝ} (hX : Integrable X P)
    (c : ℝ) : Integrable (fun ω ↦ max (X ω - c) 0) P :=
  (hX.sub (integrable_const c)).sup (integrable_zero Ω ℝ P)

omit [IsProbabilityMeasure P] in
private lemma aestronglyMeasurable_ray_deriv {F : ℝ → Ω → ℝ} {δ : ℝ} (hδ_pos : 0 < δ)
    (hF_meas : ∀ t ∈ Metric.ball (0 : ℝ) δ, AEStronglyMeasurable (F t) P)
    (hF_diff : ∀ ω, DifferentiableAt ℝ (F · ω) 0) :
    AEStronglyMeasurable (fun ω ↦ deriv (F · ω) 0) P := by
  obtain ⟨v, hv⟩ := (𝓝[≠] (0 : ℝ)).exists_seq_tendsto
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hv.eventually
    (sdiff_mem_nhdsWithin_compl (Metric.ball_mem_nhds 0 hδ_pos) {0}))
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun k ω ↦ (v (k + N))⁻¹ * (F (v (k + N)) ω - F 0 ω))
    (fun k ↦ ((hF_meas _ (hN _ (Nat.le_add_left N k)).1).sub
      (hF_meas 0 (Metric.mem_ball_self hδ_pos))).const_mul _) (ae_of_all _ fun ω ↦ ?_)
  have hsl : Tendsto (fun t : ℝ ↦ t⁻¹ * (F t ω - F 0 ω)) (𝓝[≠] 0) (𝓝 (deriv (F · ω) 0)) := by
    simpa [slope_def_field, div_eq_inv_mul, zero_add] using
      hasDerivAt_iff_tendsto_slope_zero.mp (hF_diff ω).hasDerivAt
  simpa only [Function.comp_def] using hsl.comp (hv.comp (tendsto_add_atTop_nat N))

private lemma tendsto_integral_max_diff_slope {l : Filter ℝ} [l.IsCountablyGenerated]
    {F : ℝ → Ω → ℝ} {X₀ g B : Ω → ℝ} {c₁ c₂ : ℝ → ℝ} {s : Set ℝ}
    (hs : s ∈ l) (hne : ∀ t ∈ s, t ≠ 0)
    (hF_int : ∀ t ∈ s, Integrable (F t) P) (hX₀_int : Integrable X₀ P) (hB_int : Integrable B P)
    (hbound : ∀ t ∈ s, ∀ ω, |t|⁻¹ * (|F t ω - X₀ ω| + |c₁ t - c₂ t|) ≤ B ω)
    (hlim : ∀ᵐ ω ∂P,
      Tendsto (fun t ↦ t⁻¹ * (max (F t ω - c₁ t) 0 - max (X₀ ω - c₂ t) 0)) l (𝓝 (g ω))) :
    Tendsto (fun t ↦ ∫ ω, t⁻¹ * (max (F t ω - c₁ t) 0 - max (X₀ ω - c₂ t) 0) ∂P)
      l (𝓝 (∫ ω, g ω ∂P)) := by
  refine tendsto_integral_filter_of_dominated_convergence (f := g) B
    (Filter.eventually_of_mem hs fun t ht ↦ (((integrable_max_sub_zero (hF_int t ht) (c₁ t)).sub
      (integrable_max_sub_zero hX₀_int (c₂ t))).const_mul t⁻¹).aestronglyMeasurable)
    (Filter.eventually_of_mem hs fun t ht ↦ ae_of_all _ fun ω ↦ ?_) hB_int hlim
  rw [Real.norm_eq_abs, abs_mul, abs_inv]
  have hsub : |(F t ω - c₁ t) - (X₀ ω - c₂ t)| ≤ |F t ω - X₀ ω| + |c₁ t - c₂ t| := by
    rw [show (F t ω - c₁ t) - (X₀ ω - c₂ t) = (F t ω - X₀ ω) + -(c₁ t - c₂ t) by ring]
    exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
  exact (mul_le_mul_of_nonneg_left ((abs_max_zero_sub_max_zero_le _ _).trans hsub)
    (inv_nonneg.mpr (abs_pos.mpr (hne t ht)).le)).trans (hbound t ht ω)

private lemma tendsto_ru_slope_filter {l : Filter ℝ} [l.IsCountablyGenerated] (hl : l ≤ 𝓝[≠] 0)
    (hI : IsOpen I) (hx : x ∈ I) (i : Fin d) (hα : α ∈ Set.Ioo 0 1)
    (hL_int : ∀ y ∈ I, Integrable (L y) P)
    (hq_diff : DifferentiableAt ℝ
      (fun t : ℝ ↦ rvValueAtRisk P α (L (x + t • EuclideanSpace.single i 1))) 0)
    (hL_diff : ∀ ω, ContDiffOn ℝ 1 (fun t : ℝ ↦ L (x + t • EuclideanSpace.single i 1) ω)
      {t | x + t • EuclideanSpace.single i 1 ∈ I})
    (hZ_int : Integrable Z P)
    (hZ_bound : ∀ y ∈ I, ∀ ω,
      |deriv (fun s : ℝ ↦ L (y + s • EuclideanSpace.single i 1) ω) 0| ≤ Z ω)
    (hpt_lim : ∀ᵐ ω ∂P,
      Tendsto (fun t : ℝ ↦ t⁻¹ * (max (L (x + t • EuclideanSpace.single i 1) ω -
          rvValueAtRisk P α (L (x + t • EuclideanSpace.single i 1))) 0 -
        max (L x ω - rvValueAtRisk P α (L x)) 0)) l
        (𝓝 ({ω | rvValueAtRisk P α (L x) ≤ L x ω}.indicator
          (fun ω ↦ deriv (fun t : ℝ ↦ L (x + t • EuclideanSpace.single i 1) ω) 0 -
            deriv (fun t : ℝ ↦ rvValueAtRisk P α (L (x + t • EuclideanSpace.single i 1))) 0) ω))) :
    Tendsto (fun t : ℝ ↦ t⁻¹ •
        (rvExpectedShortfall P α (L (x + t • EuclideanSpace.single i 1)) -
          rvExpectedShortfall P α (L x))) l
      (𝓝 ((1 - α)⁻¹ *
        ((∫ ω in {ω | rvValueAtRisk P α (L x) ≤ L x ω},
            deriv (fun t : ℝ ↦ L (x + t • EuclideanSpace.single i 1) ω) 0 ∂P) -
          deriv (fun t : ℝ ↦ rvValueAtRisk P α (L (x + t • EuclideanSpace.single i 1))) 0 *
            (P.real {ω | rvValueAtRisk P α (L x) ≤ L x ω} - (1 - α))))) := by
  set e_i := EuclideanSpace.single i (1 : ℝ)
  set f : ℝ → Ω → ℝ := fun t ω ↦ L (x + t • e_i) ω
  set f' : Ω → ℝ := fun ω ↦ deriv (f · ω) 0
  set q : ℝ → ℝ := fun t ↦ rvValueAtRisk P α (f t)
  have hq0 : q 0 = rvValueAtRisk P α (L x) := by simp [q, f]
  obtain ⟨δ, hδ_pos, hδ_mem, hdiff, hmvt⟩ := ray_mvt_bound hI hx i hL_diff hZ_bound
  have hq_slope : Tendsto (fun t : ℝ ↦ t⁻¹ * (q t - q 0)) (𝓝[≠] 0) (𝓝 (deriv q 0)) := by
    simpa [slope_def_field, div_eq_inv_mul, zero_add] using
      hasDerivAt_iff_tendsto_slope_zero.mp hq_diff.hasDerivAt
  let S : Set ℝ := (Metric.ball (0 : ℝ) δ \ {0}) ∩ {t | ‖t⁻¹ * (q t - q 0)‖ < |deriv q 0| + 1}
  have hS_l : S ∈ l := Filter.inter_mem
    (hl (sdiff_mem_nhdsWithin_compl (Metric.ball_mem_nhds 0 hδ_pos) {0}))
    (hl (hq_slope.norm.eventually (eventually_lt_nhds
      (by rw [Real.norm_eq_abs]; linarith [abs_nonneg (deriv q 0)]))))
  let limH : Ω → ℝ := {ω | q 0 ≤ L x ω}.indicator (fun ω ↦ f' ω - deriv q 0)
  have hint_tendsto := tendsto_integral_max_diff_slope (g := limH) (c₁ := q)
    (c₂ := fun _ ↦ q 0) hS_l
    (fun _ ht ↦ mem_singleton_iff.not.mp ht.1.2) (fun t ht ↦ hL_int _ (hδ_mem t ht.1.1))
    (hL_int x hx) (hZ_int.add (integrable_const _))
    (fun t ⟨⟨ht_ball, ht_ne⟩, hqt⟩ ω ↦ by
      have ht_pos : 0 < |t| := abs_pos.mpr (mem_singleton_iff.not.mp ht_ne)
      have hf_le : |t|⁻¹ * |f t ω - L x ω| ≤ Z ω := by
        have hm := mul_le_mul_of_nonneg_left (hmvt t ht_ball ω) (inv_nonneg.mpr ht_pos.le)
        rwa [← mul_assoc, mul_comm |t|⁻¹ (Z ω), mul_assoc, inv_mul_cancel₀ ht_pos.ne', mul_one]
          at hm
      have hq_le : |t|⁻¹ * |q t - q 0| ≤ |deriv q 0| + 1 := by
        change ‖t⁻¹ * (q t - q 0)‖ < |deriv q 0| + 1 at hqt
        rw [Real.norm_eq_abs, abs_mul, abs_inv] at hqt; exact hqt.le
      rw [mul_add]; exact add_le_add hf_le hq_le)
    (by simpa only [limH, hq0] using hpt_lim)
  have hf'_int : Integrable f' P := hZ_int.mono' (aestronglyMeasurable_ray_deriv hδ_pos
    (fun t ht ↦ (hL_int _ (hδ_mem t ht)).aestronglyMeasurable)
    (fun ω ↦ hdiff ω 0 (Metric.mem_ball_self hδ_pos)))
    (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hZ_bound x hx ω)
  have hlim_eval : ∫ ω, limH ω ∂P = (∫ ω in {ω | rvValueAtRisk P α (L x) ≤ L x ω}, f' ω ∂P) -
      deriv q 0 * P.real {ω | rvValueAtRisk P α (L x) ≤ L x ω} := by
    simp only [limH, hq0]
    rw [integral_indicator₀ (s := {ω | rvValueAtRisk P α (L x) ≤ L x ω})
        ((hL_int x hx).aemeasurable.nullMeasurable measurableSet_Ici),
      integral_sub hf'_int.integrableOn (integrableOn_const (measure_ne_top _ _)),
      setIntegral_const, smul_eq_mul, mul_comm]
  rw [hlim_eval] at hint_tendsto
  have hcomb := (hq_slope.mono_left hl).add (hint_tendsto.const_mul (1 - α)⁻¹)
  have halg : deriv q 0 + (1 - α)⁻¹ * ((∫ ω in {ω | rvValueAtRisk P α (L x) ≤ L x ω}, f' ω ∂P) -
      deriv q 0 * P.real {ω | rvValueAtRisk P α (L x) ≤ L x ω}) =
      (1 - α)⁻¹ * ((∫ ω in {ω | rvValueAtRisk P α (L x) ≤ L x ω}, f' ω ∂P) -
        deriv q 0 * (P.real {ω | rvValueAtRisk P α (L x) ≤ L x ω} - (1 - α))) := by
    have hne : 1 - α ≠ 0 := (sub_pos.mpr hα.2).ne'; field_simp [hne]; ring
  rw [halg] at hcomb
  refine hcomb.congr' (Filter.eventually_of_mem hS_l fun t ⟨⟨ht_ball, _⟩, _⟩ ↦ ?_)
  have ht_I : x + t • e_i ∈ I := hδ_mem t ht_ball
  dsimp only
  rw [smul_eq_mul, rvExpectedShortfall_eq_ru hα (hL_int _ ht_I),
    rvExpectedShortfall_eq_ru hα (hL_int x hx), ← hq0, integral_const_mul,
    integral_sub (integrable_max_sub_zero (hL_int _ ht_I) (q t))
      (integrable_max_sub_zero (hL_int x hx) (q 0))]
  ring

/-- **First-order partial derivative of Expected Shortfall (`HasDerivAt`, no-atom form)**: when
`(P.map (L x)) {rvValueAtRisk P α (L x)} = 0` and `t ↦ rvValueAtRisk P α (L (x + t • e_i))` is
continuous at `0`, `rvExpectedShortfall P α (L (x + t • e_i))` is differentiable at `0` with
derivative `(1 - α)⁻¹ * ∫ ω in {ω | q_α(x) ≤ L x ω}, ∂_{x_i} L(x)(ω) ∂P`. -/
theorem hasDerivAt_rvExpectedShortfall_of_measure_singleton_eq_zero
    (hI : IsOpen I) (hx : x ∈ I) (i : Fin d) (hα : α ∈ Set.Ioo 0 1)
    (hL_int : ∀ y ∈ I, Integrable (L y) P)
    (hno_atom : (P.map (L x)) {rvValueAtRisk P α (L x)} = 0)
    (hq_cont : ContinuousAt
      (fun t : ℝ ↦ rvValueAtRisk P α (L (x + t • EuclideanSpace.single i 1))) 0)
    (hL_diff : ∀ ω, ContDiffOn ℝ 1 (fun t : ℝ ↦ L (x + t • EuclideanSpace.single i 1) ω)
      {t | x + t • EuclideanSpace.single i 1 ∈ I})
    (hZ_int : Integrable Z P) (hZ_bound : ∀ y ∈ I, ∀ ω,
      |deriv (fun s : ℝ ↦ L (y + s • EuclideanSpace.single i 1) ω) 0| ≤ Z ω) :
    HasDerivAt (fun t : ℝ ↦ rvExpectedShortfall P α (L (x + t • EuclideanSpace.single i 1)))
      ((1 - α)⁻¹ * ∫ ω in {ω | rvValueAtRisk P α (L x) ≤ L x ω},
        deriv (fun t : ℝ ↦ L (x + t • EuclideanSpace.single i 1) ω) 0 ∂P) 0 := by
  set e_i := EuclideanSpace.single i (1 : ℝ)
  set f : ℝ → Ω → ℝ := fun t ω ↦ L (x + t • e_i) ω
  set f' : Ω → ℝ := fun ω ↦ deriv (f · ω) 0
  set q : ℝ → ℝ := fun t ↦ rvValueAtRisk P α (f t)
  set ES : ℝ → ℝ := fun t ↦ rvExpectedShortfall P α (f t)
  have hf0 : f 0 = L x := by ext ω; simp [f]
  have hq0 : q 0 = rvValueAtRisk P α (L x) := by rw [← hf0]
  obtain ⟨δ, hδ_pos, hδ_mem, hdiff, hmvt⟩ := ray_mvt_bound hI hx i hL_diff hZ_bound
  have h_ae_ne : ∀ᵐ ω ∂P, L x ω ≠ q 0 := by
    simp only [ae_iff, Classical.not_not]
    rw [show {ω | L x ω = q 0} = L x ⁻¹' {q 0} from rfl,
      ← Measure.map_apply_of_aemeasurable (hL_int x hx).aemeasurable (measurableSet_singleton _),
      hq0]; exact hno_atom
  let limF : Ω → ℝ := {ω | q 0 ≤ L x ω}.indicator f'
  have hnhds : Metric.ball (0 : ℝ) δ \ {0} ∈ 𝓝[≠] (0 : ℝ) :=
    sdiff_mem_nhdsWithin_compl (Metric.ball_mem_nhds 0 hδ_pos) {0}
  have hlim_c (c : ℝ → ℝ) (hc0 : c 0 = q 0) (hc_cont : ContinuousAt c 0) :
      Tendsto (fun t ↦ (1 - α)⁻¹ * ∫ ω, t⁻¹ * (max (f t ω - c t) 0 - max (L x ω - c t) 0) ∂P)
        (𝓝[≠] 0) (𝓝 ((1 - α)⁻¹ * ∫ ω in {ω | rvValueAtRisk P α (L x) ≤ L x ω}, f' ω ∂P)) := by
    have hdc := (tendsto_integral_max_diff_slope (F := f) (X₀ := L x) (g := limF) (c₁ := c)
      (c₂ := c) hnhds
      (fun _ ht ↦ mem_singleton_iff.not.mp ht.2) (fun t ht ↦ hL_int _ (hδ_mem t ht.1))
      (hL_int x hx) hZ_int
      (fun t ⟨ht_ball, ht_ne⟩ ω ↦ by
        have ht_abs : |t| ≠ 0 := abs_ne_zero.mpr (mem_singleton_iff.not.mp ht_ne)
        rw [sub_self, abs_zero, add_zero]
        exact (mul_le_mul_of_nonneg_left (hmvt t ht_ball ω)
          (inv_nonneg.mpr (abs_nonneg t))).trans_eq (by field_simp [ht_abs]))
      (h_ae_ne.mono fun ω hω ↦ by
        have hd0 : HasDerivAt (f · ω) (f' ω) 0 :=
          (hdiff ω 0 (Metric.mem_ball_self hδ_pos)).hasDerivAt
        have hf0ω : f 0 ω = L x ω := by simp [f]
        have hfc : ContinuousAt (fun t ↦ f t ω - c t) 0 := hd0.continuousAt.sub hc_cont
        have hLc : ContinuousAt (fun t ↦ L x ω - c t) 0 := continuousAt_const.sub hc_cont
        rcases lt_or_gt_of_ne hω with hlt | hgt
        · rw [show limF ω = 0 from indicator_of_notMem (not_le.mpr hlt) f']
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [((hfc.eventually (eventually_lt_nhds (show f 0 ω - c 0 < 0 by
              linarith [hf0ω, hc0]))).and (hLc.eventually (eventually_lt_nhds
              (show L x ω - c 0 < 0 by linarith [hc0])))).filter_mono nhdsWithin_le_nhds]
            with _ ⟨ht1, ht2⟩
          simp only [max_eq_right ht1.le, max_eq_right ht2.le, sub_self, mul_zero]
        · rw [show limF ω = f' ω from indicator_of_mem hgt.le f']
          have hsl : Tendsto (fun t : ℝ ↦ t⁻¹ * (f t ω - f 0 ω)) (𝓝[≠] 0) (𝓝 (f' ω)) := by
            simpa [slope_def_field, div_eq_inv_mul, zero_add] using
              hasDerivAt_iff_tendsto_slope_zero.mp hd0
          refine hsl.congr' ?_
          filter_upwards [((hfc.eventually (eventually_gt_nhds (show 0 < f 0 ω - c 0 by
              linarith [hf0ω, hc0]))).and (hLc.eventually (eventually_gt_nhds
              (show 0 < L x ω - c 0 by linarith [hc0])))).filter_mono nhdsWithin_le_nhds]
            with _ ⟨ht1, ht2⟩
          rw [max_eq_left ht1.le, max_eq_left ht2.le, hf0ω]; ring)).const_mul (1 - α)⁻¹
    simpa only [limF, hq0, integral_indicator₀ (s := {ω | rvValueAtRisk P α (L x) ≤ L x ω})
      ((hL_int x hx).aemeasurable.nullMeasurable measurableSet_Ici)] using hdc
  have hint_u := hlim_c (fun _ ↦ q 0) rfl continuousAt_const
  have hint_l := hlim_c q rfl hq_cont
  let Qu : ℝ → Ω → ℝ := fun t ω ↦ t⁻¹ * (max (f t ω - q 0) 0 - max (L x ω - q 0) 0)
  let Ql : ℝ → Ω → ℝ := fun t ω ↦ t⁻¹ * (max (f t ω - q t) 0 - max (L x ω - q t) 0)
  have hsqueeze : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      min ((1 - α)⁻¹ * ∫ ω, Qu t ω ∂P) ((1 - α)⁻¹ * ∫ ω, Ql t ω ∂P) ≤ t⁻¹ • (ES (0 + t) - ES 0) ∧
        t⁻¹ • (ES (0 + t) - ES 0) ≤
          max ((1 - α)⁻¹ * ∫ ω, Qu t ω ∂P) ((1 - α)⁻¹ * ∫ ω, Ql t ω ∂P) := by
    filter_upwards [hnhds] with t ⟨ht_ball, ht_ne⟩
    have ht_I : x + t • e_i ∈ I := hδ_mem t ht_ball
    have hES_t_eq := rvExpectedShortfall_eq_ru hα (hL_int _ ht_I)
    have hES_t_le := rvExpectedShortfall_le_ru hα (hL_int _ ht_I) (q 0)
    have hES_0_eq : ES 0 = q 0 + (1 - α)⁻¹ * ∫ ω, max (L x ω - q 0) 0 ∂P := by
      simpa only [ES, hf0, q] using rvExpectedShortfall_eq_ru hα (hL_int x hx)
    have hES_0_le : ES 0 ≤ q t + (1 - α)⁻¹ * ∫ ω, max (L x ω - q t) 0 ∂P := by
      simpa only [ES, hf0] using rvExpectedShortfall_le_ru hα (hL_int x hx) (q t)
    have hdu : ES t - ES 0 ≤
        (1 - α)⁻¹ * ((∫ ω, max (f t ω - q 0) 0 ∂P) - ∫ ω, max (L x ω - q 0) 0 ∂P) := by
      dsimp only [ES, f, q] at *; linarith
    have hdl : (1 - α)⁻¹ * ((∫ ω, max (f t ω - q t) 0 ∂P) - ∫ ω, max (L x ω - q t) 0 ∂P) ≤
        ES t - ES 0 := by dsimp only [ES, f, q] at *; linarith
    have hQu : (1 - α)⁻¹ * (∫ ω, Qu t ω ∂P) =
        t⁻¹ * ((1 - α)⁻¹ * ((∫ ω, max (f t ω - q 0) 0 ∂P) - ∫ ω, max (L x ω - q 0) 0 ∂P)) := by
      simp only [Qu, integral_const_mul]; rw [integral_sub (integrable_max_sub_zero
        (hL_int _ ht_I) (q 0)) (integrable_max_sub_zero (hL_int x hx) (q 0))]; ring
    have hQl : (1 - α)⁻¹ * (∫ ω, Ql t ω ∂P) =
        t⁻¹ * ((1 - α)⁻¹ * ((∫ ω, max (f t ω - q t) 0 ∂P) - ∫ ω, max (L x ω - q t) 0 ∂P)) := by
      simp only [Ql, integral_const_mul]; rw [integral_sub (integrable_max_sub_zero
        (hL_int _ ht_I) (q t)) (integrable_max_sub_zero (hL_int x hx) (q t))]; ring
    rw [zero_add, smul_eq_mul, hQu, hQl]
    exact (lt_or_gt_of_ne (mem_singleton_iff.not.mp ht_ne)).elim
      (fun hn ↦ ⟨(min_le_left _ _).trans (mul_le_mul_of_nonpos_left hdu (inv_nonpos.mpr hn.le)),
        (mul_le_mul_of_nonpos_left hdl (inv_nonpos.mpr hn.le)).trans (le_max_right _ _)⟩)
      (fun hp ↦ ⟨(min_le_right _ _).trans (mul_le_mul_of_nonneg_left hdl (inv_nonneg.mpr hp.le)),
        (mul_le_mul_of_nonneg_left hdu (inv_nonneg.mpr hp.le)).trans (le_max_left _ _)⟩)
  exact hasDerivAt_iff_tendsto_slope_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [min_self] using hint_u.min hint_l)
    (by simpa only [max_self] using hint_u.max hint_l)
    (hsqueeze.mono fun _ h ↦ h.1) (hsqueeze.mono fun _ h ↦ h.2))

/-- **First-order partial derivative of Expected Shortfall (`deriv`, no-atom form)**. -/
theorem deriv_rvExpectedShortfall_of_measure_singleton_eq_zero
    (hI : IsOpen I) (hx : x ∈ I) (i : Fin d) (hα : α ∈ Set.Ioo 0 1)
    (hL_int : ∀ y ∈ I, Integrable (L y) P)
    (hno_atom : (P.map (L x)) {rvValueAtRisk P α (L x)} = 0)
    (hq_cont : ContinuousAt
      (fun t : ℝ ↦ rvValueAtRisk P α (L (x + t • EuclideanSpace.single i 1))) 0)
    (hL_diff : ∀ ω, ContDiffOn ℝ 1 (fun t : ℝ ↦ L (x + t • EuclideanSpace.single i 1) ω)
      {t | x + t • EuclideanSpace.single i 1 ∈ I})
    (hZ_int : Integrable Z P) (hZ_bound : ∀ y ∈ I, ∀ ω,
      |deriv (fun s : ℝ ↦ L (y + s • EuclideanSpace.single i 1) ω) 0| ≤ Z ω) :
    deriv (fun t : ℝ ↦ rvExpectedShortfall P α (L (x + t • EuclideanSpace.single i 1))) 0 =
      (1 - α)⁻¹ * ∫ ω in {ω | rvValueAtRisk P α (L x) ≤ L x ω},
        deriv (fun t : ℝ ↦ L (x + t • EuclideanSpace.single i 1) ω) 0 ∂P :=
  (hasDerivAt_rvExpectedShortfall_of_measure_singleton_eq_zero hI hx i hα hL_int hno_atom hq_cont
    hL_diff hZ_int hZ_bound).deriv

/-- **First-order partial derivative of Expected Shortfall (`HasDerivAt`, `HasPDF` form)**. -/
theorem hasDerivAt_rvExpectedShortfall_of_hasPDF
    (hI : IsOpen I) (hx : x ∈ I) (i : Fin d) (hα : α ∈ Set.Ioo 0 1)
    (hL_int : ∀ y ∈ I, Integrable (L y) P) [HasPDF (L x) P]
    (hq_cont : ContinuousAt
      (fun t : ℝ ↦ rvValueAtRisk P α (L (x + t • EuclideanSpace.single i 1))) 0)
    (hL_diff : ∀ ω, ContDiffOn ℝ 1 (fun t : ℝ ↦ L (x + t • EuclideanSpace.single i 1) ω)
      {t | x + t • EuclideanSpace.single i 1 ∈ I})
    (hZ_int : Integrable Z P) (hZ_bound : ∀ y ∈ I, ∀ ω,
      |deriv (fun s : ℝ ↦ L (y + s • EuclideanSpace.single i 1) ω) 0| ≤ Z ω) :
    HasDerivAt (fun t : ℝ ↦ rvExpectedShortfall P α (L (x + t • EuclideanSpace.single i 1)))
      ((1 - α)⁻¹ * ∫ ω in {ω | rvValueAtRisk P α (L x) ≤ L x ω},
        deriv (fun t : ℝ ↦ L (x + t • EuclideanSpace.single i 1) ω) 0 ∂P) 0 :=
  hasDerivAt_rvExpectedShortfall_of_measure_singleton_eq_zero hI hx i hα hL_int
    ((HasPDF.absolutelyContinuous (μ := volume) : P.map (L x) ≪ volume) (measure_singleton _))
    hq_cont hL_diff hZ_int hZ_bound

/-- **First-order partial derivative of Expected Shortfall (`deriv`, `HasPDF` form)**. -/
theorem deriv_rvExpectedShortfall_of_hasPDF
    (hI : IsOpen I) (hx : x ∈ I) (i : Fin d) (hα : α ∈ Set.Ioo 0 1)
    (hL_int : ∀ y ∈ I, Integrable (L y) P) [HasPDF (L x) P]
    (hq_cont : ContinuousAt
      (fun t : ℝ ↦ rvValueAtRisk P α (L (x + t • EuclideanSpace.single i 1))) 0)
    (hL_diff : ∀ ω, ContDiffOn ℝ 1 (fun t : ℝ ↦ L (x + t • EuclideanSpace.single i 1) ω)
      {t | x + t • EuclideanSpace.single i 1 ∈ I})
    (hZ_int : Integrable Z P) (hZ_bound : ∀ y ∈ I, ∀ ω,
      |deriv (fun s : ℝ ↦ L (y + s • EuclideanSpace.single i 1) ω) 0| ≤ Z ω) :
    deriv (fun t : ℝ ↦ rvExpectedShortfall P α (L (x + t • EuclideanSpace.single i 1))) 0 =
      (1 - α)⁻¹ * ∫ ω in {ω | rvValueAtRisk P α (L x) ≤ L x ω},
        deriv (fun t : ℝ ↦ L (x + t • EuclideanSpace.single i 1) ω) 0 ∂P :=
  (hasDerivAt_rvExpectedShortfall_of_hasPDF hI hx i hα hL_int hq_cont hL_diff hZ_int
    hZ_bound).deriv

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] in
private lemma tendsto_ray_max_slope_trichotomy {l : Filter ℝ} (hl : l ≤ 𝓝[≠] 0) (i : Fin d)
    (ω : Ω) {q₀ dL dq : ℝ} {q : ℝ → ℝ} (hq0 : q 0 = q₀)
    (hdL : HasDerivAt (fun t : ℝ ↦ L (x + t • EuclideanSpace.single i 1) ω) dL 0)
    (hdq : HasDerivAt q dq 0)
    (heq_case : L x ω = q₀ → ∀ h : ℝ → ℝ,
      h = (fun t ↦ L (x + t • EuclideanSpace.single i 1) ω - q t) →
      HasDerivAt h (dL - dq) 0 → h 0 = 0 →
      Tendsto (fun t : ℝ ↦ t⁻¹ * (max (h t) 0 - max (h 0) 0)) l (𝓝 (dL - dq))) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * (max (L (x + t • EuclideanSpace.single i 1) ω - q t) 0 -
        max (L x ω - q₀) 0)) l
      (𝓝 ({ω' : Ω | q₀ ≤ L x ω'}.indicator (fun _ ↦ dL - dq) ω)) := by
  let h : ℝ → ℝ := fun t ↦ L (x + t • EuclideanSpace.single i 1) ω - q t
  have hh0 : h 0 = L x ω - q₀ := by simp [h, hq0]
  have hd_h : HasDerivAt h (dL - dq) 0 := hdL.sub hdq
  have hconv : (fun t ↦ t⁻¹ * (max (L (x + t • EuclideanSpace.single i 1) ω - q t) 0 -
      max (L x ω - q₀) 0)) = fun t ↦ t⁻¹ * (max (h t) 0 - max (h 0) 0) := by ext t; rw [hh0]
  rw [hconv]
  rcases lt_trichotomy (L x ω) q₀ with hlt | heq | hgt
  · rw [indicator_of_notMem (show ¬q₀ ≤ L x ω from not_le.mpr hlt)]
    exact tendsto_max_slope_of_lt (hl.trans nhdsWithin_le_nhds) hd_h.continuousAt
      (by linarith [hh0, hlt])
  · rw [indicator_of_mem (show q₀ ≤ L x ω from heq.symm.le)]
    exact heq_case heq h rfl hd_h (by linarith [hh0, heq])
  · rw [indicator_of_mem (show q₀ ≤ L x ω from hgt.le)]
    exact tendsto_max_slope_of_gt hl hd_h (by linarith [hh0, hgt])

/-- **First-order right-hand partial derivative of Expected Shortfall for general possibly-atomic
losses**: under VaR differentiability at `0` and ray monotonicity on `{L(x) = q_α(x)}`. -/
theorem hasDerivWithinAt_Ici_rvExpectedShortfall_of_monotoneOn
    (hI : IsOpen I) (hx : x ∈ I) (i : Fin d) (hα : α ∈ Set.Ioo 0 1)
    (hL_int : ∀ y ∈ I, Integrable (L y) P)
    (hq_diff : DifferentiableAt ℝ
      (fun t : ℝ ↦ rvValueAtRisk P α (L (x + t • EuclideanSpace.single i 1))) 0)
    (hL_diff : ∀ ω, ContDiffOn ℝ 1 (fun t : ℝ ↦ L (x + t • EuclideanSpace.single i 1) ω)
      {t | x + t • EuclideanSpace.single i 1 ∈ I})
    (hZ_int : Integrable Z P) (hZ_bound : ∀ y ∈ I, ∀ ω,
      |deriv (fun s : ℝ ↦ L (y + s • EuclideanSpace.single i 1) ω) 0| ≤ Z ω)
    (hmono : ∀ ω, L x ω = rvValueAtRisk P α (L x) →
      MonotoneOn (fun t : ℝ ↦ L (x + t • EuclideanSpace.single i 1) ω -
        rvValueAtRisk P α (L (x + t • EuclideanSpace.single i 1)))
        {t | x + t • EuclideanSpace.single i 1 ∈ I}) :
    HasDerivWithinAt
      (fun t : ℝ ↦ rvExpectedShortfall P α (L (x + t • EuclideanSpace.single i 1)))
      ((1 - α)⁻¹ * ((∫ ω in {ω | rvValueAtRisk P α (L x) ≤ L x ω},
          deriv (fun t : ℝ ↦ L (x + t • EuclideanSpace.single i 1) ω) 0 ∂P) -
        deriv (fun t : ℝ ↦ rvValueAtRisk P α (L (x + t • EuclideanSpace.single i 1))) 0 *
          (P.real {ω | rvValueAtRisk P α (L x) ≤ L x ω} - (1 - α)))) (Set.Ici 0) 0 := by
  have hgt_le_ne : (𝓝[>] (0 : ℝ)) ≤ 𝓝[≠] 0 := nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht
  obtain ⟨δ, hδ_pos, hδ_mem, hdiff, _⟩ := ray_mvt_bound hI hx i hL_diff hZ_bound
  have hlim := tendsto_ru_slope_filter hgt_le_ne hI hx i hα hL_int hq_diff hL_diff hZ_int hZ_bound
    (ae_of_all _ fun ω ↦ tendsto_ray_max_slope_trichotomy hgt_le_ne i ω (by simp)
      (hdiff ω 0 (Metric.mem_ball_self hδ_pos)).hasDerivAt hq_diff.hasDerivAt
      fun heq h hh_def hd_h hh0 ↦ by
        refine ((hasDerivAt_iff_tendsto_slope_zero.mp hd_h).mono_left hgt_le_ne).congr'
          (Filter.eventually_of_mem (Ioo_mem_nhdsGT hδ_pos) fun t ht ↦ ?_)
        have ht_ball : t ∈ Metric.ball (0 : ℝ) δ := by
          rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos ht.1]; exact ht.2
        have hnn : 0 ≤ h t := by
          have hm := hmono ω heq (by simp [hx]) (hδ_mem t ht_ball) ht.1.le
          rw [← hh_def] at hm; exact hh0 ▸ hm
        dsimp only; rw [zero_add, smul_eq_mul, max_eq_left hnn, hh0, max_self])
  rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope,
    show 𝓝[Set.Ioi (0 : ℝ) \ {0}] (0 : ℝ) = 𝓝[>] 0 by congr 1; ext t; simp [mem_Ioi]]
  exact hlim.congr fun t ↦ by simp [slope_def_module]

/-- **First-order two-sided partial derivative of Expected Shortfall for general possibly-atomic
losses (`HasDerivAt`)**: when `∂_{x_i}(L(x) - q_α(x)) = 0` holds `P`-a.e. on `{L(x) = q_α(x)}`. -/
theorem hasDerivAt_rvExpectedShortfall_of_ae_deriv_eq_zero
    (hI : IsOpen I) (hx : x ∈ I) (i : Fin d) (hα : α ∈ Set.Ioo 0 1)
    (hL_int : ∀ y ∈ I, Integrable (L y) P)
    (hq_diff : DifferentiableAt ℝ
      (fun t : ℝ ↦ rvValueAtRisk P α (L (x + t • EuclideanSpace.single i 1))) 0)
    (hL_diff : ∀ ω, ContDiffOn ℝ 1 (fun t : ℝ ↦ L (x + t • EuclideanSpace.single i 1) ω)
      {t | x + t • EuclideanSpace.single i 1 ∈ I})
    (hZ_int : Integrable Z P) (hZ_bound : ∀ y ∈ I, ∀ ω,
      |deriv (fun s : ℝ ↦ L (y + s • EuclideanSpace.single i 1) ω) 0| ≤ Z ω)
    (hae_zero : ∀ᵐ ω ∂P, L x ω = rvValueAtRisk P α (L x) →
      deriv (fun t : ℝ ↦ L (x + t • EuclideanSpace.single i 1) ω -
        rvValueAtRisk P α (L (x + t • EuclideanSpace.single i 1))) 0 = 0) :
    HasDerivAt (fun t : ℝ ↦ rvExpectedShortfall P α (L (x + t • EuclideanSpace.single i 1)))
      ((1 - α)⁻¹ * ((∫ ω in {ω | rvValueAtRisk P α (L x) ≤ L x ω},
          deriv (fun t : ℝ ↦ L (x + t • EuclideanSpace.single i 1) ω) 0 ∂P) -
        deriv (fun t : ℝ ↦ rvValueAtRisk P α (L (x + t • EuclideanSpace.single i 1))) 0 *
          (P.real {ω | rvValueAtRisk P α (L x) ≤ L x ω} - (1 - α)))) 0 := by
  obtain ⟨δ, hδ_pos, _, hdiff, _⟩ := ray_mvt_bound hI hx i hL_diff hZ_bound
  have hlim := tendsto_ru_slope_filter le_rfl hI hx i hα hL_int hq_diff hL_diff hZ_int hZ_bound
    (hae_zero.mono fun ω hω_zero ↦ tendsto_ray_max_slope_trichotomy le_rfl i ω (by simp)
      (hdiff ω 0 (Metric.mem_ball_self hδ_pos)).hasDerivAt hq_diff.hasDerivAt
      fun heq h hh_def hd_h _ ↦ by
        have hdz := hd_h.deriv ▸ (hh_def.symm ▸ hω_zero heq)
        have hsl : Tendsto (fun t : ℝ ↦ ‖t⁻¹ * (h t - h 0)‖) (𝓝[≠] 0) (𝓝 0) := by
          simpa only [zero_add, smul_eq_mul, hdz, norm_zero] using
            (hasDerivAt_iff_tendsto_slope_zero.mp hd_h).norm
        rw [hdz, tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) hsl
        simp only [Real.norm_eq_abs, abs_mul, abs_inv]
        exact mul_le_mul_of_nonneg_left (abs_max_zero_sub_max_zero_le _ _)
          (inv_nonneg.mpr (abs_nonneg t)))
  exact hasDerivAt_iff_tendsto_slope_zero.mpr
    (by simpa only [zero_add, zero_smul, add_zero] using hlim)

/-- **First-order two-sided partial derivative of Expected Shortfall for general possibly-atomic
losses (`deriv`)**. -/
theorem deriv_rvExpectedShortfall_of_ae_deriv_eq_zero
    (hI : IsOpen I) (hx : x ∈ I) (i : Fin d) (hα : α ∈ Set.Ioo 0 1)
    (hL_int : ∀ y ∈ I, Integrable (L y) P)
    (hq_diff : DifferentiableAt ℝ
      (fun t : ℝ ↦ rvValueAtRisk P α (L (x + t • EuclideanSpace.single i 1))) 0)
    (hL_diff : ∀ ω, ContDiffOn ℝ 1 (fun t : ℝ ↦ L (x + t • EuclideanSpace.single i 1) ω)
      {t | x + t • EuclideanSpace.single i 1 ∈ I})
    (hZ_int : Integrable Z P) (hZ_bound : ∀ y ∈ I, ∀ ω,
      |deriv (fun s : ℝ ↦ L (y + s • EuclideanSpace.single i 1) ω) 0| ≤ Z ω)
    (hae_zero : ∀ᵐ ω ∂P, L x ω = rvValueAtRisk P α (L x) →
      deriv (fun t : ℝ ↦ L (x + t • EuclideanSpace.single i 1) ω -
        rvValueAtRisk P α (L (x + t • EuclideanSpace.single i 1))) 0 = 0) :
    deriv (fun t : ℝ ↦ rvExpectedShortfall P α (L (x + t • EuclideanSpace.single i 1))) 0 =
      (1 - α)⁻¹ * ((∫ ω in {ω | rvValueAtRisk P α (L x) ≤ L x ω},
          deriv (fun t : ℝ ↦ L (x + t • EuclideanSpace.single i 1) ω) 0 ∂P) -
        deriv (fun t : ℝ ↦ rvValueAtRisk P α (L (x + t • EuclideanSpace.single i 1))) 0 *
          (P.real {ω | rvValueAtRisk P α (L x) ≤ L x ω} - (1 - α))) :=
  (hasDerivAt_rvExpectedShortfall_of_ae_deriv_eq_zero hI hx i hα hL_int hq_diff hL_diff hZ_int
    hZ_bound hae_zero).deriv

end FirstOrderExpectedShortfall

end Papers.arxiv_2406_18180
