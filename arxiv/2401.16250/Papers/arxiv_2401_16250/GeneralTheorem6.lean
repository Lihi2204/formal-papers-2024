module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Griebel, Tim Jahn, "Efficient
   solution of ill-posed integral equations through averaging", arXiv:2401.16250,
   https://arxiv.org/abs/2401.16250, DOI: https://doi.org/10.1093/imanum/draf038. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_16250.GeneralTheorem4

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Block-Averaged General Quadrature Estimator and Theorem 6

This module formalizes Theorem `\ref{t6}` of Griebel and Jahn (2025), `arXiv:2401.16250`, for the
block-averaged coarse-grid quadrature spectral cut-off estimator
`\overline{\tilde{f}}^\delta_{k, m_o}` (`m_o = m / o`) under Assumption `\ref{a1}`:

1. **Exact output regularity**: differentiation under the integral sign on `(0, 1)` for
   `g(x) = (K f)(x) = ∫_0^1 κ(x, y) f(y) dy`, showing `g''(x) = ∫_0^1 ∂_x² κ(x, y) f(y) dy` and
   `‖g''‖_∞ ≤ C_K ‖f‖`.
2. **Midpoint grid symmetry (`\eqref{t6e2}`) and systematic averaging bias (`\eqref{t6e1}`)**:
   cancellation of the first-order Taylor term on midpoint blocks and the sharp squared-norm bound
   `‖\overline{g}_{m_o} - g_{m_o}‖² ≤ ‖g''‖_∞² / (9 * 64 * m_o³)`.
3. **Averaged data propagation error**: expected squared error bound combining variance reduction
   `(4 δ² / m) ∑_{j=0}^k σ_j⁻²` with the diagonal and cross-term systematic averaging bias.
4. **Main Theorem `\ref{t6}`**: root-mean-square error bounds unconditionally with explicit kernel
   projection, on `(\ker K)^\perp`, for injective `K`, and under a spectral gap `\psi_+(k) = k`.

## Main declarations

- `fredholmEval`, `fredholmEval_midpointGrid_eq_generalExactData`, `fredholmEvalSecondDerivSup`
- `hasDerivAt_fredholmEval`, `hasDerivAt_deriv_fredholmEval`, `iteratedDeriv_two_fredholmEval`,
  `abs_iteratedDeriv_two_fredholmEval_le`, `fredholmEvalSecondDerivSup_nonneg`,
  `abs_iteratedDeriv_two_fredholmEval_le_sup`, `fredholmEvalSecondDerivSup_le`
- `generalBlockAvgBias`, `midpointGrid_block_sub_coarse`, `sum_midpointGrid_sub_coarse_eq_zero`,
  `sum_midpoint_offset_sq`, `norm_sq_generalBlockAvgBias_le`
- `integrable_norm_sq_generalAveragedDataErr`, `integrable_norm_sq_generalAveragedEstimator_sub`,
  `general_averaged_data_prop_bound`
- `generalAveragedDataPropBound`, `general_averaged_estimator_error_bound_unconditional`,
  `general_averaged_estimator_error_bound_mem_ker_orthogonal`,
  `general_averaged_estimator_error_bound_of_injective`,
  `general_averaged_estimator_error_bound_of_spectral_gap`

## Source correspondence

- `\eqref{t6e1}`: `norm_sq_generalBlockAvgBias_le`
- `\eqref{t6e2}`: `midpointGrid_block_sub_coarse`, `sum_midpointGrid_sub_coarse_eq_zero`
- `\label{t6}`: `general_averaged_estimator_error_bound_mem_ker_orthogonal`,
  `general_averaged_estimator_error_bound_unconditional`,
  `general_averaged_estimator_error_bound_of_injective`,
  `general_averaged_estimator_error_bound_of_spectral_gap`

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_16250

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators InnerProductSpace Topology

/-! ### Exact Integral Output `g = K f`, Differentiation Under the Integral Sign, and `‖g''‖_∞` -/

section ExactOutputRegularity

/-- Exact integral output `g(x) = (K f)(x) = ∫_0^1 κ(x, y) f(y) dy`. -/
def fredholmEval (κ : ℝ → ℝ → ℝ) (f : Lp ℝ 2 unitIccMeasure) (x : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..1, κ x y * f y
theorem fredholmEval_def (κ : ℝ → ℝ → ℝ) (f : Lp ℝ 2 unitIccMeasure) :
    fredholmEval κ f = fun x ↦ ∫ y in (0 : ℝ)..1, κ x y * f y := by rfl
@[simp] theorem fredholmEval_apply (κ : ℝ → ℝ → ℝ) (f : Lp ℝ 2 unitIccMeasure) (x : ℝ) :
    fredholmEval κ f x = ∫ y in (0 : ℝ)..1, κ x y * f y := by rfl

/-- Evaluating `fredholmEval κ f` on the midpoint grid recovers `generalExactData`. -/
theorem fredholmEval_midpointGrid_eq_generalExactData (κ : ℝ → ℝ → ℝ) {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) (m : ℕ) (f : Lp ℝ 2 unitIccMeasure) (l : Fin m) :
    fredholmEval κ f (midpointGrid m l) = generalExactData κ hκ m f l := by
  rw [fredholmEval_apply, generalExactData_apply]

/-- Supremum norm `‖g''‖_∞ = sup_{x ∈ (0, 1)} |g''(x)|` of the second derivative of `g = K f`. -/
def fredholmEvalSecondDerivSup (κ : ℝ → ℝ → ℝ) (f : Lp ℝ 2 unitIccMeasure) : ℝ :=
  sSup ((fun x ↦ |iteratedDeriv 2 (fredholmEval κ f) x|) '' Set.Ioo (0 : ℝ) 1)
theorem fredholmEvalSecondDerivSup_def (κ : ℝ → ℝ → ℝ) (f : Lp ℝ 2 unitIccMeasure) :
    fredholmEvalSecondDerivSup κ f =
      sSup ((fun x ↦ |iteratedDeriv 2 (fredholmEval κ f) x|) '' Set.Ioo (0 : ℝ) 1) := by rfl

private lemma isFiniteMeasure_unitIcc_t6 : IsFiniteMeasure unitIccMeasure := by
  change IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)); exact ⟨by simp [Real.volume_Icc]⟩
private lemma unitIcc_real_univ_t6 : unitIccMeasure.real Set.univ = 1 := by
  change (volume.restrict (Set.Icc (0 : ℝ) 1)).real Set.univ = 1
  simp [Measure.real, Real.volume_Icc]
private lemma integral_unitIcc_eq_intervalIntegral_t6 (φ : ℝ → ℝ) :
    ∫ y, φ y ∂unitIccMeasure = ∫ y in (0 : ℝ)..1, φ y := by
  change ∫ y, φ y ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) = _
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
private lemma ae_mem_unitIcc_t6 : ∀ᵐ y ∂unitIccMeasure, y ∈ Set.Icc (0 : ℝ) 1 := by
  change ∀ᵐ y ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), y ∈ Set.Icc (0 : ℝ) 1
  exact ae_restrict_mem measurableSet_Icc
private lemma differentiableAt_deriv_of_contDiffAt_two {φ : ℝ → ℝ} {t : ℝ}
    (hφ : ContDiffAt ℝ 2 φ t) : DifferentiableAt ℝ (deriv φ) t := by
  have h : DifferentiableAt ℝ (fun s ↦ (fderiv ℝ φ s) 1) t :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp t
      ((hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
  simpa only [fderiv_apply_one_eq_deriv] using h
private lemma aestronglyMeasurable_deriv_fst {g : ℝ → ℝ → ℝ}
    (hg_meas : ∀ x ∈ Set.Ioo (0 : ℝ) 1, AEStronglyMeasurable (g x) unitIccMeasure)
    (hg_diff : ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      DifferentiableAt ℝ (fun t ↦ g t y) x) {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ioo (0 : ℝ) 1) :
    AEStronglyMeasurable (fun y ↦ deriv (fun t ↦ g t y) x₀) unitIccMeasure := by
  let h : ℕ → ℝ := fun n ↦ (1 - x₀) / ((n : ℝ) + 2)
  have hh_pos : ∀ n : ℕ, 0 < h n := fun n ↦ div_pos (sub_pos.mpr hx₀.2) (by positivity)
  have hh_mem : ∀ n : ℕ, x₀ + h n ∈ Set.Ioo (0 : ℝ) 1 := fun n ↦ by
    have hlt : h n < 1 - x₀ := (div_lt_iff₀ (by positivity)).mpr (by nlinarith [sub_pos.mpr hx₀.2])
    exact ⟨by linarith [hx₀.1, hh_pos n], by linarith⟩
  have hh_tendsto : Tendsto h atTop (𝓝[≠] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n ↦ (hh_pos n).ne'⟩
    simpa [h] using tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun n y ↦ (h n)⁻¹ * (g (x₀ + h n) y - g x₀ y))
    (fun n ↦ ((hg_meas (x₀ + h n) (hh_mem n)).sub (hg_meas x₀ hx₀)).const_mul (h n)⁻¹) ?_
  filter_upwards [ae_mem_unitIcc_t6] with y hy
  simpa [Function.comp_def, smul_eq_mul] using
    (hasDerivAt_iff_tendsto_slope_zero.mp (hg_diff y hy x₀ hx₀).hasDerivAt).comp hh_tendsto
private lemma aestronglyMeasurable_kernel_snd {κ : ℝ → ℝ → ℝ} {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    AEStronglyMeasurable (κ x) unitIccMeasure := by
  change AEStronglyMeasurable (κ x) (volume.restrict (Set.Icc (0 : ℝ) 1))
  exact (hκ.contDiffOn_snd x hx).continuousOn.aestronglyMeasurable measurableSet_Icc
private lemma aestronglyMeasurable_deriv_kernel_fst {κ : ℝ → ℝ → ℝ} {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    AEStronglyMeasurable (fun y ↦ deriv (fun t ↦ κ t y) x) unitIccMeasure :=
  aestronglyMeasurable_deriv_fst
    (fun t ht ↦ aestronglyMeasurable_kernel_snd hκ (Set.Ioo_subset_Icc_self ht))
    (fun y hy t ht ↦ ((hκ.contDiffOn_fst y hy).contDiffAt
      (Icc_mem_nhds ht.1 ht.2)).differentiableAt (by norm_num)) hx
private lemma aestronglyMeasurable_iteratedDeriv_two_kernel_fst {κ : ℝ → ℝ → ℝ} {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    AEStronglyMeasurable (fun y ↦ iteratedDeriv 2 (fun t ↦ κ t y) x) unitIccMeasure := by
  have hmeas := aestronglyMeasurable_deriv_fst (g := fun t y ↦ deriv (fun s ↦ κ s y) t)
    (fun t ht ↦ aestronglyMeasurable_deriv_kernel_fst hκ ht)
    (fun y hy t ht ↦ differentiableAt_deriv_of_contDiffAt_two
      ((hκ.contDiffOn_fst y hy).contDiffAt (Icc_mem_nhds ht.1 ht.2))) hx
  have heq : (fun y ↦ iteratedDeriv 2 (fun t ↦ κ t y) x) =
      fun y ↦ deriv (fun t ↦ deriv (fun s ↦ κ s y) t) x :=
    funext fun y ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one]
  rwa [heq]
private lemma integrable_of_bound_mul_lp {φ : ℝ → ℝ} {C : ℝ}
    (hmeas : AEStronglyMeasurable φ unitIccMeasure)
    (hbound : ∀ y ∈ Set.Icc (0 : ℝ) 1, |φ y| ≤ C) (f : Lp ℝ 2 unitIccMeasure) :
    Integrable (fun y ↦ φ y * f y) unitIccMeasure := by
  have : IsFiniteMeasure unitIccMeasure := isFiniteMeasure_unitIcc_t6
  exact (MemLp.of_bound (p := 2) hmeas C (ae_mem_unitIcc_t6.mono fun y hy ↦ by
    rw [Real.norm_eq_abs]; exact hbound y hy)).integrable_mul (Lp.memLp f)

/-- Differentiation under the integral sign (first derivative) for `fredholmEval κ f` on
`(0, 1)`. -/
theorem hasDerivAt_fredholmEval {κ : ℝ → ℝ → ℝ} {C_K : ℝ} (hκ : IsC2KernelBound κ C_K)
    (f : Lp ℝ 2 unitIccMeasure) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fredholmEval κ f) (∫ y in (0 : ℝ)..1, deriv (fun t ↦ κ t y) x * f y) x := by
  have : IsFiniteMeasure unitIccMeasure := isFiniteMeasure_unitIcc_t6
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := unitIccMeasure)
    (s := Set.Ioo (0 : ℝ) 1) (F := fun t y ↦ κ t y * f y)
    (F' := fun t y ↦ deriv (fun s ↦ κ s y) t * f y) (bound := fun y ↦ C_K * |f y|)
    (isOpen_Ioo.mem_nhds hx)
    (eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun t ht ↦
      (aestronglyMeasurable_kernel_snd hκ (Set.Ioo_subset_Icc_self ht)).mul
        (Lp.aestronglyMeasurable f))
    (integrable_of_bound_mul_lp (aestronglyMeasurable_kernel_snd hκ (Set.Ioo_subset_Icc_self hx))
      (fun y hy ↦ hκ.abs_le x (Set.Ioo_subset_Icc_self hx) y hy) f)
    ((aestronglyMeasurable_deriv_kernel_fst hκ hx).mul (Lp.aestronglyMeasurable f))
    (ae_mem_unitIcc_t6.mono fun y hy t ht ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hκ.abs_deriv_fst_le t ht y hy) (abs_nonneg _))
    (((Lp.memLp f).integrable one_le_two).abs.const_mul C_K)
    (ae_mem_unitIcc_t6.mono fun y hy t ht ↦
      (((hκ.contDiffOn_fst y hy).contDiffAt (Icc_mem_nhds ht.1 ht.2)).differentiableAt
        (by norm_num)).hasDerivAt.mul_const (f y))
  have hfun : fredholmEval κ f = fun t ↦ ∫ y, κ t y * f y ∂unitIccMeasure :=
    funext fun t ↦ (integral_unitIcc_eq_intervalIntegral_t6 _).symm
  rw [hfun, ← integral_unitIcc_eq_intervalIntegral_t6]
  exact hres.2

/-- Differentiation under the integral sign (second derivative) for `fredholmEval κ f` on
`(0, 1)`. -/
theorem hasDerivAt_deriv_fredholmEval {κ : ℝ → ℝ → ℝ} {C_K : ℝ} (hκ : IsC2KernelBound κ C_K)
    (f : Lp ℝ 2 unitIccMeasure) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (deriv (fredholmEval κ f))
      (∫ y in (0 : ℝ)..1, iteratedDeriv 2 (fun t ↦ κ t y) x * f y) x := by
  have : IsFiniteMeasure unitIccMeasure := isFiniteMeasure_unitIcc_t6
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := unitIccMeasure)
    (s := Set.Ioo (0 : ℝ) 1) (F := fun t y ↦ deriv (fun s ↦ κ s y) t * f y)
    (F' := fun t y ↦ iteratedDeriv 2 (fun s ↦ κ s y) t * f y) (bound := fun y ↦ C_K * |f y|)
    (isOpen_Ioo.mem_nhds hx)
    (eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun t ht ↦
      (aestronglyMeasurable_deriv_kernel_fst hκ ht).mul (Lp.aestronglyMeasurable f))
    (integrable_of_bound_mul_lp (aestronglyMeasurable_deriv_kernel_fst hκ hx)
      (fun y hy ↦ hκ.abs_deriv_fst_le x hx y hy) f)
    ((aestronglyMeasurable_iteratedDeriv_two_kernel_fst hκ hx).mul (Lp.aestronglyMeasurable f))
    (ae_mem_unitIcc_t6.mono fun y hy t ht ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hκ.abs_iteratedDeriv_fst_le t ht y hy) (abs_nonneg _))
    (((Lp.memLp f).integrable one_le_two).abs.const_mul C_K)
    (ae_mem_unitIcc_t6.mono fun y hy t ht ↦ by
      have hd := (differentiableAt_deriv_of_contDiffAt_two
        ((hκ.contDiffOn_fst y hy).contDiffAt (Icc_mem_nhds ht.1 ht.2))).hasDerivAt
      rw [show deriv (deriv fun s ↦ κ s y) t = iteratedDeriv 2 (fun s ↦ κ s y) t by
        rw [iteratedDeriv_succ, iteratedDeriv_one]] at hd
      exact hd.mul_const (f y))
  have hev : deriv (fredholmEval κ f) =ᶠ[𝓝 x]
      fun t ↦ ∫ y, deriv (fun s ↦ κ s y) t * f y ∂unitIccMeasure :=
    eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun t ht ↦ by
      rw [(hasDerivAt_fredholmEval hκ f ht).deriv, ← integral_unitIcc_eq_intervalIntegral_t6]
  rw [← integral_unitIcc_eq_intervalIntegral_t6]
  exact hres.2.congr_of_eventuallyEq hev

/-- Formula `g''(x) = ∫_0^1 ∂_x² κ(x, y) f(y) dy` for `x ∈ (0, 1)` (`coarse.tex` L1136). -/
theorem iteratedDeriv_two_fredholmEval {κ : ℝ → ℝ → ℝ} {C_K : ℝ} (hκ : IsC2KernelBound κ C_K)
    (f : Lp ℝ 2 unitIccMeasure) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    iteratedDeriv 2 (fredholmEval κ f) x =
      ∫ y in (0 : ℝ)..1, iteratedDeriv 2 (fun t ↦ κ t y) x * f y := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, (hasDerivAt_deriv_fredholmEval hκ f hx).deriv]

/-- Pointwise bound `|g''(x)| ≤ C_K ‖f‖` for `x ∈ (0, 1)` (`coarse.tex` L1141). -/
theorem abs_iteratedDeriv_two_fredholmEval_le {κ : ℝ → ℝ → ℝ} {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) (f : Lp ℝ 2 unitIccMeasure) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    |iteratedDeriv 2 (fredholmEval κ f) x| ≤ C_K * ‖f‖ := by
  have : IsFiniteMeasure unitIccMeasure := isFiniteMeasure_unitIcc_t6
  let φ : ℝ → ℝ := fun y ↦ iteratedDeriv 2 (fun t ↦ κ t y) x
  have hmem : MemLp φ 2 unitIccMeasure :=
    MemLp.of_bound (aestronglyMeasurable_iteratedDeriv_two_kernel_fst hκ hx) C_K
      (ae_mem_unitIcc_t6.mono fun y hy ↦ by
        rw [Real.norm_eq_abs]; exact hκ.abs_iteratedDeriv_fst_le x hx y hy)
  have hinner : ⟪hmem.toLp φ, f⟫_ℝ = iteratedDeriv 2 (fredholmEval κ f) x := by
    rw [iteratedDeriv_two_fredholmEval hκ f hx, L2.inner_def,
      ← integral_unitIcc_eq_intervalIntegral_t6]
    exact integral_congr_ae (hmem.coeFn_toLp.mono fun y hy ↦ by
      dsimp only; rw [RCLike.inner_apply, conj_trivial, hy, mul_comm])
  have hnorm : ‖hmem.toLp φ‖ ≤ C_K := by
    refine (Lp.norm_le_of_ae_bound hκ.nonneg (by
      filter_upwards [hmem.coeFn_toLp, ae_mem_unitIcc_t6] with y hy1 hy2
      rw [Real.norm_eq_abs, hy1]; exact hκ.abs_iteratedDeriv_fst_le x hx y hy2)).trans_eq ?_
    have h1 : (measureUnivNNReal unitIccMeasure : ℝ) = 1 := by
      rw [← ENNReal.coe_toReal, coe_measureUnivNNReal, ← Measure.real_def, unitIcc_real_univ_t6]
    rw [h1]; norm_num
  rw [← hinner]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg f))

/-- Nonnegativity `0 ≤ ‖g''‖_∞`. -/
theorem fredholmEvalSecondDerivSup_nonneg (κ : ℝ → ℝ → ℝ) (f : Lp ℝ 2 unitIccMeasure) :
    0 ≤ fredholmEvalSecondDerivSup κ f :=
  Real.sSup_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ abs_nonneg _

/-- Pointwise dominance `|g''(x)| ≤ ‖g''‖_∞` on `(0, 1)`. -/
theorem abs_iteratedDeriv_two_fredholmEval_le_sup {κ : ℝ → ℝ → ℝ} {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) (f : Lp ℝ 2 unitIccMeasure) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    |iteratedDeriv 2 (fredholmEval κ f) x| ≤ fredholmEvalSecondDerivSup κ f := by
  rw [fredholmEvalSecondDerivSup_def]
  exact le_csSup ⟨C_K * ‖f‖, fun _ ⟨t, ht, hteq⟩ ↦ hteq ▸ abs_iteratedDeriv_two_fredholmEval_le
    hκ f ht⟩ ⟨x, hx, rfl⟩

/-- Uniform supremum bound `‖g''‖_∞ ≤ C_K ‖f‖` (`coarse.tex` L1141). -/
theorem fredholmEvalSecondDerivSup_le {κ : ℝ → ℝ → ℝ} {C_K : ℝ} (hκ : IsC2KernelBound κ C_K)
    (f : Lp ℝ 2 unitIccMeasure) : fredholmEvalSecondDerivSup κ f ≤ C_K * ‖f‖ := by
  rw [fredholmEvalSecondDerivSup_def]
  exact csSup_le ⟨_, ⟨1 / 2, by norm_num, rfl⟩⟩ fun _ ⟨x, hx, hxeq⟩ ↦
    hxeq ▸ abs_iteratedDeriv_two_fredholmEval_le hκ f hx

end ExactOutputRegularity

/-! ### Midpoint Grid Symmetry (`\eqref{t6e2}`) and Systematic Averaging Error (`\eqref{t6e1}`) -/

section SystematicAveragingError

/-- Systematic block-averaging data bias `\overline{g}_{m_o} - g_{m_o}` in `ℝ^{m / o}`. -/
def generalBlockAvgBias (κ : ℝ → ℝ → ℝ) {C_K : ℝ} (hκ : IsC2KernelBound κ C_K) (m o : ℕ)
    (f : Lp ℝ 2 unitIccMeasure) : EuclideanSpace ℝ (Fin (m / o)) :=
  fineGridBlockAverage m o (WithLp.toLp 2 (generalExactData κ hκ m f)) -
    WithLp.toLp 2 (generalExactData κ hκ (m / o) f)
theorem generalBlockAvgBias_def (κ : ℝ → ℝ → ℝ) {C_K : ℝ} (hκ : IsC2KernelBound κ C_K) (m o : ℕ)
    (f : Lp ℝ 2 unitIccMeasure) :
    generalBlockAvgBias κ hκ m o f =
      fineGridBlockAverage m o (WithLp.toLp 2 (generalExactData κ hκ m f)) -
        WithLp.toLp 2 (generalExactData κ hκ (m / o) f) := by rfl
@[simp] theorem generalBlockAvgBias_apply (κ : ℝ → ℝ → ℝ) {C_K : ℝ} (hκ : IsC2KernelBound κ C_K)
    (m o : ℕ) (f : Lp ℝ 2 unitIccMeasure) (i : Fin (m / o)) :
    generalBlockAvgBias κ hκ m o f i =
      fineGridBlockAverage m o (WithLp.toLp 2 (generalExactData κ hκ m f)) i -
        generalExactData κ hκ (m / o) f i := by rfl

/-- Exact midpoint-offset identity (`coarse.tex` L1156):
`\xi_{i o + t, m} - \xi_{i, m_o} = (2 t + 1 - o) / (2 m)` (0-indexed). -/
theorem midpointGrid_block_sub_coarse {m o : ℕ} (hm : 1 ≤ m) (ho : 1 ≤ o) (hdvd : o ∣ m)
    (i : Fin (m / o)) (t : Fin o) (hidx : i.1 * o + t.1 < m) :
    midpointGrid m ⟨i.1 * o + t.1, hidx⟩ - midpointGrid (m / o) i =
      (2 * (t.1 : ℝ) + 1 - (o : ℝ)) / (2 * (m : ℝ)) := by
  have hmul_r : ((m / o : ℕ) : ℝ) * (o : ℝ) = (m : ℝ) := by exact_mod_cast Nat.div_mul_cancel hdvd
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ho_ne : (o : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmo_ne : ((m / o : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt i.isLt).ne'
  simp only [midpointGrid_apply, Nat.cast_add, Nat.cast_mul]
  field_simp [hm_ne, ho_ne, hmo_ne]; nlinarith [hmul_r]

private lemma sum_two_mul_add_one_sub_eq_zero (o : ℕ) :
    ∑ t : Fin o, (2 * (t.1 : ℝ) + 1 - (o : ℝ)) = 0 := by
  have hrev : ∑ t : Fin o, (2 * (t.1 : ℝ) + 1 - (o : ℝ)) =
      ∑ t : Fin o, -(2 * (t.1 : ℝ) + 1 - (o : ℝ)) := by
    rw [← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [Fin.revPerm_apply, Fin.val_rev]
    rw [Nat.cast_sub t.isLt, Nat.cast_succ]; ring
  rw [Finset.sum_neg_distrib] at hrev; linarith

/-- Midpoint symmetry cancellation (`\eqref{t6e2}`): the signed offsets within each fine block
sum to `0`. -/
theorem sum_midpointGrid_sub_coarse_eq_zero {m o : ℕ} (hm : 1 ≤ m) (ho : 1 ≤ o) (hdvd : o ∣ m)
    (i : Fin (m / o)) (hidx : ∀ t : Fin o, i.1 * o + t.1 < m) :
    ∑ t : Fin o, (midpointGrid m ⟨i.1 * o + t.1, hidx t⟩ - midpointGrid (m / o) i) = 0 := by
  calc _ = ∑ t : Fin o, (2 * (t.1 : ℝ) + 1 - (o : ℝ)) / (2 * (m : ℝ)) :=
        Finset.sum_congr rfl fun t _ ↦ midpointGrid_block_sub_coarse hm ho hdvd i t (hidx t)
    _ = (∑ t : Fin o, (2 * (t.1 : ℝ) + 1 - (o : ℝ))) / (2 * (m : ℝ)) := (Finset.sum_div _ _ _).symm
    _ = 0 := by rw [sum_two_mul_add_one_sub_eq_zero, zero_div]

/-- Exact sum-of-squares identity (`coarse.tex` L1168):
`∑_{t=0}^{o-1} (2 t + 1 - o)^2 = o (o^2 - 1) / 3`. -/
theorem sum_midpoint_offset_sq (o : ℕ) :
    ∑ t : Fin o, (2 * (t.1 : ℝ) + 1 - (o : ℝ)) ^ 2 = (o : ℝ) * ((o : ℝ) ^ 2 - 1) / 3 := by
  induction o with
  | zero => simp
  | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one]
      have hsplit : ∑ t : Fin n, (2 * (t.1 : ℝ) + 1 - ((n : ℝ) + 1)) ^ 2 =
          (∑ t : Fin n, (2 * (t.1 : ℝ) + 1 - (n : ℝ)) ^ 2) -
          2 * (∑ t : Fin n, (2 * (t.1 : ℝ) + 1 - (n : ℝ))) + ∑ _t : Fin n, (1 : ℝ) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun t _ ↦ by ring
      rw [hsplit, ih, sum_two_mul_add_one_sub_eq_zero n, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]; ring

private lemma abs_taylor_two_remainder_le {g g' g'' : ℝ → ℝ} {M : ℝ}
    (hg : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (g' x) x)
    (hg' : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g' (g'' x) x)
    (hM : ∀ x ∈ Set.Ioo (0 : ℝ) 1, |g'' x| ≤ M)
    {a b : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hb : b ∈ Set.Ioo (0 : ℝ) 1) :
    |g b - g a - g' a * (b - a)| ≤ (M / 2) * (b - a) ^ 2 := by
  by_cases hab : a = b
  · subst hab; simp
  have hba_ne : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  let K : ℝ := (g b - g a - g' a * (b - a)) / (b - a) ^ 2
  let φ : ℝ → ℝ := fun t ↦ g t - g a - g' a * (t - a) - K * (t - a) ^ 2
  have hφ_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt φ (g' t - g' a - 2 * K * (t - a)) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun s ↦ g s - g a) (g' t) t := (hg t ht).sub_const (g a)
    have h2 : HasDerivAt (fun s ↦ g' a * (s - a)) (g' a) t := by
      simpa only [mul_one] using ((hasDerivAt_id' t).sub_const a).const_mul (g' a)
    have h3 : HasDerivAt (fun s ↦ K * (s - a) ^ 2) (2 * K * (t - a)) t := by
      have hm := (((hasDerivAt_id' t).sub_const a).mul ((hasDerivAt_id' t).sub_const a)).const_mul K
      convert hm using 1
      · ext s; simp only [Pi.mul_apply]; ring
      · ring
    exact (h1.sub h2).sub h3
  have hsub : ∀ {u v : ℝ}, u ∈ Set.Ioo (0 : ℝ) 1 → v ∈ Set.Ioo (0 : ℝ) 1 →
      Set.Icc u v ⊆ Set.Ioo (0 : ℝ) 1 := fun hu hv _ ht ↦
    ⟨lt_of_lt_of_le hu.1 ht.1, lt_of_le_of_lt ht.2 hv.2⟩
  have hφ_ab : φ a = φ b := by
    dsimp only [φ, K]; field_simp [pow_ne_zero 2 hba_ne]; ring
  have hex_c : ∃ c ∈ Set.Ioo (0 : ℝ) 1, c ≠ a ∧ g' c - g' a = 2 * K * (c - a) := by
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · obtain ⟨c, hc, hcz⟩ := exists_hasDerivAt_eq_zero hlt
        (fun t ht ↦ (hφ_deriv t (hsub ha hb ht)).continuousAt.continuousWithinAt) hφ_ab
        (fun t ht ↦ hφ_deriv t (hsub ha hb (Set.Ioo_subset_Icc_self ht)))
      exact ⟨c, hsub ha hb (Set.Ioo_subset_Icc_self hc), hc.1.ne', sub_eq_zero.mp hcz⟩
    · obtain ⟨c, hc, hcz⟩ := exists_hasDerivAt_eq_zero hgt
        (fun t ht ↦ (hφ_deriv t (hsub hb ha ht)).continuousAt.continuousWithinAt) hφ_ab.symm
        (fun t ht ↦ hφ_deriv t (hsub hb ha (Set.Ioo_subset_Icc_self ht)))
      exact ⟨c, hsub hb ha (Set.Ioo_subset_Icc_self hc), hc.2.ne, sub_eq_zero.mp hcz⟩
  obtain ⟨c, hc, hca, hgc⟩ := hex_c
  have hex_d : ∃ d ∈ Set.Ioo (0 : ℝ) 1, g'' d = 2 * K := by
    rcases lt_or_gt_of_ne hca with hlt | hgt
    · obtain ⟨d, hd, hdeq⟩ := exists_hasDerivAt_eq_slope g' g'' hlt
        (fun t ht ↦ (hg' t (hsub hc ha ht)).continuousAt.continuousWithinAt)
        (fun t ht ↦ hg' t (hsub hc ha (Set.Ioo_subset_Icc_self ht)))
      refine ⟨d, hsub hc ha (Set.Ioo_subset_Icc_self hd), ?_⟩
      rw [hdeq, show g' a - g' c = -(g' c - g' a) by ring, hgc]
      have hne : a - c ≠ 0 := sub_ne_zero.mpr hlt.ne'; field_simp [hne]; ring
    · obtain ⟨d, hd, hdeq⟩ := exists_hasDerivAt_eq_slope g' g'' hgt
        (fun t ht ↦ (hg' t (hsub ha hc ht)).continuousAt.continuousWithinAt)
        (fun t ht ↦ hg' t (hsub ha hc (Set.Ioo_subset_Icc_self ht)))
      refine ⟨d, hsub ha hc (Set.Ioo_subset_Icc_self hd), ?_⟩
      rw [hdeq, hgc]; have hne : c - a ≠ 0 := sub_ne_zero.mpr hgt.ne'; field_simp [hne]
  obtain ⟨d, hd, hdeq⟩ := hex_d
  have hK : |K| ≤ M / 2 := by
    have h2K : |2 * K| ≤ M := hdeq ▸ hM d hd
    rw [abs_mul, abs_of_pos two_pos] at h2K; linarith
  have hrep : g b - g a - g' a * (b - a) = K * (b - a) ^ 2 := by
    dsimp only [K]; exact (div_mul_cancel₀ _ (pow_ne_zero 2 hba_ne)).symm
  rw [hrep, abs_mul, abs_of_nonneg (sq_nonneg (b - a))]
  exact mul_le_mul_of_nonneg_right hK (sq_nonneg _)

private lemma one_le_div_of_dvd {m o : ℕ} (hm : 1 ≤ m) (hdvd : o ∣ m) : 1 ≤ m / o := by
  have hmul : (m / o) * o = m := Nat.div_mul_cancel hdvd
  by_contra h0; push Not at h0
  rw [Nat.lt_one_iff.mp h0, zero_mul] at hmul; omega

/-- Systematic block-averaging error bound (`\eqref{t6e1}`):
`‖\overline{g}_{m_o} - g_{m_o}‖² ≤ ‖g''‖_∞² / (9 * 64 * m_o³)`. -/
theorem norm_sq_generalBlockAvgBias_le (κ : ℝ → ℝ → ℝ) {C_K : ℝ} (hκ : IsC2KernelBound κ C_K)
    {m o : ℕ} (hm : 1 ≤ m) (ho : 1 ≤ o) (hdvd : o ∣ m) (f : Lp ℝ 2 unitIccMeasure) :
    ‖generalBlockAvgBias κ hκ m o f‖ ^ 2 ≤
      fredholmEvalSecondDerivSup κ f ^ 2 / (9 * 64 * ((m / o : ℕ) : ℝ) ^ 3) := by
  let M : ℝ := fredholmEvalSecondDerivSup κ f
  have hM_nn : 0 ≤ M := fredholmEvalSecondDerivSup_nonneg κ f
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have ho_pos : (0 : ℝ) < o := Nat.cast_pos.mpr ho
  have hmo_pos : (0 : ℝ) < (m / o : ℕ) := Nat.cast_pos.mpr (one_le_div_of_dvd hm hdvd)
  have hmul_r : ((m / o : ℕ) : ℝ) * (o : ℝ) = (m : ℝ) := by exact_mod_cast Nat.div_mul_cancel hdvd
  have hcoord : ∀ i : Fin (m / o),
      |generalBlockAvgBias κ hκ m o f i| ≤ M / (24 * ((m / o : ℕ) : ℝ) ^ 2) := fun i ↦ by
    let idx : Fin o → Fin m := fun t ↦
      ⟨i.1 * o + t.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left t.isLt _)
        ((Nat.le_trans (by rw [← Nat.succ_mul]) (Nat.mul_le_mul_right o i.isLt)).trans
          (Nat.div_mul_le_self m o))⟩
    let a : ℝ := midpointGrid (m / o) i
    have hdiff_eq : generalBlockAvgBias κ hκ m o f i =
        (1 / (o : ℝ)) * ∑ t : Fin o,
          (fredholmEval κ f (midpointGrid m (idx t)) - fredholmEval κ f a -
            deriv (fredholmEval κ f) a * (midpointGrid m (idx t) - a)) := by
      have hzero : ∑ t : Fin o, deriv (fredholmEval κ f) a * (midpointGrid m (idx t) - a) = 0 := by
        rw [← Finset.mul_sum, sum_midpointGrid_sub_coarse_eq_zero hm ho hdvd i
          (fun t ↦ (idx t).isLt), mul_zero]
      have hconst : (1 / (o : ℝ)) * ∑ _t : Fin o, fredholmEval κ f a = fredholmEval κ f a := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [ho_pos.ne']
      rw [generalBlockAvgBias_apply, fineGridBlockAverage_apply]
      simp_rw [← fredholmEval_midpointGrid_eq_generalExactData κ hκ]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hzero, sub_zero, mul_sub, hconst]
    have hrem : ∀ t : Fin o,
        |fredholmEval κ f (midpointGrid m (idx t)) - fredholmEval κ f a -
          deriv (fredholmEval κ f) a * (midpointGrid m (idx t) - a)| ≤
        (M / 2) * (midpointGrid m (idx t) - a) ^ 2 := fun t ↦
      abs_taylor_two_remainder_le
        (fun x hx ↦ (hasDerivAt_fredholmEval hκ f hx).differentiableAt.hasDerivAt)
        (fun x hx ↦ by
          have hd := hasDerivAt_deriv_fredholmEval hκ f hx
          rwa [← iteratedDeriv_two_fredholmEval hκ f hx] at hd)
        (fun x hx ↦ abs_iteratedDeriv_two_fredholmEval_le_sup hκ f hx)
        (midpointGrid_mem_Ioo (m / o) i) (midpointGrid_mem_Ioo m (idx t))
    have hsum_sq : ∑ t : Fin o, (midpointGrid m (idx t) - a) ^ 2 =
        (o : ℝ) * ((o : ℝ) ^ 2 - 1) / (12 * (m : ℝ) ^ 2) := by
      calc _ = ∑ t : Fin o, ((2 * (t.1 : ℝ) + 1 - (o : ℝ)) / (2 * (m : ℝ))) ^ 2 :=
            Finset.sum_congr rfl fun t _ ↦ by
              rw [midpointGrid_block_sub_coarse hm ho hdvd i t (idx t).isLt]
        _ = (∑ t : Fin o, (2 * (t.1 : ℝ) + 1 - (o : ℝ)) ^ 2) / (4 * (m : ℝ) ^ 2) := by
            simp_rw [div_pow, ← Finset.sum_div]; congr 1; ring
        _ = (o : ℝ) * ((o : ℝ) ^ 2 - 1) / (12 * (m : ℝ) ^ 2) := by
            rw [sum_midpoint_offset_sq o]; ring
    have ho_sq : (o : ℝ) ^ 2 - 1 ≤ (o : ℝ) ^ 2 := by linarith
    calc |generalBlockAvgBias κ hκ m o f i|
        = (1 / (o : ℝ)) * |∑ t : Fin o, (fredholmEval κ f (midpointGrid m (idx t)) -
            fredholmEval κ f a - deriv (fredholmEval κ f) a * (midpointGrid m (idx t) - a))| := by
          rw [hdiff_eq, abs_mul, abs_of_nonneg (by positivity)]
      _ ≤ (1 / (o : ℝ)) * ∑ t : Fin o, (M / 2) * (midpointGrid m (idx t) - a) ^ 2 := by
          gcongr; exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ ↦ hrem t)
      _ = M * ((o : ℝ) ^ 2 - 1) / (24 * (m : ℝ) ^ 2) := by
          rw [← Finset.mul_sum, hsum_sq]; field_simp [ho_pos.ne']; ring
      _ ≤ M * (o : ℝ) ^ 2 / (24 * (m : ℝ) ^ 2) := by gcongr
      _ = M / (24 * ((m / o : ℕ) : ℝ) ^ 2) := by
          rw [← hmul_r]; field_simp [ho_pos.ne', hmo_pos.ne']
  rw [EuclideanSpace.norm_sq_eq]
  calc ∑ i : Fin (m / o), ‖generalBlockAvgBias κ hκ m o f i‖ ^ 2
      ≤ ∑ _i : Fin (m / o), (M / (24 * ((m / o : ℕ) : ℝ) ^ 2)) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ by
          rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
    _ = M ^ 2 / (9 * 64 * ((m / o : ℕ) : ℝ) ^ 3) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hmo_pos.ne']; ring

end SystematicAveragingError

/-! ### Averaged Data Propagation Error Bound -/

section AveragedDataProp

private lemma isStandardWhiteNoise_reindex {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m₁ m₂ : ℕ} (h : m₁ = m₂) {Z : Fin m₂ → Ω → ℝ} (hZ : IsStandardWhiteNoise μ Z) :
    IsStandardWhiteNoise μ (fun l : Fin m₁ ↦ Z (finCongr h l)) :=
  isStandardWhiteNoise_iff.mpr ⟨fun _ ↦ hZ.memLp _, fun _ ↦ hZ.integral_eq_zero _,
    fun _ ↦ hZ.integral_sq_eq_one _,
    fun _ _ hne ↦ hZ.integral_mul_eq_zero fun heq ↦ hne ((finCongr h).injective heq)⟩

private lemma fineGridBlockAverage_noisyData_sub_exact {Ω : Type*} (κ : ℝ → ℝ → ℝ) {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) {m o : ℕ} (ho : 1 ≤ o) (hdvd : o ∣ m)
    (f : Lp ℝ 2 unitIccMeasure) (δ : ℝ) (Z : Fin m → Ω → ℝ) (ω : Ω) :
    let hmul : (m / o) * o = m := Nat.div_mul_cancel hdvd
    let Zbar : Fin (m / o) → Ω → ℝ :=
      blockAvgNoise (fun l : Fin ((m / o) * o) ↦ Z (finCongr hmul l))
    fineGridBlockAverage m o (noisyData (generalExactData κ hκ m f) δ Z ω) -
        WithLp.toLp 2 (generalExactData κ hκ (m / o) f) =
      generalBlockAvgBias κ hκ m o f + noisyData 0 (δ / Real.sqrt (o : ℝ)) Zbar ω := by
  intro hmul Zbar
  have ho_pos : (0 : ℝ) < o := Nat.cast_pos.mpr ho
  have hsqrt_ne : Real.sqrt (o : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr ho_pos
  ext i
  simp only [PiLp.sub_apply, PiLp.add_apply, fineGridBlockAverage_apply, noisyData_apply,
    generalBlockAvgBias_apply, Pi.zero_apply, zero_add, blockAvgNoise_apply, Zbar]
  rw [Finset.sum_add_distrib, mul_add, ← Finset.mul_sum]
  have heq : ∀ j : Fin o,
      Z ⟨i.1 * o + j.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _)
        ((Nat.le_trans (by rw [← Nat.succ_mul]) (Nat.mul_le_mul_right o i.isLt)).trans
          (Nat.div_mul_le_self m o))⟩ ω = Z (finCongr hmul (blockIndex i j)) ω :=
    fun j ↦ congrArg (fun idx ↦ Z idx ω) (Fin.ext (by simp [blockIndex_val]))
  simp_rw [heq]
  have hcoef : (1 / (o : ℝ)) * (δ * ∑ j : Fin o, Z (finCongr hmul (blockIndex i j)) ω) =
      δ / Real.sqrt (o : ℝ) *
        (1 / Real.sqrt (o : ℝ) * ∑ j : Fin o, Z (finCongr hmul (blockIndex i j)) ω) := by
    field_simp [hsqrt_ne]; rw [Real.sq_sqrt ho_pos.le]; ring
  rw [hcoef]; ring

private lemma generalSpectralCutoff_eq_finset_sum_filter (κ : ℝ → ℝ → ℝ) {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) (k m : ℕ) (g : EuclideanSpace ℝ (Fin m)) :
    generalSpectralCutoff κ hκ k m g =
      ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < k),
        ⟪g, quadLeftSingVec κ m j⟫_ℝ •
          ((Real.sqrt (m : ℝ) * quadSingVal κ m j.1)⁻¹ • approxSingFun κ hκ m j.1) := by
  rw [generalSpectralCutoff_def]
  rw [show (∑ j ∈ Finset.range k,
        if hj : j < m then (⟪g, quadLeftSingVec κ m ⟨j, hj⟩⟫_ℝ /
          (Real.sqrt (m : ℝ) * quadSingVal κ m j)) • approxSingFun κ hκ m j else 0) =
      ∑ j ∈ (Finset.range k).filter (· < m),
        if hj : j < m then (⟪g, quadLeftSingVec κ m ⟨j, hj⟩⟫_ℝ /
          (Real.sqrt (m : ℝ) * quadSingVal κ m j)) • approxSingFun κ hκ m j else 0 by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot ↦
      dite_eq_right_iff.mpr fun h ↦ (hnot (Finset.mem_filter.mpr ⟨hj, h⟩)).elim]
  refine Finset.sum_bij (fun j hj ↦ ⟨j, (Finset.mem_filter.mp hj).2⟩)
    (fun j hj ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Finset.mem_range.mp (Finset.mem_filter.mp hj).1⟩)
    (fun _ _ _ _ h ↦ congrArg Fin.val h)
    (fun j hj ↦ ⟨j.1, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Finset.mem_filter.mp hj).2, j.isLt⟩, Fin.ext rfl⟩)
    (fun j hj ↦ by
      split_ifs with h
      · rw [div_eq_mul_inv, mul_smul]
      · exact (h (Finset.mem_filter.mp hj).2).elim)

private lemma integrable_norm_sq_averaged_dataErr_add_const {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (κ : ℝ → ℝ → ℝ) {C_K : ℝ} (hκ : IsC2KernelBound κ C_K)
    {m o : ℕ} (ho : 1 ≤ o) (hdvd : o ∣ m) (k : ℕ) (f : Lp ℝ 2 unitIccMeasure) (δ : ℝ)
    {Z : Fin m → Ω → ℝ} (hZ : IsStandardWhiteNoise μ Z) (c : Lp ℝ 2 unitIccMeasure) :
    Integrable (fun ω ↦
      ‖generalSpectralCutoff κ hκ k (m / o)
        (fineGridBlockAverage m o (noisyData (generalExactData κ hκ m f) δ Z ω) -
          WithLp.toLp 2 (generalExactData κ hκ (m / o) f)) + c‖ ^ 2) μ := by
  let hmul : (m / o) * o = m := Nat.div_mul_cancel hdvd
  let Zbar : Fin (m / o) → Ω → ℝ := blockAvgNoise (fun l : Fin ((m / o) * o) ↦ Z (finCongr hmul l))
  have hZbar : IsStandardWhiteNoise μ Zbar :=
    isStandardWhiteNoise_blockAvgNoise ho (isStandardWhiteNoise_reindex hmul hZ)
  let s : Finset (Fin (m / o)) := Finset.univ.filter fun j : Fin (m / o) ↦ j.1 < k
  let y : Fin (m / o) → Lp ℝ 2 unitIccMeasure := fun j ↦
    (Real.sqrt ((m / o : ℕ) : ℝ) * quadSingVal κ (m / o) j.1)⁻¹ • approxSingFun κ hκ (m / o) j.1
  let r : Lp ℝ 2 unitIccMeasure :=
    generalSpectralCutoff κ hκ k (m / o) (generalBlockAvgBias κ hκ m o f) + c
  have hrew : (fun ω ↦ ‖generalSpectralCutoff κ hκ k (m / o)
        (fineGridBlockAverage m o (noisyData (generalExactData κ hκ m f) δ Z ω) -
          WithLp.toLp 2 (generalExactData κ hκ (m / o) f)) + c‖ ^ 2) =
      fun ω ↦ ‖(∑ j ∈ s, ⟪noisyData 0 (δ / Real.sqrt (o : ℝ)) Zbar ω,
        quadLeftSingVec κ (m / o) j⟫_ℝ • y j) + r‖ ^ 2 := by
    ext ω
    rw [fineGridBlockAverage_noisyData_sub_exact κ hκ ho hdvd f δ Z ω,
      generalSpectralCutoff_add, add_comm (generalSpectralCutoff κ hκ k (m / o) _),
      generalSpectralCutoff_eq_finset_sum_filter κ hκ k (m / o)
        (noisyData 0 (δ / Real.sqrt (o : ℝ)) Zbar ω), add_assoc]
  rw [hrew]
  exact integrable_norm_sq_random_sum_finset_add_det hZbar (δ / Real.sqrt (o : ℝ)) s
    (quadLeftSingVec κ (m / o)) y r

/-- Integrability of the squared averaged data propagation error. -/
theorem integrable_norm_sq_generalAveragedDataErr {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (κ : ℝ → ℝ → ℝ) {C_K : ℝ} (hκ : IsC2KernelBound κ C_K)
    {m o : ℕ} (ho : 1 ≤ o) (hdvd : o ∣ m) (k : ℕ) (f : Lp ℝ 2 unitIccMeasure) (δ : ℝ)
    {Z : Fin m → Ω → ℝ} (hZ : IsStandardWhiteNoise μ Z) :
    Integrable (fun ω ↦
      ‖generalSpectralCutoff κ hκ k (m / o)
        (fineGridBlockAverage m o (noisyData (generalExactData κ hκ m f) δ Z ω) -
          WithLp.toLp 2 (generalExactData κ hκ (m / o) f))‖ ^ 2) μ := by
  simpa only [add_zero] using integrable_norm_sq_averaged_dataErr_add_const κ hκ ho hdvd k f δ hZ 0

/-- Integrability of the squared estimation error of `generalAveragedEstimator`. -/
theorem integrable_norm_sq_generalAveragedEstimator_sub {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (κ : ℝ → ℝ → ℝ) {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) {m o : ℕ} (ho : 1 ≤ o) (hdvd : o ∣ m) (k : ℕ)
    (f : Lp ℝ 2 unitIccMeasure) (δ : ℝ) {Z : Fin m → Ω → ℝ} (hZ : IsStandardWhiteNoise μ Z) :
    Integrable (fun ω ↦ ‖generalAveragedEstimator κ hκ o k m f δ Z ω - f‖ ^ 2) μ := by
  have hrew : (fun ω ↦ ‖generalAveragedEstimator κ hκ o k m f δ Z ω - f‖ ^ 2) = fun ω ↦
      ‖generalSpectralCutoff κ hκ k (m / o)
          (fineGridBlockAverage m o (noisyData (generalExactData κ hκ m f) δ Z ω) -
            WithLp.toLp 2 (generalExactData κ hκ (m / o) f)) +
        (generalSpectralCutoff κ hκ k (m / o)
          (WithLp.toLp 2 (generalExactData κ hκ (m / o) f)) - f)‖ ^ 2 := by
    ext ω; rw [generalAveragedEstimator_def, generalSpectralCutoff_sub]; congr 2; abel
  rw [hrew]
  exact integrable_norm_sq_averaged_dataErr_add_const κ hκ ho hdvd k f δ hZ _

private lemma sum_inner_quadLeftSingVec_sq_le {κ : ℝ → ℝ → ℝ} {m k : ℕ} (hkm : k ≤ m)
    (b : EuclideanSpace ℝ (Fin m)) :
    ∑ j ∈ Finset.range k,
        (if hj : j < m then ⟪b, quadLeftSingVec κ m ⟨j, hj⟩⟫_ℝ ^ 2 else 0) ≤ ‖b‖ ^ 2 := by
  let s : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ j.1 < k
  have hsum_eq : ∑ j ∈ Finset.range k,
        (if hj : j < m then ⟪b, quadLeftSingVec κ m ⟨j, hj⟩⟫_ℝ ^ 2 else 0) =
      ∑ j ∈ s, ‖⟪quadLeftSingVec κ m j, b⟫_ℝ‖ ^ 2 :=
    Finset.sum_bij (fun j hj ↦ ⟨j, (Finset.mem_range.mp hj).trans_le hkm⟩)
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩)
      (fun _ _ _ _ h ↦ congrArg Fin.val h)
      (fun j hj ↦ ⟨j.1, Finset.mem_range.mpr (Finset.mem_filter.mp hj).2, Fin.ext rfl⟩)
      (fun j hj ↦ by
        have hj_lt : j < m := (Finset.mem_range.mp hj).trans_le hkm
        simp only [hj_lt, ↓reduceDIte, Real.norm_eq_abs, sq_abs, real_inner_comm])
  rw [hsum_eq]; exact (orthonormal_quadLeftSingVec κ m).sum_inner_products_le b

/-- Averaged data propagation error bound (`coarse.tex` L1171–1181). -/
theorem general_averaged_data_prop_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (κ : ℝ → ℝ → ℝ) {C_K : ℝ} (hκ : IsC2KernelBound κ C_K)
    {m o k : ℕ} (hm : 1 ≤ m) (ho : 1 ≤ o) (hdvd : o ∣ m)
    (hcut : BelowSpectralCutoff (fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)) C_K (m / o) k)
    (f : Lp ℝ 2 unitIccMeasure) (δ : ℝ) {Z : Fin m → Ω → ℝ} (hZ : IsStandardWhiteNoise μ Z) :
    let m_o : ℕ := m / o
    let σ : ℕ → ℝ := fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)
    ∫ ω, ‖generalSpectralCutoff κ hκ (k + 1) m_o
        (fineGridBlockAverage m o (noisyData (generalExactData κ hκ m f) δ Z ω) -
          WithLp.toLp 2 (generalExactData κ hκ m_o f))‖ ^ 2 ∂μ ≤
      (4 * δ ^ 2 / (m : ℝ)) * (∑ j ∈ Finset.range (k + 1), 1 / σ j ^ 2) +
      fredholmEvalSecondDerivSup κ f ^ 2 / (9 * 16 * (m_o : ℝ) ^ 4 * σ k ^ 2) +
      (C_K ^ 2 * fredholmEvalSecondDerivSup κ f ^ 2 / (27 * 32 * (m_o : ℝ) ^ 6)) *
        (∑ j ∈ Finset.range (k + 1), 1 / σ j ^ 4) := by
  intro m_o σ
  have hmul : m_o * o = m := Nat.div_mul_cancel hdvd
  have hmo_ge : 1 ≤ m_o := one_le_div_of_dvd hm hdvd
  have hmo_pos : (0 : ℝ) < m_o := Nat.cast_pos.mpr hmo_ge
  have ho_pos : (0 : ℝ) < o := Nat.cast_pos.mpr ho
  have hmul_r : (m_o : ℝ) * (o : ℝ) = (m : ℝ) := by exact_mod_cast hmul
  have hkm : k + 1 ≤ m_o := Nat.succ_le_of_lt (lt_of_belowSpectralCutoff hκ hmo_ge hcut)
  have hσk_pos : 0 < σ k := (hcut.apply k le_rfl).1
  have hanti : Antitone σ := fun _ _ hab ↦ NNReal.coe_le_coe.mpr
    ((fredholmOp κ hκ).antitone_singularValue hab)
  let Zbar : Fin m_o → Ω → ℝ := blockAvgNoise (fun l : Fin (m_o * o) ↦ Z (finCongr hmul l))
  have hZbar : IsStandardWhiteNoise μ Zbar :=
    isStandardWhiteNoise_blockAvgNoise ho (isStandardWhiteNoise_reindex hmul hZ)
  let b : EuclideanSpace ℝ (Fin m_o) := generalBlockAvgBias κ hκ m o f
  let s : Finset (Fin m_o) := Finset.univ.filter fun j : Fin m_o ↦ j.1 < k + 1
  let y : Fin m_o → Lp ℝ 2 unitIccMeasure := fun j ↦
    (Real.sqrt (m_o : ℝ) * quadSingVal κ m_o j.1)⁻¹ • approxSingFun κ hκ m_o j.1
  have hpyth :
      ∫ ω, ‖generalSpectralCutoff κ hκ (k + 1) m_o
          (fineGridBlockAverage m o (noisyData (generalExactData κ hκ m f) δ Z ω) -
            WithLp.toLp 2 (generalExactData κ hκ m_o f))‖ ^ 2 ∂μ =
        ∫ ω, ‖generalSpectralCutoff κ hκ (k + 1) m_o
          (noisyData 0 (δ / Real.sqrt (o : ℝ)) Zbar ω)‖ ^ 2 ∂μ +
        ‖generalSpectralCutoff κ hκ (k + 1) m_o b‖ ^ 2 := by
    have h1 : (fun ω ↦ ‖generalSpectralCutoff κ hκ (k + 1) m_o
          (fineGridBlockAverage m o (noisyData (generalExactData κ hκ m f) δ Z ω) -
            WithLp.toLp 2 (generalExactData κ hκ m_o f))‖ ^ 2) =
        fun ω ↦ ‖(∑ j ∈ s, ⟪noisyData 0 (δ / Real.sqrt (o : ℝ)) Zbar ω,
          quadLeftSingVec κ m_o j⟫_ℝ • y j) + generalSpectralCutoff κ hκ (k + 1) m_o b‖ ^ 2 := by
      ext ω
      rw [fineGridBlockAverage_noisyData_sub_exact κ hκ ho hdvd f δ Z ω,
        generalSpectralCutoff_add, add_comm,
        generalSpectralCutoff_eq_finset_sum_filter κ hκ (k + 1) m_o
          (noisyData 0 (δ / Real.sqrt (o : ℝ)) Zbar ω)]
    have h0 : (fun ω ↦ ‖generalSpectralCutoff κ hκ (k + 1) m_o
          (noisyData 0 (δ / Real.sqrt (o : ℝ)) Zbar ω)‖ ^ 2) =
        fun ω ↦ ‖(∑ j ∈ s, ⟪noisyData 0 (δ / Real.sqrt (o : ℝ)) Zbar ω,
          quadLeftSingVec κ m_o j⟫_ℝ • y j) + 0‖ ^ 2 := by
      ext ω; rw [add_zero, generalSpectralCutoff_eq_finset_sum_filter]
    rw [h1, h0, integral_norm_sq_random_sum_finset_add_det_of_orthonormal hZbar
      (δ / Real.sqrt (o : ℝ)) s (orthonormal_quadLeftSingVec κ m_o) y _,
      integral_norm_sq_random_sum_finset_add_det_of_orthonormal hZbar
      (δ / Real.sqrt (o : ℝ)) s (orthonormal_quadLeftSingVec κ m_o) y 0,
      norm_zero, zero_pow two_ne_zero, add_zero]
  have hvar : ∫ ω, ‖generalSpectralCutoff κ hκ (k + 1) m_o
        (noisyData 0 (δ / Real.sqrt (o : ℝ)) Zbar ω)‖ ^ 2 ∂μ ≤
      (4 * δ ^ 2 / (m : ℝ)) * ∑ j ∈ Finset.range (k + 1), 1 / σ j ^ 2 := by
    refine (general_noise_term_bound κ hκ hmo_ge hcut (δ / Real.sqrt (o : ℝ)) hZbar).trans_eq ?_
    dsimp only [σ]; rw [div_pow, Real.sq_sqrt ho_pos.le, ← hmul_r]
    field_simp [hmo_pos.ne', ho_pos.ne']
  let coeff : ℕ → ℝ := fun j ↦ if hj : j < m_o then ⟪b, quadLeftSingVec κ m_o ⟨j, hj⟩⟫_ℝ else 0
  let c : ℕ → ℝ := fun j ↦ coeff j / (Real.sqrt (m_o : ℝ) * quadSingVal κ m_o j)
  let w : ℕ → Lp ℝ 2 unitIccMeasure := fun j ↦ approxSingFun κ hκ m_o j
  have hcut_b : generalSpectralCutoff κ hκ (k + 1) m_o b =
      ∑ j ∈ Finset.range (k + 1), c j • w j := by
    rw [generalSpectralCutoff_def]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < m_o := (Finset.mem_range.mp hj).trans_le hkm
    simp only [c, coeff, w, hj_lt, ↓reduceDIte]
  have hexpand : ‖generalSpectralCutoff κ hκ (k + 1) m_o b‖ ^ 2 =
      (∑ j ∈ Finset.range (k + 1), c j ^ 2 * ‖w j‖ ^ 2) +
      ∑ j ∈ Finset.range (k + 1), ∑ i ∈ (Finset.range (k + 1)).erase j,
        c j * c i * ⟪w j, w i⟫_ℝ := by
    rw [hcut_b, ← real_inner_self_eq_norm_sq, sum_inner, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [inner_sum, ← Finset.add_sum_erase _ _ hj]
    congr 1
    · rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
        real_inner_self_eq_norm_sq]; ring
    · exact Finset.sum_congr rfl fun i _ ↦ by
        rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]; ring
  have hbessel : ∑ j ∈ Finset.range (k + 1), coeff j ^ 2 ≤ ‖b‖ ^ 2 := by
    have heq : ∑ j ∈ Finset.range (k + 1), coeff j ^ 2 =
        ∑ j ∈ Finset.range (k + 1),
          if hj : j < m_o then ⟪b, quadLeftSingVec κ m_o ⟨j, hj⟩⟫_ℝ ^ 2 else 0 :=
      Finset.sum_congr rfl fun j _ ↦ by dsimp only [coeff]; split_ifs <;> simp
    rw [heq]; exact sum_inner_quadLeftSingVec_sq_le hkm b
  have hbias_sq : ‖b‖ ^ 2 ≤ fredholmEvalSecondDerivSup κ f ^ 2 / (9 * 64 * (m_o : ℝ) ^ 3) :=
    norm_sq_generalBlockAvgBias_le κ hκ hm ho hdvd f
  have hdiag : ∑ j ∈ Finset.range (k + 1), c j ^ 2 * ‖w j‖ ^ 2 ≤
      fredholmEvalSecondDerivSup κ f ^ 2 / (9 * 16 * (m_o : ℝ) ^ 4 * σ k ^ 2) := by
    have hterm : ∀ j ∈ Finset.range (k + 1),
        c j ^ 2 * ‖w j‖ ^ 2 ≤ (4 / ((m_o : ℝ) * σ k ^ 2)) * coeff j ^ 2 := fun j hj ↦ by
      have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hcj := belowSpectralCutoff_mono hj_le hcut
      have hqt_sq := sq_quadratureSingularValue_gt_half_sq hκ hmo_ge hcj
      have hqt_pos := quadratureSingularValue_pos_of_belowSpectralCutoff hκ hmo_ge hcj
      have hσ_le : σ k ^ 2 ≤ σ j ^ 2 := pow_le_pow_left₀ hσk_pos.le (hanti hj_le) 2
      have hinv_le : 1 / ((m_o : ℝ) * quadSingVal κ m_o j ^ 2) ≤ 2 / ((m_o : ℝ) * σ k ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_pos_of_pos hσk_pos, sq_pos_of_pos hqt_pos]
      dsimp only [c]; rw [div_pow, mul_pow, Real.sq_sqrt hmo_pos.le]
      calc coeff j ^ 2 / ((m_o : ℝ) * quadSingVal κ m_o j ^ 2) * ‖w j‖ ^ 2
          = (1 / ((m_o : ℝ) * quadSingVal κ m_o j ^ 2)) * ‖w j‖ ^ 2 * coeff j ^ 2 := by ring
        _ ≤ (2 / ((m_o : ℝ) * σ k ^ 2)) * 2 * coeff j ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul hinv_le
              (norm_sq_approxSingFun_le_two κ hκ hmo_ge hcj) (sq_nonneg _) (by positivity))
              (sq_nonneg _)
        _ = (4 / ((m_o : ℝ) * σ k ^ 2)) * coeff j ^ 2 := by ring
    calc _ ≤ (4 / ((m_o : ℝ) * σ k ^ 2)) * ∑ j ∈ Finset.range (k + 1), coeff j ^ 2 := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
      _ ≤ (4 / ((m_o : ℝ) * σ k ^ 2)) *
            (fredholmEvalSecondDerivSup κ f ^ 2 / (9 * 64 * (m_o : ℝ) ^ 3)) :=
          mul_le_mul_of_nonneg_left (hbessel.trans hbias_sq) (by positivity)
      _ = fredholmEvalSecondDerivSup κ f ^ 2 / (9 * 16 * (m_o : ℝ) ^ 4 * σ k ^ 2) := by ring
  have hoff : ∑ j ∈ Finset.range (k + 1), ∑ i ∈ (Finset.range (k + 1)).erase j,
        c j * c i * ⟪w j, w i⟫_ℝ ≤
      (C_K ^ 2 * fredholmEvalSecondDerivSup κ f ^ 2 / (27 * 32 * (m_o : ℝ) ^ 6)) *
        ∑ j ∈ Finset.range (k + 1), 1 / σ j ^ 4 := by
    have hpair : ∀ j ∈ Finset.range (k + 1), ∀ i ∈ (Finset.range (k + 1)).erase j,
        c j * c i * ⟪w j, w i⟫_ℝ ≤
          (2 * C_K ^ 2 / (3 * (m_o : ℝ) ^ 3)) * ((|coeff j| / σ j ^ 2) * (|coeff i| / σ i ^ 2)) :=
      fun j hj i hi ↦ by
        have hj_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hi_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_of_mem_erase hi))
        have hcj := belowSpectralCutoff_mono hj_le hcut
        have hci := belowSpectralCutoff_mono hi_le hcut
        have hσj_pos : 0 < σ j := (hcj.apply j le_rfl).1
        have hσi_pos : 0 < σ i := (hci.apply i le_rfl).1
        have hqt_j_pos := quadratureSingularValue_pos_of_belowSpectralCutoff hκ hmo_ge hcj
        have hqt_i_pos := quadratureSingularValue_pos_of_belowSpectralCutoff hκ hmo_ge hci
        have hne : i ≠ j := (Finset.mem_erase.mp hi).1
        have hinner := abs_inner_approxSingFun_sub_ite_le κ hκ hmo_ge (i := i) (j := j)
          (belowSpectralCutoff_mono (max_le hi_le hj_le) hcut)
        rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim, sub_zero] at hinner
        have hinv_qt : 1 / (quadSingVal κ m_o j * quadSingVal κ m_o i) ≤ 2 / (σ j * σ i) := by
          have hsj := sq_quadratureSingularValue_gt_half_sq hκ hmo_ge hcj
          have hsi := sq_quadratureSingularValue_gt_half_sq hκ hmo_ge hci
          have hsq : (σ j * σ i) ^ 2 < (2 * (quadSingVal κ m_o j * quadSingVal κ m_o i)) ^ 2 := by
            nlinarith [sq_pos_of_pos hσi_pos, sq_pos_of_pos hσj_pos, sq_pos_of_pos hqt_i_pos,
              sq_pos_of_pos hqt_j_pos]
          have hlt := (sq_lt_sq₀ (mul_pos hσj_pos hσi_pos).le (by positivity)).mp hsq
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
        have hcc : |c j * c i| = (|coeff j| * |coeff i| / (m_o : ℝ)) *
            (1 / (quadSingVal κ m_o j * quadSingVal κ m_o i)) := by
          dsimp only [c]
          rw [abs_mul, abs_div, abs_div, abs_of_pos (mul_pos (Real.sqrt_pos.mpr hmo_pos) hqt_j_pos),
            abs_of_pos (mul_pos (Real.sqrt_pos.mpr hmo_pos) hqt_i_pos)]
          field_simp [hmo_pos.ne', hqt_j_pos.ne', hqt_i_pos.ne', (Real.sqrt_pos.mpr hmo_pos).ne']
          rw [Real.sq_sqrt hmo_pos.le]; ring
        calc c j * c i * ⟪w j, w i⟫_ℝ
            ≤ |c j * c i| * |⟪w j, w i⟫_ℝ| := (le_abs_self _).trans_eq (abs_mul _ _)
          _ ≤ ((|coeff j| * |coeff i| / (m_o : ℝ)) * (2 / (σ j * σ i))) *
                (C_K ^ 2 / (3 * σ j * σ i * (m_o : ℝ) ^ 2)) := by
              rw [hcc]
              exact mul_le_mul (mul_le_mul_of_nonneg_left hinv_qt (by positivity))
                hinner (abs_nonneg _) (by positivity)
          _ = (2 * C_K ^ 2 / (3 * (m_o : ℝ) ^ 3)) *
                ((|coeff j| / σ j ^ 2) * (|coeff i| / σ i ^ 2)) := by ring
    have hcs' : (∑ j ∈ Finset.range (k + 1), |coeff j| / σ j ^ 2) ^ 2 ≤
        (∑ j ∈ Finset.range (k + 1), 1 / σ j ^ 4) * ∑ j ∈ Finset.range (k + 1), coeff j ^ 2 := by
      convert Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (k + 1))
        (fun j ↦ 1 / σ j ^ 2) (fun j ↦ |coeff j|) using 2
      · exact Finset.sum_congr rfl fun j _ ↦ by ring
      · exact Finset.sum_congr rfl fun j _ ↦ by ring
      · exact Finset.sum_congr rfl fun j _ ↦ (sq_abs _).symm
    calc _ ≤ ∑ j ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (k + 1),
            (2 * C_K ^ 2 / (3 * (m_o : ℝ) ^ 3)) *
              ((|coeff j| / σ j ^ 2) * (|coeff i| / σ i ^ 2)) :=
          Finset.sum_le_sum fun j hj ↦ (Finset.sum_le_sum fun i hi ↦ hpair j hj i hi).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset j _) fun _ _ _ ↦ by
              positivity)
      _ = (2 * C_K ^ 2 / (3 * (m_o : ℝ) ^ 3)) *
            (∑ j ∈ Finset.range (k + 1), |coeff j| / σ j ^ 2) ^ 2 := by
          simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul]; ring
      _ ≤ (2 * C_K ^ 2 / (3 * (m_o : ℝ) ^ 3)) *
            ((∑ j ∈ Finset.range (k + 1), 1 / σ j ^ 4) *
              (fredholmEvalSecondDerivSup κ f ^ 2 / (9 * 64 * (m_o : ℝ) ^ 3))) :=
          mul_le_mul_of_nonneg_left (hcs'.trans (mul_le_mul_of_nonneg_left (hbessel.trans hbias_sq)
            (Finset.sum_nonneg fun _ _ ↦ by positivity))) (by positivity)
      _ = (C_K ^ 2 * fredholmEvalSecondDerivSup κ f ^ 2 / (27 * 32 * (m_o : ℝ) ^ 6)) *
            ∑ j ∈ Finset.range (k + 1), 1 / σ j ^ 4 := by ring
  rw [hpyth, hexpand]; linarith

end AveragedDataProp

/-! ### Main Theorem `\ref{t6}` (Four Variants) -/

section Theorem6

private lemma sqrt_add_le_sqrt_add_sqrt_t6 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b :=
  Real.sqrt_le_iff.2 ⟨by positivity, by
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]⟩

private lemma sqrt_integral_generalAveragedEstimator_sub_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (κ : ℝ → ℝ → ℝ) {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) {m o k : ℕ} (hm : 1 ≤ m) (ho : 1 ≤ o) (hdvd : o ∣ m)
    (hcut : BelowSpectralCutoff (fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)) C_K (m / o) k)
    (f : Lp ℝ 2 unitIccMeasure) {δ : ℝ} (hδ : 0 ≤ δ) {Z : Fin m → Ω → ℝ}
    (hZ : IsStandardWhiteNoise μ Z) :
    let m_o : ℕ := m / o
    let σ : ℕ → ℝ := fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)
    Real.sqrt (∫ ω, ‖generalAveragedEstimator κ hκ o (k + 1) m f δ Z ω - f‖ ^ 2 ∂μ) ≤
      (2 * δ / Real.sqrt (m : ℝ)) * Real.sqrt (∑ j ∈ Finset.range (k + 1), 1 / σ j ^ 2) +
      fredholmEvalSecondDerivSup κ f / (12 * (m_o : ℝ) ^ 2 * σ k) +
      (C_K * fredholmEvalSecondDerivSup κ f / (12 * Real.sqrt 6 * (m_o : ℝ) ^ 3)) *
        Real.sqrt (∑ j ∈ Finset.range (k + 1), 1 / σ j ^ 4) +
      ‖generalSpectralCutoff κ hκ (k + 1) m_o
        (WithLp.toLp 2 (generalExactData κ hκ m_o f)) - f‖ := by
  intro m_o σ
  have hC := hκ.nonneg
  have hM := fredholmEvalSecondDerivSup_nonneg κ f
  have hσk_pos : 0 < σ k := (hcut.apply k le_rfl).1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hS2_nn : 0 ≤ ∑ j ∈ Finset.range (k + 1), 1 / σ j ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have hS4_nn : 0 ≤ ∑ j ∈ Finset.range (k + 1), 1 / σ j ^ 4 :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  let X : Ω → Lp ℝ 2 unitIccMeasure := fun ω ↦
    generalSpectralCutoff κ hκ (k + 1) m_o
      (fineGridBlockAverage m o (noisyData (generalExactData κ hκ m f) δ Z ω) -
        WithLp.toLp 2 (generalExactData κ hκ m_o f))
  let r : Lp ℝ 2 unitIccMeasure :=
    generalSpectralCutoff κ hκ (k + 1) m_o (WithLp.toLp 2 (generalExactData κ hκ m_o f)) - f
  have hrew : (fun ω ↦ ‖generalAveragedEstimator κ hκ o (k + 1) m f δ Z ω - f‖ ^ 2) =
      fun ω ↦ ‖X ω + r‖ ^ 2 := by
    ext ω; dsimp only [X, r]
    rw [generalAveragedEstimator_def, generalSpectralCutoff_sub]; congr 2; abel
  have htri := sqrt_integral_norm_sq_add_const_le
    (integrable_norm_sq_generalAveragedDataErr κ hκ ho hdvd (k + 1) f δ hZ) r
  let A : ℝ := (2 * δ / Real.sqrt (m : ℝ)) * Real.sqrt (∑ j ∈ Finset.range (k + 1), 1 / σ j ^ 2)
  let B : ℝ := fredholmEvalSecondDerivSup κ f / (12 * (m_o : ℝ) ^ 2 * σ k)
  let C : ℝ := (C_K * fredholmEvalSecondDerivSup κ f / (12 * Real.sqrt 6 * (m_o : ℝ) ^ 3)) *
    Real.sqrt (∑ j ∈ Finset.range (k + 1), 1 / σ j ^ 4)
  have hX_sq : ∫ ω, ‖X ω‖ ^ 2 ∂μ ≤ A ^ 2 + B ^ 2 + C ^ 2 := by
    refine (general_averaged_data_prop_bound κ hκ hm ho hdvd hcut f δ hZ).trans_eq ?_
    dsimp only [A, B, C, m_o, σ] at hS2_nn hS4_nn ⊢
    simp only [mul_pow, div_pow, Real.sq_sqrt hm_pos.le, Real.sq_sqrt hS2_nn,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6), Real.sq_sqrt hS4_nn]
    ring
  have hsqrtX : Real.sqrt (∫ ω, ‖X ω‖ ^ 2 ∂μ) ≤ A + B + C :=
    calc Real.sqrt (∫ ω, ‖X ω‖ ^ 2 ∂μ)
        ≤ Real.sqrt ((A ^ 2 + B ^ 2) + C ^ 2) := Real.sqrt_le_sqrt hX_sq
      _ ≤ Real.sqrt (A ^ 2 + B ^ 2) + Real.sqrt (C ^ 2) :=
          sqrt_add_le_sqrt_add_sqrt_t6 (by positivity) (sq_nonneg C)
      _ ≤ (Real.sqrt (A ^ 2) + Real.sqrt (B ^ 2)) + Real.sqrt (C ^ 2) := by
          gcongr; exact sqrt_add_le_sqrt_add_sqrt_t6 (sq_nonneg A) (sq_nonneg B)
      _ = A + B + C := by
          rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity),
            Real.sqrt_sq (by positivity)]
  rw [hrew]; dsimp only [X, A, B, C] at htri hsqrtX ⊢; linarith

private lemma generalEstimator_zero_noise_eq {Ω : Type*} (κ : ℝ → ℝ → ℝ) {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) (k m : ℕ) (f : Lp ℝ 2 unitIccMeasure) (Z : Fin m → Ω → ℝ)
    (ω : Ω) :
    generalEstimator κ hκ k m f 0 Z ω =
      generalSpectralCutoff κ hκ k m (WithLp.toLp 2 (generalExactData κ hκ m f)) := by
  have hnoisy : noisyData (generalExactData κ hκ m f) 0 Z ω =
      WithLp.toLp 2 (generalExactData κ hκ m f) := by ext l; simp
  rw [generalEstimator_def, hnoisy]

private lemma deterministic_bound_unconditional (κ : ℝ → ℝ → ℝ) {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) {v : ℕ → Lp ℝ 2 unitIccMeasure}
    (hv : IsRightSingularFamily (fredholmOp κ hκ) v) {m k : ℕ} (hm : 1 ≤ m)
    (hcut : BelowSpectralCutoff (fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)) C_K m k)
    (f : Lp ℝ 2 unitIccMeasure) :
    let σ : ℕ → ℝ := fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)
    ‖generalSpectralCutoff κ hκ (k + 1) m (WithLp.toLp 2 (generalExactData κ hκ m f)) - f‖ ≤
      ‖fredholmKerProj κ hκ f‖ +
      Real.sqrt (∑' j : ℕ, ⟪f - fredholmKerProj κ hκ f, v (specGroupMax σ k + 1 + j)⟫_ℝ ^ 2) +
      2 * (specMaxMult σ k : ℝ) *
        Real.sqrt (∑ j ∈ Finset.Icc (specGroupMin σ k) (specGroupMax σ k), ⟪f, v j⟫_ℝ ^ 2) +
      generalDiscretizationBound κ hκ m k f := by
  obtain ⟨Ω, _, μ, Z, _, hZ⟩ := exists_isStandardWhiteNoise m
  have h := general_estimator_error_bound_unconditional κ hκ hv hm hcut f le_rfl hZ
  simp_rw [generalEstimator_zero_noise_eq] at h
  rw [integral_const, probReal_univ, smul_eq_mul, one_mul, Real.sqrt_sq (norm_nonneg _)] at h
  simpa only [mul_zero, zero_div, zero_mul, zero_add] using h

private lemma deterministic_bound_of_spectral_gap (κ : ℝ → ℝ → ℝ) {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) {v : ℕ → Lp ℝ 2 unitIccMeasure}
    (hv : IsRightSingularFamily (fredholmOp κ hκ) v) {m k : ℕ} (hm : 1 ≤ m)
    (hcut : BelowSpectralCutoff (fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)) C_K m k)
    (hgap : specGroupMax (fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)) k = k)
    {f : Lp ℝ 2 unitIccMeasure}
    (hf : f ∈ (LinearMap.ker (fredholmOp κ hκ :
      Lp ℝ 2 unitIccMeasure →ₗ[ℝ] Lp ℝ 2 unitIccMeasure))ᗮ) :
    ‖generalSpectralCutoff κ hκ (k + 1) m (WithLp.toLp 2 (generalExactData κ hκ m f)) - f‖ ≤
      Real.sqrt (∑' j : ℕ, ⟪f, v (k + 1 + j)⟫_ℝ ^ 2) +
      generalDiscretizationBound κ hκ m k f := by
  obtain ⟨Ω, _, μ, Z, _, hZ⟩ := exists_isStandardWhiteNoise m
  have h := general_estimator_error_bound_of_spectral_gap κ hκ hv hm hcut hgap hf le_rfl hZ
  simp_rw [generalEstimator_zero_noise_eq] at h
  rw [integral_const, probReal_univ, smul_eq_mul, one_mul, Real.sqrt_sq (norm_nonneg _)] at h
  simpa only [mul_zero, zero_div, zero_mul, zero_add] using h

/-- Combined variance and systematic block-averaging data propagation bound appearing as the first
three terms of Theorem `\ref{t6}` (`coarse.tex` L429). -/
def generalAveragedDataPropBound (κ : ℝ → ℝ → ℝ) {C_K : ℝ} (hκ : IsC2KernelBound κ C_K)
    (m o k : ℕ) (f : Lp ℝ 2 unitIccMeasure) (δ : ℝ) : ℝ :=
  let σ : ℕ → ℝ := fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)
  (2 * δ / Real.sqrt (m : ℝ)) * Real.sqrt (∑ j ∈ Finset.range (k + 1), 1 / σ j ^ 2) +
  fredholmEvalSecondDerivSup κ f / (12 * ((m / o : ℕ) : ℝ) ^ 2 * σ k) +
  (C_K * fredholmEvalSecondDerivSup κ f / (12 * Real.sqrt 6 * ((m / o : ℕ) : ℝ) ^ 3)) *
    Real.sqrt (∑ j ∈ Finset.range (k + 1), 1 / σ j ^ 4)

theorem generalAveragedDataPropBound_def (κ : ℝ → ℝ → ℝ) {C_K : ℝ} (hκ : IsC2KernelBound κ C_K)
    (m o k : ℕ) (f : Lp ℝ 2 unitIccMeasure) (δ : ℝ) :
    generalAveragedDataPropBound κ hκ m o k f δ =
      let σ : ℕ → ℝ := fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)
      (2 * δ / Real.sqrt (m : ℝ)) * Real.sqrt (∑ j ∈ Finset.range (k + 1), 1 / σ j ^ 2) +
      fredholmEvalSecondDerivSup κ f / (12 * ((m / o : ℕ) : ℝ) ^ 2 * σ k) +
      (C_K * fredholmEvalSecondDerivSup κ f / (12 * Real.sqrt 6 * ((m / o : ℕ) : ℝ) ^ 3)) *
        Real.sqrt (∑ j ∈ Finset.range (k + 1), 1 / σ j ^ 4) := by rfl

/-- **Unconditional Theorem `\ref{t6}`**: root-mean-square error bound valid for every
`f : Lp ℝ 2 unitIccMeasure`, exposing the kernel projection contribution
`‖fredholmKerProj κ hκ f‖`, the data propagation bound `generalAveragedDataPropBound`, and the
coarse-grid discretization error `generalDiscretizationBound κ hκ (m / o) k f`. -/
theorem general_averaged_estimator_error_bound_unconditional {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (κ : ℝ → ℝ → ℝ) {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) {v : ℕ → Lp ℝ 2 unitIccMeasure}
    (hv : IsRightSingularFamily (fredholmOp κ hκ) v) {m o k : ℕ} (hm : 1 ≤ m) (ho : 1 ≤ o)
    (hdvd : o ∣ m)
    (hcut : BelowSpectralCutoff (fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)) C_K (m / o) k)
    (f : Lp ℝ 2 unitIccMeasure) {δ : ℝ} (hδ : 0 ≤ δ) {Z : Fin m → Ω → ℝ}
    (hZ : IsStandardWhiteNoise μ Z) :
    let σ : ℕ → ℝ := fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)
    Real.sqrt (∫ ω, ‖generalAveragedEstimator κ hκ o (k + 1) m f δ Z ω - f‖ ^ 2 ∂μ) ≤
      generalAveragedDataPropBound κ hκ m o k f δ +
      ‖fredholmKerProj κ hκ f‖ +
      Real.sqrt (∑' j : ℕ, ⟪f - fredholmKerProj κ hκ f, v (specGroupMax σ k + 1 + j)⟫_ℝ ^ 2) +
      2 * (specMaxMult σ k : ℝ) *
        Real.sqrt (∑ j ∈ Finset.Icc (specGroupMin σ k) (specGroupMax σ k), ⟪f, v j⟫_ℝ ^ 2) +
      generalDiscretizationBound κ hκ (m / o) k f := by
  intro σ
  have h1 := sqrt_integral_generalAveragedEstimator_sub_le κ hκ hm ho hdvd hcut f hδ hZ
  have h2 := deterministic_bound_unconditional κ hκ hv (one_le_div_of_dvd hm hdvd) hcut f
  rw [generalAveragedDataPropBound_def]; dsimp only at h1 h2 ⊢; linarith

/-- **Theorem `\ref{t6}`** (`coarse.tex` L426–433): exact root-mean-square error bound for the
block-averaged coarse-grid quadrature spectral cut-off estimator
`\overline{\tilde{f}}^\delta_{k, m_o}` on `(\ker K)^\perp`. -/
theorem general_averaged_estimator_error_bound_mem_ker_orthogonal {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (κ : ℝ → ℝ → ℝ) {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) {v : ℕ → Lp ℝ 2 unitIccMeasure}
    (hv : IsRightSingularFamily (fredholmOp κ hκ) v) {m o k : ℕ} (hm : 1 ≤ m) (ho : 1 ≤ o)
    (hdvd : o ∣ m)
    (hcut : BelowSpectralCutoff (fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)) C_K (m / o) k)
    {f : Lp ℝ 2 unitIccMeasure}
    (hf : f ∈ (LinearMap.ker (fredholmOp κ hκ :
      Lp ℝ 2 unitIccMeasure →ₗ[ℝ] Lp ℝ 2 unitIccMeasure))ᗮ)
    {δ : ℝ} (hδ : 0 ≤ δ) {Z : Fin m → Ω → ℝ} (hZ : IsStandardWhiteNoise μ Z) :
    let σ : ℕ → ℝ := fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)
    Real.sqrt (∫ ω, ‖generalAveragedEstimator κ hκ o (k + 1) m f δ Z ω - f‖ ^ 2 ∂μ) ≤
      (2 * δ / Real.sqrt (m : ℝ)) * Real.sqrt (∑ j ∈ Finset.range (k + 1), 1 / σ j ^ 2) +
      fredholmEvalSecondDerivSup κ f / (12 * ((m / o : ℕ) : ℝ) ^ 2 * σ k) +
      (C_K * fredholmEvalSecondDerivSup κ f / (12 * Real.sqrt 6 * ((m / o : ℕ) : ℝ) ^ 3)) *
        Real.sqrt (∑ j ∈ Finset.range (k + 1), 1 / σ j ^ 4) +
      Real.sqrt (∑' j : ℕ, ⟪f, v (specGroupMax σ k + 1 + j)⟫_ℝ ^ 2) +
      2 * (specMaxMult σ k : ℝ) *
        Real.sqrt (∑ j ∈ Finset.Icc (specGroupMin σ k) (specGroupMax σ k), ⟪f, v j⟫_ℝ ^ 2) +
      ((1 + Real.sqrt (2 * (specMaxMult σ k : ℝ))) * C_K ^ 3 * ‖f‖ /
          ((m / o : ℕ) : ℝ) ^ 2) *
        Real.sqrt (∑ j ∈ Finset.range (k + 1), 1 / (specGap σ j ^ 2 * σ j ^ 2)) +
      (Real.sqrt 2 * C_K ^ 4 * ‖f‖ / (Real.sqrt 3 * ((m / o : ℕ) : ℝ) ^ 3)) *
        (∑ j ∈ Finset.range (k + 1), 1 / (specGap σ j * σ j ^ 2)) +
      (specMaxMult σ k : ℝ) *
        Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (specGroupMax σ k + 1) ↦
          20 * (specMaxMult σ i.1 : ℝ) * C_K ^ 3 * ‖f‖ /
            (specGap σ i.1 * σ i.1 * ((m / o : ℕ) : ℝ) ^ 2)) := by
  intro σ
  have h1 := sqrt_integral_generalAveragedEstimator_sub_le κ hκ hm ho hdvd hcut f hδ hZ
  have h2 := general_deterministic_error_bound_mem_ker_orthogonal κ hκ hv
    (one_le_div_of_dvd hm hdvd) hcut hf
  rw [generalDiscretizationBound_def] at h2; dsimp only at h1 h2; linarith

/-- Corollary of Theorem `\ref{t6}` for injective Fredholm operators (`\ker K = {0}`), holding
for every `f : Lp ℝ 2 unitIccMeasure`. -/
theorem general_averaged_estimator_error_bound_of_injective {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (κ : ℝ → ℝ → ℝ) {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K)
    (hker : LinearMap.ker (fredholmOp κ hκ :
      Lp ℝ 2 unitIccMeasure →ₗ[ℝ] Lp ℝ 2 unitIccMeasure) = ⊥)
    {v : ℕ → Lp ℝ 2 unitIccMeasure} (hv : IsRightSingularFamily (fredholmOp κ hκ) v)
    {m o k : ℕ} (hm : 1 ≤ m) (ho : 1 ≤ o) (hdvd : o ∣ m)
    (hcut : BelowSpectralCutoff (fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)) C_K (m / o) k)
    (f : Lp ℝ 2 unitIccMeasure) {δ : ℝ} (hδ : 0 ≤ δ) {Z : Fin m → Ω → ℝ}
    (hZ : IsStandardWhiteNoise μ Z) :
    let σ : ℕ → ℝ := fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)
    Real.sqrt (∫ ω, ‖generalAveragedEstimator κ hκ o (k + 1) m f δ Z ω - f‖ ^ 2 ∂μ) ≤
      generalAveragedDataPropBound κ hκ m o k f δ +
      Real.sqrt (∑' j : ℕ, ⟪f, v (specGroupMax σ k + 1 + j)⟫_ℝ ^ 2) +
      2 * (specMaxMult σ k : ℝ) *
        Real.sqrt (∑ j ∈ Finset.Icc (specGroupMin σ k) (specGroupMax σ k), ⟪f, v j⟫_ℝ ^ 2) +
      generalDiscretizationBound κ hκ (m / o) k f := by
  intro σ
  have h := general_averaged_estimator_error_bound_mem_ker_orthogonal κ hκ hv hm ho hdvd hcut
    (f := f) (by rw [hker, Submodule.bot_orthogonal_eq_top]; exact Submodule.mem_top) hδ hZ
  rw [generalAveragedDataPropBound_def, generalDiscretizationBound_def]
  dsimp only at h ⊢; linarith

/-- Spectral-gap specialization of Theorem `\ref{t6}` (`coarse.tex` L434): when `\psi_+(k) = k`,
the fifth term `2 M_k √(∑_{j = \psi_-(k)}^{\psi_+(k)} (f, v_j)²)` vanishes identically. -/
theorem general_averaged_estimator_error_bound_of_spectral_gap {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (κ : ℝ → ℝ → ℝ) {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) {v : ℕ → Lp ℝ 2 unitIccMeasure}
    (hv : IsRightSingularFamily (fredholmOp κ hκ) v) {m o k : ℕ} (hm : 1 ≤ m) (ho : 1 ≤ o)
    (hdvd : o ∣ m)
    (hcut : BelowSpectralCutoff (fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)) C_K (m / o) k)
    (hgap : specGroupMax (fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)) k = k)
    {f : Lp ℝ 2 unitIccMeasure}
    (hf : f ∈ (LinearMap.ker (fredholmOp κ hκ :
      Lp ℝ 2 unitIccMeasure →ₗ[ℝ] Lp ℝ 2 unitIccMeasure))ᗮ)
    {δ : ℝ} (hδ : 0 ≤ δ) {Z : Fin m → Ω → ℝ} (hZ : IsStandardWhiteNoise μ Z) :
    Real.sqrt (∫ ω, ‖generalAveragedEstimator κ hκ o (k + 1) m f δ Z ω - f‖ ^ 2 ∂μ) ≤
      generalAveragedDataPropBound κ hκ m o k f δ +
      Real.sqrt (∑' j : ℕ, ⟪f, v (k + 1 + j)⟫_ℝ ^ 2) +
      generalDiscretizationBound κ hκ (m / o) k f := by
  have h1 := sqrt_integral_generalAveragedEstimator_sub_le κ hκ hm ho hdvd hcut f hδ hZ
  have h2 := deterministic_bound_of_spectral_gap κ hκ hv (one_le_div_of_dvd hm hdvd) hcut hgap hf
  rw [generalAveragedDataPropBound_def]; dsimp only at h1 h2 ⊢; linarith

end Theorem6

end Papers.arxiv_2401_16250
