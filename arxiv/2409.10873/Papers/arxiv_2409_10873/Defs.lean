module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingxuan Zhang, "Spectral localization
   estimates for abstract linear Schr\"odinger equations", arXiv:2409.10873,
   https://arxiv.org/abs/2409.10873. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnboundedOperator.HelfferSjostrand.Weighted
public import PaperLib.Analysis.UnboundedOperator.SpectralCalculus
public import PaperLib.Analysis.UnboundedOperator.SpectralTheorem
public import PaperLib.Analysis.UnboundedOperator.TimeDependentPropagator.Bounded
public import PaperLib.Analysis.UnboundedOperator.TimeDependentPropagator.HeisenbergEvol
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Foundational Observables, Cutoff Classes, and Geometric Spectral Comparison

This module develops the spectral projection operators, bounded functional-calculus adiabatic
spectral localization observables (ASTLOs), smooth cutoff class, and geometric spectral comparison
estimates for Jingxuan Zhang, *"Spectral localization estimates for abstract linear Schrödinger
equations"*, `arXiv:2409.10873v1`, in Lean with standard axioms.

## Main declarations

* **Spectral PVM bridges & half-line projections:**
  `shiftOp`, `rescaledShiftOp`, `spectralUpperProj`, `spectralLowerProj`,
  `spectralLowerProj_eq_neg_spectralUpperProj`, `spectralUpperProj_shiftOp`.
* **Bounded real functional calculus & ASTLOs:**
  `boundedRealSymbol`, `scaledOp`, `astlo`, `scaledOp_eq_rescaledShiftOp_integral`, `scaledOp_mono`,
  `astlo_mono`, `scaledOp_comp_eq_zero_of_disjoint_support`, `continuous_scaledOp`,
  `continuous_astlo`, `hasDerivAt_scaledOp`, `hasDerivAt_astlo_of_pos`, `hasDerivAt_astlo_of_neg`.
* **ASTLO cutoff class & smooth bump infrastructure:**
  `IsAstloCutoff`, `exists_smooth_one_on_compact_in_Ioo`, `integralSqCutoff`,
  `isAstloCutoff_integral_sq`, `exists_isAstloCutoff_deriv_ge`,
  `exists_isAstloCutoff_ge_linear_comb`, `stdAstloCutoff`, `isAstloCutoff_stdAstloCutoff`,
  `IsAstloCutoff.isWeightedHelfferSjostrandSymbol`.
* **Geometric spectral localization comparison:**
  `scaledOp_zero_le_smul_spectralUpperProj`, `astlo_zero_le_smul_spectralUpperProj`,
  `smul_spectralUpperProj_le_astlo`, `propGeo`, `IsAstloCutoff.propGeo`.

## Source correspondence

* Spectral half-line projections `P_a`, `P_a^-`, reflection and shift identities:
  Section 2.1, Eq. `(Pdef)` and Remark 2.3 (`MVENonLoc7.tex`, lines 561–597).
* Adiabatic spectral localization observables `\mathcal{A}_s(t, \eta)` and time derivatives:
  Section 2.3.1, Eq. `(ASTLO)` and Section 3, Eqs. `(3.1)` and `(3.33)` (`MVENonLoc7.tex`,
  lines 666–718, 889–909, 1213–1215).
* Cutoff class `\mathcal{X}_\delta` and properties `(X1)`–`(X2)`:
  Section 3, Eq. `(3.2)` and lines 896–917 (`MVENonLoc7.tex`).
* Geometric comparison estimates:
  Section 3.3, Proposition 3.4 (`propGeo`, Eqs. `(3.44)`–`(3.47)`, lines 1350–1460).
-/

public section

noncomputable section

namespace Papers.arxiv_2409_10873

open Complex Filter Function MeasureTheory Set Topology TauCeti
open scoped InnerProductSpace LinearPMap ContDiff Interval

/-! ### 1. Spectral PVM Bridges and Half-Line Spectral Projections -/

section SpectralProjections

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma neg_one_smul_linearPMap (φ : H →ₗ.[ℂ] H) : ((-1 : ℝ) : ℂ) • φ = -φ :=
  LinearPMap.ext rfl fun _ _ _ ↦ by simp

/-- Negation preserves self-adjointness of an unbounded operator. -/
theorem isSelfAdjoint_neg {φ : H →ₗ.[ℂ] H} (hφ : IsSelfAdjoint φ) : IsSelfAdjoint (-φ) := by
  rw [← neg_one_smul_linearPMap φ]
  exact LinearPMap.isSelfAdjoint_real_smul hφ (c := -1) (by norm_num)

/-- Spectral projection-valued measure of `-φ` as pushforward along negation. -/
theorem spectralPVM_neg (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ) :
    (-φ).spectralPVM (isSelfAdjoint_neg hφ) =
      (φ.spectralPVM hφ).map (fun r : ℝ ↦ -r) measurable_neg := by
  have h1 := LinearPMap.realSpectralPVM_real_smul hφ (c := -1) (by norm_num)
  rw [← LinearPMap.spectralPVM_eq_realSpectralPVM,
    ← LinearPMap.spectralPVM_eq_realSpectralPVM] at h1
  have hmap : (φ.spectralPVM hφ).map (fun t : ℝ ↦ (-1 : ℝ) * t)
      (continuous_const.mul continuous_id).measurable =
      (φ.spectralPVM hφ).map (fun r : ℝ ↦ -r) measurable_neg :=
    ProjValMeasure.ext fun B hB ↦ by simp
  rw [← hmap]
  exact (show ∀ (A B : H →ₗ.[ℂ] H) (_ : A = B) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B),
    A.spectralPVM hA = B.spectralPVM hB by rintro _ _ rfl _ _; rfl)
    (-φ) (((-1 : ℝ) : ℂ) • φ) (neg_one_smul_linearPMap φ).symm _ _ |>.trans h1

/-- Real scalar shift `φ - b` of a partial linear map on `φ.domain`. -/
@[expose] def shiftOp (φ : H →ₗ.[ℂ] H) (b : ℝ) : H →ₗ.[ℂ] H :=
  ((-(b : ℂ) • (1 : H →L[ℂ] H)).toLinearMap) +ᵥ φ

omit [CompleteSpace H] in
@[simp] theorem shiftOp_domain (φ : H →ₗ.[ℂ] H) (b : ℝ) : (shiftOp φ b).domain = φ.domain := rfl

omit [CompleteSpace H] in
@[simp] theorem shiftOp_apply (φ : H →ₗ.[ℂ] H) (b : ℝ) (x : φ.domain) :
    shiftOp φ b x = -(b : ℂ) • (x : H) + φ x := LinearPMap.vadd_apply _ φ x

/-- Shifting a self-adjoint operator by a real scalar preserves self-adjointness. -/
theorem isSelfAdjoint_shiftOp {φ : H →ₗ.[ℂ] H} (hφ : IsSelfAdjoint φ) (b : ℝ) :
    IsSelfAdjoint (shiftOp φ b) :=
  LinearPMap.isSelfAdjoint_perturb_bounded hφ <| by
    change star (-(b : ℂ) • (1 : H →L[ℂ] H)) = -(b : ℂ) • (1 : H →L[ℂ] H); simp

/-- Spectral projection-valued measure of `shiftOp φ b` as pushforward along `r ↦ r - b`. -/
theorem spectralPVM_shiftOp (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ) (b : ℝ) :
    (shiftOp φ b).spectralPVM (isSelfAdjoint_shiftOp hφ b) =
      (φ.spectralPVM hφ).map (fun r : ℝ ↦ r - b) (measurable_id.sub measurable_const) := by
  rw [LinearPMap.spectralPVM_eq_realSpectralPVM]; symm
  have hz₀ : (-Complex.I).im ≠ 0 := by simp
  have hzb : (-Complex.I + (b : ℂ)).im ≠ 0 := by simp
  have hzb_rc : RCLike.im (-Complex.I + (b : ℂ)) ≠ 0 := by simp
  refine LinearPMap.eq_realSpectralPVM_of_integral_resolvent (isSelfAdjoint_shiftOp hφ b)
    (hz := hz₀) ?_
  rw [ProjValMeasure.integral_map]
  have hsym : BoundedBorelFunction.compStarAlgHom' (fun r : ℝ ↦ r - b)
      (measurable_id.sub measurable_const) (TauCeti.ProjValMeasure.resolventSymbol (-Complex.I) hz₀)
      = LinearPMap.resolventSymbol (-Complex.I + (b : ℂ)) hzb := by
    ext r; simp only [BoundedBorelFunction.compStarAlgHom'_apply, Complex.ofReal_sub,
      TauCeti.ProjValMeasure.resolventSymbol_apply, LinearPMap.resolventSymbol_apply]
    congr 1; ring
  rw [hsym, LinearPMap.spectralPVM_resolvent hφ hzb]; symm
  have hmem := hφ.mem_resolventSet_of_im_ne_zero hzb_rc
  refine LinearPMap.resolvent_eq_of_isResolventAt
    ⟨fun y ↦ LinearPMap.resolvent_mem_domain hmem y, fun y ↦ ?_, fun x ↦ ?_⟩
  · set u : φ.domain := ⟨φ.resolvent (-Complex.I + (b : ℂ)) y,
      LinearPMap.resolvent_mem_domain hmem y⟩
    have hsol := φ.smul_sub_apply_resolvent hmem y
    change (-Complex.I) • (u : H) - shiftOp φ b u = y
    rw [shiftOp_apply, add_smul] at *; linear_combination (norm := module) hsol
  · let x' : φ.domain := ⟨(x : H), x.2⟩
    have harg : (-Complex.I) • (x : H) - shiftOp φ b x =
        (-Complex.I + (b : ℂ)) • (x' : H) - φ x' := by
      change (-Complex.I) • (x' : H) - shiftOp φ b x' = _
      rw [shiftOp_apply, add_smul]; module
    rw [harg]; exact φ.resolvent_smul_sub_apply hmem x'

/-- Affine rescaled self-adjoint operator `s⁻¹ • (φ - α)` on `φ.domain`. -/
@[expose] def rescaledShiftOp (φ : H →ₗ.[ℂ] H) (s α : ℝ) : H →ₗ.[ℂ] H :=
  ((s⁻¹ : ℝ) : ℂ) • shiftOp φ α

theorem isSelfAdjoint_rescaledShiftOp {φ : H →ₗ.[ℂ] H} (hφ : IsSelfAdjoint φ)
    {s : ℝ} (hs : s ≠ 0) (α : ℝ) : IsSelfAdjoint (rescaledShiftOp φ s α) :=
  LinearPMap.isSelfAdjoint_real_smul (isSelfAdjoint_shiftOp hφ α) (inv_ne_zero hs)

/-- Spectral PVM of `rescaledShiftOp φ s α` as pushforward along `r ↦ (r - α) / s`. -/
theorem spectralPVM_rescaledShiftOp (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ)
    {s : ℝ} (hs : s ≠ 0) (α : ℝ) :
    (rescaledShiftOp φ s α).spectralPVM (isSelfAdjoint_rescaledShiftOp hφ hs α) =
      (φ.spectralPVM hφ).map (fun r : ℝ ↦ (r - α) / s)
        ((measurable_id.sub measurable_const).div_const s) := by
  have h1 := LinearPMap.realSpectralPVM_real_smul (isSelfAdjoint_shiftOp hφ α) (inv_ne_zero hs)
  rw [← LinearPMap.spectralPVM_eq_realSpectralPVM,
    ← LinearPMap.spectralPVM_eq_realSpectralPVM,
    spectralPVM_shiftOp φ hφ α, ProjValMeasure.map_map] at h1
  refine h1.trans (ProjValMeasure.ext fun B hB ↦ ?_)
  simp only [ProjValMeasure.map_proj]
  refine (φ.spectralPVM hφ).proj_congr ?_ _ _
  ext r; simp only [Set.mem_preimage, Function.comp_apply, div_eq_inv_mul]

/-- Upper half-line spectral projection `1_{(a, ∞)}(φ)` of a self-adjoint operator `φ`. -/
@[expose] def spectralUpperProj (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ) (a : ℝ) : H →L[ℂ] H :=
  (φ.spectralPVM hφ).proj (Set.Ioi a) measurableSet_Ioi

theorem spectralUpperProj_def (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ) (a : ℝ) :
    spectralUpperProj φ hφ a = (φ.spectralPVM hφ).proj (Set.Ioi a) measurableSet_Ioi := rfl

/-- Lower half-line spectral projection `1_{(-∞, a)}(φ)` of a self-adjoint operator `φ`. -/
@[expose] def spectralLowerProj (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ) (a : ℝ) : H →L[ℂ] H :=
  (φ.spectralPVM hφ).proj (Set.Iio a) measurableSet_Iio

theorem spectralLowerProj_def (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ) (a : ℝ) :
    spectralLowerProj φ hφ a = (φ.spectralPVM hφ).proj (Set.Iio a) measurableSet_Iio := rfl

theorem isSelfAdjoint_spectralUpperProj (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ) (a : ℝ) :
    _root_.IsSelfAdjoint (spectralUpperProj φ hφ a) :=
  (φ.spectralPVM hφ).isSelfAdjoint_proj (Set.Ioi a) measurableSet_Ioi

theorem isSelfAdjoint_spectralLowerProj (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ) (a : ℝ) :
    _root_.IsSelfAdjoint (spectralLowerProj φ hφ a) :=
  (φ.spectralPVM hφ).isSelfAdjoint_proj (Set.Iio a) measurableSet_Iio

@[simp] theorem spectralUpperProj_adjoint (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ) (a : ℝ) :
    (spectralUpperProj φ hφ a).adjoint = spectralUpperProj φ hφ a :=
  ContinuousLinearMap.isSelfAdjoint_iff'.mp (isSelfAdjoint_spectralUpperProj φ hφ a)

@[simp] theorem spectralLowerProj_adjoint (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ) (a : ℝ) :
    (spectralLowerProj φ hφ a).adjoint = spectralLowerProj φ hφ a :=
  ContinuousLinearMap.isSelfAdjoint_iff'.mp (isSelfAdjoint_spectralLowerProj φ hφ a)

@[simp] theorem spectralUpperProj_comp_self (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ) (a : ℝ) :
    (spectralUpperProj φ hφ a).comp (spectralUpperProj φ hφ a) = spectralUpperProj φ hφ a :=
  (φ.spectralPVM hφ).proj_idem (Set.Ioi a) measurableSet_Ioi

@[simp] theorem spectralLowerProj_comp_self (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ) (a : ℝ) :
    (spectralLowerProj φ hφ a).comp (spectralLowerProj φ hφ a) = spectralLowerProj φ hφ a :=
  (φ.spectralPVM hφ).proj_idem (Set.Iio a) measurableSet_Iio

theorem spectralUpperProj_nonneg (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ) (a : ℝ) :
    0 ≤ spectralUpperProj φ hφ a :=
  ContinuousLinearMap.nonneg_iff_isPositive.mpr
    ((φ.spectralPVM hφ).isPositive_proj (Set.Ioi a) measurableSet_Ioi)

theorem spectralLowerProj_nonneg (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ) (a : ℝ) :
    0 ≤ spectralLowerProj φ hφ a :=
  ContinuousLinearMap.nonneg_iff_isPositive.mpr
    ((φ.spectralPVM hφ).isPositive_proj (Set.Iio a) measurableSet_Iio)

private lemma pvm_proj_mono (P : ProjValMeasure ℝ H) {B C : Set ℝ}
    (hB : MeasurableSet B) (hC : MeasurableSet C) (hBC : B ⊆ C) :
    P.proj B hB ≤ P.proj C hC := by
  rw [ContinuousLinearMap.le_def]
  have hu := P.proj_union hB (hC.diff hB) disjoint_sdiff_self_right
  rw [P.proj_congr (Set.union_sdiff_cancel hBC) (hB.union (hC.diff hB)) hC] at hu
  rw [show P.proj C hC - P.proj B hB = P.proj (C \ B) (hC.diff hB) by
    linear_combination (norm := module) hu]
  exact P.isPositive_proj (C \ B) (hC.diff hB)

theorem spectralUpperProj_le_one (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ) (a : ℝ) :
    spectralUpperProj φ hφ a ≤ 1 := by
  simpa [spectralUpperProj_def, ContinuousLinearMap.one_def] using
    pvm_proj_mono (φ.spectralPVM hφ) measurableSet_Ioi MeasurableSet.univ (Set.subset_univ _)

theorem spectralLowerProj_le_one (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ) (a : ℝ) :
    spectralLowerProj φ hφ a ≤ 1 := by
  simpa [spectralLowerProj_def, ContinuousLinearMap.one_def] using
    pvm_proj_mono (φ.spectralPVM hφ) measurableSet_Iio MeasurableSet.univ (Set.subset_univ _)

theorem norm_spectralUpperProj_le_one (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ) (a : ℝ) :
    ‖spectralUpperProj φ hφ a‖ ≤ 1 :=
  ((φ.spectralPVM hφ).isStarProjection_proj (Set.Ioi a) measurableSet_Ioi).norm_le

theorem spectralUpperProj_anti (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ)
    {a b : ℝ} (hab : a ≤ b) : spectralUpperProj φ hφ b ≤ spectralUpperProj φ hφ a :=
  pvm_proj_mono (φ.spectralPVM hφ) measurableSet_Ioi measurableSet_Ioi (Set.Ioi_subset_Ioi hab)

theorem spectralLowerProj_mono (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ)
    {a b : ℝ} (hab : a ≤ b) : spectralLowerProj φ hφ a ≤ spectralLowerProj φ hφ b :=
  pvm_proj_mono (φ.spectralPVM hφ) measurableSet_Iio measurableSet_Iio (Set.Iio_subset_Iio hab)

/-- Expectation-to-norm identity `‖P_a ψ‖² = Re ⟪ψ, P_a ψ⟫` for upper spectral projections. -/
theorem norm_sq_spectralUpperProj_apply (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ)
    (a : ℝ) (ψ : H) :
    ‖spectralUpperProj φ hφ a ψ‖ ^ 2 = (⟪ψ, spectralUpperProj φ hφ a ψ⟫_ℂ).re := by
  rw [spectralUpperProj_def, (φ.spectralPVM hφ).norm_sq_proj_apply,
    (φ.spectralPVM hφ).inner_proj, Complex.ofReal_re]

/-- Expectation-to-norm identity `‖P_a^- ψ‖² = Re ⟪ψ, P_a^- ψ⟫` for lower spectral projections. -/
theorem norm_sq_spectralLowerProj_apply (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ)
    (a : ℝ) (ψ : H) :
    ‖spectralLowerProj φ hφ a ψ‖ ^ 2 = (⟪ψ, spectralLowerProj φ hφ a ψ⟫_ℂ).re := by
  rw [spectralLowerProj_def, (φ.spectralPVM hφ).norm_sq_proj_apply,
    (φ.spectralPVM hφ).inner_proj, Complex.ofReal_re]

/-- Reflection identity `1_{(-∞, a)}(φ) = 1_{(-a, ∞)}(-φ)`. -/
theorem spectralLowerProj_eq_neg_spectralUpperProj (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ)
    (a : ℝ) :
    spectralLowerProj φ hφ a = spectralUpperProj (-φ) (isSelfAdjoint_neg hφ) (-a) := by
  rw [spectralLowerProj_def, spectralUpperProj_def, spectralPVM_neg, ProjValMeasure.map_proj]
  exact (φ.spectralPVM hφ).proj_congr (by ext r; simp) measurableSet_Iio
    (measurable_neg measurableSet_Ioi)

/-- Shift identity `1_{(a, ∞)}(φ - b) = 1_{(b + a, ∞)}(φ)`. -/
theorem spectralUpperProj_shiftOp (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ) (b a : ℝ) :
    spectralUpperProj (shiftOp φ b) (isSelfAdjoint_shiftOp hφ b) a =
      spectralUpperProj φ hφ (b + a) := by
  rw [spectralUpperProj_def, spectralUpperProj_def, spectralPVM_shiftOp, ProjValMeasure.map_proj]
  refine (φ.spectralPVM hφ).proj_congr ?_ _ measurableSet_Ioi
  ext r; simp only [Set.mem_preimage, Set.mem_Ioi]; constructor <;> intro h <;> linarith

end SpectralProjections

/-! ### 2. Bounded Real Functional Calculus and Adiabatic Spectral Localization Observables -/

section AstloCalculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Bundle a bounded Borel-measurable real function `η : ℝ → ℝ` as a `BoundedBorelFunction ℝ`. -/
@[expose] def boundedRealSymbol (η : ℝ → ℝ) (hη_meas : Measurable η)
    (hη_bdd : ∃ M, ∀ x, |η x| ≤ M) : BoundedBorelFunction ℝ :=
  BoundedBorelFunction.ofFunction (fun x ↦ (η x : ℂ))
    (Complex.continuous_ofReal.measurable.comp hη_meas)
    (let ⟨M, hM⟩ := hη_bdd
     ⟨max M 0, le_max_right _ _, fun x ↦ by
       rw [Complex.norm_real, Real.norm_eq_abs]; exact (hM x).trans (le_max_left _ _)⟩)

@[simp] theorem boundedRealSymbol_apply (η : ℝ → ℝ) (hη_meas : Measurable η)
    (hη_bdd : ∃ M, ∀ x, |η x| ≤ M) (x : ℝ) :
    boundedRealSymbol η hη_meas hη_bdd x = (η x : ℂ) := BoundedBorelFunction.ofFunction_apply ..

@[simp] theorem star_boundedRealSymbol (η : ℝ → ℝ) (hη_meas : Measurable η)
    (hη_bdd : ∃ M, ∀ x, |η x| ≤ M) :
    star (boundedRealSymbol η hη_meas hη_bdd) = boundedRealSymbol η hη_meas hη_bdd := by
  ext x; simp

/-- Time-independent rescaled spectral observable `η((φ - α) / s)` via the spectral PVM of `φ`. -/
@[expose] def scaledOp (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ) (s α : ℝ) (η : ℝ → ℝ)
    (hη_meas : Measurable η) (hη_bdd : ∃ M, ∀ x, |η x| ≤ M) : H →L[ℂ] H :=
  (φ.spectralPVM hφ).integral
    (boundedRealSymbol (fun r ↦ η ((r - α) / s))
      (hη_meas.comp ((measurable_id.sub measurable_const).div_const s))
      (let ⟨M, hM⟩ := hη_bdd; ⟨M, fun r ↦ hM ((r - α) / s)⟩))

theorem scaledOp_def (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ) (s α : ℝ) (η : ℝ → ℝ)
    (hη_meas : Measurable η) (hη_bdd : ∃ M, ∀ x, |η x| ≤ M) :
    scaledOp φ hφ s α η hη_meas hη_bdd =
      (φ.spectralPVM hφ).integral
        (boundedRealSymbol (fun r ↦ η ((r - α) / s))
          (hη_meas.comp ((measurable_id.sub measurable_const).div_const s))
          (let ⟨M, hM⟩ := hη_bdd; ⟨M, fun r ↦ hM ((r - α) / s)⟩)) := rfl

/-- Adiabatic spectral localization observable `η((φ - c |t|) / s)`. -/
@[expose] def astlo (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ) (c s t : ℝ) (η : ℝ → ℝ)
    (hη_meas : Measurable η) (hη_bdd : ∃ M, ∀ x, |η x| ≤ M) : H →L[ℂ] H :=
  scaledOp φ hφ s (c * |t|) η hη_meas hη_bdd

theorem astlo_def (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ) (c s t : ℝ) (η : ℝ → ℝ)
    (hη_meas : Measurable η) (hη_bdd : ∃ M, ∀ x, |η x| ≤ M) :
    astlo φ hφ c s t η hη_meas hη_bdd =
      (φ.spectralPVM hφ).integral
        (boundedRealSymbol (fun r ↦ η ((r - c * |t|) / s))
          (hη_meas.comp ((measurable_id.sub measurable_const).div_const s))
          (let ⟨M, hM⟩ := hη_bdd; ⟨M, fun r ↦ hM ((r - c * |t|) / s)⟩)) := rfl

@[simp] theorem astlo_eq_scaledOp (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ) (c s t : ℝ) (η : ℝ → ℝ)
    (hη_meas : Measurable η) (hη_bdd : ∃ M, ∀ x, |η x| ≤ M) :
    astlo φ hφ c s t η hη_meas hη_bdd = scaledOp φ hφ s (c * |t|) η hη_meas hη_bdd := rfl

theorem astlo_zero_time (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ) (c s : ℝ) (η : ℝ → ℝ)
    (hη_meas : Measurable η) (hη_bdd : ∃ M, ∀ x, |η x| ≤ M) :
    astlo φ hφ c s 0 η hη_meas hη_bdd = scaledOp φ hφ s 0 η hη_meas hη_bdd := by simp [astlo]

theorem astlo_of_nonneg (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ) (c s : ℝ)
    {t : ℝ} (ht : 0 ≤ t) (η : ℝ → ℝ) (hη_meas : Measurable η) (hη_bdd : ∃ M, ∀ x, |η x| ≤ M) :
    astlo φ hφ c s t η hη_meas hη_bdd = scaledOp φ hφ s (c * t) η hη_meas hη_bdd := by
  rw [astlo_eq_scaledOp, abs_of_nonneg ht]

theorem astlo_of_nonpos (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ) (c s : ℝ)
    {t : ℝ} (ht : t ≤ 0) (η : ℝ → ℝ) (hη_meas : Measurable η) (hη_bdd : ∃ M, ∀ x, |η x| ≤ M) :
    astlo φ hφ c s t η hη_meas hη_bdd = scaledOp φ hφ s (-c * t) η hη_meas hη_bdd := by
  rw [astlo_eq_scaledOp, abs_of_nonpos ht, mul_neg, neg_mul]

/-- Identification of `scaledOp φ hφ s α η` with the spectral integral of `η` against the
rescaled operator `s⁻¹ • (φ - α)` when `s ≠ 0`. -/
theorem scaledOp_eq_rescaledShiftOp_integral (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ)
    {s : ℝ} (hs : s ≠ 0) (α : ℝ) (η : ℝ → ℝ)
    (hη_meas : Measurable η) (hη_bdd : ∃ M, ∀ x, |η x| ≤ M) :
    scaledOp φ hφ s α η hη_meas hη_bdd =
      ((rescaledShiftOp φ s α).spectralPVM (isSelfAdjoint_rescaledShiftOp hφ hs α)).integral
        (boundedRealSymbol η hη_meas hη_bdd) := by
  rw [spectralPVM_rescaledShiftOp φ hφ hs α, ProjValMeasure.integral_map, scaledOp_def]
  congr 1; ext r; simp

@[simp] theorem scaledOp_zero (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ) (s α : ℝ)
    (h_meas : Measurable (0 : ℝ → ℝ)) (h_bdd : ∃ M, ∀ x : ℝ, |(0 : ℝ → ℝ) x| ≤ M) :
    scaledOp φ hφ s α 0 h_meas h_bdd = 0 := by
  rw [scaledOp_def]; convert map_zero (φ.spectralPVM hφ).integral; ext r; simp

theorem scaledOp_add (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ) (s α : ℝ)
    {η₁ η₂ : ℝ → ℝ} (h₁m : Measurable η₁) (h₁b : ∃ M, ∀ x, |η₁ x| ≤ M)
    (h₂m : Measurable η₂) (h₂b : ∃ M, ∀ x, |η₂ x| ≤ M) (h₁₂b : ∃ M, ∀ x, |(η₁ + η₂) x| ≤ M) :
    scaledOp φ hφ s α (η₁ + η₂) (h₁m.add h₂m) h₁₂b =
      scaledOp φ hφ s α η₁ h₁m h₁b + scaledOp φ hφ s α η₂ h₂m h₂b := by
  rw [scaledOp_def, scaledOp_def, scaledOp_def, ← map_add]; congr 1; ext r; simp

theorem scaledOp_const_mul (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ) (s α a : ℝ)
    {η : ℝ → ℝ} (hm : Measurable η) (hb : ∃ M, ∀ x, |η x| ≤ M) (hab : ∃ M, ∀ x, |a * η x| ≤ M) :
    scaledOp φ hφ s α (fun x ↦ a * η x) (measurable_const.mul hm) hab =
      (a : ℂ) • scaledOp φ hφ s α η hm hb := by
  rw [scaledOp_def, scaledOp_def, ← map_smul (φ.spectralPVM hφ).integral (a : ℂ) _]
  congr 1; ext r; rw [BoundedBorelFunction.smul_apply]; simp

theorem scaledOp_mul (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ) (s α : ℝ)
    {η₁ η₂ : ℝ → ℝ} (h₁m : Measurable η₁) (h₁b : ∃ M, ∀ x, |η₁ x| ≤ M)
    (h₂m : Measurable η₂) (h₂b : ∃ M, ∀ x, |η₂ x| ≤ M) (h₁₂b : ∃ M, ∀ x, |(η₁ * η₂) x| ≤ M) :
    scaledOp φ hφ s α (η₁ * η₂) (h₁m.mul h₂m) h₁₂b =
      (scaledOp φ hφ s α η₁ h₁m h₁b).comp (scaledOp φ hφ s α η₂ h₂m h₂b) := by
  rw [scaledOp_def, scaledOp_def, scaledOp_def, ← ContinuousLinearMap.mul_def, ← map_mul]
  congr 1; ext r; simp

/-- Disjoint-support orthogonality for `scaledOp`. -/
theorem scaledOp_comp_eq_zero_of_disjoint_support (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ)
    (s α : ℝ) {η₁ η₂ : ℝ → ℝ} (h₁m : Measurable η₁) (h₁b : ∃ M, ∀ x, |η₁ x| ≤ M)
    (h₂m : Measurable η₂) (h₂b : ∃ M, ∀ x, |η₂ x| ≤ M)
    (hdisj : Disjoint (Function.support η₁) (Function.support η₂)) :
    (scaledOp φ hφ s α η₁ h₁m h₁b).comp (scaledOp φ hφ s α η₂ h₂m h₂b) = 0 := by
  have hprod : η₁ * η₂ = 0 := funext fun x ↦ by
    by_cases hx : η₁ x = 0; · simp [hx]
    · exact mul_eq_zero_of_right _ (by by_contra h₂; exact Set.disjoint_left.mp hdisj hx h₂)
  rw [← scaledOp_mul φ hφ s α h₁m h₁b h₂m h₂b ⟨0, fun x ↦ by rw [hprod]; simp⟩]; simp [hprod]

theorem astlo_comp_eq_zero_of_disjoint_support (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ)
    (c s t : ℝ) {η₁ η₂ : ℝ → ℝ} (h₁m : Measurable η₁) (h₁b : ∃ M, ∀ x, |η₁ x| ≤ M)
    (h₂m : Measurable η₂) (h₂b : ∃ M, ∀ x, |η₂ x| ≤ M)
    (hdisj : Disjoint (Function.support η₁) (Function.support η₂)) :
    (astlo φ hφ c s t η₁ h₁m h₁b).comp (astlo φ hφ c s t η₂ h₂m h₂b) = 0 :=
  scaledOp_comp_eq_zero_of_disjoint_support φ hφ s (c * |t|) h₁m h₁b h₂m h₂b hdisj

theorem isSelfAdjoint_scaledOp (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ) (s α : ℝ)
    (η : ℝ → ℝ) (hη_meas : Measurable η) (hη_bdd : ∃ M, ∀ x, |η x| ≤ M) :
    _root_.IsSelfAdjoint (scaledOp φ hφ s α η hη_meas hη_bdd) := by
  change star (scaledOp φ hφ s α η hη_meas hη_bdd) = scaledOp φ hφ s α η hη_meas hη_bdd
  rw [scaledOp_def, ← map_star, star_boundedRealSymbol]

theorem isSelfAdjoint_astlo (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ) (c s t : ℝ)
    (η : ℝ → ℝ) (hη_meas : Measurable η) (hη_bdd : ∃ M, ∀ x, |η x| ≤ M) :
    _root_.IsSelfAdjoint (astlo φ hφ c s t η hη_meas hη_bdd) :=
  isSelfAdjoint_scaledOp φ hφ s (c * |t|) η hη_meas hη_bdd

@[simp] theorem scaledOp_adjoint (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ) (s α : ℝ)
    (η : ℝ → ℝ) (hη_meas : Measurable η) (hη_bdd : ∃ M, ∀ x, |η x| ≤ M) :
    (scaledOp φ hφ s α η hη_meas hη_bdd).adjoint = scaledOp φ hφ s α η hη_meas hη_bdd :=
  ContinuousLinearMap.isSelfAdjoint_iff'.mp (isSelfAdjoint_scaledOp φ hφ s α η hη_meas hη_bdd)

theorem astlo_adjoint (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ) (c s t : ℝ)
    (η : ℝ → ℝ) (hη_meas : Measurable η) (hη_bdd : ∃ M, ∀ x, |η x| ≤ M) :
    (astlo φ hφ c s t η hη_meas hη_bdd).adjoint = astlo φ hφ c s t η hη_meas hη_bdd :=
  scaledOp_adjoint φ hφ s (c * |t|) η hη_meas hη_bdd

/-- General PVM pointwise-to-Loewner monotonicity for bounded real symbols. -/
theorem pvm_integral_le_of_pointwise (P : ProjValMeasure ℝ H)
    {f g : ℝ → ℝ} (hf_m : Measurable f) (hf_b : ∃ M, ∀ x, |f x| ≤ M)
    (hg_m : Measurable g) (hg_b : ∃ M, ∀ x, |g x| ≤ M) (hfg : ∀ r : ℝ, f r ≤ g r) :
    P.integral (boundedRealSymbol f hf_m hf_b) ≤ P.integral (boundedRealSymbol g hg_m hg_b) := by
  rw [ContinuousLinearMap.le_def]
  have hsub_b : ∃ M, ∀ r, |(g - f) r| ≤ M :=
    let ⟨Mf, hMf⟩ := hf_b; let ⟨Mg, hMg⟩ := hg_b
    ⟨Mg + Mf, fun r ↦ (abs_sub (g r) (f r)).trans (add_le_add (hMg r) (hMf r))⟩
  have hdiff : P.integral (boundedRealSymbol g hg_m hg_b) -
      P.integral (boundedRealSymbol f hf_m hf_b) =
      P.integral (boundedRealSymbol (g - f) (hg_m.sub hf_m) hsub_b) := by
    rw [← _root_.map_sub]; congr 1; ext r; simp
  rw [hdiff]
  set T := P.integral (boundedRealSymbol (g - f) (hg_m.sub hf_m) hsub_b)
  have hsa : _root_.IsSelfAdjoint T := by
    change star T = T; rw [← map_star, star_boundedRealSymbol]
  refine ⟨hsa.isSymmetric, fun x ↦ ?_⟩
  have hsym : ⟪T x, x⟫_ℂ = ⟪x, T x⟫_ℂ := hsa.isSymmetric x x
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, hsym, ← P.integral_diag_eq_inner_integral]
  simp only [boundedRealSymbol_apply, Pi.sub_apply]
  rw [integral_complex_ofReal, RCLike.re_to_complex, Complex.ofReal_re]
  exact integral_nonneg fun r ↦ sub_nonneg.mpr (hfg r)

/-- Pointwise-to-Loewner monotonicity of `scaledOp`. -/
theorem scaledOp_mono (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ) (s α : ℝ)
    {η₁ η₂ : ℝ → ℝ} (h₁m : Measurable η₁) (h₁b : ∃ M, ∀ x, |η₁ x| ≤ M)
    (h₂m : Measurable η₂) (h₂b : ∃ M, ∀ x, |η₂ x| ≤ M) (hle : ∀ x : ℝ, η₁ x ≤ η₂ x) :
    scaledOp φ hφ s α η₁ h₁m h₁b ≤ scaledOp φ hφ s α η₂ h₂m h₂b :=
  pvm_integral_le_of_pointwise (φ.spectralPVM hφ) _ _ _ _ fun r ↦ hle ((r - α) / s)

theorem astlo_mono (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ) (c s t : ℝ)
    {η₁ η₂ : ℝ → ℝ} (h₁m : Measurable η₁) (h₁b : ∃ M, ∀ x, |η₁ x| ≤ M)
    (h₂m : Measurable η₂) (h₂b : ∃ M, ∀ x, |η₂ x| ≤ M) (hle : ∀ x : ℝ, η₁ x ≤ η₂ x) :
    astlo φ hφ c s t η₁ h₁m h₁b ≤ astlo φ hφ c s t η₂ h₂m h₂b :=
  scaledOp_mono φ hφ s (c * |t|) h₁m h₁b h₂m h₂b hle

theorem scaledOp_nonneg (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ) (s α : ℝ)
    {η : ℝ → ℝ} (hm : Measurable η) (hb : ∃ M, ∀ x, |η x| ≤ M) (hnn : ∀ x, 0 ≤ η x) :
    0 ≤ scaledOp φ hφ s α η hm hb := by
  have h0b : ∃ M, ∀ x : ℝ, |(0 : ℝ → ℝ) x| ≤ M := ⟨0, fun _ ↦ by simp⟩
  rw [← scaledOp_zero φ hφ s α measurable_const h0b]
  exact scaledOp_mono φ hφ s α measurable_const h0b hm hb hnn

theorem astlo_nonneg (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ) (c s t : ℝ)
    {η : ℝ → ℝ} (hm : Measurable η) (hb : ∃ M, ∀ x, |η x| ≤ M) (hnn : ∀ x, 0 ≤ η x) :
    0 ≤ astlo φ hφ c s t η hm hb := scaledOp_nonneg φ hφ s (c * |t|) hm hb hnn

theorem scaledOp_le_smul_one (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ) (s α : ℝ)
    {η : ℝ → ℝ} (hm : Measurable η) (hb : ∃ M₀, ∀ x, |η x| ≤ M₀) {M : ℝ} (hM : ∀ x, η x ≤ M) :
    scaledOp φ hφ s α η hm hb ≤ (M : ℂ) • (1 : H →L[ℂ] H) := by
  have hconst : (M : ℂ) • (1 : H →L[ℂ] H) =
      scaledOp φ hφ s α (fun _ ↦ M) measurable_const ⟨|M|, fun _ ↦ le_rfl⟩ := by
    rw [scaledOp_def, ← map_one (φ.spectralPVM hφ).integral,
      ← map_smul (φ.spectralPVM hφ).integral (M : ℂ) _]
    congr 1; ext r; rw [BoundedBorelFunction.smul_apply]; simp
  rw [hconst]; exact scaledOp_mono φ hφ s α hm hb measurable_const ⟨|M|, fun _ ↦ le_rfl⟩ hM

theorem astlo_le_smul_one (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ) (c s t : ℝ)
    {η : ℝ → ℝ} (hm : Measurable η) (hb : ∃ M₀, ∀ x, |η x| ≤ M₀) {M : ℝ} (hM : ∀ x, η x ≤ M) :
    astlo φ hφ c s t η hm hb ≤ (M : ℂ) • (1 : H →L[ℂ] H) :=
  scaledOp_le_smul_one φ hφ s (c * |t|) hm hb hM

theorem norm_scaledOp_le (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ) (s α : ℝ)
    {η : ℝ → ℝ} (hm : Measurable η) (hb : ∃ M₀, ∀ x, |η x| ≤ M₀)
    {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ x, |η x| ≤ M) : ‖scaledOp φ hφ s α η hm hb‖ ≤ M := by
  rw [scaledOp_def]
  exact (φ.spectralPVM hφ).norm_integral_le hM₀ fun r ↦ by
    simpa [Complex.norm_real] using hM ((r - α) / s)

theorem norm_astlo_le (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ) (c s t : ℝ)
    {η : ℝ → ℝ} (hm : Measurable η) (hb : ∃ M₀, ∀ x, |η x| ≤ M₀)
    {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ x, |η x| ≤ M) : ‖astlo φ hφ c s t η hm hb‖ ≤ M :=
  norm_scaledOp_le φ hφ s (c * |t|) hm hb hM₀ hM

omit [CompleteSpace H] in
/-- Real nonnegative scalar multiplication preserves the Loewner order on `H →L[ℂ] H`. -/
theorem smul_le_smul_of_nonneg_left {A B : H →L[ℂ] H} (hAB : A ≤ B) {r : ℝ} (hr : 0 ≤ r) :
    (r : ℂ) • A ≤ (r : ℂ) • B := by
  rw [ContinuousLinearMap.le_def] at hAB ⊢; rw [← smul_sub]
  refine (ContinuousLinearMap.isPositive_iff_complex _).mpr fun x ↦ ?_
  obtain ⟨hsym, hre⟩ := (ContinuousLinearMap.isPositive_iff_complex _).mp hAB x
  simp only [_root_.smul_apply, inner_smul_left, Complex.conj_ofReal,
    RCLike.re_to_complex] at hsym hre ⊢
  rw [hsym.symm, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact ⟨rfl, mul_nonneg hr hre⟩

/-- Operator Cauchy–Schwarz inequality `P† ∘L Q + Q† ∘L P ≤ P† ∘L P + Q† ∘L Q`. -/
theorem adjoint_comp_add_comp_adjoint_le (P Q : H →L[ℂ] H) :
    P.adjoint.comp Q + Q.adjoint.comp P ≤ P.adjoint.comp P + Q.adjoint.comp Q := by
  rw [ContinuousLinearMap.le_def]
  rw [show P.adjoint.comp P + Q.adjoint.comp Q - (P.adjoint.comp Q + Q.adjoint.comp P) =
      (P - Q).adjoint.comp (P - Q) by ext x; simp; abel]
  exact ContinuousLinearMap.isPositive_adjoint_comp_self (P - Q)

private lemma lipschitz_of_deriv_le {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    {L : ℝ} (hL : ∀ x, |deriv g x| ≤ L) (x y : ℝ) : |g x - g y| ≤ L * |x - y| := by
  simpa [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_deriv_le (fun z _ ↦ hg z)
    (fun z _ ↦ by simpa [Real.norm_eq_abs] using hL z) (mem_univ y) (mem_univ x)

private lemma quadratic_taylor_bound {η : ℝ → ℝ} (hη : ContDiff ℝ 2 η)
    {L : ℝ} (hL : ∀ x, |iteratedDeriv 2 η x| ≤ L) (a b : ℝ) :
    |η b - η a - deriv η a * (b - a)| ≤ L * (b - a) ^ 2 := by
  have hL₀ : 0 ≤ L := (abs_nonneg _).trans (hL 0)
  have hη_diff : Differentiable ℝ η := hη.differentiable (by norm_num)
  have hd_diff : Differentiable ℝ (deriv η) :=
    (contDiff_succ_iff_deriv.mp hη).2.2.differentiable one_ne_zero
  have hdd : ∀ x, |deriv (deriv η) x| ≤ L := fun x ↦ by simpa [iteratedDeriv_succ] using hL x
  let g : ℝ → ℝ := fun u ↦ η u - η a - deriv η a * (u - a)
  have hdg (u : ℝ) : HasDerivAt g (deriv η u - deriv η a) u :=
    ((hη_diff u).hasDerivAt.sub_const _).sub
      (by simpa using ((hasDerivAt_id u).sub_const a).const_mul (deriv η a))
  have hbd : ∀ u ∈ uIcc a b, ‖deriv g u‖ ≤ L * |b - a| := fun u hu ↦ by
    rw [(hdg u).deriv, Real.norm_eq_abs]
    have hua : |u - a| ≤ |b - a| := by
      rcases le_total a b with hab | hba
      · rw [uIcc_of_le hab] at hu
        rw [abs_of_nonneg (by linarith [hu.1]), abs_of_nonneg (by linarith)]; linarith [hu.2]
      · rw [uIcc_of_ge hba] at hu
        rw [abs_of_nonpos (by linarith [hu.2]), abs_of_nonpos (by linarith)]; linarith [hu.1]
    exact (lipschitz_of_deriv_le hd_diff hdd u a).trans (mul_le_mul_of_nonneg_left hua hL₀)
  have hmvt := (convex_uIcc a b).norm_image_sub_le_of_norm_deriv_le
    (fun u _ ↦ (hdg u).differentiableAt) hbd left_mem_uIcc right_mem_uIcc
  have hg_sub : ‖g b - g a‖ = |η b - η a - deriv η a * (b - a)| := by
    rw [Real.norm_eq_abs]; dsimp [g]; congr 1; ring
  rw [hg_sub, Real.norm_eq_abs] at hmvt
  exact hmvt.trans_eq (by rw [mul_assoc, ← sq, sq_abs])

/-- Operator-norm continuity of `τ ↦ scaledOp φ hφ s (α τ) η` for continuous `α` and `C¹`
globally Lipschitz `η`. -/
theorem continuous_scaledOp (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ) (s : ℝ)
    {α : ℝ → ℝ} (hα : Continuous α) {η : ℝ → ℝ} (hη : ContDiff ℝ 1 η)
    (hη_bdd : ∃ M, ∀ x, |η x| ≤ M) (hη'_bdd : ∃ L, ∀ x, |deriv η x| ≤ L) :
    Continuous (fun τ ↦ scaledOp φ hφ s (α τ) η hη.continuous.measurable hη_bdd) := by
  obtain ⟨L, hL⟩ := hη'_bdd
  have hL₀ : 0 ≤ L := (abs_nonneg _).trans (hL 0)
  have hη_diff : Differentiable ℝ η := hη.differentiable one_ne_zero
  rw [continuous_iff_continuousAt]; intro t; rw [Metric.continuousAt_iff]; intro ε hε
  set K : ℝ := L * |s|⁻¹ + 1
  have hK : 0 < K := by positivity
  obtain ⟨δ₀, hδ₀, hα_close⟩ :=
    Metric.continuousAt_iff.mp (hα.continuousAt (x := t)) (ε / K) (div_pos hε hK)
  refine ⟨δ₀, hδ₀, fun τ hτ ↦ ?_⟩
  rw [dist_eq_norm]
  let diffSym : ℝ → ℝ := fun r ↦ η ((r - α τ) / s) - η ((r - α t) / s)
  have hd_meas : Measurable diffSym :=
    ((hη.continuous.comp ((continuous_id.sub continuous_const).div_const s)).sub
      (hη.continuous.comp ((continuous_id.sub continuous_const).div_const s))).measurable
  have hd_bdd : ∃ M₀, ∀ r, |diffSym r| ≤ M₀ :=
    let ⟨M, hM⟩ := hη_bdd; ⟨M + M, fun r ↦ (abs_sub _ _).trans (add_le_add (hM _) (hM _))⟩
  have hsub : scaledOp φ hφ s (α τ) η hη.continuous.measurable hη_bdd -
      scaledOp φ hφ s (α t) η hη.continuous.measurable hη_bdd =
      (φ.spectralPVM hφ).integral (boundedRealSymbol diffSym hd_meas hd_bdd) := by
    rw [scaledOp_def, scaledOp_def, ← _root_.map_sub]; congr 1; ext r; simp [diffSym]
  have hnorm : ‖(φ.spectralPVM hφ).integral (boundedRealSymbol diffSym hd_meas hd_bdd)‖ ≤
      L * |s|⁻¹ * |α τ - α t| := by
    refine (φ.spectralPVM hφ).norm_integral_le (by positivity) fun r ↦ ?_
    rw [boundedRealSymbol_apply, Complex.norm_real, Real.norm_eq_abs]
    have h1 := lipschitz_of_deriv_le hη_diff hL ((r - α τ) / s) ((r - α t) / s)
    have h2 : |(r - α τ) / s - (r - α t) / s| = |s|⁻¹ * |α τ - α t| := by
      rw [show (r - α τ) / s - (r - α t) / s = -(α τ - α t) * s⁻¹ by
        simp only [div_eq_mul_inv]; ring, abs_mul, abs_neg, abs_inv, mul_comm]
    rwa [h2, ← mul_assoc] at h1
  have hα_lt : |α τ - α t| < ε / K := by simpa [Real.dist_eq] using hα_close hτ
  rw [hsub]
  exact (hnorm.trans (mul_le_mul_of_nonneg_right (by simp [K]) (abs_nonneg _))).trans_lt
    ((mul_lt_mul_of_pos_left hα_lt hK).trans_eq (mul_div_cancel₀ ε hK.ne'))

/-- Operator-norm continuity of `τ ↦ astlo φ hφ c s τ η` on all of `ℝ`. -/
theorem continuous_astlo (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ) (c s : ℝ)
    {η : ℝ → ℝ} (hη : ContDiff ℝ 1 η) (hη_bdd : ∃ M, ∀ x, |η x| ≤ M)
    (hη'_bdd : ∃ L, ∀ x, |deriv η x| ≤ L) :
    Continuous (fun τ ↦ astlo φ hφ c s τ η hη.continuous.measurable hη_bdd) :=
  continuous_scaledOp φ hφ s (continuous_const.mul continuous_abs) hη hη_bdd hη'_bdd

/-- Operator-norm chain rule for `τ ↦ scaledOp φ hφ s (α τ) η` at any `t` where `α` is
differentiable and `η` is `C²` with bounded first and second derivatives. -/
theorem hasDerivAt_scaledOp (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ) (s : ℝ)
    {α : ℝ → ℝ} {α' t : ℝ} (hα : HasDerivAt α α' t) {η : ℝ → ℝ} (hη : ContDiff ℝ 2 η)
    (hη_bdd : ∃ M, ∀ x, |η x| ≤ M) (hη'_bdd : ∃ M₁, ∀ x, |deriv η x| ≤ M₁)
    (hη''_bdd : ∃ L, ∀ x, |iteratedDeriv 2 η x| ≤ L) :
    HasDerivAt (fun τ ↦ scaledOp φ hφ s (α τ) η hη.continuous.measurable hη_bdd)
      ((-α' * s⁻¹ : ℂ) • scaledOp φ hφ s (α t) (deriv η)
        (hη.continuous_deriv one_le_two).measurable hη'_bdd) t := by
  obtain ⟨L, hL⟩ := hη''_bdd
  have hL₀ : 0 ≤ L := (abs_nonneg _).trans (hL 0)
  have ⟨M₁, hM₁⟩ := hη'_bdd
  have hM₁₀ : 0 ≤ M₁ := (abs_nonneg _).trans (hM₁ 0)
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro ε hε
  have hα_o := Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO_nhds_zero.mp hα)
  set K₁ : ℝ := 1 + |α'|; set C₁ : ℝ := L * s⁻¹ ^ 2 * K₁ ^ 2; set C₂ : ℝ := M₁ * |s|⁻¹
  have hC₁_ne : C₁ + 1 ≠ 0 := by positivity
  have hC₂_ne : C₂ + 1 ≠ 0 := by positivity
  filter_upwards [hα_o (show 0 < ε / (2 * (C₂ + 1)) by positivity), hα_o zero_lt_one,
    Metric.ball_mem_nhds (0 : ℝ) (show 0 < ε / (2 * (C₁ + 1)) by positivity)] with h hh1 hh2 hh3
  simp only [Real.norm_eq_abs, smul_eq_mul, one_mul] at hh1 hh2
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh3
  have hΔ_le : |α (t + h) - α t| ≤ K₁ * |h| := by
    have htri := (abs_sub_abs_le_abs_sub (α (t + h) - α t) (h * α')).trans hh2
    rw [abs_mul, mul_comm |h| |α'|] at htri
    linarith [show K₁ * |h| = |h| + |α'| * |h| by simp [K₁]; ring]
  let rem : ℝ → ℝ := fun r ↦ η ((r - α (t + h)) / s) - η ((r - α t) / s) -
    h * (-α' * s⁻¹ * deriv η ((r - α t) / s))
  have hrem_meas : Measurable rem :=
    (((hη.continuous.comp ((continuous_id.sub continuous_const).div_const s)).sub
      (hη.continuous.comp ((continuous_id.sub continuous_const).div_const s))).sub
      (continuous_const.mul (continuous_const.mul ((hη.continuous_deriv one_le_two).comp
        ((continuous_id.sub continuous_const).div_const s))))).measurable
  have hrem_pt (r : ℝ) :
      |rem r| ≤ L * s⁻¹ ^ 2 * (α (t + h) - α t) ^ 2 + M₁ * |s|⁻¹ * |α (t + h) - α t - h * α'| := by
    set u_h : ℝ := (r - α (t + h)) / s; set u_0 : ℝ := (r - α t) / s
    set Δ : ℝ := α (t + h) - α t
    have huh : u_h - u_0 = -Δ * s⁻¹ := by simp only [u_h, u_0, Δ, div_eq_mul_inv]; ring
    have hsplit : rem r = (η u_h - η u_0 - deriv η u_0 * (u_h - u_0)) +
        deriv η u_0 * (-s⁻¹ * (Δ - h * α')) := by
      dsimp only [rem]; change η u_h - η u_0 - h * (-α' * s⁻¹ * deriv η u_0) = _; rw [huh]; ring
    have hq : |η u_h - η u_0 - deriv η u_0 * (u_h - u_0)| ≤ L * s⁻¹ ^ 2 * Δ ^ 2 :=
      (quadratic_taylor_bound hη hL u_0 u_h).trans_eq (by rw [huh]; ring)
    have hl : |deriv η u_0 * (-s⁻¹ * (Δ - h * α'))| ≤ M₁ * |s|⁻¹ * |Δ - h * α'| := by
      rw [abs_mul, abs_mul, abs_neg, abs_inv, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hM₁ u_0) (inv_nonneg.mpr (abs_nonneg s))) (abs_nonneg _)
    rw [hsplit]; exact (abs_add_le _ _).trans (add_le_add hq hl)
  set B : ℝ := L * s⁻¹ ^ 2 * (α (t + h) - α t) ^ 2 + M₁ * |s|⁻¹ * |α (t + h) - α t - h * α'|
  have hsmul_coe (X : H →L[ℂ] H) : h • X = (h : ℂ) • X := by ext v; simp
  have hdiff_eq : scaledOp φ hφ s (α (t + h)) η hη.continuous.measurable hη_bdd -
      scaledOp φ hφ s (α t) η hη.continuous.measurable hη_bdd -
      h • ((-α' * s⁻¹ : ℂ) • scaledOp φ hφ s (α t) (deriv η)
        (hη.continuous_deriv one_le_two).measurable hη'_bdd) =
      (φ.spectralPVM hφ).integral (boundedRealSymbol rem hrem_meas ⟨B, hrem_pt⟩) := by
    rw [hsmul_coe, smul_smul, scaledOp_def, scaledOp_def, scaledOp_def,
      ← map_smul (φ.spectralPVM hφ).integral ((h : ℂ) * (-α' * s⁻¹ : ℂ)) _,
      ← _root_.map_sub, ← _root_.map_sub]
    congr 1; ext r; simp [rem, mul_assoc]
  have hnorm_le :
      ‖(φ.spectralPVM hφ).integral (boundedRealSymbol rem hrem_meas ⟨B, hrem_pt⟩)‖ ≤ B :=
    (φ.spectralPVM hφ).norm_integral_le (by positivity) fun r ↦ by
      simpa [Complex.norm_real] using hrem_pt r
  have hB1 : L * s⁻¹ ^ 2 * (α (t + h) - α t) ^ 2 ≤ (ε / 2) * |h| := by
    have hsq : (α (t + h) - α t) ^ 2 ≤ K₁ ^ 2 * |h| ^ 2 := by
      rw [← sq_abs (α (t + h) - α t), ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hΔ_le 2
    calc L * s⁻¹ ^ 2 * (α (t + h) - α t) ^ 2
        ≤ L * s⁻¹ ^ 2 * (K₁ ^ 2 * |h| ^ 2) := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = C₁ * |h| ^ 2 := by dsimp [C₁]; ring
      _ ≤ (C₁ + 1) * |h| * |h| := by nlinarith [sq_nonneg |h|]
      _ ≤ (C₁ + 1) * (ε / (2 * (C₁ + 1))) * |h| := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hh3.le (by positivity)) (abs_nonneg h)
      _ = (ε / 2) * |h| := by field_simp [hC₁_ne]
  have hB2 : M₁ * |s|⁻¹ * |α (t + h) - α t - h * α'| ≤ (ε / 2) * |h| :=
    calc C₂ * |α (t + h) - α t - h * α'|
        ≤ (C₂ + 1) * |α (t + h) - α t - h * α'| :=
          mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ ≤ (C₂ + 1) * ((ε / (2 * (C₂ + 1))) * |h|) :=
          mul_le_mul_of_nonneg_left hh1 (by positivity)
      _ = (ε / 2) * |h| := by field_simp [hC₂_ne]
  rw [hdiff_eq, Real.norm_eq_abs]; exact hnorm_le.trans (by dsimp [B]; linarith)

/-- Everywhere operator-norm differentiability of `τ ↦ scaledOp φ hφ s (v * τ) η` on `ℝ`. -/
theorem hasDerivAt_scaledOp_linear (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ) (v s t : ℝ)
    {η : ℝ → ℝ} (hη : ContDiff ℝ 2 η) (hη_bdd : ∃ M, ∀ x, |η x| ≤ M)
    (hη'_bdd : ∃ M₁, ∀ x, |deriv η x| ≤ M₁) (hη''_bdd : ∃ L, ∀ x, |iteratedDeriv 2 η x| ≤ L) :
    HasDerivAt (fun τ ↦ scaledOp φ hφ s (v * τ) η hη.continuous.measurable hη_bdd)
      ((-v * s⁻¹ : ℂ) • scaledOp φ hφ s (v * t) (deriv η)
        (hη.continuous_deriv one_le_two).measurable hη'_bdd) t :=
  hasDerivAt_scaledOp φ hφ s (by simpa using (hasDerivAt_id t).const_mul v)
    hη hη_bdd hη'_bdd hη''_bdd

/-- Operator-norm time derivative of `τ ↦ astlo φ hφ c s τ η` for `t > 0`. -/
theorem hasDerivAt_astlo_of_pos (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ) (c s : ℝ)
    {t : ℝ} (ht : 0 < t) {η : ℝ → ℝ} (hη : ContDiff ℝ 2 η)
    (hη_bdd : ∃ M, ∀ x, |η x| ≤ M) (hη'_bdd : ∃ M₁, ∀ x, |deriv η x| ≤ M₁)
    (hη''_bdd : ∃ L, ∀ x, |iteratedDeriv 2 η x| ≤ L) :
    HasDerivAt (fun τ ↦ astlo φ hφ c s τ η hη.continuous.measurable hη_bdd)
      ((-c * s⁻¹ : ℂ) • astlo φ hφ c s t (deriv η)
        (hη.continuous_deriv one_le_two).measurable hη'_bdd) t := by
  have hα : HasDerivAt (fun τ : ℝ ↦ c * |τ|) c t :=
    (by simpa using (hasDerivAt_id t).const_mul c : HasDerivAt (fun τ ↦ c * τ) c t)
      |>.congr_of_eventuallyEq (by filter_upwards [Ioi_mem_nhds ht] with τ hτ; simp [abs_of_pos hτ])
  exact hasDerivAt_scaledOp φ hφ s hα hη hη_bdd hη'_bdd hη''_bdd

/-- Operator-norm time derivative of `τ ↦ astlo φ hφ c s τ η` for `t < 0`. -/
theorem hasDerivAt_astlo_of_neg (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ) (c s : ℝ)
    {t : ℝ} (ht : t < 0) {η : ℝ → ℝ} (hη : ContDiff ℝ 2 η)
    (hη_bdd : ∃ M, ∀ x, |η x| ≤ M) (hη'_bdd : ∃ M₁, ∀ x, |deriv η x| ≤ M₁)
    (hη''_bdd : ∃ L, ∀ x, |iteratedDeriv 2 η x| ≤ L) :
    HasDerivAt (fun τ ↦ astlo φ hφ c s τ η hη.continuous.measurable hη_bdd)
      ((c * s⁻¹ : ℂ) • astlo φ hφ c s t (deriv η)
        (hη.continuous_deriv one_le_two).measurable hη'_bdd) t := by
  have hα : HasDerivAt (fun τ : ℝ ↦ c * |τ|) (-c) t :=
    (by simpa using (hasDerivAt_id t).const_mul (-c) : HasDerivAt (fun τ ↦ -c * τ) (-c) t)
      |>.congr_of_eventuallyEq (by filter_upwards [Iio_mem_nhds ht] with τ hτ; simp [abs_of_neg hτ])
  simpa using hasDerivAt_scaledOp φ hφ s hα hη hη_bdd hη'_bdd hη''_bdd

end AstloCalculus

/-! ### 3. Smooth Cutoff Class and Dominated Integral Constructions -/

section AstloCutoffs

private lemma hasCompactSupport_of_tsupport_subset_Ioo {f : ℝ → ℝ} {a b : ℝ}
    (h : tsupport f ⊆ Set.Ioo a b) : HasCompactSupport f :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport f) (h.trans Set.Ioo_subset_Icc_self)

private lemma exists_abs_le_of_hasCompactSupport {f : ℝ → ℝ} (hf : Continuous f)
    (hcpt : HasCompactSupport f) : ∃ M, ∀ x, |f x| ≤ M :=
  let ⟨M, hM⟩ := hf.bounded_above_of_compact_support hcpt
  ⟨M, fun x ↦ by simpa [Real.norm_eq_abs] using hM x⟩

private lemma eq_const_on_Ici_of_deriv_eq_zero {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    {a : ℝ} (hd : ∀ y ≥ a, deriv f y = 0) {x : ℝ} (hx : a ≤ x) : f x = f a := by
  simpa [sub_eq_zero] using (convex_Ici a).norm_image_sub_le_of_norm_deriv_le (C := 0)
    (fun y _ ↦ hf y) (fun y hy ↦ by simp [hd y hy]) le_rfl hx

/-- Smooth box bump equal to `1` on `[a, b]` and vanishing outside `(a₁, b₁)`
(`a₁ < a`, `b < b₁`). -/
@[expose] def smoothBoxBump (a₁ a b b₁ x : ℝ) : ℝ :=
  Real.smoothTransition ((x - a₁) / (a - a₁)) * Real.smoothTransition ((b₁ - x) / (b₁ - b))

private lemma contDiff_smoothBoxBump (a₁ a b b₁ : ℝ) :
    ContDiff ℝ ∞ (smoothBoxBump a₁ a b b₁) :=
  (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))

private lemma smoothBoxBump_bounds (a₁ a b b₁ x : ℝ) :
    0 ≤ smoothBoxBump a₁ a b b₁ x ∧ smoothBoxBump a₁ a b b₁ x ≤ 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
   (mul_le_of_le_one_right (Real.smoothTransition.nonneg _)
     (Real.smoothTransition.le_one _)).trans (Real.smoothTransition.le_one _)⟩

private lemma tsupport_smoothBoxBump_subset {a₁ a b b₁ : ℝ} (ha : a₁ < a) (hb : b < b₁) :
    tsupport (smoothBoxBump a₁ a b b₁) ⊆ Set.Icc a₁ b₁ := by
  refine closure_minimal (fun x hx ↦ ⟨?_, ?_⟩) isClosed_Icc
  · by_contra hlt
    have hnp : (x - a₁) / (a - a₁) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.mpr ha).le
    exact hx (by simp [smoothBoxBump, Real.smoothTransition.zero_of_nonpos hnp])
  · by_contra hgt
    have hnp : (b₁ - x) / (b₁ - b) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.mpr hb).le
    exact hx (by simp [smoothBoxBump, Real.smoothTransition.zero_of_nonpos hnp])

private lemma smoothBoxBump_eq_one_on_Icc {a₁ a b b₁ x : ℝ} (ha : a₁ < a) (hb : b < b₁)
    (hx : x ∈ Set.Icc a b) : smoothBoxBump a₁ a b b₁ x = 1 := by
  have h1 : 1 ≤ (x - a₁) / (a - a₁) := (one_le_div (sub_pos.mpr ha)).mpr (by linarith [hx.1])
  have h2 : 1 ≤ (b₁ - x) / (b₁ - b) := (one_le_div (sub_pos.mpr hb)).mpr (by linarith [hx.2])
  simp [smoothBoxBump, Real.smoothTransition.one_of_one_le h1,
    Real.smoothTransition.one_of_one_le h2]

/-- For any compact `K ⊆ (0, δ)`, there exists a smooth function `θ` with values in `[0, 1]`,
compact support inside `(0, δ)`, and `θ ≡ 1` on `K`. -/
theorem exists_smooth_one_on_compact_in_Ioo {δ : ℝ} {K : Set ℝ}
    (hK : IsCompact K) (hK_sub : K ⊆ Set.Ioo 0 δ) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ x, 0 ≤ θ x ∧ θ x ≤ 1) ∧
      HasCompactSupport θ ∧ tsupport θ ⊆ Set.Ioo 0 δ ∧ ∀ x ∈ K, θ x = 1 := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨0, contDiff_const, fun _ ↦ ⟨le_rfl, zero_le_one⟩, HasCompactSupport.zero,
      by simp, fun _ hx ↦ False.elim hx⟩
  · set a : ℝ := sInf K; set b : ℝ := sSup K
    have ha_mem : a ∈ Set.Ioo 0 δ := hK_sub (hK.sInf_mem hKne)
    have hb_mem : b ∈ Set.Ioo 0 δ := hK_sub (hK.sSup_mem hKne)
    have ha_lt : a / 2 < a := by linarith [ha_mem.1]
    have hb_lt : b < (b + δ) / 2 := by linarith [hb_mem.2]
    have hsub : tsupport (smoothBoxBump (a / 2) a b ((b + δ) / 2)) ⊆ Set.Ioo 0 δ :=
      (tsupport_smoothBoxBump_subset ha_lt hb_lt).trans fun x hx ↦
        ⟨by linarith [ha_mem.1, hx.1], by linarith [hb_mem.2, hx.2]⟩
    exact ⟨smoothBoxBump (a / 2) a b ((b + δ) / 2), contDiff_smoothBoxBump ..,
      fun x ↦ smoothBoxBump_bounds _ _ _ _ x, hasCompactSupport_of_tsupport_subset_Ioo hsub, hsub,
      fun x hx ↦ smoothBoxBump_eq_one_on_Icc ha_lt hb_lt
        ⟨csInf_le hK.bddBelow hx, le_csSup hK.bddAbove hx⟩⟩

/-- Admissible smooth ASTLO cutoff predicate at transition width `δ`: smooth nonnegative functions
supported in `(0, ∞)` with nonnegative derivative supported compactly inside `(0, δ)` and smooth
compactly supported square root `√(χ')`. -/
@[expose] def IsAstloCutoff (δ : ℝ) (χ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ χ ∧ (∀ x, 0 ≤ χ x) ∧ tsupport χ ⊆ Set.Ioi 0 ∧ (∀ x, 0 ≤ deriv χ x) ∧
    ContDiff ℝ ∞ (fun x ↦ Real.sqrt (deriv χ x)) ∧
    HasCompactSupport (fun x ↦ Real.sqrt (deriv χ x)) ∧ tsupport (deriv χ) ⊆ Set.Ioo 0 δ

theorem isAstloCutoff_def (δ : ℝ) (χ : ℝ → ℝ) :
    IsAstloCutoff δ χ ↔
      ContDiff ℝ ∞ χ ∧ (∀ x, 0 ≤ χ x) ∧ tsupport χ ⊆ Set.Ioi 0 ∧ (∀ x, 0 ≤ deriv χ x) ∧
        ContDiff ℝ ∞ (fun x ↦ Real.sqrt (deriv χ x)) ∧
        HasCompactSupport (fun x ↦ Real.sqrt (deriv χ x)) ∧
        tsupport (deriv χ) ⊆ Set.Ioo 0 δ := Iff.rfl

namespace IsAstloCutoff

lemma contDiff {δ : ℝ} {χ : ℝ → ℝ} (hχ : IsAstloCutoff δ χ) : ContDiff ℝ ∞ χ := hχ.1
lemma nonneg {δ : ℝ} {χ : ℝ → ℝ} (hχ : IsAstloCutoff δ χ) (x : ℝ) : 0 ≤ χ x := hχ.2.1 x
lemma tsupport_subset {δ : ℝ} {χ : ℝ → ℝ} (hχ : IsAstloCutoff δ χ) :
    tsupport χ ⊆ Set.Ioi 0 := hχ.2.2.1
lemma deriv_nonneg {δ : ℝ} {χ : ℝ → ℝ} (hχ : IsAstloCutoff δ χ) (x : ℝ) :
    0 ≤ deriv χ x := hχ.2.2.2.1 x
lemma contDiff_sqrt_deriv {δ : ℝ} {χ : ℝ → ℝ} (hχ : IsAstloCutoff δ χ) :
    ContDiff ℝ ∞ (fun x ↦ Real.sqrt (deriv χ x)) := hχ.2.2.2.2.1
lemma hasCompactSupport_sqrt_deriv {δ : ℝ} {χ : ℝ → ℝ} (hχ : IsAstloCutoff δ χ) :
    HasCompactSupport (fun x ↦ Real.sqrt (deriv χ x)) := hχ.2.2.2.2.2.1
lemma tsupport_deriv_subset {δ : ℝ} {χ : ℝ → ℝ} (hχ : IsAstloCutoff δ χ) :
    tsupport (deriv χ) ⊆ Set.Ioo 0 δ := hχ.2.2.2.2.2.2
lemma continuous {δ : ℝ} {χ : ℝ → ℝ} (hχ : IsAstloCutoff δ χ) : Continuous χ :=
  hχ.contDiff.continuous
lemma measurable {δ : ℝ} {χ : ℝ → ℝ} (hχ : IsAstloCutoff δ χ) : Measurable χ :=
  hχ.continuous.measurable
lemma sq_sqrt_deriv {δ : ℝ} {χ : ℝ → ℝ} (hχ : IsAstloCutoff δ χ) (x : ℝ) :
    Real.sqrt (deriv χ x) ^ 2 = deriv χ x := Real.sq_sqrt (hχ.deriv_nonneg x)

lemma tsupport_sqrt_deriv_eq {δ : ℝ} {χ : ℝ → ℝ} (hχ : IsAstloCutoff δ χ) :
    tsupport (fun x ↦ Real.sqrt (deriv χ x)) = tsupport (deriv χ) := by
  unfold tsupport; congr 1; ext x
  simp [Function.mem_support, Real.sqrt_eq_zero (hχ.deriv_nonneg x)]

lemma tsupport_sqrt_deriv_subset {δ : ℝ} {χ : ℝ → ℝ} (hχ : IsAstloCutoff δ χ) :
    tsupport (fun x ↦ Real.sqrt (deriv χ x)) ⊆ Set.Ioo 0 δ :=
  hχ.tsupport_sqrt_deriv_eq.trans_subset hχ.tsupport_deriv_subset

lemma hasCompactSupport_deriv {δ : ℝ} {χ : ℝ → ℝ} (hχ : IsAstloCutoff δ χ) :
    HasCompactSupport (deriv χ) := hasCompactSupport_of_tsupport_subset_Ioo hχ.tsupport_deriv_subset

lemma tsupport_iteratedDeriv_subset {δ : ℝ} {χ : ℝ → ℝ} (hχ : IsAstloCutoff δ χ)
    {k : ℕ} (hk : 1 ≤ k) : tsupport (iteratedDeriv k χ) ⊆ Set.Ioo 0 δ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [show iteratedDeriv (m + 1) χ = iteratedDeriv m (deriv χ) from iteratedDeriv_succ' ..]
  have hsub : ∀ j : ℕ, tsupport (iteratedDeriv j (deriv χ)) ⊆ tsupport (deriv χ) := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih => rw [iteratedDeriv_succ]; exact Set.Subset.trans _root_.tsupport_deriv_subset ih
  exact (hsub m).trans hχ.tsupport_deriv_subset

lemma hasCompactSupport_iteratedDeriv {δ : ℝ} {χ : ℝ → ℝ} (hχ : IsAstloCutoff δ χ)
    {k : ℕ} (hk : 1 ≤ k) : HasCompactSupport (iteratedDeriv k χ) :=
  hasCompactSupport_of_tsupport_subset_Ioo (hχ.tsupport_iteratedDeriv_subset hk)

lemma monotone {δ : ℝ} {χ : ℝ → ℝ} (hχ : IsAstloCutoff δ χ) : Monotone χ :=
  monotone_of_deriv_nonneg (hχ.contDiff.differentiable (by simp)) hχ.deriv_nonneg

lemma eq_zero_of_nonpos {δ : ℝ} {χ : ℝ → ℝ} (hχ : IsAstloCutoff δ χ) {x : ℝ} (hx : x ≤ 0) :
    χ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ (not_lt.mpr hx) (hχ.tsupport_subset hm)

lemma eq_at_delta_of_ge {δ : ℝ} {χ : ℝ → ℝ} (hχ : IsAstloCutoff δ χ) {x : ℝ} (hx : δ ≤ x) :
    χ x = χ δ :=
  eq_const_on_Ici_of_deriv_eq_zero (hχ.contDiff.differentiable (by simp))
    (fun y hy ↦ image_eq_zero_of_notMem_tsupport
      fun hm ↦ (not_lt.mpr hy) (hχ.tsupport_deriv_subset hm).2) hx

lemma le_at_delta {δ : ℝ} {χ : ℝ → ℝ} (hχ : IsAstloCutoff δ χ) (x : ℝ) : χ x ≤ max (χ δ) 0 := by
  rcases le_total x δ with hx | hx
  · exact (hχ.monotone hx).trans (le_max_left _ _)
  · rw [hχ.eq_at_delta_of_ge hx]; exact le_max_left _ _

lemma exists_abs_le {δ : ℝ} {χ : ℝ → ℝ} (hχ : IsAstloCutoff δ χ) : ∃ M, ∀ x, |χ x| ≤ M :=
  ⟨max (χ δ) 0, fun x ↦ by rw [abs_of_nonneg (hχ.nonneg x)]; exact hχ.le_at_delta x⟩

lemma exists_abs_deriv_le {δ : ℝ} {χ : ℝ → ℝ} (hχ : IsAstloCutoff δ χ) :
    ∃ M₁, ∀ x, |deriv χ x| ≤ M₁ :=
  exists_abs_le_of_hasCompactSupport (hχ.contDiff.continuous_deriv (by simp))
    hχ.hasCompactSupport_deriv

lemma exists_abs_iteratedDeriv_le {δ : ℝ} {χ : ℝ → ℝ} (hχ : IsAstloCutoff δ χ)
    {k : ℕ} (hk : 1 ≤ k) : ∃ L, ∀ x, |iteratedDeriv k χ x| ≤ L :=
  exists_abs_le_of_hasCompactSupport (hχ.contDiff.continuous_iteratedDeriv k (by simp))
    (hχ.hasCompactSupport_iteratedDeriv hk)

/-- Every `IsAstloCutoff` function satisfies the Hunziker–Sigal weighted Helffer–Sjöstrand symbol
condition `IsWeightedHelfferSjostrandSymbol ν 1 χ` of order `p = 1` for every regularity `ν : ℕ`. -/
theorem isWeightedHelfferSjostrandSymbol {δ : ℝ} {χ : ℝ → ℝ}
    (hχ : IsAstloCutoff δ χ) (ν : ℕ) :
    LinearPMap.IsWeightedHelfferSjostrandSymbol ν 1 χ := by
  have hterm_bdd (m : ℕ) : ∃ Cm : ℝ, 0 ≤ Cm ∧ ∀ x : ℝ,
      LinearPMap.realBracket x ^ ((m : ℝ) - ((1 : ℕ) : ℝ) + 1) * |iteratedDeriv m χ x| ≤ Cm := by
    rcases m with _ | m
    · obtain ⟨M, hM⟩ := hχ.exists_abs_le
      exact ⟨M, (abs_nonneg _).trans (hM 0), fun x ↦ by simpa using hM x⟩
    · let g : ℝ → ℝ := fun x ↦ LinearPMap.realBracket x ^ (((m + 1 : ℕ) : ℝ) - ((1 : ℕ) : ℝ) + 1) *
        |iteratedDeriv (m + 1) χ x|
      have hcpt : HasCompactSupport g :=
        (hχ.hasCompactSupport_iteratedDeriv (Nat.succ_pos m)).norm.mul_left
      have hcont : Continuous g :=
        (LinearPMap.continuous_realBracket.rpow_const fun x ↦
          Or.inl (LinearPMap.realBracket_ne_zero x)).mul
          ((hχ.contDiff.continuous_iteratedDeriv (m + 1) (by simp)).abs)
      obtain ⟨Cm, hCm⟩ := exists_abs_le_of_hasCompactSupport hcont hcpt
      exact ⟨max Cm 0, le_max_right _ _,
        fun x ↦ (le_abs_self (g x)).trans ((hCm x).trans (le_max_left Cm 0))⟩
  choose C hC₀ hC using hterm_bdd
  exact LinearPMap.isWeightedHelfferSjostrandSymbol_of_decay_bound
    (hχ.contDiff.of_le (by simp)) zero_lt_one (Finset.sum_nonneg fun m _ ↦ hC₀ m) fun m hm x ↦
      (hC m x).trans (Finset.single_le_sum (fun j _ ↦ hC₀ j) hm)

end IsAstloCutoff

/-- Antiderivative-of-square cutoff constructor `ξ(x) = ∫ y in 0..x, (w y) ^ 2`. -/
@[expose] def integralSqCutoff (w : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y in (0 : ℝ)..x, (w y) ^ 2

theorem integralSqCutoff_def (w : ℝ → ℝ) (x : ℝ) :
    integralSqCutoff w x = ∫ y in (0 : ℝ)..x, (w y) ^ 2 := rfl

theorem hasDerivAt_integralSqCutoff {w : ℝ → ℝ} (hw : Continuous w) (x : ℝ) :
    HasDerivAt (integralSqCutoff w) ((w x) ^ 2) x :=
  (intervalIntegral.integral_hasStrictDerivAt_right ((hw.pow 2).intervalIntegrable 0 x)
    ((hw.pow 2).stronglyMeasurableAtFilter volume (𝓝 x)) (hw.pow 2).continuousAt).hasDerivAt

@[simp] theorem deriv_integralSqCutoff {w : ℝ → ℝ} (hw : Continuous w) (x : ℝ) :
    deriv (integralSqCutoff w) x = (w x) ^ 2 := (hasDerivAt_integralSqCutoff hw x).deriv

/-- If `w` is smooth, nonnegative, and compactly supported inside `(0, δ)`, then
`integralSqCutoff w` belongs to `IsAstloCutoff δ`. -/
theorem isAstloCutoff_integral_sq {δ : ℝ} {w : ℝ → ℝ}
    (hw_smooth : ContDiff ℝ ∞ w) (hw_nonneg : ∀ x, 0 ≤ w x) (hw_supp : tsupport w ⊆ Set.Ioo 0 δ) :
    IsAstloCutoff δ (integralSqCutoff w) := by
  have hw_cont : Continuous w := hw_smooth.continuous
  have hd_eq : deriv (integralSqCutoff w) = fun x ↦ (w x) ^ 2 :=
    funext (deriv_integralSqCutoff hw_cont)
  have hdiff : Differentiable ℝ (integralSqCutoff w) :=
    fun x ↦ (hasDerivAt_integralSqCutoff hw_cont x).differentiableAt
  have hd_smooth : ContDiff ℝ ∞ (deriv (integralSqCutoff w)) := by rw [hd_eq]; exact hw_smooth.pow 2
  have hsmooth : ContDiff ℝ ∞ (integralSqCutoff w) := contDiff_infty.mpr fun n ↦ by
    cases n with
    | zero => exact contDiff_zero.mpr hdiff.continuous
    | succ m =>
      exact (contDiff_succ_iff_deriv (n := (m : ℕ∞))).mpr
        ⟨hdiff, by simp, hd_smooth.of_le (by simp)⟩
  have hnn (x : ℝ) : 0 ≤ integralSqCutoff w x := by
    rcases le_total 0 x with hx | hx
    · exact intervalIntegral.integral_nonneg hx fun y _ ↦ sq_nonneg (w y)
    · have hzero : ∀ y ∈ Set.uIcc 0 x, (w y) ^ 2 = 0 := fun y hy ↦ by
        rw [Set.uIcc_of_ge hx] at hy
        simp [image_eq_zero_of_notMem_tsupport fun hm ↦ (not_lt.mpr hy.2) (hw_supp hm).1]
      rw [integralSqCutoff_def, intervalIntegral.integral_congr hzero]; simp
  have hsupp_ξ : tsupport (integralSqCutoff w) ⊆ Set.Ioi 0 := by
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp (isClosed_tsupport w).isOpen_compl 0
      (fun hm ↦ (lt_irrefl 0) (hw_supp hm).1)
    have hw_zero_lt (y : ℝ) (hy : y < r) : w y = 0 := by
      rcases le_or_gt y 0 with hy0 | hy0
      · exact image_eq_zero_of_notMem_tsupport fun hm ↦ (not_lt.mpr hy0) (hw_supp hm).1
      · exact image_eq_zero_of_notMem_tsupport (hr_ball <| by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hy0]; exact hy)
    refine (closure_minimal (s := Function.support (integralSqCutoff w)) (t := Set.Ici r)
      (fun z hz ↦ ?_) isClosed_Ici).trans fun z hz ↦ hr_pos.trans_le hz
    by_contra hlt
    have hzero : ∀ y ∈ Set.uIcc 0 z, (w y) ^ 2 = 0 := fun y hy ↦ by
      simp [hw_zero_lt y (hy.2.trans_lt (max_lt hr_pos (not_le.mp hlt)))]
    exact hz (by rw [integralSqCutoff_def, intervalIntegral.integral_congr hzero]; simp)
  have hsqrt_eq : (fun x ↦ Real.sqrt (deriv (integralSqCutoff w) x)) = w := by
    ext x; rw [hd_eq, Real.sqrt_sq (hw_nonneg x)]
  have htsupp_d : tsupport (deriv (integralSqCutoff w)) = tsupport w := by
    rw [hd_eq]; unfold tsupport; congr 1; ext x; simp [Function.mem_support]
  refine ⟨hsmooth, hnn, hsupp_ξ, fun x ↦ by rw [hd_eq]; exact sq_nonneg _, ?_, ?_, ?_⟩
  · rw [hsqrt_eq]; exact hw_smooth
  · rw [hsqrt_eq]; exact hasCompactSupport_of_tsupport_subset_Ioo hw_supp
  · rw [htsupp_d]; exact hw_supp

/-- For any continuous `F` compactly supported inside `(0, δ)`, there exists `ξ ∈ IsAstloCutoff δ`
such that `F x ≤ deriv ξ x` for all `x`. -/
theorem exists_isAstloCutoff_deriv_ge {δ : ℝ} {F : ℝ → ℝ}
    (hF_cont : Continuous F) (hF_supp : tsupport F ⊆ Set.Ioo 0 δ) :
    ∃ ξ : ℝ → ℝ, IsAstloCutoff δ ξ ∧ ∀ x, F x ≤ deriv ξ x := by
  have hcpt : HasCompactSupport F := hasCompactSupport_of_tsupport_subset_Ioo hF_supp
  obtain ⟨θ, hθ_smooth, hθ_bounds, -, hθ_supp, hθ_one⟩ :=
    exists_smooth_one_on_compact_in_Ioo hcpt hF_supp
  obtain ⟨M, hM⟩ := exists_abs_le_of_hasCompactSupport hF_cont hcpt
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  let w : ℝ → ℝ := fun x ↦ Real.sqrt M * θ x
  have hw_smooth : ContDiff ℝ ∞ w := contDiff_const.mul hθ_smooth
  have hw_nn (x : ℝ) : 0 ≤ w x := mul_nonneg (Real.sqrt_nonneg M) (hθ_bounds x).1
  have hw_supp : tsupport w ⊆ Set.Ioo 0 δ :=
    Set.Subset.trans tsupport_mul_subset_right hθ_supp
  refine ⟨integralSqCutoff w, isAstloCutoff_integral_sq hw_smooth hw_nn hw_supp, fun x ↦ ?_⟩
  rw [deriv_integralSqCutoff hw_smooth.continuous]
  by_cases hx : x ∈ tsupport F
  · dsimp only [w]; rw [hθ_one x hx, mul_one, Real.sq_sqrt hM₀]; exact (le_abs_self _).trans (hM x)
  · rw [image_eq_zero_of_notMem_tsupport hx]; exact sq_nonneg _

/-- For any `ξ₁, ξ₂ ∈ IsAstloCutoff δ` and `c : ℝ`, there exists `ξ ∈ IsAstloCutoff δ` dominating
`ξ₁ + c ξ₂` both pointwise and in first derivative. -/
theorem exists_isAstloCutoff_ge_linear_comb {δ : ℝ} {ξ₁ ξ₂ : ℝ → ℝ}
    (hξ₁ : IsAstloCutoff δ ξ₁) (hξ₂ : IsAstloCutoff δ ξ₂) (c : ℝ) :
    ∃ ξ : ℝ → ℝ, IsAstloCutoff δ ξ ∧
      (∀ x, ξ₁ x + c * ξ₂ x ≤ ξ x) ∧ (∀ x, deriv ξ₁ x + c * deriv ξ₂ x ≤ deriv ξ x) := by
  let F : ℝ → ℝ := fun x ↦ deriv ξ₁ x + c * deriv ξ₂ x
  have hF_cont : Continuous F :=
    (hξ₁.contDiff.continuous_deriv (by simp)).add
      (continuous_const.mul (hξ₂.contDiff.continuous_deriv (by simp)))
  have hF_supp : tsupport F ⊆ Set.Ioo 0 δ :=
    Set.Subset.trans (tsupport_add (deriv ξ₁) (fun x ↦ c * deriv ξ₂ x))
      (Set.union_subset hξ₁.tsupport_deriv_subset
        (Set.Subset.trans tsupport_mul_subset_right hξ₂.tsupport_deriv_subset))
  obtain ⟨ξ, hξ, hd_ge⟩ := exists_isAstloCutoff_deriv_ge hF_cont hF_supp
  refine ⟨ξ, hξ, fun x ↦ ?_, hd_ge⟩
  rcases le_or_gt x 0 with hx | hx
  · rw [hξ₁.eq_zero_of_nonpos hx, hξ₂.eq_zero_of_nonpos hx, hξ.eq_zero_of_nonpos hx]; simp
  · let g : ℝ → ℝ := fun y ↦ ξ y - (ξ₁ y + c * ξ₂ y)
    have hg_diff : Differentiable ℝ g :=
      (hξ.contDiff.differentiable (by simp)).sub ((hξ₁.contDiff.differentiable (by simp)).add
        ((hξ₂.contDiff.differentiable (by simp)).const_mul c))
    have hg_mono : Monotone g := monotone_of_deriv_nonneg hg_diff fun y ↦ by
      have hd : HasDerivAt g (deriv ξ y - (deriv ξ₁ y + c * deriv ξ₂ y)) y :=
        ((hξ.contDiff.differentiable (by simp) y).hasDerivAt).sub
          (((hξ₁.contDiff.differentiable (by simp) y).hasDerivAt).add
            (((hξ₂.contDiff.differentiable (by simp) y).hasDerivAt).const_mul c))
      rw [hd.deriv]; exact sub_nonneg.mpr (hd_ge y)
    have hg0 : g 0 = 0 := by
      simp [g, hξ.eq_zero_of_nonpos le_rfl, hξ₁.eq_zero_of_nonpos le_rfl,
        hξ₂.eq_zero_of_nonpos le_rfl]
    have h0le : 0 ≤ g x := hg0 ▸ hg_mono hx.le
    dsimp [g] at h0le; linarith

/-- Explicit canonical smooth weight supported in `[δ / 4, 3 δ / 4]` and equal to `1` on
`[3 δ / 8, 5 δ / 8]`. -/
@[expose] def stdAstloWeight (δ : ℝ) : ℝ → ℝ :=
  smoothBoxBump (δ / 4) (3 * δ / 8) (5 * δ / 8) (3 * δ / 4)

/-- Explicit canonical inhabitant of `IsAstloCutoff δ` for every `δ > 0`. -/
@[expose] def stdAstloCutoff (δ : ℝ) : ℝ → ℝ := integralSqCutoff (stdAstloWeight δ)

theorem isAstloCutoff_stdAstloCutoff {δ : ℝ} (hδ : 0 < δ) :
    IsAstloCutoff δ (stdAstloCutoff δ) :=
  isAstloCutoff_integral_sq (contDiff_smoothBoxBump (δ / 4) (3 * δ / 8) (5 * δ / 8) (3 * δ / 4))
    (fun x ↦ (smoothBoxBump_bounds (δ / 4) (3 * δ / 8) (5 * δ / 8) (3 * δ / 4) x).1)
    ((tsupport_smoothBoxBump_subset (by linarith) (by linarith)).trans fun x hx ↦
      ⟨by linarith [hx.1], by linarith [hx.2]⟩)

/-- Strict positivity of `stdAstloCutoff δ δ` for `δ > 0`. -/
theorem stdAstloCutoff_pos_at_delta {δ : ℝ} (hδ : 0 < δ) : 0 < stdAstloCutoff δ δ := by
  have hw_cont : Continuous (stdAstloWeight δ) :=
    (contDiff_smoothBoxBump (δ / 4) (3 * δ / 8) (5 * δ / 8) (3 * δ / 4)).continuous
  have hle : ∫ y in (3 * δ / 8)..(5 * δ / 8), (stdAstloWeight δ y) ^ 2 ≤ stdAstloCutoff δ δ :=
    intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
      (Eventually.of_forall fun y ↦ sq_nonneg _) ((hw_cont.pow 2).intervalIntegrable 0 δ)
  have hcongr : ∫ y in (3 * δ / 8)..(5 * δ / 8), (stdAstloWeight δ y) ^ 2 =
      ∫ _ in (3 * δ / 8)..(5 * δ / 8), (1 : ℝ) :=
    intervalIntegral.integral_congr fun y hy ↦ by
      rw [Set.uIcc_of_le (by linarith)] at hy
      change (smoothBoxBump (δ / 4) (3 * δ / 8) (5 * δ / 8) (3 * δ / 4) y) ^ 2 = 1
      rw [smoothBoxBump_eq_one_on_Icc (by linarith) (by linarith) hy, one_pow]
  rw [hcongr, intervalIntegral.integral_const, smul_eq_mul] at hle; linarith

theorem stdAstloCutoff_ne_zero {δ : ℝ} (hδ : 0 < δ) : ∃ x, stdAstloCutoff δ x ≠ 0 :=
  ⟨δ, (stdAstloCutoff_pos_at_delta hδ).ne'⟩

end AstloCutoffs

/-! ### 4. Geometric Spectral Comparison Estimates -/

section GeometricComparison

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma spectralUpperProj_eq_integral_indicator (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ)
    (a : ℝ) :
    spectralUpperProj φ hφ a =
      (φ.spectralPVM hφ).integral
        (boundedRealSymbol ((Set.Ioi a).indicator fun _ ↦ (1 : ℝ))
          (measurable_const.indicator measurableSet_Ioi)
          ⟨1, fun r ↦ by by_cases hr : r ∈ Set.Ioi a <;> simp [hr]⟩) := by
  rw [spectralUpperProj_def, ← (φ.spectralPVM hφ).integral_indicator measurableSet_Ioi]
  congr 1; ext r; by_cases hr : r ∈ Set.Ioi a <;> simp [hr]

/-- Initial-time indicator domination: if `s > 0`, `support η ⊆ (0, ∞)`, `0 ≤ M`, and `η ≤ M`,
then `scaledOp φ hφ s 0 η ≤ M • spectralUpperProj φ hφ 0`. -/
theorem scaledOp_zero_le_smul_spectralUpperProj (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ)
    {s : ℝ} (hs : 0 < s) {η : ℝ → ℝ} (hm : Measurable η) (hb : ∃ M₀, ∀ x, |η x| ≤ M₀)
    (hsupp : Function.support η ⊆ Set.Ioi 0) {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ x, η x ≤ M) :
    scaledOp φ hφ s 0 η hm hb ≤ (M : ℂ) • spectralUpperProj φ hφ 0 := by
  rw [scaledOp_def, spectralUpperProj_eq_integral_indicator,
    ← map_smul (φ.spectralPVM hφ).integral (M : ℂ) _]
  have hrhs : (M : ℂ) • boundedRealSymbol ((Set.Ioi (0 : ℝ)).indicator fun _ ↦ (1 : ℝ))
      (measurable_const.indicator measurableSet_Ioi)
      ⟨1, fun r ↦ by by_cases hr : r ∈ Set.Ioi (0 : ℝ) <;> simp [hr]⟩ =
      boundedRealSymbol (fun r ↦ M * (Set.Ioi (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) r)
        (measurable_const.mul (measurable_const.indicator measurableSet_Ioi))
        ⟨M, fun r ↦ by
          by_cases hr : r ∈ Set.Ioi (0 : ℝ) <;> simp [hr, abs_of_nonneg hM₀, hM₀]⟩ := by
    ext r; rw [BoundedBorelFunction.smul_apply]; simp
  rw [hrhs]; refine pvm_integral_le_of_pointwise (φ.spectralPVM hφ) _ _ _ _ fun r ↦ ?_
  rcases le_or_gt r 0 with hr | hr
  · have hrs : (r - 0) / s ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hs.le
    have h0 : η ((r - 0) / s) = 0 := by by_contra hne; exact (not_lt.mpr hrs) (hsupp hne)
    rw [h0, Set.indicator_of_notMem (not_lt.mpr hr), mul_zero]
  · simpa [show r ∈ Set.Ioi (0 : ℝ) from hr] using hM ((r - 0) / s)

theorem astlo_zero_le_smul_spectralUpperProj (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ)
    (c : ℝ) {s : ℝ} (hs : 0 < s) {η : ℝ → ℝ} (hm : Measurable η) (hb : ∃ M₀, ∀ x, |η x| ≤ M₀)
    (hsupp : Function.support η ⊆ Set.Ioi 0) {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ x, η x ≤ M) :
    astlo φ hφ c s 0 η hm hb ≤ (M : ℂ) • spectralUpperProj φ hφ 0 := by
  rw [astlo_zero_time]; exact scaledOp_zero_le_smul_spectralUpperProj φ hφ hs hm hb hsupp hM₀ hM

/-- Positive-cone indicator lower bound: when `s = δ⁻¹ * (f_t - c' * |t|)` with `δ > 0` and
`c' * |t| < f_t`, any nonnegative symbol `η` satisfying `M ≤ η x` for `x > δ` obeys
`M • spectralUpperProj φ hφ f_t ≤ astlo φ hφ c' s t η`. -/
theorem smul_spectralUpperProj_le_astlo (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ)
    {δ c' t f_t : ℝ} (hδ : 0 < δ) (hft : c' * |t| < f_t)
    {η : ℝ → ℝ} (hm : Measurable η) (hb : ∃ M₀, ∀ x, |η x| ≤ M₀)
    (hnn : ∀ x, 0 ≤ η x) {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ x > δ, M ≤ η x) :
    (M : ℂ) • spectralUpperProj φ hφ f_t ≤ astlo φ hφ c' (δ⁻¹ * (f_t - c' * |t|)) t η hm hb := by
  set s : ℝ := δ⁻¹ * (f_t - c' * |t|)
  have hs : 0 < s := mul_pos (inv_pos.mpr hδ) (sub_pos.mpr hft)
  rw [spectralUpperProj_eq_integral_indicator,
    ← map_smul (φ.spectralPVM hφ).integral (M : ℂ) _, astlo_def]
  have hlhs : (M : ℂ) • boundedRealSymbol ((Set.Ioi f_t).indicator fun _ ↦ (1 : ℝ))
      (measurable_const.indicator measurableSet_Ioi)
      ⟨1, fun r ↦ by by_cases hr : r ∈ Set.Ioi f_t <;> simp [hr]⟩ =
      boundedRealSymbol (fun r ↦ M * (Set.Ioi f_t).indicator (fun _ ↦ (1 : ℝ)) r)
        (measurable_const.mul (measurable_const.indicator measurableSet_Ioi))
        ⟨M, fun r ↦ by by_cases hr : r ∈ Set.Ioi f_t <;> simp [hr, abs_of_nonneg hM₀, hM₀]⟩ := by
    ext r; rw [BoundedBorelFunction.smul_apply]; simp
  rw [hlhs]; refine pvm_integral_le_of_pointwise (φ.spectralPVM hφ) _ _ _ _ fun r ↦ ?_
  by_cases hr : f_t < r
  · have hgt : δ < (r - c' * |t|) / s := by
      rw [lt_div_iff₀ hs]
      have hds : δ * s = f_t - c' * |t| := by
        dsimp [s]; rw [← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul]
      linarith
    simpa [show r ∈ Set.Ioi f_t from hr] using hM _ hgt
  · simpa [show r ∉ Set.Ioi f_t from hr] using hnn ((r - c' * |t|) / s)

/-- Geometric spectral localization comparison for nondecreasing `C¹` cutoffs `η`: for `δ > 0`,
`c' * |t| < f t`, and `s = δ⁻¹ * (f t - c' * |t|)`, normalizing by `M = sSup (Set.range η) > 0`
yields both `M⁻¹ • A_s(0, η) ≤ P_0` and `P_{f(t)} ≤ M⁻¹ • A_s(t, η)`. -/
theorem propGeo (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ)
    {δ c' : ℝ} (hδ : 0 < δ) {f : ℝ → ℝ} {t : ℝ} (hft : c' * |t| < f t)
    {η : ℝ → ℝ} (hη_c1 : ContDiff ℝ 1 η) (hη_nonneg : ∀ x, 0 ≤ η x)
    (hη_bdd : ∃ M₀, ∀ x, |η x| ≤ M₀) (hη_ne : ∃ x, η x ≠ 0)
    (hη_supp : tsupport η ⊆ Set.Ioi 0) (hη'_supp : tsupport (deriv η) ⊆ Set.Ioo 0 δ)
    (hη'_nonneg : ∀ x, 0 ≤ deriv η x) :
    let s := δ⁻¹ * (f t - c' * |t|)
    let M := sSup (Set.range η)
    ((M⁻¹ : ℝ) : ℂ) • scaledOp φ hφ s 0 η hη_c1.continuous.measurable hη_bdd ≤
        spectralUpperProj φ hφ 0 ∧
      spectralUpperProj φ hφ (f t) ≤
        ((M⁻¹ : ℝ) : ℂ) • astlo φ hφ c' s t η hη_c1.continuous.measurable hη_bdd := by
  intro s M
  have hs : 0 < s := mul_pos (inv_pos.mpr hδ) (sub_pos.mpr hft)
  have hη_diff : Differentiable ℝ η := hη_c1.differentiable one_ne_zero
  have hmono : Monotone η := monotone_of_deriv_nonneg hη_diff hη'_nonneg
  have hconst (x : ℝ) (hx : δ ≤ x) : η x = η δ :=
    eq_const_on_Ici_of_deriv_eq_zero hη_diff
      (fun y hy ↦ image_eq_zero_of_notMem_tsupport fun hm ↦ (not_lt.mpr hy) (hη'_supp hm).2) hx
  have hle_delta (x : ℝ) : η x ≤ η δ := by
    rcases le_total x δ with hx | hx; exacts [hmono hx, (hconst x hx).le]
  have hM_eq : M = η δ :=
    le_antisymm (csSup_le (Set.range_nonempty η) (by rintro _ ⟨x, rfl⟩; exact hle_delta x))
      (le_csSup ⟨η δ, by rintro _ ⟨x, rfl⟩; exact hle_delta x⟩ ⟨δ, rfl⟩)
  obtain ⟨x₀, hx₀⟩ := hη_ne
  have hM_pos : 0 < M := by
    rw [hM_eq]; exact (lt_of_le_of_ne (hη_nonneg x₀) (Ne.symm hx₀)).trans_le (hle_delta x₀)
  have h1 := smul_le_smul_of_nonneg_left
    (scaledOp_zero_le_smul_spectralUpperProj φ hφ hs hη_c1.continuous.measurable hη_bdd
      ((subset_tsupport η).trans hη_supp) hM_pos.le (fun x ↦ hM_eq ▸ hle_delta x))
    (inv_nonneg.mpr hM_pos.le)
  have h2 := smul_le_smul_of_nonneg_left
    (smul_spectralUpperProj_le_astlo φ hφ hδ hft hη_c1.continuous.measurable hη_bdd
      hη_nonneg hM_pos.le (fun x hx ↦ by rw [hM_eq, hconst x hx.le]))
    (inv_nonneg.mpr hM_pos.le)
  rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hM_pos.ne',
    Complex.ofReal_one, one_smul] at h1 h2
  exact ⟨h1, h2⟩

/-- Direct specialization of `propGeo` to any nonzero cutoff `χ ∈ IsAstloCutoff δ`. -/
theorem IsAstloCutoff.propGeo {δ : ℝ} {χ : ℝ → ℝ} (hχ : IsAstloCutoff δ χ)
    (hχ_ne : ∃ x, χ x ≠ 0) (φ : H →ₗ.[ℂ] H) (hφ : IsSelfAdjoint φ)
    {c' : ℝ} (hδ : 0 < δ) {f : ℝ → ℝ} {t : ℝ} (hft : c' * |t| < f t) :
    let s := δ⁻¹ * (f t - c' * |t|)
    let M := sSup (Set.range χ)
    ((M⁻¹ : ℝ) : ℂ) • scaledOp φ hφ s 0 χ hχ.measurable hχ.exists_abs_le ≤
        spectralUpperProj φ hφ 0 ∧
      spectralUpperProj φ hφ (f t) ≤
        ((M⁻¹ : ℝ) : ℂ) • astlo φ hφ c' s t χ hχ.measurable hχ.exists_abs_le :=
  Papers.arxiv_2409_10873.propGeo φ hφ hδ hft (hχ.contDiff.of_le (by simp))
    hχ.nonneg hχ.exists_abs_le hχ_ne hχ.tsupport_subset hχ.tsupport_deriv_subset hχ.deriv_nonneg

end GeometricComparison

end Papers.arxiv_2409_10873

end
