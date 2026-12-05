module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi-Qiao Xu, Bing-Zhao Li, "Linear canonical
   space-time transform and convolution theorems", arXiv:2405.10990 (v1),
   https://arxiv.org/abs/2405.10990. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_10990.NonVacuityWitnesses
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

/-!
# Gaussian Bridge Helpers for Two-Sided LCST Convolution Decompositions

This module provides signed-split continuous linear map wrappers, $C\ell_{3,1}$ product norm
bounds, unit-Gaussian integral evaluations, and Fubini/slice-SFT integrability bridges used by
`TwoSidedNonVacuityWitnesses` and `ErrataCounterexamples`.
-/

public section

namespace Papers.arxiv_2405_10990

open MeasureTheory Complex
open scoped RealInnerProductSpace FourierTransform MatrixGroups

/-! ### Private Algebraic, Continuity, and Norm Helpers on `STA` -/

private noncomputable instance instContinuousMulSTA : ContinuousMul STA := by
  let _ : NormedSpace ℝ STA := instInnerProductSpaceSTA.toNormedSpace
  have _ : FiniteDimensional ℝ STA := Module.finite_of_finrank_pos (by simp [finrank_sta])
  let m : STA →L[ℝ] STA →L[ℝ] STA := LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ (LinearMap.mul ℝ STA x).toContinuousLinearMap
      map_add' := fun x y ↦ by ext z; simp
      map_smul' := fun r x ↦ by ext z; simp }
  exact ⟨m.continuous₂⟩

private theorem exists_sta_mul_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : STA, ‖x * y‖ ≤ C * ‖x‖ * ‖y‖ := by
  let _ : NormedSpace ℝ STA := instInnerProductSpaceSTA.toNormedSpace
  have _ : FiniteDimensional ℝ STA := Module.finite_of_finrank_pos (by simp [finrank_sta])
  let m : STA →L[ℝ] STA →L[ℝ] STA := LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ (LinearMap.mul ℝ STA x).toContinuousLinearMap
      map_add' := fun x y ↦ by ext z; simp
      map_smul' := fun r x ↦ by ext z; simp }
  exact ⟨‖m‖, norm_nonneg m, fun x y ↦ m.le_opNorm₂ x y⟩

private noncomputable def staMulBound : ℝ := exists_sta_mul_bound.choose
private theorem staMulBound_nonneg : 0 ≤ staMulBound := exists_sta_mul_bound.choose_spec.1
private theorem sta_norm_mul_le (x y : STA) : ‖x * y‖ ≤ staMulBound * ‖x‖ * ‖y‖ :=
  exists_sta_mul_bound.choose_spec.2 x y

private noncomputable def mulLeftSTACLM (c : STA) : STA →L[ℝ] STA :=
  (LinearMap.mulLeft ℝ c).toContinuousLinearMap

private noncomputable def mulRightSTACLM (c : STA) : STA →L[ℝ] STA :=
  (LinearMap.mulRight ℝ c).toContinuousLinearMap

private theorem cont_expEt {α : Type*} [TopologicalSpace α] {θ : α → ℝ} (hθ : Continuous θ) :
    Continuous (fun a ↦ expEt (θ a)) :=
  continuous_expEt.comp hθ

private theorem cont_expI3 {α : Type*} [TopologicalSpace α] {θ : α → ℝ} (hθ : Continuous θ) :
    Continuous (fun a ↦ expI3 (θ a)) :=
  continuous_expI3.comp hθ

private theorem cont_gaussKern_smul {α₁ α₂ : ℂ} (v : STA) :
    Continuous (fun w : SpaceTime ↦ gaussKern α₁ α₂ w • v) := by
  simp_rw [complexSMul_apply]
  exact ((Complex.continuous_re.comp (continuous_gaussKern α₁ α₂)).smul continuous_const).add
    ((Complex.continuous_im.comp (continuous_gaussKern α₁ α₂)).smul continuous_const)

/-! ### Signed $\pm$-Split Operators and Unit-Gaussian Integrals -/

/-- Continuous $\mathbb{R}$-linear projection selecting `splitPlus` (`true`) or `splitMinus`
(`false`) on `STA`. -/
noncomputable def sgnSplitCLM (s : Bool) : STA →L[ℝ] STA :=
  if s then splitPlus.toContinuousLinearMap else splitMinus.toContinuousLinearMap

theorem sgnSplit_apply (s : Bool) (h : STA) :
    (if s then splitPlus else splitMinus) h = sgnSplitCLM s h := by
  cases s <;> rfl

theorem sgnSplit_smul (s : Bool) (r : ℝ) (h : STA) :
    (if s then splitPlus else splitMinus) (r • h) =
      r • (if s then splitPlus else splitMinus) h := by
  cases s <;> simp [map_smul]

theorem norm_sgnSplit_le (s : Bool) (h : STA) :
    ‖(if s then splitPlus else splitMinus) h‖ ≤ ‖h‖ := by
  cases s
  · exact norm_splitMinus_le h
  · exact norm_splitPlus_le h

theorem integral_gaussReal_one_one : ∫ y : SpaceTime, gaussReal 1 1 y = Real.pi ^ 2 := by
  have hs := sft_gaussReal_one (1 : STA) 0
  have hleft : sft (fun x : SpaceTime ↦ gaussReal 1 1 x • (1 : STA)) 0 =
      (∫ x : SpaceTime, gaussReal 1 1 x) • (1 : STA) := by
    rw [sft_apply]
    have hrew : (fun x : SpaceTime ↦
        expEt (-((0 : SpaceTime).1) * x.1) * (gaussReal 1 1 x • (1 : STA)) *
          expI3 (-⟪x.2, (0 : SpaceTime).2⟫)) = fun x ↦ gaussReal 1 1 x • (1 : STA) := by
      funext x; simp
    rw [hrew, integral_smul_const]
  have hright : (Real.pi ^ 2 * gaussReal (1 / 4) (1 / 4) 0) • (1 : STA) =
      (Real.pi ^ 2) • (1 : STA) := by
    simp [gaussReal_apply]
  rw [hleft, hright] at hs
  have htr := congrArg staTrace hs
  simpa only [map_smul, smul_eq_mul, staTrace_one, mul_one] using htr

theorem norm_signedSplit_u₁_mul_u₂ (s₁ s₂ s₃ : Bool) :
    ‖(if s₃ then splitPlus else splitMinus)
      ((if s₁ then splitPlus else splitMinus) ((2 : ℝ) • (1 : STA) + eₜ) *
        (if s₂ then splitPlus else splitMinus) ((2 : ℝ) • (1 : STA) + e₁))‖ ≤ 9 := by
  let u₁ : STA := (2 : ℝ) • (1 : STA) + eₜ
  let u₂ : STA := (2 : ℝ) • (1 : STA) + e₁
  let w : STA := (if s₂ then splitPlus else splitMinus) u₂
  have hw_le : ‖w‖ ≤ 3 := by
    calc ‖w‖ ≤ ‖u₂‖ := norm_sgnSplit_le s₂ u₂
      _ ≤ ‖(2 : ℝ) • (1 : STA)‖ + ‖e₁‖ := norm_add_le _ _
      _ = 3 := by rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_one_sta, norm_e₁_sta]; ring
  have hrev_et : principalReverse eₜ * eₜ = 1 := by simp
  have hrev_i3 : principalReverse i₃ * i₃ = 1 := by simp
  have hrev_ist : principalReverse iₛₜ * iₛₜ = 1 := by simp
  have hmul_et : ‖eₜ * w‖ = ‖w‖ := norm_unit_mul eₜ w hrev_et
  have hmul_i3 : ‖i₃ * w‖ = ‖w‖ := norm_unit_mul i₃ w hrev_i3
  have hmul_ist : ‖iₛₜ * w‖ = ‖w‖ := norm_unit_mul iₛₜ w hrev_ist
  have hmid : eₜ * u₁ * i₃ = (2 : ℝ) • iₛₜ - i₃ := by
    calc eₜ * ((2 : ℝ) • (1 : STA) + eₜ) * i₃
        = (2 : ℝ) • (eₜ * i₃) + (eₜ * eₜ) * i₃ := by
            simp only [add_mul, mul_add, mul_smul_comm, smul_mul_assoc, mul_one]
      _ = (2 : ℝ) • iₛₜ - i₃ := by rw [iₛₜ_def, eₜ_mul_eₜ]; noncomm_ring
  have hp : splitPlus u₁ = (1 : STA) + (1 / 2 : ℝ) • eₜ + iₛₜ - (1 / 2 : ℝ) • i₃ := by
    rw [splitPlus_apply, hmid]
    dsimp only [u₁]
    module
  have hm : splitMinus u₁ = (1 : STA) + (1 / 2 : ℝ) • eₜ - iₛₜ + (1 / 2 : ℝ) • i₃ := by
    rw [splitMinus_apply, hmid]
    dsimp only [u₁]
    module
  have ha_mul : ‖(if s₁ then splitPlus else splitMinus) u₁ * w‖ ≤ 3 * ‖w‖ := by
    cases s₁
    · simp only [Bool.false_eq_true, ite_false, hm, add_mul, sub_mul, one_mul, smul_mul_assoc]
      calc ‖w + (1 / 2 : ℝ) • (eₜ * w) - iₛₜ * w + (1 / 2 : ℝ) • (i₃ * w)‖
          ≤ ‖w + (1 / 2 : ℝ) • (eₜ * w) - iₛₜ * w‖ + ‖(1 / 2 : ℝ) • (i₃ * w)‖ := norm_add_le _ _
        _ ≤ (‖w + (1 / 2 : ℝ) • (eₜ * w)‖ + ‖iₛₜ * w‖) + ‖(1 / 2 : ℝ) • (i₃ * w)‖ := by
            gcongr; exact norm_sub_le _ _
        _ ≤ ((‖w‖ + ‖(1 / 2 : ℝ) • (eₜ * w)‖) + ‖iₛₜ * w‖) + ‖(1 / 2 : ℝ) • (i₃ * w)‖ := by
            gcongr; exact norm_add_le _ _
        _ = 3 * ‖w‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num), hmul_et, hmul_ist, hmul_i3]
            ring
    · simp only [ite_true, hp, add_mul, sub_mul, one_mul, smul_mul_assoc]
      calc ‖w + (1 / 2 : ℝ) • (eₜ * w) + iₛₜ * w - (1 / 2 : ℝ) • (i₃ * w)‖
          ≤ ‖w + (1 / 2 : ℝ) • (eₜ * w) + iₛₜ * w‖ + ‖(1 / 2 : ℝ) • (i₃ * w)‖ := norm_sub_le _ _
        _ ≤ (‖w + (1 / 2 : ℝ) • (eₜ * w)‖ + ‖iₛₜ * w‖) + ‖(1 / 2 : ℝ) • (i₃ * w)‖ := by
            gcongr; exact norm_add_le _ _
        _ ≤ ((‖w‖ + ‖(1 / 2 : ℝ) • (eₜ * w)‖) + ‖iₛₜ * w‖) + ‖(1 / 2 : ℝ) • (i₃ * w)‖ := by
            gcongr; exact norm_add_le _ _
        _ = 3 * ‖w‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num), hmul_et, hmul_ist, hmul_i3]
            ring
  calc ‖(if s₃ then splitPlus else splitMinus)
          ((if s₁ then splitPlus else splitMinus) u₁ * w)‖
      ≤ ‖(if s₁ then splitPlus else splitMinus) u₁ * w‖ := norm_sgnSplit_le s₃ _
    _ ≤ 3 * ‖w‖ := ha_mul
    _ ≤ 3 * 3 := by gcongr
    _ = 9 := by norm_num

/-! ### Fubini, Slice-SFT, and Convolution Integrability on Unit Gaussians -/

private theorem twoSided_hwy_ker_int {M₁ M₂ : SL(2, ℝ)}
    (hb₁ : M₁ 0 1 ≠ 0) (hb₂ : M₂ 0 1 ≠ 0) (v₂ : STA) (w : SpaceTime) :
    Integrable (fun z : SpaceTime ↦
      leftKernel M₁ w.1 z.1 * (gaussReal 1 1 z • v₂) * rightKernel M₂ z.2 w.2) := by
  let cK1 : ℝ := 1 / Real.sqrt (2 * Real.pi * |M₁ 0 1|)
  let cK2 : ℝ := lcstScale (M₂ 0 1)
  refine ((integrable_gaussReal one_pos one_pos).const_mul (cK1 * cK2 * ‖v₂‖)).mono' ?_
    (.of_forall fun z ↦ ?_)
  · have hk1 : Continuous (fun z : SpaceTime ↦ leftKernel M₁ w.1 z.1) := by
      have heq : (fun z : SpaceTime ↦ leftKernel M₁ w.1 z.1) = fun z ↦
          cK1 • expEt ((M₁ 0 0 * z.1 ^ 2 + M₁ 1 1 * w.1 ^ 2 - 2 * z.1 * w.1) /
            (2 * M₁ 0 1)) :=
        funext fun z ↦ leftKernel_apply _ _ _
      have hθ1 : Continuous (fun z : SpaceTime ↦
          (M₁ 0 0 * z.1 ^ 2 + M₁ 1 1 * w.1 ^ 2 - 2 * z.1 * w.1) / (2 * M₁ 0 1)) := by
        fun_prop
      rw [heq]
      exact (continuous_const : Continuous fun _ : SpaceTime ↦ cK1).smul (cont_expEt hθ1)
    have hk2 : Continuous (fun z : SpaceTime ↦ rightKernel M₂ z.2 w.2) := by
      have heq : (fun z : SpaceTime ↦ rightKernel M₂ z.2 w.2) = fun z ↦
          cK2 • expI3 (M₂ 0 0 / (2 * M₂ 0 1) * ‖z.2‖ ^ 2 +
            M₂ 1 1 / (2 * M₂ 0 1) * ‖w.2‖ ^ 2 - ⟪z.2, w.2⟫ / M₂ 0 1) :=
        funext fun z ↦ by rw [rightKernel_apply, lcstKernel_apply]
      have hθ2 : Continuous (fun z : SpaceTime ↦
          M₂ 0 0 / (2 * M₂ 0 1) * ‖z.2‖ ^ 2 +
            M₂ 1 1 / (2 * M₂ 0 1) * ‖w.2‖ ^ 2 - ⟪z.2, w.2⟫ / M₂ 0 1) := by
        fun_prop
      rw [heq]
      exact (continuous_const : Continuous fun _ : SpaceTime ↦ cK2).smul (cont_expI3 hθ2)
    have hv2 : Continuous (fun z : SpaceTime ↦ gaussReal 1 1 z • v₂) :=
      (continuous_gaussReal 1 1).smul continuous_const
    exact (hk1.aestronglyMeasurable.mul hv2.aestronglyMeasurable).mul hk2.aestronglyMeasurable
  · have hc_nn : 0 ≤ cK1 * cK2 := mul_nonneg (by positivity) (lcstScale_pos hb₂).le
    have hg_nn : 0 ≤ gaussReal 1 1 z := by rw [gaussReal_apply]; exact (Real.exp_pos _).le
    have hrew : leftKernel M₁ w.1 z.1 * (gaussReal 1 1 z • v₂) * rightKernel M₂ z.2 w.2 =
        (cK1 * cK2 * gaussReal 1 1 z) •
          (expEt ((M₁ 0 0 * z.1 ^ 2 + M₁ 1 1 * w.1 ^ 2 - 2 * z.1 * w.1) / (2 * M₁ 0 1)) * v₂ *
            expI3 (M₂ 0 0 / (2 * M₂ 0 1) * ‖z.2‖ ^ 2 +
              M₂ 1 1 / (2 * M₂ 0 1) * ‖w.2‖ ^ 2 - ⟪z.2, w.2⟫ / M₂ 0 1)) := by
      rw [leftKernel_apply, rightKernel_apply, lcstKernel_apply]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
      congr 1; ring
    rw [hrew, norm_smul, Real.norm_of_nonneg (mul_nonneg hc_nn hg_nn), norm_expEt_mul_mul_expI3]
    exact le_of_eq (by ring)

private theorem twoSided_hwy_slice_eval {M₁ M₂ : SL(2, ℝ)}
    (hb₁ : M₁ 0 1 ≠ 0) (hb₂ : M₂ 0 1 ≠ 0) (u₁ u₂ : STA) (x : SpaceTime)
    (s₁ s₂ s₃ : Bool) (p : SpaceTime × SpaceTime) :
    let f : SpaceTime → STA := fun y ↦ gaussReal 1 1 y • u₁
    let g : SpaceTime → STA := fun z ↦ gaussReal 1 1 z • u₂
    let v₁ : STA := (if s₁ then splitPlus else splitMinus) u₁
    let v₂ : STA := (if s₂ then splitPlus else splitMinus) u₂
    let L : STA := lambdaEt M₁ M₂ p.1 * leftKernelNeg M₁ p.1.1 x.1 * leftKernel M₁ p.1.1 p.2.1 *
      v₁ * rightKernel M₂ p.2.2 p.1.2
    let R : STA := rightKernelNeg M₂ x.2 p.1.2
    let T : SpaceTime → STA := twoSidedLcst M₁ M₂ (fun z ↦ gaussReal 1 1 z • v₂)
    (∫ z : SpaceTime, (if s₃ then splitPlus else splitMinus)
      (lambdaEt M₁ M₂ p.1 * leftKernelNeg M₁ p.1.1 x.1 *
        leftKernel M₁ p.1.1 p.2.1 * (if s₁ then splitPlus else splitMinus) (f p.2) *
        rightKernel M₂ p.2.2 p.1.2 * leftKernel M₁ p.1.1 z.1 *
        (if s₂ then splitPlus else splitMinus) (g z) * rightKernel M₂ z.2 p.1.2 *
        rightKernelNeg M₂ x.2 p.1.2)) =
      gaussReal 1 1 p.2 • sgnSplitCLM s₃ (L * T p.1 * R) := by
  intro f g v₁ v₂ L R T
  have hrew_z : (fun z : SpaceTime ↦ (if s₃ then splitPlus else splitMinus)
        (lambdaEt M₁ M₂ p.1 * leftKernelNeg M₁ p.1.1 x.1 *
          leftKernel M₁ p.1.1 p.2.1 * (if s₁ then splitPlus else splitMinus) (f p.2) *
          rightKernel M₂ p.2.2 p.1.2 * leftKernel M₁ p.1.1 z.1 *
          (if s₂ then splitPlus else splitMinus) (g z) * rightKernel M₂ z.2 p.1.2 *
          rightKernelNeg M₂ x.2 p.1.2)) =
      fun z : SpaceTime ↦ gaussReal 1 1 p.2 • sgnSplitCLM s₃
        (mulRightSTACLM R (mulLeftSTACLM L
          (leftKernel M₁ p.1.1 z.1 * (gaussReal 1 1 z • v₂) * rightKernel M₂ z.2 p.1.2))) := by
    funext z
    dsimp only [f, g, L, R, v₁, v₂, mulLeftSTACLM, mulRightSTACLM,
      LinearMap.coe_toContinuousLinearMap', LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
    rw [sgnSplit_smul s₁, sgnSplit_smul s₂, sgnSplit_apply]
    let a : ℝ := gaussReal 1 1 p.2
    let w₂ : STA := gaussReal 1 1 z • (if s₂ then splitPlus else splitMinus) u₂
    change (sgnSplitCLM s₃)
        (lambdaEt M₁ M₂ p.1 * leftKernelNeg M₁ p.1.1 x.1 * leftKernel M₁ p.1.1 p.2.1 *
          (a • (if s₁ then splitPlus else splitMinus) u₁) * rightKernel M₂ p.2.2 p.1.2 *
          leftKernel M₁ p.1.1 z.1 * w₂ * rightKernel M₂ z.2 p.1.2 * rightKernelNeg M₂ x.2 p.1.2) =
      a • (sgnSplitCLM s₃)
        ((lambdaEt M₁ M₂ p.1 * leftKernelNeg M₁ p.1.1 x.1 * leftKernel M₁ p.1.1 p.2.1 *
          (if s₁ then splitPlus else splitMinus) u₁ * rightKernel M₂ p.2.2 p.1.2) *
          (leftKernel M₁ p.1.1 z.1 * w₂ * rightKernel M₂ z.2 p.1.2) *
          rightKernelNeg M₂ x.2 p.1.2)
    have hg_alg :
        lambdaEt M₁ M₂ p.1 * leftKernelNeg M₁ p.1.1 x.1 * leftKernel M₁ p.1.1 p.2.1 *
          (a • (if s₁ then splitPlus else splitMinus) u₁) * rightKernel M₂ p.2.2 p.1.2 *
          leftKernel M₁ p.1.1 z.1 * w₂ * rightKernel M₂ z.2 p.1.2 * rightKernelNeg M₂ x.2 p.1.2 =
        a • ((lambdaEt M₁ M₂ p.1 * leftKernelNeg M₁ p.1.1 x.1 * leftKernel M₁ p.1.1 p.2.1 *
          (if s₁ then splitPlus else splitMinus) u₁ * rightKernel M₂ p.2.2 p.1.2) *
          (leftKernel M₁ p.1.1 z.1 * w₂ * rightKernel M₂ z.2 p.1.2) *
          rightKernelNeg M₂ x.2 p.1.2) := by
      simp only [smul_mul_assoc, mul_smul_comm]
      congr 1
      noncomm_ring
    rw [hg_alg, map_smul]
  have hint_kern : Integrable (fun z : SpaceTime ↦
      leftKernel M₁ p.1.1 z.1 * (gaussReal 1 1 z • v₂) * rightKernel M₂ z.2 p.1.2) :=
    twoSided_hwy_ker_int hb₁ hb₂ v₂ p.1
  have hint_left : Integrable (fun z : SpaceTime ↦ mulLeftSTACLM L
      (leftKernel M₁ p.1.1 z.1 * (gaussReal 1 1 z • v₂) * rightKernel M₂ z.2 p.1.2)) :=
    (mulLeftSTACLM L).integrable_comp hint_kern
  have hint_right : Integrable (fun z : SpaceTime ↦ mulRightSTACLM R (mulLeftSTACLM L
      (leftKernel M₁ p.1.1 z.1 * (gaussReal 1 1 z • v₂) * rightKernel M₂ z.2 p.1.2))) :=
    (mulRightSTACLM R).integrable_comp hint_left
  rw [hrew_z, integral_smul, (sgnSplitCLM s₃).integral_comp_comm hint_right,
    (mulRightSTACLM R).integral_comp_comm hint_left,
    (mulLeftSTACLM L).integral_comp_comm hint_kern]
  dsimp only [mulLeftSTACLM, mulRightSTACLM, LinearMap.coe_toContinuousLinearMap',
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply, T]
  rw [twoSidedLcst_apply]

theorem twoSided_hwy_int_of_gauss {M₁ M₂ : SL(2, ℝ)}
    (hb₁ : M₁ 0 1 ≠ 0) (hb₂ : M₂ 0 1 ≠ 0) (u₁ u₂ : STA) (x : SpaceTime) :
    let f : SpaceTime → STA := fun y ↦ gaussReal 1 1 y • u₁
    let g : SpaceTime → STA := fun z ↦ gaussReal 1 1 z • u₂
    ∀ s₁ s₂ s₃ : Bool, Integrable (fun p : SpaceTime × SpaceTime ↦
      ∫ z : SpaceTime, (if s₃ then splitPlus else splitMinus)
        (lambdaEt M₁ M₂ p.1 * leftKernelNeg M₁ p.1.1 x.1 *
          leftKernel M₁ p.1.1 p.2.1 * (if s₁ then splitPlus else splitMinus) (f p.2) *
          rightKernel M₂ p.2.2 p.1.2 * leftKernel M₁ p.1.1 z.1 *
          (if s₂ then splitPlus else splitMinus) (g z) * rightKernel M₂ z.2 p.1.2 *
          rightKernelNeg M₂ x.2 p.1.2)) (volume.prod volume) := by
  intro f g s₁ s₂ s₃
  let v₁ : STA := (if s₁ then splitPlus else splitMinus) u₁
  let v₂ : STA := (if s₂ then splitPlus else splitMinus) u₂
  let T : SpaceTime → STA := twoSidedLcst M₁ M₂ (fun z ↦ gaussReal 1 1 z • v₂)
  have hT_int : Integrable T := integrable_twoSidedLcst_gaussReal_one hb₁ hb₂ v₂
  let cLam : ℝ := (2 * Real.pi) ^ (2 : ℕ) * Real.sqrt |M₁ 0 1| * |M₂ 0 1| ^ (7 / 2 : ℝ)
  let cK1 : ℝ := 1 / Real.sqrt (2 * Real.pi * |M₁ 0 1|)
  let cK2 : ℝ := lcstScale (M₂ 0 1)
  have hT_cont : Continuous T := by
    let β₁ : ℂ := (1 : ℂ) - Complex.I * ((M₁ 0 0 / (2 * M₁ 0 1) : ℝ) : ℂ)
    let β₂p : ℂ := (1 : ℂ) + Complex.I * ((M₂ 0 0 / (2 * M₂ 0 1) : ℝ) : ℂ)
    let β₂m : ℂ := (1 : ℂ) - Complex.I * ((M₂ 0 0 / (2 * M₂ 0 1) : ℝ) : ℂ)
    have hTeq : T = fun w : SpaceTime ↦
        (cK1 * cK2) • (expEt (M₁ 1 1 * w.1 ^ 2 / (2 * M₁ 0 1)) *
          (gaussKern ((1 / (4 * β₁)) / (M₁ 0 1 : ℂ) ^ 2)
              ((1 / (4 * β₂p)) / (M₂ 0 1 : ℂ) ^ 2) w •
              (gaussSftCoeff β₁ β₂p • splitPlus v₂) +
            gaussKern ((1 / (4 * β₁)) / (M₁ 0 1 : ℂ) ^ 2)
              ((1 / (4 * β₂m)) / (M₂ 0 1 : ℂ) ^ 2) w •
              (gaussSftCoeff β₁ β₂m • splitMinus v₂)) *
          expI3 (M₂ 1 1 / (2 * M₂ 0 1) * ‖w.2‖ ^ 2)) :=
      funext (twoSidedLcst_gaussReal_one hb₁ hb₂ v₂)
    rw [hTeq]
    have hθ1 : Continuous (fun w : SpaceTime ↦ M₁ 1 1 * w.1 ^ 2 / (2 * M₁ 0 1)) := by fun_prop
    have hθ2 : Continuous (fun w : SpaceTime ↦ M₂ 1 1 / (2 * M₂ 0 1) * ‖w.2‖ ^ 2) := by fun_prop
    have hc1 : Continuous (fun w : SpaceTime ↦ expEt (M₁ 1 1 * w.1 ^ 2 / (2 * M₁ 0 1))) :=
      cont_expEt hθ1
    have hc2 : Continuous (fun w : SpaceTime ↦ expI3 (M₂ 1 1 / (2 * M₂ 0 1) * ‖w.2‖ ^ 2)) :=
      cont_expI3 hθ2
    have hgp : Continuous (fun w : SpaceTime ↦
        gaussKern ((1 / (4 * β₁)) / (M₁ 0 1 : ℂ) ^ 2)
          ((1 / (4 * β₂p)) / (M₂ 0 1 : ℂ) ^ 2) w •
          (gaussSftCoeff β₁ β₂p • splitPlus v₂)) :=
      cont_gaussKern_smul _
    have hgm : Continuous (fun w : SpaceTime ↦
        gaussKern ((1 / (4 * β₁)) / (M₁ 0 1 : ℂ) ^ 2)
          ((1 / (4 * β₂m)) / (M₂ 0 1 : ℂ) ^ 2) w •
          (gaussSftCoeff β₁ β₂m • splitMinus v₂)) :=
      cont_gaussKern_smul _
    exact (continuous_const : Continuous fun _ : SpaceTime ↦ cK1 * cK2).smul
      ((hc1.mul (hgp.add hgm)).mul hc2)
  let L : SpaceTime × SpaceTime → STA := fun p ↦
    lambdaEt M₁ M₂ p.1 * leftKernelNeg M₁ p.1.1 x.1 * leftKernel M₁ p.1.1 p.2.1 * v₁ *
      rightKernel M₂ p.2.2 p.1.2
  let R : SpaceTime × SpaceTime → STA := fun p ↦ rightKernelNeg M₂ x.2 p.1.2
  have hfn_eq : (fun p : SpaceTime × SpaceTime ↦
        ∫ z : SpaceTime, (if s₃ then splitPlus else splitMinus)
          (lambdaEt M₁ M₂ p.1 * leftKernelNeg M₁ p.1.1 x.1 *
            leftKernel M₁ p.1.1 p.2.1 * (if s₁ then splitPlus else splitMinus) (f p.2) *
            rightKernel M₂ p.2.2 p.1.2 * leftKernel M₁ p.1.1 z.1 *
            (if s₂ then splitPlus else splitMinus) (g z) * rightKernel M₂ z.2 p.1.2 *
            rightKernelNeg M₂ x.2 p.1.2)) =
      fun p : SpaceTime × SpaceTime ↦ gaussReal 1 1 p.2 • sgnSplitCLM s₃ (L p * T p.1 * R p) :=
    funext fun p ↦ twoSided_hwy_slice_eval hb₁ hb₂ u₁ u₂ x s₁ s₂ s₃ p
  rw [hfn_eq]
  refine (((hT_int.norm.const_mul
      (cLam * cK1 ^ 2 * cK2 ^ 2 * staMulBound * ‖v₁‖)).mul_prod
    (integrable_gaussReal one_pos one_pos))).mono' ?_ (.of_forall fun p ↦ ?_)
  · have hL_cont : Continuous L := by
      have hlam : Continuous (fun p : SpaceTime × SpaceTime ↦ lambdaEt M₁ M₂ p.1) := by
        have heq : (fun p : SpaceTime × SpaceTime ↦ lambdaEt M₁ M₂ p.1) = fun p ↦
            cLam • expEt (M₁ 1 1 * p.1.1 ^ 2 / (2 * M₁ 0 1) +
              M₂ 1 1 * ‖p.1.2‖ ^ 2 / (2 * M₂ 0 1)) :=
          funext fun p ↦ lambdaEt_apply _ _ _
        have hθ : Continuous (fun p : SpaceTime × SpaceTime ↦
            M₁ 1 1 * p.1.1 ^ 2 / (2 * M₁ 0 1) + M₂ 1 1 * ‖p.1.2‖ ^ 2 / (2 * M₂ 0 1)) := by
          fun_prop
        rw [heq]
        exact (continuous_const : Continuous fun _ : SpaceTime × SpaceTime ↦ cLam).smul
          (cont_expEt hθ)
      have hk_neg : Continuous (fun p : SpaceTime × SpaceTime ↦ leftKernelNeg M₁ p.1.1 x.1) := by
        have heq : (fun p : SpaceTime × SpaceTime ↦ leftKernelNeg M₁ p.1.1 x.1) = fun p ↦
            cK1 • expEt (-((M₁ 0 0 * x.1 ^ 2 + M₁ 1 1 * p.1.1 ^ 2 - 2 * x.1 * p.1.1) /
              (2 * M₁ 0 1))) :=
          funext fun p ↦ leftKernelNeg_apply _ _ _
        have hθ : Continuous (fun p : SpaceTime × SpaceTime ↦
            -((M₁ 0 0 * x.1 ^ 2 + M₁ 1 1 * p.1.1 ^ 2 - 2 * x.1 * p.1.1) / (2 * M₁ 0 1))) := by
          fun_prop
        rw [heq]
        exact (continuous_const : Continuous fun _ : SpaceTime × SpaceTime ↦ cK1).smul
          (cont_expEt hθ)
      have hk1 : Continuous (fun p : SpaceTime × SpaceTime ↦ leftKernel M₁ p.1.1 p.2.1) := by
        have heq : (fun p : SpaceTime × SpaceTime ↦ leftKernel M₁ p.1.1 p.2.1) = fun p ↦
            cK1 • expEt ((M₁ 0 0 * p.2.1 ^ 2 + M₁ 1 1 * p.1.1 ^ 2 - 2 * p.2.1 * p.1.1) /
              (2 * M₁ 0 1)) :=
          funext fun p ↦ leftKernel_apply _ _ _
        have hθ : Continuous (fun p : SpaceTime × SpaceTime ↦
            (M₁ 0 0 * p.2.1 ^ 2 + M₁ 1 1 * p.1.1 ^ 2 - 2 * p.2.1 * p.1.1) / (2 * M₁ 0 1)) := by
          fun_prop
        rw [heq]
        exact (continuous_const : Continuous fun _ : SpaceTime × SpaceTime ↦ cK1).smul
          (cont_expEt hθ)
      have hk2 : Continuous (fun p : SpaceTime × SpaceTime ↦ rightKernel M₂ p.2.2 p.1.2) := by
        have heq : (fun p : SpaceTime × SpaceTime ↦ rightKernel M₂ p.2.2 p.1.2) = fun p ↦
            cK2 • expI3 (M₂ 0 0 / (2 * M₂ 0 1) * ‖p.2.2‖ ^ 2 +
              M₂ 1 1 / (2 * M₂ 0 1) * ‖p.1.2‖ ^ 2 - ⟪p.2.2, p.1.2⟫ / M₂ 0 1) :=
          funext fun p ↦ by rw [rightKernel_apply, lcstKernel_apply]
        have hθ : Continuous (fun p : SpaceTime × SpaceTime ↦
            M₂ 0 0 / (2 * M₂ 0 1) * ‖p.2.2‖ ^ 2 +
              M₂ 1 1 / (2 * M₂ 0 1) * ‖p.1.2‖ ^ 2 - ⟪p.2.2, p.1.2⟫ / M₂ 0 1) := by
          fun_prop
        rw [heq]
        exact (continuous_const : Continuous fun _ : SpaceTime × SpaceTime ↦ cK2).smul
          (cont_expI3 hθ)
      exact (((hlam.mul hk_neg).mul hk1).mul continuous_const).mul hk2
    have hR_cont : Continuous R := by
      have heq : R = fun p : SpaceTime × SpaceTime ↦
          cK2 • expI3 (-(M₂ 0 0 / (2 * M₂ 0 1) * ‖x.2‖ ^ 2 +
            M₂ 1 1 / (2 * M₂ 0 1) * ‖p.1.2‖ ^ 2 - ⟪x.2, p.1.2⟫ / M₂ 0 1)) :=
        funext fun p ↦ by rw [show R p = rightKernelNeg M₂ x.2 p.1.2 from rfl,
          rightKernelNeg_apply, lcstKernelNeg_apply]
      have hθ : Continuous (fun p : SpaceTime × SpaceTime ↦
          -(M₂ 0 0 / (2 * M₂ 0 1) * ‖x.2‖ ^ 2 +
            M₂ 1 1 / (2 * M₂ 0 1) * ‖p.1.2‖ ^ 2 - ⟪x.2, p.1.2⟫ / M₂ 0 1)) := by
        fun_prop
      rw [heq]
      exact (continuous_const : Continuous fun _ : SpaceTime × SpaceTime ↦ cK2).smul
        (cont_expI3 hθ)
    have hcont : Continuous (fun p : SpaceTime × SpaceTime ↦
        gaussReal 1 1 p.2 • sgnSplitCLM s₃ (L p * T p.1 * R p)) :=
      ((continuous_gaussReal 1 1).comp continuous_snd).smul
        ((sgnSplitCLM s₃).continuous.comp
          ((hL_cont.mul (hT_cont.comp continuous_fst)).mul hR_cont))
    exact hcont.aestronglyMeasurable
  · have hg_nn : 0 ≤ gaussReal 1 1 p.2 := by rw [gaussReal_apply]; exact (Real.exp_pos _).le
    have hnorm_mid : ‖L p * T p.1 * R p‖ ≤
        (cLam * cK1 ^ 2 * cK2 ^ 2 * staMulBound * ‖v₁‖) * ‖T p.1‖ := by
      let θ₁ := M₁ 1 1 * p.1.1 ^ 2 / (2 * M₁ 0 1) + M₂ 1 1 * ‖p.1.2‖ ^ 2 / (2 * M₂ 0 1)
      let θ₂ := -((M₁ 0 0 * x.1 ^ 2 + M₁ 1 1 * p.1.1 ^ 2 - 2 * x.1 * p.1.1) / (2 * M₁ 0 1))
      let θ₃ := (M₁ 0 0 * p.2.1 ^ 2 + M₁ 1 1 * p.1.1 ^ 2 - 2 * p.2.1 * p.1.1) / (2 * M₁ 0 1)
      let ψ₁ := M₂ 0 0 / (2 * M₂ 0 1) * ‖p.2.2‖ ^ 2 +
        M₂ 1 1 / (2 * M₂ 0 1) * ‖p.1.2‖ ^ 2 - ⟪p.2.2, p.1.2⟫ / M₂ 0 1
      let ψ₂ := -(M₂ 0 0 / (2 * M₂ 0 1) * ‖x.2‖ ^ 2 +
        M₂ 1 1 / (2 * M₂ 0 1) * ‖p.1.2‖ ^ 2 - ⟪x.2, p.1.2⟫ / M₂ 0 1)
      have heq_alg : L p * T p.1 * R p =
          (cLam * cK1 ^ 2 * cK2 ^ 2) •
            (((expEt (θ₁ + θ₂ + θ₃) * v₁ * expI3 ψ₁) * T p.1) * expI3 ψ₂) := by
        dsimp only [L, R]
        rw [lambdaEt_apply, leftKernelNeg_apply, leftKernel_apply, rightKernel_apply,
          rightKernelNeg_apply, lcstKernel_apply, lcstKernelNeg_apply]
        simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
        congr 1
        · dsimp only [cLam, cK1, cK2]; ring
        · rw [← expEt_add, ← expEt_add]
      have hscal_nn : 0 ≤ cLam * cK1 ^ 2 * cK2 ^ 2 :=
        mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (sq_nonneg _)
      rw [heq_alg, norm_smul, Real.norm_of_nonneg hscal_nn, norm_mul_expI3]
      calc (cLam * cK1 ^ 2 * cK2 ^ 2) * ‖(expEt (θ₁ + θ₂ + θ₃) * v₁ * expI3 ψ₁) * T p.1‖
          ≤ (cLam * cK1 ^ 2 * cK2 ^ 2) *
              (staMulBound * ‖expEt (θ₁ + θ₂ + θ₃) * v₁ * expI3 ψ₁‖ * ‖T p.1‖) :=
            mul_le_mul_of_nonneg_left (sta_norm_mul_le _ _) hscal_nn
        _ = (cLam * cK1 ^ 2 * cK2 ^ 2 * staMulBound * ‖v₁‖) * ‖T p.1‖ := by
            rw [norm_expEt_mul_mul_expI3]; ring
    calc ‖gaussReal 1 1 p.2 • sgnSplitCLM s₃ (L p * T p.1 * R p)‖
        = gaussReal 1 1 p.2 * ‖(if s₃ then splitPlus else splitMinus) (L p * T p.1 * R p)‖ := by
          rw [norm_smul, Real.norm_of_nonneg hg_nn, ← sgnSplit_apply]
      _ ≤ gaussReal 1 1 p.2 * ‖L p * T p.1 * R p‖ :=
          mul_le_mul_of_nonneg_left (norm_sgnSplit_le s₃ _) hg_nn
      _ ≤ gaussReal 1 1 p.2 * ((cLam * cK1 ^ 2 * cK2 ^ 2 * staMulBound * ‖v₁‖) * ‖T p.1‖) :=
          mul_le_mul_of_nonneg_left hnorm_mid hg_nn
      _ = (cLam * cK1 ^ 2 * cK2 ^ 2 * staMulBound * ‖v₁‖) * ‖T p.1‖ * gaussReal 1 1 p.2 := by ring

theorem twoSided_hsft_slice_of_gauss (M₁ M₂ : SL(2, ℝ)) (u₁ u₂ : STA) (x : SpaceTime) :
    let f : SpaceTime → STA := fun y ↦ gaussReal 1 1 y • u₁
    let g : SpaceTime → STA := fun z ↦ gaussReal 1 1 z • u₂
    ∀ s₁ s₂ s₃ : Bool, ∀ y : SpaceTime, Integrable (sft (fun z' : SpaceTime ↦
      let z : SpaceTime :=
        (((if s₂ then (1 : ℝ) else -1) * (if s₃ then (1 : ℝ) else -1)) • (x.1 - y.1 - z'.1),
          x.2 - ((if s₁ then (1 : ℝ) else -1) * (if s₃ then (1 : ℝ) else -1)) • y.2 + z'.2)
      expEt (M₁ 0 0 / (2 * M₁ 0 1) *
          (y.1 ^ 2 - x.1 ^ 2 +
            (if s₂ then (1 : ℝ) else -1) * (if s₃ then (1 : ℝ) else -1) * z.1 ^ 2) +
        M₂ 0 0 / (2 * M₂ 0 1) *
          ((if s₃ then (1 : ℝ) else -1) * ‖x.2‖ ^ 2 -
            (if s₁ then (1 : ℝ) else -1) * ‖y.2‖ ^ 2 -
            (if s₃ then (1 : ℝ) else -1) * ‖z.2‖ ^ 2)) *
        (if s₃ then splitPlus else splitMinus)
          ((if s₁ then splitPlus else splitMinus) (f y) *
            (if s₂ then splitPlus else splitMinus) (g z)))) := by
  intro f g s₁ s₂ s₃ y
  let ε₁ : ℝ := if s₁ then (1 : ℝ) else -1
  let ε₂ : ℝ := if s₂ then (1 : ℝ) else -1
  let ε₃ : ℝ := if s₃ then (1 : ℝ) else -1
  let σt : ℝ := ε₂ * ε₃
  let σs : ℝ := ε₁ * ε₃
  have hσt_sq : σt ^ 2 = 1 := by
    dsimp only [σt, ε₂, ε₃]; cases s₂ <;> cases s₃ <;> norm_num
  let t₀ : ℝ := x.1 - y.1
  let u₀ : EuclideanSpace ℝ (Fin 3) := x.2 - σs • y.2
  let c₁ : ℝ := M₁ 0 0 / (2 * M₁ 0 1)
  let c₂ : ℝ := M₂ 0 0 / (2 * M₂ 0 1)
  let A₀ : ℝ := c₁ * (y.1 ^ 2 - x.1 ^ 2) + c₂ * (ε₃ * ‖x.2‖ ^ 2 - ε₁ * ‖y.2‖ ^ 2)
  let dₜ : ℝ := c₁ * σt
  let dₛ : ℝ := -c₂ * ε₃
  let αₜ : ℂ := (1 : ℂ) - Complex.I * (dₜ : ℂ)
  let αₛ : ℂ := (1 : ℂ) - Complex.I * (dₛ : ℂ)
  have hαₜ : 0 < αₜ.re := by simp [αₜ]
  have hαₛ : 0 < αₛ.re := by simp [αₛ]
  let v : STA := (if s₃ then splitPlus else splitMinus)
    ((if s₁ then splitPlus else splitMinus) u₁ * (if s₂ then splitPlus else splitMinus) u₂)
  let φ : SpaceTime → STA := fun a ↦ gaussKern αₜ αₛ a • v
  have hφ : Integrable φ := integrable_gaussKern_smul hαₜ hαₛ v
  have hs : Integrable (sft φ) := integrable_sft_gaussKern hαₜ hαₛ v
  have hs_shift : Integrable (sft (fun z' : SpaceTime ↦ φ (z'.1 - t₀, z'.2 + u₀))) :=
    integrable_sft_shift_spaceTime t₀ u₀ hφ hs
  let e : SpaceTime ≃ₜ SpaceTime :=
    Homeomorph.prodCongr (Homeomorph.addRight (-t₀)) (Homeomorph.addRight u₀)
  have hmp : MeasurePreserving e volume volume := by
    rw [Measure.volume_eq_prod]
    exact ((MeasurePreserving.id volume).add_right volume (-t₀)).prod
      ((MeasurePreserving.id volume).add_right volume u₀)
  have hψ : Integrable (fun z' : SpaceTime ↦ φ (z'.1 - t₀, z'.2 + u₀)) := by
    have hcomp : (fun z' : SpaceTime ↦ φ (z'.1 - t₀, z'.2 + u₀)) = fun z' ↦ φ (e z') := by
      funext z'
      dsimp only [e]
      rw [Homeomorph.coe_prodCongr, Prod.map_apply, Homeomorph.coe_addRight,
        Homeomorph.coe_addRight, sub_eq_add_neg]
    rw [hcomp]
    exact hmp.integrable_comp_of_integrable hφ
  have hfn_eq : (fun z' : SpaceTime ↦
        let z : SpaceTime := (σt • (x.1 - y.1 - z'.1), x.2 - σs • y.2 + z'.2)
        expEt (c₁ * (y.1 ^ 2 - x.1 ^ 2 + σt * z.1 ^ 2) +
            c₂ * (ε₃ * ‖x.2‖ ^ 2 - ε₁ * ‖y.2‖ ^ 2 - ε₃ * ‖z.2‖ ^ 2)) *
          (if s₃ then splitPlus else splitMinus)
            ((if s₁ then splitPlus else splitMinus) (f y) *
              (if s₂ then splitPlus else splitMinus) (g z))) =
      fun z' : SpaceTime ↦ gaussReal 1 1 y • (expEt A₀ * φ (z'.1 - t₀, z'.2 + u₀)) := by
    funext z'
    dsimp only [f, g]
    have hsmul_v : ∀ a b : ℝ, (a * b) • v = a • (b • v) := fun a b ↦ (smul_smul a b v).symm
    rw [sgnSplit_smul s₁, sgnSplit_smul s₂, smul_mul_smul_comm, sgnSplit_smul s₃,
      hsmul_v (gaussReal 1 1 y), mul_smul_comm]
    congr 1
    have hz1_sq : (σt • (x.1 - y.1 - z'.1)) ^ 2 = (z'.1 - t₀) ^ 2 := by
      rw [smul_eq_mul, mul_pow, hσt_sq, one_mul]
      dsimp only [t₀]
      ring
    have hz2_eq : x.2 - σs • y.2 + z'.2 = z'.2 + u₀ := by dsimp only [u₀]; abel
    have hexp : c₁ * (y.1 ^ 2 - x.1 ^ 2 + σt * (σt • (x.1 - y.1 - z'.1)) ^ 2) +
          c₂ * (ε₃ * ‖x.2‖ ^ 2 - ε₁ * ‖y.2‖ ^ 2 - ε₃ * ‖x.2 - σs • y.2 + z'.2‖ ^ 2) =
        A₀ + (dₜ * (z'.1 - t₀) ^ 2 + dₛ * ‖z'.2 + u₀‖ ^ 2) := by
      rw [hz1_sq, hz2_eq]
      dsimp only [A₀, dₜ, dₛ]
      ring
    have hg_eq : gaussReal 1 1 (σt • (x.1 - y.1 - z'.1), x.2 - σs • y.2 + z'.2) =
        gaussReal 1 1 (z'.1 - t₀, z'.2 + u₀) := by
      rw [gaussReal_apply, gaussReal_apply, hz1_sq, hz2_eq]
    rw [mul_smul_comm, hg_eq, hexp, expEt_add, mul_assoc,
      ← mul_smul_comm (gaussReal 1 1 (z'.1 - t₀, z'.2 + u₀)) (expEt A₀),
      ← mul_smul_comm (gaussReal 1 1 (z'.1 - t₀, z'.2 + u₀)),
      ← complexSMul_ofReal _ v, expEt_mul_complexSMul]
    congr 1
    dsimp only [φ, v]
    congr 1
    rw [gaussKern_apply, gaussReal_apply, ofReal_exp, ← Complex.exp_add]
    congr 1
    dsimp only [αₜ, αₛ]
    push_cast
    ring
  have hsft_pull : sft (fun z' : SpaceTime ↦
        gaussReal 1 1 y • (expEt A₀ * φ (z'.1 - t₀, z'.2 + u₀))) =
      fun w : SpaceTime ↦ gaussReal 1 1 y • (expEt A₀ * sft (fun z' : SpaceTime ↦
        φ (z'.1 - t₀, z'.2 + u₀)) w) := by
    funext w
    rw [sft_apply, sft_apply]
    have hint_w : Integrable (fun z' : SpaceTime ↦
        expEt (-w.1 * z'.1) * φ (z'.1 - t₀, z'.2 + u₀) * expI3 (-⟪z'.2, w.2⟫)) := by
      refine hψ.norm.mono' ?_ (.of_forall fun z' ↦ le_of_eq (norm_expEt_mul_mul_expI3 _ _ _))
      have hc1 : Continuous (fun z' : SpaceTime ↦ expEt (-w.1 * z'.1)) :=
        cont_expEt (continuous_const.mul continuous_fst)
      have hc2 : Continuous (fun z' : SpaceTime ↦ expI3 (-⟪z'.2, w.2⟫)) :=
        cont_expI3 (continuous_snd.inner continuous_const).neg
      exact (hc1.aestronglyMeasurable.mul hψ.aestronglyMeasurable).mul hc2.aestronglyMeasurable
    have hrew_w : (fun z' : SpaceTime ↦
          expEt (-w.1 * z'.1) * (gaussReal 1 1 y • (expEt A₀ * φ (z'.1 - t₀, z'.2 + u₀))) *
            expI3 (-⟪z'.2, w.2⟫)) =
        fun z' : SpaceTime ↦ gaussReal 1 1 y • mulLeftSTACLM (expEt A₀)
          (expEt (-w.1 * z'.1) * φ (z'.1 - t₀, z'.2 + u₀) * expI3 (-⟪z'.2, w.2⟫)) := by
      funext z'
      dsimp only [mulLeftSTACLM, LinearMap.coe_toContinuousLinearMap', LinearMap.mulLeft_apply]
      have hcomm : expEt (-w.1 * z'.1) * expEt A₀ = expEt A₀ * expEt (-w.1 * z'.1) := by
        rw [← expEt_add, ← expEt_add, add_comm]
      calc expEt (-w.1 * z'.1) * (gaussReal 1 1 y • (expEt A₀ * φ (z'.1 - t₀, z'.2 + u₀))) *
            expI3 (-⟪z'.2, w.2⟫)
          = gaussReal 1 1 y • ((expEt (-w.1 * z'.1) * expEt A₀) *
              φ (z'.1 - t₀, z'.2 + u₀) * expI3 (-⟪z'.2, w.2⟫)) := by
            simp only [mul_smul_comm, smul_mul_assoc]; congr 1; noncomm_ring
        _ = gaussReal 1 1 y • (expEt A₀ *
              (expEt (-w.1 * z'.1) * φ (z'.1 - t₀, z'.2 + u₀) * expI3 (-⟪z'.2, w.2⟫))) := by
            rw [hcomm]; congr 1; noncomm_ring
    rw [hrew_w, integral_smul, (mulLeftSTACLM (expEt A₀)).integral_comp_comm hint_w]
    rfl
  change Integrable (sft _)
  rw [hfn_eq, hsft_pull]
  exact ((mulLeftSTACLM (expEt A₀)).integrable_comp hs_shift).smul (gaussReal 1 1 y)

theorem twoSided_hint_conv_of_gauss (u₁ u₂ : STA) (x : SpaceTime) :
    let f : SpaceTime → STA := fun y ↦ gaussReal 1 1 y • u₁
    let g : SpaceTime → STA := fun z ↦ gaussReal 1 1 z • u₂
    ∀ s₁ s₂ s₃ : Bool, Integrable (fun y : SpaceTime ↦
      let z : SpaceTime :=
        (((if s₂ then (1 : ℝ) else -1) * (if s₃ then (1 : ℝ) else -1)) • (x.1 - y.1),
          x.2 - ((if s₁ then (1 : ℝ) else -1) * (if s₃ then (1 : ℝ) else -1)) • y.2)
      (if s₁ then splitPlus else splitMinus) (f y) *
        (if s₂ then splitPlus else splitMinus) (g z)) := by
  intro f g s₁ s₂ s₃
  let σt : ℝ := (if s₂ then (1 : ℝ) else -1) * (if s₃ then (1 : ℝ) else -1)
  let σs : ℝ := (if s₁ then (1 : ℝ) else -1) * (if s₃ then (1 : ℝ) else -1)
  let w : STA := (if s₁ then splitPlus else splitMinus) u₁ *
    (if s₂ then splitPlus else splitMinus) u₂
  have heq : (fun y : SpaceTime ↦
        let z : SpaceTime := (σt • (x.1 - y.1), x.2 - σs • y.2)
        (if s₁ then splitPlus else splitMinus) (f y) *
          (if s₂ then splitPlus else splitMinus) (g z)) =
      fun y : SpaceTime ↦
        (gaussReal 1 1 y * gaussReal 1 1 (σt • (x.1 - y.1), x.2 - σs • y.2)) • w := by
    funext y
    dsimp only [f, g]
    rw [sgnSplit_smul s₁, sgnSplit_smul s₂, smul_mul_smul_comm]
  rw [heq]
  refine ((integrable_gaussReal one_pos one_pos).mul_const ‖w‖).mono' ?_ (.of_forall fun y ↦ ?_)
  · have hc1 : Continuous (fun y : SpaceTime ↦ gaussReal 1 1 y) := continuous_gaussReal 1 1
    have hc2 : Continuous (fun y : SpaceTime ↦
        gaussReal 1 1 (σt • (x.1 - y.1), x.2 - σs • y.2)) :=
      (continuous_gaussReal 1 1).comp (Continuous.prodMk (by fun_prop) (by fun_prop))
    exact ((hc1.mul hc2).smul continuous_const).aestronglyMeasurable
  · have hg1_nn : 0 ≤ gaussReal 1 1 y := by rw [gaussReal_apply]; exact (Real.exp_pos _).le
    have hg2_nn : 0 ≤ gaussReal 1 1 (σt • (x.1 - y.1), x.2 - σs • y.2) := by
      rw [gaussReal_apply]; exact (Real.exp_pos _).le
    have hg2_le : gaussReal 1 1 (σt • (x.1 - y.1), x.2 - σs • y.2) ≤ 1 := by
      rw [gaussReal_apply]
      have h1 : 0 ≤ (σt • (x.1 - y.1)) ^ 2 := sq_nonneg _
      have h2 : 0 ≤ ‖x.2 - σs • y.2‖ ^ 2 := sq_nonneg _
      exact Real.exp_le_one_iff.mpr (by linarith)
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hg1_nn hg2_nn)]
    calc gaussReal 1 1 y * gaussReal 1 1 (σt • (x.1 - y.1), x.2 - σs • y.2) * ‖w‖
        ≤ gaussReal 1 1 y * 1 * ‖w‖ := by gcongr
      _ = gaussReal 1 1 y * ‖w‖ := by ring

theorem twoSided_conv_eq_inv_of_integrable {M₁ M₂ : SL(2, ℝ)}
    (hb₁ : M₁ 0 1 ≠ 0) (hb₂ : M₂ 0 1 ≠ 0) {f g : SpaceTime → STA}
    (hf : Integrable f) (hg : Integrable g) (x : SpaceTime) :
    twoSidedLcstConv M₁ M₂ f g x =
      invTwoSidedLcst M₁ M₂ (fun w ↦
        lambdaEt M₁ M₂ w * twoSidedLcst M₁ M₂ f w * twoSidedLcst M₁ M₂ g w) x := by
  rw [twoSidedLcstConv_apply, invTwoSidedLcst_apply]
  refine integral_congr_ae (.of_forall fun w ↦ ?_)
  have hcomm_left : lambdaEt M₁ M₂ w * leftKernelNeg M₁ w.1 x.1 =
      leftKernelNeg M₁ w.1 x.1 * lambdaEt M₁ M₂ w := by
    rw [lambdaEt_apply, leftKernelNeg_apply, smul_mul_smul_comm, smul_mul_smul_comm]
    congr 1
    · ring
    · rw [← expEt_add, ← expEt_add, add_comm]
  have hker_int : ∀ u : SpaceTime → STA, Integrable u →
      Integrable (fun v : SpaceTime ↦ leftKernel M₁ w.1 v.1 * u v * rightKernel M₂ v.2 w.2) := by
    intro u hu
    refine (hu.norm.const_mul
      ((1 / Real.sqrt (2 * Real.pi * |M₁ 0 1|)) * lcstScale (M₂ 0 1))).mono' ?_
      (.of_forall fun v ↦ ?_)
    · have hk1 : Continuous (fun v : SpaceTime ↦ leftKernel M₁ w.1 v.1) := by
        have hk1_eq : (fun v : SpaceTime ↦ leftKernel M₁ w.1 v.1) =
            fun v ↦ (1 / Real.sqrt (2 * Real.pi * |M₁ 0 1|)) •
              expEt ((M₁ 0 0 * v.1 ^ 2 + M₁ 1 1 * w.1 ^ 2 - 2 * v.1 * w.1) / (2 * M₁ 0 1)) :=
          funext fun v ↦ leftKernel_apply _ _ _
        have hθ1 : Continuous (fun v : SpaceTime ↦
            (M₁ 0 0 * v.1 ^ 2 + M₁ 1 1 * w.1 ^ 2 - 2 * v.1 * w.1) / (2 * M₁ 0 1)) := by
          fun_prop
        rw [hk1_eq]
        exact (continuous_const : Continuous fun _ : SpaceTime ↦
          1 / Real.sqrt (2 * Real.pi * |M₁ 0 1|)).smul (cont_expEt hθ1)
      have hk2 : Continuous (fun v : SpaceTime ↦ rightKernel M₂ v.2 w.2) := by
        have hk2_eq : (fun v : SpaceTime ↦ rightKernel M₂ v.2 w.2) =
            fun v ↦ lcstScale (M₂ 0 1) • expI3 (M₂ 0 0 / (2 * M₂ 0 1) * ‖v.2‖ ^ 2 +
              M₂ 1 1 / (2 * M₂ 0 1) * ‖w.2‖ ^ 2 - ⟪v.2, w.2⟫ / M₂ 0 1) :=
          funext fun v ↦ by rw [rightKernel_apply, lcstKernel_apply]
        have hθ2 : Continuous (fun v : SpaceTime ↦
            M₂ 0 0 / (2 * M₂ 0 1) * ‖v.2‖ ^ 2 +
              M₂ 1 1 / (2 * M₂ 0 1) * ‖w.2‖ ^ 2 - ⟪v.2, w.2⟫ / M₂ 0 1) := by
          fun_prop
        rw [hk2_eq]
        exact (continuous_const : Continuous fun _ : SpaceTime ↦
          lcstScale (M₂ 0 1)).smul (cont_expI3 hθ2)
      exact (hk1.aestronglyMeasurable.mul hu.aestronglyMeasurable).mul hk2.aestronglyMeasurable
    · rw [leftKernel_apply, rightKernel_apply, lcstKernel_apply, smul_mul_assoc, smul_mul_assoc,
        mul_smul_comm, smul_smul, norm_smul,
        Real.norm_of_nonneg (mul_nonneg (by positivity) (lcstScale_pos hb₂).le),
        norm_expEt_mul_mul_expI3]
  have h1 : (fun y : SpaceTime ↦ ∫ z : SpaceTime,
        lambdaEt M₁ M₂ w * leftKernelNeg M₁ w.1 x.1 * leftKernel M₁ w.1 y.1 * f y *
          rightKernel M₂ y.2 w.2 * leftKernel M₁ w.1 z.1 * g z * rightKernel M₂ z.2 w.2 *
          rightKernelNeg M₂ x.2 w.2) =
      fun y : SpaceTime ↦
        ((leftKernelNeg M₁ w.1 x.1 * lambdaEt M₁ M₂ w) *
          (leftKernel M₁ w.1 y.1 * f y * rightKernel M₂ y.2 w.2)) *
          twoSidedLcst M₁ M₂ g w * rightKernelNeg M₂ x.2 w.2 := by
    funext y
    have hL := (mulLeftSTACLM ((leftKernelNeg M₁ w.1 x.1 * lambdaEt M₁ M₂ w) *
      (leftKernel M₁ w.1 y.1 * f y * rightKernel M₂ y.2 w.2))).integral_comp_comm (hker_int g hg)
    have hR := (mulRightSTACLM (rightKernelNeg M₂ x.2 w.2)).integral_comp_comm
      ((mulLeftSTACLM ((leftKernelNeg M₁ w.1 x.1 * lambdaEt M₁ M₂ w) *
        (leftKernel M₁ w.1 y.1 * f y * rightKernel M₂ y.2 w.2))).integrable_comp
        (hker_int g hg))
    dsimp only [mulLeftSTACLM, mulRightSTACLM, LinearMap.coe_toContinuousLinearMap',
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply] at hL hR
    have hrew_z : (fun z : SpaceTime ↦
          lambdaEt M₁ M₂ w * leftKernelNeg M₁ w.1 x.1 * leftKernel M₁ w.1 y.1 * f y *
            rightKernel M₂ y.2 w.2 * leftKernel M₁ w.1 z.1 * g z * rightKernel M₂ z.2 w.2 *
            rightKernelNeg M₂ x.2 w.2) =
        fun z : SpaceTime ↦
          ((leftKernelNeg M₁ w.1 x.1 * lambdaEt M₁ M₂ w) *
            (leftKernel M₁ w.1 y.1 * f y * rightKernel M₂ y.2 w.2)) *
            (leftKernel M₁ w.1 z.1 * g z * rightKernel M₂ z.2 w.2) *
            rightKernelNeg M₂ x.2 w.2 := by
      funext z
      calc lambdaEt M₁ M₂ w * leftKernelNeg M₁ w.1 x.1 * leftKernel M₁ w.1 y.1 * f y *
            rightKernel M₂ y.2 w.2 * leftKernel M₁ w.1 z.1 * g z * rightKernel M₂ z.2 w.2 *
            rightKernelNeg M₂ x.2 w.2
          = ((lambdaEt M₁ M₂ w * leftKernelNeg M₁ w.1 x.1) *
              (leftKernel M₁ w.1 y.1 * f y * rightKernel M₂ y.2 w.2)) *
              (leftKernel M₁ w.1 z.1 * g z * rightKernel M₂ z.2 w.2) *
              rightKernelNeg M₂ x.2 w.2 := by noncomm_ring
        _ = ((leftKernelNeg M₁ w.1 x.1 * lambdaEt M₁ M₂ w) *
              (leftKernel M₁ w.1 y.1 * f y * rightKernel M₂ y.2 w.2)) *
              (leftKernel M₁ w.1 z.1 * g z * rightKernel M₂ z.2 w.2) *
              rightKernelNeg M₂ x.2 w.2 := by rw [hcomm_left]
    rw [hrew_z, hR, hL, twoSidedLcst_apply]
  simp_rw [h1]
  have hL2 := (mulLeftSTACLM
    (leftKernelNeg M₁ w.1 x.1 * lambdaEt M₁ M₂ w)).integral_comp_comm (hker_int f hf)
  have hR2 := (mulRightSTACLM (twoSidedLcst M₁ M₂ g w)).integral_comp_comm
    ((mulLeftSTACLM
      (leftKernelNeg M₁ w.1 x.1 * lambdaEt M₁ M₂ w)).integrable_comp (hker_int f hf))
  have hR3 := (mulRightSTACLM (rightKernelNeg M₂ x.2 w.2)).integral_comp_comm
    ((mulRightSTACLM (twoSidedLcst M₁ M₂ g w)).integrable_comp
      ((mulLeftSTACLM
        (leftKernelNeg M₁ w.1 x.1 * lambdaEt M₁ M₂ w)).integrable_comp (hker_int f hf)))
  dsimp only [mulLeftSTACLM, mulRightSTACLM, LinearMap.coe_toContinuousLinearMap',
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply] at hL2 hR2 hR3
  rw [hR3, hR2, hL2]
  simp only [twoSidedLcst_apply, ← mul_assoc]

end Papers.arxiv_2405_10990
