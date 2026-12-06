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

public import Papers.arxiv_2405_10990.TwoSidedGaussBridge
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

/-!
# Explicit Counterexamples for Two-Sided LCST Errata in `arXiv:2405.10990v1`

This module formalizes compiling signal-level counterexamples on genuine non-degenerate
$C\ell_{3,1}$ Gaussian signals and $SL(2, \mathbb{R})$ parameters refuting the two-sided LCST
discrepancies (Errata 6 and 7) in `20240509.tex`:

* **Erratum 6** (`\label{thm5.2}`, eq. `\ref{eq5.8}`, lines 631–635 & 690–699):
  - `counterexample_thm5_2_missing_B2_sq`: missing Jacobian factor $|B_2|^2$ in eq. `\ref{eq5.8}`
    on non-commuting $C\ell_{3,1}$ Gaussians even when $A_1 = D_1 = A_2 = D_2 = 0$.
  - `counterexample_thm5_2_nonzero_diag`: pointwise constraint-locus check for $A_1, A_2 \neq 0$.
  - `counterexample_thm5_2_nonzero_A`: literal signal-level Gaussian disproof with $|B_2|^2 = 1$,
    $D_1 = D_2 = 0$, $A_2 = 0$, and $A_1 = 1 \neq 0$.
  - `counterexample_thm5_2_nonzero_D`: literal signal-level Gaussian disproof with $|B_2|^2 = 1$,
    $A_1 = A_2 = D_2 = 0$, and $D_1 = 1 \neq 0$.
* **Erratum 7** (`\label{df5.1}`, eq. `\ref{eq5.2}`, line 589):
  - `counterexample_df5_1_spatial_kernel_normalization`: 1D spatial kernel prefactor
    $(2\pi |B_2|)^{-1/2}$ instead of $(2\pi |B_2|)^{-3/2}$ breaks Theorem `\ref{thm5.1}` inversion
    by $(2\pi |B_2|)^2$.
-/

public section

namespace Papers.arxiv_2405_10990

open MeasureTheory Complex
open scoped RealInnerProductSpace FourierTransform MatrixGroups

/-! ### Literal Paper Formulas under Test -/

/-- Eight-term standard-convolution right-hand side from Theorem `\ref{thm5.2}`
(eq. `\ref{eq5.8}`). -/
noncomputable def paperTwoSidedConvRhs (f g : SpaceTime → STA) (x : SpaceTime) : STA :=
  eightTermSplitConv f g x

theorem paperTwoSidedConvRhs_apply (f g : SpaceTime → STA) (x : SpaceTime) :
    paperTwoSidedConvRhs f g x = eightTermSplitConv f g x := by rfl

/-- Literal right spatial kernel from Definition `\ref{df5.1}` (eq. `\ref{eq5.2}`, line 589) with
1D prefactor $(2\pi |B_2|)^{-1/2}$ instead of the 3D normalization $(2\pi |B_2|)^{-3/2}$. -/
noncomputable def paperRightKernel (M₂ : SL(2, ℝ))
    (x w : EuclideanSpace ℝ (Fin 3)) : STA :=
  (1 / Real.sqrt (2 * Real.pi * |M₂ 0 1|)) •
    expI3 (M₂ 0 0 / (2 * M₂ 0 1) * ‖x‖ ^ 2 + M₂ 1 1 / (2 * M₂ 0 1) * ‖w‖ ^ 2 -
      ⟪x, w⟫ / M₂ 0 1)

theorem paperRightKernel_apply (M₂ : SL(2, ℝ)) (x w : EuclideanSpace ℝ (Fin 3)) :
    paperRightKernel M₂ x w =
      (1 / Real.sqrt (2 * Real.pi * |M₂ 0 1|)) •
        expI3 (M₂ 0 0 / (2 * M₂ 0 1) * ‖x‖ ^ 2 + M₂ 1 1 / (2 * M₂ 0 1) * ‖w‖ ^ 2 -
          ⟪x, w⟫ / M₂ 0 1) := by rfl

/-- Conjugate literal right kernel from eqs. (`\ref{eq5.2}`)–(`\ref{eq5.3}`). -/
noncomputable def paperRightKernelNeg (M₂ : SL(2, ℝ))
    (x w : EuclideanSpace ℝ (Fin 3)) : STA :=
  (1 / Real.sqrt (2 * Real.pi * |M₂ 0 1|)) •
    expI3 (-(M₂ 0 0 / (2 * M₂ 0 1) * ‖x‖ ^ 2 + M₂ 1 1 / (2 * M₂ 0 1) * ‖w‖ ^ 2 -
      ⟪x, w⟫ / M₂ 0 1))

theorem paperRightKernelNeg_apply (M₂ : SL(2, ℝ)) (x w : EuclideanSpace ℝ (Fin 3)) :
    paperRightKernelNeg M₂ x w =
      (1 / Real.sqrt (2 * Real.pi * |M₂ 0 1|)) •
        expI3 (-(M₂ 0 0 / (2 * M₂ 0 1) * ‖x‖ ^ 2 + M₂ 1 1 / (2 * M₂ 0 1) * ‖w‖ ^ 2 -
          ⟪x, w⟫ / M₂ 0 1)) := by rfl

/-- Two-sided LCST using the literal 1D prefactor `paperRightKernel` (eqs. `\ref{eq5.1}`–
`\ref{eq5.2}`). -/
noncomputable def paperTwoSidedLcst (M₁ M₂ : SL(2, ℝ)) (h : SpaceTime → STA)
    (w : SpaceTime) : STA :=
  ∫ x : SpaceTime, leftKernel M₁ w.1 x.1 * h x * paperRightKernel M₂ x.2 w.2

theorem paperTwoSidedLcst_apply (M₁ M₂ : SL(2, ℝ)) (h : SpaceTime → STA) (w : SpaceTime) :
    paperTwoSidedLcst M₁ M₂ h w =
      ∫ x : SpaceTime, leftKernel M₁ w.1 x.1 * h x * paperRightKernel M₂ x.2 w.2 := by rfl

/-- Two-sided inverse LCST using the literal 1D prefactor `paperRightKernelNeg`
(eq. `\ref{eq5.3}`). -/
noncomputable def paperInvTwoSidedLcst (M₁ M₂ : SL(2, ℝ)) (H : SpaceTime → STA)
    (x : SpaceTime) : STA :=
  ∫ w : SpaceTime, leftKernelNeg M₁ w.1 x.1 * H w * paperRightKernelNeg M₂ x.2 w.2

theorem paperInvTwoSidedLcst_apply (M₁ M₂ : SL(2, ℝ)) (H : SpaceTime → STA)
    (x : SpaceTime) :
    paperInvTwoSidedLcst M₁ M₂ H x =
      ∫ w : SpaceTime, leftKernelNeg M₁ w.1 x.1 * H w * paperRightKernelNeg M₂ x.2 w.2 := by
  rfl

/-! ### Private Algebraic and Gaussian Helpers -/

private noncomputable instance instContinuousMulSTA : ContinuousMul STA := by
  let _ : NormedSpace ℝ STA := instInnerProductSpaceSTA.toNormedSpace
  have _ : FiniteDimensional ℝ STA := Module.finite_of_finrank_pos (by simp [finrank_sta])
  let m : STA →L[ℝ] STA →L[ℝ] STA := LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ (LinearMap.mul ℝ STA x).toContinuousLinearMap
      map_add' := fun x y ↦ by ext z; simp
      map_smul' := fun r x ↦ by ext z; simp }
  exact ⟨m.continuous₂⟩

private theorem cos_ne_one_of_pos_lt_pi {θ : ℝ} (h0 : 0 < θ) (hpi : θ < Real.pi) :
    Real.cos θ ≠ 1 := by
  have hlt : Real.cos θ < Real.cos 0 :=
    Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨h0.le, hpi.le⟩ h0
  rw [Real.cos_zero] at hlt
  exact ne_of_lt hlt

private theorem expEt_ne_one_of_cos_ne_one {θ : ℝ} (h : Real.cos θ ≠ 1) : expEt θ ≠ 1 := by
  intro heq
  apply h
  have := congrArg staTrace heq
  simpa [staTrace_expEt] using this

private theorem splitPlus_iₛₜ : splitPlus iₛₜ = splitPlus (1 : STA) := by
  rw [splitPlus_apply, splitPlus_apply, mul_one, iₛₜ_def]
  congr 1
  calc eₜ * i₃ + eₜ * (eₜ * i₃) * i₃
      = eₜ * i₃ + (eₜ * eₜ) * (i₃ * i₃) := by noncomm_ring
    _ = 1 + eₜ * i₃ := by rw [eₜ_mul_eₜ, i₃_mul_i₃]; noncomm_ring

private theorem splitMinus_iₛₜ : splitMinus iₛₜ = -splitMinus (1 : STA) := by
  rw [splitMinus_apply, splitMinus_apply, mul_one, iₛₜ_def]
  rw [← smul_neg]
  congr 1
  calc eₜ * i₃ - eₜ * (eₜ * i₃) * i₃
      = eₜ * i₃ - (eₜ * eₜ) * (i₃ * i₃) := by noncomm_ring
    _ = -(1 - eₜ * i₃) := by rw [eₜ_mul_eₜ, i₃_mul_i₃]; noncomm_ring

private theorem staNorm_one : staNorm (1 : STA) = 1 := by
  simp [staNorm_def, staNormSq_def, staInner_def]

private theorem splitPlus_one_mul_splitPlus_one :
    splitPlus (1 : STA) * splitPlus (1 : STA) = (1 / 2 : ℝ) • iₛₜ := by
  have hi : iₛₜ * iₛₜ = -1 := iₛₜ_mul_iₛₜ
  have hp : splitPlus (1 : STA) = (1 / 2 : ℝ) • ((1 : STA) + iₛₜ) := by
    simp only [splitPlus_apply, mul_one, ← iₛₜ_def]
  rw [hp, smul_mul_assoc, mul_smul_comm, smul_smul]
  calc ((1 / 2 : ℝ) * (1 / 2)) • (((1 : STA) + iₛₜ) * ((1 : STA) + iₛₜ))
      = (1 / 4 : ℝ) • ((1 : STA) + iₛₜ + iₛₜ + iₛₜ * iₛₜ) := by
          rw [show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num]
          congr 1
          noncomm_ring
    _ = (1 / 2 : ℝ) • iₛₜ := by rw [hi]; module

private theorem splitMinus_one_mul_splitMinus_one :
    splitMinus (1 : STA) * splitMinus (1 : STA) = -(1 / 2 : ℝ) • iₛₜ := by
  have hi : iₛₜ * iₛₜ = -1 := iₛₜ_mul_iₛₜ
  have hm : splitMinus (1 : STA) = (1 / 2 : ℝ) • ((1 : STA) - iₛₜ) := by
    simp only [splitMinus_apply, mul_one, ← iₛₜ_def]
  rw [hm, smul_mul_assoc, mul_smul_comm, smul_smul]
  calc ((1 / 2 : ℝ) * (1 / 2)) • (((1 : STA) - iₛₜ) * ((1 : STA) - iₛₜ))
      = (1 / 4 : ℝ) • ((1 : STA) - iₛₜ - iₛₜ + iₛₜ * iₛₜ) := by
          rw [show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num]
          congr 1
          noncomm_ring
    _ = -(1 / 2 : ℝ) • iₛₜ := by rw [hi]; module

private theorem splitPlus_one_mul_splitMinus_one :
    splitPlus (1 : STA) * splitMinus (1 : STA) = (1 / 2 : ℝ) • (1 : STA) := by
  have hi : iₛₜ * iₛₜ = -1 := iₛₜ_mul_iₛₜ
  have hp : splitPlus (1 : STA) = (1 / 2 : ℝ) • ((1 : STA) + iₛₜ) := by
    simp only [splitPlus_apply, mul_one, ← iₛₜ_def]
  have hm : splitMinus (1 : STA) = (1 / 2 : ℝ) • ((1 : STA) - iₛₜ) := by
    simp only [splitMinus_apply, mul_one, ← iₛₜ_def]
  rw [hp, hm, smul_mul_assoc, mul_smul_comm, smul_smul]
  calc ((1 / 2 : ℝ) * (1 / 2)) • (((1 : STA) + iₛₜ) * ((1 : STA) - iₛₜ))
      = (1 / 4 : ℝ) • ((1 : STA) - iₛₜ + iₛₜ - iₛₜ * iₛₜ) := by
          rw [show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num]
          congr 1
          noncomm_ring
    _ = (1 / 2 : ℝ) • (1 : STA) := by rw [hi]; module

private theorem splitMinus_one_mul_splitPlus_one :
    splitMinus (1 : STA) * splitPlus (1 : STA) = (1 / 2 : ℝ) • (1 : STA) := by
  have hi : iₛₜ * iₛₜ = -1 := iₛₜ_mul_iₛₜ
  have hp : splitPlus (1 : STA) = (1 / 2 : ℝ) • ((1 : STA) + iₛₜ) := by
    simp only [splitPlus_apply, mul_one, ← iₛₜ_def]
  have hm : splitMinus (1 : STA) = (1 / 2 : ℝ) • ((1 : STA) - iₛₜ) := by
    simp only [splitMinus_apply, mul_one, ← iₛₜ_def]
  rw [hm, hp, smul_mul_assoc, mul_smul_comm, smul_smul]
  calc ((1 / 2 : ℝ) * (1 / 2)) • (((1 : STA) - iₛₜ) * ((1 : STA) + iₛₜ))
      = (1 / 4 : ℝ) • ((1 : STA) + iₛₜ - iₛₜ - iₛₜ * iₛₜ) := by
          rw [show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num]
          congr 1
          noncomm_ring
    _ = (1 / 2 : ℝ) • (1 : STA) := by rw [hi]; module

private theorem gaussSftCoeff_one_one : gaussSftCoeff 1 1 = ((Real.pi ^ 2 : ℝ) : ℂ) := by
  rw [gaussSftCoeff_apply, div_one]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [← Complex.cpow_add _ _ hpi]
  have hexp : (1 / 2 : ℂ) + (3 / 2 : ℂ) = ((2 : ℕ) : ℂ) := by norm_num
  rw [hexp, Complex.cpow_natCast]
  push_cast
  ring

private theorem integral_gaussReal_eq {a : ℝ} (ha : 0 < a) :
    ∫ w : SpaceTime, gaussReal a a w = (Real.pi / a) ^ (2 : ℕ) := by
  have hs := sft_gaussReal ha ha (1 : STA) 0
  have hleft : sft (fun x : SpaceTime ↦ gaussReal a a x • (1 : STA)) 0 =
      (∫ x : SpaceTime, gaussReal a a x) • (1 : STA) := by
    rw [sft_apply]
    have hrew : (fun x : SpaceTime ↦
        expEt (-((0 : SpaceTime).1) * x.1) * (gaussReal a a x • (1 : STA)) *
          expI3 (-⟪x.2, (0 : SpaceTime).2⟫)) = fun x ↦ gaussReal a a x • (1 : STA) := by
      funext x; simp
    rw [hrew, integral_smul_const]
  have h0 : gaussReal (1 / (4 * a)) (1 / (4 * a)) 0 = 1 := by simp [gaussReal_apply]
  rw [hleft, h0, mul_one] at hs
  have htr := congrArg staTrace hs
  simp only [map_smul, smul_eq_mul, staTrace_one, mul_one] at htr
  rw [htr, ← Real.rpow_add (div_pos Real.pi_pos ha)]
  norm_num

private theorem integral_gaussReal_mul_one_sub_cos_sq_pos {a : ℝ} (ha : 0 < a) :
    0 < ∫ w : SpaceTime, gaussReal a a w * (1 - Real.cos (w.1 ^ 2)) := by
  let S : Set (EuclideanSpace ℝ (Fin 3)) := {u | ∀ k : Fin 3, u k ∈ Set.Icc (0 : ℝ) 1}
  let B : Set SpaceTime := Set.Icc (1 / 2 : ℝ) 1 ×ˢ S
  have hS_meas : MeasurableSet S := by
    have heq : S = ⋂ k : Fin 3, {u : EuclideanSpace ℝ (Fin 3) | u k ∈ Set.Icc (0 : ℝ) 1} := by
      ext u; simp [S]
    rw [heq]
    exact MeasurableSet.iInter fun k ↦
      (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) k).measurable measurableSet_Icc
  have hB_meas : MeasurableSet B := measurableSet_Icc.prod hS_meas
  have hS_vol : volume S = 1 := by
    have hmp : MeasurePreserving (@WithLp.ofLp 2 (Fin 3 → ℝ)) volume volume :=
      PiLp.volume_preserving_ofLp (Fin 3)
    have hpre : (@WithLp.ofLp 2 (Fin 3 → ℝ)) ⁻¹'
        (Set.pi Set.univ (fun _ : Fin 3 ↦ Set.Icc (0 : ℝ) 1)) = S := by
      ext u
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, S, Set.mem_ofPred_eq]
    rw [← hpre, hmp.measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet]
    simp only [volume_pi_pi, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, Finset.prod_const_one]
  have hB_vol : volume B = ENNReal.ofReal (1 / 2 : ℝ) := by
    dsimp only [B]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, hS_vol, mul_one]
    congr 1; norm_num
  let φ : SpaceTime → ℝ := fun w ↦ gaussReal a a w * (1 - Real.cos (w.1 ^ 2))
  have hφ_int : Integrable φ := by
    refine ((integrable_gaussReal ha ha).const_mul 2).mono' ?_ (.of_forall fun w ↦ ?_)
    · exact ((continuous_gaussReal a a).mul
        (continuous_const.sub
          (Real.continuous_cos.comp (continuous_fst.pow 2)))).aestronglyMeasurable
    · have hg_nn : 0 ≤ gaussReal a a w := by rw [gaussReal_apply]; exact (Real.exp_pos _).le
      have hc : |1 - Real.cos (w.1 ^ 2)| ≤ 2 := by
        have := Real.abs_cos_le_one (w.1 ^ 2)
        rw [abs_le] at this ⊢
        constructor <;> linarith
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hg_nn]
      nlinarith
  have hφ_nonneg : ∀ w : SpaceTime, 0 ≤ φ w := fun w ↦ by
    have hg_nn : 0 ≤ gaussReal a a w := by rw [gaussReal_apply]; exact (Real.exp_pos _).le
    have hcos : Real.cos (w.1 ^ 2) ≤ 1 := Real.cos_le_one _
    exact mul_nonneg hg_nn (sub_nonneg.mpr hcos)
  let c : ℝ := Real.exp (-4 * a) * (1 - Real.cos (1 / 4 : ℝ))
  have hc_pos : 0 < c := by
    have hlt : Real.cos (1 / 4 : ℝ) < Real.cos 0 :=
      Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
        ⟨by norm_num, by have := Real.pi_gt_three; linarith⟩ (by norm_num)
    rw [Real.cos_zero] at hlt
    exact mul_pos (Real.exp_pos _) (sub_pos.mpr hlt)
  have hB_le : ∀ w ∈ B, c ≤ φ w := by
    rintro w ⟨⟨ht0, ht1⟩, hu⟩
    have htsq1 : (1 / 4 : ℝ) ≤ w.1 ^ 2 := by nlinarith
    have htsq2 : w.1 ^ 2 ≤ 1 := by nlinarith
    have hu0 : 0 ≤ w.2 0 ∧ w.2 0 ≤ 1 := hu 0
    have hu1 : 0 ≤ w.2 1 ∧ w.2 1 ≤ 1 := hu 1
    have hu2 : 0 ≤ w.2 2 ∧ w.2 2 ≤ 1 := hu 2
    have husq : ‖w.2‖ ^ 2 ≤ 3 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      nlinarith
    have hg_lb : Real.exp (-4 * a) ≤ gaussReal a a w := by
      rw [gaussReal_apply]
      apply Real.exp_le_exp.mpr
      nlinarith
    have hcos_ub : Real.cos (w.1 ^ 2) ≤ Real.cos (1 / 4 : ℝ) := by
      refine Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) ?_ htsq1
      have := Real.pi_gt_three; linarith
    have hc_sub : 1 - Real.cos (1 / 4 : ℝ) ≤ 1 - Real.cos (w.1 ^ 2) := by linarith
    exact mul_le_mul hg_lb hc_sub (by linarith [Real.cos_le_one (1 / 4 : ℝ)])
      (by rw [gaussReal_apply]; exact (Real.exp_pos _).le)
  have hc_int : IntegrableOn (fun _ : SpaceTime ↦ c) B :=
    integrableOn_const (by rw [hB_vol]; exact ENNReal.ofReal_ne_top)
  have hB_mono : (1 / 2 : ℝ) * c ≤ ∫ w in B, φ w := by
    have hm := setIntegral_mono_on hc_int hφ_int.integrableOn hB_meas hB_le
    rw [setIntegral_const, Measure.real, hB_vol, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
      at hm
    exact hm
  have h_full : ∫ w in B, φ w ≤ ∫ w : SpaceTime, φ w := by
    rw [← integral_indicator hB_meas]
    refine integral_mono (hφ_int.indicator hB_meas) hφ_int fun w ↦ ?_
    by_cases hw : w ∈ B
    · simp [hw]
    · simp [hw, hφ_nonneg w]
  have hpos : 0 < (1 / 2 : ℝ) * c := by positivity
  linarith

/-! ### 6. Theorem 5.2 Disproofs (`\label{thm5.2}`, eq. `\ref{eq5.8}`, lines 631–635 & 690–699) -/

/-- **Erratum 6a (`\label{thm5.2}`, eq. `\ref{eq5.8}`, lines 631–635 & 695)**:
even in the zero-diagonal case $A_1 = D_1 = A_2 = D_2 = 0$ on non-commuting $C\ell_{3,1}$
Gaussian signals $f = g_1$, $g = g_2$, eq. (`\ref{eq5.8}`) omits the Jacobian factor $|B_2|^2$.
On $M_1 = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$ and
$M_2 = \begin{pmatrix} 0 & 2 \\ -1/2 & 0 \end{pmatrix}$ ($|B_2|^2 = 4$), all hypotheses of
`twoSidedLcstConv_eq_eight_stConv_of_zero_diag` hold while
$(f \star_N g)(0) \neq \mathrm{paperTwoSidedConvRhs}(f, g)(0)$. -/
theorem counterexample_thm5_2_missing_B2_sq :
    let M₁ : SL(2, ℝ) := ⟨!![0, 1; -1, 0], by rw [Matrix.det_fin_two]; norm_num⟩
    let M₂ : SL(2, ℝ) := ⟨!![0, 2; -1 / 2, 0], by rw [Matrix.det_fin_two]; norm_num⟩
    let u₁ : STA := (2 : ℝ) • (1 : STA) + eₜ
    let u₂ : STA := (2 : ℝ) • (1 : STA) + e₁
    let f : SpaceTime → STA := fun y ↦ gaussReal 1 1 y • u₁
    let g : SpaceTime → STA := fun z ↦ gaussReal 1 1 z • u₂
    M₁ 0 0 = 0 ∧ M₁ 1 1 = 0 ∧ M₂ 0 0 = 0 ∧ M₂ 1 1 = 0 ∧
      Integrable f ∧ Integrable g ∧ MemLp f 2 volume ∧ MemLp g 2 volume ∧
      twoSidedLcstConv M₁ M₂ f g 0 = (4 : ℝ) • paperTwoSidedConvRhs f g 0 ∧
      twoSidedLcstConv M₁ M₂ f g 0 ≠ paperTwoSidedConvRhs f g 0 := by
  intro M₁ M₂ u₁ u₂ f g
  have hb₁ : M₁ 0 1 ≠ 0 := by simp [M₁]
  have hb₂ : M₂ 0 1 ≠ 0 := by simp [M₂]
  have ha₁ : M₁ 0 0 = 0 := by simp [M₁]
  have hd₁ : M₁ 1 1 = 0 := by simp [M₁]
  have ha₂ : M₂ 0 0 = 0 := by simp [M₂]
  have hd₂ : M₂ 1 1 = 0 := by simp [M₂]
  have hg_cont : Continuous g := (continuous_gaussReal 1 1).smul continuous_const
  have hf : Integrable f := integrable_gaussReal_smul one_pos one_pos u₁
  have hg : Integrable g := integrable_gaussReal_smul one_pos one_pos u₂
  have hf₂ : MemLp f 2 volume := memLp_gaussReal_two one_pos one_pos u₁
  have hg₂ : MemLp g 2 volume := memLp_gaussReal_two one_pos one_pos u₂
  have hwy := twoSided_hwy_int_of_gauss hb₁ hb₂ u₁ u₂ 0
  have hsft : ∀ s₁ s₂ s₃ : Bool, ∀ y : SpaceTime, Integrable (sft (fun z' : SpaceTime ↦
      let z : SpaceTime :=
        (((if s₂ then (1 : ℝ) else -1) * (if s₃ then (1 : ℝ) else -1)) •
            ((0 : SpaceTime).1 - y.1 - z'.1),
          (0 : SpaceTime).2 -
            ((if s₁ then (1 : ℝ) else -1) * (if s₃ then (1 : ℝ) else -1)) • y.2 + z'.2)
      (if s₃ then splitPlus else splitMinus)
        ((if s₁ then splitPlus else splitMinus) (f y) *
          (if s₂ then splitPlus else splitMinus) (g z)))) := by
    intro s₁ s₂ s₃ y
    simpa only [ha₁, ha₂, zero_div, zero_mul, add_zero, expEt_zero, one_mul] using
      twoSided_hsft_slice_of_gauss M₁ M₂ u₁ u₂ 0 s₁ s₂ s₃ y
  have hconv := twoSided_hint_conv_of_gauss u₁ u₂ 0
  have hthm := twoSidedLcstConv_eq_eight_stConv_of_zero_diag hb₁ hb₂ ha₁ hd₁ ha₂ hd₂ hg_cont hf hg 0
    hwy hsft hconv
  have hb2_sq : |M₂ 0 1| ^ (2 : ℕ) = 4 := by simp [M₂]; norm_num
  rw [hb2_sq, ← paperTwoSidedConvRhs_apply] at hthm
  have hrhs_tr : staTrace (paperTwoSidedConvRhs f g 0) = Real.pi ^ 2 := by
    rw [paperTwoSidedConvRhs_apply, eightTermSplitConv_gaussReal_one]
    have hg0 : gaussReal (1 / 2) (1 / 2) 0 = 1 := by simp [gaussReal_apply]
    have hu : staTrace (u₁ * u₂) = 4 := by
      have hu_eq : u₁ * u₂ = (4 : ℝ) • (1 : STA) + (2 : ℝ) • e₁ + (2 : ℝ) • eₜ + eₜ * e₁ := by
        simp only [u₁, u₂, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
        module
      rw [hu_eq, map_add, map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul,
        smul_eq_mul, smul_eq_mul, staTrace_one, staTrace_e₁, staTrace_eₜ, staTrace_eₜ_mul_e₁]
      ring
    rw [hg0, mul_one, map_smul, smul_eq_mul, hu]
    ring
  have hne : twoSidedLcstConv M₁ M₂ f g 0 ≠ paperTwoSidedConvRhs f g 0 := by
    intro heq
    have htr := congrArg staTrace heq
    rw [hthm, map_smul, smul_eq_mul, hrhs_tr] at htr
    have hpi : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
    linarith
  exact ⟨ha₁, hd₁, ha₂, hd₂, hf, hg, hf₂, hg₂, hthm, hne⟩

/-- **Erratum 6 (`\label{thm5.2}`, eq. `\ref{eq5.8}`, lines 631–635 & 697)**:
pointwise check that on $M_1 = M_2 = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix} \in
SL(2, \mathbb{R})$ ($A_1 = A_2 = 1$), the residual quadratic chirp factor dropped at line 697
evaluates to $\exp(e_t) \neq 1$ at $(x_t, y_t, z_t) = (1, 1, 0)$ and
$(\underline{x}, \underline{y}, \underline{z}) = (e_1, e_1, 2e_1)$. -/
theorem counterexample_thm5_2_nonzero_diag :
    let M₁ : SL(2, ℝ) := ⟨!![1, 1; 0, 1], by rw [Matrix.det_fin_two]; norm_num⟩
    let M₂ : SL(2, ℝ) := ⟨!![1, 1; 0, 1], by rw [Matrix.det_fin_two]; norm_num⟩
    let xt : ℝ := 1
    let yt : ℝ := 1
    let zt : ℝ := 0
    let xs : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    let ys : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    let zs : EuclideanSpace ℝ (Fin 3) := (2 : ℝ) • EuclideanSpace.single 0 1
    yt - xt - zt = 0 ∧
      zs - xs - ys = 0 ∧
      expEt (M₁ 0 0 / (2 * M₁ 0 1) * (yt ^ 2 - xt ^ 2 - zt ^ 2) +
        M₂ 0 0 / (2 * M₂ 0 1) * (‖zs‖ ^ 2 - ‖xs‖ ^ 2 - ‖ys‖ ^ 2)) = expEt 1 ∧
      expEt (M₁ 0 0 / (2 * M₁ 0 1) * (yt ^ 2 - xt ^ 2 - zt ^ 2) +
        M₂ 0 0 / (2 * M₂ 0 1) * (‖zs‖ ^ 2 - ‖xs‖ ^ 2 - ‖ys‖ ^ 2)) ≠ 1 := by
  intro M₁ M₂ xt yt zt xs ys zs
  have hxs : ‖xs‖ = 1 := by simp [xs]
  have hys : ‖ys‖ = 1 := by simp [ys]
  have hzs : ‖zs‖ = 2 := by simp [zs, norm_smul]
  have hexp : M₁ 0 0 / (2 * M₁ 0 1) * (yt ^ 2 - xt ^ 2 - zt ^ 2) +
      M₂ 0 0 / (2 * M₂ 0 1) * (‖zs‖ ^ 2 - ‖xs‖ ^ 2 - ‖ys‖ ^ 2) = 1 := by
    simp only [M₁, M₂, xt, yt, zt, hxs, hys, hzs]
    norm_num
  have hcos : Real.cos 1 ≠ 1 :=
    cos_ne_one_of_pos_lt_pi zero_lt_one (by have := Real.pi_gt_three; linarith)
  refine ⟨by norm_num [xt, yt, zt], ?_, ?_, ?_⟩
  · simp only [xs, ys, zs]; module
  · rw [hexp]
  · rw [hexp]; exact expEt_ne_one_of_cos_ne_one hcos

/-- **Erratum 6b (`\label{thm5.2}`, eq. `\ref{eq5.8}`, lines 631–635 & 697)**:
signal-level disproof isolating the $A_1 \neq 0$ residual quadratic chirp with $|B_2|^2 = 1$ and
$D_1 = D_2 = A_2 = 0$: on $M_1 = \begin{pmatrix} 1 & 1 \\ -1 & 0 \end{pmatrix}$,
$M_2 = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$, and unit Gaussians
$f = g = e^{-x_t^2 - \underline{x}^2}$, eq. (`\ref{eq5.8}`) fails strictly at $x = 0$. -/
theorem counterexample_thm5_2_nonzero_A :
    let M₁ : SL(2, ℝ) := ⟨!![1, 1; -1, 0], by rw [Matrix.det_fin_two]; norm_num⟩
    let M₂ : SL(2, ℝ) := ⟨!![0, 1; -1, 0], by rw [Matrix.det_fin_two]; norm_num⟩
    let f : SpaceTime → STA := fun y ↦ gaussReal 1 1 y • (1 : STA)
    let g : SpaceTime → STA := fun z ↦ gaussReal 1 1 z • (1 : STA)
    M₁ 0 0 ≠ 0 ∧ M₁ 1 1 = 0 ∧ M₂ 0 0 = 0 ∧ M₂ 1 1 = 0 ∧ |M₂ 0 1| ^ (2 : ℕ) = 1 ∧
      Integrable f ∧ Integrable g ∧ MemLp f 2 volume ∧ MemLp g 2 volume ∧
      twoSidedLcstConv M₁ M₂ f g 0 ≠ paperTwoSidedConvRhs f g 0 := by
  intro M₁ M₂ f g
  have hb₁ : M₁ 0 1 ≠ 0 := by simp [M₁]
  have hb₂ : M₂ 0 1 ≠ 0 := by simp [M₂]
  have ha₁ : M₁ 0 0 ≠ 0 := by simp [M₁]
  have hd₁ : M₁ 1 1 = 0 := by simp [M₁]
  have ha₂ : M₂ 0 0 = 0 := by simp [M₂]
  have hd₂ : M₂ 1 1 = 0 := by simp [M₂]
  have hb2_sq : |M₂ 0 1| ^ (2 : ℕ) = 1 := by simp [M₂]
  have hg_cont : Continuous g :=
    (continuous_gaussReal 1 1).smul (continuous_const : Continuous fun _ : SpaceTime ↦ (1 : STA))
  have hf : Integrable f := integrable_gaussReal_smul one_pos one_pos (1 : STA)
  have hg : Integrable g := integrable_gaussReal_smul one_pos one_pos (1 : STA)
  have hf₂ : MemLp f 2 volume := memLp_gaussReal_two one_pos one_pos (1 : STA)
  have hg₂ : MemLp g 2 volume := memLp_gaussReal_two one_pos one_pos (1 : STA)
  have hwy := twoSided_hwy_int_of_gauss hb₁ hb₂ (1 : STA) (1 : STA) 0
  have hsft := twoSided_hsft_slice_of_gauss M₁ M₂ (1 : STA) (1 : STA) 0
  have hthm := twoSidedLcstConv_eq_eight_chirped_stConv hb₁ hb₂ hd₁ hd₂ hg_cont hf hg 0 hwy hsft
  have hm1 : M₁ 0 0 / (2 * M₁ 0 1) = 1 / 2 := by simp [M₁]
  have hg_prod : ∀ y : SpaceTime, gaussReal 1 1 y * gaussReal 1 1 (-y) = gaussReal 2 2 y := by
    intro y; rw [gaussReal_apply, gaussReal_apply, gaussReal_apply, ← Real.exp_add]
    congr 1; simp; ring
  have hlhs_eq : twoSidedLcstConv M₁ M₂ f g 0 =
      ∫ y : SpaceTime, gaussReal 2 2 y • expEt (y.1 ^ 2) := by
    rw [hthm, hb2_sq, one_smul]
    dsimp only
    have hg_sym : ∀ y : SpaceTime, ∀ σt σs : ℝ, σt ^ 2 = 1 → σs ^ 2 = 1 →
        gaussReal 1 1 y * gaussReal 1 1 (σt • y.1, σs • y.2) = gaussReal 2 2 y := by
      intro y σt σs hσt hσs
      rw [gaussReal_apply, gaussReal_apply, gaussReal_apply, ← Real.exp_add]
      congr 1
      rw [smul_eq_mul, mul_pow, hσt, one_mul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hσs,
        one_mul]
      ring
    have hx_sub : ∀ y : SpaceTime, (0 : SpaceTime) - y = ((-1 : ℝ) • y.1, (-1 : ℝ) • y.2) := by
      intro y; ext <;> simp
    have hxr_sub : ∀ y : SpaceTime,
        ((0 : SpaceTime).1, -(0 : SpaceTime).2) - y = ((-1 : ℝ) • y.1, (-1 : ℝ) • y.2) := by
      intro y; ext <;> simp
    have ht1 : (∫ y : SpaceTime, expEt (M₁ 0 0 / (2 * M₁ 0 1) *
          (y.1 ^ 2 - (0 : SpaceTime).1 ^ 2 + ((0 : SpaceTime) - y).1 ^ 2) +
          M₂ 0 0 / (2 * M₂ 0 1) *
            (‖(0 : SpaceTime).2‖ ^ 2 - ‖y.2‖ ^ 2 - ‖((0 : SpaceTime) - y).2‖ ^ 2)) *
          splitPlus (splitPlus (f y) * splitPlus (g ((0 : SpaceTime) - y)))) =
        ∫ y : SpaceTime, gaussReal 2 2 y • (expEt (y.1 ^ 2) * ((1 / 2 : ℝ) • splitPlus 1)) := by
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only [f, g]
      rw [hx_sub y, hm1, ha₂, zero_div, zero_mul, add_zero, map_smul, map_smul,
        smul_mul_smul_comm, hg_sym y (-1) (-1) (by norm_num) (by norm_num), map_smul,
        splitPlus_one_mul_splitPlus_one, map_smul, splitPlus_iₛₜ, mul_smul_comm]
      congr 2; simp; ring
    have ht2 : (∫ y : SpaceTime, expEt (M₁ 0 0 / (2 * M₁ 0 1) *
          (y.1 ^ 2 - (0 : SpaceTime).1 ^ 2 -
            (-(((0 : SpaceTime).1, -(0 : SpaceTime).2).1 - y.1)) ^ 2) +
          M₂ 0 0 / (2 * M₂ 0 1) * (-‖(0 : SpaceTime).2‖ ^ 2 - ‖y.2‖ ^ 2 +
            ‖-(((0 : SpaceTime).1, -(0 : SpaceTime).2).2 - y.2)‖ ^ 2)) *
          splitMinus (splitPlus (f y) *
            reflectST 1 1 (fun u ↦ splitPlus (g u))
              (((0 : SpaceTime).1, -(0 : SpaceTime).2) - y))) =
        ∫ y : SpaceTime, gaussReal 2 2 y • (-(1 / 2 : ℝ) • splitMinus 1) := by
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only [f, g]
      rw [reflectST_apply, hxr_sub y, hm1, ha₂, zero_div, zero_mul, add_zero]
      simp only [Prod.fst_zero, zero_sub, neg_neg, zero_pow two_ne_zero, sub_zero, sub_self,
        mul_zero, expEt_zero, one_mul, one_ne_zero, ite_false]
      simp only [neg_smul, neg_neg]
      rw [map_smul, map_smul, smul_mul_smul_comm, hg_sym y 1 1 (by norm_num) (by norm_num),
        map_smul, splitPlus_one_mul_splitPlus_one, map_smul, splitMinus_iₛₜ, smul_neg]
    have ht3 : (∫ y : SpaceTime, expEt (M₁ 0 0 / (2 * M₁ 0 1) *
          (y.1 ^ 2 - (0 : SpaceTime).1 ^ 2 - (-((0 : SpaceTime).1 - y.1)) ^ 2) +
          M₂ 0 0 / (2 * M₂ 0 1) * (‖(0 : SpaceTime).2‖ ^ 2 - ‖y.2‖ ^ 2 -
            ‖(0 : SpaceTime).2 - y.2‖ ^ 2)) *
          splitPlus (splitPlus (f y) *
            reflectST 1 0 (fun u ↦ splitMinus (g u)) ((0 : SpaceTime) - y))) =
        ∫ y : SpaceTime, gaussReal 2 2 y • ((1 / 2 : ℝ) • splitPlus 1) := by
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only [f, g]
      rw [reflectST_apply, hx_sub y, hm1, ha₂, zero_div, zero_mul, add_zero]
      simp only [Prod.fst_zero, zero_sub, neg_neg, zero_pow two_ne_zero, one_ne_zero, ite_true,
        ite_false, neg_smul, one_smul]
      rw [show ((y.1, -y.2) : SpaceTime) = ((1 : ℝ) • y.1, (-1 : ℝ) • y.2) from by simp]
      rw [map_smul, map_smul, smul_mul_smul_comm, hg_sym y 1 (-1) (by norm_num) (by norm_num),
        map_smul, splitPlus_one_mul_splitMinus_one, map_smul]
      simp
    have ht4 : (∫ y : SpaceTime, expEt (M₁ 0 0 / (2 * M₁ 0 1) *
          (y.1 ^ 2 - (0 : SpaceTime).1 ^ 2 +
            (((0 : SpaceTime).1, -(0 : SpaceTime).2).1 - y.1) ^ 2) +
          M₂ 0 0 / (2 * M₂ 0 1) * (-‖(0 : SpaceTime).2‖ ^ 2 - ‖y.2‖ ^ 2 +
            ‖-(((0 : SpaceTime).1, -(0 : SpaceTime).2).2 - y.2)‖ ^ 2)) *
          splitMinus (splitPlus (f y) *
            reflectST 0 1 (fun u ↦ splitMinus (g u))
              (((0 : SpaceTime).1, -(0 : SpaceTime).2) - y))) =
        ∫ y : SpaceTime, gaussReal 2 2 y • (expEt (y.1 ^ 2) * ((1 / 2 : ℝ) • splitMinus 1)) := by
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only [f, g]
      rw [reflectST_apply, hxr_sub y, hm1, ha₂, zero_div, zero_mul, add_zero]
      simp only [Prod.fst_zero, zero_sub, neg_sq, zero_pow two_ne_zero, sub_zero, one_ne_zero,
        ite_true, ite_false, neg_smul, one_smul, neg_neg]
      rw [show ((-y.1, y.2) : SpaceTime) = ((-1 : ℝ) • y.1, (1 : ℝ) • y.2) from by simp]
      rw [map_smul, map_smul, smul_mul_smul_comm, hg_sym y (-1) 1 (by norm_num) (by norm_num),
        map_smul, splitPlus_one_mul_splitMinus_one, map_smul, mul_smul_comm]
      congr 2; ring
    have ht5 : (∫ y : SpaceTime, expEt (M₁ 0 0 / (2 * M₁ 0 1) *
          (y.1 ^ 2 - (0 : SpaceTime).1 ^ 2 +
            (((0 : SpaceTime).1, -(0 : SpaceTime).2).1 - y.1) ^ 2) +
          M₂ 0 0 / (2 * M₂ 0 1) * (‖(0 : SpaceTime).2‖ ^ 2 + ‖y.2‖ ^ 2 -
            ‖-(((0 : SpaceTime).1, -(0 : SpaceTime).2).2 - y.2)‖ ^ 2)) *
          splitPlus (splitMinus (f y) *
            reflectST 0 1 (fun u ↦ splitPlus (g u))
              (((0 : SpaceTime).1, -(0 : SpaceTime).2) - y))) =
        ∫ y : SpaceTime, gaussReal 2 2 y • (expEt (y.1 ^ 2) * ((1 / 2 : ℝ) • splitPlus 1)) := by
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only [f, g]
      rw [reflectST_apply, hxr_sub y, hm1, ha₂, zero_div, zero_mul, add_zero]
      simp only [Prod.fst_zero, zero_sub, neg_sq, zero_pow two_ne_zero, sub_zero, one_ne_zero,
        ite_true, ite_false, neg_smul, one_smul, neg_neg]
      rw [show ((-y.1, y.2) : SpaceTime) = ((-1 : ℝ) • y.1, (1 : ℝ) • y.2) from by simp]
      rw [map_smul, map_smul, smul_mul_smul_comm, hg_sym y (-1) 1 (by norm_num) (by norm_num),
        map_smul, splitMinus_one_mul_splitPlus_one, map_smul, mul_smul_comm]
      congr 2; ring
    have ht6 : (∫ y : SpaceTime, expEt (M₁ 0 0 / (2 * M₁ 0 1) *
          (y.1 ^ 2 - (0 : SpaceTime).1 ^ 2 - (-((0 : SpaceTime).1 - y.1)) ^ 2) +
          M₂ 0 0 / (2 * M₂ 0 1) * (-‖(0 : SpaceTime).2‖ ^ 2 + ‖y.2‖ ^ 2 +
            ‖(0 : SpaceTime).2 - y.2‖ ^ 2)) *
          splitMinus (splitMinus (f y) *
            reflectST 1 0 (fun u ↦ splitPlus (g u)) ((0 : SpaceTime) - y))) =
        ∫ y : SpaceTime, gaussReal 2 2 y • ((1 / 2 : ℝ) • splitMinus 1) := by
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only [f, g]
      rw [reflectST_apply, hx_sub y, hm1, ha₂, zero_div, zero_mul, add_zero]
      simp only [Prod.fst_zero, zero_sub, neg_neg, zero_pow two_ne_zero, one_ne_zero, ite_true,
        ite_false, neg_smul, one_smul]
      rw [show ((y.1, -y.2) : SpaceTime) = ((1 : ℝ) • y.1, (-1 : ℝ) • y.2) from by simp]
      rw [map_smul, map_smul, smul_mul_smul_comm, hg_sym y 1 (-1) (by norm_num) (by norm_num),
        map_smul, splitMinus_one_mul_splitPlus_one, map_smul]
      simp
    have ht7 : (∫ y : SpaceTime, expEt (M₁ 0 0 / (2 * M₁ 0 1) *
          (y.1 ^ 2 - (0 : SpaceTime).1 ^ 2 -
            (-(((0 : SpaceTime).1, -(0 : SpaceTime).2).1 - y.1)) ^ 2) +
          M₂ 0 0 / (2 * M₂ 0 1) * (‖(0 : SpaceTime).2‖ ^ 2 + ‖y.2‖ ^ 2 -
            ‖-(((0 : SpaceTime).1, -(0 : SpaceTime).2).2 - y.2)‖ ^ 2)) *
          splitPlus (splitMinus (f y) *
            reflectST 1 1 (fun u ↦ splitMinus (g u))
              (((0 : SpaceTime).1, -(0 : SpaceTime).2) - y))) =
        ∫ y : SpaceTime, gaussReal 2 2 y • (-(1 / 2 : ℝ) • splitPlus 1) := by
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only [f, g]
      rw [reflectST_apply, hxr_sub y, hm1, ha₂, zero_div, zero_mul, add_zero]
      simp only [Prod.fst_zero, zero_sub, neg_neg, zero_pow two_ne_zero, sub_zero, sub_self,
        mul_zero, expEt_zero, one_mul, one_ne_zero, ite_false]
      simp only [neg_smul, neg_neg]
      rw [map_smul, map_smul, smul_mul_smul_comm, hg_sym y 1 1 (by norm_num) (by norm_num),
        map_smul, splitMinus_one_mul_splitMinus_one, neg_smul, map_neg, map_smul, splitPlus_iₛₜ,
        smul_neg]
    have ht8 : (∫ y : SpaceTime, expEt (M₁ 0 0 / (2 * M₁ 0 1) *
          (y.1 ^ 2 - (0 : SpaceTime).1 ^ 2 + ((0 : SpaceTime) - y).1 ^ 2) +
          M₂ 0 0 / (2 * M₂ 0 1) *
            (-‖(0 : SpaceTime).2‖ ^ 2 + ‖y.2‖ ^ 2 + ‖((0 : SpaceTime) - y).2‖ ^ 2)) *
          splitMinus (splitMinus (f y) * splitMinus (g ((0 : SpaceTime) - y)))) =
        ∫ y : SpaceTime, gaussReal 2 2 y • (expEt (y.1 ^ 2) * ((1 / 2 : ℝ) • splitMinus 1)) := by
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only [f, g]
      rw [hx_sub y, hm1, ha₂, zero_div, zero_mul, add_zero, map_smul, map_smul,
        smul_mul_smul_comm, hg_sym y (-1) (-1) (by norm_num) (by norm_num), map_smul,
        splitMinus_one_mul_splitMinus_one, map_smul, splitMinus_iₛₜ]
      have hs : (-(1 / 2 : ℝ)) • (-splitMinus (1 : STA)) = (1 / 2 : ℝ) • splitMinus (1 : STA) := by
        module
      rw [hs, mul_smul_comm]
      congr 2; simp; ring
    have hint_t : ∀ v : STA,
        Integrable (fun y : SpaceTime ↦ gaussReal 2 2 y • (expEt (y.1 ^ 2) * v)) := by
      intro v
      refine ((integrable_gaussReal (by norm_num : (0 : ℝ) < 2)
          (by norm_num : (0 : ℝ) < 2)).mul_const ‖v‖).mono' ?_ (.of_forall fun y ↦ ?_)
      · have hc : Continuous (fun y : SpaceTime ↦ gaussReal 2 2 y • (expEt (y.1 ^ 2) * v)) :=
          (continuous_gaussReal 2 2).smul
            ((continuous_expEt.comp (continuous_fst.pow 2)).mul continuous_const)
        exact hc.aestronglyMeasurable
      · have hg_nn : 0 ≤ gaussReal 2 2 y := by rw [gaussReal_apply]; exact (Real.exp_pos _).le
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hg_nn, norm_expEt_mul]
    rw [ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8]
    rw [integral_smul_const, integral_smul_const, integral_smul_const, integral_smul_const]
    have hkill : (∫ y : SpaceTime, gaussReal 2 2 y) • (-(1 / 2 : ℝ) • splitMinus 1) +
        (∫ y : SpaceTime, gaussReal 2 2 y) • ((1 / 2 : ℝ) • splitPlus 1) +
        (∫ y : SpaceTime, gaussReal 2 2 y) • ((1 / 2 : ℝ) • splitMinus 1) +
        (∫ y : SpaceTime, gaussReal 2 2 y) • (-(1 / 2 : ℝ) • splitPlus 1) = 0 := by
      module
    have hcomb1 :
        (∫ y : SpaceTime, gaussReal 2 2 y • (expEt (y.1 ^ 2) * ((1 / 2 : ℝ) • splitPlus 1))) +
        (∫ y : SpaceTime, gaussReal 2 2 y • (expEt (y.1 ^ 2) * ((1 / 2 : ℝ) • splitMinus 1))) =
        ∫ y : SpaceTime, gaussReal 2 2 y • (expEt (y.1 ^ 2) * (1 / 2 : ℝ) • (1 : STA)) := by
      rw [← integral_add (hint_t _) (hint_t _)]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only
      rw [← smul_add, ← mul_add, ← smul_add, splitPlus_add_splitMinus]
    have hsum :
        (((∫ y : SpaceTime, gaussReal 2 2 y • (expEt (y.1 ^ 2) * ((1 / 2 : ℝ) • splitPlus 1))) +
          (∫ y : SpaceTime, gaussReal 2 2 y) • (-(1 / 2 : ℝ) • splitMinus 1)) +
          (∫ y : SpaceTime, gaussReal 2 2 y) • ((1 / 2 : ℝ) • splitPlus 1) +
          (∫ y : SpaceTime, gaussReal 2 2 y • (expEt (y.1 ^ 2) * ((1 / 2 : ℝ) • splitMinus 1))) +
          (∫ y : SpaceTime, gaussReal 2 2 y • (expEt (y.1 ^ 2) * ((1 / 2 : ℝ) • splitPlus 1))) +
          (∫ y : SpaceTime, gaussReal 2 2 y) • ((1 / 2 : ℝ) • splitMinus 1) +
          (∫ y : SpaceTime, gaussReal 2 2 y) • (-(1 / 2 : ℝ) • splitPlus 1) +
          (∫ y : SpaceTime, gaussReal 2 2 y • (expEt (y.1 ^ 2) * ((1 / 2 : ℝ) • splitMinus 1)))) =
        ((∫ y : SpaceTime, gaussReal 2 2 y • (expEt (y.1 ^ 2) * ((1 / 2 : ℝ) • splitPlus 1))) +
          (∫ y : SpaceTime, gaussReal 2 2 y • (expEt (y.1 ^ 2) * ((1 / 2 : ℝ) • splitMinus 1)))) +
        ((∫ y : SpaceTime, gaussReal 2 2 y • (expEt (y.1 ^ 2) * ((1 / 2 : ℝ) • splitPlus 1))) +
          (∫ y : SpaceTime, gaussReal 2 2 y • (expEt (y.1 ^ 2) * ((1 / 2 : ℝ) • splitMinus 1)))) +
        ((∫ y : SpaceTime, gaussReal 2 2 y) • (-(1 / 2 : ℝ) • splitMinus 1) +
          (∫ y : SpaceTime, gaussReal 2 2 y) • ((1 / 2 : ℝ) • splitPlus 1) +
          (∫ y : SpaceTime, gaussReal 2 2 y) • ((1 / 2 : ℝ) • splitMinus 1) +
          (∫ y : SpaceTime, gaussReal 2 2 y) • (-(1 / 2 : ℝ) • splitPlus 1)) := by
      abel
    rw [hsum, hkill, add_zero, hcomb1, ← integral_add (hint_t _) (hint_t _)]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    rw [← smul_add, ← mul_add, ← two_smul ℝ, smul_smul]
    norm_num
  have hint_lhs : Integrable (fun y : SpaceTime ↦ gaussReal 2 2 y • expEt (y.1 ^ 2)) := by
    refine (integrable_gaussReal (by norm_num : (0 : ℝ) < 2)
        (by norm_num : (0 : ℝ) < 2)).mono' ?_ (.of_forall fun y ↦ ?_)
    · exact ((continuous_gaussReal 2 2).smul
        (continuous_expEt.comp (continuous_fst.pow 2))).aestronglyMeasurable
    · have hg_nn : 0 ≤ gaussReal 2 2 y := by rw [gaussReal_apply]; exact (Real.exp_pos _).le
      have hn : ‖expEt (y.1 ^ 2)‖ = 1 := by
        simpa [staNorm_one] using norm_expEt_mul (y.1 ^ 2) (1 : STA)
      rw [norm_smul, hn, mul_one, Real.norm_of_nonneg hg_nn]
  let trCLM : STA →L[ℝ] ℝ := staTrace.toContinuousLinearMap
  have hlhs_tr : staTrace (twoSidedLcstConv M₁ M₂ f g 0) =
      ∫ y : SpaceTime, gaussReal 2 2 y * Real.cos (y.1 ^ 2) := by
    rw [hlhs_eq]
    change trCLM (∫ y : SpaceTime, gaussReal 2 2 y • expEt (y.1 ^ 2)) = _
    rw [← trCLM.integral_comp_comm hint_lhs]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only [trCLM, LinearMap.coe_toContinuousLinearMap']
    rw [map_smul, smul_eq_mul, staTrace_expEt]
  have hrhs_tr : staTrace (paperTwoSidedConvRhs f g 0) = ∫ y : SpaceTime, gaussReal 2 2 y := by
    rw [paperTwoSidedConvRhs_apply, eightTermSplitConv_gaussReal_one,
      integral_gaussReal_eq (by norm_num : (0 : ℝ) < 2)]
    have hg0 : gaussReal (1 / 2) (1 / 2) 0 = 1 := by simp [gaussReal_apply]
    rw [hg0, mul_one, mul_one, map_smul, smul_eq_mul, staTrace_one, mul_one]
    ring
  have hint_cos : Integrable (fun y : SpaceTime ↦ gaussReal 2 2 y * Real.cos (y.1 ^ 2)) := by
    have h := trCLM.integrable_comp hint_lhs
    refine h.congr (.of_forall fun y ↦ ?_)
    dsimp only [trCLM, LinearMap.coe_toContinuousLinearMap']
    rw [map_smul, smul_eq_mul, staTrace_expEt]
  have hdiff : 0 < staTrace (paperTwoSidedConvRhs f g 0) -
      staTrace (twoSidedLcstConv M₁ M₂ f g 0) := by
    rw [hrhs_tr, hlhs_tr, ← integral_sub
      (integrable_gaussReal (by norm_num) (by norm_num)) hint_cos]
    have hrew : (fun y : SpaceTime ↦ gaussReal 2 2 y - gaussReal 2 2 y * Real.cos (y.1 ^ 2)) =
        fun y : SpaceTime ↦ gaussReal 2 2 y * (1 - Real.cos (y.1 ^ 2)) := by
      funext y; ring
    rw [hrew]
    exact integral_gaussReal_mul_one_sub_cos_sq_pos (by norm_num)
  have hne : twoSidedLcstConv M₁ M₂ f g 0 ≠ paperTwoSidedConvRhs f g 0 := by
    intro heq
    have htr := congrArg staTrace heq
    linarith
  exact ⟨ha₁, hd₁, ha₂, hd₂, hb2_sq, hf, hg, hf₂, hg₂, hne⟩

/-- **Erratum 6c (`\label{thm5.2}`, eq. `\ref{eq5.8}`, lines 631–635 & 690–695)**:
signal-level disproof isolating $D_1 \neq 0$ with $|B_2|^2 = 1$ and $A_1 = A_2 = D_2 = 0$: on
$M_1 = \begin{pmatrix} 0 & 1 \\ -1 & 1 \end{pmatrix}$,
$M_2 = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$, and unit Gaussians
$f = g = e^{-x_t^2 - \underline{x}^2}$, the frequency chirp $\lambda_{e_t}(\boldsymbol{w})$
leaves a residual $\exp(e_t w_t^2)$ so eq. (`\ref{eq5.8}`) fails strictly at $x = 0$. -/
theorem counterexample_thm5_2_nonzero_D :
    let M₁ : SL(2, ℝ) := ⟨!![0, 1; -1, 1], by rw [Matrix.det_fin_two]; norm_num⟩
    let M₂ : SL(2, ℝ) := ⟨!![0, 1; -1, 0], by rw [Matrix.det_fin_two]; norm_num⟩
    let f : SpaceTime → STA := fun y ↦ gaussReal 1 1 y • (1 : STA)
    let g : SpaceTime → STA := fun z ↦ gaussReal 1 1 z • (1 : STA)
    M₁ 0 0 = 0 ∧ M₁ 1 1 ≠ 0 ∧ M₂ 0 0 = 0 ∧ M₂ 1 1 = 0 ∧ |M₂ 0 1| ^ (2 : ℕ) = 1 ∧
      Integrable f ∧ Integrable g ∧ MemLp f 2 volume ∧ MemLp g 2 volume ∧
      twoSidedLcstConv M₁ M₂ f g 0 ≠ paperTwoSidedConvRhs f g 0 := by
  intro M₁ M₂ f g
  have hb₁ : M₁ 0 1 ≠ 0 := by simp [M₁]
  have hb₂ : M₂ 0 1 ≠ 0 := by simp [M₂]
  have ha₁ : M₁ 0 0 = 0 := by simp [M₁]
  have hd₁ : M₁ 1 1 ≠ 0 := by simp [M₁]
  have ha₂ : M₂ 0 0 = 0 := by simp [M₂]
  have hd₂ : M₂ 1 1 = 0 := by simp [M₂]
  have hb2_sq : |M₂ 0 1| ^ (2 : ℕ) = 1 := by simp [M₂]
  have hf : Integrable f := integrable_gaussReal_smul one_pos one_pos (1 : STA)
  have hg : Integrable g := integrable_gaussReal_smul one_pos one_pos (1 : STA)
  have hf₂ : MemLp f 2 volume := memLp_gaussReal_two one_pos one_pos (1 : STA)
  have hg₂ : MemLp g 2 volume := memLp_gaussReal_two one_pos one_pos (1 : STA)
  have hpi2 : (1 / Real.sqrt (2 * Real.pi)) * lcstScale 1 = (1 / (2 * Real.pi)) ^ (2 : ℕ) := by
    have h2pi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
    calc (1 / Real.sqrt (2 * Real.pi)) * lcstScale 1
        = (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * (2 * Real.pi) ^ (-(3 / 2 : ℝ)) := by
          rw [lcstScale_of_pos one_pos, mul_one, Real.sqrt_eq_rpow, one_div,
            ← Real.rpow_neg h2pi.le]
      _ = (2 * Real.pi) ^ (-(1 / 2 : ℝ) + -(3 / 2 : ℝ)) := (Real.rpow_add h2pi _ _).symm
      _ = (1 / (2 * Real.pi)) ^ (2 : ℕ) := by
          rw [show -(1 / 2 : ℝ) + -(3 / 2 : ℝ) = -((2 : ℕ) : ℝ) from by norm_num,
            Real.rpow_neg h2pi.le, Real.rpow_natCast, one_div, inv_pow]
  have htwo_eq : ∀ w : SpaceTime, twoSidedLcst M₁ M₂ f w =
      ((1 / 4 : ℝ) * gaussReal (1 / 4) (1 / 4) w) • expEt (w.1 ^ 2 / 2) := by
    intro w
    rw [twoSidedLcst_gaussReal_one hb₁ hb₂ (1 : STA) w]
    have hm1_1 : |M₁ 0 1| = 1 := by simp [M₁]
    have hm2_1 : |M₂ 0 1| = 1 := by simp [M₂]
    have hm1_11 : M₁ 1 1 / (2 * M₁ 0 1) = 1 / 2 := by simp [M₁]
    have hc1 : (1 / Real.sqrt (2 * Real.pi * |M₁ 0 1|)) * lcstScale (M₂ 0 1) =
        (1 / (2 * Real.pi)) ^ (2 : ℕ) := by
      have hm2v : M₂ 0 1 = 1 := by simp [M₂]
      rw [hm1_1, mul_one, hm2v, hpi2]
    have hgk : gaussKern ((1 / (4 * ((1 : ℂ) - Complex.I * ((M₁ 0 0 / (2 * M₁ 0 1) : ℝ) : ℂ)))) /
          (M₁ 0 1 : ℂ) ^ 2)
          ((1 / (4 * ((1 : ℂ) + Complex.I * ((M₂ 0 0 / (2 * M₂ 0 1) : ℝ) : ℂ)))) /
            (M₂ 0 1 : ℂ) ^ 2) w =
        ((gaussReal (1 / 4) (1 / 4) w : ℝ) : ℂ) := by
      have hb1v : (M₁ 0 1 : ℂ) = 1 := by simp [M₁]
      have hb2v : (M₂ 0 1 : ℂ) = 1 := by simp [M₂]
      simp only [ha₁, ha₂, zero_div, Complex.ofReal_zero, mul_zero, sub_zero, add_zero,
        hb1v, hb2v, one_pow, mul_one, div_one]
      rw [← gaussKern_ofReal]
      congr 1 <;> norm_num
    have hgk2 : gaussKern ((1 / (4 * ((1 : ℂ) - Complex.I * ((M₁ 0 0 / (2 * M₁ 0 1) : ℝ) : ℂ)))) /
          (M₁ 0 1 : ℂ) ^ 2)
          ((1 / (4 * ((1 : ℂ) - Complex.I * ((M₂ 0 0 / (2 * M₂ 0 1) : ℝ) : ℂ)))) /
            (M₂ 0 1 : ℂ) ^ 2) w =
        ((gaussReal (1 / 4) (1 / 4) w : ℝ) : ℂ) := by
      simpa [ha₂] using hgk
    have hgcoeff1 : gaussSftCoeff ((1 : ℂ) - Complex.I * ((M₁ 0 0 / (2 * M₁ 0 1) : ℝ) : ℂ))
        ((1 : ℂ) + Complex.I * ((M₂ 0 0 / (2 * M₂ 0 1) : ℝ) : ℂ)) = ((Real.pi ^ 2 : ℝ) : ℂ) := by
      simp only [ha₁, ha₂, zero_div, Complex.ofReal_zero, mul_zero, sub_zero, add_zero]
      exact gaussSftCoeff_one_one
    have hgcoeff2 : gaussSftCoeff ((1 : ℂ) - Complex.I * ((M₁ 0 0 / (2 * M₁ 0 1) : ℝ) : ℂ))
        ((1 : ℂ) - Complex.I * ((M₂ 0 0 / (2 * M₂ 0 1) : ℝ) : ℂ)) = ((Real.pi ^ 2 : ℝ) : ℂ) := by
      simp only [ha₁, ha₂, zero_div, Complex.ofReal_zero, mul_zero, sub_zero]
      exact gaussSftCoeff_one_one
    rw [hc1, hgk, hgk2, hgcoeff1, hgcoeff2]
    simp only [hd₂, zero_mul, zero_div, expI3_zero, mul_one]
    rw [complexSMul_ofReal, complexSMul_ofReal, complexSMul_ofReal, complexSMul_ofReal,
      ← smul_add, ← smul_add, splitPlus_add_splitMinus, smul_smul]
    have hth : M₁ 1 1 * w.1 ^ 2 / (2 * M₁ 0 1) = w.1 ^ 2 / 2 := by simp [M₁]
    rw [hth, mul_smul_comm, mul_one, smul_smul]
    congr 1
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
    norm_num
  have hlhs_eq : twoSidedLcstConv M₁ M₂ f g 0 =
      (1 / 16 : ℝ) • ∫ w : SpaceTime, gaussReal (1 / 2) (1 / 2) w • expEt (w.1 ^ 2) := by
    rw [twoSided_conv_eq_inv_of_integrable hb₁ hb₂ hf hg 0, invTwoSidedLcst_apply]
    have hrew : (fun w : SpaceTime ↦
          leftKernelNeg M₁ w.1 (0 : SpaceTime).1 *
            (lambdaEt M₁ M₂ w * twoSidedLcst M₁ M₂ f w * twoSidedLcst M₁ M₂ g w) *
            rightKernelNeg M₂ (0 : SpaceTime).2 w.2) =
        fun w : SpaceTime ↦
          (1 / 16 : ℝ) • (gaussReal (1 / 2) (1 / 2) w • expEt (w.1 ^ 2)) := by
      funext w
      have hg_eq : twoSidedLcst M₁ M₂ g w = twoSidedLcst M₁ M₂ f w := rfl
      rw [hg_eq, htwo_eq w, leftKernelNeg_apply, rightKernelNeg_apply, lcstKernelNeg_apply,
        lambdaEt_apply]
      have hm1_b : M₁ 0 1 = 1 := by simp [M₁]
      have hm2_b : M₂ 0 1 = 1 := by simp [M₂]
      have hm1_d : M₁ 1 1 = 1 := by simp [M₁]
      simp only [ha₁, ha₂, hd₂, hm1_b, hm2_b, hm1_d, Prod.fst_zero, Prod.snd_zero,
        zero_mul, zero_pow two_ne_zero, zero_div, add_zero, sub_zero, norm_zero, mul_one, one_mul,
        inner_zero_left, abs_one, neg_zero, expI3_zero]
      have hg2 : gaussReal (1 / 4) (1 / 4) w * gaussReal (1 / 4) (1 / 4) w =
          gaussReal (1 / 2) (1 / 2) w := by
        rw [gaussReal_apply, gaussReal_apply, ← Real.exp_add]
        congr 1; ring
      have he_exp : expEt (-(w.1 ^ 2 / 2)) *
            (expEt (w.1 ^ 2 / 2) * expEt (w.1 ^ 2 / 2) * expEt (w.1 ^ 2 / 2)) =
          expEt (w.1 ^ 2) := by
        rw [← expEt_add, ← expEt_add, ← expEt_add]
        congr 1; ring
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
      rw [← mul_assoc]
      have hm : (2 * Real.pi) ^ (2 : ℕ) * (1 / Real.sqrt (2 * Real.pi) * lcstScale 1) = 1 := by
        have hpi : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
        rw [hpi2]
        field_simp [hpi]
      have harg1 : -((0 + w.1 ^ 2 - 2 * 0 * w.1) / 2) = -(w.1 ^ 2 / 2) := by ring
      rw [harg1, mul_one, he_exp]
      congr 1
      calc lcstScale 1 * (1 / 4 * gaussReal (1 / 4) (1 / 4) w *
              (1 / 4 * gaussReal (1 / 4) (1 / 4) w *
                ((2 * Real.pi) ^ 2 * Real.sqrt 1 * 1 ^ (7 / 2 : ℝ)))) *
            (1 / Real.sqrt (2 * Real.pi))
          = ((2 * Real.pi) ^ (2 : ℕ) * (1 / Real.sqrt (2 * Real.pi) * lcstScale 1)) *
              ((1 / 16 : ℝ) * (gaussReal (1 / 4) (1 / 4) w * gaussReal (1 / 4) (1 / 4) w)) := by
                simp only [Real.sqrt_one, Real.one_rpow, mul_one]; ring
        _ = (1 / 16 : ℝ) * gaussReal (1 / 2) (1 / 2) w := by
            rw [hm, one_mul, hg2]
    rw [hrew, integral_smul]
  have hint_lhs : Integrable
      (fun w : SpaceTime ↦ gaussReal (1 / 2) (1 / 2) w • expEt (w.1 ^ 2)) := by
    refine (integrable_gaussReal (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (0 : ℝ) < 1 / 2)).mono' ?_ (.of_forall fun w ↦ ?_)
    · exact ((continuous_gaussReal (1 / 2) (1 / 2)).smul
        (continuous_expEt.comp (continuous_fst.pow 2))).aestronglyMeasurable
    · have hg_nn : 0 ≤ gaussReal (1 / 2) (1 / 2) w := by
        rw [gaussReal_apply]; exact (Real.exp_pos _).le
      have hn : ‖expEt (w.1 ^ 2)‖ = 1 := by
        simpa [staNorm_one] using norm_expEt_mul (w.1 ^ 2) (1 : STA)
      rw [norm_smul, hn, mul_one, Real.norm_of_nonneg hg_nn]
  let trCLM : STA →L[ℝ] ℝ := staTrace.toContinuousLinearMap
  have hlhs_tr : staTrace (twoSidedLcstConv M₁ M₂ f g 0) =
      (1 / 16 : ℝ) * ∫ w : SpaceTime, gaussReal (1 / 2) (1 / 2) w * Real.cos (w.1 ^ 2) := by
    rw [hlhs_eq, map_smul, smul_eq_mul]
    congr 1
    change trCLM (∫ w : SpaceTime, gaussReal (1 / 2) (1 / 2) w • expEt (w.1 ^ 2)) = _
    rw [← trCLM.integral_comp_comm hint_lhs]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    dsimp only [trCLM, LinearMap.coe_toContinuousLinearMap']
    rw [map_smul, smul_eq_mul, staTrace_expEt]
  have hrhs_tr : staTrace (paperTwoSidedConvRhs f g 0) =
      (1 / 16 : ℝ) * ∫ w : SpaceTime, gaussReal (1 / 2) (1 / 2) w := by
    rw [paperTwoSidedConvRhs_apply, eightTermSplitConv_gaussReal_one,
      integral_gaussReal_eq (by norm_num : (0 : ℝ) < 1 / 2)]
    have hg0 : gaussReal (1 / 2) (1 / 2) 0 = 1 := by simp [gaussReal_apply]
    rw [hg0, mul_one, one_mul, map_smul, smul_eq_mul, staTrace_one, mul_one]
    ring
  have hint_cos :
      Integrable (fun w : SpaceTime ↦ gaussReal (1 / 2) (1 / 2) w * Real.cos (w.1 ^ 2)) := by
    have h := trCLM.integrable_comp hint_lhs
    refine h.congr (.of_forall fun w ↦ ?_)
    dsimp only [trCLM, LinearMap.coe_toContinuousLinearMap']
    rw [map_smul, smul_eq_mul, staTrace_expEt]
  have hdiff : 0 < staTrace (paperTwoSidedConvRhs f g 0) -
      staTrace (twoSidedLcstConv M₁ M₂ f g 0) := by
    rw [hrhs_tr, hlhs_tr, ← mul_sub,
      ← integral_sub (integrable_gaussReal (by norm_num) (by norm_num)) hint_cos]
    have hrew : (fun w : SpaceTime ↦
          gaussReal (1 / 2) (1 / 2) w - gaussReal (1 / 2) (1 / 2) w * Real.cos (w.1 ^ 2)) =
        fun w : SpaceTime ↦ gaussReal (1 / 2) (1 / 2) w * (1 - Real.cos (w.1 ^ 2)) := by
      funext w; ring
    rw [hrew]
    exact mul_pos (by norm_num) (integral_gaussReal_mul_one_sub_cos_sq_pos (by norm_num))
  have hne : twoSidedLcstConv M₁ M₂ f g 0 ≠ paperTwoSidedConvRhs f g 0 := by
    intro heq
    have htr := congrArg staTrace heq
    linarith
  exact ⟨ha₁, hd₁, ha₂, hd₂, hb2_sq, hf, hg, hf₂, hg₂, hne⟩

/-! ### 7. Definition 5.1: 1D vs 3D spatial kernel (`\label{df5.1}`, eq. `\ref{eq5.2}`) -/

private theorem inv_sqrt_two_pi_abs_eq {b : ℝ} (hb : b ≠ 0) :
    1 / Real.sqrt (2 * Real.pi * |b|) = (2 * Real.pi * |b|) * lcstScale b := by
  have hpos : 0 < 2 * Real.pi * |b| := mul_pos Real.two_pi_pos (abs_pos.mpr hb)
  rw [lcstScale_def, one_div, Real.sqrt_eq_rpow, ← Real.rpow_neg hpos.le]
  conv_rhs => lhs; rw [← Real.rpow_one (2 * Real.pi * |b|)]
  rw [← Real.rpow_add hpos]
  congr 1
  norm_num

private theorem paperRightKernel_eq_scale_mul {M₂ : SL(2, ℝ)} (hb₂ : M₂ 0 1 ≠ 0)
    (x w : EuclideanSpace ℝ (Fin 3)) :
    paperRightKernel M₂ x w = (2 * Real.pi * |M₂ 0 1|) • rightKernel M₂ x w := by
  rw [paperRightKernel_apply, rightKernel_apply, lcstKernel_apply, smul_smul,
    inv_sqrt_two_pi_abs_eq hb₂]

private theorem paperRightKernelNeg_eq_scale_mul {M₂ : SL(2, ℝ)} (hb₂ : M₂ 0 1 ≠ 0)
    (x w : EuclideanSpace ℝ (Fin 3)) :
    paperRightKernelNeg M₂ x w = (2 * Real.pi * |M₂ 0 1|) • rightKernelNeg M₂ x w := by
  rw [paperRightKernelNeg_apply, rightKernelNeg_apply, lcstKernelNeg_apply, smul_smul,
    inv_sqrt_two_pi_abs_eq hb₂]

/-- **Erratum 7 (`\label{df5.1}`, Definition 5.1, eq. `\ref{eq5.2}`, line 589)**:
in `arXiv:2405.10990v1`, the 3D spatial kernel $\mathcal{K}_{i_3}^{M_2}(\underline{x},
\underline{w})$ in eq. (`\ref{eq5.2}`) carries the 1D prefactor $(2\pi |B_2|)^{-1/2}$ instead of
the 3D normalization $(2\pi |B_2|)^{-3/2}$ (`lcstScale (M₂ 0 1)`). Consequently, on
$M_1 = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$,
$M_2 = \begin{pmatrix} 0 & 2 \\ -1/2 & 0 \end{pmatrix}$, and the unit Gaussian
$h(\boldsymbol{x}) = e^{-x_t^2 - \underline{x}^2}$, applying the literal forward and inverse
two-sided transforms (`paperTwoSidedLcst`, `paperInvTwoSidedLcst`) scales the signal by
$(2\pi |B_2|)^2 = 16\pi^2 \neq 1$, refuting literal Theorem `\ref{thm5.1}` inversion (`eq5.3`). -/
theorem counterexample_df5_1_spatial_kernel_normalization :
    let M₁ : SL(2, ℝ) := ⟨!![0, 1; -1, 0], by rw [Matrix.det_fin_two]; norm_num⟩
    let M₂ : SL(2, ℝ) := ⟨!![0, 2; -1 / 2, 0], by rw [Matrix.det_fin_two]; norm_num⟩
    let h : SpaceTime → STA := fun x ↦ gaussReal 1 1 x • (1 : STA)
    Continuous h ∧ Integrable h ∧ MemLp h 2 volume ∧
      Integrable (twoSidedLcst M₁ M₂ h) ∧ Integrable (paperTwoSidedLcst M₁ M₂ h) ∧
      paperInvTwoSidedLcst M₁ M₂ (paperTwoSidedLcst M₁ M₂ h) 0 =
        ((2 * Real.pi * |M₂ 0 1|) ^ (2 : ℕ)) • h 0 ∧
      paperInvTwoSidedLcst M₁ M₂ (paperTwoSidedLcst M₁ M₂ h) 0 ≠ h 0 := by
  intro M₁ M₂ h
  have hb₁ : M₁ 0 1 ≠ 0 := by simp [M₁]
  have hb₂ : M₂ 0 1 ≠ 0 := by simp [M₂]
  have hh_cont : Continuous h :=
    (continuous_gaussReal 1 1).smul (continuous_const : Continuous fun _ : SpaceTime ↦ (1 : STA))
  have hh_int : Integrable h := integrable_gaussReal_smul one_pos one_pos (1 : STA)
  have hh₂ : MemLp h 2 volume := memLp_gaussReal_two one_pos one_pos (1 : STA)
  have hL_int : Integrable (twoSidedLcst M₁ M₂ h) := integrable_twoSidedLcst_gaussReal_one hb₁ hb₂ 1
  have hfwd : ∀ w : SpaceTime,
      paperTwoSidedLcst M₁ M₂ h w = (2 * Real.pi * |M₂ 0 1|) • twoSidedLcst M₁ M₂ h w := by
    intro w
    rw [paperTwoSidedLcst_apply, twoSidedLcst_apply]
    have hrew : (fun x : SpaceTime ↦ leftKernel M₁ w.1 x.1 * h x * paperRightKernel M₂ x.2 w.2) =
        fun x : SpaceTime ↦
          (2 * Real.pi * |M₂ 0 1|) • (leftKernel M₁ w.1 x.1 * h x * rightKernel M₂ x.2 w.2) := by
      funext x
      rw [paperRightKernel_eq_scale_mul hb₂, mul_smul_comm]
    rw [hrew, integral_smul]
  have hpL_int : Integrable (paperTwoSidedLcst M₁ M₂ h) :=
    (hL_int.smul (2 * Real.pi * |M₂ 0 1|)).congr (.of_forall fun w ↦ (hfwd w).symm)
  have hinv_eq : paperInvTwoSidedLcst M₁ M₂ (paperTwoSidedLcst M₁ M₂ h) 0 =
      ((2 * Real.pi * |M₂ 0 1|) ^ (2 : ℕ)) • invTwoSidedLcst M₁ M₂ (twoSidedLcst M₁ M₂ h) 0 := by
    rw [paperInvTwoSidedLcst_apply, invTwoSidedLcst_apply]
    have hrew : (fun w : SpaceTime ↦ leftKernelNeg M₁ w.1 (0 : SpaceTime).1 *
          paperTwoSidedLcst M₁ M₂ h w * paperRightKernelNeg M₂ (0 : SpaceTime).2 w.2) =
        fun w : SpaceTime ↦ ((2 * Real.pi * |M₂ 0 1|) ^ (2 : ℕ)) •
          (leftKernelNeg M₁ w.1 (0 : SpaceTime).1 * twoSidedLcst M₁ M₂ h w *
            rightKernelNeg M₂ (0 : SpaceTime).2 w.2) := by
      funext w
      rw [hfwd w, paperRightKernelNeg_eq_scale_mul hb₂]
      simp only [mul_smul_comm, smul_mul_assoc, smul_smul, ← sq]
    rw [hrew, integral_smul]
  rw [hinv_eq, twoSidedLcst_inversion hb₁ hb₂ hh_cont hh_int hL_int 0]
  have hh0 : h 0 = 1 := by simp [h, gaussReal_apply]
  have hgt : 1 < (2 * Real.pi * |M₂ 0 1|) ^ (2 : ℕ) := by
    have hm2 : |M₂ 0 1| = 2 := by simp [M₂]
    rw [hm2]
    have hpi : 3 < Real.pi := Real.pi_gt_three
    nlinarith
  have hne : ((2 * Real.pi * |M₂ 0 1|) ^ (2 : ℕ)) • h 0 ≠ h 0 := by
    intro heq
    have htr := congrArg staTrace heq
    rw [hh0, map_smul, smul_eq_mul, staTrace_one, mul_one] at htr
    linarith
  exact ⟨hh_cont, hh_int, hh₂, hL_int, hpL_int, rfl, hne⟩

end Papers.arxiv_2405_10990
