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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

/-!
# Joint Non-Vacuity Witnesses for Two-Sided LCST Convolution Decompositions

This module proves that all integrability and slice-Fourier hypotheses of
`twoSidedLcstConv_eq_eight_chirped_stConv` (general $A_1, A_2 \neq 0$) and
`twoSidedLcstConv_eq_eight_stConv_of_zero_diag` ($A_1 = D_1 = A_2 = D_2 = 0$, eq. `\ref{eq5.8}`)
are jointly satisfied on non-commuting $C\ell_{3,1}$ Gaussian signals with non-vanishing outputs:

* `Papers.arxiv_2405_10990.nonvacuity_twoSidedLcstConv_eq_eight_chirped_stConv`: Theorem
  `\ref{thm5.2}` (chirped eight-term decomposition).
* `Papers.arxiv_2405_10990.nonvacuity_twoSidedLcstConv_eq_eight_stConv_of_zero_diag`: Theorem
  `\ref{thm5.2}` (zero-diagonal specialization).
-/

public section

namespace Papers.arxiv_2405_10990

open MeasureTheory Complex
open scoped RealInnerProductSpace FourierTransform MatrixGroups

/-! ### Private Trace Perturbation Estimate for Chirped Gaussian Convolutions -/

private noncomputable instance instContinuousMulSTA : ContinuousMul STA := by
  let _ : NormedSpace ℝ STA := instInnerProductSpaceSTA.toNormedSpace
  have _ : FiniteDimensional ℝ STA := Module.finite_of_finrank_pos (by simp [finrank_sta])
  let m : STA →L[ℝ] STA →L[ℝ] STA := LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ (LinearMap.mul ℝ STA x).toContinuousLinearMap
      map_add' := fun x y ↦ by ext z; simp
      map_smul' := fun r x ↦ by ext z; simp }
  exact ⟨m.continuous₂⟩

private theorem chirped_term_trace_diff_quad (cₜ cₛ : ℝ)
    (hcₜ : |cₜ| ≤ 1 / 1000) (hcₛ : |cₛ| ≤ 1 / 1000)
    (s₁ s₂ s₃ : Bool) (σt σs : ℝ) (hσt : σt ^ 2 = 1) (hσs : σs ^ 2 = 1) :
    let u₁ : STA := (2 : ℝ) • (1 : STA) + eₜ
    let u₂ : STA := (2 : ℝ) • (1 : STA) + e₁
    let f : SpaceTime → STA := fun y ↦ gaussReal 1 1 y • u₁
    let g : SpaceTime → STA := fun z ↦ gaussReal 1 1 z • u₂
    |staTrace (∫ y : SpaceTime, expEt (cₜ * y.1 ^ 2 + cₛ * ‖y.2‖ ^ 2) *
        (if s₃ then splitPlus else splitMinus)
          ((if s₁ then splitPlus else splitMinus) (f y) *
            (if s₂ then splitPlus else splitMinus) (g (σt • y.1, σs • y.2)))) -
      staTrace ((if s₃ then splitPlus else splitMinus)
        (∫ y : SpaceTime, (if s₁ then splitPlus else splitMinus) (f y) *
          (if s₂ then splitPlus else splitMinus) (g (σt • y.1, σs • y.2))))| ≤
      (18 / 1000 : ℝ) * Real.pi ^ 2 := by
  intro u₁ u₂ f g
  let v : STA := (if s₃ then splitPlus else splitMinus)
    ((if s₁ then splitPlus else splitMinus) u₁ * (if s₂ then splitPlus else splitMinus) u₂)
  let θ : SpaceTime → ℝ := fun y ↦ cₜ * y.1 ^ 2 + cₛ * ‖y.2‖ ^ 2
  have hθ_cont : Continuous θ := by fun_prop
  have hθ_bdd : ∀ y : SpaceTime, |θ y| ≤ (1 / 1000 : ℝ) * (y.1 ^ 2 + ‖y.2‖ ^ 2) := by
    intro y
    dsimp only [θ]
    rw [abs_le] at hcₜ hcₛ ⊢
    constructor <;> nlinarith [sq_nonneg y.1, sq_nonneg (‖y.2‖)]
  have hg_sym : ∀ y : SpaceTime, gaussReal 1 1 (σt • y.1, σs • y.2) = gaussReal 1 1 y := by
    intro y
    rw [gaussReal_apply, gaussReal_apply, smul_eq_mul, mul_pow, hσt, one_mul, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs, hσs, one_mul]
  have hprod_eq : ∀ y : SpaceTime,
      (if s₁ then splitPlus else splitMinus) (f y) *
        (if s₂ then splitPlus else splitMinus) (g (σt • y.1, σs • y.2)) =
      gaussReal 2 2 y •
        ((if s₁ then splitPlus else splitMinus) u₁ *
          (if s₂ then splitPlus else splitMinus) u₂) := by
    intro y
    dsimp only [f, g]
    rw [sgnSplit_smul s₁, sgnSplit_smul s₂, hg_sym y, smul_mul_smul_comm]
    congr 1
    simp only [gaussReal_apply, ← Real.exp_add]
    congr 1
    ring
  have hbase_int : Integrable (fun y : SpaceTime ↦ gaussReal 2 2 y • v) :=
    integrable_gaussReal_smul (by norm_num) (by norm_num) v
  have hchirp_int : Integrable (fun y : SpaceTime ↦ expEt (θ y) * (gaussReal 2 2 y • v)) := by
    refine hbase_int.norm.mono' ?_ (.of_forall fun y ↦ le_of_eq (norm_expEt_mul _ _))
    have hc : Continuous (fun y : SpaceTime ↦ expEt (θ y)) := continuous_expEt.comp hθ_cont
    exact hc.aestronglyMeasurable.mul hbase_int.aestronglyMeasurable
  have h1_eq : (fun y : SpaceTime ↦ expEt (θ y) * (if s₃ then splitPlus else splitMinus)
        ((if s₁ then splitPlus else splitMinus) (f y) *
          (if s₂ then splitPlus else splitMinus) (g (σt • y.1, σs • y.2)))) =
      fun y ↦ expEt (θ y) * (gaussReal 2 2 y • v) := by
    funext y; rw [hprod_eq y, sgnSplit_smul s₃]
  have h2_eq : (if s₃ then splitPlus else splitMinus)
        (∫ y : SpaceTime, (if s₁ then splitPlus else splitMinus) (f y) *
          (if s₂ then splitPlus else splitMinus) (g (σt • y.1, σs • y.2))) =
      ∫ y : SpaceTime, gaussReal 2 2 y • v := by
    have hint0 : Integrable (fun y : SpaceTime ↦
        (if s₁ then splitPlus else splitMinus) (f y) *
          (if s₂ then splitPlus else splitMinus) (g (σt • y.1, σs • y.2))) := by
      simp_rw [hprod_eq]
      exact integrable_gaussReal_smul (by norm_num) (by norm_num) _
    rw [sgnSplit_apply, ← (sgnSplitCLM s₃).integral_comp_comm hint0]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    rw [← sgnSplit_apply, hprod_eq y, sgnSplit_smul s₃]
  change |staTrace (∫ y : SpaceTime, expEt (θ y) * (if s₃ then splitPlus else splitMinus)
      ((if s₁ then splitPlus else splitMinus) (f y) *
        (if s₂ then splitPlus else splitMinus) (g (σt • y.1, σs • y.2)))) -
    staTrace ((if s₃ then splitPlus else splitMinus)
      (∫ y : SpaceTime, (if s₁ then splitPlus else splitMinus) (f y) *
        (if s₂ then splitPlus else splitMinus) (g (σt • y.1, σs • y.2))))| ≤ _
  rw [h1_eq, h2_eq]
  let trCLM : STA →L[ℝ] ℝ := staTrace.toContinuousLinearMap
  have hsub_int : Integrable (fun y : SpaceTime ↦
      expEt (θ y) * (gaussReal 2 2 y • v) - gaussReal 2 2 y • v) := hchirp_int.sub hbase_int
  have htr_comm : staTrace (∫ y : SpaceTime, expEt (θ y) * (gaussReal 2 2 y • v)) -
      staTrace (∫ y : SpaceTime, gaussReal 2 2 y • v) =
      ∫ y : SpaceTime, staTrace ((expEt (θ y) - 1) * (gaussReal 2 2 y • v)) := by
    rw [← map_sub, ← integral_sub hchirp_int hbase_int]
    change trCLM (∫ y : SpaceTime, _) = _
    rw [← trCLM.integral_comp_comm hsub_int]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only [trCLM, LinearMap.coe_toContinuousLinearMap']
    rw [sub_mul, one_mul]
  rw [htr_comm]
  have hbound : ∀ y : SpaceTime,
      ‖staTrace ((expEt (θ y) - 1) * (gaussReal 2 2 y • v))‖ ≤
        (18 / 1000 : ℝ) * gaussReal 1 1 y := by
    intro y
    have hpt : staTrace ((expEt (θ y) - 1) * (gaussReal 2 2 y • v)) =
        ((Real.cos (θ y) - 1) * staTrace v + Real.sin (θ y) * staTrace (eₜ * v)) *
          gaussReal 2 2 y := by
      have hex : expEt (θ y) - 1 = (Real.cos (θ y) - 1) • (1 : STA) + Real.sin (θ y) • eₜ := by
        rw [expEt_def]; module
      rw [hex, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, mul_smul_comm,
        map_add, map_smul, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, smul_eq_mul]
      ring
    have hcos : |Real.cos (θ y) - 1| ≤ |θ y| := by
      have hlip := Real.abs_cos_sub_cos_le (θ y) 0
      simpa using hlip
    have hsin : |Real.sin (θ y)| ≤ |θ y| := Real.abs_sin_le_abs
    have hv_le : ‖v‖ ≤ 9 := norm_signedSplit_u₁_mul_u₂ s₁ s₂ s₃
    have htr1 : |staTrace v| ≤ 9 := (abs_staTrace_le_norm v).trans hv_le
    have htr2 : |staTrace (eₜ * v)| ≤ 9 := (abs_staTrace_eₜ_mul_le_norm v).trans hv_le
    have hg2_nn : 0 ≤ gaussReal 2 2 y := by rw [gaussReal_apply]; exact (Real.exp_pos _).le
    have hexp_bound : (y.1 ^ 2 + ‖y.2‖ ^ 2) * gaussReal 2 2 y ≤ gaussReal 1 1 y := by
      have hs : y.1 ^ 2 + ‖y.2‖ ^ 2 ≤ Real.exp (y.1 ^ 2 + ‖y.2‖ ^ 2) := by
        linarith [Real.add_one_le_exp (y.1 ^ 2 + ‖y.2‖ ^ 2)]
      rw [gaussReal_apply, gaussReal_apply]
      calc (y.1 ^ 2 + ‖y.2‖ ^ 2) * Real.exp (-2 * y.1 ^ 2 - 2 * ‖y.2‖ ^ 2)
          ≤ Real.exp (y.1 ^ 2 + ‖y.2‖ ^ 2) * Real.exp (-2 * y.1 ^ 2 - 2 * ‖y.2‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le
        _ = Real.exp (-1 * y.1 ^ 2 - 1 * ‖y.2‖ ^ 2) := by
            rw [← Real.exp_add]; congr 1; ring
    rw [Real.norm_eq_abs, hpt, abs_mul, abs_of_nonneg hg2_nn]
    calc |(Real.cos (θ y) - 1) * staTrace v + Real.sin (θ y) * staTrace (eₜ * v)| * gaussReal 2 2 y
        ≤ (|Real.cos (θ y) - 1| * |staTrace v| + |Real.sin (θ y)| * |staTrace (eₜ * v)|) *
            gaussReal 2 2 y := by
          gcongr; exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
      _ ≤ (|θ y| * 9 + |θ y| * 9) * gaussReal 2 2 y := by gcongr
      _ = 18 * (|θ y| * gaussReal 2 2 y) := by ring
      _ ≤ 18 * (((1 / 1000 : ℝ) * (y.1 ^ 2 + ‖y.2‖ ^ 2)) * gaussReal 2 2 y) := by
          gcongr; exact hθ_bdd y
      _ = (18 / 1000 : ℝ) * ((y.1 ^ 2 + ‖y.2‖ ^ 2) * gaussReal 2 2 y) := by ring
      _ ≤ (18 / 1000 : ℝ) * gaussReal 1 1 y := by gcongr
  have hsub_int2 : Integrable (fun y : SpaceTime ↦
      (expEt (θ y) - 1) * (gaussReal 2 2 y • v)) :=
    hsub_int.congr (.of_forall fun y ↦ by dsimp only; rw [sub_mul, one_mul])
  have hint_tr : Integrable (fun y : SpaceTime ↦
      staTrace ((expEt (θ y) - 1) * (gaussReal 2 2 y • v))) :=
    trCLM.integrable_comp hsub_int2
  have hmaj : Integrable (fun y : SpaceTime ↦ (18 / 1000 : ℝ) * gaussReal 1 1 y) :=
    (integrable_gaussReal one_pos one_pos).const_mul _
  calc |∫ y : SpaceTime, staTrace ((expEt (θ y) - 1) * (gaussReal 2 2 y • v))|
      ≤ ∫ y : SpaceTime, ‖staTrace ((expEt (θ y) - 1) * (gaussReal 2 2 y • v))‖ := by
        rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
    _ ≤ ∫ y : SpaceTime, (18 / 1000 : ℝ) * gaussReal 1 1 y :=
        integral_mono hint_tr.norm hmaj hbound
    _ = (18 / 1000 : ℝ) * Real.pi ^ 2 := by
        rw [integral_const_mul, integral_gaussReal_one_one]

/-! ### Main Joint Non-Vacuity Theorems (Two-Sided LCST Convolutions) -/

/-- **Joint non-vacuity for Theorem `\ref{thm5.2}` (general chirped decomposition)**:
on $M_1 = \begin{pmatrix} 1/1000 & 1 \\ -1 & 0 \end{pmatrix}$ and
$M_2 = \begin{pmatrix} 1/1000 & 2 \\ -1/2 & 0 \end{pmatrix}$ ($A_1, A_2 \neq 0$, $D_1 = D_2 = 0$),
the non-commuting Gaussians $f(\boldsymbol{y}) = e^{-y_t^2 - \underline{y}^2}(2 + e_t)$ and
$g(\boldsymbol{z}) = e^{-z_t^2 - \underline{z}^2}(2 + e_1)$ satisfy all hypotheses of
`twoSidedLcstConv_eq_eight_chirped_stConv`, with strictly positive output trace
$\mathrm{Tr}(f \star_N g)(0) \ge 4 \cdot \frac{856}{1000} \pi^2 > 0$. -/
theorem nonvacuity_twoSidedLcstConv_eq_eight_chirped_stConv :
    let M₁ : SL(2, ℝ) := ⟨!![1 / 1000, 1; -1, 0], by rw [Matrix.det_fin_two]; norm_num⟩
    let M₂ : SL(2, ℝ) := ⟨!![1 / 1000, 2; -1 / 2, 0], by rw [Matrix.det_fin_two]; norm_num⟩
    let u₁ : STA := (2 : ℝ) • (1 : STA) + eₜ
    let u₂ : STA := (2 : ℝ) • (1 : STA) + e₁
    let f : SpaceTime → STA := fun y ↦ gaussReal 1 1 y • u₁
    let g : SpaceTime → STA := fun z ↦ gaussReal 1 1 z • u₂
    let x : SpaceTime := 0
    M₁ 0 1 ≠ 0 ∧ M₂ 0 1 ≠ 0 ∧ M₁ 0 0 ≠ 0 ∧ M₂ 0 0 ≠ 0 ∧ M₁ 1 1 = 0 ∧ M₂ 1 1 = 0 ∧
      ¬Commute u₁ u₂ ∧ ¬Commute u₁ i₃ ∧ ¬Commute u₂ eₜ ∧
      Continuous g ∧ Integrable f ∧ Integrable g ∧
      (∀ s₁ s₂ s₃ : Bool, Integrable (fun p : SpaceTime × SpaceTime ↦
        ∫ z : SpaceTime, (if s₃ then splitPlus else splitMinus)
          (lambdaEt M₁ M₂ p.1 * leftKernelNeg M₁ p.1.1 x.1 *
            leftKernel M₁ p.1.1 p.2.1 * (if s₁ then splitPlus else splitMinus) (f p.2) *
            rightKernel M₂ p.2.2 p.1.2 * leftKernel M₁ p.1.1 z.1 *
            (if s₂ then splitPlus else splitMinus) (g z) * rightKernel M₂ z.2 p.1.2 *
            rightKernelNeg M₂ x.2 p.1.2)) (volume.prod volume)) ∧
      (∀ s₁ s₂ s₃ : Bool, ∀ y : SpaceTime, Integrable (sft (fun z' : SpaceTime ↦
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
              (if s₂ then splitPlus else splitMinus) (g z))))) ∧
      (twoSidedLcstConv M₁ M₂ f g x =
        (|M₂ 0 1| ^ (2 : ℕ)) •
          (let xRefl : SpaceTime := (x.1, -x.2)
           (∫ y : SpaceTime,
              let z : SpaceTime := x - y
              expEt (M₁ 0 0 / (2 * M₁ 0 1) * (y.1 ^ 2 - x.1 ^ 2 + z.1 ^ 2) +
                M₂ 0 0 / (2 * M₂ 0 1) * (‖x.2‖ ^ 2 - ‖y.2‖ ^ 2 - ‖z.2‖ ^ 2)) *
                splitPlus (splitPlus (f y) * splitPlus (g z))) +
           (∫ y : SpaceTime,
              let z : SpaceTime := (-(xRefl.1 - y.1), -(xRefl.2 - y.2))
              expEt (M₁ 0 0 / (2 * M₁ 0 1) * (y.1 ^ 2 - x.1 ^ 2 - z.1 ^ 2) +
                M₂ 0 0 / (2 * M₂ 0 1) * (-‖x.2‖ ^ 2 - ‖y.2‖ ^ 2 + ‖z.2‖ ^ 2)) *
                splitMinus (splitPlus (f y) *
                  reflectST 1 1 (fun u ↦ splitPlus (g u)) (xRefl - y))) +
           (∫ y : SpaceTime,
              let z : SpaceTime := (-(x.1 - y.1), x.2 - y.2)
              expEt (M₁ 0 0 / (2 * M₁ 0 1) * (y.1 ^ 2 - x.1 ^ 2 - z.1 ^ 2) +
                M₂ 0 0 / (2 * M₂ 0 1) * (‖x.2‖ ^ 2 - ‖y.2‖ ^ 2 - ‖z.2‖ ^ 2)) *
                splitPlus (splitPlus (f y) *
                  reflectST 1 0 (fun u ↦ splitMinus (g u)) (x - y))) +
           (∫ y : SpaceTime,
              let z : SpaceTime := (xRefl.1 - y.1, -(xRefl.2 - y.2))
              expEt (M₁ 0 0 / (2 * M₁ 0 1) * (y.1 ^ 2 - x.1 ^ 2 + z.1 ^ 2) +
                M₂ 0 0 / (2 * M₂ 0 1) * (-‖x.2‖ ^ 2 - ‖y.2‖ ^ 2 + ‖z.2‖ ^ 2)) *
                splitMinus (splitPlus (f y) *
                  reflectST 0 1 (fun u ↦ splitMinus (g u)) (xRefl - y))) +
           (∫ y : SpaceTime,
              let z : SpaceTime := (xRefl.1 - y.1, -(xRefl.2 - y.2))
              expEt (M₁ 0 0 / (2 * M₁ 0 1) * (y.1 ^ 2 - x.1 ^ 2 + z.1 ^ 2) +
                M₂ 0 0 / (2 * M₂ 0 1) * (‖x.2‖ ^ 2 + ‖y.2‖ ^ 2 - ‖z.2‖ ^ 2)) *
                splitPlus (splitMinus (f y) *
                  reflectST 0 1 (fun u ↦ splitPlus (g u)) (xRefl - y))) +
           (∫ y : SpaceTime,
              let z : SpaceTime := (-(x.1 - y.1), x.2 - y.2)
              expEt (M₁ 0 0 / (2 * M₁ 0 1) * (y.1 ^ 2 - x.1 ^ 2 - z.1 ^ 2) +
                M₂ 0 0 / (2 * M₂ 0 1) * (-‖x.2‖ ^ 2 + ‖y.2‖ ^ 2 + ‖z.2‖ ^ 2)) *
                splitMinus (splitMinus (f y) *
                  reflectST 1 0 (fun u ↦ splitPlus (g u)) (x - y))) +
           (∫ y : SpaceTime,
              let z : SpaceTime := (-(xRefl.1 - y.1), -(xRefl.2 - y.2))
              expEt (M₁ 0 0 / (2 * M₁ 0 1) * (y.1 ^ 2 - x.1 ^ 2 - z.1 ^ 2) +
                M₂ 0 0 / (2 * M₂ 0 1) * (‖x.2‖ ^ 2 + ‖y.2‖ ^ 2 - ‖z.2‖ ^ 2)) *
                splitPlus (splitMinus (f y) *
                  reflectST 1 1 (fun u ↦ splitMinus (g u)) (xRefl - y))) +
           (∫ y : SpaceTime,
              let z : SpaceTime := x - y
              expEt (M₁ 0 0 / (2 * M₁ 0 1) * (y.1 ^ 2 - x.1 ^ 2 + z.1 ^ 2) +
                M₂ 0 0 / (2 * M₂ 0 1) * (-‖x.2‖ ^ 2 + ‖y.2‖ ^ 2 + ‖z.2‖ ^ 2)) *
                splitMinus (splitMinus (f y) * splitMinus (g z))))) ∧
      twoSidedLcstConv M₁ M₂ f g x ≠ 0 := by
  intro M₁ M₂ u₁ u₂ f g x
  have hb₁ : M₁ 0 1 ≠ 0 := by simp [M₁]
  have hb₂ : M₂ 0 1 ≠ 0 := by simp [M₂]
  have ha₁ : M₁ 0 0 ≠ 0 := by simp [M₁]
  have ha₂ : M₂ 0 0 ≠ 0 := by simp [M₂]
  have hd₁ : M₁ 1 1 = 0 := by simp [M₁]
  have hd₂ : M₂ 1 1 = 0 := by simp [M₂]
  have hbase := nonvacuity_mustardConv_eq_eight_stConv
  have hnc12 : ¬Commute u₁ u₂ := hbase.1
  have hnc1i : ¬Commute u₁ i₃ := hbase.2.1
  have hnc2t : ¬Commute u₂ eₜ := hbase.2.2.1
  have hg_cont : Continuous g := (continuous_gaussReal 1 1).smul continuous_const
  have hf : Integrable f := integrable_gaussReal_smul one_pos one_pos u₁
  have hg : Integrable g := integrable_gaussReal_smul one_pos one_pos u₂
  have hwy := twoSided_hwy_int_of_gauss hb₁ hb₂ u₁ u₂ x
  have hsft := twoSided_hsft_slice_of_gauss M₁ M₂ u₁ u₂ x
  have hthm := twoSidedLcstConv_eq_eight_chirped_stConv hb₁ hb₂ hd₁ hd₂ hg_cont hf hg x hwy hsft
  have hne : twoSidedLcstConv M₁ M₂ f g x ≠ 0 := by
    have hm1a : M₁ 0 0 / (2 * M₁ 0 1) = 1 / 2000 := by simp [M₁]; norm_num
    have hm2a : M₂ 0 0 / (2 * M₂ 0 1) = 1 / 4000 := by simp [M₂]; norm_num
    have hb2_sq : |M₂ 0 1| ^ (2 : ℕ) = 4 := by simp [M₂]; norm_num
    have h8_val : staTrace (eightTermSplitConv f g 0) = Real.pi ^ 2 := by
      rw [eightTermSplitConv_gaussReal_one]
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
    have hd1 := chirped_term_trace_diff_quad (1 / 1000) (-1 / 2000)
      (by norm_num) (by norm_num) true true true (-1) (-1) (by norm_num) (by norm_num)
    have hd2 := chirped_term_trace_diff_quad 0 0
      (by norm_num) (by norm_num) true true false 1 1 (by norm_num) (by norm_num)
    have hd3 := chirped_term_trace_diff_quad 0 (-1 / 2000)
      (by norm_num) (by norm_num) true false true 1 (-1) (by norm_num) (by norm_num)
    have hd4 := chirped_term_trace_diff_quad (1 / 1000) 0
      (by norm_num) (by norm_num) true false false (-1) 1 (by norm_num) (by norm_num)
    have hd5 := chirped_term_trace_diff_quad (1 / 1000) 0
      (by norm_num) (by norm_num) false true true (-1) 1 (by norm_num) (by norm_num)
    have hd6 := chirped_term_trace_diff_quad 0 (1 / 2000)
      (by norm_num) (by norm_num) false true false 1 (-1) (by norm_num) (by norm_num)
    have hd7 := chirped_term_trace_diff_quad 0 0
      (by norm_num) (by norm_num) false false true 1 1 (by norm_num) (by norm_num)
    have hd8 := chirped_term_trace_diff_quad (1 / 1000) (1 / 2000)
      (by norm_num) (by norm_num) false false false (-1) (-1) (by norm_num) (by norm_num)
    have hx1 : x.1 = 0 := rfl
    have hx2 : x.2 = 0 := rfl
    have he1 : (∫ y : SpaceTime, expEt (M₁ 0 0 / (2 * M₁ 0 1) *
        (y.1 ^ 2 - x.1 ^ 2 + (x - y).1 ^ 2) +
        M₂ 0 0 / (2 * M₂ 0 1) * (‖x.2‖ ^ 2 - ‖y.2‖ ^ 2 - ‖(x - y).2‖ ^ 2)) *
        splitPlus (splitPlus (f y) * splitPlus (g (x - y)))) =
        ∫ y : SpaceTime, expEt ((1 / 1000 : ℝ) * y.1 ^ 2 + (-1 / 2000 : ℝ) * ‖y.2‖ ^ 2) *
          (splitPlus (splitPlus (f y) * splitPlus (g ((-1 : ℝ) • y.1, (-1 : ℝ) • y.2)))) := by
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only
      have hxy : x - y = ((-1 : ℝ) • y.1, (-1 : ℝ) • y.2) := by ext <;> simp [x]
      rw [hxy, hm1a, hm2a, hx1, hx2]
      simp only [zero_pow two_ne_zero, norm_zero, neg_smul, one_smul, neg_sq, norm_neg]
      congr 2; ring
    have he2 : (∫ y : SpaceTime, expEt (M₁ 0 0 / (2 * M₁ 0 1) *
        (y.1 ^ 2 - x.1 ^ 2 - (-((x.1, -x.2).1 - y.1)) ^ 2) + M₂ 0 0 / (2 * M₂ 0 1) *
        (-‖x.2‖ ^ 2 - ‖y.2‖ ^ 2 + ‖-((x.1, -x.2).2 - y.2)‖ ^ 2)) *
        splitMinus (splitPlus (f y) * reflectST 1 1 (fun u ↦ splitPlus (g u)) ((x.1, -x.2) - y))) =
        ∫ y : SpaceTime, expEt ((0 : ℝ) * y.1 ^ 2 + (0 : ℝ) * ‖y.2‖ ^ 2) *
          (splitMinus (splitPlus (f y) * splitPlus (g ((1 : ℝ) • y.1, (1 : ℝ) • y.2)))) := by
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only
      have hxr : (x.1, -x.2) - y = (-y.1, -y.2) := by ext <;> simp [x]
      rw [reflectST_apply, hxr, hm1a, hm2a, hx1, hx2]
      simp only [zero_sub, neg_zero, neg_neg, zero_pow two_ne_zero, norm_zero, one_smul,
        one_ne_zero, ite_false]
      congr 2; ring
    have he3 : (∫ y : SpaceTime, expEt (M₁ 0 0 / (2 * M₁ 0 1) *
        (y.1 ^ 2 - x.1 ^ 2 - (-(x.1 - y.1)) ^ 2) + M₂ 0 0 / (2 * M₂ 0 1) *
        (‖x.2‖ ^ 2 - ‖y.2‖ ^ 2 - ‖x.2 - y.2‖ ^ 2)) *
        splitPlus (splitPlus (f y) * reflectST 1 0 (fun u ↦ splitMinus (g u)) (x - y))) =
        ∫ y : SpaceTime, expEt ((0 : ℝ) * y.1 ^ 2 + (-1 / 2000 : ℝ) * ‖y.2‖ ^ 2) *
          (splitPlus (splitPlus (f y) * splitMinus (g ((1 : ℝ) • y.1, (-1 : ℝ) • y.2)))) := by
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only
      have hxy : x - y = (-y.1, -y.2) := by ext <;> simp [x]
      rw [reflectST_apply, hxy, hm1a, hm2a, hx1, hx2]
      simp only [zero_sub, neg_neg, norm_neg, zero_pow two_ne_zero, norm_zero, one_smul, neg_smul,
        one_ne_zero, ite_true, ite_false]
      congr 2; ring
    have he4 : (∫ y : SpaceTime, expEt (M₁ 0 0 / (2 * M₁ 0 1) *
        (y.1 ^ 2 - x.1 ^ 2 + ((x.1, -x.2).1 - y.1) ^ 2) + M₂ 0 0 / (2 * M₂ 0 1) *
        (-‖x.2‖ ^ 2 - ‖y.2‖ ^ 2 + ‖-((x.1, -x.2).2 - y.2)‖ ^ 2)) *
        splitMinus (splitPlus (f y) * reflectST 0 1 (fun u ↦ splitMinus (g u)) ((x.1, -x.2) - y))) =
        ∫ y : SpaceTime, expEt ((1 / 1000 : ℝ) * y.1 ^ 2 + (0 : ℝ) * ‖y.2‖ ^ 2) *
          (splitMinus (splitPlus (f y) * splitMinus (g ((-1 : ℝ) • y.1, (1 : ℝ) • y.2)))) := by
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only
      have hxr : (x.1, -x.2) - y = (-y.1, -y.2) := by ext <;> simp [x]
      rw [reflectST_apply, hxr, hm1a, hm2a, hx1, hx2]
      simp only [zero_sub, neg_zero, neg_neg, neg_sq, zero_pow two_ne_zero, norm_zero, one_smul,
        neg_smul, one_ne_zero, ite_true, ite_false]
      congr 2; ring
    have he5 : (∫ y : SpaceTime, expEt (M₁ 0 0 / (2 * M₁ 0 1) *
        (y.1 ^ 2 - x.1 ^ 2 + ((x.1, -x.2).1 - y.1) ^ 2) + M₂ 0 0 / (2 * M₂ 0 1) *
        (‖x.2‖ ^ 2 + ‖y.2‖ ^ 2 - ‖-((x.1, -x.2).2 - y.2)‖ ^ 2)) *
        splitPlus (splitMinus (f y) * reflectST 0 1 (fun u ↦ splitPlus (g u)) ((x.1, -x.2) - y))) =
        ∫ y : SpaceTime, expEt ((1 / 1000 : ℝ) * y.1 ^ 2 + (0 : ℝ) * ‖y.2‖ ^ 2) *
          (splitPlus (splitMinus (f y) * splitPlus (g ((-1 : ℝ) • y.1, (1 : ℝ) • y.2)))) := by
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only
      have hxr : (x.1, -x.2) - y = (-y.1, -y.2) := by ext <;> simp [x]
      rw [reflectST_apply, hxr, hm1a, hm2a, hx1, hx2]
      simp only [zero_sub, neg_zero, neg_neg, neg_sq, zero_pow two_ne_zero, norm_zero, one_smul,
        neg_smul, one_ne_zero, ite_true, ite_false]
      congr 2; ring
    have he6 : (∫ y : SpaceTime, expEt (M₁ 0 0 / (2 * M₁ 0 1) *
        (y.1 ^ 2 - x.1 ^ 2 - (-(x.1 - y.1)) ^ 2) + M₂ 0 0 / (2 * M₂ 0 1) *
        (-‖x.2‖ ^ 2 + ‖y.2‖ ^ 2 + ‖x.2 - y.2‖ ^ 2)) *
        splitMinus (splitMinus (f y) * reflectST 1 0 (fun u ↦ splitPlus (g u)) (x - y))) =
        ∫ y : SpaceTime, expEt ((0 : ℝ) * y.1 ^ 2 + (1 / 2000 : ℝ) * ‖y.2‖ ^ 2) *
          (splitMinus (splitMinus (f y) * splitPlus (g ((1 : ℝ) • y.1, (-1 : ℝ) • y.2)))) := by
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only
      have hxy : x - y = (-y.1, -y.2) := by ext <;> simp [x]
      rw [reflectST_apply, hxy, hm1a, hm2a, hx1, hx2]
      simp only [zero_sub, neg_neg, norm_neg, zero_pow two_ne_zero, norm_zero, one_smul, neg_smul,
        one_ne_zero, ite_true, ite_false]
      congr 2; ring
    have he7 : (∫ y : SpaceTime, expEt (M₁ 0 0 / (2 * M₁ 0 1) *
        (y.1 ^ 2 - x.1 ^ 2 - (-((x.1, -x.2).1 - y.1)) ^ 2) + M₂ 0 0 / (2 * M₂ 0 1) *
        (‖x.2‖ ^ 2 + ‖y.2‖ ^ 2 - ‖-((x.1, -x.2).2 - y.2)‖ ^ 2)) *
        splitPlus (splitMinus (f y) * reflectST 1 1 (fun u ↦ splitMinus (g u)) ((x.1, -x.2) - y))) =
        ∫ y : SpaceTime, expEt ((0 : ℝ) * y.1 ^ 2 + (0 : ℝ) * ‖y.2‖ ^ 2) *
          (splitPlus (splitMinus (f y) * splitMinus (g ((1 : ℝ) • y.1, (1 : ℝ) • y.2)))) := by
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only
      have hxr : (x.1, -x.2) - y = (-y.1, -y.2) := by ext <;> simp [x]
      rw [reflectST_apply, hxr, hm1a, hm2a, hx1, hx2]
      simp only [zero_sub, neg_zero, neg_neg, zero_pow two_ne_zero, norm_zero, one_smul,
        one_ne_zero, ite_false]
      congr 2; ring
    have he8 : (∫ y : SpaceTime, expEt (M₁ 0 0 / (2 * M₁ 0 1) *
        (y.1 ^ 2 - x.1 ^ 2 + (x - y).1 ^ 2) +
        M₂ 0 0 / (2 * M₂ 0 1) * (-‖x.2‖ ^ 2 + ‖y.2‖ ^ 2 + ‖(x - y).2‖ ^ 2)) *
        splitMinus (splitMinus (f y) * splitMinus (g (x - y)))) =
        ∫ y : SpaceTime, expEt ((1 / 1000 : ℝ) * y.1 ^ 2 + (1 / 2000 : ℝ) * ‖y.2‖ ^ 2) *
          (splitMinus (splitMinus (f y) * splitMinus (g ((-1 : ℝ) • y.1, (-1 : ℝ) • y.2)))) := by
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only
      have hxy : x - y = ((-1 : ℝ) • y.1, (-1 : ℝ) • y.2) := by ext <;> simp [x]
      rw [hxy, hm1a, hm2a, hx1, hx2]
      simp only [zero_pow two_ne_zero, norm_zero, neg_smul, one_smul, neg_sq, norm_neg]
      congr 2; ring
    have hr1 : (∫ y : SpaceTime, splitPlus (f y) * splitPlus (g ((-1 : ℝ) • y.1, (-1 : ℝ) • y.2))) =
        stConv (fun y ↦ splitPlus (f y)) (fun z ↦ splitPlus (g z)) x := by
      rw [stConv_apply]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      have hxy : x - y = ((-1 : ℝ) • y.1, (-1 : ℝ) • y.2) := by ext <;> simp [x]
      dsimp only; rw [hxy]
    have hr2 : (∫ y : SpaceTime, splitPlus (f y) * splitPlus (g ((1 : ℝ) • y.1, (1 : ℝ) • y.2))) =
        stConv (fun y ↦ splitPlus (f y)) (reflectST 1 1 (fun u ↦ splitPlus (g u))) (x.1, -x.2) := by
      rw [stConv_apply]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      simp [x, reflectST_apply]
    have hr3 : (∫ y : SpaceTime, splitPlus (f y) * splitMinus (g ((1 : ℝ) • y.1, (-1 : ℝ) • y.2))) =
        stConv (fun y ↦ splitPlus (f y)) (reflectST 1 0 (fun u ↦ splitMinus (g u))) x := by
      rw [stConv_apply]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      simp [x, reflectST_apply, sub_eq_add_neg]
    have hr4 : (∫ y : SpaceTime,
        splitPlus (f y) * splitMinus (g ((-1 : ℝ) • y.1, (1 : ℝ) • y.2))) =
        stConv (fun y ↦ splitPlus (f y)) (reflectST 0 1 (fun u ↦ splitMinus (g u)))
          (x.1, -x.2) := by
      rw [stConv_apply]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      simp [x, reflectST_apply, sub_eq_add_neg]
    have hr5 : (∫ y : SpaceTime,
        splitMinus (f y) * splitPlus (g ((-1 : ℝ) • y.1, (1 : ℝ) • y.2))) =
        stConv (fun y ↦ splitMinus (f y)) (reflectST 0 1 (fun u ↦ splitPlus (g u)))
          (x.1, -x.2) := by
      rw [stConv_apply]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      simp [x, reflectST_apply, sub_eq_add_neg]
    have hr6 : (∫ y : SpaceTime, splitMinus (f y) * splitPlus (g ((1 : ℝ) • y.1, (-1 : ℝ) • y.2))) =
        stConv (fun y ↦ splitMinus (f y)) (reflectST 1 0 (fun u ↦ splitPlus (g u))) x := by
      rw [stConv_apply]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      simp [x, reflectST_apply, sub_eq_add_neg]
    have hr7 : (∫ y : SpaceTime,
        splitMinus (f y) * splitMinus (g ((1 : ℝ) • y.1, (1 : ℝ) • y.2))) =
        stConv (fun y ↦ splitMinus (f y)) (reflectST 1 1 (fun u ↦ splitMinus (g u)))
          (x.1, -x.2) := by
      rw [stConv_apply]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      simp [x, reflectST_apply]
    have hr8 : (∫ y : SpaceTime,
        splitMinus (f y) * splitMinus (g ((-1 : ℝ) • y.1, (-1 : ℝ) • y.2))) =
        stConv (fun y ↦ splitMinus (f y)) (fun z ↦ splitMinus (g z)) x := by
      rw [stConv_apply]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      have hxy : x - y = ((-1 : ℝ) • y.1, (-1 : ℝ) • y.2) := by ext <;> simp [x]
      dsimp only; rw [hxy]
    simp only [ite_true, ite_false, Bool.false_eq_true] at hd1 hd2 hd3 hd4 hd5 hd6 hd7 hd8
    dsimp only [f, g, u₁, u₂] at he1 he2 he3 he4 he5 he6 he7 he8 hr1 hr2 hr3 hr4 hr5 hr6 hr7 hr8
    rw [← he1, hr1] at hd1
    rw [← he2, hr2] at hd2
    rw [← he3, hr3] at hd3
    rw [← he4, hr4] at hd4
    rw [← he5, hr5] at hd5
    rw [← he6, hr6] at hd6
    rw [← he7, hr7] at hd7
    rw [← he8, hr8] at hd8
    rw [abs_le] at hd1 hd2 hd3 hd4 hd5 hd6 hd7 hd8
    have h8_exp : staTrace (eightTermSplitConv f g 0) =
        staTrace (splitPlus (stConv (fun y ↦ splitPlus (f y)) (fun z ↦ splitPlus (g z)) x)) +
        staTrace (splitMinus (stConv (fun y ↦ splitPlus (f y))
          (reflectST 1 1 (fun u ↦ splitPlus (g u))) (x.1, -x.2))) +
        staTrace (splitPlus (stConv (fun y ↦ splitPlus (f y))
          (reflectST 1 0 (fun u ↦ splitMinus (g u))) x)) +
        staTrace (splitMinus (stConv (fun y ↦ splitPlus (f y))
          (reflectST 0 1 (fun u ↦ splitMinus (g u))) (x.1, -x.2))) +
        staTrace (splitPlus (stConv (fun y ↦ splitMinus (f y))
          (reflectST 0 1 (fun u ↦ splitPlus (g u))) (x.1, -x.2))) +
        staTrace (splitMinus (stConv (fun y ↦ splitMinus (f y))
          (reflectST 1 0 (fun u ↦ splitPlus (g u))) x)) +
        staTrace (splitPlus (stConv (fun y ↦ splitMinus (f y))
          (reflectST 1 1 (fun u ↦ splitMinus (g u))) (x.1, -x.2))) +
        staTrace (splitMinus (stConv (fun y ↦ splitMinus (f y))
          (fun z ↦ splitMinus (g z)) x)) := by
      dsimp only [x]
      rw [eightTermSplitConv_apply]
      simp only [map_add]
    dsimp only [f, g, u₁, u₂] at h8_exp h8_val
    intro h0
    have htr := congrArg staTrace h0
    rw [hthm, map_smul, smul_eq_mul, hb2_sq, map_zero] at htr
    dsimp only at htr
    simp only [map_add] at htr
    dsimp only [f, g, u₁, u₂] at htr
    have hpi : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
    linarith
  exact ⟨hb₁, hb₂, ha₁, ha₂, hd₁, hd₂, hnc12, hnc1i, hnc2t, hg_cont, hf, hg, hwy, hsft, hthm, hne⟩

/-- **Joint non-vacuity for Theorem `\ref{thm5.2}` (zero-diagonal specialization,
eq. `\ref{eq5.8}`)**: on $M_1 = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$ and
$M_2 = \begin{pmatrix} 0 & 2 \\ -1/2 & 0 \end{pmatrix}$, all hypotheses of
`twoSidedLcstConv_eq_eight_stConv_of_zero_diag` hold jointly with output trace
$\mathrm{Tr}(f \star_N g)(0) = 4\pi^2 > 0$. -/
theorem nonvacuity_twoSidedLcstConv_eq_eight_stConv_of_zero_diag :
    let M₁ : SL(2, ℝ) := ⟨!![0, 1; -1, 0], by rw [Matrix.det_fin_two]; norm_num⟩
    let M₂ : SL(2, ℝ) := ⟨!![0, 2; -1 / 2, 0], by rw [Matrix.det_fin_two]; norm_num⟩
    let u₁ : STA := (2 : ℝ) • (1 : STA) + eₜ
    let u₂ : STA := (2 : ℝ) • (1 : STA) + e₁
    let f : SpaceTime → STA := fun y ↦ gaussReal 1 1 y • u₁
    let g : SpaceTime → STA := fun z ↦ gaussReal 1 1 z • u₂
    let x : SpaceTime := 0
    M₁ 0 1 ≠ 0 ∧ M₂ 0 1 ≠ 0 ∧ M₁ 0 0 = 0 ∧ M₁ 1 1 = 0 ∧ M₂ 0 0 = 0 ∧ M₂ 1 1 = 0 ∧
      ¬Commute u₁ u₂ ∧ ¬Commute u₁ i₃ ∧ ¬Commute u₂ eₜ ∧
      Continuous g ∧ Integrable f ∧ Integrable g ∧
      (∀ s₁ s₂ s₃ : Bool, Integrable (fun p : SpaceTime × SpaceTime ↦
        ∫ z : SpaceTime, (if s₃ then splitPlus else splitMinus)
          (lambdaEt M₁ M₂ p.1 * leftKernelNeg M₁ p.1.1 x.1 *
            leftKernel M₁ p.1.1 p.2.1 * (if s₁ then splitPlus else splitMinus) (f p.2) *
            rightKernel M₂ p.2.2 p.1.2 * leftKernel M₁ p.1.1 z.1 *
            (if s₂ then splitPlus else splitMinus) (g z) * rightKernel M₂ z.2 p.1.2 *
            rightKernelNeg M₂ x.2 p.1.2)) (volume.prod volume)) ∧
      (∀ s₁ s₂ s₃ : Bool, ∀ y : SpaceTime, Integrable (sft (fun z' : SpaceTime ↦
        let z : SpaceTime :=
          (((if s₂ then (1 : ℝ) else -1) * (if s₃ then (1 : ℝ) else -1)) • (x.1 - y.1 - z'.1),
            x.2 - ((if s₁ then (1 : ℝ) else -1) * (if s₃ then (1 : ℝ) else -1)) • y.2 + z'.2)
        (if s₃ then splitPlus else splitMinus)
          ((if s₁ then splitPlus else splitMinus) (f y) *
            (if s₂ then splitPlus else splitMinus) (g z))))) ∧
      (∀ s₁ s₂ s₃ : Bool, Integrable (fun y : SpaceTime ↦
        let z : SpaceTime :=
          (((if s₂ then (1 : ℝ) else -1) * (if s₃ then (1 : ℝ) else -1)) • (x.1 - y.1),
            x.2 - ((if s₁ then (1 : ℝ) else -1) * (if s₃ then (1 : ℝ) else -1)) • y.2)
        (if s₁ then splitPlus else splitMinus) (f y) *
          (if s₂ then splitPlus else splitMinus) (g z))) ∧
      twoSidedLcstConv M₁ M₂ f g x = (|M₂ 0 1| ^ (2 : ℕ)) • eightTermSplitConv f g x ∧
      twoSidedLcstConv M₁ M₂ f g x ≠ 0 := by
  intro M₁ M₂ u₁ u₂ f g x
  have hb₁ : M₁ 0 1 ≠ 0 := by simp [M₁]
  have hb₂ : M₂ 0 1 ≠ 0 := by simp [M₂]
  have ha₁ : M₁ 0 0 = 0 := by simp [M₁]
  have hd₁ : M₁ 1 1 = 0 := by simp [M₁]
  have ha₂ : M₂ 0 0 = 0 := by simp [M₂]
  have hd₂ : M₂ 1 1 = 0 := by simp [M₂]
  have hbase := nonvacuity_mustardConv_eq_eight_stConv
  have hnc12 : ¬Commute u₁ u₂ := hbase.1
  have hnc1i : ¬Commute u₁ i₃ := hbase.2.1
  have hnc2t : ¬Commute u₂ eₜ := hbase.2.2.1
  have hg_cont : Continuous g := (continuous_gaussReal 1 1).smul continuous_const
  have hf : Integrable f := integrable_gaussReal_smul one_pos one_pos u₁
  have hg : Integrable g := integrable_gaussReal_smul one_pos one_pos u₂
  have hwy := twoSided_hwy_int_of_gauss hb₁ hb₂ u₁ u₂ x
  have hsft : ∀ s₁ s₂ s₃ : Bool, ∀ y : SpaceTime, Integrable (sft (fun z' : SpaceTime ↦
      let z : SpaceTime :=
        (((if s₂ then (1 : ℝ) else -1) * (if s₃ then (1 : ℝ) else -1)) • (x.1 - y.1 - z'.1),
          x.2 - ((if s₁ then (1 : ℝ) else -1) * (if s₃ then (1 : ℝ) else -1)) • y.2 + z'.2)
      (if s₃ then splitPlus else splitMinus)
        ((if s₁ then splitPlus else splitMinus) (f y) *
          (if s₂ then splitPlus else splitMinus) (g z)))) := by
    intro s₁ s₂ s₃ y
    simpa only [ha₁, ha₂, zero_div, zero_mul, add_zero, expEt_zero, one_mul] using
      twoSided_hsft_slice_of_gauss M₁ M₂ u₁ u₂ x s₁ s₂ s₃ y
  have hconv := twoSided_hint_conv_of_gauss u₁ u₂ x
  have hthm := twoSidedLcstConv_eq_eight_stConv_of_zero_diag hb₁ hb₂ ha₁ hd₁ ha₂ hd₂ hg_cont hf hg x
    hwy hsft hconv
  have hne : twoSidedLcstConv M₁ M₂ f g x ≠ 0 := by
    rw [hthm, eightTermSplitConv_gaussReal_one]
    have hg0 : gaussReal (1 / 2) (1 / 2) 0 = 1 := by simp [gaussReal_apply]
    have hu : staTrace (u₁ * u₂) = 4 := by
      have hu_eq : u₁ * u₂ = (4 : ℝ) • (1 : STA) + (2 : ℝ) • e₁ + (2 : ℝ) • eₜ + eₜ * e₁ := by
        simp only [u₁, u₂, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
        module
      rw [hu_eq, map_add, map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul,
        smul_eq_mul, smul_eq_mul, staTrace_one, staTrace_e₁, staTrace_eₜ, staTrace_eₜ_mul_e₁]
      ring
    have hb2_sq : |M₂ 0 1| ^ (2 : ℕ) = 4 := by simp [M₂]; norm_num
    intro h0
    have htr := congrArg staTrace h0
    rw [show x = 0 from rfl, hg0, mul_one, smul_smul, map_smul, smul_eq_mul, hu, hb2_sq,
      map_zero] at htr
    have hpi : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
    linarith
  exact ⟨hb₁, hb₂, ha₁, hd₁, ha₂, hd₂, hnc12, hnc1i, hnc2t, hg_cont, hf, hg, hwy, hsft, hconv,
    hthm, hne⟩

end Papers.arxiv_2405_10990
