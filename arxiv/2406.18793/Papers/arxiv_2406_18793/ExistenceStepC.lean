module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raul Nina Mollisaca, Mauricio Sepúlveda
   Cortés, Rodfigo Véjar Asém, Octavio Vera Villagrán, "Higher order nonlinear Schrödinger
   equation in domains with moving boundaries", arXiv:2406.18793,
   https://arxiv.org/abs/2406.18793, DOI: https://doi.org/10.1002/mma.11000. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_18793.ExistenceElliptic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Initial Step C Bounds for `W₁` and `W₂` (`arXiv:2406.18793`)

Uniform weighted `L²` estimates for the first two second-order discrete time-difference quotients
`rotheW ... 1` and `rotheW ... 2` via `rotheW_one_isRotheStepSol`, `rotheW_two_isRotheStepSol`,
and `rotheD_h3_of_W`, verified under standard Lean axioms.
-/

public section
namespace Papers.arxiv_2406_18793
open Filter MeasureTheory Set Topology intervalIntegral

section StepCInit
variable {α₀ β₀ γ χ T Mγ ML Mη : ℝ} {α β : ℝ → ℝ}

theorem rotheW_one_two_bounds (hT : 0 < T) (hχ : 0 < χ)
    (hw : IsBoundedMovingWidth α β α₀ β₀) (hα : ContDiff ℝ 3 α) (hβ : ContDiff ℝ 3 β)
    (hMγ0 : 0 ≤ Mγ) (hML0 : 0 ≤ ML) (hMη0 : 0 ≤ Mη)
    (hbd : ∀ s ∈ Icc 0 (reparamHorizon α β T),
      |reparamGamma α β γ T s| ≤ Mγ ∧ |reparamEta α β T s| ≤ Mη ∧
        ∀ x ∈ Icc 0 1, |reparamL α β T x s| ≤ ML)
    (hγ_d : ∀ s ∈ Icc 0 (reparamHorizon α β T),
      |derivWithin (reparamGamma α β γ T) (Icc 0 (reparamHorizon α β T)) s| ≤ Mγ)
    (hη_d : ∀ s ∈ Icc 0 (reparamHorizon α β T),
      |derivWithin (reparamEta α β T) (Icc 0 (reparamHorizon α β T)) s| ≤ Mη)
    (hL_d : ∀ x ∈ Icc 0 1, ∀ s ∈ Icc 0 (reparamHorizon α β T),
      |derivWithin (reparamL α β T x) (Icc 0 (reparamHorizon α β T)) s| ≤ ML)
    {M₀ C₀ C_U C_B C_D3 : ℝ} (hM₀ : 0 ≤ M₀) (hC₀ : 0 ≤ C₀) (hCU1 : 1 ≤ C_U)
    (hCD3 : 1 ≤ C_D3) :
    ∃ C_W2 ≥ 0, ∀ (N : ℕ) (u₀ : ℝ → ℂ) (B₀ : ℝ), 2 ≤ N →
      (reparamHorizon α β T / N) * rotheThreshold χ Mγ ML ≤ 1 / 2 →
      ContDiff ℝ 6 u₀ → IsThreeBCCompatible u₀ →
      IsThreeBCCompatible (rotheInitVel α β γ χ u₀) → 0 ≤ B₀ → B₀ ≤ M₀ →
      (∀ j ≤ 6, ∀ x ∈ Icc 0 1, ‖iteratedDeriv j u₀ x‖ ≤ B₀) →
      (∀ j ≤ 3, ∀ x ∈ Icc 0 1, ‖iteratedDeriv j (rotheInitVel α β γ χ u₀) x‖ ≤ C₀ * B₀) →
      (∀ m ≤ N, (∀ x ∈ Icc 0 1, ‖rotheU α β γ χ T u₀ N m x‖ ≤ C_U * B₀) ∧
        (∀ x ∈ Icc 0 1, ‖deriv (rotheU α β γ χ T u₀ N m) x‖ ≤ C_U * B₀) ∧
        (∀ x ∈ Icc 0 1, ‖iteratedDeriv 2 (rotheU α β γ χ T u₀ N m) x‖ ≤ C_U * B₀)) →
      (∀ m ≤ N, √(l2SqNorm (rotheD α β γ χ T u₀ N m)) ≤ C_B * B₀) →
      (∀ k, 1 ≤ k → k ≤ N →
        √(l2SqNorm (iteratedDeriv 2 (rotheD α β γ χ T u₀ N k))) ≤
          C_D3 * (B₀ + √(l2SqNorm (rotheW α β γ χ T u₀ N k))) ∧
        √(l2SqNorm (iteratedDeriv 3 (rotheD α β γ χ T u₀ N k))) ≤
          C_D3 * (B₀ + √(l2SqNorm (rotheW α β γ χ T u₀ N k))) ∧
        √(l2SqNorm (deriv (rotheD α β γ χ T u₀ N k))) ≤
          C_D3 * (B₀ + √(l2SqNorm (rotheW α β γ χ T u₀ N k)))) →
      √(weightedL2SqNorm Real.exp (rotheW α β γ χ T u₀ N 1)) ≤ C_W2 * B₀ ∧
        √(weightedL2SqNorm Real.exp (rotheW α β γ χ T u₀ N 2)) ≤ C_W2 * B₀ := by
  let S := reparamHorizon α β T
  have hS := reparamHorizon_pos hT hw hα hβ
  let e1 := √(Real.exp 1)
  let C_r1 := (χ + Mγ + ML + Mη * M₀ ^ 2) * C₀ + Mγ + ML + Mη * M₀ ^ 2
  let C_W1 := 2 * e1 * C_r1
  let C_D1 := C_D3 * (1 + C_W1)
  let C_r2 := (χ + Mγ + ML) * C_D1 + Mη * (C_U * M₀) ^ 2 * C_B +
    (Mγ + ML) * C_U + Mη * M₀ ^ 2 * C_U + Mη * (C_U + 1) * C_U * M₀ ^ 2 * C_B
  let C_W2 := max C_W1 (2 * e1 * C_r2)
  refine ⟨C_W2, le_trans (by positivity) (le_max_left _ _),
    fun N u₀ B₀ hN2 hsmall hu₀ hc0 hc1 hB₀ hBM hbd_u hbd_V0 hU_bd hD_l2 hD3_bd ↦ ?_⟩
  have hN : 0 < N := by omega
  let τ := S / N
  have hτ : 0 < τ := div_pos hS (Nat.cast_pos.2 hN)
  have hbd_UL : ∀ s ∈ Icc 0 S, |reparamGamma α β γ T s| ≤ Mγ ∧
      ∀ x ∈ Icc 0 1, |reparamL α β T x s| ≤ ML := fun s hs ↦
    ⟨(hbd s hs).1, (hbd s hs).2.2⟩
  have hW1 : √(weightedL2SqNorm Real.exp (rotheW α β γ χ T u₀ N 1)) ≤ C_W1 * B₀ := by
    have hsol1 := rotheW_one_isRotheStepSol hT hχ hN hw hα hβ hu₀ hc0 hc1 hMγ0 hML0 hbd_UL hsmall
    dsimp only at hsol1
    let s1 := gridTime S N 1
    let γ'1 := (reparamGamma α β γ T s1 - reparamGamma α β γ T 0) / τ
    let L'1 : ℝ → ℝ := fun x ↦ (reparamL α β T x s1 - reparamL α β T x 0) / τ
    let η'1 := (reparamEta α β T s1 - reparamEta α β T 0) / τ
    let V0 := rotheInitVel α β γ χ u₀
    let rhs1 : ℝ → ℂ := fun x ↦
      -(Complex.I * (χ : ℂ) * iteratedDeriv 3 V0 x +
        (reparamGamma α β γ T s1 : ℂ) * iteratedDeriv 2 V0 x +
        Complex.I * (reparamL α β T x s1 : ℂ) * deriv V0 x -
        ((reparamEta α β T s1 * ‖u₀ x‖ ^ 2 : ℝ) : ℂ) * V0 x) -
      (γ'1 : ℂ) * iteratedDeriv 2 u₀ x - Complex.I * (L'1 x : ℂ) * deriv u₀ x +
      (η'1 : ℂ) * ((‖u₀ x‖ ^ 2 : ℝ) : ℂ) * u₀ x
    have hs0_mem : (0 : ℝ) ∈ Icc 0 S := left_mem_Icc.2 hS.le
    have hs1_mem := gridTime_mem hS.le N 1
    have hs_diff : |s1 - 0| ≤ τ := by
      simpa only [s1, gridTime_zero _ hS.le N] using gridTime_succ_sub_le hS.le N 0
    have hγ'_bd : |γ'1| ≤ Mγ := by
      have hlip := abs_sub_le_of_contDiffOn hS ((contDiffOn_reparamGamma hT.le hw hα hβ γ).of_le
        (by norm_num)) hγ_d hs0_mem hs1_mem
      rw [abs_div, abs_of_pos hτ, div_le_iff₀ hτ]
      exact hlip.trans (mul_le_mul_of_nonneg_left hs_diff hMγ0)
    have hη'_bd : |η'1| ≤ Mη := by
      have hlip := abs_sub_le_of_contDiffOn hS ((contDiffOn_reparamEta hT.le hw hα hβ).of_le
        (by norm_num)) hη_d hs0_mem hs1_mem
      rw [abs_div, abs_of_pos hτ, div_le_iff₀ hτ]
      exact hlip.trans (mul_le_mul_of_nonneg_left hs_diff hMη0)
    have hL'_bd : ∀ x ∈ Icc 0 1, |L'1 x| ≤ ML := fun x hx ↦ by
      have hlip := abs_sub_le_of_contDiffOn hS
        ((contDiffOn_reparamL_s hT.le hw hα hβ x).of_le (by norm_num)) (hL_d x hx) hs0_mem hs1_mem
      rw [abs_div, abs_of_pos hτ, div_le_iff₀ hτ]
      exact hlip.trans (mul_le_mul_of_nonneg_left hs_diff hML0)
    have hV0_reg := c3_reg_of_contDiffOn_Ioo
      (contDiffOn_rotheInitVel (α := α) (β := β) (γ := γ) (χ := χ) hu₀)
    have hu_reg := c3_reg_of_contDiffOn_Ioo
      (rotheU_contDiffOn hT hχ hN hw hα hβ hu₀ hMγ0 hML0 hbd_UL hsmall 0)
    rw [rotheU_zero] at hu_reg
    have hL1c := continuousOn_reparamL_x α β T s1
    have hL'c : ContinuousOn L'1 (Icc 0 1) :=
      ((continuousOn_reparamL_x α β T s1).sub (continuousOn_reparamL_x α β T 0)).div_const τ
    have hrhs1_c : ContinuousOn rhs1 (Icc 0 1) :=
      ((((((continuousOn_const.mul hV0_reg.2.2.2.1).add
        (continuousOn_const.mul hV0_reg.2.2.1)).add
        ((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hL1c)).mul
          hV0_reg.2.1)).sub
        ((Complex.continuous_ofReal.comp_continuousOn
          (continuousOn_const.mul (hu_reg.1.norm.pow 2))).mul hV0_reg.1)).neg.sub
        (continuousOn_const.mul hu_reg.2.2.1)).sub
        ((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hL'c)).mul
          hu_reg.2.1)).add
        ((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
          (hu_reg.1.norm.pow 2))).mul hu_reg.1)
    have hrhs1_pt : ∀ x ∈ Icc 0 1, ‖rhs1 x‖ ≤ C_r1 * B₀ := fun x hx ↦ by
      have hu0_M : ‖u₀ x‖ ^ 2 ≤ M₀ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) ((hbd_u 0 (by norm_num) x hx).trans hBM) 2
      have n1 : ‖Complex.I * (χ : ℂ) * iteratedDeriv 3 V0 x‖ ≤ χ * (C₀ * B₀) := by
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hχ]
        exact mul_le_mul_of_nonneg_left (hbd_V0 3 (by norm_num) x hx) hχ.le
      have n2 : ‖(reparamGamma α β γ T s1 : ℂ) * iteratedDeriv 2 V0 x‖ ≤ Mγ * (C₀ * B₀) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (hbd s1 hs1_mem).1 (hbd_V0 2 (by norm_num) x hx) (norm_nonneg _) hMγ0
      have n3 : ‖Complex.I * (reparamL α β T x s1 : ℂ) * deriv V0 x‖ ≤ ML * (C₀ * B₀) := by
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        refine mul_le_mul ((hbd s1 hs1_mem).2.2 x hx) ?_ (norm_nonneg _) hML0
        simpa [iteratedDeriv_one] using hbd_V0 1 (by norm_num) x hx
      have n4 : ‖((reparamEta α β T s1 * ‖u₀ x‖ ^ 2 : ℝ) : ℂ) * V0 x‖ ≤
          Mη * M₀ ^ 2 * (C₀ * B₀) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (sq_nonneg (‖u₀ x‖))]
        exact mul_le_mul (mul_le_mul (hbd s1 hs1_mem).2.1 hu0_M (sq_nonneg _) hMη0)
          (hbd_V0 0 (by norm_num) x hx) (norm_nonneg _) (by positivity)
      have n5 : ‖(γ'1 : ℂ) * iteratedDeriv 2 u₀ x‖ ≤ Mγ * B₀ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul hγ'_bd (hbd_u 2 (by norm_num) x hx) (norm_nonneg _) hMγ0
      have n6 : ‖Complex.I * (L'1 x : ℂ) * deriv u₀ x‖ ≤ ML * B₀ := by
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        refine mul_le_mul (hL'_bd x hx) ?_ (norm_nonneg _) hML0
        simpa [iteratedDeriv_one] using hbd_u 1 (by norm_num) x hx
      have n7 : ‖(η'1 : ℂ) * ((‖u₀ x‖ ^ 2 : ℝ) : ℂ) * u₀ x‖ ≤ Mη * M₀ ^ 2 * B₀ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (‖u₀ x‖))]
        exact mul_le_mul (mul_le_mul hη'_bd hu0_M (sq_nonneg _) hMη0)
          (hbd_u 0 (by norm_num) x hx) (norm_nonneg _) (by positivity)
      have htri := norm_add_le (-(Complex.I * (χ : ℂ) * iteratedDeriv 3 V0 x +
        (reparamGamma α β γ T s1 : ℂ) * iteratedDeriv 2 V0 x +
        Complex.I * (reparamL α β T x s1 : ℂ) * deriv V0 x -
        ((reparamEta α β T s1 * ‖u₀ x‖ ^ 2 : ℝ) : ℂ) * V0 x) -
        (γ'1 : ℂ) * iteratedDeriv 2 u₀ x - Complex.I * (L'1 x : ℂ) * deriv u₀ x)
        ((η'1 : ℂ) * ((‖u₀ x‖ ^ 2 : ℝ) : ℂ) * u₀ x)
      have htri1 := norm_sub_le (-(Complex.I * (χ : ℂ) * iteratedDeriv 3 V0 x +
        (reparamGamma α β γ T s1 : ℂ) * iteratedDeriv 2 V0 x +
        Complex.I * (reparamL α β T x s1 : ℂ) * deriv V0 x -
        ((reparamEta α β T s1 * ‖u₀ x‖ ^ 2 : ℝ) : ℂ) * V0 x) -
        (γ'1 : ℂ) * iteratedDeriv 2 u₀ x) (Complex.I * (L'1 x : ℂ) * deriv u₀ x)
      have htri2 := norm_sub_le (-(Complex.I * (χ : ℂ) * iteratedDeriv 3 V0 x +
        (reparamGamma α β γ T s1 : ℂ) * iteratedDeriv 2 V0 x +
        Complex.I * (reparamL α β T x s1 : ℂ) * deriv V0 x -
        ((reparamEta α β T s1 * ‖u₀ x‖ ^ 2 : ℝ) : ℂ) * V0 x))
        ((γ'1 : ℂ) * iteratedDeriv 2 u₀ x)
      have htri3 : ‖-(Complex.I * (χ : ℂ) * iteratedDeriv 3 V0 x +
          (reparamGamma α β γ T s1 : ℂ) * iteratedDeriv 2 V0 x +
          Complex.I * (reparamL α β T x s1 : ℂ) * deriv V0 x -
          ((reparamEta α β T s1 * ‖u₀ x‖ ^ 2 : ℝ) : ℂ) * V0 x)‖ ≤
          (χ + Mγ + ML + Mη * M₀ ^ 2) * (C₀ * B₀) := by
        rw [norm_neg]
        have ha := norm_sub_le (Complex.I * (χ : ℂ) * iteratedDeriv 3 V0 x +
          (reparamGamma α β γ T s1 : ℂ) * iteratedDeriv 2 V0 x +
          Complex.I * (reparamL α β T x s1 : ℂ) * deriv V0 x)
          (((reparamEta α β T s1 * ‖u₀ x‖ ^ 2 : ℝ) : ℂ) * V0 x)
        have hb := norm_add_le (Complex.I * (χ : ℂ) * iteratedDeriv 3 V0 x +
          (reparamGamma α β γ T s1 : ℂ) * iteratedDeriv 2 V0 x)
          (Complex.I * (reparamL α β T x s1 : ℂ) * deriv V0 x)
        have hc := norm_add_le (Complex.I * (χ : ℂ) * iteratedDeriv 3 V0 x)
          ((reparamGamma α β γ T s1 : ℂ) * iteratedDeriv 2 V0 x)
        linarith
      change ‖rhs1 x‖ ≤ _
      dsimp [C_r1]; linarith
    have hl2_r1 : √(l2SqNorm rhs1) ≤ C_r1 * B₀ :=
      sqrt_l2SqNorm_le_of_pointwise (by dsimp [C_r1]; positivity) hrhs1_c hrhs1_pt
    have hK1 : τ * rotheThreshold χ (reparamGamma α β γ T s1) ML ≤ 1 / 2 := by
      refine (mul_le_mul_of_nonneg_left ?_ hτ.le).trans hsmall
      rw [rotheThreshold_apply, rotheThreshold_apply, ← sq_abs (reparamGamma α β γ T s1)]
      linarith [div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _)
        (hbd s1 hs1_mem).1 2) hχ.le]
    have hw := weighted_rotheW_le_of_zero_prev (γs := reparamGamma α β γ T s1)
      hχ hτ hL1c (continuousOn_const.mul (hu_reg.1.norm.pow 2))
      hrhs1_c (hbd s1 hs1_mem).2.2 hK1 hsol1
    exact hw.trans ((mul_le_mul_of_nonneg_left hl2_r1 (by positivity)).trans_eq
      (by dsimp [C_W1, e1]; ring))
  have hW2 : √(weightedL2SqNorm Real.exp (rotheW α β γ χ T u₀ N 2)) ≤ (2 * e1 * C_r2) * B₀ := by
    have hsol2 := rotheW_two_isRotheStepSol hT hχ hN hw hα hβ hu₀ hc0 hc1 hMγ0 hML0 hbd_UL hsmall
    dsimp only at hsol2
    have hW1_reg := c3_reg_of_contDiffOn_Ioo
      (rotheW_contDiffOn hT hχ hN hw hα hβ hu₀ hMγ0 hML0 hbd_UL hsmall 1)
    have hW1_l2 : √(l2SqNorm (rotheW α β γ χ T u₀ N 1)) ≤ C_W1 * B₀ :=
      (sqrt_l2SqNorm_le_weighted hW1_reg.1).trans hW1
    have hD1_h3 := hD3_bd 1 (by norm_num) (by omega)
    have hD1_bd : B₀ + √(l2SqNorm (rotheW α β γ χ T u₀ N 1)) ≤ (1 + C_W1) * B₀ := by linarith
    have hD1_3 : √(l2SqNorm (iteratedDeriv 3 (rotheD α β γ χ T u₀ N 1))) ≤ C_D1 * B₀ :=
      (hD1_h3.2.1.trans (mul_le_mul_of_nonneg_left hD1_bd (zero_le_one.trans hCD3))).trans_eq
        (by dsimp [C_D1]; ring)
    have hD1_2 : √(l2SqNorm (iteratedDeriv 2 (rotheD α β γ χ T u₀ N 1))) ≤ C_D1 * B₀ :=
      (hD1_h3.1.trans (mul_le_mul_of_nonneg_left hD1_bd (zero_le_one.trans hCD3))).trans_eq
        (by dsimp [C_D1]; ring)
    have hD1_1 : √(l2SqNorm (deriv (rotheD α β γ χ T u₀ N 1))) ≤ C_D1 * B₀ :=
      (hD1_h3.2.2.trans (mul_le_mul_of_nonneg_left hD1_bd (zero_le_one.trans hCD3))).trans_eq
        (by dsimp [C_D1]; ring)
    let s2 := gridTime S N 2; let s1 := gridTime S N 1
    let γ'2 := (reparamGamma α β γ T s2 - reparamGamma α β γ T s1) / τ
    let L'2 : ℝ → ℝ := fun x ↦ (reparamL α β T x s2 - reparamL α β T x s1) / τ
    let η'2 := (reparamEta α β T s2 - reparamEta α β T s1) / τ
    let U1 := rotheU α β γ χ T u₀ N 1; let D1 := rotheD α β γ χ T u₀ N 1
    let Q2 : ℝ → ℝ := fun x ↦ (D1 x * star (U1 x) + u₀ x * star (D1 x)).re
    let rhs2 : ℝ → ℂ := fun x ↦
      -(Complex.I * (χ : ℂ) * iteratedDeriv 3 D1 x +
        (reparamGamma α β γ T s2 : ℂ) * iteratedDeriv 2 D1 x +
        Complex.I * (reparamL α β T x s2 : ℂ) * deriv D1 x -
        ((reparamEta α β T s2 * ‖U1 x‖ ^ 2 : ℝ) : ℂ) * D1 x) -
      (γ'2 : ℂ) * iteratedDeriv 2 U1 x - Complex.I * (L'2 x : ℂ) * deriv U1 x +
      (η'2 : ℂ) * ((‖u₀ x‖ ^ 2 : ℝ) : ℂ) * U1 x +
      (reparamEta α β T s2 : ℂ) * (Q2 x : ℂ) * U1 x
    have hs1_mem := gridTime_mem hS.le N 1; have hs2_mem := gridTime_mem hS.le N 2
    have hs_diff : |s2 - s1| ≤ τ := by
      dsimp only [s2, s1, τ]; exact gridTime_succ_sub_le hS.le N 1
    have hγ'_bd : |γ'2| ≤ Mγ := by
      have hlip := abs_sub_le_of_contDiffOn hS ((contDiffOn_reparamGamma hT.le hw hα hβ γ).of_le
        (by norm_num)) hγ_d hs1_mem hs2_mem
      rw [abs_div, abs_of_pos hτ, div_le_iff₀ hτ]
      exact hlip.trans (mul_le_mul_of_nonneg_left hs_diff hMγ0)
    have hη'_bd : |η'2| ≤ Mη := by
      have hlip := abs_sub_le_of_contDiffOn hS ((contDiffOn_reparamEta hT.le hw hα hβ).of_le
        (by norm_num)) hη_d hs1_mem hs2_mem
      rw [abs_div, abs_of_pos hτ, div_le_iff₀ hτ]
      exact hlip.trans (mul_le_mul_of_nonneg_left hs_diff hMη0)
    have hL'_bd : ∀ x ∈ Icc 0 1, |L'2 x| ≤ ML := fun x hx ↦ by
      have hlip := abs_sub_le_of_contDiffOn hS
        ((contDiffOn_reparamL_s hT.le hw hα hβ x).of_le (by norm_num)) (hL_d x hx) hs1_mem hs2_mem
      rw [abs_div, abs_of_pos hτ, div_le_iff₀ hτ]
      exact hlip.trans (mul_le_mul_of_nonneg_left hs_diff hML0)
    have hD1_reg := c3_reg_of_contDiffOn_Ioo
      (rotheD_contDiffOn hT hχ hN hw hα hβ hu₀ hMγ0 hML0 hbd_UL hsmall 1)
    have hU1_reg := c3_reg_of_contDiffOn_Ioo
      (rotheU_contDiffOn hT hχ hN hw hα hβ hu₀ hMγ0 hML0 hbd_UL hsmall 1)
    have hu0_reg := c3_reg_of_contDiffOn_Ioo
      (rotheU_contDiffOn hT hχ hN hw hα hβ hu₀ hMγ0 hML0 hbd_UL hsmall 0)
    rw [rotheU_zero] at hu0_reg
    have hL2c := continuousOn_reparamL_x α β T s2
    have hL'c : ContinuousOn L'2 (Icc 0 1) :=
      ((continuousOn_reparamL_x α β T s2).sub (continuousOn_reparamL_x α β T s1)).div_const τ
    have hQ2c : ContinuousOn Q2 (Icc 0 1) := Complex.reCLM.continuous.comp_continuousOn
      ((hD1_reg.1.mul hU1_reg.1.star).add (hu0_reg.1.mul hD1_reg.1.star))
    have hcA := ((continuousOn_const (c := Complex.I * (χ : ℂ))).mul hD1_reg.2.2.2.1).add
      ((continuousOn_const (c := (reparamGamma α β γ T s2 : ℂ))).mul hD1_reg.2.2.1)
    have hcB := hcA.add (((continuousOn_const (c := Complex.I)).mul
      (Complex.continuous_ofReal.comp_continuousOn hL2c)).mul hD1_reg.2.1)
    have hcC := (hcB.sub ((Complex.continuous_ofReal.comp_continuousOn
      ((continuousOn_const (c := reparamEta α β T s2)).mul
        (hU1_reg.1.norm.pow 2))).mul hD1_reg.1)).neg
    have hcD := (hcC.sub ((continuousOn_const (c := (γ'2 : ℂ))).mul hU1_reg.2.2.1)).sub
      (((continuousOn_const (c := Complex.I)).mul
        (Complex.continuous_ofReal.comp_continuousOn hL'c)).mul hU1_reg.2.1)
    have hcE := ((continuousOn_const (c := (η'2 : ℂ))).mul
      (Complex.continuous_ofReal.comp_continuousOn (hu0_reg.1.norm.pow 2))).mul hU1_reg.1
    have hcF := ((continuousOn_const (c := (reparamEta α β T s2 : ℂ))).mul
      (Complex.continuous_ofReal.comp_continuousOn hQ2c)).mul hU1_reg.1
    have hrhs2_c : ContinuousOn rhs2 (Icc 0 1) := (hcD.add hcE).add hcF
    have hrhs2_l2 : √(l2SqNorm rhs2) ≤ C_r2 * B₀ := by
      have hc00 : ContinuousOn (fun x ↦ (γ'2 : ℂ) * iteratedDeriv 2 U1 x) (Icc 0 1) :=
        continuousOn_const.mul hU1_reg.2.2.1
      have hcL' : ContinuousOn (fun x ↦ Complex.I * (L'2 x : ℂ) * deriv U1 x) (Icc 0 1) :=
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hL'c)).mul hU1_reg.2.1
      have hcD3 : ContinuousOn (fun x ↦ Complex.I * (χ : ℂ) * iteratedDeriv 3 D1 x) (Icc 0 1) :=
        continuousOn_const.mul hD1_reg.2.2.2.1
      have hcD2 : ContinuousOn (fun x ↦ (reparamGamma α β γ T s2 : ℂ) * iteratedDeriv 2 D1 x)
          (Icc 0 1) := continuousOn_const.mul hD1_reg.2.2.1
      have hcDL : ContinuousOn (fun x ↦ Complex.I * (reparamL α β T x s2 : ℂ) * deriv D1 x)
          (Icc 0 1) :=
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hL2c)).mul hD1_reg.2.1
      have hcDV : ContinuousOn (fun x ↦
          ((reparamEta α β T s2 * ‖U1 x‖ ^ 2 : ℝ) : ℂ) * D1 x) (Icc 0 1) :=
        (Complex.continuous_ofReal.comp_continuousOn
          (continuousOn_const.mul (hU1_reg.1.norm.pow 2))).mul hD1_reg.1
      have ha1 := sqrt_l2SqNorm_add_le (hcD.add hcE) hcF
      have ha2 := sqrt_l2SqNorm_add_le hcD hcE
      have ha3 := sqrt_l2SqNorm_sub_le (hcC.sub hc00) hcL'
      have ha4 := sqrt_l2SqNorm_sub_le hcC hc00
      have hneg_eq : √(l2SqNorm (fun x ↦ -(Complex.I * (χ : ℂ) * iteratedDeriv 3 D1 x +
            (reparamGamma α β γ T s2 : ℂ) * iteratedDeriv 2 D1 x +
            Complex.I * (reparamL α β T x s2 : ℂ) * deriv D1 x -
            ((reparamEta α β T s2 * ‖U1 x‖ ^ 2 : ℝ) : ℂ) * D1 x))) =
          √(l2SqNorm (fun x ↦ Complex.I * (χ : ℂ) * iteratedDeriv 3 D1 x +
            (reparamGamma α β γ T s2 : ℂ) * iteratedDeriv 2 D1 x +
            Complex.I * (reparamL α β T x s2 : ℂ) * deriv D1 x -
            ((reparamEta α β T s2 * ‖U1 x‖ ^ 2 : ℝ) : ℂ) * D1 x)) := by
        simp only [l2SqNorm_apply, norm_neg]
      have ha5 := sqrt_l2SqNorm_sub_le hcB hcDV
      have ha6 := sqrt_l2SqNorm_add_le hcA hcDL
      have ha7 := sqrt_l2SqNorm_add_le hcD3 hcD2
      have t1 : √(l2SqNorm (fun x ↦ Complex.I * (χ : ℂ) * iteratedDeriv 3 D1 x)) ≤
          χ * C_D1 * B₀ := by
        rw [sqrt_l2SqNorm_const_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hχ]
        exact (mul_le_mul_of_nonneg_left hD1_3 hχ.le).trans_eq (by ring)
      have t2 : √(l2SqNorm (fun x ↦ (reparamGamma α β γ T s2 : ℂ) * iteratedDeriv 2 D1 x)) ≤
          Mγ * C_D1 * B₀ := by
        rw [sqrt_l2SqNorm_const_mul, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_mul (hbd s2 hs2_mem).1 hD1_2 (Real.sqrt_nonneg _) hMγ0).trans_eq (by ring)
      have t3 : √(l2SqNorm (fun x ↦ Complex.I * (reparamL α β T x s2 : ℂ) * deriv D1 x)) ≤
          ML * C_D1 * B₀ := by
        rw [show (fun x ↦ Complex.I * (reparamL α β T x s2 : ℂ) * deriv D1 x) =
            fun x ↦ (Complex.I * (reparamL α β T x s2 : ℂ)) * deriv D1 x from rfl]
        refine (sqrt_l2SqNorm_mul_le (w := fun x ↦ Complex.I * (reparamL α β T x s2 : ℂ))
          (M := ML) hML0 ((continuousOn_const (c := Complex.I)).mul
            (Complex.continuous_ofReal.comp_continuousOn hL2c))
          hD1_reg.2.1 fun x hx ↦ ?_).trans ((mul_le_mul_of_nonneg_left hD1_1 hML0).trans_eq
            (by ring))
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        exact (hbd s2 hs2_mem).2.2 x hx
      have hU1_M : ∀ x ∈ Icc 0 1, ‖U1 x‖ ≤ C_U * M₀ := fun x hx ↦
        ((hU_bd 1 (by omega)).1 x hx).trans (mul_le_mul_of_nonneg_left hBM (by positivity))
      have t4 : √(l2SqNorm (fun x ↦ ((reparamEta α β T s2 * ‖U1 x‖ ^ 2 : ℝ) : ℂ) * D1 x)) ≤
          Mη * (C_U * M₀) ^ 2 * C_B * B₀ := by
        refine (sqrt_l2SqNorm_mul_le
          (w := fun x ↦ ((reparamEta α β T s2 * ‖U1 x‖ ^ 2 : ℝ) : ℂ))
          (M := Mη * (C_U * M₀) ^ 2) (by positivity)
          (Complex.continuous_ofReal.comp_continuousOn
            ((continuousOn_const (c := reparamEta α β T s2)).mul (hU1_reg.1.norm.pow 2)))
          hD1_reg.1 fun x hx ↦ ?_).trans ((mul_le_mul_of_nonneg_left (hD_l2 1 (by omega))
            (by positivity)).trans_eq (by ring))
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (‖U1 x‖))]
        exact mul_le_mul (hbd s2 hs2_mem).2.1
          (pow_le_pow_left₀ (norm_nonneg _) (hU1_M x hx) 2) (sq_nonneg _) hMη0
      have t5 : √(l2SqNorm (fun x ↦ (γ'2 : ℂ) * iteratedDeriv 2 U1 x)) ≤ Mγ * C_U * B₀ := by
        rw [sqrt_l2SqNorm_const_mul, Complex.norm_real, Real.norm_eq_abs]
        have h2 := sqrt_l2SqNorm_le_of_pointwise (mul_nonneg (by positivity) hB₀)
          hU1_reg.2.2.1 (hU_bd 1 (by omega)).2.2
        exact (mul_le_mul hγ'_bd h2 (Real.sqrt_nonneg _) hMγ0).trans_eq (by ring)
      have t6 : √(l2SqNorm (fun x ↦ Complex.I * (L'2 x : ℂ) * deriv U1 x)) ≤ ML * C_U * B₀ := by
        rw [show (fun x ↦ Complex.I * (L'2 x : ℂ) * deriv U1 x) =
            fun x ↦ (Complex.I * (L'2 x : ℂ)) * deriv U1 x from rfl]
        have h1 := sqrt_l2SqNorm_le_of_pointwise (mul_nonneg (by positivity) hB₀)
          hU1_reg.2.1 (hU_bd 1 (by omega)).2.1
        refine (sqrt_l2SqNorm_mul_le (w := fun x ↦ Complex.I * (L'2 x : ℂ)) (M := ML) hML0
          ((continuousOn_const (c := Complex.I)).mul
            (Complex.continuous_ofReal.comp_continuousOn hL'c))
          hU1_reg.2.1 fun x hx ↦ ?_).trans ((mul_le_mul_of_nonneg_left h1 hML0).trans_eq
            (by ring))
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        exact hL'_bd x hx
      have t7 : √(l2SqNorm (fun x ↦ (η'2 : ℂ) * ((‖u₀ x‖ ^ 2 : ℝ) : ℂ) * U1 x)) ≤
          Mη * M₀ ^ 2 * C_U * B₀ := by
        rw [show (fun x ↦ (η'2 : ℂ) * ((‖u₀ x‖ ^ 2 : ℝ) : ℂ) * U1 x) =
            fun x ↦ ((η'2 : ℂ) * ((‖u₀ x‖ ^ 2 : ℝ) : ℂ)) * U1 x from rfl]
        have h0 := sqrt_l2SqNorm_le_of_pointwise (mul_nonneg (by positivity) hB₀)
          hU1_reg.1 (hU_bd 1 (by omega)).1
        refine (sqrt_l2SqNorm_mul_le (w := fun x ↦ (η'2 : ℂ) * ((‖u₀ x‖ ^ 2 : ℝ) : ℂ))
          (M := Mη * M₀ ^ 2) (by positivity)
          ((continuousOn_const (c := (η'2 : ℂ))).mul (Complex.continuous_ofReal.comp_continuousOn
            (hu0_reg.1.norm.pow 2))) hU1_reg.1 fun x hx ↦ ?_).trans
          ((mul_le_mul_of_nonneg_left h0 (by positivity)).trans_eq (by ring))
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (sq_nonneg (‖u₀ x‖))]
        exact mul_le_mul hη'_bd
          (pow_le_pow_left₀ (norm_nonneg _) ((hbd_u 0 (by norm_num) x hx).trans hBM) 2)
          (sq_nonneg _) hMη0
      have t8 : √(l2SqNorm (fun x ↦ (reparamEta α β T s2 : ℂ) * (Q2 x : ℂ) * U1 x)) ≤
          Mη * (C_U + 1) * C_U * M₀ ^ 2 * C_B * B₀ := by
        have hl2 : l2SqNorm (fun x ↦ (reparamEta α β T s2 : ℂ) * (Q2 x : ℂ) * U1 x) ≤
            (Mη * (C_U + 1) * C_U * M₀ ^ 2) ^ 2 * l2SqNorm D1 := by
          rw [l2SqNorm_apply, l2SqNorm_apply, ← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_mono_on zero_le_one
            (hcF.norm.pow 2 |>.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
            ((hD1_reg.1.norm.pow 2).intervalIntegrable_of_Icc (μ := volume) zero_le_one
              |>.const_mul _)
            fun x hx ↦ ?_
          have hq_bd : |Q2 x| ≤ (C_U + 1) * M₀ * ‖D1 x‖ := by
            have h1 : |Q2 x| ≤ (‖U1 x‖ + ‖u₀ x‖) * ‖D1 x‖ := by
              dsimp [Q2]
              refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_)
              rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
              exact le_of_eq (by ring)
            have hsum : ‖U1 x‖ + ‖u₀ x‖ ≤ (C_U + 1) * M₀ := by
              have h1' := hU1_M x hx
              have h2' : ‖u₀ x‖ ≤ M₀ := by simpa using (hbd_u 0 (by norm_num) x hx).trans hBM
              linarith
            exact h1.trans (mul_le_mul_of_nonneg_right hsum (norm_nonneg _))
          have hpt : ‖(reparamEta α β T s2 : ℂ) * (Q2 x : ℂ) * U1 x‖ ≤
              (Mη * (C_U + 1) * C_U * M₀ ^ 2) * ‖D1 x‖ := by
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
              Real.norm_eq_abs]
            calc |reparamEta α β T s2| * |Q2 x| * ‖U1 x‖
                ≤ Mη * ((C_U + 1) * M₀ * ‖D1 x‖) * (C_U * M₀) := by
                  refine mul_le_mul (mul_le_mul (hbd s2 hs2_mem).2.1 hq_bd (abs_nonneg _) hMη0)
                    (hU1_M x hx) (norm_nonneg _) (by positivity)
              _ = _ := by ring
          calc ‖(reparamEta α β T s2 : ℂ) * (Q2 x : ℂ) * U1 x‖ ^ 2
              ≤ ((Mη * (C_U + 1) * C_U * M₀ ^ 2) * ‖D1 x‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) hpt 2
            _ = (Mη * (C_U + 1) * C_U * M₀ ^ 2) ^ 2 * ‖D1 x‖ ^ 2 := by ring
        calc √(l2SqNorm (fun x ↦ (reparamEta α β T s2 : ℂ) * (Q2 x : ℂ) * U1 x))
            ≤ √((Mη * (C_U + 1) * C_U * M₀ ^ 2) ^ 2 * l2SqNorm D1) := Real.sqrt_le_sqrt hl2
          _ = Mη * (C_U + 1) * C_U * M₀ ^ 2 * √(l2SqNorm D1) := by
              rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
          _ ≤ Mη * (C_U + 1) * C_U * M₀ ^ 2 * (C_B * B₀) :=
              mul_le_mul_of_nonneg_left (hD_l2 1 (by omega)) (by positivity)
          _ = Mη * (C_U + 1) * C_U * M₀ ^ 2 * C_B * B₀ := by ring
      have hsum : √(l2SqNorm rhs2) ≤
          √(l2SqNorm (fun x ↦ Complex.I * (χ : ℂ) * iteratedDeriv 3 D1 x)) +
          √(l2SqNorm (fun x ↦ (reparamGamma α β γ T s2 : ℂ) * iteratedDeriv 2 D1 x)) +
          √(l2SqNorm (fun x ↦ Complex.I * (reparamL α β T x s2 : ℂ) * deriv D1 x)) +
          √(l2SqNorm (fun x ↦ ((reparamEta α β T s2 * ‖U1 x‖ ^ 2 : ℝ) : ℂ) * D1 x)) +
          √(l2SqNorm (fun x ↦ (γ'2 : ℂ) * iteratedDeriv 2 U1 x)) +
          √(l2SqNorm (fun x ↦ Complex.I * (L'2 x : ℂ) * deriv U1 x)) +
          √(l2SqNorm (fun x ↦ (η'2 : ℂ) * ((‖u₀ x‖ ^ 2 : ℝ) : ℂ) * U1 x)) +
          √(l2SqNorm (fun x ↦ (reparamEta α β T s2 : ℂ) * (Q2 x : ℂ) * U1 x)) := by
        have haC : √(l2SqNorm (fun x ↦ -(Complex.I * (χ : ℂ) * iteratedDeriv 3 D1 x +
              (reparamGamma α β γ T s2 : ℂ) * iteratedDeriv 2 D1 x +
              Complex.I * (reparamL α β T x s2 : ℂ) * deriv D1 x -
              ((reparamEta α β T s2 * ‖U1 x‖ ^ 2 : ℝ) : ℂ) * D1 x))) ≤
            √(l2SqNorm (fun x ↦ Complex.I * (χ : ℂ) * iteratedDeriv 3 D1 x)) +
            √(l2SqNorm (fun x ↦ (reparamGamma α β γ T s2 : ℂ) * iteratedDeriv 2 D1 x)) +
            √(l2SqNorm (fun x ↦ Complex.I * (reparamL α β T x s2 : ℂ) * deriv D1 x)) +
            √(l2SqNorm (fun x ↦ ((reparamEta α β T s2 * ‖U1 x‖ ^ 2 : ℝ) : ℂ) * D1 x)) := by
          rw [hneg_eq]
          exact ha5.trans (add_le_add (ha6.trans (add_le_add ha7 le_rfl)) le_rfl)
        exact ha1.trans (add_le_add (ha2.trans (add_le_add (ha3.trans (add_le_add
          (ha4.trans (add_le_add haC le_rfl)) le_rfl)) le_rfl)) le_rfl)
      have hb : √(l2SqNorm (fun x ↦ Complex.I * (χ : ℂ) * iteratedDeriv 3 D1 x)) +
          √(l2SqNorm (fun x ↦ (reparamGamma α β γ T s2 : ℂ) * iteratedDeriv 2 D1 x)) +
          √(l2SqNorm (fun x ↦ Complex.I * (reparamL α β T x s2 : ℂ) * deriv D1 x)) +
          √(l2SqNorm (fun x ↦ ((reparamEta α β T s2 * ‖U1 x‖ ^ 2 : ℝ) : ℂ) * D1 x)) +
          √(l2SqNorm (fun x ↦ (γ'2 : ℂ) * iteratedDeriv 2 U1 x)) +
          √(l2SqNorm (fun x ↦ Complex.I * (L'2 x : ℂ) * deriv U1 x)) +
          √(l2SqNorm (fun x ↦ (η'2 : ℂ) * ((‖u₀ x‖ ^ 2 : ℝ) : ℂ) * U1 x)) +
          √(l2SqNorm (fun x ↦ (reparamEta α β T s2 : ℂ) * (Q2 x : ℂ) * U1 x)) ≤ C_r2 * B₀ := by
        have h1 := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
          (add_le_add t1 t2) t3) t4) t5) t6) t7) t8
        exact h1.trans_eq (by dsimp [C_r2]; ring)
      exact hsum.trans hb
    have hK2 : τ * rotheThreshold χ (reparamGamma α β γ T s2) ML ≤ 1 / 2 := by
      refine (mul_le_mul_of_nonneg_left ?_ hτ.le).trans hsmall
      rw [rotheThreshold_apply, rotheThreshold_apply, ← sq_abs (reparamGamma α β γ T s2)]
      linarith [div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _)
        (hbd s2 hs2_mem).1 2) hχ.le]
    have hw := weighted_rotheW_le_of_zero_prev (γs := reparamGamma α β γ T s2)
      hχ hτ hL2c (continuousOn_const.mul (hU1_reg.1.norm.pow 2))
      hrhs2_c (hbd s2 hs2_mem).2.2 hK2 hsol2
    exact hw.trans ((mul_le_mul_of_nonneg_left hrhs2_l2 (by positivity)).trans_eq
      (by dsimp [e1]; ring))
  exact ⟨hW1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hB₀),
    hW2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hB₀)⟩

end StepCInit
end Papers.arxiv_2406_18793
