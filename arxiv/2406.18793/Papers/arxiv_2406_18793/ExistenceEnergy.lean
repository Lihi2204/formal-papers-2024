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

public import Papers.arxiv_2406_18793.ExistenceScheme

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Rothe Step Energy Estimates, Initial Velocity Bounds, and Steps A–B (`arXiv:2406.18793`)

Single-step weighted `L²` energy splits, elliptic `d²` absorption, Agmon `L∞` bounds,
`C³` norm bounds for `rotheInitVel`, and uniform discrete `L²`/`H¹` estimates for `rotheU` (Step A)
and `rotheD` (Step B), verified under standard Lean axioms.
-/

public section
namespace Papers.arxiv_2406_18793
open Filter MeasureTheory Set Topology intervalIntegral

section EnergyHelpers

theorem sqrt_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : √(a + b) ≤ √a + √b := by
  refine Real.sqrt_le_iff.2 ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
  linarith [mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

theorem sqrt_l2SqNorm_le_weighted {f : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 1)) :
    √(l2SqNorm f) ≤ √(weightedL2SqNorm Real.exp f) :=
  Real.sqrt_le_sqrt (l2SqNorm_le_weighted_exp hf)

theorem sqrt_weighted_le_l2SqNorm {f : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 1)) :
    √(weightedL2SqNorm Real.exp f) ≤ √(Real.exp 1) * √(l2SqNorm f) := by
  calc √(weightedL2SqNorm Real.exp f) ≤ √(Real.exp 1 * l2SqNorm f) :=
        Real.sqrt_le_sqrt (weighted_exp_le_l2SqNorm hf)
    _ = √(Real.exp 1) * √(l2SqNorm f) := Real.sqrt_mul (Real.exp_pos 1).le _

theorem norm_le_sqrt_l2_add_deriv {f : ℝ → ℂ} (hf0 : ContinuousOn f (Icc 0 1))
    (hf1 : ContinuousOn (deriv f) (Icc 0 1)) (hfd : ∀ x ∈ Ioo 0 1, HasDerivAt f (deriv f x) x)
    {x : ℝ} (hx : x ∈ Icc 0 1) : ‖f x‖ ≤ √(l2SqNorm f) + √(l2SqNorm (deriv f)) := by
  have hsq : ‖f x‖ ^ 2 ≤ (√(l2SqNorm f) + √(l2SqNorm (deriv f))) ^ 2 := by
    have h := agmon_no_bc hf0 hf1 hfd hx
    have h1 := l2SqNorm_nonneg (deriv f)
    rw [add_sq, Real.sq_sqrt (l2SqNorm_nonneg f), Real.sq_sqrt h1]
    linarith
  exact (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq (by positivity))

theorem rotheStep_split_est {χ τ γs ML : ℝ} {Ls Vs : ℝ → ℝ} {prev rem curr : ℝ → ℂ}
    (hχ : 0 < χ) (hτ : 0 < τ) (hL : ContinuousOn Ls (Icc 0 1)) (hV : ContinuousOn Vs (Icc 0 1))
    (hprev : ContinuousOn prev (Icc 0 1)) (hrem : ContinuousOn rem (Icc 0 1))
    (hLs : ∀ x ∈ Icc 0 1, |Ls x| ≤ ML)
    (hsol : IsRotheStepSol χ τ γs Ls Vs (fun x ↦ Complex.I * prev x + rem x) curr) :
    (1 - τ * rotheThreshold χ γs ML) * √(weightedL2SqNorm Real.exp curr) ≤
        √(weightedL2SqNorm Real.exp prev) + √(weightedL2SqNorm Real.exp rem) ∧
      (1 / 2) * weightedL2SqNorm Real.exp curr + τ * χ * weightedL2SqNorm Real.exp (deriv curr) ≤
        (1 / 2) * weightedL2SqNorm Real.exp prev +
          τ * rotheThreshold χ γs ML * weightedL2SqNorm Real.exp curr +
          √(weightedL2SqNorm Real.exp rem) * √(weightedL2SqNorm Real.exp curr) := by
  have hest := rotheStep_exp_estimate hχ hτ.le hL hV hLs hsol
  have hexp : ContinuousOn Real.exp (Icc 0 1) := Real.continuous_exp.continuousOn
  have hcur0 := (isRotheStepSol_iff.1 hsol).1
  have hip : ContinuousOn (fun x ↦ Complex.I * prev x) (Icc 0 1) := continuousOn_const.mul hprev
  have hi1 : IntervalIntegrable (fun x ↦ Real.exp x * ((Complex.I * prev x) * star (curr x)).im)
      volume 0 1 := (hexp.mul (Complex.imCLM.continuous.comp_continuousOn
    (hip.mul hcur0.star))).intervalIntegrable_of_Icc zero_le_one
  have hi2 : IntervalIntegrable (fun x ↦ Real.exp x * (rem x * star (curr x)).im)
      volume 0 1 := (hexp.mul (Complex.imCLM.continuous.comp_continuousOn
    (hrem.mul hcur0.star))).intervalIntegrable_of_Icc zero_le_one
  have hsplit : (∫ x in (0 : ℝ)..1,
      Real.exp x * ((Complex.I * prev x + rem x) * star (curr x)).im) =
      (∫ x in (0 : ℝ)..1, Real.exp x * ((Complex.I * prev x) * star (curr x)).im) +
        (∫ x in (0 : ℝ)..1, Real.exp x * (rem x * star (curr x)).im) := by
    rw [← intervalIntegral.integral_add hi1 hi2]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp [add_mul, Complex.add_im, mul_add]
  have hp1 := exp_weighted_im_le_sqrt hip hcur0
  have hp2 := exp_weighted_im_le_sqrt hrem hcur0
  have heip : weightedL2SqNorm Real.exp (fun x ↦ Complex.I * prev x) =
      weightedL2SqNorm Real.exp prev := by simp [weightedL2SqNorm_apply]
  rw [heip] at hp1
  have hEcur_nn : 0 ≤ weightedL2SqNorm Real.exp curr :=
    weightedL2SqNorm_nonneg (fun x _ ↦ (Real.exp_pos x).le) curr
  have hEcur'_nn : 0 ≤ weightedL2SqNorm Real.exp (deriv curr) :=
    weightedL2SqNorm_nonneg (fun x _ ↦ (Real.exp_pos x).le) (deriv curr)
  have h1 : weightedL2SqNorm Real.exp curr + τ * χ * weightedL2SqNorm Real.exp (deriv curr) ≤
      τ * rotheThreshold χ γs ML * weightedL2SqNorm Real.exp curr +
        √(weightedL2SqNorm Real.exp prev) * √(weightedL2SqNorm Real.exp curr) +
        √(weightedL2SqNorm Real.exp rem) * √(weightedL2SqNorm Real.exp curr) := by
    linarith [hest, hsplit, hp1, hp2]
  have hsqrt : (1 - τ * rotheThreshold χ γs ML) * √(weightedL2SqNorm Real.exp curr) ≤
      √(weightedL2SqNorm Real.exp prev) + √(weightedL2SqNorm Real.exp rem) := by
    rcases eq_or_lt_of_le (Real.sqrt_nonneg (weightedL2SqNorm Real.exp curr)) with h0 | hpos
    · rw [← h0, mul_zero]; positivity
    · have h2 : (1 - τ * rotheThreshold χ γs ML) * (√(weightedL2SqNorm Real.exp curr)) ^ 2 ≤
          (√(weightedL2SqNorm Real.exp prev) + √(weightedL2SqNorm Real.exp rem)) *
            √(weightedL2SqNorm Real.exp curr) := by
        rw [Real.sq_sqrt hEcur_nn]
        have hderiv_nn : 0 ≤ τ * χ * weightedL2SqNorm Real.exp (deriv curr) :=
          mul_nonneg (mul_nonneg hτ.le hχ.le) hEcur'_nn
        linarith
      have hsq' : (1 - τ * rotheThreshold χ γs ML) * √(weightedL2SqNorm Real.exp curr) *
          √(weightedL2SqNorm Real.exp curr) ≤
          (√(weightedL2SqNorm Real.exp prev) + √(weightedL2SqNorm Real.exp rem)) *
            √(weightedL2SqNorm Real.exp curr) := by linarith
      exact le_of_mul_le_mul_right hsq' hpos
  have htele : (1 / 2) * weightedL2SqNorm Real.exp curr +
      τ * χ * weightedL2SqNorm Real.exp (deriv curr) ≤
      (1 / 2) * weightedL2SqNorm Real.exp prev +
        τ * rotheThreshold χ γs ML * weightedL2SqNorm Real.exp curr +
        √(weightedL2SqNorm Real.exp rem) * √(weightedL2SqNorm Real.exp curr) := by
    have hsq : 0 ≤ (√(weightedL2SqNorm Real.exp prev) - √(weightedL2SqNorm Real.exp curr)) ^ 2 :=
      sq_nonneg _
    have hEprev_nn : 0 ≤ weightedL2SqNorm Real.exp prev :=
      weightedL2SqNorm_nonneg (fun x _ ↦ (Real.exp_pos x).le) prev
    rw [sub_sq, Real.sq_sqrt hEprev_nn, Real.sq_sqrt hEcur_nn] at hsq
    linarith
  exact ⟨hsqrt, htele⟩

/-- Elliptic absorption constant for `U'', U''', U'` in terms of `(χ, Mγ, ML)`. -/
noncomputable def ellipticAbsorbConst (χ Mγ ML : ℝ) : ℝ :=
  let B := h3BootstrapConst χ Mγ
  let κ := 2 * B * ML ^ 2
  let C2 := 2 * B + κ ^ 2 + 4 * B + 1
  (1 + B) * (1 + C2) * (ML ^ 2 + 4)

theorem ellipticAbsorbConst_def (χ Mγ ML : ℝ) : ellipticAbsorbConst χ Mγ ML =
    let B := h3BootstrapConst χ Mγ
    let κ := 2 * B * ML ^ 2
    let C2 := 2 * B + κ ^ 2 + 4 * B + 1
    (1 + B) * (1 + C2) * (ML ^ 2 + 4) := by rfl

theorem ellipticAbsorbConst_pos {χ Mγ : ℝ} (ML : ℝ) (hχ : 0 < χ) (hMγ : 0 ≤ Mγ) :
    0 < ellipticAbsorbConst χ Mγ ML := by
  have hB := h3BootstrapConst_pos hχ hMγ
  rw [ellipticAbsorbConst_def]; positivity

theorem elliptic_d2_absorption {χ Mγ ML γs : ℝ} {Ls G U : ℝ → ℂ} {LsR : ℝ → ℝ}
    (hχ : 0 < χ) (hγ : |γs| ≤ Mγ) (hLs : ∀ x ∈ Icc 0 1, |LsR x| ≤ ML)
    (hU0 : ContinuousOn U (Icc 0 1)) (hU1 : ContinuousOn (deriv U) (Icc 0 1))
    (hU2 : ContinuousOn (iteratedDeriv 2 U) (Icc 0 1))
    (hU3 : ContinuousOn (iteratedDeriv 3 U) (Icc 0 1))
    (hUd : ∀ x ∈ Icc 0 1, HasDerivAt U (deriv U x) x ∧
      HasDerivAt (deriv U) (iteratedDeriv 2 U x) x ∧
      HasDerivAt (iteratedDeriv 2 U) (iteratedDeriv 3 U x) x)
    (hbc0 : U 0 = 0) (hbc1 : U 1 = 0) (hG : ContinuousOn G (Icc 0 1))
    (hLs_eq : ∀ x ∈ Icc 0 1, Ls x = (LsR x : ℂ))
    (hpde : ∀ x ∈ Icc 0 1, Complex.I * (χ : ℂ) * iteratedDeriv 3 U x +
      (γs : ℂ) * iteratedDeriv 2 U x = -Complex.I * Ls x * deriv U x + G x) :
    let C := ellipticAbsorbConst χ Mγ ML
    (∀ x ∈ Icc 0 1, ‖iteratedDeriv 2 U x‖ ≤ √C * (√(l2SqNorm U) + √(l2SqNorm G))) ∧
      √(l2SqNorm (iteratedDeriv 2 U)) ≤ √C * (√(l2SqNorm U) + √(l2SqNorm G)) ∧
      √(l2SqNorm (iteratedDeriv 3 U)) ≤ √C * (√(l2SqNorm U) + √(l2SqNorm G)) ∧
      √(l2SqNorm (deriv U)) ≤ √C * (√(l2SqNorm U) + √(l2SqNorm G)) := by
  intro C
  have hMγ0 : 0 ≤ Mγ := (abs_nonneg γs).trans hγ
  have hML0 : 0 ≤ ML := (abs_nonneg (LsR 0)).trans (hLs 0 (left_mem_Icc.2 zero_le_one))
  let B := h3BootstrapConst χ Mγ
  have hB : 0 < B := h3BootstrapConst_pos hχ hMγ0
  have hboot := h3_bootstrap_of_dispersive_op hχ hγ hU0 hU1 hU2 hU3
    (fun x hx ↦ hUd x (Ioo_subset_Icc_self hx))
  let H := fun x ↦ Complex.I * (χ : ℂ) * iteratedDeriv 3 U x + (γs : ℂ) * iteratedDeriv 2 U x
  have hHc : ContinuousOn H (Icc 0 1) :=
    (continuousOn_const.mul hU3).add (continuousOn_const.mul hU2)
  have hH_bd : l2SqNorm H ≤ 2 * ML ^ 2 * l2SqNorm (deriv U) + 2 * l2SqNorm G := by
    have hiH := (hHc.norm.pow 2).intervalIntegrable_of_Icc (μ := volume) zero_le_one
    have hiU1 : IntervalIntegrable (fun x ↦ 2 * ML ^ 2 * ‖deriv U x‖ ^ 2) volume 0 1 :=
      ((hU1.norm.pow 2).intervalIntegrable_of_Icc (μ := volume) zero_le_one).const_mul _
    have hiG : IntervalIntegrable (fun x ↦ 2 * ‖G x‖ ^ 2) volume 0 1 :=
      ((hG.norm.pow 2).intervalIntegrable_of_Icc (μ := volume) zero_le_one).const_mul _
    rw [l2SqNorm_apply H, show 2 * ML ^ 2 * l2SqNorm (deriv U) =
        ∫ x in (0 : ℝ)..1, 2 * ML ^ 2 * ‖deriv U x‖ ^ 2 by
      rw [l2SqNorm_apply, ← intervalIntegral.integral_const_mul],
      show 2 * l2SqNorm G = ∫ x in (0 : ℝ)..1, 2 * ‖G x‖ ^ 2 by
        rw [l2SqNorm_apply, ← intervalIntegral.integral_const_mul],
      ← intervalIntegral.integral_add hiU1 hiG]
    refine intervalIntegral.integral_mono_on zero_le_one hiH (hiU1.add hiG) fun x hx ↦ ?_
    have hpt : ‖H x‖ ≤ ML * ‖deriv U x‖ + ‖G x‖ := by
      dsimp only [H]; rw [hpde x hx]
      refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, hLs_eq x hx,
        Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hLs x hx) (norm_nonneg _)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hpt 2
    have hq : 0 ≤ (ML * ‖deriv U x‖ - ‖G x‖) ^ 2 := sq_nonneg _
    linarith [show (ML * ‖deriv U x‖ + ‖G x‖) ^ 2 =
      ML ^ 2 * ‖deriv U x‖ ^ 2 + 2 * (ML * ‖deriv U x‖) * ‖G x‖ + ‖G x‖ ^ 2 by ring,
      show (ML * ‖deriv U x‖ - ‖G x‖) ^ 2 =
        ML ^ 2 * ‖deriv U x‖ ^ 2 - 2 * (ML * ‖deriv U x‖) * ‖G x‖ + ‖G x‖ ^ 2 by ring]
  have hd1 := l2_deriv_sq_le_l2_mul_l2_d2 hU0 hU1 hU2
    (fun x hx ↦ ⟨(hUd x (Ioo_subset_Icc_self hx)).1, (hUd x (Ioo_subset_Icc_self hx)).2.1⟩)
    hbc0 hbc1
  let κ := 2 * B * ML ^ 2
  have hκ0 : 0 ≤ κ := by positivity
  have hy_abs : 2 * B * ML ^ 2 * l2SqNorm (deriv U) ≤
      (1 / 2) * l2SqNorm (iteratedDeriv 2 U) + (κ ^ 2 / 2) * l2SqNorm U := by
    have hsq : 0 ≤ (√(l2SqNorm (iteratedDeriv 2 U)) - κ * √(l2SqNorm U)) ^ 2 / 2 := by positivity
    rw [sub_sq, Real.sq_sqrt (l2SqNorm_nonneg _), mul_pow, Real.sq_sqrt (l2SqNorm_nonneg _)] at hsq
    have hm := mul_le_mul_of_nonneg_left hd1 hκ0
    linarith
  have h2_boot : l2SqNorm (iteratedDeriv 2 U) ≤
      B * (l2SqNorm U + (2 * ML ^ 2 * l2SqNorm (deriv U) + 2 * l2SqNorm G)) :=
    hboot.2.1.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hH_bd) hB.le)
  let C2 := 2 * B + κ ^ 2 + 4 * B + 1
  have hC2_ge : 1 ≤ C2 := by dsimp [C2]; linarith [hB.le, sq_nonneg κ]
  have hl2_2 : l2SqNorm (iteratedDeriv 2 U) ≤ C2 * (l2SqNorm U + l2SqNorm G) := by
    have h1 : l2SqNorm (iteratedDeriv 2 U) ≤
        (2 * B + κ ^ 2) * l2SqNorm U + 4 * B * l2SqNorm G := by
      have hm : B * (l2SqNorm U + (2 * ML ^ 2 * l2SqNorm (deriv U) + 2 * l2SqNorm G)) =
          B * l2SqNorm U + 2 * B * ML ^ 2 * l2SqNorm (deriv U) + 2 * B * l2SqNorm G := by ring
      linarith
    have hU_nn := l2SqNorm_nonneg U; have hG_nn := l2SqNorm_nonneg G
    dsimp [C2]; nlinarith
  have hl2_1 : l2SqNorm (deriv U) ≤ ((1 + C2) / 2) * (l2SqNorm U + l2SqNorm G) := by
    have hsq : 0 ≤ (√(l2SqNorm U) - √(l2SqNorm (iteratedDeriv 2 U))) ^ 2 := sq_nonneg _
    rw [sub_sq, Real.sq_sqrt (l2SqNorm_nonneg _), Real.sq_sqrt (l2SqNorm_nonneg _)] at hsq
    linarith [l2SqNorm_nonneg G]
  have hUH : l2SqNorm U + l2SqNorm H ≤
      (ML ^ 2 * (1 + C2) + 3) * (l2SqNorm U + l2SqNorm G) := by
    have h1 : 2 * ML ^ 2 * l2SqNorm (deriv U) ≤ ML ^ 2 * (1 + C2) * (l2SqNorm U + l2SqNorm G) := by
      calc 2 * ML ^ 2 * l2SqNorm (deriv U)
          ≤ 2 * ML ^ 2 * (((1 + C2) / 2) * (l2SqNorm U + l2SqNorm G)) :=
            mul_le_mul_of_nonneg_left hl2_1 (by positivity)
        _ = ML ^ 2 * (1 + C2) * (l2SqNorm U + l2SqNorm G) := by ring
    have hU_nn := l2SqNorm_nonneg U; have hG_nn := l2SqNorm_nonneg G
    linarith
  have hsum_nn : 0 ≤ l2SqNorm U + l2SqNorm G := add_nonneg (l2SqNorm_nonneg U) (l2SqNorm_nonneg G)
  have hC_eq : C = (1 + B) * (1 + C2) * (ML ^ 2 + 4) := by
    dsimp only [C]; rw [ellipticAbsorbConst_def]
  have hb1 : (1 + C2) / 2 ≤ C := by rw [hC_eq]; nlinarith
  have hb2 : B * (ML ^ 2 * (1 + C2) + 3) ≤ C := by rw [hC_eq]; nlinarith [sq_nonneg ML]
  have hC_pos : 0 < C := ellipticAbsorbConst_pos ML hχ hMγ0
  have hfin : ∀ y : ℝ, 0 ≤ y → y ≤ C * (l2SqNorm U + l2SqNorm G) →
      √y ≤ √C * (√(l2SqNorm U) + √(l2SqNorm G)) := fun y _ hy ↦ by
    calc √y ≤ √(C * (l2SqNorm U + l2SqNorm G)) := Real.sqrt_le_sqrt hy
      _ = √C * √(l2SqNorm U + l2SqNorm G) := Real.sqrt_mul hC_pos.le _
      _ ≤ √C * (√(l2SqNorm U) + √(l2SqNorm G)) := mul_le_mul_of_nonneg_left
          (sqrt_add_le (l2SqNorm_nonneg U) (l2SqNorm_nonneg G)) (Real.sqrt_nonneg C)
  have h3a : l2SqNorm (iteratedDeriv 2 U) ≤ C * (l2SqNorm U + l2SqNorm G) :=
    (hboot.2.1.trans (mul_le_mul_of_nonneg_left hUH hB.le)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hb2 hsum_nn)
  have h3b : l2SqNorm (iteratedDeriv 3 U) ≤ C * (l2SqNorm U + l2SqNorm G) :=
    (hboot.2.2.trans (mul_le_mul_of_nonneg_left hUH hB.le)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hb2 hsum_nn)
  have h1a : l2SqNorm (deriv U) ≤ C * (l2SqNorm U + l2SqNorm G) :=
    hl2_1.trans (mul_le_mul_of_nonneg_right hb1 hsum_nn)
  refine ⟨fun x hx ↦ ?_, hfin _ (l2SqNorm_nonneg _) h3a, hfin _ (l2SqNorm_nonneg _) h3b,
    hfin _ (l2SqNorm_nonneg _) h1a⟩
  have hpt : ‖iteratedDeriv 2 U x‖ ^ 2 ≤ C * (l2SqNorm U + l2SqNorm G) :=
    ((hboot.1 x hx).trans (mul_le_mul_of_nonneg_left hUH hB.le)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hb2 hsum_nn)
  exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (hfin _ (sq_nonneg _) hpt)

theorem sum_tau_sub_telescope (f : ℕ → ℝ) (k : ℕ) :
    ∑ j ∈ Finset.Icc 1 k, (f (j - 1) - f j) = f 0 - f k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), ih, Nat.add_sub_cancel]; ring

theorem gridTime_succ_sub_le {S : ℝ} (hS : 0 ≤ S) (N j : ℕ) :
    |gridTime S N (j + 1) - gridTime S N j| ≤ S / N := by
  have hτ : 0 ≤ S / N := div_nonneg hS (Nat.cast_nonneg N)
  have hle : gridTime S N j ≤ gridTime S N (j + 1) := by
    rw [gridTime_apply, gridTime_apply]
    refine min_le_min ?_ le_rfl
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.le_succ j)) hτ
  rw [abs_of_nonneg (sub_nonneg.2 hle), gridTime_apply, gridTime_apply]
  rcases le_or_gt S ((j : ℝ) * (S / N)) with hSja | hjS
  · rw [min_eq_right hSja, min_eq_right (hSja.trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.le_succ j)) hτ)), sub_self]
    exact hτ
  · rw [min_eq_left hjS.le]
    have hm : min (((j + 1 : ℕ) : ℝ) * (S / N)) S ≤ ((j : ℝ) + 1) * (S / N) :=
      (min_le_left _ _).trans_eq (by push_cast; ring)
    linarith

theorem sum_tau_shift_one_le {f : ℕ → ℝ} (hf : ∀ j, 0 ≤ f j) {k N : ℕ} (hk : k ≤ N) :
    ∑ j ∈ Finset.Icc 1 k, f (j - 1) ≤ f 0 + ∑ i ∈ Finset.Icc 1 N, f i := by
  have hre : ∀ m : ℕ, ∑ j ∈ Finset.Icc 1 (m + 1), f (j - 1) = f 0 + ∑ i ∈ Finset.Icc 1 m, f i := by
    intro m
    induction m with
    | zero => simp only [zero_add, Finset.Icc_self, Finset.sum_singleton, Nat.sub_self,
        Order.lt_one_iff, Finset.Icc_eq_empty_of_lt, Finset.sum_empty, add_zero]
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos (m + 1)), ih,
        Finset.sum_Icc_succ_top (Nat.succ_pos m)]
      simp only [Nat.add_sub_cancel]; ring
  cases k with
  | zero =>
    simp only [Order.lt_one_iff, Finset.Icc_eq_empty_of_lt, Finset.sum_empty]
    exact add_nonneg (hf 0) (Finset.sum_nonneg fun i _ ↦ hf i)
  | succ m =>
    rw [hre m]
    exact add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc_right (Nat.le_of_succ_le hk)) fun i _ _ ↦ hf i)

theorem sum_tau_shift_two_le {f : ℕ → ℝ} (hf : ∀ j, 0 ≤ f j) {k N : ℕ} (hk : k ≤ N) :
    ∑ j ∈ Finset.Icc 1 k, f (j - 2) ≤ 2 * f 0 + ∑ i ∈ Finset.Icc 1 N, f i := by
  have hstep : ∀ m : ℕ,
      ∑ j ∈ Finset.Icc 1 (m + 2), f (j - 2) = f 0 + ∑ i ∈ Finset.Icc 1 (m + 1), f (i - 1) := by
    intro m
    induction m with
    | zero =>
      rw [Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 2),
        Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 1)]
      simp only [Order.lt_one_iff, Finset.Icc_eq_empty_of_lt, Finset.sum_empty, zero_add,
        Nat.sub_eq_zero_of_le (by norm_num : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton]
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1 + 2), ih,
        Finset.sum_Icc_succ_top (a := 1) (b := m + 1) (by omega)]
      simp only [show m + 1 + 2 - 2 = m + 1 by omega, show m + 1 + 1 - 1 = m + 1 by omega]
      ring
  cases k with
  | zero =>
    simp only [Order.lt_one_iff, Finset.Icc_eq_empty_of_lt, Finset.sum_empty]
    exact add_nonneg (mul_nonneg (by norm_num) (hf 0)) (Finset.sum_nonneg fun i _ ↦ hf i)
  | succ m =>
    cases m with
    | zero =>
      simp only [zero_add, Finset.Icc_self, Finset.sum_singleton, Nat.sub_eq_zero_of_le
        (by norm_num : 1 ≤ 2)]
      linarith [hf 0, Finset.sum_nonneg fun i (_ : i ∈ Finset.Icc 1 N) ↦ hf i]
    | succ p =>
      rw [hstep p]
      linarith [sum_tau_shift_one_le hf (Nat.le_of_succ_le hk)]

end EnergyHelpers

section InitVelBounds

theorem iteratedDeriv_star (n : ℕ) (f : ℝ → ℂ) (x : ℝ) :
    iteratedDeriv n (fun y ↦ star (f y)) x = star (iteratedDeriv n f x) := by
  have hd : ∀ (g : ℝ → ℂ) (y : ℝ), deriv (fun z ↦ star (g z)) y = star (deriv g y) := fun g y ↦ by
    by_cases hg : DifferentiableAt ℝ g y
    · exact (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt y
        hg.hasDerivAt).deriv
    · have hsg : ¬ DifferentiableAt ℝ (fun z ↦ star (g z)) y := fun h ↦
        hg ((show (fun z ↦ star (star (g z))) = g from funext fun z ↦ star_star _) ▸
          (Complex.conjCLE.toContinuousLinearMap.differentiableAt.comp y h))
      rw [deriv_zero_of_not_differentiableAt hsg, deriv_zero_of_not_differentiableAt hg, star_zero]
  induction n generalizing f x with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ,
      show iteratedDeriv n (fun y ↦ star (f y)) = fun y ↦ star (iteratedDeriv n f y) from
        funext (ih f), hd]

theorem norm_iteratedDeriv_mul_le {n : ℕ} {f g : ℝ → ℂ} {x Cf Cg : ℝ}
    (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) (hCf : 0 ≤ Cf)
    (hf_bd : ∀ i ≤ n, ‖iteratedDeriv i f x‖ ≤ Cf)
    (hg_bd : ∀ i ≤ n, ‖iteratedDeriv i g x‖ ≤ Cg) :
    ‖iteratedDeriv n (fun y ↦ f y * g y) x‖ ≤ 2 ^ n * Cf * Cg := by
  rw [iteratedDeriv_fun_mul hf hg]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i ∈ Finset.range (n + 1),
        ‖(n.choose i : ℂ) * iteratedDeriv i f x * iteratedDeriv (n - i) g x‖
      = ∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℝ) * ‖iteratedDeriv i f x‖ * ‖iteratedDeriv (n - i) g x‖ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [norm_mul, norm_mul, Complex.norm_natCast]
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * Cf * Cg := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hin : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hf_bd i hin) (Nat.cast_nonneg _))
          (hg_bd (n - i) (Nat.sub_le n i)) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hCf)
    _ = (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) * (Cf * Cg) := by
        simp_rw [mul_assoc, ← Finset.sum_mul]
    _ = 2 ^ n * Cf * Cg := by
        rw [← Nat.cast_sum, Nat.sum_range_choose n]; push_cast; ring

theorem rotheInitVel_norm_bounds (α β : ℝ → ℝ) (γ χ M₀ : ℝ) :
    ∃ C₀ ≥ 0, ∀ (u₀ : ℝ → ℂ) (B₀ : ℝ), ContDiff ℝ 6 u₀ → 0 ≤ B₀ → B₀ ≤ M₀ →
      (∀ j ≤ 6, ∀ x ∈ Icc 0 1, ‖iteratedDeriv j u₀ x‖ ≤ B₀) →
      ∀ j ≤ 3, ∀ x ∈ Icc 0 1, ‖iteratedDeriv j (rotheInitVel α β γ χ u₀) x‖ ≤ C₀ * B₀ := by
  let a0 := (β 0 - α 0) ^ 3 * (-deriv α 0 * widthInv α β 0)
  let a1 := -(β 0 - α 0) ^ 3 * ((deriv β 0 - deriv α 0) * widthInv α β 0)
  let cγ := |γ * (β 0 - α 0)|; let cL := |a0| + |a1|; let cη := |(β 0 - α 0) ^ 3|
  let C₀ := |χ| + cγ + 8 * cL + 64 * cη * M₀ ^ 2
  refine ⟨C₀, by dsimp [C₀, cγ, cL, cη]; positivity,
    fun u₀ B₀ hu₀ hB₀ hBM hbd j hj x hx ↦ ?_⟩
  let fL : ℝ → ℂ := fun y ↦ (((β 0 - α 0) ^ 3 * coeffL α β y 0 : ℝ) : ℂ)
  have hfL_eq : fL = fun y : ℝ ↦ (a0 : ℂ) + (a1 : ℂ) * (y : ℂ) := by
    ext y; dsimp [fL, a0, a1]; simp only [coeffL_apply]; push_cast; ring
  have hfL_cd : ContDiff ℝ 3 fL := by
    rw [hfL_eq]
    exact contDiff_const.add (contDiff_const.mul Complex.ofRealCLM.contDiff)
  have hfL_bd : ∀ i ≤ 3, ‖iteratedDeriv i fL x‖ ≤ cL := fun i _ ↦ by
    have hca : ContDiffAt ℝ i (fun _ : ℝ ↦ (a0 : ℂ)) x := contDiff_const.contDiffAt
    have hcb : ContDiffAt ℝ i (fun y : ℝ ↦ (a1 : ℂ) * (y : ℂ)) x :=
      (contDiff_const.mul Complex.ofRealCLM.contDiff).contDiffAt
    rw [hfL_eq, iteratedDeriv_fun_add hca hcb, iteratedDeriv_const_mul_field]
    have hd1 : deriv (fun y : ℝ ↦ (y : ℂ)) = fun _ ↦ (1 : ℂ) := funext fun y ↦ by
      simpa [Function.comp_def] using
        (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_id' y)).deriv
    have hx1 : |x| ≤ 1 := abs_le.2 ⟨by linarith [hx.1], hx.2⟩
    rcases i with _ | _ | i
    · simp only [iteratedDeriv_zero]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, Real.norm_eq_abs]
      nlinarith [abs_nonneg a1]
    · have h1a : iteratedDeriv 1 (fun _ : ℝ ↦ (a0 : ℂ)) x = 0 := by simp
      have h1y : iteratedDeriv 1 (fun y : ℝ ↦ (y : ℂ)) x = 1 := by
        rw [iteratedDeriv_one, hd1]
      rw [h1a, h1y, zero_add, mul_one, Complex.norm_real, Real.norm_eq_abs]
      dsimp [cL]; linarith [abs_nonneg a0]
    · have h2a : iteratedDeriv (i + 2) (fun _ : ℝ ↦ (a0 : ℂ)) x = 0 := by
        rw [iteratedDeriv_const]; simp
      have h2y : iteratedDeriv (i + 2) (fun y : ℝ ↦ (y : ℂ)) x = 0 := by
        rw [iteratedDeriv_succ', hd1, iteratedDeriv_const]; simp
      rw [h2a, h2y, mul_zero, add_zero, norm_zero]; dsimp [cL]; positivity
  have hu3 : ContDiff ℝ 3 u₀ := hu₀.of_le (by norm_num)
  have hus : ContDiff ℝ 3 (fun y ↦ star (u₀ y)) := Complex.conjCLE.contDiff.comp hu3
  have h1c : ContDiff ℝ 3 (deriv u₀) := by
    simpa [iteratedDeriv_one] using (contDiff_iteratedDeriv_of_add (n := 1) (m := 5) hu₀).of_le
      (by norm_num)
  have h2c : ContDiff ℝ 3 (iteratedDeriv 2 u₀) :=
    (contDiff_iteratedDeriv_of_add (n := 2) (m := 4) hu₀).of_le (by norm_num)
  have h3c : ContDiff ℝ 3 (iteratedDeriv 3 u₀) :=
    contDiff_iteratedDeriv_of_add (n := 3) (m := 3) hu₀
  have hLu_cd : ContDiff ℝ 3 (fun y ↦ fL y * deriv u₀ y) := hfL_cd.mul h1c
  have hns_cd : ContDiff ℝ 3 (fun y ↦ u₀ y * star (u₀ y)) := hu3.mul hus
  have hcub_cd : ContDiff ℝ 3 (fun y ↦ ((‖u₀ y‖ ^ 2 : ℝ) : ℂ) * u₀ y) := by
    rw [show (fun y ↦ ((‖u₀ y‖ ^ 2 : ℝ) : ℂ) * u₀ y) = fun y ↦ (u₀ y * star (u₀ y)) * u₀ y from
      funext fun y ↦ by rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]]
    exact hns_cd.mul hu3
  have hshift : ∀ (m i : ℕ), i ≤ 3 → m ≤ 3 →
      ‖iteratedDeriv i (iteratedDeriv m u₀) x‖ ≤ B₀ := fun m i hi hm ↦ by
    rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, ← Function.iterate_add_apply,
      ← iteratedDeriv_eq_iterate]
    exact hbd (i + m) (by omega) x hx
  have hj_n : (j : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hj
  have hLu_bd : ‖iteratedDeriv j (fun y ↦ fL y * deriv u₀ y) x‖ ≤ 8 * cL * B₀ := by
    refine (norm_iteratedDeriv_mul_le (hfL_cd.of_le hj_n).contDiffAt
      (h1c.of_le hj_n).contDiffAt (by dsimp [cL]; positivity)
      (fun i hi ↦ hfL_bd i (hi.trans hj)) (fun i hi ↦ by
        rw [← iteratedDeriv_one]; exact hshift 1 i (hi.trans hj) (by norm_num))).trans ?_
    have hpow : (2 : ℝ) ^ j ≤ 8 := by
      have hp : (2 : ℝ) ^ j ≤ 2 ^ 3 := pow_le_pow_right₀ (by norm_num) hj
      linarith [show (2 : ℝ) ^ 3 = 8 by norm_num]
    nlinarith [mul_nonneg (by dsimp [cL]; positivity : 0 ≤ cL) hB₀]
  have hns_bd : ∀ i ≤ 3, ‖iteratedDeriv i (fun y ↦ u₀ y * star (u₀ y)) x‖ ≤ 8 * B₀ ^ 2 := by
    intro i hi
    have hi_n : (i : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hi
    refine (norm_iteratedDeriv_mul_le (hu3.of_le hi_n).contDiffAt
      (hus.of_le hi_n).contDiffAt hB₀ (fun m hm ↦ hbd m (by omega) x hx)
      (fun m hm ↦ by rw [iteratedDeriv_star, norm_star]; exact hbd m (by omega) x hx)).trans ?_
    have hpow : (2 : ℝ) ^ i ≤ 8 := (pow_le_pow_right₀ (by norm_num) hi).trans_eq (by norm_num)
    nlinarith [sq_nonneg B₀]
  have hcub_bd : ‖iteratedDeriv j (fun y ↦ ((‖u₀ y‖ ^ 2 : ℝ) : ℂ) * u₀ y) x‖ ≤
      64 * M₀ ^ 2 * B₀ := by
    have heq : (fun y ↦ ((‖u₀ y‖ ^ 2 : ℝ) : ℂ) * u₀ y) = fun y ↦ (u₀ y * star (u₀ y)) * u₀ y := by
      ext y; rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [heq]
    refine (norm_iteratedDeriv_mul_le (hns_cd.of_le hj_n).contDiffAt
      (hu3.of_le hj_n).contDiffAt (by positivity)
      (fun i hi ↦ hns_bd i (hi.trans hj)) (fun i hi ↦ hbd i (by omega) x hx)).trans ?_
    have hpow : (2 : ℝ) ^ j ≤ 8 := (pow_le_pow_right₀ (by norm_num) hj).trans_eq (by norm_num)
    have hb3 : B₀ ^ 3 ≤ M₀ ^ 2 * B₀ := by
      rw [show B₀ ^ 3 = B₀ ^ 2 * B₀ by ring]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hB₀ hBM 2) hB₀
    nlinarith [sq_nonneg B₀, mul_nonneg hB₀ (sq_nonneg B₀)]
  have hV_eq : rotheInitVel α β γ χ u₀ = fun y ↦
      (Complex.I * Complex.I * (χ : ℂ)) * iteratedDeriv 3 u₀ y +
        (Complex.I * ((γ * (β 0 - α 0) : ℝ) : ℂ)) * iteratedDeriv 2 u₀ y +
        (Complex.I * Complex.I) * (fL y * deriv u₀ y) -
        (Complex.I * (((β 0 - α 0) ^ 3 : ℝ) : ℂ)) * (((‖u₀ y‖ ^ 2 : ℝ) : ℂ) * u₀ y) := by
    ext y; simp only [rotheInitVel_apply, fL]; ring
  rw [hV_eq, iteratedDeriv_fun_sub
      ((((contDiff_const.mul h3c).add (contDiff_const.mul h2c)).add
        (contDiff_const.mul hLu_cd)).of_le hj_n).contDiffAt
      ((contDiff_const.mul hcub_cd).of_le hj_n).contDiffAt,
    iteratedDeriv_fun_add
      (((contDiff_const.mul h3c).add (contDiff_const.mul h2c)).of_le hj_n).contDiffAt
      ((contDiff_const.mul hLu_cd).of_le hj_n).contDiffAt,
    iteratedDeriv_fun_add
      ((contDiff_const.mul h3c).of_le hj_n).contDiffAt
      ((contDiff_const.mul h2c).of_le hj_n).contDiffAt,
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]
  have n3 : ‖(Complex.I * Complex.I * (χ : ℂ)) * iteratedDeriv j (iteratedDeriv 3 u₀) x‖ ≤
      |χ| * B₀ := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, one_mul, Complex.norm_real,
      Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hshift 3 j hj (by norm_num)) (abs_nonneg _)
  have n2 : ‖(Complex.I * ((γ * (β 0 - α 0) : ℝ) : ℂ)) * iteratedDeriv j (iteratedDeriv 2 u₀) x‖ ≤
      cγ * B₀ := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hshift 2 j hj (by norm_num)) (abs_nonneg _)
  have n1 : ‖(Complex.I * Complex.I) * iteratedDeriv j (fun y ↦ fL y * deriv u₀ y) x‖ ≤
      8 * cL * B₀ := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, one_mul]; exact hLu_bd
  have n0 : ‖(Complex.I * (((β 0 - α 0) ^ 3 : ℝ) : ℂ)) *
      iteratedDeriv j (fun y ↦ ((‖u₀ y‖ ^ 2 : ℝ) : ℂ) * u₀ y) x‖ ≤ 64 * cη * M₀ ^ 2 * B₀ := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left hcub_bd (abs_nonneg _)).trans_eq (by dsimp [cη]; ring)
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add n3 n2)) n1)) n0).trans_eq ?_)
  dsimp [C₀]; ring

end InitVelBounds

section StepABounds
variable {α₀ β₀ γ χ T Mγ ML : ℝ} {α β : ℝ → ℝ}

theorem rotheU_stepA_bounds (hT : 0 < T) (hχ : 0 < χ)
    (hw : IsBoundedMovingWidth α β α₀ β₀) (hα : ContDiff ℝ 3 α) (hβ : ContDiff ℝ 3 β)
    (hMγ0 : 0 ≤ Mγ) (hML0 : 0 ≤ ML)
    (hbd : ∀ s ∈ Icc 0 (reparamHorizon α β T),
      |reparamGamma α β γ T s| ≤ Mγ ∧ ∀ x ∈ Icc 0 1, |reparamL α β T x s| ≤ ML) :
    ∃ C_A ≥ 0, ∀ (N : ℕ) (u₀ : ℝ → ℂ) (B₀ : ℝ), 0 < N →
      (reparamHorizon α β T / N) * rotheThreshold χ Mγ ML ≤ 1 / 2 →
      ContDiff ℝ 6 u₀ → 0 ≤ B₀ → (∀ j ≤ 6, ∀ x ∈ Icc 0 1, ‖iteratedDeriv j u₀ x‖ ≤ B₀) →
      ∀ k ≤ N,
        √(weightedL2SqNorm Real.exp (rotheU α β γ χ T u₀ N k)) ≤ C_A * B₀ ∧
        √(l2SqNorm (rotheU α β γ χ T u₀ N k)) ≤ C_A * B₀ ∧
        ∑ j ∈ Finset.Icc 1 k,
          (reparamHorizon α β T / N) * l2SqNorm (deriv (rotheU α β γ χ T u₀ N j)) ≤
          C_A ^ 2 * B₀ ^ 2 := by
  let S := reparamHorizon α β T
  let K := rotheThreshold χ Mγ ML
  let C₁ := √(Real.exp 1) * Real.exp (2 * S * K)
  let C_A := max C₁ (√((Real.exp 1 / 2 + S * K * C₁ ^ 2) / χ))
  have hS : 0 < S := reparamHorizon_pos hT hw hα hβ
  have hK : 0 < K := rotheThreshold_pos hχ Mγ ML
  refine ⟨C_A, le_max_of_le_left (by positivity), fun N u₀ B₀ hN hsmall hu₀ hB₀ hbd_u k hkN ↦ ?_⟩
  let τ := S / N
  have hτ : 0 < τ := div_pos hS (Nat.cast_pos.2 hN)
  have hU_spec := rotheU_step_spec hT hχ hN hw hα hβ hu₀.continuous.continuousOn
    hMγ0 hML0 hbd hsmall
  let z : ℕ → ℝ := fun m ↦ √(weightedL2SqNorm Real.exp (rotheU α β γ χ T u₀ N m))
  have hz_step : ∀ j ∈ Finset.Icc 1 N, (1 - τ * K) * z j ≤ z (j - 1) := fun j hj ↦ by
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by have := (Finset.mem_Icc.1 hj).1; omega⟩
    have hsol := rotheU_isRotheStepSol hT hχ hN hw hα hβ hu₀.continuous.continuousOn
      hMγ0 hML0 hbd hsmall m
    have hs := gridTime_mem hS.le N (m + 1)
    have hKz : rotheThreshold χ (reparamGamma α β γ T (gridTime S N (m + 1))) ML ≤ K := by
      dsimp only [K]
      rw [rotheThreshold_apply, rotheThreshold_apply, ← sq_abs (reparamGamma α β γ T _)]
      linarith [div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hbd _ hs).1 2) hχ.le]
    have hsplit := rotheStep_split_est
      (γs := reparamGamma α β γ T (gridTime S N (m + 1)))
      (Ls := fun x ↦ reparamL α β T x (gridTime S N (m + 1)))
      (Vs := fun x ↦ reparamEta α β T (gridTime S N (m + 1)) *
        ‖rotheU α β γ χ T u₀ N m x‖ ^ 2)
      (rem := 0) (curr := rotheU α β γ χ T u₀ N (m + 1)) hχ hτ (continuousOn_reparamL_x α β T _)
      (continuousOn_const.mul ((hU_spec m).1.norm.pow 2)) (hU_spec m).1
      (continuousOn_const (c := (0 : ℂ))) (hbd _ hs).2
      (by simpa only [Pi.zero_apply, add_zero] using hsol)
    have hleft : (1 - τ * K) * z (m + 1) ≤
        (1 - τ * rotheThreshold χ (reparamGamma α β γ T (gridTime S N (m + 1))) ML) * z (m + 1) :=
      mul_le_mul_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_left hKz hτ.le])
        (Real.sqrt_nonneg _)
    have hz0 : weightedL2SqNorm Real.exp (0 : ℝ → ℂ) = 0 := by
      simp [weightedL2SqNorm_apply]
    simpa [z, hz0] using hleft.trans hsplit.1
  have hl2_u0 : √(l2SqNorm u₀) ≤ B₀ := by
    refine Real.sqrt_le_iff.2 ⟨hB₀, ?_⟩
    rw [l2SqNorm_apply]
    have hint := ((hu₀.continuous.norm.pow 2).continuousOn).intervalIntegrable_of_Icc
      (μ := volume) zero_le_one
    have hm := intervalIntegral.integral_mono_on zero_le_one hint intervalIntegrable_const
      fun x hx ↦ pow_le_pow_left₀ (norm_nonneg _) (hbd_u 0 (Nat.zero_le 6) x hx) 2
    simpa using hm
  have hz0_bd : z 0 ≤ √(Real.exp 1) * B₀ := by
    dsimp [z]; rw [rotheU_zero]
    exact (sqrt_weighted_le_l2SqNorm hu₀.continuous.continuousOn).trans
      (mul_le_mul_of_nonneg_left hl2_u0 (Real.sqrt_nonneg _))
  have hz_k_bd : ∀ m ≤ N, z m ≤ C₁ * B₀ := fun m hm ↦ by
    have hpow := le_mul_inv_pow_of_step_le (hα := by linarith)
      (fun j hj ↦ hz_step j (Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hj).1,
        (Finset.mem_Icc.1 hj).2.trans hm⟩))
    rw [← gronwallUpperProd_const τ K m] at hpow
    have hexp := gronwallUpperProd_le_exp (τ := τ) (a := fun _ ↦ K) (k := m)
      (fun _ _ ↦ ⟨mul_nonneg hτ.le hK.le, hsmall⟩)
    have hsum_le : 2 * ∑ _ ∈ Finset.Icc 1 m, τ * K ≤ 2 * S * K := by
      rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      have hmS : (m : ℝ) * τ ≤ S := by
        calc (m : ℝ) * τ ≤ (N : ℝ) * (S / N) := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hm) hτ.le
          _ = S := mul_div_cancel₀ S (Nat.cast_ne_zero.2 hN.ne')
      nlinarith [hK.le]
    have hprod_le : gronwallUpperProd τ (fun _ ↦ K) m ≤ Real.exp (2 * S * K) :=
      hexp.trans (Real.exp_le_exp.2 hsum_le)
    calc z m ≤ z 0 * gronwallUpperProd τ (fun _ ↦ K) m := hpow
      _ ≤ (√(Real.exp 1) * B₀) * Real.exp (2 * S * K) :=
          mul_le_mul hz0_bd hprod_le (gronwallUpperProd_pos (fun _ _ ↦ by linarith)).le
            (by positivity)
      _ = C₁ * B₀ := by dsimp [C₁]; ring
  have hE_bd : ∀ m ≤ N, weightedL2SqNorm Real.exp (rotheU α β γ χ T u₀ N m) ≤ (C₁ * B₀) ^ 2 :=
    fun m hm ↦ by
      have hzsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hz_k_bd m hm) 2
      rwa [Real.sq_sqrt (weightedL2SqNorm_nonneg (fun x _ ↦ (Real.exp_pos x).le) _)] at hzsq
  have hstep_tele : ∀ j ∈ Finset.Icc 1 k,
      τ * χ * l2SqNorm (deriv (rotheU α β γ χ T u₀ N j)) ≤
        (1 / 2) * (weightedL2SqNorm Real.exp (rotheU α β γ χ T u₀ N (j - 1)) -
          weightedL2SqNorm Real.exp (rotheU α β γ χ T u₀ N j)) +
        τ * K * (C₁ * B₀) ^ 2 := fun j hj ↦ by
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by have := (Finset.mem_Icc.1 hj).1; omega⟩
    have hjN : m + 1 ≤ N := (Finset.mem_Icc.1 hj).2.trans hkN
    have hsol := rotheU_isRotheStepSol hT hχ hN hw hα hβ hu₀.continuous.continuousOn
      hMγ0 hML0 hbd hsmall m
    have hs := gridTime_mem hS.le N (m + 1)
    have hKz : rotheThreshold χ (reparamGamma α β γ T (gridTime S N (m + 1))) ML ≤ K := by
      dsimp only [K]
      rw [rotheThreshold_apply, rotheThreshold_apply, ← sq_abs (reparamGamma α β γ T _)]
      linarith [div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hbd _ hs).1 2) hχ.le]
    have hsplit := rotheStep_split_est
      (γs := reparamGamma α β γ T (gridTime S N (m + 1)))
      (Ls := fun x ↦ reparamL α β T x (gridTime S N (m + 1)))
      (Vs := fun x ↦ reparamEta α β T (gridTime S N (m + 1)) *
        ‖rotheU α β γ χ T u₀ N m x‖ ^ 2)
      (rem := 0) (curr := rotheU α β γ χ T u₀ N (m + 1)) hχ hτ (continuousOn_reparamL_x α β T _)
      (continuousOn_const.mul ((hU_spec m).1.norm.pow 2)) (hU_spec m).1
      (continuousOn_const (c := (0 : ℂ))) (hbd _ hs).2
      (by simpa only [Pi.zero_apply, add_zero] using hsol)
    have hl2_le : l2SqNorm (deriv (rotheU α β γ χ T u₀ N (m + 1))) ≤
        weightedL2SqNorm Real.exp (deriv (rotheU α β γ χ T u₀ N (m + 1))) :=
      l2SqNorm_le_weighted_exp (isRotheStepSol_iff.1 hsol).2.1
    have hz0 : weightedL2SqNorm Real.exp (0 : ℝ → ℂ) = 0 := by simp [weightedL2SqNorm_apply]
    have hK_bd : τ * rotheThreshold χ (reparamGamma α β γ T (gridTime S N (m + 1))) ML *
        weightedL2SqNorm Real.exp (rotheU α β γ χ T u₀ N (m + 1)) ≤ τ * K * (C₁ * B₀) ^ 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hKz hτ.le) (hE_bd (m + 1) hjN)
        (weightedL2SqNorm_nonneg (fun x _ ↦ (Real.exp_pos x).le) _) (mul_nonneg hτ.le hK.le)
    have htele := hsplit.2
    rw [hz0, Real.sqrt_zero, zero_mul, add_zero] at htele
    simp only [Nat.add_sub_cancel]
    nlinarith [mul_nonneg hτ.le hχ.le]
  have hsum_bd : χ * ∑ j ∈ Finset.Icc 1 k, τ * l2SqNorm (deriv (rotheU α β γ χ T u₀ N j)) ≤
      (Real.exp 1 / 2 + S * K * C₁ ^ 2) * B₀ ^ 2 := by
    have hs1 : χ * ∑ j ∈ Finset.Icc 1 k, τ * l2SqNorm (deriv (rotheU α β γ χ T u₀ N j)) =
        ∑ j ∈ Finset.Icc 1 k, τ * χ * l2SqNorm (deriv (rotheU α β γ χ T u₀ N j)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hs2 : ∑ j ∈ Finset.Icc 1 k,
        ((1 / 2) * (weightedL2SqNorm Real.exp (rotheU α β γ χ T u₀ N (j - 1)) -
          weightedL2SqNorm Real.exp (rotheU α β γ χ T u₀ N j)) + τ * K * (C₁ * B₀) ^ 2) ≤
        (1 / 2) * (Real.exp 1 * B₀ ^ 2) + S * K * (C₁ * B₀) ^ 2 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum,
        sum_tau_sub_telescope (fun i ↦ weightedL2SqNorm Real.exp (rotheU α β γ χ T u₀ N i)) k,
        Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      have h0 : weightedL2SqNorm Real.exp (rotheU α β γ χ T u₀ N 0) ≤ Real.exp 1 * B₀ ^ 2 := by
        rw [rotheU_zero]
        refine (weighted_exp_le_l2SqNorm hu₀.continuous.continuousOn).trans ?_
        have hl2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hl2_u0 2
        rw [Real.sq_sqrt (l2SqNorm_nonneg u₀)] at hl2
        exact mul_le_mul_of_nonneg_left hl2 (Real.exp_pos 1).le
      have hEk : 0 ≤ weightedL2SqNorm Real.exp (rotheU α β γ χ T u₀ N k) :=
        weightedL2SqNorm_nonneg (fun x _ ↦ (Real.exp_pos x).le) _
      have hkS : (k : ℝ) * (τ * K * (C₁ * B₀) ^ 2) ≤ S * K * (C₁ * B₀) ^ 2 := by
        have hkτ : (k : ℝ) * τ ≤ S := by
          calc (k : ℝ) * τ ≤ (N : ℝ) * (S / N) := mul_le_mul_of_nonneg_right
                (Nat.cast_le.2 hkN) hτ.le
            _ = S := mul_div_cancel₀ S (Nat.cast_ne_zero.2 hN.ne')
        calc (k : ℝ) * (τ * K * (C₁ * B₀) ^ 2) = ((k : ℝ) * τ) * (K * (C₁ * B₀) ^ 2) := by ring
          _ ≤ S * (K * (C₁ * B₀) ^ 2) := mul_le_mul_of_nonneg_right hkτ (by positivity)
          _ = S * K * (C₁ * B₀) ^ 2 := by ring
      linarith
    rw [hs1]; exact (Finset.sum_le_sum hstep_tele).trans (hs2.trans_eq (by ring))
  have hCA_sum : ((Real.exp 1 / 2 + S * K * C₁ ^ 2) / χ) ≤ C_A ^ 2 := by
    have hle : √((Real.exp 1 / 2 + S * K * C₁ ^ 2) / χ) ≤ C_A := le_max_right _ _
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
    rwa [Real.sq_sqrt (by positivity)] at hsq
  have hC1_le : C₁ ≤ C_A := le_max_left _ _
  refine ⟨(hz_k_bd k hkN).trans (mul_le_mul_of_nonneg_right hC1_le hB₀),
    (sqrt_l2SqNorm_le_weighted (hU_spec k).1).trans
      ((hz_k_bd k hkN).trans (mul_le_mul_of_nonneg_right hC1_le hB₀)), ?_⟩
  have hdiv : ∑ j ∈ Finset.Icc 1 k, τ * l2SqNorm (deriv (rotheU α β γ χ T u₀ N j)) ≤
      ((Real.exp 1 / 2 + S * K * C₁ ^ 2) / χ) * B₀ ^ 2 := by
    have heq : ((Real.exp 1 / 2 + S * K * C₁ ^ 2) / χ) * B₀ ^ 2 =
        ((Real.exp 1 / 2 + S * K * C₁ ^ 2) * B₀ ^ 2) / χ := by ring
    rw [heq, le_div_iff₀ hχ, mul_comm]; exact hsum_bd
  exact hdiv.trans (mul_le_mul_of_nonneg_right hCA_sum (sq_nonneg B₀))

end StepABounds
end Papers.arxiv_2406_18793
