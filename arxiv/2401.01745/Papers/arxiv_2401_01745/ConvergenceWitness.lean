module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Rosilho de Souza, Marcus J. Grote,
   Simone Pezzuto, Rolf Krause, "Explicit stabilized multirate methods for the monodomain model
   in cardiac electrophysiology", arXiv:2401.01745, https://arxiv.org/abs/2401.01745. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.ChebyshevStageRecurrence
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import Papers.arxiv_2401_01745.Convergence
public import Papers.arxiv_2401_01745.ConvergenceBounds
public import Papers.arxiv_2401_01745.ExponentialMultirate
public import TauCeti.Dynamics.Flow.OfLipschitz

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Joint Non-Vacuity Witness for emRKC Convergence

Coupled non-diagonal `Fin 3` system with state-dependent matrix `Λ(y)` and nonlinear steady state
`y_∞(y)` jointly instantiating `thm_emrkc_global_convergence_of_const_lambda`,
`thm_emrkc_local_error`, and `thm_emrkc_global_convergence` in
`Papers.arxiv_2401_01745.Convergence` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2401_01745

open Filter MeasureTheory NumericalAnalysis Set
open scoped Matrix NNReal

/-! ### Coupled Non-Diagonal `Fin 3` Joint Non-Vacuity Witness -/

section Witness

private lemma lip_norm_le {E : Type*} [NormedAddCommGroup E] {f : E → E} {K : ℝ≥0}
    (hf : LipschitzWith K f) (u v : E) : ‖f u - f v‖ ≤ (K : ℝ) * ‖u - v‖ := by
  simpa [dist_eq_norm] using hf.dist_le_mul u v

private lemma fin3_matrix_mulVec_le (M : Matrix (Fin 3) (Fin 3) ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hrows : ∀ i : Fin 3, ∑ j : Fin 3, |M i j| ≤ c) (w : Fin 3 → ℝ) :
    ‖M *ᵥ w‖ ≤ c * ‖w‖ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hc (norm_nonneg w))]
  intro i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Real.norm_eq_abs]
  have h0 : |w 0| ≤ ‖w‖ := norm_le_pi_norm w 0
  have h1 : |w 1| ≤ ‖w‖ := norm_le_pi_norm w 1
  have h2 : |w 2| ≤ ‖w‖ := norm_le_pi_norm w 2
  have htri : |M i 0 * w 0 + M i 1 * w 1 + M i 2 * w 2| ≤
      |M i 0| * |w 0| + |M i 1| * |w 1| + |M i 2| * |w 2| := by
    calc |M i 0 * w 0 + M i 1 * w 1 + M i 2 * w 2|
        ≤ |M i 0 * w 0 + M i 1 * w 1| + |M i 2 * w 2| := abs_add_le _ _
      _ ≤ (|M i 0 * w 0| + |M i 1 * w 1|) + |M i 2 * w 2| := add_le_add (abs_add_le _ _) le_rfl
      _ = |M i 0| * |w 0| + |M i 1| * |w 1| + |M i 2| * |w 2| := by simp only [abs_mul]
  have hrow := hrows i
  rw [Fin.sum_univ_three] at hrow
  calc |M i 0 * w 0 + M i 1 * w 1 + M i 2 * w 2|
      ≤ |M i 0| * |w 0| + |M i 1| * |w 1| + |M i 2| * |w 2| := htri
    _ ≤ |M i 0| * ‖w‖ + |M i 1| * ‖w‖ + |M i 2| * ‖w‖ :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left h0 (abs_nonneg _))
          (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)))
          (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
    _ = (|M i 0| + |M i 1| + |M i 2|) * ‖w‖ := by ring
    _ ≤ c * ‖w‖ := mul_le_mul_of_nonneg_right hrow (norm_nonneg w)

private lemma inv_one_add_sub_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |(1 + a)⁻¹ - (1 + b)⁻¹| ≤ |a - b| / (1 + b) ∧ |(1 + a)⁻¹ - (1 + b)⁻¹| ≤ |a - b| := by
  have ha1 : 0 < 1 + a := by linarith
  have hb1 : 0 < 1 + b := by linarith
  have heq : (1 + a)⁻¹ - (1 + b)⁻¹ = (b - a) / ((1 + a) * (1 + b)) := by
    field_simp [ha1.ne', hb1.ne']; ring
  rw [heq, abs_div, abs_sub_comm b a, abs_of_pos (mul_pos ha1 hb1)]
  have h1 : |a - b| / ((1 + a) * (1 + b)) ≤ |a - b| / (1 + b) := by
    rw [div_le_div_iff₀ (mul_pos ha1 hb1) hb1]
    have hle : 1 + b ≤ (1 + a) * (1 + b) := le_mul_of_one_le_left hb1.le (by linarith)
    exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)
  have h2 : |a - b| / (1 + b) ≤ |a - b| := div_le_self (abs_nonneg _) (by linarith)
  exact ⟨h1, h1.trans h2⟩

private lemma real_exp_le_two {x : ℝ} (hx : x ≤ 1 / 2) : Real.exp x ≤ 2 := by
  have h1 : 1 / 2 ≤ (Real.exp x)⁻¹ := by
    rw [← Real.exp_neg]
    linarith [Real.add_one_le_exp (-x)]
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos x).le
  rw [mul_inv_cancel₀ (Real.exp_pos x).ne'] at h2
  linarith

private lemma gronwallEnvelope_le_mul_exp {Λ : ℝ} (hΛ : 0 ≤ Λ) (t : ℝ) :
    gronwallEnvelope Λ t ≤ t * Real.exp (Λ * t) := by
  rcases hΛ.eq_or_lt with rfl | hΛ_pos
  · simp
  · rw [gronwallEnvelope_of_ne_zero hΛ_pos.ne', div_le_iff₀ hΛ_pos]
    have h1 : (1 - Λ * t) * Real.exp (Λ * t) ≤ Real.exp (-(Λ * t)) * Real.exp (Λ * t) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-(Λ * t))])
        (Real.exp_pos _).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h1
    linarith

private noncomputable def witnessALam : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-1 / 10, 1 / 40, 0; 1 / 40, -1 / 10, 1 / 40; 0, 1 / 40, -1 / 10]

private noncomputable def witnessBLam : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 1 / 40, 0; 1 / 40, 0, 1 / 40; 0, 1 / 40, 0]

private noncomputable def witnessAF : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-1 / 5, 1 / 20, 0; 1 / 20, -1 / 5, 1 / 20; 0, 1 / 20, -1 / 5]

private noncomputable def witnessAS : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-1 / 20, 1 / 40, 0; 1 / 40, -1 / 20, 1 / 40; 0, 1 / 40, -1 / 20]

private noncomputable def witnessLambda (y : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  witnessALam + (1 + ‖y‖)⁻¹ • witnessBLam

private noncomputable def witnessYInf (y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun _ ↦ (1 / 20 : ℝ) * (1 + |y 0|)⁻¹

private noncomputable def witnessFF (u : Fin 3 → ℝ) : Fin 3 → ℝ := witnessAF *ᵥ u

private noncomputable def witnessFS (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  witnessAS *ᵥ u + fun _ ↦ (1 / 100 : ℝ)

private lemma witnessALam_mulVec_le (w : Fin 3 → ℝ) : ‖witnessALam *ᵥ w‖ ≤ (3 / 20 : ℝ) * ‖w‖ :=
  fin3_matrix_mulVec_le witnessALam (c := 3 / 20) (by norm_num) (fun i ↦ by
    fin_cases i <;> simp [witnessALam, Fin.sum_univ_three] <;> norm_num) w

private lemma witnessBLam_mulVec_le (w : Fin 3 → ℝ) : ‖witnessBLam *ᵥ w‖ ≤ (1 / 20 : ℝ) * ‖w‖ :=
  fin3_matrix_mulVec_le witnessBLam (c := 1 / 20) (by norm_num) (fun i ↦ by
    fin_cases i <;> simp [witnessBLam, Fin.sum_univ_three] <;> norm_num) w

private lemma lipschitzWith_witnessFF : LipschitzWith (3 / 10 : ℝ≥0) witnessFF :=
  LipschitzWith.of_dist_le_mul fun u v ↦ by
    have hA_F : ∀ w : Fin 3 → ℝ, ‖witnessAF *ᵥ w‖ ≤ (3 / 10 : ℝ) * ‖w‖ :=
      fin3_matrix_mulVec_le witnessAF (by norm_num) fun i ↦ by
        fin_cases i <;> simp [witnessAF, Fin.sum_univ_three] <;> norm_num
    rw [dist_eq_norm, dist_eq_norm]
    change ‖witnessAF *ᵥ u - witnessAF *ᵥ v‖ ≤ (3 / 10 : ℝ) * ‖u - v‖
    rw [← Matrix.mulVec_sub]
    exact hA_F (u - v)

private lemma lipschitzWith_witnessFS : LipschitzWith (1 / 10 : ℝ≥0) witnessFS :=
  LipschitzWith.of_dist_le_mul fun u v ↦ by
    have hA_S : ∀ w : Fin 3 → ℝ, ‖witnessAS *ᵥ w‖ ≤ (1 / 10 : ℝ) * ‖w‖ :=
      fin3_matrix_mulVec_le witnessAS (by norm_num) fun i ↦ by
        fin_cases i <;> simp [witnessAS, Fin.sum_univ_three] <;> norm_num
    rw [dist_eq_norm, dist_eq_norm]
    have hsp : witnessFS u - witnessFS v = witnessAS *ᵥ (u - v) := by
      dsimp [witnessFS]
      rw [add_sub_add_right_eq_sub, Matrix.mulVec_sub]
    rw [hsp]
    exact hA_S (u - v)

private lemma lipschitzWith_witnessYInf : LipschitzWith (1 / 20 : ℝ≥0) witnessYInf :=
  LipschitzWith.of_dist_le_mul fun u v ↦ by
    rw [dist_eq_norm, dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    change |(1 / 20 : ℝ) * (1 + |u 0|)⁻¹ - (1 / 20 : ℝ) * (1 + |v 0|)⁻¹| ≤
      (1 / 20 : ℝ) * ‖u - v‖
    rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 20)]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hinv := (inv_one_add_sub_le (abs_nonneg (u 0)) (abs_nonneg (v 0))).2
    exact hinv.trans ((abs_abs_sub_abs_le_abs_sub (u 0) (v 0)).trans (norm_le_pi_norm (u - v) 0))

private lemma norm_witnessYInf_le (w : Fin 3 → ℝ) : ‖witnessYInf w‖ ≤ 1 / 20 := by
  rw [pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i
  change |(1 / 20 : ℝ) * (1 + |w 0|)⁻¹| ≤ 1 / 20
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 20),
    abs_of_nonneg (inv_nonneg.mpr (by positivity))]
  exact mul_le_of_le_one_right (by norm_num)
    (inv_le_one_of_one_le₀ (by linarith [abs_nonneg (w 0)]))

private lemma witnessLambda_mulVec_le (u w : Fin 3 → ℝ) :
    ‖witnessLambda u *ᵥ w‖ ≤ (1 / 5 : ℝ) * ‖w‖ := by
  have hsp : witnessLambda u *ᵥ w = witnessALam *ᵥ w + (1 + ‖u‖)⁻¹ • (witnessBLam *ᵥ w) := by
    simp only [witnessLambda, Matrix.add_mulVec, Matrix.smul_mulVec]
  rw [hsp]
  have hinv_le : |(1 + ‖u‖)⁻¹| ≤ 1 := by
    rw [abs_of_nonneg (inv_nonneg.mpr (by positivity))]
    exact inv_le_one_of_one_le₀ (by linarith [norm_nonneg u])
  have h2 : ‖(1 + ‖u‖)⁻¹ • (witnessBLam *ᵥ w)‖ ≤ (1 / 20 : ℝ) * ‖w‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |(1 + ‖u‖)⁻¹| * ‖witnessBLam *ᵥ w‖
        ≤ 1 * ((1 / 20 : ℝ) * ‖w‖) :=
            mul_le_mul hinv_le (witnessBLam_mulVec_le w) (norm_nonneg _) zero_le_one
      _ = (1 / 20 : ℝ) * ‖w‖ := one_mul _
  exact (norm_add_le _ _).trans (by linarith only [witnessALam_mulVec_le w, h2])

private lemma witnessLambda_sub_mulVec_le (u v w : Fin 3 → ℝ) :
    ‖(witnessLambda u - witnessLambda v) *ᵥ w‖ ≤ (1 / 20 : ℝ) * ‖u - v‖ * ‖w‖ := by
  have hsp : (witnessLambda u - witnessLambda v) *ᵥ w =
      ((1 + ‖u‖)⁻¹ - (1 + ‖v‖)⁻¹) • (witnessBLam *ᵥ w) := by
    simp only [witnessLambda, add_sub_add_left_eq_sub, ← sub_smul, Matrix.smul_mulVec]
  rw [hsp, norm_smul, Real.norm_eq_abs]
  have hinv := (inv_one_add_sub_le (norm_nonneg u) (norm_nonneg v)).2.trans
    (abs_norm_sub_norm_le u v)
  calc |(1 + ‖u‖)⁻¹ - (1 + ‖v‖)⁻¹| * ‖witnessBLam *ᵥ w‖
      ≤ ‖u - v‖ * ((1 / 20 : ℝ) * ‖w‖) :=
          mul_le_mul hinv (witnessBLam_mulVec_le w) (norm_nonneg _) (norm_nonneg _)
    _ = (1 / 20 : ℝ) * ‖u - v‖ * ‖w‖ := by ring

private lemma lipschitzWith_witnessTotalRHS_const :
    LipschitzWith (1 : ℝ≥0)
      (emrkcTotalRHS (fun _ ↦ witnessALam) witnessYInf witnessFF witnessFS) :=
  LipschitzWith.of_dist_le_mul fun u v ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    have hsp : emrkcTotalRHS (fun _ ↦ witnessALam) witnessYInf witnessFF witnessFS u -
          emrkcTotalRHS (fun _ ↦ witnessALam) witnessYInf witnessFF witnessFS v =
        (witnessFF u - witnessFF v) + (witnessFS u - witnessFS v) +
          witnessALam *ᵥ ((u - v) - (witnessYInf u - witnessYInf v)) := by
      simp only [emrkcTotalRHS_apply, Matrix.mulVec_sub]
      abel
    rw [hsp]
    have hy : ‖witnessYInf u - witnessYInf v‖ ≤ (1 / 20 : ℝ) * ‖u - v‖ :=
      (lip_norm_le lipschitzWith_witnessYInf u v).trans_eq (by norm_num)
    have hfFuv : ‖witnessFF u - witnessFF v‖ ≤ (3 / 10 : ℝ) * ‖u - v‖ :=
      (lip_norm_le lipschitzWith_witnessFF u v).trans_eq (by norm_num)
    have hfSuv : ‖witnessFS u - witnessFS v‖ ≤ (1 / 10 : ℝ) * ‖u - v‖ :=
      (lip_norm_le lipschitzWith_witnessFS u v).trans_eq (by norm_num)
    have hsub : ‖(u - v) - (witnessYInf u - witnessYInf v)‖ ≤ (21 / 20 : ℝ) * ‖u - v‖ :=
      (norm_sub_le _ _).trans (by linarith only [hy])
    have hL := (witnessALam_mulVec_le ((u - v) - (witnessYInf u - witnessYInf v))).trans
      (mul_le_mul_of_nonneg_left hsub (by norm_num))
    have ht1 := norm_add_le ((witnessFF u - witnessFF v) + (witnessFS u - witnessFS v))
      (witnessALam *ᵥ ((u - v) - (witnessYInf u - witnessYInf v)))
    have ht2 := norm_add_le (witnessFF u - witnessFF v) (witnessFS u - witnessFS v)
    have hle : ‖(witnessFF u - witnessFF v) + (witnessFS u - witnessFS v) +
          witnessALam *ᵥ ((u - v) - (witnessYInf u - witnessYInf v))‖ ≤ 1 * ‖u - v‖ := by
      linarith only [ht1, ht2, hL, hfFuv, hfSuv, norm_nonneg (u - v)]
    exact hle.trans_eq (by norm_num)

private lemma lipschitzWith_witnessTotalRHS :
    LipschitzWith (1 : ℝ≥0) (emrkcTotalRHS witnessLambda witnessYInf witnessFF witnessFS) :=
  LipschitzWith.of_dist_le_mul fun u v ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    have hsp : emrkcTotalRHS witnessLambda witnessYInf witnessFF witnessFS u -
          emrkcTotalRHS witnessLambda witnessYInf witnessFF witnessFS v =
        (witnessFF u - witnessFF v) + (witnessFS u - witnessFS v) +
          witnessALam *ᵥ ((u - v) - (witnessYInf u - witnessYInf v)) +
          ((1 + ‖u‖)⁻¹ • (witnessBLam *ᵥ (u - witnessYInf u)) -
            (1 + ‖v‖)⁻¹ • (witnessBLam *ᵥ (v - witnessYInf v))) := by
      simp only [emrkcTotalRHS_apply, witnessLambda, Matrix.add_mulVec, Matrix.smul_mulVec,
        Matrix.mulVec_sub, smul_sub]
      abel
    have hB_diff_sp :
        (1 + ‖u‖)⁻¹ • (witnessBLam *ᵥ (u - witnessYInf u)) -
          (1 + ‖v‖)⁻¹ • (witnessBLam *ᵥ (v - witnessYInf v)) =
          ((1 + ‖u‖)⁻¹ - (1 + ‖v‖)⁻¹) • (witnessBLam *ᵥ (v - witnessYInf v)) +
            (1 + ‖u‖)⁻¹ • (witnessBLam *ᵥ ((u - v) - (witnessYInf u - witnessYInf v))) := by
      simp only [Matrix.mulVec_sub, smul_sub, sub_smul]
      abel
    have hvy : ‖v - witnessYInf v‖ ≤ 1 + ‖v‖ := by
      have htri := norm_sub_le v (witnessYInf v)
      linarith only [htri, norm_witnessYInf_le v]
    have htermB1 : ‖((1 + ‖u‖)⁻¹ - (1 + ‖v‖)⁻¹) • (witnessBLam *ᵥ (v - witnessYInf v))‖ ≤
        (1 / 20 : ℝ) * ‖u - v‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      have hinv := (inv_one_add_sub_le (norm_nonneg u) (norm_nonneg v)).1
      have hnum : |‖u‖ - ‖v‖| / (1 + ‖v‖) * ((1 / 20 : ℝ) * (1 + ‖v‖)) =
          (1 / 20 : ℝ) * |‖u‖ - ‖v‖| := by
        have hv1 : 0 < 1 + ‖v‖ := by positivity
        field_simp [hv1.ne']
      calc |(1 + ‖u‖)⁻¹ - (1 + ‖v‖)⁻¹| * ‖witnessBLam *ᵥ (v - witnessYInf v)‖
          ≤ (|‖u‖ - ‖v‖| / (1 + ‖v‖)) * ((1 / 20 : ℝ) * (1 + ‖v‖)) :=
              mul_le_mul hinv
                ((witnessBLam_mulVec_le _).trans (mul_le_mul_of_nonneg_left hvy (by norm_num)))
                (norm_nonneg _) (by positivity)
        _ = (1 / 20 : ℝ) * |‖u‖ - ‖v‖| := hnum
        _ ≤ (1 / 20 : ℝ) * ‖u - v‖ :=
              mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le u v) (by norm_num)
    have hy : ‖witnessYInf u - witnessYInf v‖ ≤ (1 / 20 : ℝ) * ‖u - v‖ :=
      (lip_norm_le lipschitzWith_witnessYInf u v).trans_eq (by norm_num)
    have hfFuv : ‖witnessFF u - witnessFF v‖ ≤ (3 / 10 : ℝ) * ‖u - v‖ :=
      (lip_norm_le lipschitzWith_witnessFF u v).trans_eq (by norm_num)
    have hfSuv : ‖witnessFS u - witnessFS v‖ ≤ (1 / 10 : ℝ) * ‖u - v‖ :=
      (lip_norm_le lipschitzWith_witnessFS u v).trans_eq (by norm_num)
    have htermB2 : ‖(1 + ‖u‖)⁻¹ • (witnessBLam *ᵥ ((u - v) - (witnessYInf u - witnessYInf v)))‖ ≤
        (21 / 400 : ℝ) * ‖u - v‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (by positivity))]
      have h1 : (1 + ‖u‖)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [norm_nonneg u])
      have hsub : ‖(u - v) - (witnessYInf u - witnessYInf v)‖ ≤ (21 / 20 : ℝ) * ‖u - v‖ :=
        (norm_sub_le _ _).trans (by linarith only [hy])
      calc (1 + ‖u‖)⁻¹ * ‖witnessBLam *ᵥ ((u - v) - (witnessYInf u - witnessYInf v))‖
          ≤ 1 * ((1 / 20 : ℝ) * ((21 / 20 : ℝ) * ‖u - v‖)) :=
              mul_le_mul h1
                ((witnessBLam_mulVec_le _).trans (mul_le_mul_of_nonneg_left hsub (by norm_num)))
                (norm_nonneg _) zero_le_one
        _ = (21 / 400 : ℝ) * ‖u - v‖ := by ring
    have hsub : ‖(u - v) - (witnessYInf u - witnessYInf v)‖ ≤ (21 / 20 : ℝ) * ‖u - v‖ :=
      (norm_sub_le _ _).trans (by linarith only [hy])
    have hLA := (witnessALam_mulVec_le ((u - v) - (witnessYInf u - witnessYInf v))).trans
      (mul_le_mul_of_nonneg_left hsub (by norm_num))
    rw [hsp, hB_diff_sp]
    have ht1 := norm_add_le
      ((witnessFF u - witnessFF v) + (witnessFS u - witnessFS v) +
        witnessALam *ᵥ ((u - v) - (witnessYInf u - witnessYInf v)))
      (((1 + ‖u‖)⁻¹ - (1 + ‖v‖)⁻¹) • (witnessBLam *ᵥ (v - witnessYInf v)) +
        (1 + ‖u‖)⁻¹ • (witnessBLam *ᵥ ((u - v) - (witnessYInf u - witnessYInf v))))
    have ht2 := norm_add_le ((witnessFF u - witnessFF v) + (witnessFS u - witnessFS v))
      (witnessALam *ᵥ ((u - v) - (witnessYInf u - witnessYInf v)))
    have ht3 := norm_add_le (witnessFF u - witnessFF v) (witnessFS u - witnessFS v)
    have ht4 := norm_add_le (((1 + ‖u‖)⁻¹ - (1 + ‖v‖)⁻¹) • (witnessBLam *ᵥ (v - witnessYInf v)))
      ((1 + ‖u‖)⁻¹ • (witnessBLam *ᵥ ((u - v) - (witnessYInf u - witnessYInf v))))
    have hle : ‖(witnessFF u - witnessFF v) + (witnessFS u - witnessFS v) +
          witnessALam *ᵥ ((u - v) - (witnessYInf u - witnessYInf v)) +
          (((1 + ‖u‖)⁻¹ - (1 + ‖v‖)⁻¹) • (witnessBLam *ᵥ (v - witnessYInf v)) +
            (1 + ‖u‖)⁻¹ • (witnessBLam *ᵥ ((u - v) - (witnessYInf u - witnessYInf v))))‖ ≤
        1 * ‖u - v‖ := by
      linarith only [ht1, ht2, ht3, ht4, hfFuv, hfSuv, hLA, htermB1, htermB2, norm_nonneg (u - v)]
    exact hle.trans_eq (by norm_num)

private lemma exists_witness_const_lambda :
    ∃ C₀ L₀ : ℝ, 0 ≤ C₀ ∧ 0 ≤ L₀ ∧
      ∀ dt ∈ Set.Ioc (0 : ℝ) (1 / 100 : ℝ), ∀ n : ℕ, (n : ℝ) * dt ≤ (1 / 20 : ℝ) →
      ‖(emrkcAutonomousStep (fun _ ↦ witnessALam) witnessYInf witnessFF witnessFS
          emrkcDefaultEps 1 1 dt)^[n] 0 -
        TauCeti.flowOfLipschitz (emrkcTotalRHS (fun _ ↦ witnessALam) witnessYInf
          witnessFF witnessFS) lipschitzWith_witnessTotalRHS_const ((n : ℝ) * dt) 0‖ ≤
        C₀ * dt * gronwallEnvelope (2 * L₀) ((n : ℝ) * dt) := by
  have heps_eq : emrkcDefaultEps = (1 / 20 : ℝ) := emrkcDefaultEps_def
  have heps_nn : 0 ≤ emrkcDefaultEps := by rw [heps_eq]; norm_num
  have heps_lt : emrkcDefaultEps < 3 / 2 := by rw [heps_eq]; norm_num
  have hη₀_val : (2 / rkcBeta emrkcDefaultEps) * (1 / 100 : ℝ) = 3 / 290 := by
    rw [rkcBeta_emrkcDefaultEps]; norm_num
  have hsmallF :
      2 * ((3 / 10 : ℝ≥0) : ℝ) * ((2 / rkcBeta emrkcDefaultEps) * (1 / 100 : ℝ)) ≤ 1 := by
    rw [hη₀_val]; norm_num
  have hcoe310 : ((3 / 10 : ℝ≥0) : ℝ) = 3 / 10 := by norm_num
  have hcoe110 : ((1 / 10 : ℝ≥0) : ℝ) = 1 / 10 := by norm_num
  have hcoe120 : ((1 / 20 : ℝ≥0) : ℝ) = 1 / 20 := by norm_num
  have hconst_conv := thm_emrkc_global_convergence_of_const_lambda witnessALam witnessYInf
    witnessFF witnessFS lipschitzWith_witnessFF lipschitzWith_witnessFS lipschitzWith_witnessYInf
    lipschitzWith_witnessTotalRHS_const (MΛ := 3 / 20) (eps := emrkcDefaultEps)
    (rhoF := 1) (rhoS := 1) (dt₀ := 1 / 100) (T := 1 / 20) (by norm_num) witnessALam_mulVec_le
    heps_nn heps_lt (by norm_num) (by norm_num) 0 0 hsmallF (by
      dsimp only
      rw [hη₀_val, hcoe310, hcoe110, hcoe120]
      have hexp : Real.exp (3 / 290 * (3 / 20 : ℝ)) ≤ 2 := real_exp_le_two (by norm_num)
      have hexp_nn : 0 ≤ Real.exp (3 / 290 * (3 / 20 : ℝ)) := (Real.exp_pos _).le
      nlinarith only [hexp, hexp_nn])
  obtain ⟨C₀, hC₀_nn, hC₀_bd⟩ := hconst_conv
  let η₀ : ℝ := (2 / rkcBeta emrkcDefaultEps) * (1 / 100 : ℝ)
  let Lφ₀ : ℝ := Real.exp (η₀ * (3 / 20)) * ((3 / 20 : ℝ) * (1 + ((1 / 20 : ℝ≥0) : ℝ)))
  let LwE₀ : ℝ := 1 + η₀ * Lφ₀
  let Lbar₀ : ℝ := (((3 / 10 : ℝ≥0) : ℝ) * 2 * (1 + η₀ * ((1 / 10 : ℝ≥0) : ℝ)) +
    ((1 / 10 : ℝ≥0) : ℝ)) * LwE₀ + Lφ₀
  have hη₀_nn : 0 ≤ η₀ := by dsimp [η₀]; positivity
  have hLφ₀_nn : 0 ≤ Lφ₀ := by dsimp [Lφ₀]; positivity
  have hLwE₀_nn : 0 ≤ LwE₀ := by dsimp [LwE₀]; positivity
  refine ⟨C₀, Lbar₀, hC₀_nn, by dsimp [Lbar₀]; positivity, fun dt hdt n hnT ↦ ?_⟩
  have h := hC₀_bd dt hdt n hnT
  simpa only [sub_self, norm_zero, mul_zero, zero_add] using h

private lemma exists_witness_var_lambda :
    ∃ Cloc Lbar : ℝ, 0 ≤ Cloc ∧ 0 ≤ Lbar ∧
      (∀ dt ∈ Set.Icc (0 : ℝ) (1 / 100 : ℝ), ∀ y ∈ Metric.closedBall (0 : Fin 3 → ℝ) (1 / 2),
        ‖emrkcAutonomousStep witnessLambda witnessYInf witnessFF witnessFS
            emrkcDefaultEps 1 1 dt y -
          TauCeti.flowOfLipschitz (emrkcTotalRHS witnessLambda witnessYInf
            witnessFF witnessFS) lipschitzWith_witnessTotalRHS dt y‖ ≤ Cloc * dt ^ 2) ∧
      (∀ dt ∈ Set.Ioc (0 : ℝ) (1 / 100 : ℝ), ∀ n : ℕ, (n : ℝ) * dt ≤ (1 / 20 : ℝ) →
        ‖(emrkcAutonomousStep witnessLambda witnessYInf witnessFF witnessFS
            emrkcDefaultEps 1 1 dt)^[n] 0 -
          TauCeti.flowOfLipschitz (emrkcTotalRHS witnessLambda witnessYInf
            witnessFF witnessFS) lipschitzWith_witnessTotalRHS ((n : ℝ) * dt) 0‖ ≤
          Cloc * dt * gronwallEnvelope (2 * Lbar) ((n : ℝ) * dt)) := by
  have heps_eq : emrkcDefaultEps = (1 / 20 : ℝ) := emrkcDefaultEps_def
  have heps_nn : 0 ≤ emrkcDefaultEps := by rw [heps_eq]; norm_num
  have heps_lt : emrkcDefaultEps < 3 / 2 := by rw [heps_eq]; norm_num
  have hβ_eq : rkcBeta emrkcDefaultEps = 29 / 15 := rkcBeta_emrkcDefaultEps
  have hη₀_val : (2 / rkcBeta emrkcDefaultEps) * (1 / 100 : ℝ) = 3 / 290 := by
    rw [hβ_eq]; norm_num
  have hη₀_le : (2 / rkcBeta emrkcDefaultEps) * (1 / 100 : ℝ) ≤ 1 / 50 := by
    rw [hη₀_val]; norm_num
  have hsmallF :
      2 * ((3 / 10 : ℝ≥0) : ℝ) * ((2 / rkcBeta emrkcDefaultEps) * (1 / 100 : ℝ)) ≤ 1 := by
    rw [hη₀_val]; norm_num
  have hcoe1 : ((1 : ℝ≥0) : ℝ) = 1 := NNReal.coe_one
  let η₀ : ℝ := (2 / rkcBeta emrkcDefaultEps) * (1 / 100 : ℝ)
  let My : ℝ := ‖(0 : Fin 3 → ℝ) - witnessYInf 0‖ + (1 + (1 / 20 : ℝ)) * (1 : ℝ)
  let D0 : ℝ := Real.exp (η₀ * (1 / 5)) * ((1 / 5) * My)
  let MFS : ℝ :=
    ‖witnessFF 0 + witnessFS 0‖ + (((3 / 10 : ℝ≥0) : ℝ) + ((1 / 10 : ℝ≥0) : ℝ)) * (1 : ℝ)
  let Mu : ℝ := MFS + (((3 / 10 : ℝ≥0) : ℝ) + ((1 / 10 : ℝ≥0) : ℝ)) * (η₀ * D0)
  let Mbar : ℝ := 2 * Mu + D0
  let Lφ : ℝ := Real.exp (η₀ * (1 / 5)) *
    ((1 / 5) * (1 + (1 / 20 : ℝ)) + (1 / 20) * My + η₀ * (1 / 5) * (1 / 20) * My)
  let LwE : ℝ := 1 + η₀ * Lφ
  let Lbar : ℝ := (((3 / 10 : ℝ≥0) : ℝ) * 2 * (1 + η₀ * ((1 / 10 : ℝ≥0) : ℝ)) +
    ((1 / 10 : ℝ≥0) : ℝ)) * LwE + Lφ
  have hη₀_nn : 0 ≤ η₀ := by dsimp [η₀]; positivity
  have hη₀_bd : η₀ ≤ 1 / 50 := hη₀_le
  have hy₀_bd : ‖(0 : Fin 3 → ℝ) - witnessYInf 0‖ ≤ 1 / 20 := by
    rw [zero_sub, norm_neg]; exact norm_witnessYInf_le 0
  have hMy_bd : My ≤ 11 / 10 := by dsimp [My]; linarith only [hy₀_bd]
  have hMy_nn : 0 ≤ My := by dsimp [My]; positivity
  have hexp_MΛ : Real.exp (η₀ * (1 / 5)) ≤ 2 :=
    real_exp_le_two (by nlinarith only [hη₀_nn, hη₀_bd])
  have hD0_bd : D0 ≤ 4 / 5 := by
    dsimp [D0]
    nlinarith only [hexp_MΛ, (Real.exp_pos (η₀ * (1 / 5))).le, hMy_nn, hMy_bd]
  have hD0_nn : 0 ≤ D0 := by dsimp [D0]; positivity
  have hfFS0_bd : ‖witnessFF 0 + witnessFS 0‖ ≤ 1 / 100 := by
    have hfF0 : witnessFF 0 = 0 := by simp [witnessFF]
    rw [hfF0, zero_add, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    simp only [witnessFS, Matrix.mulVec_zero, zero_add, Real.norm_eq_abs]
    norm_num
  have hMFS_bd : MFS ≤ 41 / 100 := by dsimp [MFS]; linarith only [hfFS0_bd]
  have hMu_bd : Mu ≤ 1 := by
    dsimp [Mu]; nlinarith only [hMFS_bd, hη₀_nn, hη₀_bd, hD0_nn, hD0_bd]
  have hMu_nn : 0 ≤ Mu := by dsimp [Mu]; positivity
  have hMbar_bd : Mbar ≤ 3 := by dsimp [Mbar]; linarith only [hMu_bd, hD0_bd]
  have hMbar_nn : 0 ≤ Mbar := by dsimp [Mbar]; positivity
  have hLφ_bd : Lφ ≤ 1 := by
    have hinner : (1 / 5 : ℝ) * (1 + 1 / 20) + (1 / 20) * My +
        η₀ * (1 / 5) * (1 / 20) * My ≤ 1 / 2 := by
      nlinarith only [hη₀_nn, hη₀_bd, hMy_nn, hMy_bd]
    have hinner_nn : 0 ≤ (1 / 5 : ℝ) * (1 + 1 / 20) + (1 / 20) * My +
        η₀ * (1 / 5) * (1 / 20) * My := by positivity
    dsimp [Lφ]
    nlinarith only [hexp_MΛ, (Real.exp_pos (η₀ * (1 / 5))).le, hinner, hinner_nn]
  have hLφ_nn : 0 ≤ Lφ := by dsimp [Lφ]; positivity
  have hLwE_bd : LwE ≤ 2 := by dsimp [LwE]; nlinarith only [hη₀_nn, hη₀_bd, hLφ_nn, hLφ_bd]
  have hLwE_nn : 0 ≤ LwE := by dsimp [LwE]; positivity
  have hLbar_bd : Lbar ≤ 3 := by
    have hk : (3 / 10 : ℝ) * 2 * (1 + η₀ * (1 / 10)) + (1 / 10) ≤ 4 / 5 := by
      nlinarith only [hη₀_nn, hη₀_bd]
    have hk_nn : 0 ≤ (3 / 10 : ℝ) * 2 * (1 + η₀ * (1 / 10)) + (1 / 10 : ℝ) := by positivity
    dsimp [Lbar]
    nlinarith only [hk, hk_nn, hLwE_nn, hLwE_bd, hLφ_nn, hLφ_bd]
  have hLbar_nn : 0 ≤ Lbar := by dsimp [Lbar]; positivity
  have hsmallOuter : 2 * Lbar * (1 / 100 : ℝ) ≤ 1 := by linarith only [hLbar_bd]
  have hball_R : (1 / 2 : ℝ) + (1 / 100 : ℝ) * Mbar ≤ 1 := by linarith only [hMbar_bd]
  have hRHS0_bd : ‖emrkcTotalRHS witnessLambda witnessYInf witnessFF witnessFS 0‖ ≤ 1 / 50 := by
    have hsp : emrkcTotalRHS witnessLambda witnessYInf witnessFF witnessFS 0 =
        (witnessFF 0 + witnessFS 0) + witnessLambda 0 *ᵥ (0 - witnessYInf 0) := by
      simp [emrkcTotalRHS_apply]
    rw [hsp]
    have hΛ0 : ‖witnessLambda 0 *ᵥ (0 - witnessYInf 0)‖ ≤ (1 / 5 : ℝ) * (1 / 20) :=
      (witnessLambda_mulVec_le 0 _).trans (mul_le_mul_of_nonneg_left hy₀_bd (by norm_num))
    exact (norm_add_le _ _).trans (by linarith only [hfFS0_bd, hΛ0])
  let Cavg : ℝ := (1 / 2 : ℝ) * Real.exp (η₀ * (1 / 5)) * (1 / 5) * ((1 / 5) * My) +
    ((3 / 10 : ℝ≥0) : ℝ) * Real.exp (((3 / 10 : ℝ≥0) : ℝ) * η₀) * Mu +
    (((3 / 10 : ℝ≥0) : ℝ) + ((1 / 10 : ℝ≥0) : ℝ)) * D0 +
    (3 / 2 : ℝ) * ((3 / 10 : ℝ≥0) : ℝ) * (2 * Mu)
  let Mv : ℝ :=
    ‖emrkcTotalRHS witnessLambda witnessYInf witnessFF witnessFS 0‖ + ((1 : ℝ≥0) : ℝ) * (1 : ℝ)
  let Cloc : ℝ := Lbar * Mbar + Cavg * (2 / rkcBeta emrkcDefaultEps) +
    ((1 : ℝ≥0) : ℝ) * Real.exp (((1 : ℝ≥0) : ℝ) * (1 / 100 : ℝ)) * Mv
  have hexp_KF : Real.exp ((3 / 10 : ℝ) * η₀) ≤ 2 :=
    real_exp_le_two (by nlinarith only [hη₀_nn, hη₀_bd])
  have hCavg_bd : Cavg ≤ 4 := by
    dsimp [Cavg]
    have h1 : (1 / 2 : ℝ) * Real.exp (η₀ * (1 / 5)) * (1 / 5) * ((1 / 5) * My) ≤ 1 / 10 := by
      have hm1 : (1 / 5 : ℝ) * ((1 / 5) * My) ≤ 1 / 20 := by nlinarith only [hMy_nn, hMy_bd]
      have hm1_nn : 0 ≤ (1 / 5 : ℝ) * ((1 / 5) * My) := by positivity
      nlinarith only [hexp_MΛ, (Real.exp_pos (η₀ * (1 / 5))).le, hm1, hm1_nn]
    have h2 : (3 / 10 : ℝ) * Real.exp ((3 / 10 : ℝ) * η₀) * Mu ≤ 3 / 5 := by
      nlinarith only [hexp_KF, (Real.exp_pos ((3 / 10 : ℝ) * η₀)).le, hMu_nn, hMu_bd]
    have h3 : ((3 / 10 : ℝ) + 1 / 10) * D0 + (3 / 2 : ℝ) * (3 / 10) * (2 * Mu) ≤ 3 := by
      linarith only [hD0_nn, hD0_bd, hMu_nn, hMu_bd]
    linarith only [h1, h2, h3]
  have hCavg_nn : 0 ≤ Cavg := by dsimp [Cavg]; positivity
  have hMv_bd : Mv ≤ 2 := by dsimp [Mv]; linarith only [hRHS0_bd]
  have hMv_nn : 0 ≤ Mv := by dsimp [Mv]; positivity
  have hexp_Kv_dt : Real.exp ((1 : ℝ) * (1 / 100 : ℝ)) ≤ 2 := real_exp_le_two (by norm_num)
  have h2beta : 2 / rkcBeta emrkcDefaultEps ≤ 2 := by rw [hβ_eq]; norm_num
  have hCloc_bd : Cloc ≤ 21 := by
    have h1 : Lbar * Mbar ≤ 9 := by nlinarith only [hLbar_nn, hLbar_bd, hMbar_nn, hMbar_bd]
    have h2 : Cavg * (2 / rkcBeta emrkcDefaultEps) ≤ 8 := by
      nlinarith only [hCavg_nn, hCavg_bd, h2beta]
    have h3 : ((1 : ℝ≥0) : ℝ) * Real.exp (((1 : ℝ≥0) : ℝ) * (1 / 100 : ℝ)) * Mv ≤ 4 := by
      rw [hcoe1]
      nlinarith only [hexp_Kv_dt, (Real.exp_pos ((1 : ℝ) * (1 / 100 : ℝ))).le, hMv_nn, hMv_bd]
    change Lbar * Mbar + Cavg * (2 / rkcBeta emrkcDefaultEps) +
      ((1 : ℝ≥0) : ℝ) * Real.exp (((1 : ℝ≥0) : ℝ) * (1 / 100 : ℝ)) * Mv ≤ 21
    exact (add_le_add (add_le_add h1 h2) h3).trans (by norm_num)
  have hCloc_nn : 0 ≤ Cloc := by
    change 0 ≤ Lbar * Mbar + Cavg * (2 / rkcBeta emrkcDefaultEps) +
      ((1 : ℝ≥0) : ℝ) * Real.exp (((1 : ℝ≥0) : ℝ) * (1 / 100 : ℝ)) * Mv
    have hβ_pos : 0 < rkcBeta emrkcDefaultEps := by rw [hβ_eq]; norm_num
    exact add_nonneg (add_nonneg (mul_nonneg hLbar_nn hMbar_nn)
      (mul_nonneg hCavg_nn (div_nonneg zero_le_two hβ_pos.le)))
      (mul_nonneg (mul_nonneg (1 : ℝ≥0).coe_nonneg (Real.exp_pos _).le) hMv_nn)
  have hexp_Kv_T : Real.exp (((1 : ℝ≥0) : ℝ) * (1 / 20 : ℝ)) ≤ 2 := by
    have heq : ((1 : ℝ≥0) : ℝ) * (1 / 20 : ℝ) = 1 / 20 := by norm_num
    rw [heq]; exact real_exp_le_two (by norm_num)
  have hgron_T : gronwallEnvelope (2 * Lbar) (1 / 20 : ℝ) ≤ 1 / 10 := by
    have h1 := gronwallEnvelope_le_mul_exp (Λ := 2 * Lbar) (mul_nonneg zero_le_two hLbar_nn)
      (1 / 20 : ℝ)
    have h2 : Real.exp (2 * Lbar * (1 / 20 : ℝ)) ≤ 2 :=
      real_exp_le_two (by nlinarith only [hLbar_nn, hLbar_bd])
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by norm_num)).trans_eq (by norm_num))
  have hball_R' :
      2 * (1 / 20 : ℝ) * Real.exp (((1 : ℝ≥0) : ℝ) * (1 / 20 : ℝ)) *
          ‖emrkcTotalRHS witnessLambda witnessYInf witnessFF witnessFS 0‖ +
        Real.exp ((2 * Lbar) * (1 / 20 : ℝ)) * ‖(0 : Fin 3 → ℝ) - 0‖ +
        Cloc * (1 / 100 : ℝ) * gronwallEnvelope (2 * Lbar) (1 / 20 : ℝ) ≤ 1 / 2 := by
    rw [sub_zero, norm_zero, mul_zero, add_zero]
    have hr1 : 2 * (1 / 20 : ℝ) * Real.exp (((1 : ℝ≥0) : ℝ) * (1 / 20 : ℝ)) *
        ‖emrkcTotalRHS witnessLambda witnessYInf witnessFF witnessFS 0‖ ≤ 1 / 250 := by
      have ha : 2 * (1 / 20 : ℝ) * Real.exp (((1 : ℝ≥0) : ℝ) * (1 / 20 : ℝ)) ≤ 1 / 5 :=
        (mul_le_mul_of_nonneg_left hexp_Kv_T (by norm_num)).trans_eq (by norm_num)
      exact (mul_le_mul ha hRHS0_bd (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)
    have hr2 : Cloc * (1 / 100 : ℝ) * gronwallEnvelope (2 * Lbar) (1 / 20 : ℝ) ≤ 21 / 1000 := by
      have hg_nn : 0 ≤ gronwallEnvelope (2 * Lbar) (1 / 20 : ℝ) :=
        gronwallEnvelope_nonneg (mul_nonneg zero_le_two hLbar_nn) (by norm_num)
      have h1 : Cloc * (1 / 100 : ℝ) ≤ 21 / 100 :=
        (mul_le_mul_of_nonneg_right hCloc_bd (by norm_num)).trans_eq (by norm_num)
      exact (mul_le_mul h1 hgron_T hg_nn (by norm_num)).trans_eq (by norm_num)
    exact (add_le_add hr1 hr2).trans (by norm_num)
  have hloc := thm_emrkc_local_error witnessLambda witnessYInf
    lipschitzWith_witnessFF lipschitzWith_witnessFS lipschitzWith_witnessTotalRHS
    (x₀ := 0) (R := 1) (R' := 1 / 2) (Ky := 1 / 20) (MΛ := 1 / 5) (LΛ := 1 / 20)
    (eps := emrkcDefaultEps) (rhoF := 1) (rhoS := 1) (dt₀ := 1 / 100)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    heps_nn heps_lt (by norm_num) (fun u _ v _ ↦ lip_norm_le lipschitzWith_witnessYInf u v)
    (fun u _ w ↦ witnessLambda_mulVec_le u w)
    (fun u _ v _ w ↦ witnessLambda_sub_mulVec_le u v w) hsmallF hball_R
  have hglob := thm_emrkc_global_convergence witnessLambda witnessYInf
    lipschitzWith_witnessFF lipschitzWith_witnessFS lipschitzWith_witnessTotalRHS
    (x₀ := 0) (y₀ := 0) (R := 1) (R' := 1 / 2) (Ky := 1 / 20) (MΛ := 1 / 5) (LΛ := 1 / 20)
    (eps := emrkcDefaultEps) (rhoF := 1) (rhoS := 1) (dt₀ := 1 / 100) (T := 1 / 20)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) heps_nn heps_lt
    (by norm_num) (by norm_num) (fun u _ v _ ↦ lip_norm_le lipschitzWith_witnessYInf u v)
    (fun u _ w ↦ witnessLambda_mulVec_le u w)
    (fun u _ v _ w ↦ witnessLambda_sub_mulVec_le u v w)
    hsmallF hsmallOuter hball_R hball_R'
  refine ⟨Cloc, Lbar, hCloc_nn, hLbar_nn, hloc.2, fun dt hdt n hnT ↦ ?_⟩
  have h := hglob.2 dt hdt n hnT
  simpa only [sub_self, norm_zero, mul_zero, zero_add] using h

/-- Joint non-vacuity witness on a coupled non-diagonal `Fin 3` system instantiating
`thm_emrkc_global_convergence_of_const_lambda`, `thm_emrkc_local_error`, and
`thm_emrkc_global_convergence` (with state-dependent `Λ(y)` and nonlinear `y_∞(y)`). -/
theorem exists_emrkc_convergence_witness :
    ∃ (Λ₀ : Matrix (Fin 3) (Fin 3) ℝ) (Λ : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
      (y_inf fF fS : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (Kv₀ Kv : ℝ≥0)
      (hv₀ : LipschitzWith Kv₀ (emrkcTotalRHS (fun _ ↦ Λ₀) y_inf fF fS))
      (hv : LipschitzWith Kv (emrkcTotalRHS Λ y_inf fF fS)),
      (Λ₀ 0 1 ≠ 0 ∧ Λ (fun _ ↦ 0) 0 1 ≠ 0 ∧ y_inf (fun _ ↦ 0) ≠ y_inf (fun _ ↦ 1) ∧
        emrkcTotalRHS Λ y_inf fF fS 0 ≠ 0) ∧
      (∃ C₀ L₀ : ℝ, 0 ≤ C₀ ∧ 0 ≤ L₀ ∧
        ∀ dt ∈ Set.Ioc (0 : ℝ) (1 / 100 : ℝ), ∀ n : ℕ, (n : ℝ) * dt ≤ (1 / 20 : ℝ) →
        ‖(emrkcAutonomousStep (fun _ ↦ Λ₀) y_inf fF fS emrkcDefaultEps 1 1 dt)^[n] 0 -
          TauCeti.flowOfLipschitz (emrkcTotalRHS (fun _ ↦ Λ₀) y_inf fF fS) hv₀
            ((n : ℝ) * dt) 0‖ ≤
          C₀ * dt * gronwallEnvelope (2 * L₀) ((n : ℝ) * dt)) ∧
      (∃ Cloc Lbar : ℝ, 0 ≤ Cloc ∧ 0 ≤ Lbar ∧
        (∀ dt ∈ Set.Icc (0 : ℝ) (1 / 100 : ℝ), ∀ y ∈ Metric.closedBall (0 : Fin 3 → ℝ) (1 / 2),
          ‖emrkcAutonomousStep Λ y_inf fF fS emrkcDefaultEps 1 1 dt y -
            TauCeti.flowOfLipschitz (emrkcTotalRHS Λ y_inf fF fS) hv dt y‖ ≤ Cloc * dt ^ 2) ∧
        (∀ dt ∈ Set.Ioc (0 : ℝ) (1 / 100 : ℝ), ∀ n : ℕ, (n : ℝ) * dt ≤ (1 / 20 : ℝ) →
          ‖(emrkcAutonomousStep Λ y_inf fF fS emrkcDefaultEps 1 1 dt)^[n] 0 -
            TauCeti.flowOfLipschitz (emrkcTotalRHS Λ y_inf fF fS) hv ((n : ℝ) * dt) 0‖ ≤
            Cloc * dt * gronwallEnvelope (2 * Lbar) ((n : ℝ) * dt))) := by
  refine ⟨witnessALam, witnessLambda, witnessYInf, witnessFF, witnessFS, 1, 1,
    lipschitzWith_witnessTotalRHS_const, lipschitzWith_witnessTotalRHS, ?_,
    exists_witness_const_lambda, exists_witness_var_lambda⟩
  refine ⟨by norm_num [witnessALam], ?_, ?_, ?_⟩
  · simp [witnessLambda, witnessALam, witnessBLam]
  · intro h
    have h0 := congr_fun h 0
    simp [witnessYInf] at h0
  · intro h
    have h0 := congr_fun h 0
    simp only [emrkcTotalRHS_apply, witnessFF, witnessFS, witnessLambda,
      Pi.zero_apply, norm_zero, add_zero, inv_one, one_smul, zero_sub, Matrix.mulVec_zero,
      Matrix.add_mulVec, Matrix.mulVec_neg] at h0
    simp [witnessALam, witnessBLam, witnessYInf, dotProduct, Fin.sum_univ_three] at h0
    norm_num at h0

end Witness

end Papers.arxiv_2401_01745
