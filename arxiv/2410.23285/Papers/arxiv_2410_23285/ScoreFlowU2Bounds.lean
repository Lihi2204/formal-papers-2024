module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gen Li, Changxiao Cai, "Provable
   Acceleration for Diffusion Models under Minimal Assumptions", arXiv:2410.23285 (v3),
   https://arxiv.org/abs/2410.23285. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_23285.ScoreFlowU1Bounds

/-!
# Second Time Derivative `u₂` Moment Bound

Formalizes the `L^k` moment bound `moment_u2Flow_le` (`eq:u2-l2norm-ub-lemma`) from
`lemma:u1-u2-l2norm` in `arXiv:2410.23285v3` for the exact second time derivative `u2Expr`.

## Main declarations

* `integrable_u2Expr_pow`, `moment_u2Flow_le`
-/

public section

namespace Papers.arxiv_2410_23285

noncomputable section

open scoped ContDiff ENNReal NNReal RealInnerProductSpace Topology
open scoped Papers.arxiv_2410_23285
open MeasureTheory ProbabilityTheory Real

section MomentU2Bounds

private lemma abs_f2_add_f1sq_V_le {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) (x x₀ : EuclideanSpace ℝ (Fin d)) :
    |f2Expr τ x (u0Expr P₀ τ x) (u1Expr P₀ τ x) x₀ + f1Expr τ x (u0Expr P₀ τ x) x₀ ^ 2| ≤
      4 * (2 * τ ^ 2 * (1 - τ))⁻¹ ^ 2 * ‖x - √(1 - τ) • x₀‖ ^ 4 +
      (τ ^ 3 * (1 - τ))⁻¹ * ‖x - √(1 - τ) • x₀‖ ^ 2 +
      4 * (2 * τ * (1 - τ))⁻¹ ^ 2 * ‖tildeScore P₀ τ x‖ ^ 2 * ‖x - √(1 - τ) • x₀‖ ^ 2 +
      ((τ ^ 2 * (1 - τ) ^ 2)⁻¹ * ‖tildeScore P₀ τ x‖ +
        (√(1 - τ) / (2 * τ)) * ‖u1Expr P₀ τ x‖) * ‖x - √(1 - τ) • x₀‖ ^ 1 +
      (4 * τ * (1 - τ) ^ 2)⁻¹ * ‖tildeScore P₀ τ x‖ ^ 2 := by
  have hτ0 : 0 < τ := hτ.1; have h1τ : 0 < 1 - τ := sub_pos.mpr hτ.2
  set V := x - √(1 - τ) • x₀; set S := ‖tildeScore P₀ τ x‖; set U1 := ‖u1Expr P₀ τ x‖
  have hf2 : |f2Expr τ x (u0Expr P₀ τ x) (u1Expr P₀ τ x) x₀| ≤
      (τ ^ 3 * (1 - τ))⁻¹ * ‖V‖ ^ 2 + (τ ^ 2 * (1 - τ) ^ 2)⁻¹ * S * ‖V‖ ^ 1 +
      (√(1 - τ) / (2 * τ)) * U1 * ‖V‖ ^ 1 + (4 * τ * (1 - τ) ^ 2)⁻¹ * S ^ 2 := by
    rw [f2Expr_eq P₀ hτ x x₀, pow_one]
    have ht1 : |-(τ ^ 3 * (1 - τ))⁻¹ * ‖V‖ ^ 2| = (τ ^ 3 * (1 - τ))⁻¹ * ‖V‖ ^ 2 := by
      rw [abs_mul, abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (sq_nonneg _)]
    have ht2 : |(τ ^ 2 * (1 - τ) ^ 2)⁻¹ * ⟪V, tildeScore P₀ τ x⟫| ≤
        (τ ^ 2 * (1 - τ) ^ 2)⁻¹ * S * ‖V‖ := by
      rw [abs_mul, abs_of_nonneg (by positivity), mul_assoc (τ ^ 2 * (1 - τ) ^ 2)⁻¹]
      exact mul_le_mul_of_nonneg_left
        ((abs_real_inner_le_norm _ _).trans_eq (mul_comm ‖V‖ S)) (by positivity)
    have ht3 : |(√(1 - τ) / (2 * τ)) * ⟪V, u1Expr P₀ τ x⟫| ≤
        (√(1 - τ) / (2 * τ)) * U1 * ‖V‖ := by
      rw [abs_mul, abs_of_nonneg (by positivity), mul_assoc (√(1 - τ) / (2 * τ))]
      exact mul_le_mul_of_nonneg_left
        ((abs_real_inner_le_norm _ _).trans_eq (mul_comm ‖V‖ U1)) (by positivity)
    have ht4 : |(4 * τ * (1 - τ) ^ 2)⁻¹ * S ^ 2| = (4 * τ * (1 - τ) ^ 2)⁻¹ * S ^ 2 :=
      abs_of_nonneg (by positivity)
    have h_tri : |-(τ ^ 3 * (1 - τ))⁻¹ * ‖V‖ ^ 2 -
        (τ ^ 2 * (1 - τ) ^ 2)⁻¹ * ⟪V, tildeScore P₀ τ x⟫ +
        √(1 - τ) / (2 * τ) * ⟪V, u1Expr P₀ τ x⟫ -
        (4 * τ * (1 - τ) ^ 2)⁻¹ * ‖tildeScore P₀ τ x‖ ^ 2| ≤
      |-(τ ^ 3 * (1 - τ))⁻¹ * ‖V‖ ^ 2| + |(τ ^ 2 * (1 - τ) ^ 2)⁻¹ * ⟪V, tildeScore P₀ τ x⟫| +
        |√(1 - τ) / (2 * τ) * ⟪V, u1Expr P₀ τ x⟫| + |(4 * τ * (1 - τ) ^ 2)⁻¹ * S ^ 2| :=
      (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
        (add_le_add (abs_sub _ _) le_rfl)) le_rfl)
    linarith
  have hf1sq : f1Expr τ x (u0Expr P₀ τ x) x₀ ^ 2 ≤
      4 * (2 * τ ^ 2 * (1 - τ))⁻¹ ^ 2 * ‖V‖ ^ 4 +
      4 * (2 * τ * (1 - τ))⁻¹ ^ 2 * S ^ 2 * ‖V‖ ^ 2 := by
    have h0 := abs_f1Expr_V_le P₀ hτ x x₀
    have ha : 0 ≤ (2 * τ ^ 2 * (1 - τ))⁻¹ * ‖V‖ ^ 2 := by positivity
    have hb : 0 ≤ (2 * τ * (1 - τ))⁻¹ * S * ‖V‖ ^ 1 := by positivity
    calc f1Expr τ x (u0Expr P₀ τ x) x₀ ^ 2
        = |f1Expr τ x (u0Expr P₀ τ x) x₀| ^ 2 := (sq_abs _).symm
      _ ≤ ((2 * τ ^ 2 * (1 - τ))⁻¹ * ‖V‖ ^ 2 + (2 * τ * (1 - τ))⁻¹ * S * ‖V‖ ^ 1) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h0 2
      _ ≤ 2 ^ 2 * (((2 * τ ^ 2 * (1 - τ))⁻¹ * ‖V‖ ^ 2) ^ 2 +
            ((2 * τ * (1 - τ))⁻¹ * S * ‖V‖ ^ 1) ^ 2) := add_pow_le_two_pow ha hb 2
      _ = 4 * (2 * τ ^ 2 * (1 - τ))⁻¹ ^ 2 * ‖V‖ ^ 4 +
            4 * (2 * τ * (1 - τ))⁻¹ ^ 2 * S ^ 2 * ‖V‖ ^ 2 := by ring
  have hsq_abs : |f1Expr τ x (u0Expr P₀ τ x) x₀ ^ 2| = f1Expr τ x (u0Expr P₀ τ x) x₀ ^ 2 :=
    abs_of_nonneg (sq_nonneg _)
  refine (abs_add_le _ _).trans ?_
  rw [hsq_abs]; linarith

private lemma abs_g2Expr_le_terms {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) (x : EuclideanSpace ℝ (Fin d)) :
    |g2Expr P₀ τ x| ≤
      4 * (2 * τ ^ 2 * (1 - τ))⁻¹ ^ 2 * postResMom P₀ τ 4 x +
      (τ ^ 3 * (1 - τ))⁻¹ * postResMom P₀ τ 2 x +
      4 * (2 * τ * (1 - τ))⁻¹ ^ 2 * (‖tildeScore P₀ τ x‖ ^ 2 * postResMom P₀ τ 2 x) +
      (τ ^ 2 * (1 - τ) ^ 2)⁻¹ * (‖tildeScore P₀ τ x‖ * postResMom P₀ τ 1 x) +
      (√(1 - τ) / (2 * τ)) * (‖u1Expr P₀ τ x‖ * postResMom P₀ τ 1 x) +
      (4 * τ * (1 - τ) ^ 2)⁻¹ * ‖tildeScore P₀ τ x‖ ^ 2 := by
  have : IsProbabilityMeasure (posterior P₀ τ x) := isProbabilityMeasure_posterior P₀ hτ x
  have hτ0 : 0 < τ := hτ.1; have h1τ : 0 < 1 - τ := sub_pos.mpr hτ.2
  set c4 := 4 * (2 * τ ^ 2 * (1 - τ))⁻¹ ^ 2; set c2a := (τ ^ 3 * (1 - τ))⁻¹
  set c2b := 4 * (2 * τ * (1 - τ))⁻¹ ^ 2 * ‖tildeScore P₀ τ x‖ ^ 2
  set c1 := (τ ^ 2 * (1 - τ) ^ 2)⁻¹ * ‖tildeScore P₀ τ x‖ + (√(1 - τ) / (2 * τ)) * ‖u1Expr P₀ τ x‖
  set c0 := (4 * τ * (1 - τ) ^ 2)⁻¹ * ‖tildeScore P₀ τ x‖ ^ 2
  have hc2a : 0 ≤ c2a := by dsimp only [c2a]; positivity
  have hc2b : 0 ≤ c2b := by dsimp only [c2b]; positivity
  have hc1 : 0 ≤ c1 := by dsimp only [c1]; positivity
  have hc0 : 0 ≤ c0 := by dsimp only [c0]; positivity
  have hint_g : Integrable (fun x₀ ↦ f2Expr τ x (u0Expr P₀ τ x) (u1Expr P₀ τ x) x₀ +
      f1Expr τ x (u0Expr P₀ τ x) x₀ ^ 2) (posterior P₀ τ x) :=
    integrable_posterior_of_V_poly P₀ hτ x
      ((continuous_f2Expr_x₀ τ x _ _).add ((continuous_f1Expr_x₀ τ x _).pow 2))
      (C := c4 + c2a + c2b + c1 + c0) (m := 4) fun x₀ ↦ by
        rw [Real.norm_eq_abs]
        set u := ‖x - √(1 - τ) • x₀‖
        have h1 := pow_le_one_add_pow (norm_nonneg (x - √(1 - τ) • x₀)) (by omega : 1 ≤ 4)
        have h2 := pow_le_one_add_pow (norm_nonneg (x - √(1 - τ) • x₀)) (by omega : 2 ≤ 4)
        have h0 := le_add_of_nonneg_right (a := (1 : ℝ))
          (pow_nonneg (norm_nonneg (x - √(1 - τ) • x₀)) 4)
        have hpt := abs_f2_add_f1sq_V_le P₀ hτ x x₀
        nlinarith
  have hi (m : ℕ) := integrable_sub_smul_pow_posterior P₀ hτ0 x m
  have hint_rhs : Integrable (fun x₀ ↦ ((c4 * ‖x - √(1 - τ) • x₀‖ ^ 4 +
      c2a * ‖x - √(1 - τ) • x₀‖ ^ 2) + c2b * ‖x - √(1 - τ) • x₀‖ ^ 2) +
      (c1 * ‖x - √(1 - τ) • x₀‖ ^ 1 + c0)) (posterior P₀ τ x) :=
    integrable_fun_add (integrable_fun_add (integrable_fun_add ((hi 4).const_mul c4)
      ((hi 2).const_mul c2a)) ((hi 2).const_mul c2b))
      (integrable_fun_add ((hi 1).const_mul c1) (integrable_const c0))
  rw [g2Expr_def, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono hint_g.norm hint_rhs fun x₀ ↦ by
    rw [Real.norm_eq_abs]; exact (abs_f2_add_f1sq_V_le P₀ hτ x x₀).trans_eq (by
      dsimp only [c4, c2a, c2b, c1, c0]; ring)).trans_eq ?_)
  rw [integral_add (integrable_fun_add (integrable_fun_add ((hi 4).const_mul c4)
      ((hi 2).const_mul c2a)) ((hi 2).const_mul c2b))
      (integrable_fun_add ((hi 1).const_mul c1) (integrable_const c0)),
    integral_add (integrable_fun_add ((hi 4).const_mul c4) ((hi 2).const_mul c2a))
      ((hi 2).const_mul c2b),
    integral_add ((hi 4).const_mul c4) ((hi 2).const_mul c2a),
    integral_add ((hi 1).const_mul c1) (integrable_const c0),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const, probReal_univ, one_smul, ← postResMom_def, ← postResMom_def,
    ← postResMom_def]
  dsimp only [c4, c2a, c2b, c1, c0]; ring

private lemma norm_h2Expr_le_terms {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) (x : EuclideanSpace ℝ (Fin d)) :
    ‖h2Expr P₀ τ x‖ ≤
      (√(1 - τ))⁻¹ * (4 * (2 * τ ^ 2 * (1 - τ))⁻¹ ^ 2 * postResMom P₀ τ 5 x +
        (τ ^ 3 * (1 - τ))⁻¹ * postResMom P₀ τ 3 x +
        4 * (2 * τ * (1 - τ))⁻¹ ^ 2 * (‖tildeScore P₀ τ x‖ ^ 2 * postResMom P₀ τ 3 x) +
        (τ ^ 2 * (1 - τ) ^ 2)⁻¹ * (‖tildeScore P₀ τ x‖ * postResMom P₀ τ 2 x) +
        (√(1 - τ) / (2 * τ)) * (‖u1Expr P₀ τ x‖ * postResMom P₀ τ 2 x) +
        (4 * τ * (1 - τ) ^ 2)⁻¹ * (‖tildeScore P₀ τ x‖ ^ 2 * postResMom P₀ τ 1 x)) := by
  have : IsProbabilityMeasure (posterior P₀ τ x) := isProbabilityMeasure_posterior P₀ hτ x
  have hτ0 : 0 < τ := hτ.1; have h1τ : 0 < 1 - τ := sub_pos.mpr hτ.2
  have hs1τ : 0 < √(1 - τ) := Real.sqrt_pos.mpr h1τ
  set c4 := 4 * (2 * τ ^ 2 * (1 - τ))⁻¹ ^ 2; set c2a := (τ ^ 3 * (1 - τ))⁻¹
  set c2b := 4 * (2 * τ * (1 - τ))⁻¹ ^ 2 * ‖tildeScore P₀ τ x‖ ^ 2
  set c1 := (τ ^ 2 * (1 - τ) ^ 2)⁻¹ * ‖tildeScore P₀ τ x‖ + (√(1 - τ) / (2 * τ)) * ‖u1Expr P₀ τ x‖
  set c0 := (4 * τ * (1 - τ) ^ 2)⁻¹ * ‖tildeScore P₀ τ x‖ ^ 2
  have hc4 : 0 ≤ c4 := by dsimp only [c4]; positivity
  have hc2a : 0 ≤ c2a := by dsimp only [c2a]; positivity
  have hc2b : 0 ≤ c2b := by dsimp only [c2b]; positivity
  have hc1 : 0 ≤ c1 := by dsimp only [c1]; positivity
  have hc0 : 0 ≤ c0 := by dsimp only [c0]; positivity
  have hsub : ∀ x₀, (√(1 - τ))⁻¹ • x - x₀ = (√(1 - τ))⁻¹ • (x - √(1 - τ) • x₀) := fun x₀ ↦ by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hs1τ.ne', one_smul]
  have hpt : ∀ x₀, ‖(f2Expr τ x (u0Expr P₀ τ x) (u1Expr P₀ τ x) x₀ +
        f1Expr τ x (u0Expr P₀ τ x) x₀ ^ 2) • ((√(1 - τ))⁻¹ • x - x₀)‖ ≤
      (√(1 - τ))⁻¹ * (((c4 * ‖x - √(1 - τ) • x₀‖ ^ 5 + c2a * ‖x - √(1 - τ) • x₀‖ ^ 3) +
        c2b * ‖x - √(1 - τ) • x₀‖ ^ 3) +
        (c1 * ‖x - √(1 - τ) • x₀‖ ^ 2 + c0 * ‖x - √(1 - τ) • x₀‖ ^ 1)) := fun x₀ ↦ by
    rw [hsub x₀, norm_smul, norm_smul, norm_inv, Real.norm_eq_abs, Real.norm_of_nonneg hs1τ.le,
      mul_left_comm]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (abs_f2_add_f1sq_V_le P₀ hτ x x₀) (norm_nonneg (x - √(1 - τ) • x₀)))
      (inv_nonneg.mpr hs1τ.le)).trans_eq ?_
    dsimp only [c4, c2a, c2b, c1, c0]; simp only [pow_one]; ring
  have hint_h2 : Integrable (fun x₀ ↦ (f2Expr τ x (u0Expr P₀ τ x) (u1Expr P₀ τ x) x₀ +
      f1Expr τ x (u0Expr P₀ τ x) x₀ ^ 2) • ((√(1 - τ))⁻¹ • x - x₀)) (posterior P₀ τ x) :=
    integrable_posterior_of_V_poly P₀ hτ x
      (((continuous_f2Expr_x₀ τ x _ _).add ((continuous_f1Expr_x₀ τ x _).pow 2)).smul (by fun_prop))
      (C := (√(1 - τ))⁻¹ * (c4 + c2a + c2b + c1 + c0)) (m := 5) fun x₀ ↦ (hpt x₀).trans (by
        set u := ‖x - √(1 - τ) • x₀‖
        have h1 := pow_le_one_add_pow (norm_nonneg (x - √(1 - τ) • x₀)) (by omega : 2 ≤ 5)
        have h2 := pow_le_one_add_pow (norm_nonneg (x - √(1 - τ) • x₀)) (by omega : 3 ≤ 5)
        have h3 := pow_le_one_add_pow (norm_nonneg (x - √(1 - τ) • x₀)) (by omega : 1 ≤ 5)
        have h5 := le_add_of_nonneg_left (a := u ^ 5) zero_le_one
        have hsum : ((c4 * u ^ 5 + c2a * u ^ 3) + c2b * u ^ 3) + (c1 * u ^ 2 + c0 * u ^ 1) ≤
            (c4 + c2a + c2b + c1 + c0) * (1 + u ^ 5) :=
          (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h5 hc4)
            (mul_le_mul_of_nonneg_left h2 hc2a)) (mul_le_mul_of_nonneg_left h2 hc2b))
            (add_le_add (mul_le_mul_of_nonneg_left h1 hc1)
              (mul_le_mul_of_nonneg_left h3 hc0))).trans_eq (by ring)
        exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hs1τ.le)).trans_eq (by ring))
  have hi (m : ℕ) := integrable_sub_smul_pow_posterior P₀ hτ0 x m
  have hint_rhs : Integrable (fun x₀ ↦ (√(1 - τ))⁻¹ * (((c4 * ‖x - √(1 - τ) • x₀‖ ^ 5 +
      c2a * ‖x - √(1 - τ) • x₀‖ ^ 3) + c2b * ‖x - √(1 - τ) • x₀‖ ^ 3) +
      (c1 * ‖x - √(1 - τ) • x₀‖ ^ 2 + c0 * ‖x - √(1 - τ) • x₀‖ ^ 1))) (posterior P₀ τ x) :=
    (integrable_fun_add (integrable_fun_add (integrable_fun_add ((hi 5).const_mul c4)
      ((hi 3).const_mul c2a)) ((hi 3).const_mul c2b))
      (integrable_fun_add ((hi 2).const_mul c1) ((hi 1).const_mul c0))).const_mul _
  rw [h2Expr_def]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono hint_h2.norm hint_rhs hpt).trans_eq ?_)
  rw [integral_const_mul, integral_add (integrable_fun_add (integrable_fun_add ((hi 5).const_mul c4)
      ((hi 3).const_mul c2a)) ((hi 3).const_mul c2b))
      (integrable_fun_add ((hi 2).const_mul c1) ((hi 1).const_mul c0)),
    integral_add (integrable_fun_add ((hi 5).const_mul c4) ((hi 3).const_mul c2a))
      ((hi 3).const_mul c2b),
    integral_add ((hi 5).const_mul c4) ((hi 3).const_mul c2a),
    integral_add ((hi 2).const_mul c1) ((hi 1).const_mul c0),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, ← postResMom_def, ← postResMom_def, ← postResMom_def, ← postResMom_def]
  dsimp only [c4, c2a, c2b, c1, c0]; ring


private lemma inv_p31 (c : ℝ) {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) (k : ℕ) :
    (c * τ ^ 3 * (1 - τ))⁻¹ ^ k = c⁻¹ ^ k * τ ^ (-3 * (k : ℝ)) * (1 - τ) ^ (-(k : ℝ)) := by
  rw [← pow_one (1 - τ), inv_coeff_pow c hτ 3 1 k]; simp

private lemma moment_g2Expr_le {k : ℕ} (hk : 1 ≤ k) :
    ∃ C > 0, ∀ {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
      {τ : ℝ}, τ ∈ Set.Ioo 0 1 → 1 ≤ d →
      Integrable (fun x ↦ |g2Expr P₀ τ x| ^ k) (tildeLaw P₀ τ) ∧
        ∫ x, |g2Expr P₀ τ x| ^ k ∂(tildeLaw P₀ τ) ≤
          C * ((d : ℝ) ^ (2 * (k : ℝ)) * τ ^ (-2 * (k : ℝ)) * (1 - τ) ^ (-2 * (k : ℝ))) := by
  obtain ⟨Cm4, hCm4, hM4⟩ := moment_postResMom_le (m := 4) (k := k) (by omega) hk
  obtain ⟨Cm2, hCm2, hM2⟩ := moment_postResMom_le (m := 2) (k := k) (by omega) hk
  obtain ⟨Cs22, hCs22, hS22⟩ := moment_score_pow_mul_postResMom_le (a := 2) (b := 1) (m := 2)
    (k := k) (by omega) (by omega) hk
  obtain ⟨Cs11, hCs11, hS11⟩ := moment_score_pow_mul_postResMom_le (a := 1) (b := 1) (m := 1)
    (k := k) le_rfl le_rfl hk
  obtain ⟨Cu1, hCu1, hU1⟩ := moment_u1Expr_le_pos (k := 2 * k) (by omega)
  obtain ⟨Cm1, hCm1, hM1⟩ := moment_postResMom_le (m := 1) (k := 2 * k) le_rfl (by omega)
  obtain ⟨Cs2, hCs2, hS2⟩ := moment_tildeScore_monomial (k := 2 * k) (by omega)
  set C4 := √Cu1 * √Cm1
  refine ⟨6 ^ k * (Cm4 + Cm2 + Cs22 + Cs11 + 2⁻¹ ^ k * C4 + 4⁻¹ ^ k * Cs2), by positivity,
    fun {d} P₀ _ {τ} hτ hd ↦ ?_⟩
  have hτ0 : 0 < τ := hτ.1; have h1τ : 0 < 1 - τ := sub_pos.mpr hτ.2
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by linarith
  have h42 : (4 : ℝ) ^ k * 2⁻¹ ^ (2 * k) = 1 := by
    rw [pow_mul, ← mul_pow]; norm_num
  have hc0 : (4 * (2 * τ ^ 2 * (1 - τ))⁻¹ ^ 2) ^ k =
      1 * τ ^ (-4 * (k : ℝ)) * (1 - τ) ^ (-2 * (k : ℝ)) := by
    rw [mul_pow, ← pow_mul, inv_p21 2 hτ (2 * k)]
    have hexp1 : -2 * ((2 * k : ℕ) : ℝ) = -4 * (k : ℝ) := by push_cast; ring
    have hexp2 : -((2 * k : ℕ) : ℝ) = -2 * (k : ℝ) := by push_cast; ring
    calc 4 ^ k * (2⁻¹ ^ (2 * k) * τ ^ (-2 * ((2 * k : ℕ) : ℝ)) *
          (1 - τ) ^ (-((2 * k : ℕ) : ℝ)))
        = (4 ^ k * 2⁻¹ ^ (2 * k)) * τ ^ (-2 * ((2 * k : ℕ) : ℝ)) *
            (1 - τ) ^ (-((2 * k : ℕ) : ℝ)) := by ring
      _ = 1 * τ ^ (-4 * (k : ℝ)) * (1 - τ) ^ (-2 * (k : ℝ)) := by
          rw [h42, hexp1, hexp2]
  have h0 := scaled_moment_le hd_ge1 hτ (2 * (k : ℝ)) (-2 * (k : ℝ)) (-2 * (k : ℝ))
    hc0 (hM4 P₀ hτ hd).1 (hM4 P₀ hτ hd).2 (by positivity) zero_le_one hCm4.le
    (by linarith) (by linarith) (by linarith)
  have hc1 : ((τ ^ 3 * (1 - τ))⁻¹) ^ k = 1 * τ ^ (-3 * (k : ℝ)) * (1 - τ) ^ (-(k : ℝ)) := by
    simpa only [one_mul, inv_one, one_pow] using inv_p31 1 hτ k
  have h1 := scaled_moment_le hd_ge1 hτ (2 * (k : ℝ)) (-2 * (k : ℝ)) (-2 * (k : ℝ))
    hc1 (hM2 P₀ hτ hd).1 (hM2 P₀ hτ hd).2 (by positivity) zero_le_one hCm2.le
    (by linarith [show (0 : ℝ) ≤ k by positivity]) (by linarith)
    (by linarith [show (0 : ℝ) ≤ k by positivity])
  have hc2 : (4 * (2 * τ * (1 - τ))⁻¹ ^ 2) ^ k =
      1 * τ ^ (-2 * (k : ℝ)) * (1 - τ) ^ (-2 * (k : ℝ)) := by
    rw [mul_pow, ← pow_mul, inv_p11 2 hτ (2 * k)]
    have hexp : -((2 * k : ℕ) : ℝ) = -2 * (k : ℝ) := by push_cast; ring
    calc 4 ^ k * (2⁻¹ ^ (2 * k) * τ ^ (-((2 * k : ℕ) : ℝ)) *
          (1 - τ) ^ (-((2 * k : ℕ) : ℝ)))
        = (4 ^ k * 2⁻¹ ^ (2 * k)) * τ ^ (-((2 * k : ℕ) : ℝ)) *
            (1 - τ) ^ (-((2 * k : ℕ) : ℝ)) := by ring
      _ = 1 * τ ^ (-2 * (k : ℝ)) * (1 - τ) ^ (-2 * (k : ℝ)) := by
          rw [h42, hexp]
  have hs22_int : Integrable (fun x ↦ (‖tildeScore P₀ τ x‖ ^ 2 * postResMom P₀ τ 2 x) ^ k)
      (tildeLaw P₀ τ) :=
    (integrable_tildeScore_mul_postResMom P₀ hτ (2 * k) k 2).congr
      (ae_of_all _ fun _ ↦ by dsimp only; rw [mul_pow, ← pow_mul])
  have hS22' : ∫ x, (‖tildeScore P₀ τ x‖ ^ 2 * postResMom P₀ τ 2 x) ^ k ∂(tildeLaw P₀ τ) ≤
      Cs22 * ((d : ℝ) ^ (2 * (k : ℝ)) * τ ^ (0 : ℝ) * (1 - τ) ^ (0 : ℝ)) := by
    have hS₀ := hS22 P₀ hτ hd
    simp only [pow_one, Nat.cast_one, Nat.cast_ofNat, mul_one] at hS₀
    exact hS₀.trans_eq (by rw [show (2 + 2 : ℝ) * k / 2 = 2 * k by ring, sub_self, zero_mul,
      zero_div])
  have h2 := scaled_moment_le hd_ge1 hτ (2 * (k : ℝ)) (-2 * (k : ℝ)) (-2 * (k : ℝ))
    hc2 hs22_int hS22' (by positivity) zero_le_one hCs22.le le_rfl (by linarith) (by linarith)
  have hc3 : (τ ^ 2 * (1 - τ) ^ 2)⁻¹ ^ k = 1 * τ ^ (-2 * (k : ℝ)) * (1 - τ) ^ (-2 * (k : ℝ)) := by
    have h := inv_coeff_pow 1 hτ 2 2 k
    simpa only [one_mul, inv_one, one_pow, Nat.cast_ofNat] using h
  have hs11_int : Integrable (fun x ↦ (‖tildeScore P₀ τ x‖ * postResMom P₀ τ 1 x) ^ k)
      (tildeLaw P₀ τ) :=
    (integrable_tildeScore_mul_postResMom P₀ hτ k k 1).congr
      (ae_of_all _ fun _ ↦ by dsimp only; simp [mul_pow])
  have hS11' : ∫ x, (‖tildeScore P₀ τ x‖ * postResMom P₀ τ 1 x) ^ k ∂(tildeLaw P₀ τ) ≤
      Cs11 * ((d : ℝ) ^ (k : ℝ) * τ ^ (0 : ℝ) * (1 - τ) ^ (0 : ℝ)) := by
    have hS₀ := hS11 P₀ hτ hd
    simp only [pow_one, Nat.cast_one, one_mul] at hS₀
    exact hS₀.trans_eq (by rw [show (1 + 1 : ℝ) * k / 2 = k by ring, sub_self, zero_mul, zero_div])
  have h3 := scaled_moment_le hd_ge1 hτ (2 * (k : ℝ)) (-2 * (k : ℝ)) (-2 * (k : ℝ))
    hc3 hs11_int hS11' (by positivity) zero_le_one hCs11.le
    (by linarith [show (0 : ℝ) ≤ k by positivity]) (by linarith) (by linarith)
  have hcs4 := cs_monomial_nonneg_le hd_pos hτ hCu1 hCm1
    (continuous_u1Expr P₀ hτ).norm.aestronglyMeasurable
    (continuous_postResMom P₀ hτ 1).aestronglyMeasurable
    (fun _ ↦ norm_nonneg _) (postResMom_nonneg P₀ τ 1) (hU1 P₀ hτ hd).1 (hM1 P₀ hτ hd).1
    (hU1 P₀ hτ hd).2 (hM1 P₀ hτ hd).2
  have h4 := scaled_moment_le hd_ge1 hτ (2 * (k : ℝ)) (-2 * (k : ℝ)) (-2 * (k : ℝ))
    (sqrt_div_mul_pow hτ k) hcs4.1 hcs4.2 (by positivity) (by positivity)
    (mul_pos (Real.sqrt_pos.mpr hCu1) (Real.sqrt_pos.mpr hCm1)).le
    (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
  have hc5 : (4 * τ * (1 - τ) ^ 2)⁻¹ ^ k = 4⁻¹ ^ k * τ ^ (-(k : ℝ)) * (1 - τ) ^ (-2 * (k : ℝ)) :=
    inv_p12 4 hτ k
  have hs2_int : Integrable (fun x ↦ (‖tildeScore P₀ τ x‖ ^ 2) ^ k) (tildeLaw P₀ τ) :=
    (hS2 P₀ hτ hd).1.congr (ae_of_all _ fun _ ↦ by dsimp only; rw [← pow_mul, mul_comm 2 k])
  have hS2' : ∫ x, (‖tildeScore P₀ τ x‖ ^ 2) ^ k ∂(tildeLaw P₀ τ) ≤
      Cs2 * ((d : ℝ) ^ (k : ℝ) * τ ^ (-(k : ℝ)) * (1 - τ) ^ (0 : ℝ)) := by
    have h := (hS2 P₀ hτ hd).2
    rw [show (fun x ↦ ‖tildeScore P₀ τ x‖ ^ (2 * k)) = fun x ↦ (‖tildeScore P₀ τ x‖ ^ 2) ^ k from
      funext fun x ↦ by rw [← pow_mul, mul_comm 2 k]] at h
    exact h.trans_eq (by
      rw [show ((2 * k : ℕ) : ℝ) / 2 = (k : ℝ) by push_cast; ring,
        show -((2 * k : ℕ) : ℝ) / 2 = -(k : ℝ) by push_cast; ring])
  have h5 := scaled_moment_le hd_ge1 hτ (2 * (k : ℝ)) (-2 * (k : ℝ)) (-2 * (k : ℝ))
    hc5 hs2_int hS2' (by positivity) (by positivity) hCs2.le
    (by linarith [show (0 : ℝ) ≤ k by positivity]) (by linarith) (by linarith)
  refine mono_fin_sum_pow_le (n := 6) (by omega)
    (fun i x ↦ match i with
      | 0 => 4 * (2 * τ ^ 2 * (1 - τ))⁻¹ ^ 2 * postResMom P₀ τ 4 x
      | 1 => (τ ^ 3 * (1 - τ))⁻¹ * postResMom P₀ τ 2 x
      | 2 => 4 * (2 * τ * (1 - τ))⁻¹ ^ 2 * (‖tildeScore P₀ τ x‖ ^ 2 * postResMom P₀ τ 2 x)
      | 3 => (τ ^ 2 * (1 - τ) ^ 2)⁻¹ * (‖tildeScore P₀ τ x‖ * postResMom P₀ τ 1 x)
      | 4 => (√(1 - τ) / (2 * τ)) * (‖u1Expr P₀ τ x‖ * postResMom P₀ τ 1 x)
      | 5 => (4 * τ * (1 - τ) ^ 2)⁻¹ * ‖tildeScore P₀ τ x‖ ^ 2)
    (fun i ↦ match i with
      | 0 => 1 * Cm4 | 1 => 1 * Cm2 | 2 => 1 * Cs22
      | 3 => 1 * Cs11 | 4 => 2⁻¹ ^ k * C4 | 5 => 4⁻¹ ^ k * Cs2)
    ((d : ℝ) ^ (2 * (k : ℝ)) * τ ^ (-2 * (k : ℝ)) * (1 - τ) ^ (-2 * (k : ℝ)))
    (continuous_g2Expr_snd P₀ hτ).abs.aestronglyMeasurable
    (fun _ ↦ abs_nonneg _)
    (fun i ↦ by fin_cases i <;> [exact h0; exact h1; exact h2; exact h3; exact h4; exact h5])
    (fun i x ↦ by
      have hp1 := postResMom_nonneg P₀ τ 1 x; have hp2 := postResMom_nonneg P₀ τ 2 x
      have hp4 := postResMom_nonneg P₀ τ 4 x
      fin_cases i <;> dsimp <;> positivity)
    (fun x ↦ (abs_g2Expr_le_terms P₀ hτ x).trans_eq (by simp [Fin.sum_univ_six])) |>.imp id
    (fun h ↦ h.trans_eq (by simp [Fin.sum_univ_six, C4, mul_assoc]))

private lemma moment_inv_mul_h2Expr_le {k : ℕ} (hk : 1 ≤ k) :
    ∃ C > 0, ∀ {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
      {τ : ℝ}, τ ∈ Set.Ioo 0 1 → 1 ≤ d →
      Integrable (fun x ↦ ((τ * (1 - τ))⁻¹ * ‖h2Expr P₀ τ x‖) ^ k) (tildeLaw P₀ τ) ∧
        ∫ x, ((τ * (1 - τ))⁻¹ * ‖h2Expr P₀ τ x‖) ^ k ∂(tildeLaw P₀ τ) ≤
          C * ((d : ℝ) ^ ((5 : ℝ) * k / 2) * τ ^ (-(5 : ℝ) * k / 2) *
            (1 - τ) ^ (-(7 : ℝ) * k / 2)) := by
  obtain ⟨Cm5, hCm5, hM5⟩ := moment_postResMom_le (m := 5) (k := k) (by omega) hk
  obtain ⟨Cm3, hCm3, hM3⟩ := moment_postResMom_le (m := 3) (k := k) (by omega) hk
  obtain ⟨Cs23, hCs23, hS23⟩ := moment_score_pow_mul_postResMom_le (a := 2) (b := 1) (m := 3)
    (k := k) (by omega) (by omega) hk
  obtain ⟨Cs12, hCs12, hS12⟩ := moment_score_pow_mul_postResMom_le (a := 1) (b := 1) (m := 2)
    (k := k) le_rfl (by omega) hk
  obtain ⟨Cu1, hCu1, hU1⟩ := moment_u1Expr_le_pos (k := 2 * k) (by omega)
  obtain ⟨Cm2, hCm2, hM2⟩ := moment_postResMom_le (m := 2) (k := 2 * k) (by omega) (by omega)
  obtain ⟨Cs21, hCs21, hS21⟩ := moment_score_pow_mul_postResMom_le (a := 2) (b := 1) (m := 1)
    (k := k) (by omega) le_rfl hk
  set C4 := √Cu1 * √Cm2
  refine ⟨6 ^ k * (Cm5 + Cm3 + Cs23 + Cs12 + 2⁻¹ ^ k * C4 + 4⁻¹ ^ k * Cs21), by positivity,
    fun {d} P₀ _ {τ} hτ hd ↦ ?_⟩
  have hτ0 : 0 < τ := hτ.1; have h1τ : 0 < 1 - τ := sub_pos.mpr hτ.2
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by linarith
  set w : ℝ := (τ * (1 - τ))⁻¹ * (√(1 - τ))⁻¹
  have hw_pow : w ^ k = τ ^ (-(k : ℝ)) * (1 - τ) ^ (-(3 : ℝ) * k / 2) := by
    have hp1 : (τ * (1 - τ))⁻¹ ^ k = τ ^ (-(k : ℝ)) * (1 - τ) ^ (-(k : ℝ)) := by
      simpa only [one_mul, inv_one, one_pow] using inv_p11 1 hτ k
    rw [show w = (τ * (1 - τ))⁻¹ * (√(1 - τ))⁻¹ from rfl, mul_pow, hp1, inv_sqrt_pow h1τ k]
    calc τ ^ (-(k : ℝ)) * (1 - τ) ^ (-(k : ℝ)) * (1 - τ) ^ (-(k : ℝ) / 2)
        = τ ^ (-(k : ℝ)) * ((1 - τ) ^ (-(k : ℝ)) * (1 - τ) ^ (-(k : ℝ) / 2)) := by ring
      _ = τ ^ (-(k : ℝ)) * (1 - τ) ^ (-(3 : ℝ) * k / 2) := by
          rw [← Real.rpow_add h1τ]; congr 2; ring
  have h42 : (4 : ℝ) ^ k * 2⁻¹ ^ (2 * k) = 1 := by
    rw [pow_mul, ← mul_pow]; norm_num
  have hc0 : (w * (4 * (2 * τ ^ 2 * (1 - τ))⁻¹ ^ 2)) ^ k =
      1 * τ ^ (-5 * (k : ℝ)) * (1 - τ) ^ (-(7 : ℝ) * k / 2) := by
    rw [mul_pow, hw_pow, mul_pow, ← pow_mul, inv_p21 2 hτ (2 * k)]
    have hexp1 : -(k : ℝ) + -2 * ((2 * k : ℕ) : ℝ) = -5 * (k : ℝ) := by push_cast; ring
    have hexp2 : -(3 : ℝ) * k / 2 + -((2 * k : ℕ) : ℝ) = -(7 : ℝ) * k / 2 := by push_cast; ring
    calc τ ^ (-(k : ℝ)) * (1 - τ) ^ (-(3 : ℝ) * k / 2) *
          (4 ^ k * (2⁻¹ ^ (2 * k) * τ ^ (-2 * ((2 * k : ℕ) : ℝ)) *
            (1 - τ) ^ (-((2 * k : ℕ) : ℝ))))
        = (4 ^ k * 2⁻¹ ^ (2 * k)) * ((τ ^ (-(k : ℝ)) * τ ^ (-2 * ((2 * k : ℕ) : ℝ))) *
            ((1 - τ) ^ (-(3 : ℝ) * k / 2) * (1 - τ) ^ (-((2 * k : ℕ) : ℝ)))) := by ring
      _ = 1 * τ ^ (-5 * (k : ℝ)) * (1 - τ) ^ (-(7 : ℝ) * k / 2) := by
          rw [h42, ← Real.rpow_add hτ0, ← Real.rpow_add h1τ, hexp1, hexp2]; ring
  have h0 := scaled_moment_le hd_ge1 hτ ((5 : ℝ) * k / 2) (-(5 : ℝ) * k / 2)
    (-(7 : ℝ) * k / 2) hc0 (hM5 P₀ hτ hd).1 (hM5 P₀ hτ hd).2 (by positivity) zero_le_one hCm5.le
    le_rfl (by linarith) (by linarith)
  have hc1 : (w * (τ ^ 3 * (1 - τ))⁻¹) ^ k =
      1 * τ ^ (-4 * (k : ℝ)) * (1 - τ) ^ (-(5 : ℝ) * k / 2) := by
    have hp := inv_p31 1 hτ k
    simp only [one_mul, inv_one, one_pow] at hp
    rw [mul_pow, hw_pow, hp]
    calc τ ^ (-(k : ℝ)) * (1 - τ) ^ (-(3 : ℝ) * k / 2) * (τ ^ (-3 * (k : ℝ)) * (1 - τ) ^ (-(k : ℝ)))
        = (τ ^ (-(k : ℝ)) * τ ^ (-3 * (k : ℝ))) *
            ((1 - τ) ^ (-(3 : ℝ) * k / 2) * (1 - τ) ^ (-(k : ℝ))) := by ring
      _ = 1 * τ ^ (-4 * (k : ℝ)) * (1 - τ) ^ (-(5 : ℝ) * k / 2) := by
          rw [← Real.rpow_add hτ0, ← Real.rpow_add h1τ, one_mul]
          congr 1; · congr 1; ring
          · congr 1; ring
  have h1 := scaled_moment_le hd_ge1 hτ ((5 : ℝ) * k / 2) (-(5 : ℝ) * k / 2)
    (-(7 : ℝ) * k / 2) hc1 (hM3 P₀ hτ hd).1 (hM3 P₀ hτ hd).2 (by positivity) zero_le_one hCm3.le
    (by linarith [show (0 : ℝ) ≤ k by positivity]) (by linarith)
    (by linarith [show (0 : ℝ) ≤ k by positivity])
  have hc2 : (w * (4 * (2 * τ * (1 - τ))⁻¹ ^ 2)) ^ k =
      1 * τ ^ (-3 * (k : ℝ)) * (1 - τ) ^ (-(7 : ℝ) * k / 2) := by
    rw [mul_pow, hw_pow, mul_pow, ← pow_mul, inv_p11 2 hτ (2 * k)]
    have hexp1 : -(k : ℝ) + -((2 * k : ℕ) : ℝ) = -3 * (k : ℝ) := by push_cast; ring
    have hexp2 : -(3 : ℝ) * k / 2 + -((2 * k : ℕ) : ℝ) = -(7 : ℝ) * k / 2 := by push_cast; ring
    calc τ ^ (-(k : ℝ)) * (1 - τ) ^ (-(3 : ℝ) * k / 2) *
          (4 ^ k * (2⁻¹ ^ (2 * k) * τ ^ (-((2 * k : ℕ) : ℝ)) *
            (1 - τ) ^ (-((2 * k : ℕ) : ℝ))))
        = (4 ^ k * 2⁻¹ ^ (2 * k)) * ((τ ^ (-(k : ℝ)) * τ ^ (-((2 * k : ℕ) : ℝ))) *
            ((1 - τ) ^ (-(3 : ℝ) * k / 2) * (1 - τ) ^ (-((2 * k : ℕ) : ℝ)))) := by ring
      _ = 1 * τ ^ (-3 * (k : ℝ)) * (1 - τ) ^ (-(7 : ℝ) * k / 2) := by
          rw [h42, ← Real.rpow_add hτ0, ← Real.rpow_add h1τ, hexp1, hexp2]; ring
  have hs23_int : Integrable (fun x ↦ (‖tildeScore P₀ τ x‖ ^ 2 * postResMom P₀ τ 3 x) ^ k)
      (tildeLaw P₀ τ) :=
    (integrable_tildeScore_mul_postResMom P₀ hτ (2 * k) k 3).congr
      (ae_of_all _ fun _ ↦ by dsimp only; rw [mul_pow, ← pow_mul])
  have hS23' : ∫ x, (‖tildeScore P₀ τ x‖ ^ 2 * postResMom P₀ τ 3 x) ^ k ∂(tildeLaw P₀ τ) ≤
      Cs23 * ((d : ℝ) ^ ((5 : ℝ) * k / 2) * τ ^ ((k : ℝ) / 2) * (1 - τ) ^ (0 : ℝ)) := by
    have hS₀ := hS23 P₀ hτ hd
    simp only [pow_one, Nat.cast_one, Nat.cast_ofNat, mul_one] at hS₀
    exact hS₀.trans_eq (by rw [show (2 + 3 : ℝ) = 5 by norm_num,
      show (3 - 2 : ℝ) * k / 2 = (k : ℝ) / 2 by ring])
  have h2 := scaled_moment_le hd_ge1 hτ ((5 : ℝ) * k / 2) (-(5 : ℝ) * k / 2)
    (-(7 : ℝ) * k / 2) hc2 hs23_int hS23' (by positivity) zero_le_one hCs23.le
    le_rfl (by linarith) (by linarith)
  have hc3 : (w * (τ ^ 2 * (1 - τ) ^ 2)⁻¹) ^ k =
      1 * τ ^ (-3 * (k : ℝ)) * (1 - τ) ^ (-(7 : ℝ) * k / 2) := by
    have hp := inv_coeff_pow 1 hτ 2 2 k
    simp only [one_mul, inv_one, one_pow, Nat.cast_ofNat] at hp
    rw [mul_pow, hw_pow, hp]
    calc τ ^ (-(k : ℝ)) * (1 - τ) ^ (-(3 : ℝ) * k / 2) *
          (τ ^ (-2 * (k : ℝ)) * (1 - τ) ^ (-2 * (k : ℝ)))
        = (τ ^ (-(k : ℝ)) * τ ^ (-2 * (k : ℝ))) *
            ((1 - τ) ^ (-(3 : ℝ) * k / 2) * (1 - τ) ^ (-2 * (k : ℝ))) := by ring
      _ = 1 * τ ^ (-3 * (k : ℝ)) * (1 - τ) ^ (-(7 : ℝ) * k / 2) := by
          rw [← Real.rpow_add hτ0, ← Real.rpow_add h1τ, one_mul]
          congr 1; · congr 1; ring
          · congr 1; ring
  have hs12_int : Integrable (fun x ↦ (‖tildeScore P₀ τ x‖ * postResMom P₀ τ 2 x) ^ k)
      (tildeLaw P₀ τ) :=
    (integrable_tildeScore_mul_postResMom P₀ hτ k k 2).congr
      (ae_of_all _ fun _ ↦ by dsimp only; simp [mul_pow])
  have hS12' : ∫ x, (‖tildeScore P₀ τ x‖ * postResMom P₀ τ 2 x) ^ k ∂(tildeLaw P₀ τ) ≤
      Cs12 * ((d : ℝ) ^ ((3 : ℝ) * k / 2) * τ ^ ((k : ℝ) / 2) * (1 - τ) ^ (0 : ℝ)) := by
    have hS₀ := hS12 P₀ hτ hd
    simp only [pow_one, Nat.cast_one, Nat.cast_ofNat, mul_one] at hS₀
    exact hS₀.trans_eq (by rw [show (1 + 2 : ℝ) = 3 by norm_num,
      show (2 - 1 : ℝ) * k / 2 = (k : ℝ) / 2 by ring])
  have h3 := scaled_moment_le hd_ge1 hτ ((5 : ℝ) * k / 2) (-(5 : ℝ) * k / 2)
    (-(7 : ℝ) * k / 2) hc3 hs12_int hS12' (by positivity) zero_le_one hCs12.le
    (by linarith [show (0 : ℝ) ≤ k by positivity]) (by linarith) (by linarith)
  have hcs4 := cs_monomial_nonneg_le hd_pos hτ hCu1 hCm2
    (continuous_u1Expr P₀ hτ).norm.aestronglyMeasurable
    (continuous_postResMom P₀ hτ 2).aestronglyMeasurable
    (fun _ ↦ norm_nonneg _) (postResMom_nonneg P₀ τ 2) (hU1 P₀ hτ hd).1 (hM2 P₀ hτ hd).1
    (hU1 P₀ hτ hd).2 (hM2 P₀ hτ hd).2
  have hc4 : (w * (√(1 - τ) / (2 * τ))) ^ k =
      2⁻¹ ^ k * τ ^ (-2 * (k : ℝ)) * (1 - τ) ^ (-(k : ℝ)) := by
    rw [mul_pow, hw_pow, sqrt_div_mul_pow hτ k]
    have hexp1 : -(k : ℝ) + -(k : ℝ) = -2 * (k : ℝ) := by ring
    have hexp2 : -(3 : ℝ) * k / 2 + (k : ℝ) / 2 = -(k : ℝ) := by ring
    calc τ ^ (-(k : ℝ)) * (1 - τ) ^ (-(3 : ℝ) * k / 2) *
          (2⁻¹ ^ k * τ ^ (-(k : ℝ)) * (1 - τ) ^ ((k : ℝ) / 2))
        = 2⁻¹ ^ k * ((τ ^ (-(k : ℝ)) * τ ^ (-(k : ℝ))) *
            ((1 - τ) ^ (-(3 : ℝ) * k / 2) * (1 - τ) ^ ((k : ℝ) / 2))) := by ring
      _ = 2⁻¹ ^ k * τ ^ (-2 * (k : ℝ)) * (1 - τ) ^ (-(k : ℝ)) := by
          rw [← Real.rpow_add hτ0, ← Real.rpow_add h1τ, hexp1, hexp2]; ring
  have h4 := scaled_moment_le hd_ge1 hτ ((5 : ℝ) * k / 2) (-(5 : ℝ) * k / 2)
    (-(7 : ℝ) * k / 2) hc4 hcs4.1 hcs4.2 (by positivity) (by positivity)
    (mul_pos (Real.sqrt_pos.mpr hCu1) (Real.sqrt_pos.mpr hCm2)).le
    (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
  have hc5 : (w * (4 * τ * (1 - τ) ^ 2)⁻¹) ^ k =
      4⁻¹ ^ k * τ ^ (-2 * (k : ℝ)) * (1 - τ) ^ (-(7 : ℝ) * k / 2) := by
    rw [mul_pow, hw_pow, inv_p12 4 hτ k]
    have hexp1 : -(k : ℝ) + -(k : ℝ) = -2 * (k : ℝ) := by ring
    have hexp2 : -(3 : ℝ) * k / 2 + -2 * (k : ℝ) = -(7 : ℝ) * k / 2 := by ring
    calc τ ^ (-(k : ℝ)) * (1 - τ) ^ (-(3 : ℝ) * k / 2) *
          (4⁻¹ ^ k * τ ^ (-(k : ℝ)) * (1 - τ) ^ (-2 * (k : ℝ)))
        = 4⁻¹ ^ k * ((τ ^ (-(k : ℝ)) * τ ^ (-(k : ℝ))) *
            ((1 - τ) ^ (-(3 : ℝ) * k / 2) * (1 - τ) ^ (-2 * (k : ℝ)))) := by ring
      _ = 4⁻¹ ^ k * τ ^ (-2 * (k : ℝ)) * (1 - τ) ^ (-(7 : ℝ) * k / 2) := by
          rw [← Real.rpow_add hτ0, ← Real.rpow_add h1τ, hexp1, hexp2]; ring
  have hs21_int : Integrable (fun x ↦ (‖tildeScore P₀ τ x‖ ^ 2 * postResMom P₀ τ 1 x) ^ k)
      (tildeLaw P₀ τ) :=
    (integrable_tildeScore_mul_postResMom P₀ hτ (2 * k) k 1).congr
      (ae_of_all _ fun _ ↦ by dsimp only; rw [mul_pow, ← pow_mul])
  have hS21' : ∫ x, (‖tildeScore P₀ τ x‖ ^ 2 * postResMom P₀ τ 1 x) ^ k ∂(tildeLaw P₀ τ) ≤
      Cs21 * ((d : ℝ) ^ ((3 : ℝ) * k / 2) * τ ^ (-(k : ℝ) / 2) * (1 - τ) ^ (0 : ℝ)) := by
    have hS₀ := hS21 P₀ hτ hd
    simp only [pow_one, Nat.cast_one, Nat.cast_ofNat, mul_one] at hS₀
    exact hS₀.trans_eq (by rw [show (2 + 1 : ℝ) = 3 by norm_num,
      show (1 - 2 : ℝ) * k / 2 = -(k : ℝ) / 2 by ring])
  have h5 := scaled_moment_le hd_ge1 hτ ((5 : ℝ) * k / 2) (-(5 : ℝ) * k / 2)
    (-(7 : ℝ) * k / 2) hc5 hs21_int hS21' (by positivity) (by positivity) hCs21.le
    (by linarith [show (0 : ℝ) ≤ k by positivity]) (by linarith) (by linarith)
  refine mono_fin_sum_pow_le (n := 6) (by omega)
    (fun i x ↦ match i with
      | 0 => (w * (4 * (2 * τ ^ 2 * (1 - τ))⁻¹ ^ 2)) * postResMom P₀ τ 5 x
      | 1 => (w * (τ ^ 3 * (1 - τ))⁻¹) * postResMom P₀ τ 3 x
      | 2 => (w * (4 * (2 * τ * (1 - τ))⁻¹ ^ 2)) * (‖tildeScore P₀ τ x‖ ^ 2 * postResMom P₀ τ 3 x)
      | 3 => (w * (τ ^ 2 * (1 - τ) ^ 2)⁻¹) * (‖tildeScore P₀ τ x‖ * postResMom P₀ τ 2 x)
      | 4 => (w * (√(1 - τ) / (2 * τ))) * (‖u1Expr P₀ τ x‖ * postResMom P₀ τ 2 x)
      | 5 => (w * (4 * τ * (1 - τ) ^ 2)⁻¹) * (‖tildeScore P₀ τ x‖ ^ 2 * postResMom P₀ τ 1 x))
    (fun i ↦ match i with
      | 0 => 1 * Cm5 | 1 => 1 * Cm3 | 2 => 1 * Cs23
      | 3 => 1 * Cs12 | 4 => 2⁻¹ ^ k * C4 | 5 => 4⁻¹ ^ k * Cs21)
    ((d : ℝ) ^ ((5 : ℝ) * k / 2) * τ ^ (-(5 : ℝ) * k / 2) * (1 - τ) ^ (-(7 : ℝ) * k / 2))
    (((continuous_h2Expr_snd P₀ hτ).norm.const_mul _).aestronglyMeasurable)
    (fun _ ↦ by positivity)
    (fun i ↦ by fin_cases i <;> [exact h0; exact h1; exact h2; exact h3; exact h4; exact h5])
    (fun i x ↦ by
      have hp1 := postResMom_nonneg P₀ τ 1 x; have hp2 := postResMom_nonneg P₀ τ 2 x
      have hp3 := postResMom_nonneg P₀ τ 3 x; have hp5 := postResMom_nonneg P₀ τ 5 x
      fin_cases i <;> dsimp <;> positivity)
    (fun x ↦ (mul_le_mul_of_nonneg_left (norm_h2Expr_le_terms P₀ hτ x) (by positivity)).trans_eq
      (by simp [Fin.sum_univ_six, w, mul_assoc]; ring)) |>.imp id
    (fun h ↦ h.trans_eq (by
      simp [Fin.sum_univ_six, C4, mul_assoc]))

private lemma norm_u2Expr_le_terms {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) (x : EuclideanSpace ℝ (Fin d)) :
    ‖u2Expr P₀ τ x‖ ≤
      (2 * τ * (1 - τ))⁻¹ * ‖u1Expr P₀ τ x‖ +
      (τ ^ 2 * (1 - τ) ^ 2)⁻¹ * (1 - τ) ^ (-(3 : ℝ) / 2) * ‖tildeScore P₀ τ x‖ +
      (τ * (1 - τ))⁻¹ * ‖h2Expr P₀ τ x‖ +
      2 * (τ * (1 - τ))⁻¹ * (|g1Expr P₀ τ x| * ‖h1Expr P₀ τ x‖) +
      (1 - τ) ^ (-(3 : ℝ) / 2) * (|g2Expr P₀ τ x| * ‖tildeScore P₀ τ x‖) +
      2 * (1 - τ) ^ (-(3 : ℝ) / 2) * (|g1Expr P₀ τ x| ^ 2 * ‖tildeScore P₀ τ x‖) +
      2 * (τ ^ 2 * (1 - τ) ^ 2)⁻¹ * ‖h1Expr P₀ τ x‖ +
      2 * τ⁻¹ * (1 - τ) ^ (-(5 : ℝ) / 2) * (|g1Expr P₀ τ x| * ‖tildeScore P₀ τ x‖) +
      2 * (τ ^ 2)⁻¹ * (1 - τ) ^ (-(7 : ℝ) / 2) * ‖tildeScore P₀ τ x‖ := by
  have hτ0 : 0 < τ := hτ.1; have h1τ : 0 < 1 - τ := sub_pos.mpr hτ.2
  have hs1τ : 0 < √(1 - τ) := Real.sqrt_pos.mpr h1τ
  have h2τ1 : |2 * τ - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hq : |3 * τ ^ 2 - 3 * τ + 1| ≤ 1 :=
    abs_le.mpr ⟨by nlinarith [sq_nonneg (τ - 1 / 2), hτ.1, hτ.2], by nlinarith [hτ.1, hτ.2]⟩
  have hrp1 : (τ * (1 - τ))⁻¹ * (τ / √(1 - τ)) = (1 - τ) ^ (-(3 : ℝ) / 2) := by
    rw [mul_inv, div_eq_mul_inv, show τ⁻¹ * (1 - τ)⁻¹ * (τ * (√(1 - τ))⁻¹) =
        (τ⁻¹ * τ) * ((1 - τ)⁻¹ * (√(1 - τ))⁻¹) by ring,
      inv_mul_cancel₀ hτ0.ne', one_mul, Real.sqrt_eq_rpow, ← Real.rpow_neg_one,
      ← Real.rpow_neg h1τ.le, ← Real.rpow_add h1τ]
    norm_num
  have hrp2 : (τ ^ 2 * (1 - τ) ^ 2)⁻¹ * (τ / √(1 - τ)) = τ⁻¹ * (1 - τ) ^ (-(5 : ℝ) / 2) := by
    rw [mul_inv, div_eq_mul_inv, show (τ ^ 2)⁻¹ * ((1 - τ) ^ 2)⁻¹ * (τ * (√(1 - τ))⁻¹) =
        ((τ ^ 2)⁻¹ * τ) * (((1 - τ) ^ 2)⁻¹ * (√(1 - τ))⁻¹) by ring,
      show (τ ^ 2)⁻¹ * τ = τ⁻¹ by field_simp [hτ0.ne'],
      ← inv_pow, inv_pow_eq_rpow_neg h1τ, Real.sqrt_eq_rpow, ← Real.rpow_neg h1τ.le,
      ← Real.rpow_add h1τ]
    norm_num
  have hrp3 : (τ ^ 3 * (1 - τ) ^ 3)⁻¹ * (τ / √(1 - τ)) =
      (τ ^ 2)⁻¹ * (1 - τ) ^ (-(7 : ℝ) / 2) := by
    rw [mul_inv, div_eq_mul_inv, show (τ ^ 3)⁻¹ * ((1 - τ) ^ 3)⁻¹ * (τ * (√(1 - τ))⁻¹) =
        ((τ ^ 3)⁻¹ * τ) * (((1 - τ) ^ 3)⁻¹ * (√(1 - τ))⁻¹) by ring,
      show (τ ^ 3)⁻¹ * τ = (τ ^ 2)⁻¹ by field_simp [hτ0.ne'],
      ← inv_pow (1 - τ) 3, inv_pow_eq_rpow_neg h1τ 3, Real.sqrt_eq_rpow, ← Real.rpow_neg h1τ.le,
      ← Real.rpow_add h1τ]
    norm_num
  have hu0 : ‖u0Expr P₀ τ x‖ = (1 - τ) ^ (-(3 : ℝ) / 2) * ‖tildeScore P₀ τ x‖ := by
    rw [u0Expr_def, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg h1τ.le _)]
  have hh0 : ‖h0Expr P₀ τ x‖ = (τ / √(1 - τ)) * ‖tildeScore P₀ τ x‖ := by
    rw [h0Expr_eq P₀ hτ x, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos hτ0 hs1τ)]
  set U1 := ‖u1Expr P₀ τ x‖; set H0 := ‖h0Expr P₀ τ x‖; set H1 := ‖h1Expr P₀ τ x‖
  set H2 := ‖h2Expr P₀ τ x‖; set G1 := g1Expr P₀ τ x; set G2 := g2Expr P₀ τ x
  set S := ‖tildeScore P₀ τ x‖
  have hp1 : ‖((2 * τ - 1) / (τ ^ 2 * (1 - τ) ^ 2)) • u0Expr P₀ τ x‖ ≤
      (τ ^ 2 * (1 - τ) ^ 2)⁻¹ * (1 - τ) ^ (-(3 : ℝ) / 2) * S := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < τ ^ 2 * (1 - τ) ^ 2),
      div_eq_mul_inv, hu0]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2τ1 (by positivity))
      (by positivity)).trans_eq (by ring)
  have hp2 : (τ * (1 - τ))⁻¹ * ‖h2Expr P₀ τ x - (2 * G1) • h1Expr P₀ τ x -
        G2 • h0Expr P₀ τ x + (2 * G1 ^ 2) • h0Expr P₀ τ x‖ ≤
      (τ * (1 - τ))⁻¹ * H2 + 2 * (τ * (1 - τ))⁻¹ * (|G1| * H1) +
      (1 - τ) ^ (-(3 : ℝ) / 2) * (|G2| * S) +
      2 * (1 - τ) ^ (-(3 : ℝ) / 2) * (|G1| ^ 2 * S) := by
    have htri : ‖h2Expr P₀ τ x - (2 * G1) • h1Expr P₀ τ x - G2 • h0Expr P₀ τ x +
          (2 * G1 ^ 2) • h0Expr P₀ τ x‖ ≤
        H2 + 2 * (|G1| * H1) + |G2| * H0 + 2 * (|G1| ^ 2 * H0) := by
      have h1 : ‖h2Expr P₀ τ x - (2 * G1) • h1Expr P₀ τ x - G2 • h0Expr P₀ τ x‖ ≤
          H2 + ‖(2 * G1) • h1Expr P₀ τ x‖ + ‖G2 • h0Expr P₀ τ x‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      have h2 := (norm_add_le _ ((2 * G1 ^ 2) • h0Expr P₀ τ x)).trans (add_le_add h1 le_rfl)
      rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_pow] at h2
      linarith
    have hmul := mul_le_mul_of_nonneg_left htri (by positivity : 0 ≤ (τ * (1 - τ))⁻¹)
    refine hmul.trans_eq ?_; rw [hh0]
    calc (τ * (1 - τ))⁻¹ * (H2 + 2 * (|G1| * H1) + |G2| * ((τ / √(1 - τ)) * S) +
          2 * (|G1| ^ 2 * ((τ / √(1 - τ)) * S)))
        = (τ * (1 - τ))⁻¹ * H2 + 2 * (τ * (1 - τ))⁻¹ * (|G1| * H1) +
            ((τ * (1 - τ))⁻¹ * (τ / √(1 - τ))) * (|G2| * S) +
            2 * ((τ * (1 - τ))⁻¹ * (τ / √(1 - τ))) * (|G1| ^ 2 * S) := by ring
      _ = _ := by rw [hrp1]
  have hp3 : ‖(2 * (2 * τ - 1) / (τ ^ 2 * (1 - τ) ^ 2)) •
        (h1Expr P₀ τ x - G1 • h0Expr P₀ τ x)‖ ≤
      2 * (τ ^ 2 * (1 - τ) ^ 2)⁻¹ * H1 + 2 * τ⁻¹ * (1 - τ) ^ (-(5 : ℝ) / 2) * (|G1| * S) := by
    have h1 : ‖h1Expr P₀ τ x - G1 • h0Expr P₀ τ x‖ ≤ H1 + |G1| * H0 := by
      simpa only [norm_smul, Real.norm_eq_abs] using
        norm_sub_le (h1Expr P₀ τ x) (G1 • h0Expr P₀ τ x)
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos zero_lt_two,
      abs_of_pos (by positivity : 0 < τ ^ 2 * (1 - τ) ^ 2), div_eq_mul_inv]
    calc 2 * |2 * τ - 1| * (τ ^ 2 * (1 - τ) ^ 2)⁻¹ * ‖h1Expr P₀ τ x - G1 • h0Expr P₀ τ x‖
        ≤ 2 * 1 * (τ ^ 2 * (1 - τ) ^ 2)⁻¹ * (H1 + |G1| * H0) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2τ1 zero_le_two)
            (by positivity)) h1 (norm_nonneg _) (by positivity)
      _ = 2 * (τ ^ 2 * (1 - τ) ^ 2)⁻¹ * H1 +
            2 * ((τ ^ 2 * (1 - τ) ^ 2)⁻¹ * (τ / √(1 - τ))) * (|G1| * S) := by rw [hh0]; ring
      _ = _ := by rw [hrp2]; ring
  have hp4 : ‖(2 * (3 * τ ^ 2 - 3 * τ + 1) / (τ ^ 3 * (1 - τ) ^ 3)) • h0Expr P₀ τ x‖ ≤
      2 * (τ ^ 2)⁻¹ * (1 - τ) ^ (-(7 : ℝ) / 2) * S := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos zero_lt_two,
      abs_of_pos (by positivity : 0 < τ ^ 3 * (1 - τ) ^ 3), div_eq_mul_inv]
    change 2 * |3 * τ ^ 2 - 3 * τ + 1| * (τ ^ 3 * (1 - τ) ^ 3)⁻¹ * H0 ≤ _
    rw [hh0]
    calc 2 * |3 * τ ^ 2 - 3 * τ + 1| * (τ ^ 3 * (1 - τ) ^ 3)⁻¹ * ((τ / √(1 - τ)) * S)
        ≤ 2 * 1 * (τ ^ 3 * (1 - τ) ^ 3)⁻¹ * ((τ / √(1 - τ)) * S) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hq zero_le_two) (by positivity)) (by positivity)
      _ = 2 * ((τ ^ 3 * (1 - τ) ^ 3)⁻¹ * (τ / √(1 - τ))) * S := by ring
      _ = _ := by rw [hrp3]; ring
  rw [u2Expr_def]
  have htri : ‖(2 * τ * (1 - τ))⁻¹ • u1Expr P₀ τ x +
        ((2 * τ - 1) / (τ ^ 2 * (1 - τ) ^ 2)) • u0Expr P₀ τ x -
        (τ * (1 - τ))⁻¹ • (h2Expr P₀ τ x - (2 * G1) • h1Expr P₀ τ x -
          G2 • h0Expr P₀ τ x + (2 * G1 ^ 2) • h0Expr P₀ τ x) -
        (2 * (2 * τ - 1) / (τ ^ 2 * (1 - τ) ^ 2)) • (h1Expr P₀ τ x - G1 • h0Expr P₀ τ x) -
        (2 * (3 * τ ^ 2 - 3 * τ + 1) / (τ ^ 3 * (1 - τ) ^ 3)) • h0Expr P₀ τ x‖ ≤
      ‖(2 * τ * (1 - τ))⁻¹ • u1Expr P₀ τ x‖ +
        ‖((2 * τ - 1) / (τ ^ 2 * (1 - τ) ^ 2)) • u0Expr P₀ τ x‖ +
        ‖(τ * (1 - τ))⁻¹ • (h2Expr P₀ τ x - (2 * G1) • h1Expr P₀ τ x -
          G2 • h0Expr P₀ τ x + (2 * G1 ^ 2) • h0Expr P₀ τ x)‖ +
        ‖(2 * (2 * τ - 1) / (τ ^ 2 * (1 - τ) ^ 2)) • (h1Expr P₀ τ x - G1 • h0Expr P₀ τ x)‖ +
        ‖(2 * (3 * τ ^ 2 - 3 * τ + 1) / (τ ^ 3 * (1 - τ) ^ 3)) • h0Expr P₀ τ x‖ :=
    (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)) le_rfl)
  have h00 : ‖(2 * τ * (1 - τ))⁻¹ • u1Expr P₀ τ x‖ = (2 * τ * (1 - τ))⁻¹ * U1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have h02 : ‖(τ * (1 - τ))⁻¹ • (h2Expr P₀ τ x - (2 * G1) • h1Expr P₀ τ x -
        G2 • h0Expr P₀ τ x + (2 * G1 ^ 2) • h0Expr P₀ τ x)‖ =
      (τ * (1 - τ))⁻¹ * ‖h2Expr P₀ τ x - (2 * G1) • h1Expr P₀ τ x -
        G2 • h0Expr P₀ τ x + (2 * G1 ^ 2) • h0Expr P₀ τ x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  rw [h00, h02] at htri
  linarith

private lemma moment_u2Expr_le_pos {k : ℕ} (hk : 1 ≤ k) :
    ∃ C > 0, ∀ {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
      {τ : ℝ}, τ ∈ Set.Ioo 0 1 → 1 ≤ d →
      Integrable (fun x ↦ ‖u2Expr P₀ τ x‖ ^ k) (tildeLaw P₀ τ) ∧
        ∫ x, ‖u2Expr P₀ τ x‖ ^ k ∂(tildeLaw P₀ τ) ≤
          C * ((d : ℝ) ^ ((5 : ℝ) * k / 2) * τ ^ (-(5 : ℝ) * k / 2) *
            (1 - τ) ^ (-(7 : ℝ) * k / 2)) := by
  obtain ⟨Cu1, hCu1, hU1⟩ := moment_u1Expr_le_pos (k := k) hk
  obtain ⟨Cs, hCs, hS⟩ := moment_tildeScore_monomial (k := k) hk
  obtain ⟨Ch2, hCh2, hH2⟩ := moment_inv_mul_h2Expr_le (k := k) hk
  obtain ⟨Cg12, hCg12, hG12⟩ := moment_g1Expr_le (k := 2 * k) (by omega)
  obtain ⟨Ch12, hCh12, hH12⟩ := moment_h1Expr_le (k := 2 * k) (by omega)
  obtain ⟨Cg22, hCg22, hG22⟩ := moment_g2Expr_le (k := 2 * k) (by omega)
  obtain ⟨Cs2, hCs2, hS2⟩ := moment_tildeScore_monomial (k := 2 * k) (by omega)
  obtain ⟨Cg14, hCg14, hG14⟩ := moment_g1Expr_le (k := 4 * k) (by omega)
  obtain ⟨Ch1, hCh1, hH1⟩ := moment_h1Expr_le (k := k) hk
  set C3 := √Cg12 * √Ch12
  set C4 := √Cg22 * √Cs2
  set C5 := √Cg14 * √Cs2
  set C7 := √Cg12 * √Cs2
  refine ⟨9 ^ k * (2⁻¹ ^ k * Cu1 + Cs + Ch2 + 2 ^ k * C3 + C4 + 2 ^ k * C5 +
      2 ^ k * Ch1 + 2 ^ k * C7 + 2 ^ k * Cs), by positivity, fun {d} P₀ _ {τ} hτ hd ↦ ?_⟩
  have hτ0 : 0 < τ := hτ.1; have h1τ : 0 < 1 - τ := sub_pos.mpr hτ.2
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by linarith
  have h0 := scaled_moment_le hd_ge1 hτ ((5 : ℝ) * k / 2) (-(5 : ℝ) * k / 2) (-(7 : ℝ) * k / 2)
    (inv_p11 2 hτ k) (hU1 P₀ hτ hd).1 (hU1 P₀ hτ hd).2 (by positivity) (by positivity) hCu1.le
    (by linarith [show (0 : ℝ) ≤ k by positivity]) (by linarith) (by linarith)
  have hc1 : ((τ ^ 2 * (1 - τ) ^ 2)⁻¹ * (1 - τ) ^ (-(3 : ℝ) / 2)) ^ k =
      1 * τ ^ (-2 * (k : ℝ)) * (1 - τ) ^ (-(7 : ℝ) * k / 2) := by
    have hp := inv_coeff_pow 1 hτ 2 2 k
    simp only [one_mul, inv_one, one_pow, Nat.cast_ofNat] at hp
    rw [mul_pow, hp, ← Real.rpow_natCast ((1 - τ) ^ (-(3 : ℝ) / 2)), ← Real.rpow_mul h1τ.le]
    calc τ ^ (-2 * (k : ℝ)) * (1 - τ) ^ (-2 * (k : ℝ)) * (1 - τ) ^ (-(3 : ℝ) / 2 * k)
        = 1 * τ ^ (-2 * (k : ℝ)) * ((1 - τ) ^ (-2 * (k : ℝ)) * (1 - τ) ^ (-(3 : ℝ) / 2 * k)) := by
          ring
      _ = 1 * τ ^ (-2 * (k : ℝ)) * (1 - τ) ^ (-(7 : ℝ) * k / 2) := by
          rw [← Real.rpow_add h1τ]; congr 2; ring
  have h1 := scaled_moment_le hd_ge1 hτ ((5 : ℝ) * k / 2) (-(5 : ℝ) * k / 2) (-(7 : ℝ) * k / 2)
    hc1 (hS P₀ hτ hd).1 (hS P₀ hτ hd).2 (by positivity) zero_le_one hCs.le
    (by linarith [show (0 : ℝ) ≤ k by positivity]) (by linarith) (by linarith)
  have h2 := scaled_moment_le hd_ge1 hτ ((5 : ℝ) * k / 2) (-(5 : ℝ) * k / 2) (-(7 : ℝ) * k / 2)
    (show (1 : ℝ) ^ k = 1 * τ ^ (0 : ℝ) * (1 - τ) ^ (0 : ℝ) by simp)
    (hH2 P₀ hτ hd).1 (hH2 P₀ hτ hd).2 zero_le_one zero_le_one hCh2.le
    le_rfl (by linarith) (by linarith)
  have hcs3 := cs_monomial_nonneg_le hd_pos hτ hCg12 hCh12
    (continuous_g1Expr_snd P₀ hτ).abs.aestronglyMeasurable
    (continuous_h1Expr_snd P₀ hτ).norm.aestronglyMeasurable
    (fun _ ↦ abs_nonneg _) (fun _ ↦ norm_nonneg _) (hG12 P₀ hτ hd).1 (hH12 P₀ hτ hd).1
    (hG12 P₀ hτ hd).2 (hH12 P₀ hτ hd).2
  have hc3 : (2 * (τ * (1 - τ))⁻¹) ^ k = 2 ^ k * τ ^ (-(k : ℝ)) * (1 - τ) ^ (-(k : ℝ)) := by
    have hp := inv_p11 1 hτ k; simp only [one_mul, inv_one, one_pow] at hp
    rw [mul_pow, hp]; ring
  have h3 := scaled_moment_le hd_ge1 hτ ((5 : ℝ) * k / 2) (-(5 : ℝ) * k / 2) (-(7 : ℝ) * k / 2)
    hc3 hcs3.1 hcs3.2 (by positivity) (by positivity)
    (mul_pos (Real.sqrt_pos.mpr hCg12) (Real.sqrt_pos.mpr hCh12)).le
    (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
  have hcs4 := cs_monomial_nonneg_le hd_pos hτ hCg22 hCs2
    (continuous_g2Expr_snd P₀ hτ).abs.aestronglyMeasurable
    (contDiff_tildeScore P₀ hτ).continuous.norm.aestronglyMeasurable
    (fun _ ↦ abs_nonneg _) (fun _ ↦ norm_nonneg _) (hG22 P₀ hτ hd).1 (hS2 P₀ hτ hd).1
    (hG22 P₀ hτ hd).2 (hS2 P₀ hτ hd).2
  have hc4 : ((1 - τ) ^ (-(3 : ℝ) / 2)) ^ k =
      1 * τ ^ (0 : ℝ) * (1 - τ) ^ (-(3 : ℝ) * k / 2) := by
    rw [Real.rpow_zero, mul_one, one_mul, ← Real.rpow_natCast ((1 - τ) ^ (-(3 : ℝ) / 2)),
      ← Real.rpow_mul h1τ.le]
    congr 1; ring
  have h4 := scaled_moment_le hd_ge1 hτ ((5 : ℝ) * k / 2) (-(5 : ℝ) * k / 2) (-(7 : ℝ) * k / 2)
    hc4 hcs4.1 hcs4.2 (Real.rpow_nonneg h1τ.le _) zero_le_one
    (mul_pos (Real.sqrt_pos.mpr hCg22) (Real.sqrt_pos.mpr hCs2)).le
    (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
  have hg12_int : Integrable (fun x ↦ (|g1Expr P₀ τ x| ^ 2) ^ (2 * k)) (tildeLaw P₀ τ) :=
    (hG14 P₀ hτ hd).1.congr (ae_of_all _ fun _ ↦ by dsimp only; rw [← pow_mul, mul_comm 2 (2 * k),
      show 2 * k * 2 = 4 * k by ring])
  have hG14' : ∫ x, (|g1Expr P₀ τ x| ^ 2) ^ (2 * k) ∂(tildeLaw P₀ τ) ≤
      Cg14 * ((d : ℝ) ^ ((4 * k : ℕ) : ℝ) * τ ^ (-((4 * k : ℕ) : ℝ)) *
        (1 - τ) ^ (-((4 * k : ℕ) : ℝ))) := by
    have h := (hG14 P₀ hτ hd).2
    rw [show (fun x ↦ |g1Expr P₀ τ x| ^ (4 * k)) = fun x ↦ (|g1Expr P₀ τ x| ^ 2) ^ (2 * k) from
      funext fun x ↦ by rw [← pow_mul, show 2 * (2 * k) = 4 * k by ring]] at h
    exact h
  have hcs5 := cs_monomial_nonneg_le hd_pos hτ hCg14 hCs2
    ((continuous_g1Expr_snd P₀ hτ).abs.pow 2).aestronglyMeasurable
    (contDiff_tildeScore P₀ hτ).continuous.norm.aestronglyMeasurable
    (fun _ ↦ sq_nonneg _) (fun _ ↦ norm_nonneg _) hg12_int (hS2 P₀ hτ hd).1
    hG14' (hS2 P₀ hτ hd).2
  have hc5 : (2 * (1 - τ) ^ (-(3 : ℝ) / 2)) ^ k =
      2 ^ k * τ ^ (0 : ℝ) * (1 - τ) ^ (-(3 : ℝ) * k / 2) := by
    rw [mul_pow, Real.rpow_zero, mul_one, ← Real.rpow_natCast ((1 - τ) ^ (-(3 : ℝ) / 2)),
      ← Real.rpow_mul h1τ.le]
    congr 2; ring
  have h5 := scaled_moment_le hd_ge1 hτ ((5 : ℝ) * k / 2) (-(5 : ℝ) * k / 2) (-(7 : ℝ) * k / 2)
    hc5 hcs5.1 hcs5.2 (by positivity) (by positivity)
    (mul_pos (Real.sqrt_pos.mpr hCg14) (Real.sqrt_pos.mpr hCs2)).le
    (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
  have hc6 : (2 * (τ ^ 2 * (1 - τ) ^ 2)⁻¹) ^ k =
      2 ^ k * τ ^ (-2 * (k : ℝ)) * (1 - τ) ^ (-2 * (k : ℝ)) := by
    have hp := inv_coeff_pow 1 hτ 2 2 k
    simp only [one_mul, inv_one, one_pow, Nat.cast_ofNat] at hp
    rw [mul_pow, hp]; ring
  have h6 := scaled_moment_le hd_ge1 hτ ((5 : ℝ) * k / 2) (-(5 : ℝ) * k / 2) (-(7 : ℝ) * k / 2)
    hc6 (hH1 P₀ hτ hd).1 (hH1 P₀ hτ hd).2 (by positivity) (by positivity) hCh1.le
    (by linarith [show (0 : ℝ) ≤ k by positivity]) (by linarith) (by linarith)
  have hcs7 := cs_monomial_nonneg_le hd_pos hτ hCg12 hCs2
    (continuous_g1Expr_snd P₀ hτ).abs.aestronglyMeasurable
    (contDiff_tildeScore P₀ hτ).continuous.norm.aestronglyMeasurable
    (fun _ ↦ abs_nonneg _) (fun _ ↦ norm_nonneg _) (hG12 P₀ hτ hd).1 (hS2 P₀ hτ hd).1
    (hG12 P₀ hτ hd).2 (hS2 P₀ hτ hd).2
  have hc7 : (2 * τ⁻¹ * (1 - τ) ^ (-(5 : ℝ) / 2)) ^ k =
      2 ^ k * τ ^ (-(k : ℝ)) * (1 - τ) ^ (-(5 : ℝ) * k / 2) := by
    rw [mul_pow, mul_pow, inv_pow_eq_rpow_neg hτ0,
      ← Real.rpow_natCast ((1 - τ) ^ (-(5 : ℝ) / 2)), ← Real.rpow_mul h1τ.le]
    congr 2; ring
  have h7 := scaled_moment_le hd_ge1 hτ ((5 : ℝ) * k / 2) (-(5 : ℝ) * k / 2) (-(7 : ℝ) * k / 2)
    hc7 hcs7.1 hcs7.2 (by positivity) (by positivity)
    (mul_pos (Real.sqrt_pos.mpr hCg12) (Real.sqrt_pos.mpr hCs2)).le
    (by push_cast; linarith [show (0 : ℝ) ≤ k by positivity])
    (by push_cast; linarith) (by push_cast; linarith)
  have hc8 : (2 * (τ ^ 2)⁻¹ * (1 - τ) ^ (-(7 : ℝ) / 2)) ^ k =
      2 ^ k * τ ^ (-2 * (k : ℝ)) * (1 - τ) ^ (-(7 : ℝ) * k / 2) := by
    rw [mul_pow, mul_pow, ← inv_pow, ← pow_mul, inv_pow_eq_rpow_neg hτ0,
      ← Real.rpow_natCast ((1 - τ) ^ (-(7 : ℝ) / 2)), ← Real.rpow_mul h1τ.le,
      show -((2 * k : ℕ) : ℝ) = -2 * (k : ℝ) by push_cast; ring,
      show -(7 : ℝ) / 2 * (k : ℝ) = -(7 : ℝ) * k / 2 by ring]
  have h8 := scaled_moment_le hd_ge1 hτ ((5 : ℝ) * k / 2) (-(5 : ℝ) * k / 2) (-(7 : ℝ) * k / 2)
    hc8 (hS P₀ hτ hd).1 (hS P₀ hτ hd).2 (by positivity) (by positivity) hCs.le
    (by linarith [show (0 : ℝ) ≤ k by positivity]) (by linarith) (by linarith)
  refine mono_fin_sum_pow_le (n := 9) (by omega)
    (fun i x ↦ match i with
      | 0 => (2 * τ * (1 - τ))⁻¹ * ‖u1Expr P₀ τ x‖
      | 1 => (τ ^ 2 * (1 - τ) ^ 2)⁻¹ * (1 - τ) ^ (-(3 : ℝ) / 2) * ‖tildeScore P₀ τ x‖
      | 2 => 1 * ((τ * (1 - τ))⁻¹ * ‖h2Expr P₀ τ x‖)
      | 3 => 2 * (τ * (1 - τ))⁻¹ * (|g1Expr P₀ τ x| * ‖h1Expr P₀ τ x‖)
      | 4 => (1 - τ) ^ (-(3 : ℝ) / 2) * (|g2Expr P₀ τ x| * ‖tildeScore P₀ τ x‖)
      | 5 => (2 * (1 - τ) ^ (-(3 : ℝ) / 2)) * (|g1Expr P₀ τ x| ^ 2 * ‖tildeScore P₀ τ x‖)
      | 6 => 2 * (τ ^ 2 * (1 - τ) ^ 2)⁻¹ * ‖h1Expr P₀ τ x‖
      | 7 => (2 * τ⁻¹ * (1 - τ) ^ (-(5 : ℝ) / 2)) * (|g1Expr P₀ τ x| * ‖tildeScore P₀ τ x‖)
      | 8 => (2 * (τ ^ 2)⁻¹ * (1 - τ) ^ (-(7 : ℝ) / 2)) * ‖tildeScore P₀ τ x‖)
    (fun i ↦ match i with
      | 0 => 2⁻¹ ^ k * Cu1 | 1 => 1 * Cs | 2 => 1 * Ch2 | 3 => 2 ^ k * C3 | 4 => 1 * C4
      | 5 => 2 ^ k * C5 | 6 => 2 ^ k * Ch1 | 7 => 2 ^ k * C7 | 8 => 2 ^ k * Cs)
    ((d : ℝ) ^ ((5 : ℝ) * k / 2) * τ ^ (-(5 : ℝ) * k / 2) * (1 - τ) ^ (-(7 : ℝ) * k / 2))
    (continuous_u2Expr P₀ hτ).norm.aestronglyMeasurable
    (fun _ ↦ norm_nonneg _)
    (fun i ↦ by fin_cases i <;> [exact h0; exact h1; exact h2; exact h3; exact h4; exact h5;
      exact h6; exact h7; exact h8])
    (fun i x ↦ by fin_cases i <;> dsimp <;> positivity)
    (fun x ↦ (norm_u2Expr_le_terms P₀ hτ x).trans_eq (by
      simp [Fin.sum_univ_succ, Fin.succ_zero_eq_one, mul_assoc]; ring)) |>.imp id
    (fun h ↦ h.trans_eq (by
      refine congr_arg (· * _) ?_
      simp [Fin.sum_univ_succ, C3, C4, C5, C7]; ring))

/-- `L^k` moment bound for `u₂` (`eq:u2-l2norm-ub-lemma`). -/
theorem moment_u2Flow_le {k : ℕ} (hk : 1 ≤ k) :
    ∃ C > 0, ∀ (d : ℕ) (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
      {τ : ℝ}, τ ∈ Set.Ioo 0 1 →
      ∫ x, ‖u2Expr P₀ τ x‖ ^ k ∂(tildeLaw P₀ τ) ≤
        C * (1 - τ) ^ (-(k : ℝ)) * ((d : ℝ) / (τ * (1 - τ))) ^ ((5 : ℝ) * k / 2) := by
  obtain ⟨C, hC, hpos⟩ := moment_u2Expr_le_pos hk
  refine ⟨C, hC, fun d P₀ _ {τ} hτ ↦ ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hzero : ∀ x : EuclideanSpace ℝ (Fin 0), u2Expr P₀ τ x = 0 :=
      fun x ↦ Subsingleton.elim _ 0
    simp_rw [hzero, norm_zero, zero_pow (by omega : k ≠ 0), integral_zero]
    have h1τ : 0 < 1 - τ := sub_pos.mpr hτ.2
    exact mul_nonneg (mul_nonneg hC.le (Real.rpow_nonneg h1τ.le _))
      (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg 0) (mul_pos hτ.1 h1τ).le) _)
  · have h1τ : 0 < 1 - τ := sub_pos.mpr hτ.2
    have hexp : -(k : ℝ) + -((5 : ℝ) * k / 2) = -(7 : ℝ) * k / 2 := by ring
    have hexp_τ : -(5 : ℝ) * k / 2 = -((5 : ℝ) * k / 2) := by ring
    refine (hpos P₀ hτ hd).2.trans_eq ?_
    rw [div_mul_rpow_eq (Nat.cast_nonneg d) hτ]
    calc C * ((d : ℝ) ^ ((5 : ℝ) * k / 2) * τ ^ (-(5 : ℝ) * k / 2) *
          (1 - τ) ^ (-(7 : ℝ) * k / 2))
        = C * (d : ℝ) ^ ((5 : ℝ) * k / 2) * τ ^ (-((5 : ℝ) * k / 2)) *
          ((1 - τ) ^ (-(k : ℝ)) * (1 - τ) ^ (-((5 : ℝ) * k / 2))) := by
          rw [← Real.rpow_add h1τ, hexp, hexp_τ]; ring
      _ = C * (1 - τ) ^ (-(k : ℝ)) * ((d : ℝ) ^ ((5 : ℝ) * k / 2) *
          τ ^ (-((5 : ℝ) * k / 2)) * (1 - τ) ^ (-((5 : ℝ) * k / 2))) := by ring

/-- Integrability of `‖u2Expr P₀ τ x‖ ^ k` with respect to `tildeLaw P₀ τ` for `1 ≤ k`. -/
theorem integrable_u2Expr_pow {k : ℕ} (hk : 1 ≤ k) (d : ℕ)
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) :
    Integrable (fun x ↦ ‖u2Expr P₀ τ x‖ ^ k) (tildeLaw P₀ τ) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hzero : ∀ x : EuclideanSpace ℝ (Fin 0), ‖u2Expr P₀ τ x‖ ^ k = 0 := fun x ↦ by
      rw [Subsingleton.elim (u2Expr P₀ τ x) 0, norm_zero, zero_pow (by omega)]
    simp_rw [hzero]; exact integrable_zero _ _ _
  · obtain ⟨_, _, hpos⟩ := moment_u2Expr_le_pos hk
    exact (hpos P₀ hτ hd).1

end MomentU2Bounds

end

end Papers.arxiv_2410_23285
