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

public import Papers.arxiv_2410_23285.ScoreFlowExpr

import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Score Flow Time Derivatives Along the Probability Flow ODE

Formalizes continuity and first/second time differentiation of `u0Expr`, `h0Expr`, `g1Expr`,
`h1Expr`, `u1Expr`, `g2Expr`, `h2Expr`, and `u2Expr` along `probFlow` in `arXiv:2410.23285v3`.

## Main declarations

* `continuousOn_h0Flow`, `continuousOn_g1Flow`, `continuousOn_h1Flow`, `continuousOn_u1Flow`,
  `continuousOn_g2Flow`, `continuousOn_h2Flow`, `continuousOn_u2Flow`
* `hasDerivAt_h0Flow`, `hasDerivAt_u0Flow`, `hasDerivAt_g1Flow`, `hasDerivAt_h1Flow`,
  `hasDerivAt_u1Flow`
-/

public section

namespace Papers.arxiv_2410_23285

noncomputable section

open scoped ContDiff ENNReal NNReal RealInnerProductSpace Topology
open scoped Papers.arxiv_2410_23285
open MeasureTheory ProbabilityTheory Real

/-! ### 3. Flow continuity and derivative identities for `u₀` and `u₁` -/

section FlowDerivatives

/-- Polynomial envelope for scalar multiplication `g • y`. -/
theorem norm_smul_le_poly {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {y : E}
    {g C : ℝ} (hC : 0 ≤ C) {m : ℕ} (hg : |g| ≤ C * (1 + ‖y‖ ^ m)) :
    ‖g • y‖ ≤ 4 * C * (1 + ‖y‖ ^ (m + 1)) := by
  rw [norm_smul, Real.norm_eq_abs]
  have hy1 : ‖y‖ ≤ 1 * (1 + ‖y‖ ^ 1) := by rw [pow_one, one_mul]; linarith [norm_nonneg y]
  exact (mul_le_mul hg hy1 (norm_nonneg y) (by positivity)).trans
    ((poly_prod_le (norm_nonneg y) hC zero_le_one (a := m) (b := 1) (m := m + 1)
      (by omega) (by omega) le_rfl).trans_eq (by ring))

/-- Continuity of `x₀ ↦ f1Expr r x u x₀`. -/
theorem continuous_f1Expr_x₀ {d : ℕ} (r : ℝ) (x u : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun x₀ ↦ f1Expr r x u x₀) := by simp only [f1Expr_def]; fun_prop

/-- Continuity of `x₀ ↦ f2Expr r x u0 u1 x₀`. -/
theorem continuous_f2Expr_x₀ {d : ℕ} (r : ℝ) (x u0 u1 : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun x₀ ↦ f2Expr r x u0 u1 x₀) := by simp only [f2Expr_def]; fun_prop

private lemma abs_f2Expr_le {d : ℕ} {a b r Cu0 Cu1 : ℝ} (ha : 0 < a) (hb : b < 1)
    (hr : r ∈ Set.Icc a b) {x u0 u1 : EuclideanSpace ℝ (Fin d)} (hu0 : ‖u0‖ ≤ Cu0)
    (hu1 : ‖u1‖ ≤ Cu1) (x₀ : EuclideanSpace ℝ (Fin d)) :
    |f2Expr r x u0 u1 x₀| ≤ (a⁻¹ ^ 3 + (a⁻¹ ^ 2 * max Cu0 0 + max Cu1 0 / (2 * a)) +
      (4 * a)⁻¹ * max Cu0 0 ^ 2) * (1 + ‖(√(1 - r))⁻¹ • x - x₀‖ ^ 2) := by
  have hr_pos : 0 < r := lt_of_lt_of_le ha hr.1
  have h1r : 0 < 1 - r := sub_pos.mpr (lt_of_le_of_lt hr.2 hb)
  have hr12 : (1 - r) / (2 * r) ≤ (2 * a)⁻¹ := by
    rw [← one_div]; exact div_le_div₀ zero_le_one (by linarith) (by positivity) (by linarith [hr.1])
  have hr14 : (1 - r) / (4 * r) ≤ (4 * a)⁻¹ := by
    rw [← one_div]; exact div_le_div₀ zero_le_one (by linarith) (by positivity) (by linarith [hr.1])
  set y : EuclideanSpace ℝ (Fin d) := (√(1 - r))⁻¹ • x - x₀
  have hm0 : ‖u0‖ ≤ max Cu0 0 := hu0.trans (le_max_left _ _)
  have hm1 : ‖u1‖ ≤ max Cu1 0 := hu1.trans (le_max_left _ _)
  have ht1 : |-(r⁻¹ ^ 3) * ‖y‖ ^ 2| ≤ a⁻¹ ^ 3 * (1 + ‖y‖ ^ 2) := by
    rw [abs_mul, abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (inv_anti₀ ha hr.1) 3)
      (le_add_of_nonneg_left zero_le_one) (by positivity) (by positivity)
  have ht2 : |⟪y, r⁻¹ ^ 2 • u0 - ((1 - r) / (2 * r)) • u1⟫| ≤
      (a⁻¹ ^ 2 * max Cu0 0 + max Cu1 0 / (2 * a)) * (1 + ‖y‖ ^ 2) := by
    have hvec : ‖r⁻¹ ^ 2 • u0 - ((1 - r) / (2 * r)) • u1‖ ≤
        a⁻¹ ^ 2 * max Cu0 0 + max Cu1 0 / (2 * a) :=
      (norm_sub_le _ _).trans (add_le_add
        (by rw [norm_smul, Real.norm_of_nonneg (by positivity)]
            exact mul_le_mul (pow_le_pow_left₀ (by positivity) (inv_anti₀ ha hr.1) 2)
              hm0 (norm_nonneg _) (by positivity))
        (by rw [norm_smul, Real.norm_of_nonneg (div_nonneg h1r.le (by positivity)),
              show max Cu1 0 / (2 * a) = (2 * a)⁻¹ * max Cu1 0 by ring]
            exact mul_le_mul hr12 hm1 (norm_nonneg _) (by positivity)))
    have hy_le : ‖y‖ ≤ 1 + ‖y‖ ^ 2 :=
      (pow_le_one_add_pow (norm_nonneg y) (by omega : 1 ≤ 2)).trans_eq' (by rw [pow_one])
    exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul hy_le hvec (norm_nonneg _)
      (by positivity)).trans_eq (by ring))
  have ht3 : |(1 - r) / (4 * r) * ‖u0‖ ^ 2| ≤ ((4 * a)⁻¹ * max Cu0 0 ^ 2) * (1 + ‖y‖ ^ 2) := by
    rw [abs_of_nonneg (by positivity)]
    exact (mul_le_mul hr14 (pow_le_pow_left₀ (norm_nonneg _) hm0 2) (by positivity)
      (by positivity)).trans (le_mul_of_one_le_right (by positivity)
        (le_add_of_nonneg_right (sq_nonneg _)))
  rw [f2Expr_def]
  exact ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ht1 ht2))
    ht3)).trans_eq (by ring)

/-- Polynomial growth bound on `|f2Expr + f1Expr^2|`. -/
theorem abs_f2_add_f1sq_le {d : ℕ} {a b r Cu0 Cu1 : ℝ} (ha : 0 < a) (hb : b < 1)
    (hr : r ∈ Set.Icc a b) {x u0 u1 : EuclideanSpace ℝ (Fin d)} (hu0 : ‖u0‖ ≤ Cu0)
    (hu1 : ‖u1‖ ≤ Cu1) (x₀ : EuclideanSpace ℝ (Fin d)) :
    |f2Expr r x u0 u1 x₀ + f1Expr r x u0 x₀ ^ 2| ≤
      (2 * (a⁻¹ ^ 3 + (a⁻¹ ^ 2 * max Cu0 0 + max Cu1 0 / (2 * a)) +
        (4 * a)⁻¹ * max Cu0 0 ^ 2) + 4 * ((1 / 2) * (a⁻¹ ^ 2 + max Cu0 0 / a)) ^ 2) *
        (1 + ‖(√(1 - r))⁻¹ • x - x₀‖ ^ 4) := by
  set y : EuclideanSpace ℝ (Fin d) := (√(1 - r))⁻¹ • x - x₀
  have h1 := abs_f1Expr_le ha hb hr (x := x) hu0 x₀
  have h2 := abs_f2Expr_le ha hb hr (x := x) hu0 hu1 x₀
  have hc1 : 0 ≤ (1 / 2) * (a⁻¹ ^ 2 + max Cu0 0 / a) := by positivity
  have hc2 : 0 ≤ a⁻¹ ^ 3 + (a⁻¹ ^ 2 * max Cu0 0 + max Cu1 0 / (2 * a)) +
      (4 * a)⁻¹ * max Cu0 0 ^ 2 := by positivity
  have hu2 : 1 + ‖y‖ ^ 2 ≤ 2 * (1 + ‖y‖ ^ 4) := by
    linarith [pow_le_one_add_pow (norm_nonneg y) (by omega : 2 ≤ 4), pow_nonneg (norm_nonneg y) 4]
  have h1sq : |f1Expr r x u0 x₀ ^ 2| ≤
      4 * ((1 / 2) * (a⁻¹ ^ 2 + max Cu0 0 / a)) ^ 2 * (1 + ‖y‖ ^ 4) := by
    rw [abs_pow, sq]
    exact (mul_self_le_mul_self (abs_nonneg _) h1).trans
      ((poly_prod_le (norm_nonneg y) hc1 hc1 (by omega : 2 ≤ 4) (by omega : 2 ≤ 4)
        (le_refl _)).trans_eq (by ring))
  have h2_le : |f2Expr r x u0 u1 x₀| ≤
      2 * (a⁻¹ ^ 3 + (a⁻¹ ^ 2 * max Cu0 0 + max Cu1 0 / (2 * a)) +
        (4 * a)⁻¹ * max Cu0 0 ^ 2) * (1 + ‖y‖ ^ 4) :=
    h2.trans ((mul_le_mul_of_nonneg_left hu2 hc2).trans_eq (by ring))
  exact ((abs_add_le _ _).trans (add_le_add h2_le h1sq)).trans_eq (by dsimp only [y]; ring)

private lemma continuousOn_f1Flow {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Set.Ioo 0 1)
    (x x₀ : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (fun r ↦ f1Expr r (probFlow P₀ τ₀ r x)
      (u0Expr P₀ r (probFlow P₀ τ₀ r x)) x₀) (Set.Ioo 0 1) := by
  simp only [f1Expr_def]
  have hy := (continuousOn_div_sqrt_probFlow P₀ hτ₀ x).sub (continuousOn_const (c := x₀))
  have hinv : ContinuousOn (fun r : ℝ ↦ r⁻¹) (Set.Ioo 0 1) :=
    continuousOn_id.inv₀ fun _ hr ↦ hr.1.ne'
  have h1r : ContinuousOn (fun r : ℝ ↦ (1 - r) / r) (Set.Ioo 0 1) :=
    (by fun_prop : Continuous fun r : ℝ ↦ 1 - r).continuousOn.div continuousOn_id
      fun _ hr ↦ hr.1.ne'
  exact continuousOn_const.mul
    (((hinv.pow 2).mul (hy.norm.pow 2)).add (h1r.mul (hy.inner (continuousOn_u0Flow P₀ hτ₀ x))))

/-- Continuity of `r ↦ h0Expr P₀ r (probFlow P₀ τ₀ r x)` on `(0, 1)`. -/
theorem continuousOn_h0Flow {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Set.Ioo 0 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (fun r ↦ h0Expr P₀ r (probFlow P₀ τ₀ r x)) (Set.Ioo 0 1) := by
  have hc : ContinuousOn (fun r : ℝ ↦ -(r / √(1 - r))) (Set.Ioo 0 1) :=
    ContinuousOn.neg (continuousOn_id.div (Continuous.continuousOn (by fun_prop))
      fun r hr ↦ (Real.sqrt_pos.mpr (sub_pos.mpr hr.2)).ne')
  exact (hc.smul ((continuousOn_tildeScore_prod P₀).comp
    (continuousOn_id.prodMk (continuousOn_probFlow_Ioo P₀ hτ₀ x))
    fun _ hr ↦ ⟨hr, Set.mem_univ _⟩)).congr fun r hr ↦ h0Expr_eq P₀ hr _

/-- Continuity of `r ↦ g1Expr P₀ r (probFlow P₀ τ₀ r x)` on `(0, 1)`. -/
theorem continuousOn_g1Flow {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Set.Ioo 0 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (fun r ↦ g1Expr P₀ r (probFlow P₀ τ₀ r x)) (Set.Ioo 0 1) := by
  let xStar := fun r ↦ probFlow P₀ τ₀ r x; let u0 := fun r ↦ u0Expr P₀ r (xStar r)
  refine (continuousOn_posterior_probFlow P₀ hτ₀ x
    (φ := fun r x₀ ↦ f1Expr r (xStar r) (u0 r) x₀)
    (fun r _ ↦ continuous_f1Expr_x₀ r (xStar r) (u0 r))
    (continuousOn_f1Flow P₀ hτ₀ x) ?_).congr fun r _ ↦ g1Expr_def P₀ r (xStar r)
  intro a b ha _ hb
  obtain ⟨Cu, hCu⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuousOn_u0Flow P₀ hτ₀ x).mono fun _ h ↦ ⟨lt_of_lt_of_le ha h.1, lt_of_le_of_lt h.2 hb⟩)
  exact ⟨_, 2, fun r hr x₀ ↦ abs_f1Expr_le ha hb hr (hCu r hr) x₀⟩

/-- Continuity of `r ↦ h1Expr P₀ r (probFlow P₀ τ₀ r x)` on `(0, 1)`. -/
theorem continuousOn_h1Flow {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Set.Ioo 0 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (fun r ↦ h1Expr P₀ r (probFlow P₀ τ₀ r x)) (Set.Ioo 0 1) := by
  let xStar := fun r ↦ probFlow P₀ τ₀ r x; let u0 := fun r ↦ u0Expr P₀ r (xStar r)
  refine (continuousOn_posterior_probFlow P₀ hτ₀ x
    (φ := fun r x₀ ↦ f1Expr r (xStar r) (u0 r) x₀ • ((√(1 - r))⁻¹ • xStar r - x₀))
    (fun r _ ↦ (continuous_f1Expr_x₀ r (xStar r) (u0 r)).smul (by fun_prop))
    (fun x₀ ↦ (continuousOn_f1Flow P₀ hτ₀ x x₀).smul
      ((continuousOn_div_sqrt_probFlow P₀ hτ₀ x).sub (continuousOn_const (c := x₀)))) ?_).congr
    fun r _ ↦ h1Expr_def P₀ r (xStar r)
  intro a b ha _ hb
  obtain ⟨Cu, hCu⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuousOn_u0Flow P₀ hτ₀ x).mono fun _ h ↦ ⟨lt_of_lt_of_le ha h.1, lt_of_le_of_lt h.2 hb⟩)
  exact ⟨_, 3, fun r hr x₀ ↦ norm_smul_le_poly (by positivity)
    (abs_f1Expr_le ha hb hr (hCu r hr) x₀)⟩

/-- Continuity of `r ↦ u1Expr P₀ r (probFlow P₀ τ₀ r x)` on `(0, 1)`. -/
theorem continuousOn_u1Flow {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Set.Ioo 0 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (fun r ↦ u1Expr P₀ r (probFlow P₀ τ₀ r x)) (Set.Ioo 0 1) := by
  have hc1 : ContinuousOn (fun r : ℝ ↦ (2 * r * (1 - r))⁻¹) (Set.Ioo 0 1) :=
    (by fun_prop : Continuous fun r : ℝ ↦ 2 * r * (1 - r)).continuousOn.inv₀
      fun r hr ↦ mul_ne_zero (mul_ne_zero two_ne_zero hr.1.ne') (sub_pos.mpr hr.2).ne'
  have hc2 : ContinuousOn (fun r : ℝ ↦ (r * (1 - r))⁻¹) (Set.Ioo 0 1) :=
    (by fun_prop : Continuous fun r : ℝ ↦ r * (1 - r)).continuousOn.inv₀
      fun r hr ↦ mul_ne_zero hr.1.ne' (sub_pos.mpr hr.2).ne'
  have hc3 : ContinuousOn (fun r : ℝ ↦ (2 * r - 1) / (r ^ 2 * (1 - r) ^ 2)) (Set.Ioo 0 1) :=
    (by fun_prop : Continuous fun r : ℝ ↦ 2 * r - 1).continuousOn.div
      (by fun_prop : Continuous fun r : ℝ ↦ r ^ 2 * (1 - r) ^ 2).continuousOn
      fun r hr ↦ mul_ne_zero (pow_ne_zero 2 hr.1.ne') (pow_ne_zero 2 (sub_pos.mpr hr.2).ne')
  exact (((hc1.smul (continuousOn_u0Flow P₀ hτ₀ x)).sub
    (hc2.smul ((continuousOn_h1Flow P₀ hτ₀ x).sub
      ((continuousOn_g1Flow P₀ hτ₀ x).smul (continuousOn_h0Flow P₀ hτ₀ x))))).sub
    (hc3.smul (continuousOn_h0Flow P₀ hτ₀ x))).congr fun r _ ↦ u1Expr_def P₀ r _

/-- Time derivative of `r ↦ h0Expr P₀ r (probFlow P₀ τ₀ r x)` on `(0, 1)`. -/
theorem hasDerivAt_h0Flow {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ₀ r : ℝ} (hτ₀ : τ₀ ∈ Set.Ioo 0 1) (hr : r ∈ Set.Ioo 0 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s ↦ h0Expr P₀ s (probFlow P₀ τ₀ s x))
      (-(1 / 2 : ℝ) • u0Expr P₀ r (probFlow P₀ τ₀ r x) +
        h1Expr P₀ r (probFlow P₀ τ₀ r x) -
        g1Expr P₀ r (probFlow P₀ τ₀ r x) • h0Expr P₀ r (probFlow P₀ τ₀ r x)) r := by
  let xStar := fun s ↦ probFlow P₀ τ₀ s x
  let yStar := fun s ↦ (√(1 - s))⁻¹ • xStar s
  let u0 := fun s ↦ u0Expr P₀ s (xStar s)
  have hd := hasDerivAt_posterior_probFlow P₀ hτ₀ hr x
    (φ := fun s x₀ ↦ yStar s - x₀) (φ' := fun s _ ↦ -(1 / 2 : ℝ) • u0 s)
    (fun _ _ ↦ by fun_prop) (fun _ _ ↦ continuous_const)
    (fun s hs x₀ ↦ (hasDerivAt_probFlow_div_sqrt_u0 P₀ hτ₀ hs x).sub_const x₀)
    (fun _ _ _ _ _ ↦ ⟨1, 1, fun s _ x₀ ↦ by
      rw [pow_one]; linarith [norm_nonneg (yStar s - x₀)]⟩)
    (fun a b ha _ hb ↦ by
      obtain ⟨Cu, hCu⟩ := isCompact_Icc.exists_bound_of_continuousOn
        ((continuousOn_u0Flow P₀ hτ₀ x).mono fun _ h ↦
          ⟨lt_of_lt_of_le ha h.1, lt_of_le_of_lt h.2 hb⟩)
      exact ⟨(1 / 2) * max Cu 0, 0, fun s hs _ ↦ by
        rw [norm_smul, norm_neg, Real.norm_of_nonneg (by norm_num), pow_zero,
          show (1 : ℝ) + 1 = 2 by norm_num]
        linarith [hCu s hs, le_max_left Cu 0, le_max_right Cu 0]⟩)
  refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦
    h0Expr_def P₀ s (xStar s))).congr_deriv ?_
  have : IsProbabilityMeasure (posterior P₀ r (xStar r)) := isProbabilityMeasure_posterior P₀ hr _
  have hc_int : Integrable (fun _ : EuclideanSpace ℝ (Fin d) ↦ -(1 / 2 : ℝ) • u0 r)
      (posterior P₀ r (xStar r)) := integrable_const _
  set Cf1 : ℝ := (1 / 2) * (r⁻¹ ^ 2 + max ‖u0 r‖ 0 / r)
  have hCf1 : 0 ≤ Cf1 := by dsimp only [Cf1]; have := hr.1; positivity
  have hf1_int : Integrable (fun x₀ ↦ f1Expr r (xStar r) (u0 r) x₀ • (yStar r - x₀))
      (posterior P₀ r (xStar r)) :=
    integrable_posterior_of_y_poly P₀ hr (xStar r)
      ((continuous_f1Expr_x₀ r (xStar r) (u0 r)).smul (by fun_prop))
      (C := 4 * Cf1) (m := 3) fun x₀ ↦ norm_smul_le_poly hCf1
        (abs_f1Expr_le hr.1 hr.2 ⟨le_rfl, le_rfl⟩ le_rfl x₀)
  have hg1_int : Integrable (fun x₀ ↦ (-g1Expr P₀ r (xStar r)) • (yStar r - x₀))
      (posterior P₀ r (xStar r)) :=
    (integrable_posterior_of_y_poly P₀ hr (xStar r) (ψ := fun x₀ ↦ yStar r - x₀) (by fun_prop)
      (C := 1) (m := 1) fun x₀ ↦ by
        dsimp only [yStar]; rw [pow_one, one_mul]
        exact le_add_of_nonneg_left zero_le_one).smul (-g1Expr P₀ r (xStar r))
  change (∫ x₀, (-(1 / 2 : ℝ) • u0 r + (f1Expr r (xStar r) (u0 r) x₀ - g1Expr P₀ r (xStar r)) •
      (yStar r - x₀)) ∂(posterior P₀ r (xStar r))) = _
  rw [show (fun x₀ ↦ -(1 / 2 : ℝ) • u0 r + (f1Expr r (xStar r) (u0 r) x₀ -
      g1Expr P₀ r (xStar r)) • (yStar r - x₀)) = fun x₀ ↦ (-(1 / 2 : ℝ) • u0 r +
      f1Expr r (xStar r) (u0 r) x₀ • (yStar r - x₀)) + (-g1Expr P₀ r (xStar r)) • (yStar r - x₀)
    from funext fun x₀ ↦ by rw [sub_eq_add_neg, add_smul]; abel,
    integral_add (integrable_fun_add hc_int hf1_int) hg1_int, integral_add hc_int hf1_int,
    integral_const, probReal_univ, one_smul]
  dsimp only [xStar, yStar, u0]
  rw [← h1Expr_def, integral_smul, ← h0Expr_def, neg_smul, neg_smul]; abel

/-- First time derivative of `u0Expr` along `probFlow`: `d/dr u0Flow = u1Expr`. -/
theorem hasDerivAt_u0Flow {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ₀ r : ℝ} (hτ₀ : τ₀ ∈ Set.Ioo 0 1) (hr : r ∈ Set.Ioo 0 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s ↦ u0Expr P₀ s (probFlow P₀ τ₀ s x))
      (u1Expr P₀ r (probFlow P₀ τ₀ r x)) r := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr.2
  have hc : HasDerivAt (fun s ↦ -(s * (1 - s))⁻¹)
      (-((2 * r - 1) / (r ^ 2 * (1 - r) ^ 2))) r := by
    have hp : HasDerivAt (fun s : ℝ ↦ s * (1 - s)) (1 - 2 * r) r :=
      (((hasDerivAt_id' r).mul ((hasDerivAt_id' r).const_sub 1)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    refine (hp.inv (mul_ne_zero hr.1.ne' h1r.ne')).neg.congr_deriv ?_
    field_simp [hr.1.ne', h1r.ne']; ring
  have hsm : HasDerivAt (fun s ↦ -(s * (1 - s))⁻¹ • h0Expr P₀ s (probFlow P₀ τ₀ s x)) _ r :=
    (hc.smul (hasDerivAt_h0Flow P₀ hτ₀ hr x)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hev : (fun s ↦ u0Expr P₀ s (probFlow P₀ τ₀ s x)) =ᶠ[𝓝 r]
      fun s ↦ -(s * (1 - s))⁻¹ • h0Expr P₀ s (probFlow P₀ τ₀ s x) :=
    Filter.eventually_of_mem (Ioo_mem_nhds hr.1 hr.2) fun s hs ↦ u0Expr_eq_h0Expr P₀ hs _
  refine (hsm.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [u1Expr_def, u0Expr_eq_h0Expr P₀ hr _]
  ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hr.1.ne', h1r.ne']; ring

private lemma hasDerivAt_f1Flow {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ₀ r : ℝ} (hτ₀ : τ₀ ∈ Set.Ioo 0 1) (hr : r ∈ Set.Ioo 0 1)
    (x x₀ : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s ↦ f1Expr s (probFlow P₀ τ₀ s x) (u0Expr P₀ s (probFlow P₀ τ₀ s x)) x₀)
      (f2Expr r (probFlow P₀ τ₀ r x) (u0Expr P₀ r (probFlow P₀ τ₀ r x))
        (u1Expr P₀ r (probFlow P₀ τ₀ r x)) x₀) r := by
  let xStar := fun s ↦ probFlow P₀ τ₀ s x
  let yStar := fun s ↦ (√(1 - s))⁻¹ • xStar s
  let u0 := fun s ↦ u0Expr P₀ s (xStar s)
  have h1r : 0 < 1 - r := sub_pos.mpr hr.2
  have hc1 : HasDerivAt (fun s : ℝ ↦ s⁻¹ ^ 2) (-2 * r⁻¹ ^ 3) r := by
    refine ((hasDerivAt_inv hr.1.ne').pow 2).congr_deriv ?_
    rw [pow_one, ← inv_pow]; ring
  have hc2 : HasDerivAt (fun s : ℝ ↦ (1 - s) / s) (-r⁻¹ ^ 2) r :=
    ((((hasDerivAt_id' r).const_sub 1).div (hasDerivAt_id' r) hr.1.ne').congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by field_simp [hr.1.ne']; ring)
  have hy := (hasDerivAt_probFlow_div_sqrt_u0 P₀ hτ₀ hr x).sub_const x₀
  have hnorm : HasDerivAt (fun s ↦ ‖yStar s - x₀‖ ^ 2) (-⟪yStar r - x₀, u0 r⟫) r := by
    refine ((hy.inner ℝ hy).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
      dsimp only; rw [real_inner_self_eq_norm_sq])).congr_deriv ?_
    rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
      real_inner_comm (u0 r)]; ring
  have hinn := hy.inner ℝ (hasDerivAt_u0Flow P₀ hτ₀ hr x)
  have htot : HasDerivAt (fun s ↦ f1Expr s (xStar s) (u0 s) x₀) _ r :=
    (((hc1.mul hnorm).add (hc2.mul hinn)).const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by
        dsimp only [Pi.mul_apply, Pi.add_apply]; rw [f1Expr_def])
  refine htot.congr_deriv ?_
  rw [f2Expr_def, inner_sub_right, inner_smul_right, inner_smul_right, inner_smul_left,
    starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq, real_inner_comm (u0 r)]
  dsimp only [xStar, yStar, u0]
  field_simp [hr.1.ne', h1r.ne']; ring

/-- Time derivative of `r ↦ g1Expr P₀ r (probFlow P₀ τ₀ r x)` on `(0, 1)`. -/
theorem hasDerivAt_g1Flow {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ₀ r : ℝ} (hτ₀ : τ₀ ∈ Set.Ioo 0 1) (hr : r ∈ Set.Ioo 0 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s ↦ g1Expr P₀ s (probFlow P₀ τ₀ s x))
      (g2Expr P₀ r (probFlow P₀ τ₀ r x) - g1Expr P₀ r (probFlow P₀ τ₀ r x) ^ 2) r := by
  let xStar := fun s ↦ probFlow P₀ τ₀ s x
  let u0 := fun s ↦ u0Expr P₀ s (xStar s); let u1 := fun s ↦ u1Expr P₀ s (xStar s)
  have hd := hasDerivAt_posterior_probFlow P₀ hτ₀ hr x
    (φ := fun s x₀ ↦ f1Expr s (xStar s) (u0 s) x₀)
    (φ' := fun s x₀ ↦ f2Expr s (xStar s) (u0 s) (u1 s) x₀)
    (fun s _ ↦ continuous_f1Expr_x₀ s (xStar s) (u0 s))
    (fun s _ ↦ continuous_f2Expr_x₀ s (xStar s) (u0 s) (u1 s))
    (fun s hs x₀ ↦ hasDerivAt_f1Flow P₀ hτ₀ hs x x₀)
    (fun a b ha _ hb ↦ by
      obtain ⟨Cu, hCu⟩ := isCompact_Icc.exists_bound_of_continuousOn
        ((continuousOn_u0Flow P₀ hτ₀ x).mono fun _ h ↦
          ⟨lt_of_lt_of_le ha h.1, lt_of_le_of_lt h.2 hb⟩)
      exact ⟨_, 2, fun s hs x₀ ↦ abs_f1Expr_le ha hb hs (hCu s hs) x₀⟩)
    (fun a b ha _ hb ↦ by
      have hsub : Set.Icc a b ⊆ Set.Ioo 0 1 := fun _ h ↦
        ⟨lt_of_lt_of_le ha h.1, lt_of_le_of_lt h.2 hb⟩
      obtain ⟨Cu0, hCu0⟩ := isCompact_Icc.exists_bound_of_continuousOn
        ((continuousOn_u0Flow P₀ hτ₀ x).mono hsub)
      obtain ⟨Cu1, hCu1⟩ := isCompact_Icc.exists_bound_of_continuousOn
        ((continuousOn_u1Flow P₀ hτ₀ x).mono hsub)
      exact ⟨_, 2, fun s hs x₀ ↦ abs_f2Expr_le ha hb hs (hCu0 s hs) (hCu1 s hs) x₀⟩)
  refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦
    g1Expr_def P₀ s (xStar s))).congr_deriv ?_
  have hf2_int : Integrable (fun x₀ ↦ f2Expr r (xStar r) (u0 r) (u1 r) x₀ +
      f1Expr r (xStar r) (u0 r) x₀ ^ 2) (posterior P₀ r (xStar r)) :=
    integrable_posterior_of_y_poly P₀ hr (xStar r)
      ((continuous_f2Expr_x₀ r (xStar r) (u0 r) (u1 r)).add
        ((continuous_f1Expr_x₀ r (xStar r) (u0 r)).pow 2))
      (fun x₀ ↦ abs_f2_add_f1sq_le hr.1 hr.2 ⟨le_rfl, le_rfl⟩ le_rfl le_rfl x₀)
  have hf1_int : Integrable (fun x₀ ↦ (-g1Expr P₀ r (xStar r)) * f1Expr r (xStar r) (u0 r) x₀)
      (posterior P₀ r (xStar r)) :=
    (integrable_posterior_of_y_poly P₀ hr (xStar r) (continuous_f1Expr_x₀ r (xStar r) (u0 r))
      (fun x₀ ↦ abs_f1Expr_le hr.1 hr.2 ⟨le_rfl, le_rfl⟩ le_rfl x₀)).const_mul _
  change (∫ x₀, (f2Expr r (xStar r) (u0 r) (u1 r) x₀ +
      (f1Expr r (xStar r) (u0 r) x₀ - g1Expr P₀ r (xStar r)) • f1Expr r (xStar r) (u0 r) x₀)
      ∂(posterior P₀ r (xStar r))) = _
  rw [show (fun x₀ ↦ f2Expr r (xStar r) (u0 r) (u1 r) x₀ +
      (f1Expr r (xStar r) (u0 r) x₀ - g1Expr P₀ r (xStar r)) • f1Expr r (xStar r) (u0 r) x₀) =
      fun x₀ ↦ (f2Expr r (xStar r) (u0 r) (u1 r) x₀ + f1Expr r (xStar r) (u0 r) x₀ ^ 2) +
        (-g1Expr P₀ r (xStar r)) * f1Expr r (xStar r) (u0 r) x₀ from funext fun x₀ ↦ by
      rw [smul_eq_mul]; ring,
    integral_add hf2_int hf1_int]
  dsimp only [xStar, u0, u1]
  rw [← g2Expr_def, integral_const_mul, ← g1Expr_def]; ring

/-- Time derivative of `r ↦ h1Expr P₀ r (probFlow P₀ τ₀ r x)` on `(0, 1)`. -/
theorem hasDerivAt_h1Flow {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ₀ r : ℝ} (hτ₀ : τ₀ ∈ Set.Ioo 0 1) (hr : r ∈ Set.Ioo 0 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s ↦ h1Expr P₀ s (probFlow P₀ τ₀ s x))
      (h2Expr P₀ r (probFlow P₀ τ₀ r x) -
        ((1 / 2) * g1Expr P₀ r (probFlow P₀ τ₀ r x)) • u0Expr P₀ r (probFlow P₀ τ₀ r x) -
        g1Expr P₀ r (probFlow P₀ τ₀ r x) • h1Expr P₀ r (probFlow P₀ τ₀ r x)) r := by
  let xStar := fun s ↦ probFlow P₀ τ₀ s x; let yStar := fun s ↦ (√(1 - s))⁻¹ • xStar s
  let u0 := fun s ↦ u0Expr P₀ s (xStar s); let u1 := fun s ↦ u1Expr P₀ s (xStar s)
  have hd := hasDerivAt_posterior_probFlow P₀ hτ₀ hr x
    (φ := fun s x₀ ↦ f1Expr s (xStar s) (u0 s) x₀ • (yStar s - x₀))
    (φ' := fun s x₀ ↦ f2Expr s (xStar s) (u0 s) (u1 s) x₀ • (yStar s - x₀) +
      f1Expr s (xStar s) (u0 s) x₀ • (-(1 / 2 : ℝ) • u0 s))
    (fun s _ ↦ (continuous_f1Expr_x₀ s (xStar s) (u0 s)).smul (by fun_prop))
    (fun s _ ↦ ((continuous_f2Expr_x₀ s (xStar s) (u0 s) (u1 s)).smul (by fun_prop)).add
      ((continuous_f1Expr_x₀ s (xStar s) (u0 s)).smul continuous_const))
    (fun s hs x₀ ↦ (((hasDerivAt_f1Flow P₀ hτ₀ hs x x₀).smul
      ((hasDerivAt_probFlow_div_sqrt_u0 P₀ hτ₀ hs x).sub_const x₀)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by rw [add_comm]))
    (fun a b ha _ hb ↦ by
      obtain ⟨Cu, hCu⟩ := isCompact_Icc.exists_bound_of_continuousOn
        ((continuousOn_u0Flow P₀ hτ₀ x).mono fun _ h ↦
          ⟨lt_of_lt_of_le ha h.1, lt_of_le_of_lt h.2 hb⟩)
      exact ⟨_, 3, fun s hs x₀ ↦ norm_smul_le_poly (by positivity)
        (abs_f1Expr_le ha hb hs (hCu s hs) x₀)⟩)
    (fun a b ha _ hb ↦ by
      have hsub : Set.Icc a b ⊆ Set.Ioo 0 1 := fun _ h ↦
        ⟨lt_of_lt_of_le ha h.1, lt_of_le_of_lt h.2 hb⟩
      obtain ⟨Cu0, hCu0⟩ := isCompact_Icc.exists_bound_of_continuousOn
        ((continuousOn_u0Flow P₀ hτ₀ x).mono hsub)
      obtain ⟨Cu1, hCu1⟩ := isCompact_Icc.exists_bound_of_continuousOn
        ((continuousOn_u1Flow P₀ hτ₀ x).mono hsub)
      set C1 := (1 / 2) * (a⁻¹ ^ 2 + max Cu0 0 / a)
      set C2 := a⁻¹ ^ 3 + (a⁻¹ ^ 2 * max Cu0 0 + max Cu1 0 / (2 * a)) + (4 * a)⁻¹ * max Cu0 0 ^ 2
      have hC1 : 0 ≤ C1 := by dsimp only [C1]; positivity
      have hC2 : 0 ≤ C2 := by dsimp only [C2]; positivity
      refine ⟨4 * C2 + C1 * max Cu0 0, 3, fun s hs x₀ ↦ ?_⟩
      have ha1 : ‖f2Expr s (xStar s) (u0 s) (u1 s) x₀ • (yStar s - x₀)‖ ≤
          4 * C2 * (1 + ‖yStar s - x₀‖ ^ 3) :=
        norm_smul_le_poly hC2 (abs_f2Expr_le ha hb hs (hCu0 s hs) (hCu1 s hs) x₀)
      have ha2 : ‖f1Expr s (xStar s) (u0 s) x₀ • (-(1 / 2 : ℝ) • u0 s)‖ ≤
          C1 * max Cu0 0 * (1 + ‖yStar s - x₀‖ ^ 3) := by
        rw [norm_smul, norm_smul, norm_neg, Real.norm_eq_abs,
          Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        have h3 := pow_le_one_add_pow (norm_nonneg (yStar s - x₀)) (by omega : 2 ≤ 3)
        have h1f := abs_f1Expr_le ha hb hs (x := xStar s) (hCu0 s hs) x₀
        have hu0b : ‖u0 s‖ ≤ max Cu0 0 := (hCu0 s hs).trans (le_max_left _ _)
        have h3_nn : 0 ≤ ‖yStar s - x₀‖ ^ 3 := pow_nonneg (norm_nonneg _) 3
        calc |f1Expr s (xStar s) (u0 s) x₀| * (1 / 2 * ‖u0 s‖)
            ≤ (C1 * (1 + ‖yStar s - x₀‖ ^ 2)) * (1 / 2 * max Cu0 0) :=
              mul_le_mul h1f (by linarith) (by positivity) (by positivity)
          _ ≤ (C1 * (2 * (1 + ‖yStar s - x₀‖ ^ 3))) * (1 / 2 * max Cu0 0) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hC1)
                (mul_nonneg (by norm_num) (le_max_right Cu0 0))
          _ = C1 * max Cu0 0 * (1 + ‖yStar s - x₀‖ ^ 3) := by ring
      exact (norm_add_le _ _).trans ((add_le_add ha1 ha2).trans_eq
        (by dsimp only [xStar, yStar]; ring)))
  refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦
    h1Expr_def P₀ s (xStar s))).congr_deriv ?_
  have : IsProbabilityMeasure (posterior P₀ r (xStar r)) := isProbabilityMeasure_posterior P₀ hr _
  have hr_pos : 0 < r := hr.1
  set C1 : ℝ := (1 / 2) * (r⁻¹ ^ 2 + max ‖u0 r‖ 0 / r)
  have hC1 : 0 ≤ C1 := by dsimp only [C1]; positivity
  have hf2y_int : Integrable (fun x₀ ↦ (f2Expr r (xStar r) (u0 r) (u1 r) x₀ +
      f1Expr r (xStar r) (u0 r) x₀ ^ 2) • (yStar r - x₀)) (posterior P₀ r (xStar r)) :=
    integrable_posterior_of_y_poly P₀ hr (xStar r)
      (((continuous_f2Expr_x₀ r (xStar r) (u0 r) (u1 r)).add
        ((continuous_f1Expr_x₀ r (xStar r) (u0 r)).pow 2)).smul (by fun_prop))
      fun x₀ ↦ norm_smul_le_poly (by positivity)
        (abs_f2_add_f1sq_le hr.1 hr.2 ⟨le_rfl, le_rfl⟩ le_rfl le_rfl x₀)
  have hf1u_int : Integrable (fun x₀ ↦ (-(1 / 2 : ℝ) * f1Expr r (xStar r) (u0 r) x₀) • u0 r)
      (posterior P₀ r (xStar r)) :=
    ((integrable_posterior_of_y_poly P₀ hr (xStar r) (continuous_f1Expr_x₀ r (xStar r) (u0 r))
      (fun x₀ ↦ abs_f1Expr_le hr.1 hr.2 ⟨le_rfl, le_rfl⟩ le_rfl x₀)).const_mul _).smul_const _
  have hg1y_int : Integrable (fun x₀ ↦ (-g1Expr P₀ r (xStar r)) •
      (f1Expr r (xStar r) (u0 r) x₀ • (yStar r - x₀))) (posterior P₀ r (xStar r)) :=
    (integrable_posterior_of_y_poly P₀ hr (xStar r)
      (ψ := fun x₀ ↦ f1Expr r (xStar r) (u0 r) x₀ • (yStar r - x₀))
      ((continuous_f1Expr_x₀ r (xStar r) (u0 r)).smul (by fun_prop))
      fun x₀ ↦ norm_smul_le_poly hC1 (abs_f1Expr_le hr.1 hr.2 ⟨le_rfl, le_rfl⟩ le_rfl x₀)).smul
        (-g1Expr P₀ r (xStar r))
  change (∫ x₀, (f2Expr r (xStar r) (u0 r) (u1 r) x₀ • (yStar r - x₀) +
      f1Expr r (xStar r) (u0 r) x₀ • (-(1 / 2 : ℝ) • u0 r) +
      (f1Expr r (xStar r) (u0 r) x₀ - g1Expr P₀ r (xStar r)) •
        (f1Expr r (xStar r) (u0 r) x₀ • (yStar r - x₀))) ∂(posterior P₀ r (xStar r))) = _
  have heq : (fun x₀ ↦ f2Expr r (xStar r) (u0 r) (u1 r) x₀ • (yStar r - x₀) +
      f1Expr r (xStar r) (u0 r) x₀ • (-(1 / 2 : ℝ) • u0 r) +
      (f1Expr r (xStar r) (u0 r) x₀ - g1Expr P₀ r (xStar r)) •
        (f1Expr r (xStar r) (u0 r) x₀ • (yStar r - x₀))) =
      fun x₀ ↦ ((f2Expr r (xStar r) (u0 r) (u1 r) x₀ + f1Expr r (xStar r) (u0 r) x₀ ^ 2) •
        (yStar r - x₀) + (-(1 / 2 : ℝ) * f1Expr r (xStar r) (u0 r) x₀) • u0 r) +
        (-g1Expr P₀ r (xStar r)) • (f1Expr r (xStar r) (u0 r) x₀ • (yStar r - x₀)) := by
    funext x₀; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [heq, integral_add (integrable_fun_add hf2y_int hf1u_int) hg1y_int,
    integral_add hf2y_int hf1u_int]
  dsimp only [xStar, yStar, u0, u1]
  rw [← h2Expr_def, integral_smul_const, integral_const_mul, ← g1Expr_def, integral_smul,
    ← h1Expr_def]
  ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma continuousOn_f2_add_f1sq {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Set.Ioo 0 1)
    (x x₀ : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (fun r ↦ f2Expr r (probFlow P₀ τ₀ r x)
      (u0Expr P₀ r (probFlow P₀ τ₀ r x)) (u1Expr P₀ r (probFlow P₀ τ₀ r x)) x₀ +
      f1Expr r (probFlow P₀ τ₀ r x) (u0Expr P₀ r (probFlow P₀ τ₀ r x)) x₀ ^ 2)
      (Set.Ioo 0 1) := by
  have hy := (continuousOn_div_sqrt_probFlow P₀ hτ₀ x).fun_sub (continuousOn_const (c := x₀))
  have hu0 := continuousOn_u0Flow P₀ hτ₀ x
  have hu1 := continuousOn_u1Flow P₀ hτ₀ x
  have hinv : ContinuousOn (fun r : ℝ ↦ r⁻¹) (Set.Ioo 0 1) :=
    continuousOn_id.inv₀ fun _ hr ↦ hr.1.ne'
  have h1r2 : ContinuousOn (fun r : ℝ ↦ (1 - r) / (2 * r)) (Set.Ioo 0 1) :=
    (by fun_prop : Continuous fun r : ℝ ↦ 1 - r).continuousOn.div
      (by fun_prop : Continuous fun r : ℝ ↦ 2 * r).continuousOn fun _ hr ↦ by linarith [hr.1]
  have h1r4 : ContinuousOn (fun r : ℝ ↦ (1 - r) / (4 * r)) (Set.Ioo 0 1) :=
    (by fun_prop : Continuous fun r : ℝ ↦ 1 - r).continuousOn.div
      (by fun_prop : Continuous fun r : ℝ ↦ 4 * r).continuousOn fun _ hr ↦ by linarith [hr.1]
  have hf2 : ContinuousOn (fun r ↦ f2Expr r (probFlow P₀ τ₀ r x)
      (u0Expr P₀ r (probFlow P₀ τ₀ r x)) (u1Expr P₀ r (probFlow P₀ τ₀ r x)) x₀) (Set.Ioo 0 1) := by
    simp only [f2Expr_def]
    exact (((((hinv.fun_pow 3).fun_neg).fun_mul (hy.norm.fun_pow 2)).fun_sub (hy.inner
      (((hinv.fun_pow 2).fun_smul hu0).fun_sub (h1r2.fun_smul hu1)))).fun_sub
      (h1r4.fun_mul (hu0.norm.fun_pow 2)))
  exact hf2.fun_add ((continuousOn_f1Flow P₀ hτ₀ x x₀).fun_pow 2)

/-- Continuity of `r ↦ g2Expr P₀ r (probFlow P₀ τ₀ r x)` on `(0, 1)`. -/
theorem continuousOn_g2Flow {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Set.Ioo 0 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (fun r ↦ g2Expr P₀ r (probFlow P₀ τ₀ r x)) (Set.Ioo 0 1) := by
  let xStar := fun r ↦ probFlow P₀ τ₀ r x
  refine (continuousOn_posterior_probFlow P₀ hτ₀ x
    (φ := fun r x₀ ↦ f2Expr r (xStar r) (u0Expr P₀ r (xStar r)) (u1Expr P₀ r (xStar r)) x₀ +
      f1Expr r (xStar r) (u0Expr P₀ r (xStar r)) x₀ ^ 2)
    (fun r _ ↦ (continuous_f2Expr_x₀ r (xStar r) _ _).add
      ((continuous_f1Expr_x₀ r (xStar r) _).pow 2))
    (continuousOn_f2_add_f1sq P₀ hτ₀ x) ?_).congr fun r _ ↦ g2Expr_def P₀ r (xStar r)
  intro a b ha _ hb
  have hsub : Set.Icc a b ⊆ Set.Ioo 0 1 := fun _ h ↦ ⟨lt_of_lt_of_le ha h.1, lt_of_le_of_lt h.2 hb⟩
  obtain ⟨Cu0, hCu0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuousOn_u0Flow P₀ hτ₀ x).mono hsub)
  obtain ⟨Cu1, hCu1⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuousOn_u1Flow P₀ hτ₀ x).mono hsub)
  exact ⟨_, 4, fun r hr x₀ ↦ abs_f2_add_f1sq_le ha hb hr (hCu0 r hr) (hCu1 r hr) x₀⟩

/-- Continuity of `r ↦ h2Expr P₀ r (probFlow P₀ τ₀ r x)` on `(0, 1)`. -/
theorem continuousOn_h2Flow {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Set.Ioo 0 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (fun r ↦ h2Expr P₀ r (probFlow P₀ τ₀ r x)) (Set.Ioo 0 1) := by
  let xStar := fun r ↦ probFlow P₀ τ₀ r x
  refine (continuousOn_posterior_probFlow P₀ hτ₀ x
    (φ := fun r x₀ ↦ (f2Expr r (xStar r) (u0Expr P₀ r (xStar r)) (u1Expr P₀ r (xStar r)) x₀ +
      f1Expr r (xStar r) (u0Expr P₀ r (xStar r)) x₀ ^ 2) • ((√(1 - r))⁻¹ • xStar r - x₀))
    (fun r _ ↦ ((continuous_f2Expr_x₀ r (xStar r) _ _).add
      ((continuous_f1Expr_x₀ r (xStar r) _).pow 2)).smul (by fun_prop))
    (fun x₀ ↦ (continuousOn_f2_add_f1sq P₀ hτ₀ x x₀).smul
      ((continuousOn_div_sqrt_probFlow P₀ hτ₀ x).sub (continuousOn_const (c := x₀)))) ?_).congr
    fun r _ ↦ h2Expr_def P₀ r (xStar r)
  intro a b ha _ hb
  have hsub : Set.Icc a b ⊆ Set.Ioo 0 1 := fun _ h ↦ ⟨lt_of_lt_of_le ha h.1, lt_of_le_of_lt h.2 hb⟩
  obtain ⟨Cu0, hCu0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuousOn_u0Flow P₀ hτ₀ x).mono hsub)
  obtain ⟨Cu1, hCu1⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuousOn_u1Flow P₀ hτ₀ x).mono hsub)
  exact ⟨_, 5, fun r hr x₀ ↦ norm_smul_le_poly (by positivity)
    (abs_f2_add_f1sq_le ha hb hr (hCu0 r hr) (hCu1 r hr) x₀)⟩

/-- Continuity of `r ↦ u2Expr P₀ r (probFlow P₀ τ₀ r x)` on `(0, 1)`. -/
theorem continuousOn_u2Flow {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Set.Ioo 0 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (fun r ↦ u2Expr P₀ r (probFlow P₀ τ₀ r x)) (Set.Ioo 0 1) := by
  have hc1 : ContinuousOn (fun r : ℝ ↦ (2 * r * (1 - r))⁻¹) (Set.Ioo 0 1) :=
    (by fun_prop : Continuous fun r : ℝ ↦ 2 * r * (1 - r)).continuousOn.inv₀
      fun r hr ↦ mul_ne_zero (mul_ne_zero two_ne_zero hr.1.ne') (sub_pos.mpr hr.2).ne'
  have hc2 : ContinuousOn (fun r : ℝ ↦ (2 * r - 1) / (r ^ 2 * (1 - r) ^ 2)) (Set.Ioo 0 1) :=
    (by fun_prop : Continuous fun r : ℝ ↦ 2 * r - 1).continuousOn.div
      (by fun_prop : Continuous fun r : ℝ ↦ r ^ 2 * (1 - r) ^ 2).continuousOn
      fun r hr ↦ mul_ne_zero (pow_ne_zero 2 hr.1.ne') (pow_ne_zero 2 (sub_pos.mpr hr.2).ne')
  have hc3 : ContinuousOn (fun r : ℝ ↦ (r * (1 - r))⁻¹) (Set.Ioo 0 1) :=
    (by fun_prop : Continuous fun r : ℝ ↦ r * (1 - r)).continuousOn.inv₀
      fun r hr ↦ mul_ne_zero hr.1.ne' (sub_pos.mpr hr.2).ne'
  have hc4 : ContinuousOn (fun r : ℝ ↦ 2 * (2 * r - 1) / (r ^ 2 * (1 - r) ^ 2)) (Set.Ioo 0 1) :=
    (by fun_prop : Continuous fun r : ℝ ↦ 2 * (2 * r - 1)).continuousOn.div
      (by fun_prop : Continuous fun r : ℝ ↦ r ^ 2 * (1 - r) ^ 2).continuousOn
      fun r hr ↦ mul_ne_zero (pow_ne_zero 2 hr.1.ne') (pow_ne_zero 2 (sub_pos.mpr hr.2).ne')
  have hc5 : ContinuousOn (fun r : ℝ ↦ 2 * (3 * r ^ 2 - 3 * r + 1) / (r ^ 3 * (1 - r) ^ 3))
      (Set.Ioo 0 1) :=
    (by fun_prop : Continuous fun r : ℝ ↦ 2 * (3 * r ^ 2 - 3 * r + 1)).continuousOn.div
      (by fun_prop : Continuous fun r : ℝ ↦ r ^ 3 * (1 - r) ^ 3).continuousOn
      fun r hr ↦ mul_ne_zero (pow_ne_zero 3 hr.1.ne') (pow_ne_zero 3 (sub_pos.mpr hr.2).ne')
  have hu0 := continuousOn_u0Flow P₀ hτ₀ x; have hu1 := continuousOn_u1Flow P₀ hτ₀ x
  have hh0 := continuousOn_h0Flow P₀ hτ₀ x; have hg1 := continuousOn_g1Flow P₀ hτ₀ x
  have hh1 := continuousOn_h1Flow P₀ hτ₀ x; have hg2 := continuousOn_g2Flow P₀ hτ₀ x
  have hh2 := continuousOn_h2Flow P₀ hτ₀ x
  exact (((((hc1.smul hu1).add (hc2.smul hu0)).sub (hc3.smul ((((hh2.sub
    ((continuousOn_const.mul hg1).smul hh1)).sub (hg2.smul hh0)).add
    ((continuousOn_const.mul (hg1.pow 2)).smul hh0))))).sub
    (hc4.smul (hh1.sub (hg1.smul hh0)))).sub (hc5.smul hh0)).congr
    fun r _ ↦ u2Expr_def P₀ r _

/-- Second time derivative of `u0Expr` along `probFlow`: `d/dr u1Flow = u2Expr`. -/
theorem hasDerivAt_u1Flow {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ₀ r : ℝ} (hτ₀ : τ₀ ∈ Set.Ioo 0 1) (hr : r ∈ Set.Ioo 0 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s ↦ u1Expr P₀ s (probFlow P₀ τ₀ s x))
      (u2Expr P₀ r (probFlow P₀ τ₀ r x)) r := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr.2
  have hc1 : HasDerivAt (fun s ↦ (2 * s * (1 - s))⁻¹)
      ((2 * r - 1) / (2 * r ^ 2 * (1 - r) ^ 2)) r := by
    have hp : HasDerivAt (fun s : ℝ ↦ 2 * s * (1 - s)) (2 * (1 - 2 * r)) r :=
      ((((hasDerivAt_id' r).const_mul 2).mul
        ((hasDerivAt_id' r).const_sub 1)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    refine (hp.inv (mul_ne_zero (mul_ne_zero two_ne_zero hr.1.ne') h1r.ne')).congr_deriv ?_
    field_simp [hr.1.ne', h1r.ne']; ring
  have hc2 : HasDerivAt (fun s ↦ (s * (1 - s))⁻¹) ((2 * r - 1) / (r ^ 2 * (1 - r) ^ 2)) r := by
    have hp : HasDerivAt (fun s : ℝ ↦ s * (1 - s)) (1 - 2 * r) r :=
      (((hasDerivAt_id' r).mul ((hasDerivAt_id' r).const_sub 1)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    refine (hp.inv (mul_ne_zero hr.1.ne' h1r.ne')).congr_deriv ?_
    field_simp [hr.1.ne', h1r.ne']; ring
  have hc3 : HasDerivAt (fun s ↦ (2 * s - 1) / (s ^ 2 * (1 - s) ^ 2))
      (2 * (3 * r ^ 2 - 3 * r + 1) / (r ^ 3 * (1 - r) ^ 3)) r := by
    have hn : HasDerivAt (fun s : ℝ ↦ 2 * s - 1) 2 r :=
      (((hasDerivAt_id' r).const_mul 2).sub_const 1).congr_deriv (by ring)
    have hd : HasDerivAt (fun s : ℝ ↦ s ^ 2 * (1 - s) ^ 2)
        (2 * r * (1 - r) ^ 2 - 2 * r ^ 2 * (1 - r)) r :=
      (((hasDerivAt_id' r).fun_pow 2).fun_mul
        (((hasDerivAt_id' r).const_sub 1).fun_pow 2)).congr_deriv (by norm_num; ring)
    refine (hn.fun_div hd (mul_ne_zero (pow_ne_zero 2 hr.1.ne')
      (pow_ne_zero 2 h1r.ne'))).congr_deriv ?_
    field_simp [hr.1.ne', h1r.ne']; ring
  have hgh : HasDerivAt (fun s ↦ g1Expr P₀ s (probFlow P₀ τ₀ s x) •
      h0Expr P₀ s (probFlow P₀ τ₀ s x)) _ r :=
    ((hasDerivAt_g1Flow P₀ hτ₀ hr x).smul (hasDerivAt_h0Flow P₀ hτ₀ hr x)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hsub1 : HasDerivAt (fun s ↦ h1Expr P₀ s (probFlow P₀ τ₀ s x) -
      g1Expr P₀ s (probFlow P₀ τ₀ s x) • h0Expr P₀ s (probFlow P₀ τ₀ s x)) _ r :=
    ((hasDerivAt_h1Flow P₀ hτ₀ hr x).sub hgh).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hdiff := ((hc1.smul (hasDerivAt_u0Flow P₀ hτ₀ hr x)).sub
    (hc2.smul hsub1)).sub (hc3.smul (hasDerivAt_h0Flow P₀ hτ₀ hr x))
  refine (hdiff.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦
    u1Expr_def P₀ s _)).congr_deriv ?_
  rw [u2Expr_def]
  ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hr.1.ne', h1r.ne']; ring

end FlowDerivatives

end

end Papers.arxiv_2410_23285
