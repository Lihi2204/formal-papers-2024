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

public import Papers.arxiv_2410_23285.ScoreFlowCalc
public import Papers.arxiv_2410_23285.TailAndCondBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Spatial Continuity, `u₁` Moment Bound, and High-Probability Bound

Formalizes spatial continuity of `u1Expr` and `u2Expr`, shared posterior-moment and
Cauchy-Schwarz helpers, the `L^k` moment bound `moment_u1Flow_le` (`eq:u1-l2norm-ub-lemma`),
and the high-probability norm bound `norm_u1Expr_le_of_neg_log_density`
(`eq:u1-l2norm-high-prob-ub`) from `lemma:u1-u2-l2norm` in `arXiv:2410.23285v3`.

## Main declarations

* `continuous_u1Expr`, `continuous_u2Expr`
* `moment_u1Flow_le`, `norm_u1Expr_le_of_neg_log_density`
* Shared moment/exponent helpers exported for `ScoreFlowU2Bounds`: `inv_pow_eq_rpow_neg`,
  `inv_p11`, `inv_p21`
-/

public section

namespace Papers.arxiv_2410_23285

noncomputable section

open scoped ContDiff ENNReal NNReal RealInnerProductSpace Topology
open scoped Papers.arxiv_2410_23285
open MeasureTheory ProbabilityTheory Real

/-! ### 4. Moment and high-probability norm bounds (`lemma:u1-u2-l2norm`) -/

section MomentAndHighProbBounds

private lemma continuous_posterior_of_poly {d : ℕ} {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1)
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → G}
    (hφ_cont : Continuous (Function.uncurry φ))
    (hφ_bd : ∀ x₁ : EuclideanSpace ℝ (Fin d), ∃ (C : ℝ) (m : ℕ),
      ∀ x ∈ Metric.closedBall x₁ 1, ∀ x₀,
        ‖φ x x₀‖ ≤ C * (1 + ‖(√(1 - τ))⁻¹ • x - x₀‖ ^ m)) :
    Continuous (fun x ↦ ∫ x₀, φ x x₀ ∂(posterior P₀ τ x)) := by
  have hZ : Continuous (fun x ↦ ∫ x₀, postWeight τ x x₀ ∂P₀) :=
    continuous_of_dominated (fun x ↦ (continuous_postWeight_snd τ x).aestronglyMeasurable)
      (fun x ↦ ae_of_all _ fun x₀ ↦ by
        rw [Real.norm_of_nonneg (postWeight_pos τ x x₀).le]; exact postWeight_le_one hτ.1 x x₀)
      (integrable_const 1) (ae_of_all _ fun x₀ ↦
        (continuous_postWeight_prod τ).comp (continuous_id.prodMk continuous_const))
  have hN : Continuous (fun x ↦ ∫ x₀, postWeight τ x x₀ • φ x x₀ ∂P₀) := by
    rw [continuous_iff_continuousAt]; intro x₁
    obtain ⟨C, m, hbd⟩ := hφ_bd x₁
    set B : ℝ := max C 0 * (1 + (1 + (Nat.factorial m : ℝ) * (2 * (τ / (1 - τ))) ^ m))
    refine continuousAt_of_dominated (bound := fun _ ↦ B) ?_ ?_ (integrable_const B) ?_
    · exact Filter.Eventually.of_forall fun x ↦ ((continuous_postWeight_snd τ x).smul
        (hφ_cont.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
    · refine Filter.eventually_of_mem (Metric.closedBall_mem_nhds x₁ zero_lt_one) fun x hx ↦
        ae_of_all _ fun x₀ ↦ ?_
      rw [norm_smul, Real.norm_of_nonneg (postWeight_pos τ x x₀).le]
      exact (mul_le_mul_of_nonneg_left ((hbd x hx x₀).trans (mul_le_mul_of_nonneg_right
        (le_max_left _ _) (by positivity))) (postWeight_pos τ x x₀).le).trans
        (postWeight_mul_one_add_pow_le hτ.1 hτ.2 ⟨le_rfl, le_rfl⟩ m x x₀)
    · exact ae_of_all _ fun x₀ ↦ ((continuous_postWeight_prod τ).comp
        (continuous_id.prodMk continuous_const)).continuousAt.smul
        (hφ_cont.comp (continuous_id.prodMk continuous_const)).continuousAt
  exact ((hZ.inv₀ fun x ↦ (integral_postWeight_pos P₀ hτ.1 x).ne').smul hN).congr
    fun x ↦ (integral_posterior_eq P₀ hτ.1 x (φ x)).symm

/-- Posterior `m`-th residual moment `E[‖x - √(1 - τ) X₀‖^m | X̃_τ = x]`. -/
def postResMom {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (τ : ℝ) (m : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ x₀, ‖x - √(1 - τ) • x₀‖ ^ m ∂(posterior P₀ τ x)

/-- Unfolding formula for `postResMom`. -/
theorem postResMom_def {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (τ : ℝ) (m : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    postResMom P₀ τ m x = ∫ x₀, ‖x - √(1 - τ) • x₀‖ ^ m ∂(posterior P₀ τ x) := by rw [postResMom]

/-- Nonnegativity of `postResMom`. -/
theorem postResMom_nonneg {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (τ : ℝ) (m : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ postResMom P₀ τ m x :=
  integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) m

/-- Spatial continuity of `postResMom P₀ τ m`. -/
theorem continuous_postResMom {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) (m : ℕ) :
    Continuous (postResMom P₀ τ m) := by
  have hs1τ : √(1 - τ) ≤ 1 := Real.sqrt_le_one.mpr (by linarith [hτ.1])
  have hs0 : 0 < √(1 - τ) := Real.sqrt_pos.mpr (sub_pos.mpr hτ.2)
  refine continuous_posterior_of_poly P₀ hτ (by fun_prop) fun _ ↦ ⟨1, m, fun x _ x₀ ↦ ?_⟩
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) m), one_mul]
  have hsub : x - √(1 - τ) • x₀ = √(1 - τ) • ((√(1 - τ))⁻¹ • x - x₀) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hs0.ne', one_smul]
  have hle : ‖x - √(1 - τ) • x₀‖ ≤ ‖(√(1 - τ))⁻¹ • x - x₀‖ := by
    rw [hsub, norm_smul, Real.norm_of_nonneg hs0.le]
    exact mul_le_of_le_one_left (norm_nonneg _) hs1τ
  exact (pow_le_pow_left₀ (norm_nonneg _) hle m).trans (le_add_of_nonneg_left zero_le_one)

private lemma postResMom_pow_le {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) (m q : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    postResMom P₀ τ m x ^ q ≤ postResMom P₀ τ (m * q) x := by
  have : IsProbabilityMeasure (posterior P₀ τ x) := isProbabilityMeasure_posterior P₀ hτ x
  rw [postResMom_def, postResMom_def]
  refine ((convexOn_pow (𝕜 := ℝ) q).map_integral_le (continuous_pow q).continuousOn
    isClosed_Ici (ae_of_all _ fun _ ↦ pow_nonneg (norm_nonneg _) m)
    (integrable_sub_smul_pow_posterior P₀ hτ.1 x m) ?_).trans_eq ?_
  · simpa only [Function.comp_def, ← pow_mul] using
      integrable_sub_smul_pow_posterior P₀ hτ.1 x (m * q)
  · simp_rw [← pow_mul]

private lemma integrable_prod_sub_smul_pow {d : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀] (τ : ℝ) (k : ℕ) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖(√(1 - τ) • p.1 + √τ • p.2) - √(1 - τ) • p.1‖ ^ k)
      (P₀.prod (stdGaussian (EuclideanSpace ℝ (Fin d)))) := by
  rw [show (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
    ‖(√(1 - τ) • p.1 + √τ • p.2) - √(1 - τ) • p.1‖ ^ k) = fun p ↦ (√τ ^ k) * ‖p.2‖ ^ k from
    funext fun p ↦ by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow]]
  exact ((integrable_norm_pow_stdGaussian d k).comp_snd P₀).const_mul _

private lemma integrable_postResMom {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) (m : ℕ) :
    Integrable (postResMom P₀ τ m) (tildeLaw P₀ τ) := by
  have h := (integral_tildeLaw_posterior P₀ hτ
    (g := fun q ↦ ‖q.2 - √(1 - τ) • q.1‖ ^ m) (by fun_prop)
    (integrable_prod_sub_smul_pow P₀ τ m)).2.1
  simpa only [show (fun x ↦ ∫ x₀, ‖x - √(1 - τ) • x₀‖ ^ m ∂(posterior P₀ τ x)) =
    postResMom P₀ τ m from (funext (postResMom_def P₀ τ m)).symm] using h

private lemma continuous_u0Expr_snd {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) :
    Continuous (u0Expr P₀ τ) := by
  rw [show u0Expr P₀ τ = fun x ↦ (1 - τ) ^ (-(3 : ℝ) / 2) • tildeScore P₀ τ x from
    funext (u0Expr_def P₀ τ)]
  exact (contDiff_tildeScore P₀ hτ).continuous.const_smul ((1 - τ) ^ (-(3 : ℝ) / 2))

private lemma continuous_h0Expr_snd {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) :
    Continuous (h0Expr P₀ τ) := by
  rw [show h0Expr P₀ τ = fun x ↦ -(τ / √(1 - τ)) • tildeScore P₀ τ x from
    funext (h0Expr_eq P₀ hτ)]
  exact (contDiff_tildeScore P₀ hτ).continuous.const_smul (-(τ / √(1 - τ)))

/-- Spatial continuity of `g1Expr P₀ τ`. -/
theorem continuous_g1Expr_snd {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) :
    Continuous (g1Expr P₀ τ) := by
  refine (continuous_posterior_of_poly P₀ hτ (φ := fun x x₀ ↦ f1Expr τ x (u0Expr P₀ τ x) x₀)
    ?_ ?_).congr fun x ↦ (g1Expr_def P₀ τ x).symm
  · simp only [f1Expr_def]
    have hu0 : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        u0Expr P₀ τ p.1) := (continuous_u0Expr_snd P₀ hτ).comp continuous_fst
    fun_prop
  · intro x₁
    obtain ⟨Cu, hCu⟩ := (isCompact_closedBall x₁ 1).exists_bound_of_continuousOn
      (continuous_u0Expr_snd P₀ hτ).continuousOn
    exact ⟨_, 2, fun x hx x₀ ↦ abs_f1Expr_le hτ.1 hτ.2 ⟨le_rfl, le_rfl⟩ (hCu x hx) x₀⟩

/-- Spatial continuity of `h1Expr P₀ τ`. -/
theorem continuous_h1Expr_snd {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) :
    Continuous (h1Expr P₀ τ) := by
  have hτ0 : 0 < τ := hτ.1
  refine (continuous_posterior_of_poly P₀ hτ
    (φ := fun x x₀ ↦ f1Expr τ x (u0Expr P₀ τ x) x₀ • ((√(1 - τ))⁻¹ • x - x₀)) ?_ ?_).congr
    fun x ↦ (h1Expr_def P₀ τ x).symm
  · simp only [f1Expr_def]
    have hu0 : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        u0Expr P₀ τ p.1) := (continuous_u0Expr_snd P₀ hτ).comp continuous_fst
    fun_prop
  · intro x₁
    obtain ⟨Cu, hCu⟩ := (isCompact_closedBall x₁ 1).exists_bound_of_continuousOn
      (continuous_u0Expr_snd P₀ hτ).continuousOn
    exact ⟨_, 3, fun x hx x₀ ↦ norm_smul_le_poly (by positivity)
      (abs_f1Expr_le hτ.1 hτ.2 ⟨le_rfl, le_rfl⟩ (hCu x hx) x₀)⟩

/-- Spatial continuity of `u1Expr P₀ τ` on `ℝ^d` for fixed `τ ∈ (0, 1)`. -/
theorem continuous_u1Expr {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) :
    Continuous (u1Expr P₀ τ) := by
  rw [show u1Expr P₀ τ = fun x ↦ (2 * τ * (1 - τ))⁻¹ • u0Expr P₀ τ x -
      (τ * (1 - τ))⁻¹ • (h1Expr P₀ τ x - g1Expr P₀ τ x • h0Expr P₀ τ x) -
      ((2 * τ - 1) / (τ ^ 2 * (1 - τ) ^ 2)) • h0Expr P₀ τ x from funext (u1Expr_def P₀ τ)]
  have hu0 := continuous_u0Expr_snd P₀ hτ; have hh0 := continuous_h0Expr_snd P₀ hτ
  have hg1 := continuous_g1Expr_snd P₀ hτ; have hh1 := continuous_h1Expr_snd P₀ hτ
  fun_prop

/-- Spatial continuity of `g2Expr P₀ τ`. -/
theorem continuous_g2Expr_snd {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) :
    Continuous (g2Expr P₀ τ) := by
  refine (continuous_posterior_of_poly P₀ hτ
    (φ := fun x x₀ ↦ f2Expr τ x (u0Expr P₀ τ x) (u1Expr P₀ τ x) x₀ +
      f1Expr τ x (u0Expr P₀ τ x) x₀ ^ 2) ?_ ?_).congr fun x ↦ (g2Expr_def P₀ τ x).symm
  · simp only [f2Expr_def, f1Expr_def]
    have hu0 : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        u0Expr P₀ τ p.1) := (continuous_u0Expr_snd P₀ hτ).comp continuous_fst
    have hu1 : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        u1Expr P₀ τ p.1) := (continuous_u1Expr P₀ hτ).comp continuous_fst
    fun_prop
  · intro x₁
    obtain ⟨Cu0, hCu0⟩ := (isCompact_closedBall x₁ 1).exists_bound_of_continuousOn
      (continuous_u0Expr_snd P₀ hτ).continuousOn
    obtain ⟨Cu1, hCu1⟩ := (isCompact_closedBall x₁ 1).exists_bound_of_continuousOn
      (continuous_u1Expr P₀ hτ).continuousOn
    exact ⟨_, 4, fun x hx x₀ ↦
      abs_f2_add_f1sq_le hτ.1 hτ.2 ⟨le_rfl, le_rfl⟩ (hCu0 x hx) (hCu1 x hx) x₀⟩

/-- Spatial continuity of `h2Expr P₀ τ`. -/
theorem continuous_h2Expr_snd {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) :
    Continuous (h2Expr P₀ τ) := by
  have hτ0 : 0 < τ := hτ.1
  refine (continuous_posterior_of_poly P₀ hτ
    (φ := fun x x₀ ↦ (f2Expr τ x (u0Expr P₀ τ x) (u1Expr P₀ τ x) x₀ +
      f1Expr τ x (u0Expr P₀ τ x) x₀ ^ 2) • ((√(1 - τ))⁻¹ • x - x₀)) ?_ ?_).congr
    fun x ↦ (h2Expr_def P₀ τ x).symm
  · simp only [f2Expr_def, f1Expr_def]
    have hu0 : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        u0Expr P₀ τ p.1) := (continuous_u0Expr_snd P₀ hτ).comp continuous_fst
    have hu1 : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        u1Expr P₀ τ p.1) := (continuous_u1Expr P₀ hτ).comp continuous_fst
    fun_prop
  · intro x₁
    obtain ⟨Cu0, hCu0⟩ := (isCompact_closedBall x₁ 1).exists_bound_of_continuousOn
      (continuous_u0Expr_snd P₀ hτ).continuousOn
    obtain ⟨Cu1, hCu1⟩ := (isCompact_closedBall x₁ 1).exists_bound_of_continuousOn
      (continuous_u1Expr P₀ hτ).continuousOn
    exact ⟨_, 5, fun x hx x₀ ↦ norm_smul_le_poly (by positivity)
      (abs_f2_add_f1sq_le hτ.1 hτ.2 ⟨le_rfl, le_rfl⟩ (hCu0 x hx) (hCu1 x hx) x₀)⟩

/-- Spatial continuity of `u2Expr P₀ τ` on `ℝ^d` for fixed `τ ∈ (0, 1)`. -/
theorem continuous_u2Expr {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) :
    Continuous (u2Expr P₀ τ) := by
  rw [show u2Expr P₀ τ = fun x ↦ (2 * τ * (1 - τ))⁻¹ • u1Expr P₀ τ x +
      ((2 * τ - 1) / (τ ^ 2 * (1 - τ) ^ 2)) • u0Expr P₀ τ x -
      (τ * (1 - τ))⁻¹ • (h2Expr P₀ τ x - (2 * g1Expr P₀ τ x) • h1Expr P₀ τ x -
        g2Expr P₀ τ x • h0Expr P₀ τ x + (2 * (g1Expr P₀ τ x) ^ 2) • h0Expr P₀ τ x) -
      (2 * (2 * τ - 1) / (τ ^ 2 * (1 - τ) ^ 2)) •
        (h1Expr P₀ τ x - g1Expr P₀ τ x • h0Expr P₀ τ x) -
      (2 * (3 * τ ^ 2 - 3 * τ + 1) / (τ ^ 3 * (1 - τ) ^ 3)) • h0Expr P₀ τ x from
    funext (u2Expr_def P₀ τ)]
  have hu0 := continuous_u0Expr_snd P₀ hτ; have hu1 := continuous_u1Expr P₀ hτ
  have hh0 := continuous_h0Expr_snd P₀ hτ; have hg1 := continuous_g1Expr_snd P₀ hτ
  have hh1 := continuous_h1Expr_snd P₀ hτ; have hg2 := continuous_g2Expr_snd P₀ hτ
  have hh2 := continuous_h2Expr_snd P₀ hτ
  fun_prop

private lemma integral_mul_le_of_sq_le {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f g : α → ℝ} {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hf : Integrable (fun x ↦ f x ^ 2) ν) (hg : Integrable (fun x ↦ g x ^ 2) ν)
    (hfg : Integrable (fun x ↦ |f x * g x|) ν)
    (hf_le : ∫ x, f x ^ 2 ∂ν ≤ A) (hg_le : ∫ x, g x ^ 2 ∂ν ≤ B) :
    ∫ x, |f x * g x| ∂ν ≤ √A * √B := by
  set w : ℝ := √B / √A
  have hsA : 0 < √A := Real.sqrt_pos.mpr hA
  have hsB : 0 < √B := Real.sqrt_pos.mpr hB
  have hw : 0 < w := div_pos hsB hsA
  have hpt : ∀ x, |f x * g x| ≤ (w / 2) * f x ^ 2 + (2 * w)⁻¹ * g x ^ 2 := fun x ↦ by
    have h2 : 2 * w * |f x * g x| ≤ w ^ 2 * f x ^ 2 + g x ^ 2 := by
      rw [abs_mul]; nlinarith [sq_nonneg (w * |f x| - |g x|), sq_abs (f x), sq_abs (g x)]
    have hdiv : |f x * g x| ≤ (w ^ 2 * f x ^ 2 + g x ^ 2) / (2 * w) :=
      (le_div_iff₀ (by positivity : 0 < 2 * w)).mpr (by linarith)
    refine hdiv.trans_eq ?_; field_simp [hw.ne']
  have hint : Integrable (fun x ↦ (w / 2) * f x ^ 2 + (2 * w)⁻¹ * g x ^ 2) ν :=
    integrable_fun_add (hf.const_mul _) (hg.const_mul _)
  calc ∫ x, |f x * g x| ∂ν
      ≤ ∫ x, ((w / 2) * f x ^ 2 + (2 * w)⁻¹ * g x ^ 2) ∂ν := integral_mono hfg hint hpt
    _ = (w / 2) * ∫ x, f x ^ 2 ∂ν + (2 * w)⁻¹ * ∫ x, g x ^ 2 ∂ν := by
        rw [integral_add (hf.const_mul _) (hg.const_mul _), integral_const_mul, integral_const_mul]
    _ ≤ (w / 2) * A + (2 * w)⁻¹ * B :=
        add_le_add (mul_le_mul_of_nonneg_left hf_le (by positivity))
          (mul_le_mul_of_nonneg_left hg_le (by positivity))
    _ = √A * √B := by
        simp only [w]
        calc (√B / √A / 2) * A + (2 * (√B / √A))⁻¹ * B
            = (√B / √A / 2) * (√A * √A) + (2 * (√B / √A))⁻¹ * (√B * √B) := by
              rw [Real.mul_self_sqrt hA.le, Real.mul_self_sqrt hB.le]
          _ = √A * √B := by field_simp [hsA.ne', hsB.ne']; ring

private lemma integral_pow_mul_le {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f g : α → ℝ} {k : ℕ} {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hf_int : Integrable (fun x ↦ f x ^ (2 * k)) ν)
    (hg_int : Integrable (fun x ↦ g x ^ (2 * k)) ν)
    (hfg_int : Integrable (fun x ↦ |f x * g x| ^ k) ν)
    (hf_le : ∫ x, f x ^ (2 * k) ∂ν ≤ A) (hg_le : ∫ x, g x ^ (2 * k) ∂ν ≤ B) :
    ∫ x, |f x * g x| ^ k ∂ν ≤ √A * √B := by
  have h1 := integral_mul_le_of_sq_le (f := fun x ↦ f x ^ k) (g := fun x ↦ g x ^ k) hA hB
    (by simpa only [← pow_mul, mul_comm k 2] using hf_int)
    (by simpa only [← pow_mul, mul_comm k 2] using hg_int)
    (by simpa only [← abs_mul, ← mul_pow, ← abs_pow] using hfg_int)
    (by simpa only [← pow_mul, mul_comm k 2] using hf_le)
    (by simpa only [← pow_mul, mul_comm k 2] using hg_le)
  simpa only [← abs_mul, ← mul_pow, ← abs_pow] using h1

/-- Elementary power sum inequality `(a + b)^k ≤ 2^k (a^k + b^k)`. -/
theorem add_pow_le_two_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) :
    (a + b) ^ k ≤ 2 ^ k * (a ^ k + b ^ k) := by
  have h1 : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  have hmax : max a b ^ k ≤ a ^ k + b ^ k := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; exact le_add_of_nonneg_left (pow_nonneg ha k)
    · rw [max_eq_left h]; exact le_add_of_nonneg_right (pow_nonneg hb k)
  exact (pow_le_pow_left₀ (add_nonneg ha hb) h1 k).trans
    ((mul_pow 2 (max a b) k).trans_le (mul_le_mul_of_nonneg_left hmax (by positivity)))

/-- Power expansion `(A / (τ (1 - τ)))^p = A^p τ^(-p) (1 - τ)^(-p)`. -/
theorem div_mul_rpow_eq {A τ p : ℝ} (hA : 0 ≤ A) (hτ : τ ∈ Set.Ioo 0 1) :
    (A / (τ * (1 - τ))) ^ p = A ^ p * τ ^ (-p) * (1 - τ) ^ (-p) := by
  have h1τ : 0 < 1 - τ := sub_pos.mpr hτ.2
  rw [Real.div_rpow hA (mul_pos hτ.1 h1τ).le, Real.mul_rpow hτ.1.le h1τ.le,
    div_eq_mul_inv, mul_inv, Real.rpow_neg hτ.1.le, Real.rpow_neg h1τ.le, mul_assoc]

private lemma monomial_le_monomial {d : ℝ} (hd : 1 ≤ d) {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1)
    {a a' b b' c c' : ℝ} (ha : a ≤ a') (hb : b' ≤ b) (hc : c' ≤ c) :
    d ^ a * τ ^ b * (1 - τ) ^ c ≤ d ^ a' * τ ^ b' * (1 - τ) ^ c' := by
  have hτ0 : 0 ≤ τ := hτ.1.le
  have h1τ : 0 < 1 - τ := sub_pos.mpr hτ.2
  exact mul_le_mul (mul_le_mul (Real.rpow_le_rpow_of_exponent_le hd ha)
    (Real.rpow_le_rpow_of_exponent_ge hτ.1 hτ.2.le hb) (by positivity) (by positivity))
    (Real.rpow_le_rpow_of_exponent_ge h1τ (by linarith [hτ.1]) hc)
    (by positivity) (by positivity)

/-- Rewrites `x⁻¹ ^ n` as `x ^ (-(n : ℝ))` for `0 < x`. -/
theorem inv_pow_eq_rpow_neg {x : ℝ} (hx : 0 < x) (n : ℕ) :
    x⁻¹ ^ n = x ^ (-(n : ℝ)) := by
  rw [← Real.rpow_natCast, Real.inv_rpow hx.le, Real.rpow_neg hx.le]

/-- Integrability of `‖tildeScore‖^a * postResMom^b` under `tildeLaw`. -/
theorem integrable_tildeScore_mul_postResMom {d : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) (a b m : ℕ) :
    Integrable (fun x ↦ ‖tildeScore P₀ τ x‖ ^ a * postResMom P₀ τ m x ^ b) (tildeLaw P₀ τ) := by
  have hm_meas : Continuous (fun x ↦ ‖tildeScore P₀ τ x‖ ^ a * postResMom P₀ τ m x ^ b) :=
    ((contDiff_tildeScore P₀ hτ).continuous.norm.pow a).mul ((continuous_postResMom P₀ hτ m).pow b)
  refine (integrable_fun_add (integrable_tildeScore_pow P₀ hτ (2 * a))
    (integrable_postResMom P₀ hτ (m * (2 * b)))).mono' hm_meas.aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  have h1 : 0 ≤ ‖tildeScore P₀ τ x‖ ^ a := pow_nonneg (norm_nonneg _) a
  have h2 : 0 ≤ postResMom P₀ τ m x ^ b := pow_nonneg (postResMom_nonneg P₀ τ m x) b
  rw [Real.norm_of_nonneg (mul_nonneg h1 h2)]
  have hmul : ‖tildeScore P₀ τ x‖ ^ a * postResMom P₀ τ m x ^ b ≤
      (‖tildeScore P₀ τ x‖ ^ a) ^ 2 + (postResMom P₀ τ m x ^ b) ^ 2 := by
    nlinarith [sq_nonneg (‖tildeScore P₀ τ x‖ ^ a - postResMom P₀ τ m x ^ b)]
  refine hmul.trans (add_le_add ?_ ?_)
  · rw [← pow_mul, mul_comm a 2]
  · rw [← pow_mul, mul_comm b 2]; exact postResMom_pow_le P₀ hτ m (2 * b) x

private lemma sqrt_rpow_eq {x : ℝ} (hx : 0 ≤ x) (r : ℝ) : √(x ^ r) = x ^ (r / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx, mul_one_div]

/-- Expands `(c * τ^m₁ * (1 - τ)^m₂)⁻¹ ^ k` into real powers. -/
theorem inv_coeff_pow (c : ℝ) {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) (m₁ m₂ k : ℕ) :
    (c * τ ^ m₁ * (1 - τ) ^ m₂)⁻¹ ^ k =
      c⁻¹ ^ k * τ ^ (-(m₁ : ℝ) * k) * (1 - τ) ^ (-(m₂ : ℝ) * k) := by
  have h1τ : 0 < 1 - τ := sub_pos.mpr hτ.2
  have h1 : -((m₁ * k : ℕ) : ℝ) = -(m₁ : ℝ) * k := by push_cast; ring
  have h2 : -((m₂ * k : ℕ) : ℝ) = -(m₂ : ℝ) * k := by push_cast; ring
  rw [mul_inv, mul_inv, mul_pow, mul_pow, ← inv_pow τ m₁, ← inv_pow (1 - τ) m₂,
    ← pow_mul, ← pow_mul, inv_pow_eq_rpow_neg hτ.1, inv_pow_eq_rpow_neg h1τ, h1, h2]

/-- Expands `(c * τ * (1 - τ))⁻¹ ^ k` into real powers. -/
theorem inv_p11 (c : ℝ) {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) (k : ℕ) :
    (c * τ * (1 - τ))⁻¹ ^ k = c⁻¹ ^ k * τ ^ (-(k : ℝ)) * (1 - τ) ^ (-(k : ℝ)) := by
  simpa using inv_coeff_pow c hτ 1 1 k

/-- Expands `(c * τ^2 * (1 - τ))⁻¹ ^ k` into real powers. -/
theorem inv_p21 (c : ℝ) {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) (k : ℕ) :
    (c * τ ^ 2 * (1 - τ))⁻¹ ^ k = c⁻¹ ^ k * τ ^ (-2 * (k : ℝ)) * (1 - τ) ^ (-(k : ℝ)) := by
  rw [← pow_one (1 - τ), inv_coeff_pow c hτ 2 1 k]; simp

/-- Expands `(c * τ * (1 - τ)^2)⁻¹ ^ k` into real powers. -/
theorem inv_p12 (c : ℝ) {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) (k : ℕ) :
    (c * τ * (1 - τ) ^ 2)⁻¹ ^ k = c⁻¹ ^ k * τ ^ (-(k : ℝ)) * (1 - τ) ^ (-2 * (k : ℝ)) := by
  have h := inv_coeff_pow c hτ 1 2 k
  simpa only [pow_one, Nat.cast_one, Nat.cast_ofNat, neg_mul, one_mul] using h

/-- Rewrites `(√x)⁻¹ ^ k` as `x ^ (-(k : ℝ) / 2)` for `0 < x`. -/
theorem inv_sqrt_pow {x : ℝ} (hx : 0 < x) (k : ℕ) :
    (√x)⁻¹ ^ k = x ^ (-(k : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hx.le, ← Real.rpow_natCast (x ^ (-(1 / 2 : ℝ))),
    ← Real.rpow_mul hx.le]
  congr 1; ring

/-- Expands `(√(1 - τ) / (2 * τ)) ^ k` into real powers. -/
theorem sqrt_div_mul_pow {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) (k : ℕ) :
    (√(1 - τ) / (2 * τ)) ^ k = 2⁻¹ ^ k * τ ^ (-(k : ℝ)) * (1 - τ) ^ ((k : ℝ) / 2) := by
  have h1τ : 0 < 1 - τ := sub_pos.mpr hτ.2
  rw [div_eq_mul_inv, mul_inv, mul_pow, mul_pow, inv_pow_eq_rpow_neg hτ.1,
    Real.sqrt_eq_rpow, ← Real.rpow_natCast ((1 - τ) ^ (1 / 2 : ℝ)), ← Real.rpow_mul h1τ.le,
    show (1 / 2 : ℝ) * k = (k : ℝ) / 2 by ring]
  ring

/-- `L^k` moment bound for `postResMom P₀ τ m`. -/
theorem moment_postResMom_le {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    ∃ C > 0, ∀ {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
      {τ : ℝ}, τ ∈ Set.Ioo 0 1 → 1 ≤ d →
      Integrable (fun x ↦ postResMom P₀ τ m x ^ k) (tildeLaw P₀ τ) ∧
        ∫ x, postResMom P₀ τ m x ^ k ∂(tildeLaw P₀ τ) ≤
          C * ((d : ℝ) ^ ((m : ℝ) * k / 2) * τ ^ ((m : ℝ) * k / 2) * (1 - τ) ^ (0 : ℝ)) := by
  set C : ℝ := (2 * ((m * k : ℕ) : ℝ)) ^ (((m * k : ℕ) : ℝ) / 2)
  have hmk : 1 ≤ m * k := by nlinarith
  refine ⟨C, Real.rpow_pos_of_pos (by positivity) _, fun {d} P₀ _ {τ} hτ _ ↦ ?_⟩
  have hint : Integrable (fun x ↦ postResMom P₀ τ m x ^ k) (tildeLaw P₀ τ) :=
    (integrable_tildeScore_mul_postResMom P₀ hτ 0 k m).congr
      (ae_of_all _ fun _ ↦ by dsimp only; simp)
  have h := moment_tildeX_sub_le P₀ hτ hmk
  have h1 : (((m * k : ℕ) : ℝ) / 2) = (m : ℝ) * k / 2 := by push_cast; ring
  refine ⟨hint, (integral_mono hint (integrable_postResMom P₀ hτ (m * k))
    fun x ↦ postResMom_pow_le P₀ hτ m k x).trans ?_⟩
  simp_rw [postResMom_def] at h ⊢
  exact h.trans_eq (by dsimp only [C]; rw [Real.rpow_zero, mul_one, h1, mul_assoc])

/-- `L^k` moment bound for `‖tildeScore‖^a * postResMom^b`. -/
theorem moment_score_pow_mul_postResMom_le {a b m k : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ m * b)
    (hk : 1 ≤ k) :
    ∃ C > 0, ∀ {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
      {τ : ℝ}, τ ∈ Set.Ioo 0 1 → 1 ≤ d →
      ∫ x, (‖tildeScore P₀ τ x‖ ^ a * postResMom P₀ τ m x ^ b) ^ k ∂(tildeLaw P₀ τ) ≤
        C * ((d : ℝ) ^ (((a : ℝ) + m * b) * k / 2) *
          τ ^ (((m : ℝ) * b - a) * k / 2) * (1 - τ) ^ (0 : ℝ)) := by
  set C₁ : ℝ := (2 * ((2 * a * k : ℕ) : ℝ)) ^ ((a * k : ℕ) : ℝ)
  set C₂ : ℝ := (2 * ((2 * m * b * k : ℕ) : ℝ)) ^ ((m * b * k : ℕ) : ℝ)
  have hm_pos : 0 < 2 * m * b * k := by nlinarith
  have ha_pos : 0 < 2 * a * k := by nlinarith
  have hC₁ : 0 < C₁ := Real.rpow_pos_of_pos (by positivity) _
  have hC₂ : 0 < C₂ := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨√C₁ * √C₂, mul_pos (Real.sqrt_pos.mpr hC₁) (Real.sqrt_pos.mpr hC₂),
    fun {d} P₀ _ {τ} hτ hd ↦ ?_⟩
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hτ0 : 0 < τ := hτ.1
  have hA : 0 < C₁ * ((d : ℝ) / τ) ^ ((a * k : ℕ) : ℝ) :=
    mul_pos hC₁ (Real.rpow_pos_of_pos (div_pos hd_pos hτ0) _)
  have hB : 0 < C₂ * (d : ℝ) ^ ((m * b * k : ℕ) : ℝ) * τ ^ ((m * b * k : ℕ) : ℝ) :=
    mul_pos (mul_pos hC₂ (Real.rpow_pos_of_pos hd_pos _)) (Real.rpow_pos_of_pos hτ0 _)
  have hS_eq : ∫ x, (‖tildeScore P₀ τ x‖ ^ a) ^ (2 * k) ∂(tildeLaw P₀ τ) =
      ∫ x, ‖tildeScore P₀ τ x‖ ^ (2 * a * k) ∂(tildeLaw P₀ τ) :=
    integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only; rw [← pow_mul, show a * (2 * k) = 2 * a * k by ring])
  have hS_le : ∫ x, (‖tildeScore P₀ τ x‖ ^ a) ^ (2 * k) ∂(tildeLaw P₀ τ) ≤
      C₁ * ((d : ℝ) / τ) ^ ((a * k : ℕ) : ℝ) := by
    have h := moment_tildeScore_le P₀ hτ (k := 2 * a * k) (by omega)
    have hexp : ((2 * a * k : ℕ) : ℝ) / 2 = (a * k : ℕ) := by push_cast; ring
    rw [hexp] at h; exact hS_eq.trans_le h
  have hM_eq : ∫ x, (postResMom P₀ τ m x ^ b) ^ (2 * k) ∂(tildeLaw P₀ τ) ≤
      ∫ x, postResMom P₀ τ (2 * m * b * k) x ∂(tildeLaw P₀ τ) :=
    integral_mono ((integrable_tildeScore_mul_postResMom P₀ hτ 0 (2 * k * b) m).congr
        (ae_of_all _ fun x ↦ by dsimp only; simp [← pow_mul, mul_comm b (2 * k)]))
      (integrable_postResMom P₀ hτ (2 * m * b * k)) fun x ↦ by
        rw [← pow_mul]
        exact (postResMom_pow_le P₀ hτ m (b * (2 * k)) x).trans_eq (by congr 1; ring)
  have hM_le : ∫ x, (postResMom P₀ τ m x ^ b) ^ (2 * k) ∂(tildeLaw P₀ τ) ≤
      C₂ * (d : ℝ) ^ ((m * b * k : ℕ) : ℝ) * τ ^ ((m * b * k : ℕ) : ℝ) := by
    have h := moment_tildeX_sub_le P₀ hτ (k := 2 * m * b * k) (by omega)
    have hexp : ((2 * m * b * k : ℕ) : ℝ) / 2 = (m * b * k : ℕ) := by push_cast; ring
    rw [hexp] at h
    exact hM_eq.trans (by simpa only [postResMom_def] using h)
  have hcs := integral_pow_mul_le (f := fun x ↦ ‖tildeScore P₀ τ x‖ ^ a)
    (g := fun x ↦ postResMom P₀ τ m x ^ b) (k := k) hA hB
    ((integrable_tildeScore_mul_postResMom P₀ hτ (2 * a * k) 0 1).congr (ae_of_all _ fun x ↦ by
      dsimp only; simp [← pow_mul, show a * (2 * k) = 2 * a * k by ring]))
    ((integrable_tildeScore_mul_postResMom P₀ hτ 0 (2 * k * b) m).congr (ae_of_all _ fun x ↦ by
      dsimp only; simp [← pow_mul, mul_comm b (2 * k)]))
    ((integrable_tildeScore_mul_postResMom P₀ hτ (a * k) (b * k) m).congr (ae_of_all _ fun x ↦ by
      dsimp only; rw [abs_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) a)
        (pow_nonneg (postResMom_nonneg P₀ τ m x) b)), mul_pow, ← pow_mul, ← pow_mul]))
    hS_le hM_le
  have h_lhs : ∫ x, (‖tildeScore P₀ τ x‖ ^ a * postResMom P₀ τ m x ^ b) ^ k ∂(tildeLaw P₀ τ) =
      ∫ x, |‖tildeScore P₀ τ x‖ ^ a * postResMom P₀ τ m x ^ b| ^ k ∂(tildeLaw P₀ τ) :=
    integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only; rw [abs_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) a)
        (pow_nonneg (postResMom_nonneg P₀ τ m x) b))])
  refine h_lhs.trans_le (hcs.trans_eq ?_)
  have hd_ak : 0 ≤ (d : ℝ) ^ ((a * k : ℕ) : ℝ) := Real.rpow_nonneg hd_pos.le _
  have hd_mbk : 0 ≤ (d : ℝ) ^ ((m * b * k : ℕ) : ℝ) := Real.rpow_nonneg hd_pos.le _
  have h_s1 : √(C₁ * ((d : ℝ) / τ) ^ ((a * k : ℕ) : ℝ)) =
      √C₁ * ((d : ℝ) ^ (((a * k : ℕ) : ℝ) / 2) *
        τ ^ (-(((a * k : ℕ) : ℝ) / 2))) := by
    rw [Real.sqrt_mul hC₁.le, Real.div_rpow hd_pos.le hτ0.le, Real.sqrt_div hd_ak,
      sqrt_rpow_eq hd_pos.le, sqrt_rpow_eq hτ0.le, div_eq_mul_inv, ← Real.rpow_neg hτ0.le]
  have h_s2 : √(C₂ * (d : ℝ) ^ ((m * b * k : ℕ) : ℝ) * τ ^ ((m * b * k : ℕ) : ℝ)) =
      √C₂ * (d : ℝ) ^ (((m * b * k : ℕ) : ℝ) / 2) *
        τ ^ (((m * b * k : ℕ) : ℝ) / 2) := by
    rw [Real.sqrt_mul (mul_nonneg hC₂.le hd_mbk), Real.sqrt_mul hC₂.le,
      sqrt_rpow_eq hd_pos.le, sqrt_rpow_eq hτ0.le]
  have hd_eq : (d : ℝ) ^ (((a * k : ℕ) : ℝ) / 2) * (d : ℝ) ^ (((m * b * k : ℕ) : ℝ) / 2) =
      (d : ℝ) ^ (((a : ℝ) + m * b) * k / 2) := by
    rw [← Real.rpow_add hd_pos]; congr 1; push_cast; ring
  have hτ_eq : τ ^ (-(((a * k : ℕ) : ℝ) / 2)) * τ ^ (((m * b * k : ℕ) : ℝ) / 2) =
      τ ^ (((m : ℝ) * b - a) * k / 2) := by
    rw [← Real.rpow_add hτ0]; congr 1; push_cast; ring
  rw [h_s1, h_s2, Real.rpow_zero, mul_one]
  calc √C₁ * ((d : ℝ) ^ (((a * k : ℕ) : ℝ) / 2) * τ ^ (-(((a * k : ℕ) : ℝ) / 2))) *
      (√C₂ * (d : ℝ) ^ (((m * b * k : ℕ) : ℝ) / 2) * τ ^ (((m * b * k : ℕ) : ℝ) / 2))
      = (√C₁ * √C₂) *
          ((d : ℝ) ^ (((a * k : ℕ) : ℝ) / 2) * (d : ℝ) ^ (((m * b * k : ℕ) : ℝ) / 2)) *
          (τ ^ (-(((a * k : ℕ) : ℝ) / 2)) * τ ^ (((m * b * k : ℕ) : ℝ) / 2)) := by ring
    _ = √C₁ * √C₂ * ((d : ℝ) ^ (((a : ℝ) + m * b) * k / 2) *
          τ ^ (((m : ℝ) * b - a) * k / 2)) := by rw [hd_eq, hτ_eq]; ring

/-- Integrability under the posterior for polynomial growth in `x - √(1 - τ) • x₀`. -/
theorem integrable_posterior_of_V_poly {d : ℕ} {G : Type*} [NormedAddCommGroup G]
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) (x : EuclideanSpace ℝ (Fin d))
    {ψ : EuclideanSpace ℝ (Fin d) → G} (hψ : Continuous ψ)
    {C : ℝ} {m : ℕ} (hbd : ∀ x₀, ‖ψ x₀‖ ≤ C * (1 + ‖x - √(1 - τ) • x₀‖ ^ m)) :
    Integrable ψ (posterior P₀ τ x) := by
  have : IsProbabilityMeasure (posterior P₀ τ x) := isProbabilityMeasure_posterior P₀ hτ x
  exact ((integrable_const C).add ((integrable_sub_smul_pow_posterior P₀ hτ.1 x m).const_mul C)
    ).mono' hψ.aestronglyMeasurable (ae_of_all _ fun x₀ ↦ by
      dsimp only [Pi.add_apply]; exact (hbd x₀).trans_eq (by ring))

/-- Pointwise bound on `|f1Expr|` in terms of `‖x - √(1 - τ) • x₀‖` and `‖tildeScore‖`. -/
theorem abs_f1Expr_V_le {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) (x x₀ : EuclideanSpace ℝ (Fin d)) :
    |f1Expr τ x (u0Expr P₀ τ x) x₀| ≤
      (2 * τ ^ 2 * (1 - τ))⁻¹ * ‖x - √(1 - τ) • x₀‖ ^ 2 +
      (2 * τ * (1 - τ))⁻¹ * ‖tildeScore P₀ τ x‖ * ‖x - √(1 - τ) • x₀‖ ^ 1 := by
  have hτ0 : 0 < τ := hτ.1
  have h1τ : 0 < 1 - τ := sub_pos.mpr hτ.2
  rw [f1Expr_eq P₀ hτ x x₀, pow_one]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_of_nonneg (by positivity)]
  · rw [abs_mul, abs_of_pos (by positivity : 0 < (2 * τ * (1 - τ))⁻¹),
      mul_assoc (2 * τ * (1 - τ))⁻¹]
    exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans_eq
      (mul_comm ‖x - √(1 - τ) • x₀‖ ‖tildeScore P₀ τ x‖)) (by positivity)

private lemma abs_g1Expr_le_terms {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) (x : EuclideanSpace ℝ (Fin d)) :
    |g1Expr P₀ τ x| ≤ (2 * τ ^ 2 * (1 - τ))⁻¹ * postResMom P₀ τ 2 x +
      (2 * τ * (1 - τ))⁻¹ * (‖tildeScore P₀ τ x‖ * postResMom P₀ τ 1 x) := by
  have : IsProbabilityMeasure (posterior P₀ τ x) := isProbabilityMeasure_posterior P₀ hτ x
  have hτ0 : 0 < τ := hτ.1; have h1τ : 0 < 1 - τ := sub_pos.mpr hτ.2
  set a := (2 * τ ^ 2 * (1 - τ))⁻¹; set b := (2 * τ * (1 - τ))⁻¹ * ‖tildeScore P₀ τ x‖
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hint_f1 : Integrable (fun x₀ ↦ f1Expr τ x (u0Expr P₀ τ x) x₀) (posterior P₀ τ x) :=
    integrable_posterior_of_V_poly P₀ hτ x (continuous_f1Expr_x₀ τ x _) (C := a + b) (m := 2)
      fun x₀ ↦ by
        rw [Real.norm_eq_abs]
        have h1 := pow_le_one_add_pow (norm_nonneg (x - √(1 - τ) • x₀)) (by omega : 1 ≤ 2)
        nlinarith [abs_f1Expr_V_le P₀ hτ x x₀]
  have hint_rhs : Integrable (fun x₀ ↦ a * ‖x - √(1 - τ) • x₀‖ ^ 2 +
      b * ‖x - √(1 - τ) • x₀‖ ^ 1) (posterior P₀ τ x) :=
    integrable_fun_add ((integrable_sub_smul_pow_posterior P₀ hτ0 x 2).const_mul a)
      ((integrable_sub_smul_pow_posterior P₀ hτ0 x 1).const_mul b)
  rw [g1Expr_def, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono hint_f1.norm hint_rhs fun x₀ ↦ by
    rw [Real.norm_eq_abs]; exact (abs_f1Expr_V_le P₀ hτ x x₀).trans_eq (by
      dsimp only [a, b])).trans_eq ?_)
  rw [integral_add ((integrable_sub_smul_pow_posterior P₀ hτ0 x 2).const_mul a)
    ((integrable_sub_smul_pow_posterior P₀ hτ0 x 1).const_mul b),
    integral_const_mul, integral_const_mul, ← postResMom_def, ← postResMom_def]
  dsimp only [a, b]; ring

private lemma norm_h1Expr_le_terms {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) (x : EuclideanSpace ℝ (Fin d)) :
    ‖h1Expr P₀ τ x‖ ≤
      (√(1 - τ))⁻¹ * ((2 * τ ^ 2 * (1 - τ))⁻¹ * postResMom P₀ τ 3 x +
        (2 * τ * (1 - τ))⁻¹ * (‖tildeScore P₀ τ x‖ * postResMom P₀ τ 2 x)) := by
  have : IsProbabilityMeasure (posterior P₀ τ x) := isProbabilityMeasure_posterior P₀ hτ x
  have hτ0 : 0 < τ := hτ.1; have h1τ : 0 < 1 - τ := sub_pos.mpr hτ.2
  have hs1τ : 0 < √(1 - τ) := Real.sqrt_pos.mpr h1τ
  set a := (2 * τ ^ 2 * (1 - τ))⁻¹; set b := (2 * τ * (1 - τ))⁻¹ * ‖tildeScore P₀ τ x‖
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hsub : ∀ x₀, (√(1 - τ))⁻¹ • x - x₀ = (√(1 - τ))⁻¹ • (x - √(1 - τ) • x₀) := fun x₀ ↦ by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hs1τ.ne', one_smul]
  have hpt : ∀ x₀, ‖f1Expr τ x (u0Expr P₀ τ x) x₀ • ((√(1 - τ))⁻¹ • x - x₀)‖ ≤
      (√(1 - τ))⁻¹ * (a * ‖x - √(1 - τ) • x₀‖ ^ 3 + b * ‖x - √(1 - τ) • x₀‖ ^ 2) := fun x₀ ↦ by
    rw [hsub x₀, norm_smul, norm_smul, norm_inv, Real.norm_eq_abs, Real.norm_of_nonneg hs1τ.le,
      mul_left_comm]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (abs_f1Expr_V_le P₀ hτ x x₀)
      (norm_nonneg (x - √(1 - τ) • x₀))) (inv_nonneg.mpr hs1τ.le)).trans_eq ?_
    dsimp only [a, b]; simp only [pow_one]; ring
  have hint_h1 : Integrable (fun x₀ ↦ f1Expr τ x (u0Expr P₀ τ x) x₀ • ((√(1 - τ))⁻¹ • x - x₀))
      (posterior P₀ τ x) :=
    integrable_posterior_of_V_poly P₀ hτ x ((continuous_f1Expr_x₀ τ x _).smul (by fun_prop))
      (C := (√(1 - τ))⁻¹ * (a + b)) (m := 3) fun x₀ ↦ (hpt x₀).trans (by
        have h2 := pow_le_one_add_pow (norm_nonneg (x - √(1 - τ) • x₀)) (by omega : 2 ≤ 3)
        have h3 := le_add_of_nonneg_left (a := ‖x - √(1 - τ) • x₀‖ ^ 3) zero_le_one
        exact (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h3 ha)
          (mul_le_mul_of_nonneg_left h2 hb)) (inv_nonneg.mpr hs1τ.le)).trans_eq (by ring))
  have hint_rhs : Integrable (fun x₀ ↦ (√(1 - τ))⁻¹ * (a * ‖x - √(1 - τ) • x₀‖ ^ 3 +
      b * ‖x - √(1 - τ) • x₀‖ ^ 2)) (posterior P₀ τ x) :=
    (integrable_fun_add ((integrable_sub_smul_pow_posterior P₀ hτ0 x 3).const_mul a)
      ((integrable_sub_smul_pow_posterior P₀ hτ0 x 2).const_mul b)).const_mul _
  rw [h1Expr_def]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono hint_h1.norm hint_rhs hpt).trans_eq ?_)
  rw [integral_const_mul, integral_add ((integrable_sub_smul_pow_posterior P₀ hτ0 x 3).const_mul a)
    ((integrable_sub_smul_pow_posterior P₀ hτ0 x 2).const_mul b),
    integral_const_mul, integral_const_mul, ← postResMom_def, ← postResMom_def]
  dsimp only [a, b]; ring

private lemma norm_u1Expr_le_terms {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) (x : EuclideanSpace ℝ (Fin d)) :
    ‖u1Expr P₀ τ x‖ ≤
      (2 * τ * (1 - τ))⁻¹ * (1 - τ) ^ (-(3 : ℝ) / 2) * ‖tildeScore P₀ τ x‖ +
      (τ * (1 - τ))⁻¹ * ‖h1Expr P₀ τ x‖ +
      (1 - τ) ^ (-(3 : ℝ) / 2) * (|g1Expr P₀ τ x| * ‖tildeScore P₀ τ x‖) +
      τ⁻¹ * (1 - τ) ^ (-(5 : ℝ) / 2) * ‖tildeScore P₀ τ x‖ := by
  have hτ0 : 0 < τ := hτ.1; have h1τ : 0 < 1 - τ := sub_pos.mpr hτ.2
  have hs1τ : 0 < √(1 - τ) := Real.sqrt_pos.mpr h1τ
  have h2τ1 : |2 * τ - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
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
  have hu0 : ‖u0Expr P₀ τ x‖ = (1 - τ) ^ (-(3 : ℝ) / 2) * ‖tildeScore P₀ τ x‖ := by
    rw [u0Expr_def, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg h1τ.le _)]
  have hh0 : ‖h0Expr P₀ τ x‖ = (τ / √(1 - τ)) * ‖tildeScore P₀ τ x‖ := by
    rw [h0Expr_eq P₀ hτ x, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_pos (div_pos hτ0 hs1τ)]
  rw [u1Expr_def]
  have htri : ‖(2 * τ * (1 - τ))⁻¹ • u0Expr P₀ τ x -
        (τ * (1 - τ))⁻¹ • (h1Expr P₀ τ x - g1Expr P₀ τ x • h0Expr P₀ τ x) -
        ((2 * τ - 1) / (τ ^ 2 * (1 - τ) ^ 2)) • h0Expr P₀ τ x‖ ≤
      ‖(2 * τ * (1 - τ))⁻¹ • u0Expr P₀ τ x‖ +
        ‖(τ * (1 - τ))⁻¹ • (h1Expr P₀ τ x - g1Expr P₀ τ x • h0Expr P₀ τ x)‖ +
        ‖((2 * τ - 1) / (τ ^ 2 * (1 - τ) ^ 2)) • h0Expr P₀ τ x‖ :=
    (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
  refine htri.trans ?_
  rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < (2 * τ * (1 - τ))⁻¹),
    abs_of_pos (by positivity : 0 < (τ * (1 - τ))⁻¹), abs_div,
    abs_of_pos (by positivity : 0 < τ ^ 2 * (1 - τ) ^ 2), hu0, ← mul_assoc]
  have hmid : (τ * (1 - τ))⁻¹ * ‖h1Expr P₀ τ x - g1Expr P₀ τ x • h0Expr P₀ τ x‖ ≤
      (τ * (1 - τ))⁻¹ * ‖h1Expr P₀ τ x‖ +
      (1 - τ) ^ (-(3 : ℝ) / 2) * (|g1Expr P₀ τ x| * ‖tildeScore P₀ τ x‖) := by
    have h1 : ‖h1Expr P₀ τ x - g1Expr P₀ τ x • h0Expr P₀ τ x‖ ≤
        ‖h1Expr P₀ τ x‖ + |g1Expr P₀ τ x| * ‖h0Expr P₀ τ x‖ := by
      simpa only [norm_smul, Real.norm_eq_abs] using
        norm_sub_le (h1Expr P₀ τ x) (g1Expr P₀ τ x • h0Expr P₀ τ x)
    rw [hh0] at h1
    calc (τ * (1 - τ))⁻¹ * ‖h1Expr P₀ τ x - g1Expr P₀ τ x • h0Expr P₀ τ x‖
        ≤ (τ * (1 - τ))⁻¹ * (‖h1Expr P₀ τ x‖ +
            |g1Expr P₀ τ x| * ((τ / √(1 - τ)) * ‖tildeScore P₀ τ x‖)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (τ * (1 - τ))⁻¹ * ‖h1Expr P₀ τ x‖ +
          ((τ * (1 - τ))⁻¹ * (τ / √(1 - τ))) * (|g1Expr P₀ τ x| * ‖tildeScore P₀ τ x‖) := by ring
      _ = (τ * (1 - τ))⁻¹ * ‖h1Expr P₀ τ x‖ +
          (1 - τ) ^ (-(3 : ℝ) / 2) * (|g1Expr P₀ τ x| * ‖tildeScore P₀ τ x‖) := by rw [hrp1]
  have hlast : |2 * τ - 1| / (τ ^ 2 * (1 - τ) ^ 2) * ‖h0Expr P₀ τ x‖ ≤
      τ⁻¹ * (1 - τ) ^ (-(5 : ℝ) / 2) * ‖tildeScore P₀ τ x‖ := by
    rw [hh0, div_eq_mul_inv]
    calc |2 * τ - 1| * (τ ^ 2 * (1 - τ) ^ 2)⁻¹ * ((τ / √(1 - τ)) * ‖tildeScore P₀ τ x‖)
        ≤ 1 * (τ ^ 2 * (1 - τ) ^ 2)⁻¹ * ((τ / √(1 - τ)) * ‖tildeScore P₀ τ x‖) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h2τ1 (by positivity)) (by positivity)
      _ = ((τ ^ 2 * (1 - τ) ^ 2)⁻¹ * (τ / √(1 - τ))) * ‖tildeScore P₀ τ x‖ := by ring
      _ = τ⁻¹ * (1 - τ) ^ (-(5 : ℝ) / 2) * ‖tildeScore P₀ τ x‖ := by rw [hrp2]
  linarith

private lemma integrable_and_integral_pow_mul_le {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f g : α → ℝ} {k : ℕ} {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hf_meas : AEStronglyMeasurable f ν) (hg_meas : AEStronglyMeasurable g ν)
    (hf_int : Integrable (fun x ↦ f x ^ (2 * k)) ν)
    (hg_int : Integrable (fun x ↦ g x ^ (2 * k)) ν)
    (hf_le : ∫ x, f x ^ (2 * k) ∂ν ≤ A) (hg_le : ∫ x, g x ^ (2 * k) ∂ν ≤ B) :
    Integrable (fun x ↦ |f x * g x| ^ k) ν ∧ ∫ x, |f x * g x| ^ k ∂ν ≤ √A * √B := by
  have hfg_int : Integrable (fun x ↦ |f x * g x| ^ k) ν := by
    have hmeas : AEStronglyMeasurable (fun x ↦ |f x * g x| ^ k) ν :=
      ((continuous_pow k).comp continuous_abs).comp_aestronglyMeasurable (hf_meas.mul hg_meas)
    refine (integrable_fun_add hf_int hg_int).mono' hmeas (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) k), ← abs_pow, mul_pow, abs_mul]
    have hsq1 : (|f x| ^ k) ^ 2 = f x ^ (2 * k) := by
      rw [← abs_pow, sq_abs, ← pow_mul, mul_comm k 2]
    have hsq2 : (|g x| ^ k) ^ 2 = g x ^ (2 * k) := by
      rw [← abs_pow, sq_abs, ← pow_mul, mul_comm k 2]
    have hle : |f x| ^ k * |g x| ^ k ≤ (|f x| ^ k) ^ 2 + (|g x| ^ k) ^ 2 := by
      nlinarith [sq_nonneg (|f x| ^ k - |g x| ^ k)]
    rw [hsq1, hsq2] at hle
    simpa only [abs_pow] using hle
  exact ⟨hfg_int, integral_pow_mul_le hA hB hf_int hg_int hfg_int hf_le hg_le⟩

/-- Scales a monomial moment bound by a coefficient power. -/
theorem scaled_moment_le {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f : α → ℝ} {k : ℕ} {d : ℝ} (hd : 1 ≤ d) {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1)
    {coeff c₀ C₁ a b c b' c' : ℝ} (A B C : ℝ)
    (hcoeff : coeff ^ k = c₀ * τ ^ b' * (1 - τ) ^ c')
    (hf_int : Integrable (fun x ↦ f x ^ k) ν)
    (hf_le : ∫ x, f x ^ k ∂ν ≤ C₁ * (d ^ a * τ ^ b * (1 - τ) ^ c))
    (hcoeff_nn : 0 ≤ coeff) (hc₀ : 0 ≤ c₀) (hC₁ : 0 ≤ C₁)
    (ha : a ≤ A) (hb : B ≤ b + b') (hc : C ≤ c + c') :
    Integrable (fun x ↦ (coeff * f x) ^ k) ν ∧
      ∫ x, (coeff * f x) ^ k ∂ν ≤ (c₀ * C₁) * (d ^ A * τ ^ B * (1 - τ) ^ C) := by
  have hint : Integrable (fun x ↦ (coeff * f x) ^ k) ν := by
    simpa only [mul_pow] using hf_int.const_mul (coeff ^ k)
  refine ⟨hint, ?_⟩
  rw [show ∫ x, (coeff * f x) ^ k ∂ν = coeff ^ k * ∫ x, f x ^ k ∂ν by
    simp_rw [mul_pow, integral_const_mul]]
  calc coeff ^ k * ∫ x, f x ^ k ∂ν
      ≤ coeff ^ k * (C₁ * (d ^ a * τ ^ b * (1 - τ) ^ c)) :=
        mul_le_mul_of_nonneg_left hf_le (pow_nonneg hcoeff_nn k)
    _ = (c₀ * C₁) * (d ^ a * τ ^ (b + b') * (1 - τ) ^ (c + c')) := by
        rw [hcoeff, Real.rpow_add hτ.1, Real.rpow_add (sub_pos.mpr hτ.2)]; ring
    _ ≤ (c₀ * C₁) * (d ^ A * τ ^ B * (1 - τ) ^ C) :=
        mul_le_mul_of_nonneg_left (monomial_le_monomial hd hτ ha hb hc) (mul_nonneg hc₀ hC₁)

/-- Cauchy-Schwarz combination of two nonnegative monomial moment bounds. -/
theorem cs_monomial_nonneg_le {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f g : α → ℝ} {k : ℕ} {d : ℝ} (hd : 0 < d) {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1)
    {C₁ C₂ a₁ b₁ c₁ a₂ b₂ c₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hf_meas : AEStronglyMeasurable f ν) (hg_meas : AEStronglyMeasurable g ν)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hf_int : Integrable (fun x ↦ f x ^ (2 * k)) ν)
    (hg_int : Integrable (fun x ↦ g x ^ (2 * k)) ν)
    (hf_le : ∫ x, f x ^ (2 * k) ∂ν ≤ C₁ * (d ^ a₁ * τ ^ b₁ * (1 - τ) ^ c₁))
    (hg_le : ∫ x, g x ^ (2 * k) ∂ν ≤ C₂ * (d ^ a₂ * τ ^ b₂ * (1 - τ) ^ c₂)) :
    Integrable (fun x ↦ (f x * g x) ^ k) ν ∧
      ∫ x, (f x * g x) ^ k ∂ν ≤
        (√C₁ * √C₂) * (d ^ ((a₁ + a₂) / 2) * τ ^ ((b₁ + b₂) / 2) * (1 - τ) ^ ((c₁ + c₂) / 2)) := by
  have h1τ : 0 < 1 - τ := sub_pos.mpr hτ.2
  have hd_nn : 0 ≤ d := hd.le; have hτ_nn : 0 ≤ τ := hτ.1.le; have h1τ_nn : 0 ≤ 1 - τ := h1τ.le
  have hA : 0 < C₁ * (d ^ a₁ * τ ^ b₁ * (1 - τ) ^ c₁) :=
    mul_pos hC₁ (mul_pos (mul_pos (Real.rpow_pos_of_pos hd _) (Real.rpow_pos_of_pos hτ.1 _))
      (Real.rpow_pos_of_pos h1τ _))
  have hB : 0 < C₂ * (d ^ a₂ * τ ^ b₂ * (1 - τ) ^ c₂) :=
    mul_pos hC₂ (mul_pos (mul_pos (Real.rpow_pos_of_pos hd _) (Real.rpow_pos_of_pos hτ.1 _))
      (Real.rpow_pos_of_pos h1τ _))
  obtain ⟨hint, hle⟩ := integrable_and_integral_pow_mul_le hA hB hf_meas hg_meas hf_int hg_int
    hf_le hg_le
  have heq : (fun x ↦ |f x * g x| ^ k) = fun x ↦ (f x * g x) ^ k :=
    funext fun x ↦ by rw [abs_of_nonneg (mul_nonneg (hf_nn x) (hg_nn x))]
  rw [heq] at hint hle
  refine ⟨hint, hle.trans_eq ?_⟩
  rw [Real.sqrt_mul hC₁.le, Real.sqrt_mul (mul_nonneg (Real.rpow_nonneg hd_nn _)
      (Real.rpow_nonneg hτ_nn _)), Real.sqrt_mul (Real.rpow_nonneg hd_nn _),
    Real.sqrt_mul hC₂.le, Real.sqrt_mul (mul_nonneg (Real.rpow_nonneg hd_nn _)
      (Real.rpow_nonneg hτ_nn _)), Real.sqrt_mul (Real.rpow_nonneg hd_nn _),
    sqrt_rpow_eq hd_nn, sqrt_rpow_eq hτ_nn, sqrt_rpow_eq h1τ_nn,
    sqrt_rpow_eq hd_nn, sqrt_rpow_eq hτ_nn, sqrt_rpow_eq h1τ_nn]
  calc √C₁ * (d ^ (a₁ / 2) * τ ^ (b₁ / 2) * (1 - τ) ^ (c₁ / 2)) *
        (√C₂ * (d ^ (a₂ / 2) * τ ^ (b₂ / 2) * (1 - τ) ^ (c₂ / 2)))
      = (√C₁ * √C₂) * ((d ^ (a₁ / 2) * d ^ (a₂ / 2)) * (τ ^ (b₁ / 2) * τ ^ (b₂ / 2)) *
          ((1 - τ) ^ (c₁ / 2) * (1 - τ) ^ (c₂ / 2))) := by ring
    _ = (√C₁ * √C₂) * (d ^ ((a₁ + a₂) / 2) * τ ^ ((b₁ + b₂) / 2) * (1 - τ) ^ ((c₁ + c₂) / 2)) := by
        rw [← Real.rpow_add hd, ← Real.rpow_add hτ.1, ← Real.rpow_add h1τ]
        congr 2 <;> [congr 1; skip] <;> congr 1 <;> ring

/-- Moment bound for a function dominated by a finite sum of nonnegative terms. -/
theorem mono_fin_sum_pow_le {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {n : ℕ} (hn : 0 < n) {h : α → ℝ} (f : Fin n → α → ℝ) (c : Fin n → ℝ) (M : ℝ) {k : ℕ}
    (hh_meas : AEStronglyMeasurable h ν) (hh_nn : ∀ x, 0 ≤ h x)
    (hf : ∀ i, Integrable (fun x ↦ f i x ^ k) ν ∧ ∫ x, f i x ^ k ∂ν ≤ c i * M)
    (hf_nn : ∀ i x, 0 ≤ f i x) (hle : ∀ x, h x ≤ ∑ i, f i x) :
    Integrable (fun x ↦ h x ^ k) ν ∧ ∫ x, h x ^ k ∂ν ≤ ((n : ℝ) ^ k * ∑ i, c i) * M := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have h_bd : ∀ x, h x ^ k ≤ (n : ℝ) ^ k * ∑ i, f i x ^ k := fun x ↦ by
    have hj := (convexOn_pow (𝕜 := ℝ) k).map_sum_le (t := Finset.univ)
      (w := fun _ : Fin n ↦ (n : ℝ)⁻¹) (p := fun i ↦ f i x)
      (fun _ _ ↦ inv_nonneg.mpr hn_pos.le) (by simp [hn_pos.ne']) (fun i _ ↦ hf_nn i x)
    simp only [smul_eq_mul, ← Finset.mul_sum] at hj
    have hj' : (n : ℝ)⁻¹ ^ k * (∑ i, f i x) ^ k ≤ (n : ℝ)⁻¹ * ∑ i, f i x ^ k := by
      simpa only [mul_pow] using hj
    have hpow : (∑ i, f i x) ^ k ≤ (n : ℝ) ^ k * ∑ i, f i x ^ k := by
      calc (∑ i, f i x) ^ k
          = (n : ℝ) ^ k * ((n : ℝ)⁻¹ ^ k * (∑ i, f i x) ^ k) := by
            rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hn_pos.ne', one_pow, one_mul]
        _ ≤ (n : ℝ) ^ k * ((n : ℝ)⁻¹ * ∑ i, f i x ^ k) :=
            mul_le_mul_of_nonneg_left hj' (by positivity)
        _ ≤ (n : ℝ) ^ k * (1 * ∑ i, f i x ^ k) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (inv_le_one_of_one_le₀ (show (1 : ℝ) ≤ n by exact_mod_cast hn))
              (Finset.sum_nonneg fun i _ ↦ pow_nonneg (hf_nn i x) k)) (by positivity)
        _ = (n : ℝ) ^ k * ∑ i, f i x ^ k := by ring
    exact (pow_le_pow_left₀ (hh_nn x) (hle x) k).trans hpow
  have hint_sum : Integrable (fun x ↦ (n : ℝ) ^ k * ∑ i, f i x ^ k) ν :=
    (integrable_finsetSum Finset.univ fun i _ ↦ (hf i).1).const_mul _
  have hh_int : Integrable (fun x ↦ h x ^ k) ν :=
    hint_sum.mono' (hh_meas.pow k) (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg (hh_nn x) k)]; exact h_bd x)
  refine ⟨hh_int, (integral_mono hh_int hint_sum h_bd).trans ?_⟩
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ (hf i).1]
  calc (n : ℝ) ^ k * ∑ i, ∫ x, f i x ^ k ∂ν
      ≤ (n : ℝ) ^ k * ∑ i, c i * M :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ (hf i).2) (by positivity)
    _ = ((n : ℝ) ^ k * ∑ i, c i) * M := by rw [← Finset.sum_mul]; ring

/-- Monomial-form `L^k` moment bound for `‖tildeScore‖`. -/
theorem moment_tildeScore_monomial {k : ℕ} (hk : 1 ≤ k) :
    ∃ C > 0, ∀ {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
      {τ : ℝ}, τ ∈ Set.Ioo 0 1 → 1 ≤ d →
      Integrable (fun x ↦ ‖tildeScore P₀ τ x‖ ^ k) (tildeLaw P₀ τ) ∧
        ∫ x, ‖tildeScore P₀ τ x‖ ^ k ∂(tildeLaw P₀ τ) ≤
          C * ((d : ℝ) ^ ((k : ℝ) / 2) * τ ^ (-(k : ℝ) / 2) * (1 - τ) ^ (0 : ℝ)) := by
  refine ⟨(2 * k : ℝ) ^ ((k : ℝ) / 2), Real.rpow_pos_of_pos (by positivity) _,
    fun {d} P₀ _ {τ} hτ _ ↦ ?_⟩
  refine ⟨integrable_tildeScore_pow P₀ hτ k, (moment_tildeScore_le P₀ hτ hk).trans_eq ?_⟩
  rw [Real.div_rpow (Nat.cast_nonneg d) hτ.1.le, div_eq_mul_inv ((d : ℝ) ^ _),
    ← Real.rpow_neg hτ.1.le, Real.rpow_zero, mul_one]
  congr 2; congr 1; ring

/-- `L^k` moment bound for `|g1Expr|`. -/
theorem moment_g1Expr_le {k : ℕ} (hk : 1 ≤ k) :
    ∃ C > 0, ∀ {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
      {τ : ℝ}, τ ∈ Set.Ioo 0 1 → 1 ≤ d →
      Integrable (fun x ↦ |g1Expr P₀ τ x| ^ k) (tildeLaw P₀ τ) ∧
        ∫ x, |g1Expr P₀ τ x| ^ k ∂(tildeLaw P₀ τ) ≤
          C * ((d : ℝ) ^ (k : ℝ) * τ ^ (-(k : ℝ)) * (1 - τ) ^ (-(k : ℝ))) := by
  obtain ⟨Cm, hCm, hM⟩ := moment_postResMom_le (m := 2) (k := k) (by omega) hk
  obtain ⟨Cs, hCs, hS⟩ := moment_score_pow_mul_postResMom_le (a := 1) (b := 1) (m := 1) (k := k)
    le_rfl le_rfl hk
  refine ⟨2 ^ k * (2⁻¹ ^ k * Cm + 2⁻¹ ^ k * Cs), by positivity, fun {d} P₀ _ {τ} hτ hd ↦ ?_⟩
  have hτ0 : 0 < τ := hτ.1; have h1τ : 0 < 1 - τ := sub_pos.mpr hτ.2
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 := scaled_moment_le hd_ge1 hτ (k : ℝ) (-(k : ℝ)) (-(k : ℝ))
    (inv_p21 2 hτ k) (hM P₀ hτ hd).1 (hM P₀ hτ hd).2 (by positivity) (by positivity) hCm.le
    (by linarith) (by linarith) (by linarith)
  have hs_int : Integrable (fun x ↦ (‖tildeScore P₀ τ x‖ * postResMom P₀ τ 1 x) ^ k)
      (tildeLaw P₀ τ) :=
    (integrable_tildeScore_mul_postResMom P₀ hτ k k 1).congr
      (ae_of_all _ fun _ ↦ by dsimp only; simp [mul_pow])
  have hS' : ∫ x, (‖tildeScore P₀ τ x‖ * postResMom P₀ τ 1 x) ^ k ∂(tildeLaw P₀ τ) ≤
      Cs * ((d : ℝ) ^ (k : ℝ) * τ ^ (0 : ℝ) * (1 - τ) ^ (0 : ℝ)) := by
    have hS₀ := hS P₀ hτ hd
    simp only [pow_one, Nat.cast_one, one_mul] at hS₀
    exact hS₀.trans_eq (by rw [show (1 + 1 : ℝ) * k / 2 = (k : ℝ) by ring, sub_self, zero_mul,
      zero_div])
  have h2 := scaled_moment_le hd_ge1 hτ (k : ℝ) (-(k : ℝ)) (-(k : ℝ))
    (inv_p11 2 hτ k) hs_int hS' (by positivity) (by positivity) hCs.le
    le_rfl (by linarith) (by linarith)
  refine mono_fin_sum_pow_le (n := 2) (by omega)
    ![fun x ↦ (2 * τ ^ 2 * (1 - τ))⁻¹ * postResMom P₀ τ 2 x,
      fun x ↦ (2 * τ * (1 - τ))⁻¹ * (‖tildeScore P₀ τ x‖ * postResMom P₀ τ 1 x)]
    ![2⁻¹ ^ k * Cm, 2⁻¹ ^ k * Cs]
    ((d : ℝ) ^ (k : ℝ) * τ ^ (-(k : ℝ)) * (1 - τ) ^ (-(k : ℝ)))
    (continuous_g1Expr_snd P₀ hτ).abs.aestronglyMeasurable
    (fun _ ↦ abs_nonneg _)
    (fun i ↦ by fin_cases i <;> [exact h1; exact h2])
    (fun i x ↦ by
      fin_cases i <;>
        exact mul_nonneg (by positivity) (by first | exact postResMom_nonneg _ _ _ _ |
          exact mul_nonneg (norm_nonneg _) (postResMom_nonneg _ _ _ _)))
    (fun x ↦ (abs_g1Expr_le_terms P₀ hτ x).trans_eq (by simp [Fin.sum_univ_two])) |>.imp id
    (fun h ↦ h.trans_eq (by simp [Fin.sum_univ_two, mul_assoc]))

/-- `L^k` moment bound for `‖h1Expr‖`. -/
theorem moment_h1Expr_le {k : ℕ} (hk : 1 ≤ k) :
    ∃ C > 0, ∀ {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
      {τ : ℝ}, τ ∈ Set.Ioo 0 1 → 1 ≤ d →
      Integrable (fun x ↦ ‖h1Expr P₀ τ x‖ ^ k) (tildeLaw P₀ τ) ∧
        ∫ x, ‖h1Expr P₀ τ x‖ ^ k ∂(tildeLaw P₀ τ) ≤
          C * ((d : ℝ) ^ ((3 : ℝ) * k / 2) * τ ^ (-(k : ℝ) / 2) *
            (1 - τ) ^ (-(3 : ℝ) * k / 2)) := by
  obtain ⟨Cm, hCm, hM⟩ := moment_postResMom_le (m := 3) (k := k) (by omega) hk
  obtain ⟨Cs, hCs, hS⟩ := moment_score_pow_mul_postResMom_le (a := 1) (b := 1) (m := 2) (k := k)
    le_rfl (by omega) hk
  refine ⟨2 ^ k * (2⁻¹ ^ k * Cm + 2⁻¹ ^ k * Cs), by positivity, fun {d} P₀ _ {τ} hτ hd ↦ ?_⟩
  have hτ0 : 0 < τ := hτ.1; have h1τ : 0 < 1 - τ := sub_pos.mpr hτ.2
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hc1 : ((√(1 - τ))⁻¹ * (2 * τ ^ 2 * (1 - τ))⁻¹) ^ k =
      2⁻¹ ^ k * τ ^ (-2 * (k : ℝ)) * (1 - τ) ^ (-(3 : ℝ) * k / 2) := by
    rw [mul_pow, inv_sqrt_pow h1τ k, inv_p21 2 hτ k]
    calc (1 - τ) ^ (-(k : ℝ) / 2) * (2⁻¹ ^ k * τ ^ (-2 * (k : ℝ)) * (1 - τ) ^ (-(k : ℝ)))
        = 2⁻¹ ^ k * τ ^ (-2 * (k : ℝ)) * ((1 - τ) ^ (-(k : ℝ) / 2) * (1 - τ) ^ (-(k : ℝ))) := by
          ring
      _ = 2⁻¹ ^ k * τ ^ (-2 * (k : ℝ)) * (1 - τ) ^ (-(3 : ℝ) * k / 2) := by
          rw [← Real.rpow_add h1τ]; congr 2; ring
  have hc2 : ((√(1 - τ))⁻¹ * (2 * τ * (1 - τ))⁻¹) ^ k =
      2⁻¹ ^ k * τ ^ (-(k : ℝ)) * (1 - τ) ^ (-(3 : ℝ) * k / 2) := by
    rw [mul_pow, inv_sqrt_pow h1τ k, inv_p11 2 hτ k]
    calc (1 - τ) ^ (-(k : ℝ) / 2) * (2⁻¹ ^ k * τ ^ (-(k : ℝ)) * (1 - τ) ^ (-(k : ℝ)))
        = 2⁻¹ ^ k * τ ^ (-(k : ℝ)) * ((1 - τ) ^ (-(k : ℝ) / 2) * (1 - τ) ^ (-(k : ℝ))) := by
          ring
      _ = 2⁻¹ ^ k * τ ^ (-(k : ℝ)) * (1 - τ) ^ (-(3 : ℝ) * k / 2) := by
          rw [← Real.rpow_add h1τ]; congr 2; ring
  have h1 := scaled_moment_le hd_ge1 hτ ((3 : ℝ) * k / 2) (-(k : ℝ) / 2) (-(3 : ℝ) * k / 2)
    hc1 (hM P₀ hτ hd).1 (hM P₀ hτ hd).2 (by positivity) (by positivity) hCm.le
    le_rfl (by linarith) (by linarith)
  have hs_int : Integrable (fun x ↦ (‖tildeScore P₀ τ x‖ * postResMom P₀ τ 2 x) ^ k)
      (tildeLaw P₀ τ) :=
    (integrable_tildeScore_mul_postResMom P₀ hτ k k 2).congr
      (ae_of_all _ fun _ ↦ by dsimp only; simp [mul_pow])
  have hS' : ∫ x, (‖tildeScore P₀ τ x‖ * postResMom P₀ τ 2 x) ^ k ∂(tildeLaw P₀ τ) ≤
      Cs * ((d : ℝ) ^ ((3 : ℝ) * k / 2) * τ ^ ((k : ℝ) / 2) * (1 - τ) ^ (0 : ℝ)) := by
    have hS₀ := hS P₀ hτ hd
    simp only [pow_one, Nat.cast_one, Nat.cast_ofNat, mul_one] at hS₀
    exact hS₀.trans_eq (by rw [show (1 + 2 : ℝ) = 3 by norm_num, show (2 - 1 : ℝ) * k / 2 =
      (k : ℝ) / 2 by ring])
  have h2 := scaled_moment_le hd_ge1 hτ ((3 : ℝ) * k / 2) (-(k : ℝ) / 2) (-(3 : ℝ) * k / 2)
    hc2 hs_int hS' (by positivity) (by positivity) hCs.le
    le_rfl (by linarith) (by linarith)
  refine mono_fin_sum_pow_le (n := 2) (by omega)
    ![fun x ↦ ((√(1 - τ))⁻¹ * (2 * τ ^ 2 * (1 - τ))⁻¹) * postResMom P₀ τ 3 x,
      fun x ↦ ((√(1 - τ))⁻¹ * (2 * τ * (1 - τ))⁻¹) *
        (‖tildeScore P₀ τ x‖ * postResMom P₀ τ 2 x)]
    ![2⁻¹ ^ k * Cm, 2⁻¹ ^ k * Cs]
    ((d : ℝ) ^ ((3 : ℝ) * k / 2) * τ ^ (-(k : ℝ) / 2) * (1 - τ) ^ (-(3 : ℝ) * k / 2))
    (continuous_h1Expr_snd P₀ hτ).norm.aestronglyMeasurable
    (fun _ ↦ norm_nonneg _)
    (fun i ↦ by fin_cases i <;> [exact h1; exact h2])
    (fun i x ↦ by
      fin_cases i <;>
        exact mul_nonneg (by positivity) (by first | exact postResMom_nonneg _ _ _ _ |
          exact mul_nonneg (norm_nonneg _) (postResMom_nonneg _ _ _ _)))
    (fun x ↦ (norm_h1Expr_le_terms P₀ hτ x).trans_eq (by
      simp [Fin.sum_univ_two]; ring)) |>.imp id (fun h ↦ h.trans_eq (by
      simp [Fin.sum_univ_two, mul_assoc]))

/-- `L^k` moment bound for `‖u1Expr‖` when `1 ≤ d`. -/
theorem moment_u1Expr_le_pos {k : ℕ} (hk : 1 ≤ k) :
    ∃ C > 0, ∀ {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
      {τ : ℝ}, τ ∈ Set.Ioo 0 1 → 1 ≤ d →
      Integrable (fun x ↦ ‖u1Expr P₀ τ x‖ ^ k) (tildeLaw P₀ τ) ∧
        ∫ x, ‖u1Expr P₀ τ x‖ ^ k ∂(tildeLaw P₀ τ) ≤
          C * ((d : ℝ) ^ ((3 : ℝ) * k / 2) * τ ^ (-(3 : ℝ) * k / 2) *
            (1 - τ) ^ (-(5 : ℝ) * k / 2)) := by
  obtain ⟨Cs, hCs, hS⟩ := moment_tildeScore_monomial (k := k) hk
  obtain ⟨Ch1, hCh1, hH1⟩ := moment_h1Expr_le (k := k) hk
  obtain ⟨Cg2, hCg2, hG2⟩ := moment_g1Expr_le (k := 2 * k) (by omega)
  obtain ⟨Cs2, hCs2, hS2⟩ := moment_tildeScore_monomial (k := 2 * k) (by omega)
  set C3 := √Cg2 * √Cs2
  refine ⟨4 ^ k * (2⁻¹ ^ k * Cs + Ch1 + C3 + Cs), by positivity, fun {d} P₀ _ {τ} hτ hd ↦ ?_⟩
  have hτ0 : 0 < τ := hτ.1; have h1τ : 0 < 1 - τ := sub_pos.mpr hτ.2
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by linarith
  have hc1 : ((2 * τ * (1 - τ))⁻¹ * (1 - τ) ^ (-(3 : ℝ) / 2)) ^ k =
      2⁻¹ ^ k * τ ^ (-(k : ℝ)) * (1 - τ) ^ (-(5 : ℝ) * k / 2) := by
    rw [mul_pow, inv_p11 2 hτ k, ← Real.rpow_natCast ((1 - τ) ^ (-(3 : ℝ) / 2)),
      ← Real.rpow_mul h1τ.le]
    calc 2⁻¹ ^ k * τ ^ (-(k : ℝ)) * (1 - τ) ^ (-(k : ℝ)) * (1 - τ) ^ (-(3 : ℝ) / 2 * k)
        = 2⁻¹ ^ k * τ ^ (-(k : ℝ)) * ((1 - τ) ^ (-(k : ℝ)) * (1 - τ) ^ (-(3 : ℝ) / 2 * k)) := by
          ring
      _ = 2⁻¹ ^ k * τ ^ (-(k : ℝ)) * (1 - τ) ^ (-(5 : ℝ) * k / 2) := by
          rw [← Real.rpow_add h1τ]; congr 2; ring
  have h1 := scaled_moment_le hd_ge1 hτ ((3 : ℝ) * k / 2) (-(3 : ℝ) * k / 2) (-(5 : ℝ) * k / 2)
    hc1 (hS P₀ hτ hd).1 (hS P₀ hτ hd).2 (by positivity) (by positivity) hCs.le
    (by linarith [show (0 : ℝ) ≤ k by positivity]) (by linarith) (by linarith)
  have hc2 : (τ * (1 - τ))⁻¹ ^ k = 1 * τ ^ (-(k : ℝ)) * (1 - τ) ^ (-(k : ℝ)) := by
    simpa only [one_mul, inv_one, one_pow] using inv_p11 1 hτ k
  have h2 := scaled_moment_le hd_ge1 hτ ((3 : ℝ) * k / 2) (-(3 : ℝ) * k / 2) (-(5 : ℝ) * k / 2)
    hc2 (hH1 P₀ hτ hd).1 (hH1 P₀ hτ hd).2 (by positivity) zero_le_one hCh1.le
    le_rfl (by linarith) (by linarith)
  have hcs := cs_monomial_nonneg_le hd_pos hτ hCg2 hCs2
    (continuous_g1Expr_snd P₀ hτ).abs.aestronglyMeasurable
    (contDiff_tildeScore P₀ hτ).continuous.norm.aestronglyMeasurable
    (fun _ ↦ abs_nonneg _) (fun _ ↦ norm_nonneg _) (hG2 P₀ hτ hd).1 (hS2 P₀ hτ hd).1
    (hG2 P₀ hτ hd).2 (hS2 P₀ hτ hd).2
  have hc3 : ((1 - τ) ^ (-(3 : ℝ) / 2)) ^ k =
      1 * τ ^ (0 : ℝ) * (1 - τ) ^ (-(3 : ℝ) * k / 2) := by
    rw [Real.rpow_zero, mul_one, one_mul, ← Real.rpow_natCast ((1 - τ) ^ (-(3 : ℝ) / 2)),
      ← Real.rpow_mul h1τ.le]
    congr 1; ring
  have h3 := scaled_moment_le hd_ge1 hτ ((3 : ℝ) * k / 2) (-(3 : ℝ) * k / 2) (-(5 : ℝ) * k / 2)
    hc3 hcs.1 hcs.2 (Real.rpow_nonneg h1τ.le _) zero_le_one
    (mul_pos (Real.sqrt_pos.mpr hCg2) (Real.sqrt_pos.mpr hCs2)).le
    (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
  have hc4 : (τ⁻¹ * (1 - τ) ^ (-(5 : ℝ) / 2)) ^ k =
      1 * τ ^ (-(k : ℝ)) * (1 - τ) ^ (-(5 : ℝ) * k / 2) := by
    rw [mul_pow, inv_pow_eq_rpow_neg hτ0, ← Real.rpow_natCast ((1 - τ) ^ (-(5 : ℝ) / 2)),
      ← Real.rpow_mul h1τ.le, one_mul]
    congr 2; ring
  have h4 := scaled_moment_le hd_ge1 hτ ((3 : ℝ) * k / 2) (-(3 : ℝ) * k / 2) (-(5 : ℝ) * k / 2)
    hc4 (hS P₀ hτ hd).1 (hS P₀ hτ hd).2
    (mul_nonneg (inv_nonneg.mpr hτ0.le) (Real.rpow_nonneg h1τ.le _)) zero_le_one hCs.le
    (by linarith [show (0 : ℝ) ≤ k by positivity]) (by linarith) (by linarith)
  refine mono_fin_sum_pow_le (n := 4) (by omega)
    ![fun x ↦ (2 * τ * (1 - τ))⁻¹ * (1 - τ) ^ (-(3 : ℝ) / 2) * ‖tildeScore P₀ τ x‖,
      fun x ↦ (τ * (1 - τ))⁻¹ * ‖h1Expr P₀ τ x‖,
      fun x ↦ (1 - τ) ^ (-(3 : ℝ) / 2) * (|g1Expr P₀ τ x| * ‖tildeScore P₀ τ x‖),
      fun x ↦ τ⁻¹ * (1 - τ) ^ (-(5 : ℝ) / 2) * ‖tildeScore P₀ τ x‖]
    ![2⁻¹ ^ k * Cs, 1 * Ch1, 1 * C3, 1 * Cs]
    ((d : ℝ) ^ ((3 : ℝ) * k / 2) * τ ^ (-(3 : ℝ) * k / 2) * (1 - τ) ^ (-(5 : ℝ) * k / 2))
    (continuous_u1Expr P₀ hτ).norm.aestronglyMeasurable
    (fun _ ↦ norm_nonneg _)
    (fun i ↦ by fin_cases i <;> [exact h1; exact h2; exact h3; exact h4])
    (fun i x ↦ by
      fin_cases i <;>
        exact mul_nonneg (by positivity) (by first | exact norm_nonneg _ |
          exact mul_nonneg (abs_nonneg _) (norm_nonneg _)))
    (fun x ↦ (norm_u1Expr_le_terms P₀ hτ x).trans_eq (by
      simp [Fin.sum_univ_four, mul_assoc])) |>.imp id
    (fun h ↦ h.trans_eq (by simp [Fin.sum_univ_four, C3, mul_assoc]))

/-- `L^k` moment bound for `u₁` (`eq:u1-l2norm-ub-lemma`). -/
theorem moment_u1Flow_le {k : ℕ} (hk : 1 ≤ k) :
    ∃ C > 0, ∀ (d : ℕ) (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
      {τ : ℝ}, τ ∈ Set.Ioo 0 1 →
      ∫ x, ‖u1Expr P₀ τ x‖ ^ k ∂(tildeLaw P₀ τ) ≤
        C * (1 - τ) ^ (-(k : ℝ)) * ((d : ℝ) / (τ * (1 - τ))) ^ ((3 : ℝ) * k / 2) := by
  obtain ⟨C, hC, hpos⟩ := moment_u1Expr_le_pos hk
  refine ⟨C, hC, fun d P₀ _ {τ} hτ ↦ ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hzero : ∀ x : EuclideanSpace ℝ (Fin 0), u1Expr P₀ τ x = 0 :=
      fun x ↦ Subsingleton.elim _ 0
    simp_rw [hzero, norm_zero, zero_pow (by omega : k ≠ 0), integral_zero]
    have h1τ : 0 < 1 - τ := sub_pos.mpr hτ.2
    exact mul_nonneg (mul_nonneg hC.le (Real.rpow_nonneg h1τ.le _))
      (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg 0) (mul_pos hτ.1 h1τ).le) _)
  · have h1τ : 0 < 1 - τ := sub_pos.mpr hτ.2
    have hexp : -(k : ℝ) + -((3 : ℝ) * k / 2) = -(5 : ℝ) * k / 2 := by ring
    have hexp_τ : -(3 : ℝ) * k / 2 = -((3 : ℝ) * k / 2) := by ring
    refine (hpos P₀ hτ hd).2.trans_eq ?_
    rw [div_mul_rpow_eq (Nat.cast_nonneg d) hτ]
    calc C * ((d : ℝ) ^ ((3 : ℝ) * k / 2) * τ ^ (-(3 : ℝ) * k / 2) *
          (1 - τ) ^ (-(5 : ℝ) * k / 2))
        = C * (d : ℝ) ^ ((3 : ℝ) * k / 2) * τ ^ (-((3 : ℝ) * k / 2)) *
          ((1 - τ) ^ (-(k : ℝ)) * (1 - τ) ^ (-((3 : ℝ) * k / 2))) := by
          rw [← Real.rpow_add h1τ, hexp, hexp_τ]; ring
      _ = C * (1 - τ) ^ (-(k : ℝ)) * ((d : ℝ) ^ ((3 : ℝ) * k / 2) *
          τ ^ (-((3 : ℝ) * k / 2)) * (1 - τ) ^ (-((3 : ℝ) * k / 2))) := by ring


/-- High-probability pointwise bound on `‖u₁‖` (`eq:u1-l2norm-high-prob-ub`). -/
theorem norm_u1Expr_le_of_neg_log_density {c : ℝ} (hc : 0 ≤ c) :
    ∃ C > 0, ∀ {d T : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
      [IsProbabilityMeasure P₀] {θ τ : ℝ},
      1 ≤ d → 2 ≤ T → 1 ≤ θ → τ ∈ Set.Ioo 0 1 → (T : ℝ) ^ (-c) ≤ τ →
      ∀ {x : EuclideanSpace ℝ (Fin d)},
      -Real.log (tildeDensity P₀ τ x) ≤ θ * d * Real.log T →
      ‖u1Expr P₀ τ x‖ ≤
        C * (1 - τ)⁻¹ * ((θ * d * Real.log T) / (τ * (1 - τ))) ^ ((3 : ℝ) / 2) := by
  let Cm : ℕ → ℝ := fun m ↦
    (2 * c + 6) ^ ((m : ℝ) / 2) + (1 + (Nat.factorial m : ℝ)) * 8 ^ ((m : ℝ) / 2)
  let Cs : ℝ := √(2 * c + 6) + 2 * √8
  let Cg1 : ℝ := 2⁻¹ * Cm 2 + 2⁻¹ * Cs * Cm 1
  let Ch1 : ℝ := 2⁻¹ * Cm 3 + 2⁻¹ * Cs * Cm 2
  refine ⟨Cs + Ch1 + Cg1 * Cs + 2 * Cs, by positivity,
    fun {d T} P₀ _ {θ τ} hd hT hθ hτ hτ_lb {x} hx ↦ ?_⟩
  have hτ0 : 0 < τ := hτ.1; have h1τ : 0 < 1 - τ := sub_pos.mpr hτ.2
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hlogT : 1 / 2 ≤ Real.log T := by
    have h2 : (2 : ℝ) ≤ T := by exact_mod_cast hT
    linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num) h2]
  set A : ℝ := θ * d * Real.log T
  have hA_ge : 1 / 2 ≤ A := by
    have h1 : 1 ≤ θ * d := by nlinarith
    dsimp only [A]; nlinarith
  have hA_pos : 0 < A := by linarith
  have hA_half : A ^ (1 / 2 : ℝ) ≤ 2 * A ^ ((3 : ℝ) / 2) := by
    calc A ^ (1 / 2 : ℝ) = A ^ (1 / 2 : ℝ) * 1 := (mul_one _).symm
      _ ≤ A ^ (1 / 2 : ℝ) * (2 * A) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hA_pos.le _)
      _ = 2 * (A ^ (1 / 2 : ℝ) * A ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = 2 * A ^ ((3 : ℝ) / 2) := by rw [← Real.rpow_add hA_pos]; norm_num
  have hM : ∀ m, postResMom P₀ τ m x ≤ Cm m * (A ^ ((m : ℝ) / 2) * τ ^ ((m : ℝ) / 2)) := fun m ↦ by
    rw [postResMom_def]
    refine (posterior_sub_smul_pow_le_of_neg_log_density P₀ hd hT hc hθ hτ hτ_lb hx m).trans_eq ?_
    rw [show θ * d * τ * Real.log T = A * τ by dsimp only [A]; ring,
      Real.mul_rpow hA_pos.le hτ0.le]
  have hS : ‖tildeScore P₀ τ x‖ ≤ Cs * (A ^ (1 / 2 : ℝ) * τ ^ (-(1 / 2 : ℝ))) := by
    refine (norm_tildeScore_le_of_neg_log_density P₀ hd hT hc hθ hτ hτ_lb hx).trans_eq ?_
    change Cs * √(A / τ) = Cs * (A ^ (1 / 2 : ℝ) * τ ^ (-(1 / 2 : ℝ)))
    rw [Real.sqrt_eq_rpow, Real.div_rpow hA_pos.le hτ0.le, div_eq_mul_inv,
      ← Real.rpow_neg hτ0.le]
  have hM1 : postResMom P₀ τ 1 x ≤ Cm 1 * (A ^ (1 / 2 : ℝ) * τ ^ (1 / 2 : ℝ)) := by
    simpa only [Nat.cast_one] using hM 1
  have hM2 : postResMom P₀ τ 2 x ≤ Cm 2 * (A * τ) := by
    have h := hM 2
    rw [Nat.cast_ofNat, div_self (by norm_num), Real.rpow_one, Real.rpow_one] at h
    exact h
  have hM3 : postResMom P₀ τ 3 x ≤ Cm 3 * (A ^ ((3 : ℝ) / 2) * τ ^ ((3 : ℝ) / 2)) := by
    simpa only [Nat.cast_ofNat] using hM 3
  have hg1 : |g1Expr P₀ τ x| ≤ Cg1 * (A * τ⁻¹ * (1 - τ)⁻¹) := by
    have ht1 : (2 * τ ^ 2 * (1 - τ))⁻¹ * postResMom P₀ τ 2 x ≤
        2⁻¹ * Cm 2 * (A * τ⁻¹ * (1 - τ)⁻¹) := by
      refine (mul_le_mul_of_nonneg_left hM2 (by positivity)).trans_eq ?_
      field_simp [hτ0.ne', h1τ.ne']
    have ht2 : (2 * τ * (1 - τ))⁻¹ * (‖tildeScore P₀ τ x‖ * postResMom P₀ τ 1 x) ≤
        2⁻¹ * Cs * Cm 1 * (A * τ⁻¹ * (1 - τ)⁻¹) := by
      have hmul := mul_le_mul hS hM1 (postResMom_nonneg P₀ τ 1 x) (by positivity)
      refine (mul_le_mul_of_nonneg_left hmul (by positivity)).trans_eq ?_
      have haa : A ^ (1 / 2 : ℝ) * A ^ (1 / 2 : ℝ) = A := by
        rw [← Real.rpow_add hA_pos]; norm_num
      have hττ : τ ^ (-(1 / 2 : ℝ)) * τ ^ (1 / 2 : ℝ) = 1 := by
        rw [← Real.rpow_add hτ0, neg_add_cancel, Real.rpow_zero]
      calc (2 * τ * (1 - τ))⁻¹ * (Cs * (A ^ (1 / 2 : ℝ) * τ ^ (-(1 / 2 : ℝ))) *
            (Cm 1 * (A ^ (1 / 2 : ℝ) * τ ^ (1 / 2 : ℝ))))
          = 2⁻¹ * Cs * Cm 1 * ((A ^ (1 / 2 : ℝ) * A ^ (1 / 2 : ℝ)) *
              (τ ^ (-(1 / 2 : ℝ)) * τ ^ (1 / 2 : ℝ)) * τ⁻¹ * (1 - τ)⁻¹) := by
            rw [mul_inv, mul_inv]; ring
        _ = 2⁻¹ * Cs * Cm 1 * (A * τ⁻¹ * (1 - τ)⁻¹) := by rw [haa, hττ, mul_one]
    exact (abs_g1Expr_le_terms P₀ hτ x).trans ((add_le_add ht1 ht2).trans_eq (by
      dsimp only [Cg1]; ring))
  have hh1 : ‖h1Expr P₀ τ x‖ ≤
      Ch1 * (A ^ ((3 : ℝ) / 2) * τ ^ (-(1 / 2 : ℝ)) * (1 - τ) ^ (-(3 : ℝ) / 2)) := by
    have hτ_a : τ⁻¹ ^ 2 * τ ^ ((3 : ℝ) / 2) = τ ^ (-(1 / 2 : ℝ)) := by
      rw [inv_pow_eq_rpow_neg hτ0 2, ← Real.rpow_add hτ0]; norm_num
    have hτ_b : τ⁻¹ * (τ ^ (-(1 / 2 : ℝ)) * τ) = τ ^ (-(1 / 2 : ℝ)) := by
      rw [mul_left_comm, inv_mul_cancel₀ hτ0.ne', mul_one]
    have hA_b : A ^ (1 / 2 : ℝ) * A = A ^ ((3 : ℝ) / 2) := by
      conv_rhs => rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.rpow_add hA_pos, Real.rpow_one]
    have h1τ_s : (√(1 - τ))⁻¹ * (1 - τ)⁻¹ = (1 - τ) ^ (-(3 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h1τ.le, ← Real.rpow_neg_one, ← Real.rpow_add h1τ]
      norm_num
    have ht1 : (√(1 - τ))⁻¹ * ((2 * τ ^ 2 * (1 - τ))⁻¹ * postResMom P₀ τ 3 x) ≤
        2⁻¹ * Cm 3 * (A ^ ((3 : ℝ) / 2) * τ ^ (-(1 / 2 : ℝ)) * (1 - τ) ^ (-(3 : ℝ) / 2)) := by
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM3 (by positivity))
        (by positivity)).trans_eq ?_
      calc (√(1 - τ))⁻¹ * ((2 * τ ^ 2 * (1 - τ))⁻¹ *
            (Cm 3 * (A ^ ((3 : ℝ) / 2) * τ ^ ((3 : ℝ) / 2))))
          = 2⁻¹ * Cm 3 * (A ^ ((3 : ℝ) / 2) * (τ⁻¹ ^ 2 * τ ^ ((3 : ℝ) / 2)) *
              ((√(1 - τ))⁻¹ * (1 - τ)⁻¹)) := by
            rw [mul_inv, mul_inv, inv_pow]; ring
        _ = 2⁻¹ * Cm 3 * (A ^ ((3 : ℝ) / 2) * τ ^ (-(1 / 2 : ℝ)) * (1 - τ) ^ (-(3 : ℝ) / 2)) := by
            rw [hτ_a, h1τ_s]
    have ht2 : (√(1 - τ))⁻¹ * ((2 * τ * (1 - τ))⁻¹ *
          (‖tildeScore P₀ τ x‖ * postResMom P₀ τ 2 x)) ≤
        2⁻¹ * Cs * Cm 2 * (A ^ ((3 : ℝ) / 2) * τ ^ (-(1 / 2 : ℝ)) * (1 - τ) ^ (-(3 : ℝ) / 2)) := by
      have hmul := mul_le_mul hS hM2 (postResMom_nonneg P₀ τ 2 x) (by positivity)
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmul (by positivity))
        (by positivity)).trans_eq ?_
      calc (√(1 - τ))⁻¹ * ((2 * τ * (1 - τ))⁻¹ *
            (Cs * (A ^ (1 / 2 : ℝ) * τ ^ (-(1 / 2 : ℝ))) * (Cm 2 * (A * τ))))
          = 2⁻¹ * Cs * Cm 2 * ((A ^ (1 / 2 : ℝ) * A) * (τ⁻¹ * (τ ^ (-(1 / 2 : ℝ)) * τ)) *
              ((√(1 - τ))⁻¹ * (1 - τ)⁻¹)) := by rw [mul_inv, mul_inv]; ring
        _ = 2⁻¹ * Cs * Cm 2 *
              (A ^ ((3 : ℝ) / 2) * τ ^ (-(1 / 2 : ℝ)) * (1 - τ) ^ (-(3 : ℝ) / 2)) := by
            rw [hA_b, hτ_b, h1τ_s]
    exact (norm_h1Expr_le_terms P₀ hτ x).trans (by
      rw [mul_add]; exact (add_le_add ht1 ht2).trans_eq (by dsimp only [Ch1]; ring))
  have hτ_32 : τ⁻¹ * τ ^ (-(1 / 2 : ℝ)) = τ ^ (-(3 : ℝ) / 2) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hτ0]; norm_num
  have h1τ_52 : (1 - τ)⁻¹ * (1 - τ) ^ (-(3 : ℝ) / 2) = (1 - τ) ^ (-(5 : ℝ) / 2) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add h1τ]; norm_num
  have ht1 : (2 * τ * (1 - τ))⁻¹ * (1 - τ) ^ (-(3 : ℝ) / 2) * ‖tildeScore P₀ τ x‖ ≤
      Cs * (A ^ ((3 : ℝ) / 2) * τ ^ (-(3 : ℝ) / 2) * (1 - τ) ^ (-(5 : ℝ) / 2)) := by
    have h1 := mul_le_mul_of_nonneg_left hS (by positivity :
      0 ≤ (2 * τ * (1 - τ))⁻¹ * (1 - τ) ^ (-(3 : ℝ) / 2))
    have h2 : (2 * τ * (1 - τ))⁻¹ * (1 - τ) ^ (-(3 : ℝ) / 2) *
          (Cs * (A ^ (1 / 2 : ℝ) * τ ^ (-(1 / 2 : ℝ)))) =
        (2⁻¹ * Cs) * (A ^ (1 / 2 : ℝ) * τ ^ (-(3 : ℝ) / 2) * (1 - τ) ^ (-(5 : ℝ) / 2)) := by
      calc (2 * τ * (1 - τ))⁻¹ * (1 - τ) ^ (-(3 : ℝ) / 2) *
            (Cs * (A ^ (1 / 2 : ℝ) * τ ^ (-(1 / 2 : ℝ))))
          = (2⁻¹ * Cs) * (A ^ (1 / 2 : ℝ) * (τ⁻¹ * τ ^ (-(1 / 2 : ℝ))) *
              ((1 - τ)⁻¹ * (1 - τ) ^ (-(3 : ℝ) / 2))) := by rw [mul_inv, mul_inv]; ring
        _ = _ := by rw [hτ_32, h1τ_52]
    rw [h2] at h1
    refine h1.trans ?_
    calc (2⁻¹ * Cs) * (A ^ (1 / 2 : ℝ) * τ ^ (-(3 : ℝ) / 2) * (1 - τ) ^ (-(5 : ℝ) / 2))
        ≤ (2⁻¹ * Cs) * ((2 * A ^ ((3 : ℝ) / 2)) * τ ^ (-(3 : ℝ) / 2) *
            (1 - τ) ^ (-(5 : ℝ) / 2)) := by
          gcongr
      _ = Cs * (A ^ ((3 : ℝ) / 2) * τ ^ (-(3 : ℝ) / 2) * (1 - τ) ^ (-(5 : ℝ) / 2)) := by ring
  have ht2 : (τ * (1 - τ))⁻¹ * ‖h1Expr P₀ τ x‖ ≤
      Ch1 * (A ^ ((3 : ℝ) / 2) * τ ^ (-(3 : ℝ) / 2) * (1 - τ) ^ (-(5 : ℝ) / 2)) := by
    refine (mul_le_mul_of_nonneg_left hh1 (by positivity)).trans_eq ?_
    calc (τ * (1 - τ))⁻¹ * (Ch1 * (A ^ ((3 : ℝ) / 2) * τ ^ (-(1 / 2 : ℝ)) *
          (1 - τ) ^ (-(3 : ℝ) / 2)))
        = Ch1 * (A ^ ((3 : ℝ) / 2) * (τ⁻¹ * τ ^ (-(1 / 2 : ℝ))) *
            ((1 - τ)⁻¹ * (1 - τ) ^ (-(3 : ℝ) / 2))) := by rw [mul_inv]; ring
      _ = _ := by rw [hτ_32, h1τ_52]
  have ht3 : (1 - τ) ^ (-(3 : ℝ) / 2) * (|g1Expr P₀ τ x| * ‖tildeScore P₀ τ x‖) ≤
      (Cg1 * Cs) * (A ^ ((3 : ℝ) / 2) * τ ^ (-(3 : ℝ) / 2) * (1 - τ) ^ (-(5 : ℝ) / 2)) := by
    have hmul := mul_le_mul hg1 hS (norm_nonneg _) (by positivity)
    refine (mul_le_mul_of_nonneg_left hmul (Real.rpow_nonneg h1τ.le _)).trans_eq ?_
    have hA32 : A * A ^ (1 / 2 : ℝ) = A ^ ((3 : ℝ) / 2) := by
      conv_rhs => rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hA_pos, Real.rpow_one]
    calc (1 - τ) ^ (-(3 : ℝ) / 2) *
          (Cg1 * (A * τ⁻¹ * (1 - τ)⁻¹) * (Cs * (A ^ (1 / 2 : ℝ) * τ ^ (-(1 / 2 : ℝ)))))
        = (Cg1 * Cs) * ((A * A ^ (1 / 2 : ℝ)) * (τ⁻¹ * τ ^ (-(1 / 2 : ℝ))) *
            ((1 - τ)⁻¹ * (1 - τ) ^ (-(3 : ℝ) / 2))) := by ring
      _ = _ := by rw [hA32, hτ_32, h1τ_52]
  have ht4 : τ⁻¹ * (1 - τ) ^ (-(5 : ℝ) / 2) * ‖tildeScore P₀ τ x‖ ≤
      (2 * Cs) * (A ^ ((3 : ℝ) / 2) * τ ^ (-(3 : ℝ) / 2) * (1 - τ) ^ (-(5 : ℝ) / 2)) := by
    have h1 := mul_le_mul_of_nonneg_left hS (by positivity :
      0 ≤ τ⁻¹ * (1 - τ) ^ (-(5 : ℝ) / 2))
    have h2 : τ⁻¹ * (1 - τ) ^ (-(5 : ℝ) / 2) * (Cs * (A ^ (1 / 2 : ℝ) * τ ^ (-(1 / 2 : ℝ)))) =
        Cs * (A ^ (1 / 2 : ℝ) * τ ^ (-(3 : ℝ) / 2) * (1 - τ) ^ (-(5 : ℝ) / 2)) := by
      calc τ⁻¹ * (1 - τ) ^ (-(5 : ℝ) / 2) * (Cs * (A ^ (1 / 2 : ℝ) * τ ^ (-(1 / 2 : ℝ))))
          = Cs * (A ^ (1 / 2 : ℝ) * (τ⁻¹ * τ ^ (-(1 / 2 : ℝ))) *
              (1 - τ) ^ (-(5 : ℝ) / 2)) := by ring
        _ = _ := by rw [hτ_32]
    rw [h2] at h1
    refine h1.trans ?_
    calc Cs * (A ^ (1 / 2 : ℝ) * τ ^ (-(3 : ℝ) / 2) * (1 - τ) ^ (-(5 : ℝ) / 2))
        ≤ Cs * ((2 * A ^ ((3 : ℝ) / 2)) * τ ^ (-(3 : ℝ) / 2) * (1 - τ) ^ (-(5 : ℝ) / 2)) := by
          gcongr
      _ = (2 * Cs) * (A ^ ((3 : ℝ) / 2) * τ ^ (-(3 : ℝ) / 2) * (1 - τ) ^ (-(5 : ℝ) / 2)) := by
          ring
  refine (norm_u1Expr_le_terms P₀ hτ x).trans ((add_le_add (add_le_add (add_le_add ht1 ht2) ht3)
    ht4).trans_eq ?_)
  rw [div_mul_rpow_eq hA_pos.le hτ]
  have hτ_eq : τ ^ (-(3 : ℝ) / 2) = τ ^ (-((3 : ℝ) / 2)) := by congr 1; ring
  have h1τ_eq : (1 - τ) ^ (-(5 : ℝ) / 2) = (1 - τ)⁻¹ * (1 - τ) ^ (-((3 : ℝ) / 2)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add h1τ]; congr 1; norm_num
  rw [hτ_eq, h1τ_eq]
  ring

end MomentAndHighProbBounds

end

end Papers.arxiv_2410_23285
