module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heather Battey, Nancy Reid, "On the role of
   parametrization in models with a misspecified nuisance component", arXiv:2402.05708,
   https://arxiv.org/abs/2402.05708. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2402_05708.Defs
public import Papers.arxiv_2402_05708.GLMsAndOverstratification
public import TauCeti.Probability.Distributions.Exponential.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Concrete Witnesses for GLMs, Frugal MSM, and Overstratification (`arXiv:2402.05708`)

This module constructs concrete, non-degenerate, standard-Lean-axiom joint non-vacuity witnesses
for the generalized linear model, frugal marginal structural model, and Poisson overstratification
consistency theorems of `Papers.arxiv_2402_05708`.

## Main declarations

- `glmDispersion_witness`: `Fin 2 × Fin 1 × Fin 1` canonical Gaussian GLM witness with misspecified
  dispersion `φ i lam ≠ 1` on `Λ`, strict concavity on open balls, and all hypotheses of
  `glmDispersion_isLocalMOrthogonalPsi_and_consistent`.
- `glmOmitted_normalLinear_witness`: `Fin 2 × Fin 1 × Fin 1` normal linear regression witness with
  orthogonal columns `x = ![1, 1]`, `w = ![1, -1]`, and omitted nuisance `lamStar = 5 ≠ lam₀ = 0`
  instantiating `glmOmitted_normalLinear_consistent_of_orthog`.
- `frugalMSM_witness`: product Gaussian outcome and misspecified propensity-score witness
  instantiating `frugalMSM_consistent`.
- `overstrat_witness`: `Fin 2 × Fin 1 × Fin 1` Poisson overstratification witness (`K = Real.exp`,
  `X = ![1, 1]`, `W = ![1, -1]`, `ψStar = 1`) instantiating `overstrat_consistent_at_zero_nuisance`
  and `strictConcaveOn_integral_overstratLogLik`.
-/

namespace Papers.arxiv_2402_05708

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal RealInnerProductSpace InnerProductSpace Matrix

public section

section GLMHelpers

private noncomputable def glmCoordCLM {ι : Type*} (i : ι) : EuclideanSpace ℝ ι →L[ℝ] ℝ where
  toFun v := v i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := PiLp.continuous_apply 2 _ i

private lemma glmCoordCLM_apply {ι : Type*} (i : ι) (v : EuclideanSpace ℝ ι) :
    glmCoordCLM i v = v i :=
  rfl

private lemma glm_fin1_euclidean_eq_single (v : EuclideanSpace ℝ (Fin 1)) :
    v = EuclideanSpace.single 0 (v 0) := by
  ext i; fin_cases i; simp [EuclideanSpace.single]

private lemma glm_strictlyConcaveOn_of_1d_strictConcave {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s : Set E} (hs : Convex ℝ s) {f : E → ℝ} {g : ℝ → ℝ} {c : E → ℝ}
    (hc_aff : ∀ x y a b, a + b = 1 → c (a • x + b • y) = a * c x + b * c y)
    (hc_inj : InjOn c s) (hfg : ∀ x ∈ s, f x = g (c x))
    (hg : StrictConcaveOn ℝ (c '' s) g) :
    StrictConcaveOn ℝ s f := by
  refine ⟨hs, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hmem : a • x + b • y ∈ s := hs hx hy ha.le hb.le hab
  have hc_ne : c x ≠ c y := fun h ↦ hxy (hc_inj hx hy h)
  rw [hfg x hx, hfg y hy, hfg _ hmem, hc_aff x y a b hab]
  simpa [smul_eq_mul] using hg.2 ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ hc_ne ha hb hab

private lemma glm_strictConcaveOn_neg_quad_1d (s : Set ℝ) (hs : Convex ℝ s) {a : ℝ} (ha : 0 < a)
    (b c : ℝ) : StrictConcaveOn ℝ s (fun x : ℝ ↦ -a * (x - b) ^ 2 + c) := by
  refine ⟨hs, fun x _ y _ hxy u v hu hv huv ↦ ?_⟩
  have hu' : u = 1 - v := eq_sub_of_add_eq huv
  subst hu'
  have hid : (-a * (((1 - v) • x + v • y) - b) ^ 2 + c) -
      ((1 - v) • (-a * (x - b) ^ 2 + c) + v • (-a * (y - b) ^ 2 + c)) =
      a * (1 - v) * v * (x - y) ^ 2 := by
    simp only [smul_eq_mul]; ring
  have hdiff : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hpos : 0 < a * (1 - v) * v * (x - y) ^ 2 := by positivity
  linarith

private lemma glm_strictConcaveOn_neg_quad_2d {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {s₁ : Set E₁} {s₂ : Set E₂} (hs₁ : Convex ℝ s₁) (hs₂ : Convex ℝ s₂)
    {f₁ : E₁ → ℝ} {f₂ : E₂ → ℝ} (hf₁ : StrictConcaveOn ℝ s₁ f₁)
    (hf₂ : StrictConcaveOn ℝ s₂ f₂) (c : ℝ) :
    StrictConcaveOn ℝ (s₁ ×ˢ s₂) (fun p : E₁ × E₂ ↦ f₁ p.1 + f₂ p.2 + c) := by
  refine ⟨hs₁.prod hs₂, fun p₁ hp₁ p₂ hp₂ hp a b ha hb hab ↦ ?_⟩
  have hle1 : a * f₁ p₁.1 + b * f₁ p₂.1 ≤ f₁ (a • p₁.1 + b • p₂.1) := by
    simpa [smul_eq_mul] using hf₁.concaveOn.2 hp₁.1 hp₂.1 ha.le hb.le hab
  have hle2 : a * f₂ p₁.2 + b * f₂ p₂.2 ≤ f₂ (a • p₁.2 + b • p₂.2) := by
    simpa [smul_eq_mul] using hf₂.concaveOn.2 hp₁.2 hp₂.2 ha.le hb.le hab
  have hC : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
  have hlt : a * (f₁ p₁.1 + f₂ p₁.2) + b * (f₁ p₂.1 + f₂ p₂.2) <
      f₁ (a • p₁.1 + b • p₂.1) + f₂ (a • p₁.2 + b • p₂.2) := by
    by_cases h1 : p₁.1 = p₂.1
    · have h2 : p₁.2 ≠ p₂.2 := fun h ↦ hp (Prod.ext h1 h)
      have hlt2 := hf₂.2 hp₁.2 hp₂.2 h2 ha hb hab
      simp only [smul_eq_mul] at hlt2
      linarith
    · have hlt1 := hf₁.2 hp₁.1 hp₂.1 h1 ha hb hab
      simp only [smul_eq_mul] at hlt1
      linarith
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
  linarith

private lemma glm_pi_gaussian_eval_integrable {n : Type*} [Fintype n] (m : n → ℝ) (v : ℝ≥0)
    (i : n) :
    Integrable (fun y : n → ℝ ↦ y i) (Measure.pi fun j ↦ gaussianReal (m j) v) := by
  have hmp := measurePreserving_eval (fun j ↦ gaussianReal (m j) v) i
  have hid : Integrable (fun x : ℝ ↦ x) (gaussianReal (m i) v) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  exact (hmp.integrable_comp hid.aestronglyMeasurable).mpr hid

private lemma glm_pi_gaussian_eval_integral {n : Type*} [Fintype n] (m : n → ℝ) (v : ℝ≥0)
    (i : n) :
    ∫ y : n → ℝ, y i ∂(Measure.pi fun j ↦ gaussianReal (m j) v) = m i := by
  have hmp := (measurePreserving_eval (fun j ↦ gaussianReal (m j) v) i).map_eq
  have hi : ∫ y : n → ℝ, y i ∂(Measure.pi fun j ↦ gaussianReal (m j) v) =
      ∫ x : ℝ, id x ∂gaussianReal (m i) v := by
    rw [← hmp]
    exact (integral_map (measurable_pi_apply i : Measurable (fun y : n → ℝ ↦ y i)).aemeasurable
      measurable_id.aestronglyMeasurable).symm
  exact hi.trans integral_id_gaussianReal

end GLMHelpers

/-! ### 1. Misspecified dispersion in GLMs (`glmDispersion_witness`) -/

section GLMDispersionWitness

private lemma strictConcaveOn_glmDispersion_quad :
    StrictConcaveOn ℝ (Metric.ball (1 : ℝ) (1 / 2) ×ˢ Metric.ball (2 : ℝ) (1 / 2))
      (fun p : ℝ × ℝ ↦
        3 * p.2 * (p.1 - p.1 ^ 2 / 2) - (p.2 - 17 / 6) ^ 2 / 2 - (2 * p.2 - 17 / 6) ^ 2 / 2) := by
  let Q : ℝ × ℝ → ℝ := fun p ↦
    3 * p.2 * (p.1 - p.1 ^ 2 / 2) - (p.2 - 17 / 6) ^ 2 / 2 - (2 * p.2 - 17 / 6) ^ 2 / 2
  refine ⟨(convex_ball 1 (1 / 2)).prod (convex_ball 2 (1 / 2)),
    fun p₁ hp₁ p₂ hp₂ hp a b ha hb hab ↦ ?_⟩
  have ha' : a = 1 - b := eq_sub_of_add_eq hab
  subst ha'
  have hu₁ : |p₁.1 - 1| < 1 / 2 := Real.dist_eq p₁.1 1 ▸ Metric.mem_ball.mp hp₁.1
  have hu₂ : |p₂.1 - 1| < 1 / 2 := Real.dist_eq p₂.1 1 ▸ Metric.mem_ball.mp hp₂.1
  have hv₁ : 3 / 2 < p₁.2 := by
    have := Real.dist_eq p₁.2 2 ▸ Metric.mem_ball.mp hp₁.2; linarith [abs_lt.mp this]
  have hv₂ : 3 / 2 < p₂.2 := by
    have := Real.dist_eq p₂.2 2 ▸ Metric.mem_ball.mp hp₂.2; linarith [abs_lt.mp this]
  set u := (1 - b) * p₁.1 + b * p₂.1
  set du := p₁.1 - p₂.1
  set dv := p₁.2 - p₂.2
  set w := b * p₁.2 + (1 - b) * p₂.2
  have hdiff : Q ((1 - b) • p₁ + b • p₂) - ((1 - b) • Q p₁ + b • Q p₂) =
      b * (1 - b) * ((3 / 2) * w * du ^ 2 + 3 * (u - 1) * du * dv + (5 / 2) * dv ^ 2) := by
    simp only [Q, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul, u, du,
      dv, w]
    ring
  have hsq : (3 / 2) * w * du ^ 2 + 3 * (u - 1) * du * dv + (5 / 2) * dv ^ 2 =
      (5 / 2) * (dv + (3 / 5) * (u - 1) * du) ^ 2 +
        ((3 / 2) * w - (9 / 10) * (u - 1) ^ 2) * du ^ 2 := by ring
  have hw : 3 / 2 < w := by
    have h1 : 0 < b * (p₁.2 - 3 / 2) := mul_pos hb (sub_pos.mpr hv₁)
    have h2 : 0 < (1 - b) * (p₂.2 - 3 / 2) := mul_pos ha (sub_pos.mpr hv₂)
    dsimp [w]; linarith
  have hu_bnd : |u - 1| < 1 / 2 := by
    have h1 := abs_lt.mp hu₁; have h2 := abs_lt.mp hu₂
    rw [abs_lt]; constructor <;> nlinarith
  have hu_sq : (u - 1) ^ 2 < 1 / 4 := by
    nlinarith [abs_lt.mp hu_bnd]
  have hcoeff : 0 < (3 / 2) * w - (9 / 10) * (u - 1) ^ 2 := by linarith
  have hpos_form : 0 < (3 / 2) * w * du ^ 2 + 3 * (u - 1) * du * dv + (5 / 2) * dv ^ 2 := by
    rw [hsq]
    have hsq_nn : 0 ≤ (5 / 2) * (dv + (3 / 5) * (u - 1) * du) ^ 2 := by positivity
    by_cases hdu : du = 0
    · have hdv : dv ≠ 0 := fun hdv0 ↦ hp (Prod.ext (sub_eq_zero.mp hdu) (sub_eq_zero.mp hdv0))
      rw [hdu]; simp only [mul_zero, add_zero, zero_pow two_ne_zero]
      exact mul_pos (by norm_num) (sq_pos_iff.mpr hdv)
    · have h1 : 0 < ((3 / 2) * w - (9 / 10) * (u - 1) ^ 2) * du ^ 2 :=
        mul_pos hcoeff (sq_pos_iff.mpr hdu)
      linarith
  have hprod_pos : 0 < b * (1 - b) *
      ((3 / 2) * w * du ^ 2 + 3 * (u - 1) * du * dv + (5 / 2) * dv ^ 2) :=
    mul_pos (mul_pos hb ha) hpos_form
  change (1 - b) • Q p₁ + b • Q p₂ < Q ((1 - b) • p₁ + b • p₂)
  linarith

/-- Concrete `Fin 2 × Fin 1 × Fin 1` Gaussian GLM witness with misspecified heterogeneous
dispersion `φ i lam = ((i + 1) * lam 0)⁻¹` (`φ 0 lam₀ = 1 / 2 ≠ 1`, `φ 1 lam₀ = 1 / 4 ≠ 1`)
instantiating all hypotheses of `glmDispersion_isLocalMOrthogonalPsi_and_consistent`. -/
theorem glmDispersion_witness :
    let x : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 1
    let K : ℝ → ℝ := fun ζ ↦ ζ ^ 2 / 2
    let h : ℝ → ℝ → ℝ := fun _ φv ↦ -(φv⁻¹ - 17 / 6) ^ 2 / 2
    let φ : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun i lam ↦ ((if i = 0 then (1 : ℝ) else 2) * lam 0)⁻¹
    let ψStar : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let lam₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 2
    let Ψ : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball ψStar (1 / 2)
    let Λ : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball lam₀ (1 / 2)
    let μ : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ gaussianReal 1 1
    IsProbabilityMeasure μ ∧
      (∀ lam ∈ Λ, ∀ i : Fin 2, φ i lam ≠ 1) ∧
      StrictConcaveOn ℝ (Ψ ×ˢ Λ)
        (fun p' : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
          ∫ y, glmDispersionLogLik x K h φ p'.1 p'.2 y ∂μ) ∧
      IsScoreLimit μ (glmDispersionLogLik x K h φ) Ψ Λ ψStar lam₀ ∧
      IsLocalMOrthogonalPsi μ (glmDispersionLogLik x K h φ) ψStar Λ ∧
      (∀ lam : EuclideanSpace ℝ (Fin 1),
        expectedScorePsi μ (glmDispersionLogLik x K h φ) ψStar lam = 0) := by
  intro x K h φ ψStar lam₀ Ψ Λ μ
  have hprob : IsProbabilityMeasure μ := inferInstance
  have hy : ∀ i : Fin 2, Integrable (fun y : Fin 2 → ℝ ↦ y i) μ :=
    fun i ↦ glm_pi_gaussian_eval_integrable (fun _ ↦ 1) 1 i
  have hy_val : ∀ i : Fin 2, ∫ y : Fin 2 → ℝ, y i ∂μ = 1 :=
    fun i ↦ glm_pi_gaussian_eval_integral (fun _ ↦ 1) 1 i
  have hK_diff : Differentiable ℝ K := by dsimp [K]; fun_prop
  have hK_deriv : ∀ ζ : ℝ, deriv K ζ = ζ := fun ζ ↦
    ((((hasDerivAt_id ζ).fun_pow 2).div_const 2).congr_deriv (by simp)).deriv
  have hmean : ∀ i : Fin 2, ∫ y, y i ∂μ = deriv K (∑ j : Fin 1, x i j * ψStar j) := by
    intro i; rw [hy_val i]; simp [x, ψStar, hK_deriv]
  have hΛ_bnd : ∀ lam ∈ Λ, 3 / 2 < lam 0 ∧ lam 0 < 5 / 2 := by
    intro lam hlam
    have hnorm : ‖lam - lam₀‖ < 1 / 2 := Metric.mem_ball.mp hlam
    have hcoord : |lam 0 - 2| < 1 / 2 := by
      have hle := PiLp.norm_apply_le (lam - lam₀) 0
      simp only [PiLp.sub_apply, Real.norm_eq_abs, lam₀, PiLp.single_apply, Fin.isValue] at hle
      exact lt_of_le_of_lt hle hnorm
    exact ⟨by linarith [abs_lt.mp hcoord], by linarith [abs_lt.mp hcoord]⟩
  have hφ_ne : ∀ lam ∈ Λ, ∀ i : Fin 2, φ i lam ≠ 0 := by
    intro lam hlam i
    have h32 := (hΛ_bnd lam hlam).1
    dsimp [φ]; fin_cases i <;> simp <;> linarith
  have hφ_ne1 : ∀ lam ∈ Λ, ∀ i : Fin 2, φ i lam ≠ 1 := by
    intro lam hlam i
    obtain ⟨hlo, hhi⟩ := hΛ_bnd lam hlam
    dsimp [φ]; fin_cases i
    · simp only [Fin.isValue]; rw [ite_eq_left_iff.mpr (by decide), one_mul]
      intro hinv; have := inv_eq_one.mp hinv; linarith
    · simp only [Fin.isValue]; rw [ite_eq_right_iff.mpr (by decide)]
      intro hinv; have := inv_eq_one.mp hinv; linarith
  have hφ_diff : ∀ lam ∈ Λ, ∀ i : Fin 2, DifferentiableAt ℝ (φ i) lam := by
    intro lam hlam i
    have h32 := (hΛ_bnd lam hlam).1
    have h0 : (if i = 0 then (1 : ℝ) else 2) * lam 0 ≠ 0 := by
      fin_cases i <;> simp <;> linarith
    exact (((glmCoordCLM 0).differentiableAt.const_mul _)).inv h0
  have hh₀ : Integrable (fun y : Fin 2 → ℝ ↦ ∑ i : Fin 2, h (y i) (φ i lam₀)) μ := by
    have hconst : (fun y : Fin 2 → ℝ ↦ ∑ i : Fin 2, h (y i) (φ i lam₀)) =
        fun _ ↦ ∑ i : Fin 2, -( (φ i lam₀)⁻¹ - 17 / 6 ) ^ 2 / 2 := rfl
    rw [hconst]
    exact integrable_const _
  have hobj_eq : ∀ ψ : EuclideanSpace ℝ (Fin 1), ∀ lam : EuclideanSpace ℝ (Fin 1),
      (∫ y, glmDispersionLogLik x K h φ ψ lam y ∂μ) =
        ((if lam 0 = 0 then 0 else 3 * lam 0) * (ψ 0 - ψ 0 ^ 2 / 2) -
          ((if lam 0 = 0 then 0 else lam 0) - 17 / 6) ^ 2 / 2 -
          ((if lam 0 = 0 then 0 else 2 * lam 0) - 17 / 6) ^ 2 / 2) := by
    intro ψ lam
    have hcongr : (fun y : Fin 2 → ℝ ↦ glmDispersionLogLik x K h φ ψ lam y) =
        fun y ↦ (φ 0 lam)⁻¹ * (y 0 * ψ 0 - ψ 0 ^ 2 / 2) +
          (φ 1 lam)⁻¹ * (y 1 * ψ 0 - ψ 0 ^ 2 / 2) +
          (h (y 0) (φ 0 lam) + h (y 1) (φ 1 lam)) := by
      ext y; simp only [glmDispersionLogLik_apply, Fin.sum_univ_two, Fin.sum_univ_one, x, K,
        one_mul]
    rw [hcongr]
    have hi0 : Integrable (fun y : Fin 2 → ℝ ↦ (φ 0 lam)⁻¹ * (y 0 * ψ 0 - ψ 0 ^ 2 / 2)) μ :=
      (((hy 0).mul_const _).sub (integrable_const _)).const_mul _
    have hi1 : Integrable (fun y : Fin 2 → ℝ ↦ (φ 1 lam)⁻¹ * (y 1 * ψ 0 - ψ 0 ^ 2 / 2)) μ :=
      (((hy 1).mul_const _).sub (integrable_const _)).const_mul _
    have hic : Integrable (fun y : Fin 2 → ℝ ↦ h (y 0) (φ 0 lam) + h (y 1) (φ 1 lam)) μ := by
      change Integrable (fun _ : Fin 2 → ℝ ↦ -((φ 0 lam)⁻¹ - 17 / 6) ^ 2 / 2 +
        -((φ 1 lam)⁻¹ - 17 / 6) ^ 2 / 2) μ
      exact integrable_const _
    rw [integral_add (f := fun y : Fin 2 → ℝ ↦ (φ 0 lam)⁻¹ * (y 0 * ψ 0 - ψ 0 ^ 2 / 2) +
          (φ 1 lam)⁻¹ * (y 1 * ψ 0 - ψ 0 ^ 2 / 2))
        (g := fun y : Fin 2 → ℝ ↦ h (y 0) (φ 0 lam) + h (y 1) (φ 1 lam)) (hi0.add hi1) hic,
      integral_add (f := fun y : Fin 2 → ℝ ↦ (φ 0 lam)⁻¹ * (y 0 * ψ 0 - ψ 0 ^ 2 / 2))
        (g := fun y : Fin 2 → ℝ ↦ (φ 1 lam)⁻¹ * (y 1 * ψ 0 - ψ 0 ^ 2 / 2)) hi0 hi1,
      integral_const_mul, integral_const_mul,
      integral_sub (f := fun y : Fin 2 → ℝ ↦ y 0 * ψ 0) (g := fun _ ↦ ψ 0 ^ 2 / 2)
        ((hy 0).mul_const _) (integrable_const _),
      integral_sub (f := fun y : Fin 2 → ℝ ↦ y 1 * ψ 0) (g := fun _ ↦ ψ 0 ^ 2 / 2)
        ((hy 1).mul_const _) (integrable_const _),
      integral_mul_const, integral_mul_const, hy_val 0, hy_val 1, integral_const,
      Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
    simp only [h, φ, Fin.isValue, ↓reduceIte, one_mul, one_ne_zero, inv_inv]
    by_cases h0 : lam 0 = 0 <;> simp [h0] <;> ring
  have hstrict : StrictConcaveOn ℝ (Ψ ×ˢ Λ)
      (fun p' : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        ∫ y, glmDispersionLogLik x K h φ p'.1 p'.2 y ∂μ) := by
    refine ⟨(convex_ball _ _).prod (convex_ball _ _), fun p₁ hp₁ p₂ hp₂ hp a b ha hb hab ↦ ?_⟩
    have hmem : a • p₁ + b • p₂ ∈ Ψ ×ˢ Λ :=
      ((convex_ball _ _).prod (convex_ball _ _)) hp₁ hp₂ ha.le hb.le hab
    have hcoord_mem : ∀ p' ∈ Ψ ×ˢ Λ,
        (p'.1 0, p'.2 0) ∈ Metric.ball (1 : ℝ) (1 / 2) ×ˢ Metric.ball (2 : ℝ) (1 / 2) := by
      intro p' hp'
      refine ⟨Metric.mem_ball.mpr ?_, Metric.mem_ball.mpr ?_⟩
      · have hle := PiLp.norm_apply_le (p'.1 - ψStar) 0
        simpa [Real.dist_eq, ψStar] using lt_of_le_of_lt hle (Metric.mem_ball.mp hp'.1)
      · have hle := PiLp.norm_apply_le (p'.2 - lam₀) 0
        simpa [Real.dist_eq, lam₀] using lt_of_le_of_lt hle (Metric.mem_ball.mp hp'.2)
    have hobj_on : ∀ p' ∈ Ψ ×ˢ Λ,
        (∫ y, glmDispersionLogLik x K h φ p'.1 p'.2 y ∂μ) =
          3 * p'.2 0 * (p'.1 0 - p'.1 0 ^ 2 / 2) - (p'.2 0 - 17 / 6) ^ 2 / 2 -
            (2 * p'.2 0 - 17 / 6) ^ 2 / 2 := by
      intro p' hp'
      have hl0 : p'.2 0 ≠ 0 := by linarith [(hΛ_bnd p'.2 hp'.2).1]
      rw [hobj_eq p'.1 p'.2, ite_eq_right_iff.mpr (fun h ↦ (hl0 h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (hl0 h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (hl0 h).elim)]
    have hc_ne : (p₁.1 0, p₁.2 0) ≠ (p₂.1 0, p₂.2 0) := fun heq ↦ by
      have hf : p₁.1 0 = p₂.1 0 := congrArg Prod.fst heq
      have hs : p₁.2 0 = p₂.2 0 := congrArg Prod.snd heq
      exact hp (Prod.ext
        (by rw [glm_fin1_euclidean_eq_single p₁.1, glm_fin1_euclidean_eq_single p₂.1, hf])
        (by rw [glm_fin1_euclidean_eq_single p₁.2, glm_fin1_euclidean_eq_single p₂.2, hs]))
    change a • (∫ y, glmDispersionLogLik x K h φ p₁.1 p₁.2 y ∂μ) +
        b • (∫ y, glmDispersionLogLik x K h φ p₂.1 p₂.2 y ∂μ) <
      ∫ y, glmDispersionLogLik x K h φ (a • p₁ + b • p₂).1 (a • p₁ + b • p₂).2 y ∂μ
    rw [hobj_on p₁ hp₁, hobj_on p₂ hp₂, hobj_on (a • p₁ + b • p₂) hmem]
    simpa [smul_eq_mul] using
      strictConcaveOn_glmDispersion_quad.2 (hcoord_mem p₁ hp₁) (hcoord_mem p₂ hp₂) hc_ne ha hb hab
  have hlim : IsScoreLimit μ (glmDispersionLogLik x K h φ) Ψ Λ ψStar lam₀ := by
    rw [isScoreLimit_iff]
    refine ⟨Metric.mem_ball_self (by norm_num), Metric.mem_ball_self (by norm_num), ?_, ?_⟩
    · rw [glmDispersion_expectedScorePsi x K h φ ψStar lam₀ hy (fun _ ↦ hK_diff.differentiableAt)]
      simp [hmean]
    · have hpt : ∀ y : Fin 2 → ℝ,
          fderiv ℝ (fun lam' ↦ glmDispersionLogLik x K h φ ψStar lam' y) lam₀ =
            (y 0 + 2 * y 1 - 3) • glmCoordCLM 0 := by
        intro y
        have hev : (fun lam' : EuclideanSpace ℝ (Fin 1) ↦
              glmDispersionLogLik x K h φ ψStar lam' y) =ᶠ[𝓝 lam₀]
            fun lam' ↦ glmCoordCLM 0 lam' * (y 0 - 1 / 2) +
              (2 * glmCoordCLM 0 lam') * (y 1 - 1 / 2) -
              (glmCoordCLM 0 lam' - 17 / 6) ^ 2 / 2 -
              (2 * glmCoordCLM 0 lam' - 17 / 6) ^ 2 / 2 := by
          filter_upwards [(Metric.isOpen_ball : IsOpen Λ).mem_nhds
            (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))] with lam' _
          simp only [glmDispersionLogLik_apply, Fin.sum_univ_two, Fin.sum_univ_one, x, K, h, φ,
            ψStar, PiLp.single_apply, Fin.isValue, ↓reduceIte, one_mul, one_pow,
            one_ne_zero, inv_inv, glmCoordCLM_apply]
          ring
        have hcoord : HasFDerivAt (fun lam' : EuclideanSpace ℝ (Fin 1) ↦ glmCoordCLM 0 lam')
            (glmCoordCLM 0) lam₀ := (glmCoordCLM 0).hasFDerivAt
        have hd1 : HasFDerivAt (fun lam' ↦ glmCoordCLM 0 lam' * (y 0 - 1 / 2))
            ((y 0 - 1 / 2) • glmCoordCLM 0) lam₀ := by
          simpa [smul_eq_mul, mul_comm] using hcoord.mul_const (y 0 - 1 / 2)
        have hd2 : HasFDerivAt (fun lam' ↦ (2 * glmCoordCLM 0 lam') * (y 1 - 1 / 2))
            ((2 * (y 1 - 1 / 2)) • glmCoordCLM 0) lam₀ := by
          have := (hcoord.const_mul 2).mul_const (y 1 - 1 / 2)
          refine this.congr_fderiv ?_
          ext v; simp [smul_eq_mul]; ring
        have hd3 : HasFDerivAt (fun lam' ↦ (glmCoordCLM 0 lam' - 17 / 6) ^ 2 / 2)
            ((-5 / 6 : ℝ) • glmCoordCLM 0) lam₀ := by
          have hlin : HasFDerivAt (fun lam' ↦ glmCoordCLM 0 lam' - 17 / 6)
              (glmCoordCLM 0) lam₀ :=
            hcoord.sub_const _
          have hsq := (hlin.pow 2).const_mul (1 / 2 : ℝ)
          have hlam0 : glmCoordCLM 0 lam₀ = 2 := by simp [glmCoordCLM_apply, lam₀]
          refine hsq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ by ring)
            |>.congr_fderiv ?_
          ext v; simp [hlam0, smul_eq_mul]; ring
        have hd4 : HasFDerivAt (fun lam' ↦ (2 * glmCoordCLM 0 lam' - 17 / 6) ^ 2 / 2)
            ((7 / 3 : ℝ) • glmCoordCLM 0) lam₀ := by
          have hlin : HasFDerivAt (fun lam' ↦ 2 * glmCoordCLM 0 lam' - 17 / 6)
              ((2 : ℝ) • glmCoordCLM 0) lam₀ :=
            (hcoord.const_mul 2).sub_const _
          have hsq := (hlin.pow 2).const_mul (1 / 2 : ℝ)
          have hlam0 : glmCoordCLM 0 lam₀ = 2 := by simp [glmCoordCLM_apply, lam₀]
          refine hsq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ by ring)
            |>.congr_fderiv ?_
          ext v; simp [hlam0, smul_eq_mul]; ring
        have htot := (((hd1.add hd2).sub hd3).sub hd4).congr_of_eventuallyEq hev
        rw [htot.fderiv]
        ext v; simp [smul_eq_mul]; ring
      rw [expectedScoreLambda_def]
      simp_rw [hpt]
      rw [integral_smul_const,
        integral_sub (f := fun y : Fin 2 → ℝ ↦ y 0 + 2 * y 1) (g := fun _ ↦ 3)
          ((hy 0).add ((hy 1).const_mul 2)) (integrable_const 3),
        integral_add (f := fun y : Fin 2 → ℝ ↦ y 0) (g := fun y : Fin 2 → ℝ ↦ 2 * y 1)
          (hy 0) ((hy 1).const_mul 2),
        integral_const_mul, hy_val 0, hy_val 1, integral_const,
        Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
      have hzero : (1 : ℝ) + 2 * 1 - 3 = 0 := by norm_num
      rw [hzero, zero_smul]
  obtain ⟨horth, hunbiased, _⟩ := glmDispersion_isLocalMOrthogonalPsi_and_consistent x K h φ hy
    hmean hK_diff hφ_ne hφ_diff hh₀ hstrict hlim (Metric.mem_ball_self (by norm_num))
  exact ⟨hprob, hφ_ne1, hstrict, hlim, horth, hunbiased⟩

end GLMDispersionWitness

/-! ### 2. Omitted-covariate orthogonal linear GLM (`glmOmitted_normalLinear_witness`) -/

section GLMOmittedWitness

/-- Concrete `Fin 2 × Fin 1 × Fin 1` normal linear regression witness with orthogonal columns
`x = ![1, 1]`, `w = ![1, -1]`, true parameters `(ψStar, lamStar) = (3, 5)`, and misspecified
omitted-nuisance limit `lam₀ = 0`, instantiating `glmOmitted_normalLinear_consistent_of_orthog`. -/
theorem glmOmitted_normalLinear_witness :
    let x : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 1
    let w : Fin 2 → Fin 1 → ℝ := fun i _ ↦ if i = 0 then 1 else -1
    let h : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let ψStar : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 3
    let _lamStar : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 5
    let lam₀ : EuclideanSpace ℝ (Fin 1) := 0
    let μ : Measure (Fin 2 → ℝ) :=
      Measure.pi fun i : Fin 2 ↦ gaussianReal (if i = 0 then 8 else -2) 1
    IsProbabilityMeasure μ ∧
      (∀ (j k : Fin 1), ∑ i : Fin 2, x i j * w i k = 0) ∧
      StrictConcaveOn ℝ Set.univ
        (fun ψ' : EuclideanSpace ℝ (Fin 1) ↦
          ∫ y, glmOmittedLogLik x (fun ζ ↦ ζ ^ 2 / 2) 1 h ψ' lam₀ y ∂μ) ∧
      expectedScorePsi μ (glmOmittedLogLik x (fun ζ ↦ ζ ^ 2 / 2) 1 h) ψStar lam₀ = 0 ∧
      IsLocalMOrthogonalPsi μ (glmFullLogLik x w (fun ζ ↦ ζ ^ 2 / 2) 1 h) ψStar Set.univ ∧
      (∀ lam : EuclideanSpace ℝ (Fin 1),
        expectedScorePsi μ (glmOmittedLogLik x (fun ζ ↦ ζ ^ 2 / 2) 1 h) ψStar lam = 0) := by
  intro x w h ψStar _lamStar lam₀ μ
  have hprob : IsProbabilityMeasure μ := inferInstance
  have horth_col : ∀ (j k : Fin 1), ∑ i : Fin 2, x i j * w i k = 0 := fun j k ↦ by
    fin_cases j; fin_cases k; simp [x, w, Fin.sum_univ_two]
  have hy : ∀ i : Fin 2, Integrable (fun y : Fin 2 → ℝ ↦ y i) μ :=
    fun i ↦ glm_pi_gaussian_eval_integrable (fun i ↦ if i = 0 then 8 else -2) 1 i
  have hy_val : ∀ i : Fin 2, ∫ y : Fin 2 → ℝ, y i ∂μ = if i = 0 then 8 else -2 :=
    fun i ↦ glm_pi_gaussian_eval_integral (fun i ↦ if i = 0 then 8 else -2) 1 i
  have hmean : ∀ i : Fin 2, ∫ y, y i ∂μ =
      (∑ j : Fin 1, x i j * ψStar j) + ∑ k : Fin 1, w i k * _lamStar k := fun i ↦ by
    rw [hy_val i]; fin_cases i <;> simp [x, w, ψStar, _lamStar] <;> norm_num
  have hh : Integrable (fun y : Fin 2 → ℝ ↦ ∑ i : Fin 2, h (y i) 1) μ := by
    have h0 : (fun y : Fin 2 → ℝ ↦ ∑ i : Fin 2, h (y i) 1) = fun _ ↦ 0 := funext fun y ↦ by
      simp [h]
    rw [h0]; exact integrable_zero _ _ _
  have hstrict : StrictConcaveOn ℝ Set.univ
      (fun ψ' : EuclideanSpace ℝ (Fin 1) ↦
        ∫ y, glmOmittedLogLik x (fun ζ ↦ ζ ^ 2 / 2) 1 h ψ' lam₀ y ∂μ) := by
    have hobj : ∀ ψ' : EuclideanSpace ℝ (Fin 1),
        (∫ y, glmOmittedLogLik x (fun ζ ↦ ζ ^ 2 / 2) 1 h ψ' lam₀ y ∂μ) =
          -(ψ' 0 - 3) ^ 2 + 9 := by
      intro ψ'
      have heq : (fun y : Fin 2 → ℝ ↦ glmOmittedLogLik x (fun ζ ↦ ζ ^ 2 / 2) 1 h ψ' lam₀ y) =
          fun y ↦ (y 0 * ψ' 0 - ψ' 0 ^ 2 / 2) + (y 1 * ψ' 0 - ψ' 0 ^ 2 / 2) := by
        ext y; simp [glmOmittedLogLik_apply, Fin.sum_univ_two, x, h]; ring
      have hi0 : Integrable (fun y : Fin 2 → ℝ ↦ y 0 * ψ' 0 - ψ' 0 ^ 2 / 2) μ :=
        ((hy 0).mul_const _).sub (integrable_const _)
      have hi1 : Integrable (fun y : Fin 2 → ℝ ↦ y 1 * ψ' 0 - ψ' 0 ^ 2 / 2) μ :=
        ((hy 1).mul_const _).sub (integrable_const _)
      rw [heq, integral_add (f := fun y : Fin 2 → ℝ ↦ y 0 * ψ' 0 - ψ' 0 ^ 2 / 2)
          (g := fun y : Fin 2 → ℝ ↦ y 1 * ψ' 0 - ψ' 0 ^ 2 / 2) hi0 hi1,
        integral_sub (f := fun y : Fin 2 → ℝ ↦ y 0 * ψ' 0) (g := fun _ ↦ ψ' 0 ^ 2 / 2)
          ((hy 0).mul_const _) (integrable_const _),
        integral_sub (f := fun y : Fin 2 → ℝ ↦ y 1 * ψ' 0) (g := fun _ ↦ ψ' 0 ^ 2 / 2)
          ((hy 1).mul_const _) (integrable_const _),
        integral_mul_const, integral_mul_const, hy_val 0, hy_val 1, integral_const]
      simp; ring
    have hc_img : (fun ψ' : EuclideanSpace ℝ (Fin 1) ↦ ψ' 0) '' Set.univ = Set.univ := by
      ext r; exact ⟨fun _ ↦ Set.mem_univ r,
        fun _ ↦ ⟨EuclideanSpace.single 0 r, Set.mem_univ _, by simp⟩⟩
    refine glm_strictlyConcaveOn_of_1d_strictConcave convex_univ
      (g := fun r : ℝ ↦ -1 * (r - 3) ^ 2 + 9)
      (c := fun ψ' : EuclideanSpace ℝ (Fin 1) ↦ ψ' 0)
      (fun _ _ _ _ _ ↦ rfl) (fun x _ y _ hxy ↦ by
        dsimp only at hxy
        rw [glm_fin1_euclidean_eq_single x, glm_fin1_euclidean_eq_single y, hxy])
      (fun ψ' _ ↦ by rw [hobj ψ']; ring) ?_
    rw [hc_img]
    exact glm_strictConcaveOn_neg_quad_1d Set.univ convex_univ one_pos 3 9
  have hscore₀ : expectedScorePsi μ (glmOmittedLogLik x (fun ζ ↦ ζ ^ 2 / 2) 1 h) ψStar lam₀ =
    0 := by
    have hK_deriv : ∀ ζ : ℝ, deriv (fun z : ℝ ↦ z ^ 2 / 2) ζ = ζ := fun ζ ↦
      ((((hasDerivAt_id ζ).fun_pow 2).div_const 2).congr_deriv (by simp)).deriv
    have hmean' : ∀ i : Fin 2, ∫ y, y i ∂μ =
        deriv (fun z : ℝ ↦ z ^ 2 / 2)
          ((∑ j : Fin 1, x i j * ψStar j) + ∑ k : Fin 1, w i k * _lamStar k) := by
      intro i; rw [hmean i, hK_deriv]
    rw [glmOmitted_expectedScorePsi x w (fun z : ℝ ↦ z ^ 2 / 2) 1 h ψStar lam₀ _lamStar hy hmean'
      (fun _ ↦ by fun_prop)]
    simp [Fin.sum_univ_two, x, w, ψStar, _lamStar, hK_deriv]
  obtain ⟨horth, hunbiased, _⟩ := glmOmitted_normalLinear_consistent_of_orthog x w h lam₀ _lamStar
    one_ne_zero horth_col hy hmean hh hstrict (Set.mem_univ ψStar) (Set.mem_univ ψStar) hscore₀
  exact ⟨hprob, horth_col, hstrict, hscore₀, horth, hunbiased⟩

end GLMOmittedWitness

/-! ### 3. Frugal marginal structural model (`frugalMSM_witness`) -/

section FrugalMSMWitness

/-- Concrete product-Gaussian frugal marginal structural model witness with misspecified propensity
score component `ℓ_XZ` instantiating all hypotheses of `frugalMSM_consistent`. -/
theorem frugalMSM_witness :
    let μ : Measure (ℝ × ℝ) := (gaussianReal 2 1).prod (gaussianReal (-1) 1)
    let ℓ_YZ : ℝ → ℝ × ℝ → ℝ := fun ψ y ↦ -(1 / 2 : ℝ) * (y.1 - ψ) ^ 2
    let ℓ_XZ : ℝ → ℝ × ℝ → ℝ := fun lam y ↦ -(1 / 4 : ℝ) * (y.2 - (3 * lam + 1)) ^ 2
    let ψStar : ℝ := 2
    let lam₀ : ℝ := -2 / 3
    IsProbabilityMeasure μ ∧
      StrictConcaveOn ℝ (Set.univ ×ˢ Set.univ)
        (fun p : ℝ × ℝ ↦ ∫ y, frugalMSMLogLik ℓ_YZ ℓ_XZ p.1 p.2 y ∂μ) ∧
      IsScoreLimit μ (frugalMSMLogLik ℓ_YZ ℓ_XZ) Set.univ Set.univ ψStar lam₀ ∧
      (ψStar = ψStar ↔ (∫ y, fderiv ℝ (fun ψ' ↦ ℓ_YZ ψ' y) ψStar ∂μ) = 0) := by
  intro μ ℓ_YZ ℓ_XZ ψStar lam₀
  have hprob : IsProbabilityMeasure μ := inferInstance
  have hy1 : MemLp (fun y : ℝ × ℝ ↦ y.1) 2 μ :=
    (memLp_id_gaussianReal 2).comp_fst (gaussianReal (-1) 1)
  have hy2 : MemLp (fun y : ℝ × ℝ ↦ y.2) 2 μ :=
    (memLp_id_gaussianReal 2).comp_snd (gaussianReal 2 1)
  have hy1_int : Integrable (fun y : ℝ × ℝ ↦ y.1) μ := hy1.integrable one_le_two
  have hy2_int : Integrable (fun y : ℝ × ℝ ↦ y.2) μ := hy2.integrable one_le_two
  have hy1_mean : ∫ y : ℝ × ℝ, y.1 ∂μ = 2 := by
    rw [integral_fun_fst (fun x : ℝ ↦ x), integral_id_gaussianReal]; simp
  have hy2_mean : ∫ y : ℝ × ℝ, y.2 ∂μ = -1 := by
    rw [integral_fun_snd (fun x : ℝ ↦ x), integral_id_gaussianReal]; simp
  have hR_int : Integrable (fun y : ℝ × ℝ ↦
      -(1 / 2 : ℝ) * (y.1 - 2) ^ 2 + -(1 / 4 : ℝ) * (y.2 + 1) ^ 2) μ := by
    have h1 : Integrable (fun y : ℝ × ℝ ↦ (y.1 - 2) ^ 2) μ := by
      have : (fun y : ℝ × ℝ ↦ (y.1 - 2) ^ 2) = fun y ↦ y.1 ^ 2 - 4 * y.1 + 4 :=
        funext fun y ↦ by ring
      rw [this]; exact (hy1.integrable_sq.sub (hy1_int.const_mul 4)).add (integrable_const 4)
    have h2 : Integrable (fun y : ℝ × ℝ ↦ (y.2 + 1) ^ 2) μ := by
      have : (fun y : ℝ × ℝ ↦ (y.2 + 1) ^ 2) = fun y ↦ y.2 ^ 2 + 2 * y.2 + 1 :=
        funext fun y ↦ by ring
      rw [this]; exact (hy2.integrable_sq.add (hy2_int.const_mul 2)).add (integrable_const 1)
    exact (h1.const_mul _).add (h2.const_mul _)
  let C : ℝ := ∫ y : ℝ × ℝ, (-(1 / 2 : ℝ) * (y.1 - 2) ^ 2 + -(1 / 4 : ℝ) * (y.2 + 1) ^ 2) ∂μ
  have hobj_eq : ∀ ψ lam : ℝ,
      (∫ y, frugalMSMLogLik ℓ_YZ ℓ_XZ ψ lam y ∂μ) =
        -(1 / 2 : ℝ) * (ψ - 2) ^ 2 + -(9 / 4 : ℝ) * (lam - (-2 / 3)) ^ 2 + C := by
    intro ψ lam
    have hsplit : ∀ y : ℝ × ℝ, frugalMSMLogLik ℓ_YZ ℓ_XZ ψ lam y =
        (-(1 / 2 : ℝ) * (ψ - 2) ^ 2 + -(9 / 4 : ℝ) * (lam - (-2 / 3)) ^ 2 +
          ((ψ - 2) * (y.1 - 2) + (3 / 2) * (lam - (-2 / 3)) * (y.2 + 1))) +
          (-(1 / 2 : ℝ) * (y.1 - 2) ^ 2 + -(1 / 4 : ℝ) * (y.2 + 1) ^ 2) := by
      intro y; simp only [frugalMSMLogLik_apply, ℓ_YZ, ℓ_XZ]; ring
    simp_rw [hsplit]
    have hL1 : Integrable (fun y : ℝ × ℝ ↦ (ψ - 2) * (y.1 - 2)) μ :=
      (hy1_int.sub (integrable_const 2)).const_mul _
    have hL2 : Integrable (fun y : ℝ × ℝ ↦ (3 / 2) * (lam - (-2 / 3)) * (y.2 + 1)) μ :=
      (hy2_int.add (integrable_const 1)).const_mul _
    have hZ1 : ∫ y : ℝ × ℝ, (y.1 - 2) ∂μ = 0 := by
      rw [integral_sub (f := fun y : ℝ × ℝ ↦ y.1) (g := fun _ ↦ 2) hy1_int (integrable_const 2),
        hy1_mean, integral_const]
      simp
    have hZ2 : ∫ y : ℝ × ℝ, (y.2 + 1) ∂μ = 0 := by
      rw [integral_add (f := fun y : ℝ × ℝ ↦ y.2) (g := fun _ ↦ 1) hy2_int (integrable_const 1),
        hy2_mean, integral_const]
      simp
    rw [integral_add
        (f := fun y : ℝ × ℝ ↦ -(1 / 2 : ℝ) * (ψ - 2) ^ 2 + -(9 / 4 : ℝ) * (lam - (-2 / 3)) ^ 2 +
          ((ψ - 2) * (y.1 - 2) + (3 / 2) * (lam - (-2 / 3)) * (y.2 + 1)))
        (g := fun y : ℝ × ℝ ↦ -(1 / 2 : ℝ) * (y.1 - 2) ^ 2 + -(1 / 4 : ℝ) * (y.2 + 1) ^ 2)
        ((integrable_const _).add (hL1.add hL2)) hR_int,
      integral_add
        (f := fun _ : ℝ × ℝ ↦ -(1 / 2 : ℝ) * (ψ - 2) ^ 2 + -(9 / 4 : ℝ) * (lam - (-2 / 3)) ^ 2)
        (g := fun y : ℝ × ℝ ↦ (ψ - 2) * (y.1 - 2) + (3 / 2) * (lam - (-2 / 3)) * (y.2 + 1))
        (integrable_const _) (hL1.add hL2),
      integral_const,
      integral_add (f := fun y : ℝ × ℝ ↦ (ψ - 2) * (y.1 - 2))
        (g := fun y : ℝ × ℝ ↦ (3 / 2) * (lam - (-2 / 3)) * (y.2 + 1)) hL1 hL2,
      integral_const_mul, integral_const_mul, hZ1, hZ2]
    simp [C]
  have hstrict : StrictConcaveOn ℝ (Set.univ ×ˢ Set.univ)
      (fun p : ℝ × ℝ ↦ ∫ y, frugalMSMLogLik ℓ_YZ ℓ_XZ p.1 p.2 y ∂μ) := by
    have hfn : (fun p : ℝ × ℝ ↦ ∫ y, frugalMSMLogLik ℓ_YZ ℓ_XZ p.1 p.2 y ∂μ) =
        fun p : ℝ × ℝ ↦ (-(1 / 2 : ℝ) * (p.1 - 2) ^ 2 + 0) +
          (-(9 / 4 : ℝ) * (p.2 - (-2 / 3)) ^ 2 + 0) + C := by
      ext p; rw [hobj_eq p.1 p.2]; ring
    rw [hfn]
    exact glm_strictConcaveOn_neg_quad_2d convex_univ convex_univ
      (glm_strictConcaveOn_neg_quad_1d Set.univ convex_univ (by norm_num) 2 0)
      (glm_strictConcaveOn_neg_quad_1d Set.univ convex_univ (by norm_num) (-2 / 3) 0) C
  have hscore_psi : ∀ ψ lam : ℝ,
      expectedScorePsi μ (frugalMSMLogLik ℓ_YZ ℓ_XZ) ψ lam = (2 - ψ) • (1 : ℝ →L[ℝ] ℝ) := by
    intro ψ lam
    rw [expectedScorePsi_frugalMSMLogLik]
    have hpt : ∀ y : ℝ × ℝ, fderiv ℝ (fun ψ' ↦ ℓ_YZ ψ' y) ψ = (y.1 - ψ) • (1 : ℝ →L[ℝ] ℝ) := by
      intro y
      have hd : HasDerivAt (fun ψ' : ℝ ↦ -(1 / 2 : ℝ) * (y.1 - ψ') ^ 2) (y.1 - ψ) ψ := by
        have hlin : HasDerivAt (fun ψ' : ℝ ↦ y.1 - ψ') (-1) ψ := by
          simpa using (hasDerivAt_id ψ).const_sub y.1
        exact ((hlin.fun_pow 2).const_mul (-(1 / 2 : ℝ))).congr_deriv (by ring)
      rw [show (fun ψ' ↦ ℓ_YZ ψ' y) = fun ψ' ↦ -(1 / 2 : ℝ) * (y.1 - ψ') ^ 2 from rfl,
        hd.hasFDerivAt.fderiv]
      ext; simp [smul_eq_mul, mul_comm]
    simp_rw [hpt]
    rw [integral_smul_const,
      integral_sub (f := fun y : ℝ × ℝ ↦ y.1) (g := fun _ ↦ ψ) hy1_int (integrable_const ψ),
      hy1_mean, integral_const]
    simp
  have hscore_lam : expectedScoreLambda μ (frugalMSMLogLik ℓ_YZ ℓ_XZ) ψStar lam₀ = 0 := by
    have hpt : ∀ y : ℝ × ℝ,
        fderiv ℝ (fun lam' ↦ frugalMSMLogLik ℓ_YZ ℓ_XZ ψStar lam' y) lam₀ =
          ((3 / 2 : ℝ) * (y.2 + 1)) • (1 : ℝ →L[ℝ] ℝ) := by
      intro y
      have hd : HasDerivAt
          (fun lam' : ℝ ↦ ℓ_YZ ψStar y + -(1 / 4 : ℝ) * (y.2 - (3 * lam' + 1)) ^ 2)
          ((3 / 2 : ℝ) * (y.2 + 1)) lam₀ := by
        have hlin : HasDerivAt (fun lam' : ℝ ↦ y.2 - (3 * lam' + 1)) (-3) lam₀ := by
          simpa using (((hasDerivAt_id lam₀).const_mul 3).add_const 1).const_sub y.2
        have hsq := ((hlin.fun_pow 2).const_mul (-(1 / 4 : ℝ))).const_add (ℓ_YZ ψStar y)
        refine hsq.congr_deriv ?_
        dsimp [lam₀]; ring
      have heq : (fun lam' ↦ frugalMSMLogLik ℓ_YZ ℓ_XZ ψStar lam' y) =
          fun lam' ↦ ℓ_YZ ψStar y + -(1 / 4 : ℝ) * (y.2 - (3 * lam' + 1)) ^ 2 := by
        ext lam'; simp [frugalMSMLogLik_apply, ℓ_XZ]
      rw [heq, hd.hasFDerivAt.fderiv]
      ext; simp [smul_eq_mul, mul_comm]
    rw [expectedScoreLambda_def]
    simp_rw [hpt]
    rw [integral_smul_const, integral_const_mul,
      integral_add (f := fun y : ℝ × ℝ ↦ y.2) (g := fun _ ↦ 1) hy2_int (integrable_const 1),
      hy2_mean, integral_const]
    simp
  have hlim : IsScoreLimit μ (frugalMSMLogLik ℓ_YZ ℓ_XZ) Set.univ Set.univ ψStar lam₀ := by
    rw [isScoreLimit_iff]
    refine ⟨Set.mem_univ _, Set.mem_univ _, ?_, hscore_lam⟩
    rw [hscore_psi]; simp [ψStar]
  have hderiv : HasFDerivAt (fun ψ' ↦ ∫ y, frugalMSMLogLik ℓ_YZ ℓ_XZ ψ' lam₀ y ∂μ)
      (expectedScorePsi μ (frugalMSMLogLik ℓ_YZ ℓ_XZ) ψStar lam₀) ψStar := by
    have hfn : (fun ψ' : ℝ ↦ ∫ y, frugalMSMLogLik ℓ_YZ ℓ_XZ ψ' lam₀ y ∂μ) =
        fun ψ' ↦ -(1 / 2 : ℝ) * (ψ' - 2) ^ 2 + (-(9 / 4 : ℝ) * (lam₀ - (-2 / 3)) ^ 2 + C) := by
      ext ψ'; rw [hobj_eq ψ' lam₀]; ring
    have hd : HasDerivAt
        (fun ψ' : ℝ ↦ -(1 / 2 : ℝ) * (ψ' - 2) ^ 2 + (-(9 / 4 : ℝ) * (lam₀ - (-2 / 3)) ^ 2 + C))
        0 ψStar := by
      have h1 : HasDerivAt (fun ψ' : ℝ ↦ (ψ' - 2) ^ 2) 0 ψStar := by
        simpa [ψStar] using ((hasDerivAt_id ψStar).sub_const (2 : ℝ)).fun_pow 2
      simpa using (h1.const_mul (-(1 / 2 : ℝ))).add_const (-(9 / 4 : ℝ) * (lam₀ - (-2 / 3)) ^ 2 + C)
    rw [hfn, hscore_psi]; simp only [ψStar, sub_self, zero_smul]
    exact hd.hasFDerivAt.congr_fderiv (by ext; simp)
  exact ⟨hprob, hstrict, hlim,
    frugalMSM_consistent hstrict hlim (Set.mem_univ ψStar) hderiv hderiv⟩

end FrugalMSMWitness

/-! ### 4. Overstratification (`overstrat_witness`) -/

section OverstratWitness

/-- Concrete `Fin 2 × Fin 1 × Fin 1` Poisson overstratification witness (`K = Real.exp`,
`X = ![1, 1]`, `W = ![1, -1]`, `ψStar = 1`, true distribution `expMeasure (Real.exp (-1))` per
coordinate) instantiating `strictConcaveOn_integral_overstratLogLik` and
`overstrat_consistent_at_zero_nuisance`. -/
theorem overstrat_witness :
    let X : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let W : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else -1
    let ψStar : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let μ : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ expMeasure (Real.exp (-1))
    IsProbabilityMeasure μ ∧
      StrictConcaveOn ℝ (Set.univ ×ˢ Set.univ)
        (fun x : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
          ∫ y, overstratLogLik X W Real.exp x.1 x.2 y ∂μ) ∧
      IsScoreLimit μ (overstratLogLik X W Real.exp) Set.univ Set.univ ψStar 0 ∧
      (∀ ψ₀ lam₀ : EuclideanSpace ℝ (Fin 1),
        IsScoreLimit μ (overstratLogLik X W Real.exp) Set.univ Set.univ ψ₀ lam₀ →
          ψ₀ = ψStar ∧ lam₀ = 0) := by
  intro X W ψStar μ
  have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos _
  have : IsProbabilityMeasure (expMeasure (Real.exp (-1))) :=
    isProbabilityMeasure_expMeasure hexp_pos
  have hprob : IsProbabilityMeasure μ := inferInstance
  have hy : ∀ i : Fin 2, Integrable (fun y : Fin 2 → ℝ ↦ y i) μ := fun i ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin 2 ↦ expMeasure (Real.exp (-1))) i
    have hid : Integrable (fun x : ℝ ↦ x) (expMeasure (Real.exp (-1))) :=
      (TauCeti.Probability.integrable_pow_expMeasure hexp_pos 1).congr
        (Filter.Eventually.of_forall fun _ ↦ pow_one _)
    exact (hmp.integrable_comp hid.aestronglyMeasurable).mpr hid
  have hmean : ∀ i : Fin 2, ∫ y, y i ∂μ = deriv Real.exp ((X *ᵥ ⇑ψStar) i) := fun i ↦ by
    have hmp := (measurePreserving_eval (fun _ : Fin 2 ↦ expMeasure (Real.exp (-1))) i).map_eq
    have hi : ∫ y : Fin 2 → ℝ, y i ∂μ = ∫ x : ℝ, x ∂expMeasure (Real.exp (-1)) := by
      rw [← hmp]
      exact (integral_map
        (measurable_pi_apply i : Measurable (fun y : Fin 2 → ℝ ↦ y i)).aemeasurable
        measurable_id.aestronglyMeasurable).symm
    rw [hi, TauCeti.Probability.integral_id_expMeasure hexp_pos, Real.exp_neg, inv_inv,
      Real.deriv_exp]
    simp [X, ψStar]
  have hinj : Function.Injective
      (fun x : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ X *ᵥ ⇑x.1 + W *ᵥ ⇑x.2) := by
    intro x₁ x₂ h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
      X, W, Fin.isValue, ↓reduceIte, one_ne_zero, one_mul, neg_one_mul] at h0 h1
    have hf : x₁.1 0 = x₂.1 0 := by linarith
    have hs : x₁.2 0 = x₂.2 0 := by linarith
    exact Prod.ext
      (by rw [glm_fin1_euclidean_eq_single x₁.1, glm_fin1_euclidean_eq_single x₂.1, hf])
      (by rw [glm_fin1_euclidean_eq_single x₁.2, glm_fin1_euclidean_eq_single x₂.2, hs])
  have hstrict := strictConcaveOn_integral_overstratLogLik X W hy strictConvexOn_exp hinj
  have h0 := overstrat_consistent_at_zero_nuisance (ψ₀ := ψStar) (lam₀ := 0) X W Real.exp hy
    hmean Real.differentiable_exp (Set.mem_univ ψStar) (Set.mem_univ 0)
  refine ⟨hprob, hstrict, h0.1, fun ψ₀ lam₀ hlim₀ ↦ ?_⟩
  exact (overstrat_consistent_at_zero_nuisance X W Real.exp hy hmean Real.differentiable_exp
    (Set.mem_univ ψStar) (Set.mem_univ 0)).2 hstrict hlim₀

end OverstratWitness

end

end Papers.arxiv_2402_05708
