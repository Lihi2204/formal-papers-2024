module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Horning, Adam R. Gerlach, "A family
   of high-order accurate contour integral methods for strongly continuous semigroups",
   arXiv:2408.07691, https://arxiv.org/abs/2408.07691. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_07691.Generation

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Regularized Bromwich Integrals and Uniform Strip Integrability

This module defines the regularized Bromwich contour integrand (`regBromwichIntegrand`),
parametrized vertical contour integral (`regBromwichIntegral`), and horizontal-strip
parametrization (`regBromwichStripIntegrand`), and establishes the uniform strip holomorphy and
$L^1$ bound (`strip_int_bound_of_width`, `uniform_int_bound`, Lemma 1 of Horning--Gerlach).

## Main declarations

* `Papers.arxiv_2408_07691.regBromwichIntegrand`: regularized Bromwich integrand
  $r(z) e^{t z} R_A(z) y$.
* `Papers.arxiv_2408_07691.regBromwichIntegral`: parametrized vertical contour integral
  $\frac{1}{2\pi} \int_{-\infty}^\infty r(\delta + i s) e^{t(\delta + i s)}
  R_A(\delta + i s) y\,ds$.
* `Papers.arxiv_2408_07691.regBromwichStripIntegrand`: horizontal-strip parametrization
  $w \mapsto \frac{1}{2\pi} r(\delta + i w) e^{t(\delta + i w)} R_A(\delta + i w) y$ on
  $|\mathrm{Im}\,w| < a$.
* `Papers.arxiv_2408_07691.strip_int_bound_of_width`: strip holomorphy and $L^1$ bound on
  $|\mathrm{Im}\,w| < a$ ($0 < a < \delta$).
* `Papers.arxiv_2408_07691.uniform_int_bound`: uniform strip holomorphy and $L^1$ bound
  $C_f = \frac{2M}{\delta}\frac{e^{3\delta t/2}}{2\pi}\sup_{|\eta|<\delta/2}
  \int_{-\infty}^\infty |r(\delta-\eta+is)|\,ds\,\|y\|$ on $|\mathrm{Im}\,w| < \delta/2$.

## Source correspondence

`sn-article.tex` (`arXiv:2408.07691`):
* Section 2.2, Equations (5)--(6),
  Section 3.2, Equation (10), and Section 5, Equation (17): `regBromwichIntegrand`,
  `regBromwichIntegral`.
* Section 5.1, Lemma 1: `regBromwichStripIntegrand`,
  `strip_int_bound_of_width`, `uniform_int_bound`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open TauCeti.Semigroups

namespace Papers.arxiv_2408_07691

section BromwichDefinitions

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Regularized Bromwich integrand $r(z) e^{t z} R_A(z) y$. -/
@[expose]
def regBromwichIntegrand (A : X →ₗ.[ℂ] X) (r : ℂ → ℂ) (t : ℝ) (y : X) (z : ℂ) : X :=
  r z • (Complex.exp ((t : ℂ) * z) • A.resolvent z y)

theorem regBromwichIntegrand_apply (A : X →ₗ.[ℂ] X) (r : ℂ → ℂ) (t : ℝ) (y : X) (z : ℂ) :
    regBromwichIntegrand A r t y z =
      r z • (Complex.exp ((t : ℂ) * z) • A.resolvent z y) := rfl

/-- Parametrized regularized Bromwich contour integral
$\frac{1}{2\pi} \int_{-\infty}^\infty r(\delta + i s) e^{t(\delta + i s)}
R_A(\delta + i s) y\,ds$. -/
@[expose]
def regBromwichIntegral (A : X →ₗ.[ℂ] X) (r : ℂ → ℂ) (δ t : ℝ) (y : X) : X :=
  ((2 * Real.pi : ℝ)⁻¹) •
    ∫ s : ℝ, regBromwichIntegrand A r t y ((δ : ℂ) + (s : ℂ) * Complex.I)

theorem regBromwichIntegral_def
    (A : X →ₗ.[ℂ] X) (r : ℂ → ℂ) (δ t : ℝ) (y : X) :
    regBromwichIntegral A r δ t y =
      ((2 * Real.pi : ℝ)⁻¹) •
        ∫ s : ℝ, regBromwichIntegrand A r t y ((δ : ℂ) + (s : ℂ) * Complex.I) := rfl

/-- Horizontal-strip parametrization
$w \mapsto \frac{1}{2\pi} r(\delta + i w) e^{t(\delta + i w)} R_A(\delta + i w) y$, whose
restriction to $w = s + i b$ parametrizes the vertical contour $\mathrm{Re}\,z = \delta - b$. -/
@[expose]
def regBromwichStripIntegrand (A : X →ₗ.[ℂ] X) (r : ℂ → ℂ) (δ t : ℝ) (y : X) (w : ℂ) : X :=
  ((2 * Real.pi : ℝ)⁻¹) • regBromwichIntegrand A r t y ((δ : ℂ) + Complex.I * w)

theorem regBromwichStripIntegrand_apply (A : X →ₗ.[ℂ] X) (r : ℂ → ℂ) (δ t : ℝ) (y : X) (w : ℂ) :
    regBromwichStripIntegrand A r δ t y w =
      ((2 * Real.pi : ℝ)⁻¹) • regBromwichIntegrand A r t y ((δ : ℂ) + Complex.I * w) := rfl

@[simp]
theorem regBromwichStripIntegrand_ofReal (A : X →ₗ.[ℂ] X) (r : ℂ → ℂ) (δ t : ℝ) (y : X) (s : ℝ) :
    regBromwichStripIntegrand A r δ t y (s : ℂ) =
      ((2 * Real.pi : ℝ)⁻¹) • regBromwichIntegrand A r t y ((δ : ℂ) + (s : ℂ) * Complex.I) := by
  simp [regBromwichStripIntegrand, mul_comm]

theorem regBromwichIntegral_eq_integral_strip
    (A : X →ₗ.[ℂ] X) (r : ℂ → ℂ) (δ t : ℝ) (y : X) :
    regBromwichIntegral A r δ t y = ∫ s : ℝ, regBromwichStripIntegrand A r δ t y (s : ℂ) := by
  simp only [regBromwichIntegral, regBromwichStripIntegrand_ofReal, integral_smul]

end BromwichDefinitions

section StripBounds

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

private lemma contour_shift_eq (δ s b : ℝ) :
    (δ : ℂ) + Complex.I * ((s : ℂ) + (b : ℂ) * Complex.I) =
      ((δ - b : ℝ) : ℂ) + (s : ℂ) * Complex.I := by
  apply Complex.ext
  · simp; ring
  · simp

private lemma contour_shift_re (δ : ℝ) (w : ℂ) :
    ((δ : ℂ) + Complex.I * w).re = δ - w.im := by
  simp [sub_eq_add_neg]

private lemma integrable_and_bound_strip_horiz [CompleteSpace X]
    (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) {M : ℝ} (hb : S.HasGrowthBound 0 M) {δ a t C_r : ℝ}
    (haδ : a < δ) (r : ℂ → ℂ)
    (hr_int : ∀ b ∈ Set.Ioo (-a) a,
      Integrable (fun s : ℝ ↦ r (((δ - b : ℝ) : ℂ) + (s : ℂ) * Complex.I)))
    (hr_L1 : ∀ b ∈ Set.Ioo (-a) a,
      ∫ s : ℝ, ‖r (((δ - b : ℝ) : ℂ) + (s : ℂ) * Complex.I)‖ ≤ C_r)
    (y : X) {b : ℝ} (hb_mem : b ∈ Set.Ioo (-a) a) :
    Integrable (fun s : ℝ ↦
        regBromwichStripIntegrand (S.complexGenerator hS) r δ t y
          ((s : ℂ) + (b : ℂ) * Complex.I)) volume ∧
      ∫ s : ℝ, ‖regBromwichStripIntegrand (S.complexGenerator hS) r δ t y
        ((s : ℂ) + (b : ℂ) * Complex.I)‖ ≤
        (M / (δ - b)) * (Real.exp (t * (δ - b)) / (2 * Real.pi)) * C_r * ‖y‖ := by
  let A := S.complexGenerator hS
  let ζ : ℂ → ℂ := fun w ↦ (δ : ℂ) + Complex.I * w
  have hζ_diff : Differentiable ℂ ζ :=
    (differentiable_const _).add ((differentiable_const _).mul differentiable_id)
  have hζ_maps : MapsTo ζ {w : ℂ | |w.im| < a} {z : ℂ | δ - a < z.re ∧ z.re < δ + a} := by
    intro w hw
    rw [mem_ofPred_eq, contour_shift_re]
    rw [mem_ofPred_eq, abs_lt] at hw
    constructor <;> linarith
  have hexp_comp : Differentiable ℂ (fun w : ℂ ↦ Complex.exp ((t : ℂ) * ζ w)) :=
    ((differentiable_const _).mul hζ_diff).cexp
  have hres_diff : DifferentiableOn ℂ (fun w : ℂ ↦ A.resolvent (ζ w) y) {w : ℂ | |w.im| < a} := by
    have h_op : DifferentiableOn ℂ A.resolvent {z : ℂ | (0 : ℝ) < z.re} :=
      (S.analyticOnNhd_resolvent_complexGenerator hS hb).differentiableOn
    have h_vec : DifferentiableOn ℂ (fun z : ℂ ↦ A.resolvent z y) {z : ℂ | (0 : ℝ) < z.re} :=
      (ContinuousLinearMap.apply ℂ X y).differentiable.comp_differentiableOn h_op
    refine h_vec.comp hζ_diff.differentiableOn fun w hw ↦ ?_
    have hm := hζ_maps hw
    rw [mem_ofPred_eq] at hm ⊢
    linarith
  have hδb : 0 < δ - b := by linarith [hb_mem.1, hb_mem.2]
  have hM0 : 0 ≤ M := le_trans zero_le_one hb.one_le
  have hcont_exp_res : Continuous (fun s : ℝ ↦
      Complex.exp ((t : ℂ) * (((δ - b : ℝ) : ℂ) + (s : ℂ) * Complex.I)) •
        A.resolvent (((δ - b : ℝ) : ℂ) + (s : ℂ) * Complex.I) y) := by
    have hw_cont : Continuous (fun s : ℝ ↦ (s : ℂ) + (b : ℂ) * Complex.I) :=
      Complex.continuous_ofReal.add continuous_const
    have hw_mem : ∀ s : ℝ, (s : ℂ) + (b : ℂ) * Complex.I ∈ {w : ℂ | |w.im| < a} := by
      intro s
      simp [abs_lt, hb_mem.1, hb_mem.2]
    have h_eq : (fun s : ℝ ↦
        Complex.exp ((t : ℂ) * (((δ - b : ℝ) : ℂ) + (s : ℂ) * Complex.I)) •
          A.resolvent (((δ - b : ℝ) : ℂ) + (s : ℂ) * Complex.I) y) =
        (fun w : ℂ ↦ Complex.exp ((t : ℂ) * ζ w) • A.resolvent (ζ w) y) ∘
          (fun s : ℝ ↦ (s : ℂ) + (b : ℂ) * Complex.I) := by
      ext s; dsimp [Function.comp, ζ]; rw [contour_shift_eq]
    rw [h_eq]
    exact (hexp_comp.differentiableOn.smul hres_diff).continuousOn.comp_continuous
      hw_cont hw_mem
  have hmeas : AEStronglyMeasurable
      (fun s : ℝ ↦ regBromwichStripIntegrand A r δ t y ((s : ℂ) + (b : ℂ) * Complex.I)) volume := by
    have h_eq :
        (fun s : ℝ ↦ regBromwichStripIntegrand A r δ t y ((s : ℂ) + (b : ℂ) * Complex.I)) =
        fun s : ℝ ↦ ((2 * Real.pi : ℝ)⁻¹) •
          (r (((δ - b : ℝ) : ℂ) + (s : ℂ) * Complex.I) •
            (Complex.exp ((t : ℂ) * (((δ - b : ℝ) : ℂ) + (s : ℂ) * Complex.I)) •
              A.resolvent (((δ - b : ℝ) : ℂ) + (s : ℂ) * Complex.I) y)) := by
      ext s; dsimp [regBromwichStripIntegrand, regBromwichIntegrand]; rw [contour_shift_eq]
    rw [h_eq]
    exact (((hr_int b hb_mem).aestronglyMeasurable).smul
      hcont_exp_res.aestronglyMeasurable).const_smul _
  let C₀ : ℝ := (2 * Real.pi)⁻¹ * (Real.exp (t * (δ - b)) * ((M / (δ - b)) * ‖y‖))
  have hC₀_nonneg : 0 ≤ C₀ := by positivity
  have hpt : ∀ s : ℝ,
      ‖regBromwichStripIntegrand A r δ t y ((s : ℂ) + (b : ℂ) * Complex.I)‖ ≤
        C₀ * ‖r (((δ - b : ℝ) : ℂ) + (s : ℂ) * Complex.I)‖ := by
    intro s
    dsimp [regBromwichStripIntegrand, regBromwichIntegrand]
    rw [contour_shift_eq, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (by positivity)), norm_smul, norm_smul, Complex.norm_exp]
    have hre_exp : ((t : ℂ) * (((δ - b : ℝ) : ℂ) + (s : ℂ) * Complex.I)).re = t * (δ - b) := by
      simp
    rw [hre_exp]
    have hres_le : ‖A.resolvent (((δ - b : ℝ) : ℂ) + (s : ℂ) * Complex.I) y‖ ≤
        (M / (δ - b)) * ‖y‖ := by
      refine (A.resolvent _).le_of_opNorm_le ?_ y
      simpa using S.norm_resolvent_complexGenerator_le hS hb
        (lambda := ((δ - b : ℝ) : ℂ) + (s : ℂ) * Complex.I) (by simpa using hδb)
    have h1 := mul_le_mul_of_nonneg_left hres_le (Real.exp_pos (t * (δ - b))).le
    have h2 := mul_le_mul_of_nonneg_left h1
      (norm_nonneg (r (((δ - b : ℝ) : ℂ) + (s : ℂ) * Complex.I)))
    have h3 := mul_le_mul_of_nonneg_left h2
      (inv_pos.mpr (by positivity : (0 : ℝ) < 2 * Real.pi)).le
    refine h3.trans_eq ?_
    dsimp [C₀]; ring
  have hint_b : Integrable
      (fun s : ℝ ↦ regBromwichStripIntegrand A r δ t y ((s : ℂ) + (b : ℂ) * Complex.I)) volume :=
    ((hr_int b hb_mem).norm.const_mul C₀).mono' hmeas (Eventually.of_forall hpt)
  refine ⟨hint_b, ?_⟩
  calc ∫ s : ℝ, ‖regBromwichStripIntegrand A r δ t y ((s : ℂ) + (b : ℂ) * Complex.I)‖
      ≤ ∫ s : ℝ, C₀ * ‖r (((δ - b : ℝ) : ℂ) + (s : ℂ) * Complex.I)‖ :=
        integral_mono hint_b.norm ((hr_int b hb_mem).norm.const_mul C₀) hpt
    _ = C₀ * ∫ s : ℝ, ‖r (((δ - b : ℝ) : ℂ) + (s : ℂ) * Complex.I)‖ := integral_const_mul _ _
    _ ≤ C₀ * C_r := mul_le_mul_of_nonneg_left (hr_L1 b hb_mem) hC₀_nonneg
    _ = (M / (δ - b)) * (Real.exp (t * (δ - b)) / (2 * Real.pi)) * C_r * ‖y‖ := by
        dsimp [C₀]; ring

/-- Strip holomorphy and uniform $L^1$ bound on $|\mathrm{Im}\,w| < a$ ($0 < a < \delta$). -/
theorem strip_int_bound_of_width [CompleteSpace X] (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear)
    {M : ℝ} (hb : S.HasGrowthBound 0 M) {δ a t C_r : ℝ} (haδ : a < δ)
    (r : ℂ → ℂ) (hr_diff : DifferentiableOn ℂ r {z : ℂ | δ - a < z.re ∧ z.re < δ + a})
    (hr_int : ∀ b ∈ Set.Ioo (-a) a,
      Integrable (fun s : ℝ ↦ r (((δ - b : ℝ) : ℂ) + (s : ℂ) * Complex.I)))
    (hr_L1 : ∀ b ∈ Set.Ioo (-a) a,
      ∫ s : ℝ, ‖r (((δ - b : ℝ) : ℂ) + (s : ℂ) * Complex.I)‖ ≤ C_r) (y : X) :
    DifferentiableOn ℂ
        (regBromwichStripIntegrand (S.complexGenerator hS) r δ t y) {w : ℂ | |w.im| < a} ∧
      (∀ b ∈ Set.Ioo (-a) a, Integrable (fun s : ℝ ↦
        regBromwichStripIntegrand (S.complexGenerator hS) r δ t y
          ((s : ℂ) + (b : ℂ) * Complex.I))) ∧
      (∀ b ∈ Set.Ioo (-a) a,
        ∫ s : ℝ, ‖regBromwichStripIntegrand (S.complexGenerator hS) r δ t y
          ((s : ℂ) + (b : ℂ) * Complex.I)‖ ≤
          (M / (δ - b)) * (Real.exp (t * (δ - b)) / (2 * Real.pi)) * C_r * ‖y‖) := by
  let A := S.complexGenerator hS
  let ζ : ℂ → ℂ := fun w ↦ (δ : ℂ) + Complex.I * w
  have hζ_diff : Differentiable ℂ ζ :=
    (differentiable_const _).add ((differentiable_const _).mul differentiable_id)
  have hζ_maps : MapsTo ζ {w : ℂ | |w.im| < a} {z : ℂ | δ - a < z.re ∧ z.re < δ + a} := by
    intro w hw
    rw [mem_ofPred_eq, contour_shift_re]
    rw [mem_ofPred_eq, abs_lt] at hw
    constructor <;> linarith
  have hr_comp : DifferentiableOn ℂ (fun w : ℂ ↦ r (ζ w)) {w : ℂ | |w.im| < a} :=
    hr_diff.comp hζ_diff.differentiableOn hζ_maps
  have hexp_comp : Differentiable ℂ (fun w : ℂ ↦ Complex.exp ((t : ℂ) * ζ w)) :=
    ((differentiable_const _).mul hζ_diff).cexp
  have hres_diff : DifferentiableOn ℂ (fun w : ℂ ↦ A.resolvent (ζ w) y) {w : ℂ | |w.im| < a} := by
    have h_op : DifferentiableOn ℂ A.resolvent {z : ℂ | (0 : ℝ) < z.re} :=
      (S.analyticOnNhd_resolvent_complexGenerator hS hb).differentiableOn
    have h_vec : DifferentiableOn ℂ (fun z : ℂ ↦ A.resolvent z y) {z : ℂ | (0 : ℝ) < z.re} :=
      (ContinuousLinearMap.apply ℂ X y).differentiable.comp_differentiableOn h_op
    refine h_vec.comp hζ_diff.differentiableOn fun w hw ↦ ?_
    have hm := hζ_maps hw
    rw [mem_ofPred_eq] at hm ⊢
    linarith
  have hstrip_diff :
      DifferentiableOn ℂ (regBromwichStripIntegrand A r δ t y) {w : ℂ | |w.im| < a} := by
    have h1 : DifferentiableOn ℂ
        (fun w : ℂ ↦ Complex.exp ((t : ℂ) * ζ w) • A.resolvent (ζ w) y) {w : ℂ | |w.im| < a} :=
      hexp_comp.differentiableOn.smul hres_diff
    have h2 : DifferentiableOn ℂ (regBromwichIntegrand A r t y ∘ ζ) {w : ℂ | |w.im| < a} :=
      hr_comp.smul h1
    exact h2.const_smul ((2 * Real.pi : ℝ)⁻¹)
  exact ⟨hstrip_diff,
    fun b hb_mem ↦ (integrable_and_bound_strip_horiz S hS hb haδ r hr_int hr_L1 y hb_mem).1,
    fun b hb_mem ↦ (integrable_and_bound_strip_horiz S hS hb haδ r hr_int hr_L1 y hb_mem).2⟩

/-- **Uniform strip $L^1$ bound** (Lemma 1 of Horning--Gerlach):
for $\delta > 0$, $t \ge 0$, and a regularizer $r(z)$ analytic on
$\delta/2 < \mathrm{Re}\,z < 3\delta/2$ with uniform vertical $L^1$ bound $C_r$, the shifted
Bromwich integrand is analytic on $|\mathrm{Im}\,w| < \delta/2$ with uniform $L^1$ norm bound
$C_f = \frac{2 M}{\delta} \frac{e^{3 \delta t / 2}}{2 \pi} C_r \|y\|$. -/
theorem uniform_int_bound [CompleteSpace X] (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear)
    {M : ℝ} (hb : S.HasGrowthBound 0 M) {δ t C_r : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t)
    (r : ℂ → ℂ) (hr_diff : DifferentiableOn ℂ r {z : ℂ | δ / 2 < z.re ∧ z.re < 3 * δ / 2})
    (hr_int : ∀ b ∈ Set.Ioo (-(δ / 2)) (δ / 2),
      Integrable (fun s : ℝ ↦ r (((δ - b : ℝ) : ℂ) + (s : ℂ) * Complex.I)))
    (hr_L1 : ∀ b ∈ Set.Ioo (-(δ / 2)) (δ / 2),
      ∫ s : ℝ, ‖r (((δ - b : ℝ) : ℂ) + (s : ℂ) * Complex.I)‖ ≤ C_r) (y : X) :
    DifferentiableOn ℂ
        (regBromwichStripIntegrand (S.complexGenerator hS) r δ t y)
        {w : ℂ | |w.im| < δ / 2} ∧
      (∀ b ∈ Set.Ioo (-(δ / 2)) (δ / 2), Integrable (fun s : ℝ ↦
        regBromwichStripIntegrand (S.complexGenerator hS) r δ t y
          ((s : ℂ) + (b : ℂ) * Complex.I))) ∧
      (∀ b ∈ Set.Ioo (-(δ / 2)) (δ / 2),
        ∫ s : ℝ, ‖regBromwichStripIntegrand (S.complexGenerator hS) r δ t y
          ((s : ℂ) + (b : ℂ) * Complex.I)‖ ≤
          (2 * M / δ) * (Real.exp (3 * δ * t / 2) / (2 * Real.pi)) * C_r * ‖y‖) := by
  have haδ : δ / 2 < δ := by linarith
  have hdiff_eq : {z : ℂ | δ - δ / 2 < z.re ∧ z.re < δ + δ / 2} =
      {z : ℂ | δ / 2 < z.re ∧ z.re < 3 * δ / 2} := by
    ext z; simp only [mem_ofPred_eq]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  obtain ⟨h1, h2, h3⟩ := strip_int_bound_of_width S hS hb haδ r (hdiff_eq ▸ hr_diff) hr_int hr_L1 y
  refine ⟨h1, h2, fun b hb_mem ↦ ?_⟩
  have hM0 : 0 ≤ M := le_trans zero_le_one hb.one_le
  have hδb_lo : δ / 2 < δ - b := by linarith [hb_mem.2]
  have hδb_hi : δ - b < 3 * δ / 2 := by linarith [hb_mem.1]
  have hCr0 : 0 ≤ C_r :=
    le_trans (integral_nonneg fun s ↦ norm_nonneg _) (hr_L1 b hb_mem)
  have hfrac : M / (δ - b) ≤ 2 * M / δ := by
    calc M / (δ - b) ≤ M / (δ / 2) := div_le_div_of_nonneg_left hM0 (by positivity) hδb_lo.le
      _ = 2 * M / δ := by field_simp [hδ.ne']
  have hexp : Real.exp (t * (δ - b)) / (2 * Real.pi) ≤
      Real.exp (3 * δ * t / 2) / (2 * Real.pi) :=
    div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)
  refine (h3 b hb_mem).trans ?_
  have hmul1 := mul_le_mul hfrac hexp (by positivity) (by positivity)
  have hmul2 := mul_le_mul_of_nonneg_right hmul1 hCr0
  exact mul_le_mul_of_nonneg_right hmul2 (norm_nonneg y)

end StripBounds

end Papers.arxiv_2408_07691

end
