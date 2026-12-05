module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Cirelli, Pablo Groisman, Ruojun
   Huang, Hernán Vivas, "Scaling Limit of the Kuramoto Model on Random Geometric Graphs",
   arXiv:2402.15311, https://arxiv.org/abs/2402.15311, DOI: https://doi.org/10.1137/24m1641518.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_15311.IntegralEquation

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Uniform Spatial Lipschitz and Time-Lipschitz Estimates for `integralSol`

Formalizes the $\varepsilon$-uniform spatial Lipschitz bound and the
$O(\varepsilon^{-1})$ time-derivative / time-Lipschitz bound (`main_black.tex`, lines 1057--1066)
for the global pseudo-periodic solution `integralSol` of the nonlocal Kuramoto integral equation.

## Main declarations

- `exists_uniform_lipschitz_integralSol`: for every $T > 0$ and pseudo-periodic
  $u_0 \in C^1(\mathbb{R}^d)$, there exist $\varepsilon_0 > 0$ and $C_T \ge 0$ such that
  $u^{I, \varepsilon}(t, \cdot)$ is $C_T$-Lipschitz uniformly for all
  $\varepsilon \in (0, \varepsilon_0)$ and $t \in [0, T]$.
- `abs_nonlocalSinOp_le_of_lipschitzWith`: bound
  $|\mathcal{N}_\varepsilon(f)(x)| \le L \kappa_1 \varepsilon^{-1}$ whenever $f$ is $L$-Lipschitz.
- `abs_integralSol_sub_le`: time-Lipschitz bound
  $|u^{I, \varepsilon}(t_1, x) - u^{I, \varepsilon}(t_2, x)| \le
    L \kappa_1 \varepsilon^{-1} |t_1 - t_2|$
  on $[0, T]$ (`main_black.tex`, lines 1057--1066).

## Source correspondence (`main_black.tex`)

- Lines 759--833: `exists_uniform_lipschitz_integralSol`.
- Lines 1057--1066: `abs_nonlocalSinOp_le_of_lipschitzWith`, `abs_integralSol_sub_le`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set Topology
open scoped BigOperators ContDiff ENNReal Interval NNReal

namespace Papers.arxiv_2402_15311

/-! ### Uniform spatial Lipschitz estimate (`lem:lip`) -/

section UniformLipschitz

variable {d : ℕ} {K : EuclideanSpace ℝ (Fin d) → ℝ}

private lemma lipschitzWith_of_norm_fderiv_le {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 1 f) {B : ℝ} (hB : 0 ≤ B) (hderiv : ∀ x, ‖fderiv ℝ f x‖ ≤ B) :
    LipschitzWith ⟨B, hB⟩ f := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, dist_eq_norm]
  have h := convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ hf.differentiable one_ne_zero z) (fun z _ ↦ hderiv z)
    (Set.mem_univ y) (Set.mem_univ x)
  have h' : |f x - f y| ≤ B * ‖x - y‖ := by simpa [Real.norm_eq_abs] using h
  exact h'

private lemma norm_fderiv_le_of_increment_le {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 1 f) {B : ℝ} (hB : 0 ≤ B)
    (hinc : ∀ x h : EuclideanSpace ℝ (Fin d), |f (x + h) - f x| ≤ B * ‖h‖)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ f x‖ ≤ B := by
  refine ContinuousLinearMap.opNorm_le_bound _ hB fun v ↦ ?_
  have hline_arg : HasDerivAt (fun t : ℝ ↦ x + t • v) ((1 : ℝ) • v) 0 :=
    ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hf0 : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]
    exact (hf.differentiable one_ne_zero x).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ ↦ f (x + t • v)) (fderiv ℝ f x v) 0 := by
    have hcomp := hf0.comp_hasDerivAt 0 hline_arg
    rw [one_smul] at hcomp
    exact hcomp
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ • (f (x + t • v) - f x))
      (𝓝[≠] (0 : ℝ)) (𝓝 (fderiv ℝ f x v)) := by
    simpa [slope_def_module] using hline.tendsto_slope_zero
  have hnorm_tendsto : Tendsto (fun t : ℝ ↦ ‖t⁻¹ • (f (x + t • v) - f x)‖)
      (𝓝[≠] (0 : ℝ)) (𝓝 ‖fderiv ℝ f x v‖) :=
    (continuous_norm.tendsto _).comp hslope
  have hev : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ),
      ‖t⁻¹ • (f (x + t • v) - f x)‖ ≤ B * ‖v‖ := by
    rw [eventually_nhdsWithin_iff]
    refine Eventually.of_forall fun t (ht : t ≠ 0) ↦ ?_
    rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv]
    calc
      |t|⁻¹ * |f (x + t • v) - f x|
        ≤ |t|⁻¹ * (B * ‖t • v‖) :=
          mul_le_mul_of_nonneg_left (hinc x (t • v)) (inv_nonneg.mpr (abs_nonneg t))
      _ = |t|⁻¹ * (B * (|t| * ‖v‖)) := by rw [norm_smul, Real.norm_eq_abs]
      _ = (|t|⁻¹ * |t|) * (B * ‖v‖) := by ring
      _ = B * ‖v‖ := by rw [inv_mul_cancel₀ (abs_ne_zero.mpr ht), one_mul]
  exact le_of_tendsto hnorm_tendsto hev

private lemma sin_sub_sin_eq_integral_cos (a b : ℝ) :
    Real.sin a - Real.sin b =
      (∫ s in (0 : ℝ)..1, Real.cos (s * a + (1 - s) * b)) * (a - b) := by
  let F : ℝ → ℝ := fun s ↦ Real.sin (s * a + (1 - s) * b)
  have hderiv : ∀ s ∈ [[(0 : ℝ), 1]],
      HasDerivAt F (Real.cos (s * a + (1 - s) * b) * (a - b)) s := by
    intro s _
    have hlin : HasDerivAt (fun r : ℝ ↦ r * a + (1 - r) * b) (a - b) s := by
      have h1 : HasDerivAt (fun r : ℝ ↦ r * a) (1 * a) s := (hasDerivAt_id s).mul_const a
      have h2 : HasDerivAt (fun r : ℝ ↦ (1 - r) * b) ((0 - 1) * b) s :=
        ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).mul_const b
      refine (h1.add h2).congr_deriv ?_
      ring
    exact (Real.hasDerivAt_sin (s * a + (1 - s) * b)).comp s hlin
  have hcont : Continuous (fun s : ℝ ↦ Real.cos (s * a + (1 - s) * b) * (a - b)) :=
    (Real.continuous_cos.comp
      ((continuous_id.mul continuous_const).add
        ((continuous_const.sub continuous_id).mul continuous_const))).mul continuous_const
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_mul_const] at hint
  simpa [F] using hint.symm

private lemma integral_cos_convex_pos {a b : ℝ}
    (ha : |a| ≤ Real.pi / 4) (hb : |b| ≤ Real.pi / 4) :
    0 < ∫ s in (0 : ℝ)..1, Real.cos (s * a + (1 - s) * b) := by
  have hcont : Continuous (fun s : ℝ ↦ Real.cos (s * a + (1 - s) * b)) :=
    Real.continuous_cos.comp
      ((continuous_id.mul continuous_const).add
        ((continuous_const.sub continuous_id).mul continuous_const))
  have hc0 : 0 < Real.cos (Real.pi / 4) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hmono := intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := 1) zero_le_one
    (intervalIntegrable_const (μ := MeasureTheory.volume) (c := Real.cos (Real.pi / 4)))
    (hcont.intervalIntegrable 0 1) fun s hs ↦ ?_
  · have hconst : (∫ _s in (0 : ℝ)..1, Real.cos (Real.pi / 4)) = Real.cos (Real.pi / 4) := by
      simp
    linarith
  · have habs : |s * a + (1 - s) * b| ≤ Real.pi / 4 := by
      calc
        |s * a + (1 - s) * b|
          ≤ |s * a| + |(1 - s) * b| := abs_add_le _ _
        _ = s * |a| + (1 - s) * |b| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hs.1, abs_of_nonneg (sub_nonneg.mpr hs.2)]
        _ ≤ s * (Real.pi / 4) + (1 - s) * (Real.pi / 4) :=
            add_le_add (mul_le_mul_of_nonneg_left ha hs.1)
              (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hs.2))
        _ = Real.pi / 4 := by ring
    conv_rhs => rw [← Real.cos_abs]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) habs

private lemma abs_integral_cos_convex_le_one (a b : ℝ) :
    |∫ s in (0 : ℝ)..1, Real.cos (s * a + (1 - s) * b)| ≤ 1 := by
  rw [← Real.norm_eq_abs]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := 1)
    (f := fun s ↦ Real.cos (s * a + (1 - s) * b)) fun s _ ↦ by
      rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _
  simpa using h

private noncomputable def diffSecantWeight {d : ℕ}
    (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (h : EuclideanSpace ℝ (Fin d))
    (ε t : ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if ‖y - x‖ ≤ ε then
    ∫ s in (0 : ℝ)..1,
      Real.cos (s * (u t (y + h) - u t (x + h)) + (1 - s) * (u t y - u t x))
  else 1

private lemma abs_diffSecantWeight_le_one
    (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (h : EuclideanSpace ℝ (Fin d))
    (ε t : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    |diffSecantWeight u h ε t x y| ≤ 1 := by
  dsimp only [diffSecantWeight]
  split_ifs
  · exact abs_integral_cos_convex_le_one _ _
  · simp

private lemma measurable_diffSecantWeight
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (h : EuclideanSpace ℝ (Fin d))
    (ε t : ℝ) (hu_cont : Continuous (u t)) (x : EuclideanSpace ℝ (Fin d)) :
    Measurable (diffSecantWeight u h ε t x) := by
  have hset : MeasurableSet {y : EuclideanSpace ℝ (Fin d) | ‖y - x‖ ≤ ε} :=
    (isClosed_le (continuous_id.sub continuous_const).norm continuous_const).measurableSet
  have hjoint : Continuous (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      Real.cos (p.2 * (u t (p.1 + h) - u t (x + h)) + (1 - p.2) * (u t p.1 - u t x))) := by
    have ha : Continuous (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        u t (p.1 + h) - u t (x + h)) :=
      (hu_cont.comp (continuous_fst.add continuous_const)).sub continuous_const
    have hb : Continuous (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ u t p.1 - u t x) :=
      (hu_cont.comp continuous_fst).sub continuous_const
    exact Real.continuous_cos.comp
      ((continuous_snd.mul ha).add ((continuous_const.sub continuous_snd).mul hb))
  have hint_cont : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦
      ∫ s in (0 : ℝ)..1,
        Real.cos (s * (u t (y + h) - u t (x + h)) + (1 - s) * (u t y - u t x))) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hjoint 0 1
  exact Measurable.ite hset hint_cont.measurable measurable_const

private lemma diffSecantWeight_integrable (hK : IsInteractionKernel K) {ε : ℝ} (hε : 0 < ε)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (h : EuclideanSpace ℝ (Fin d))
    (t : ℝ) (hu_cont : Continuous (u t)) (x : EuclideanSpace ℝ (Fin d))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : Continuous f) (hf_per : IsPeriodicTorus f) :
    MeasureTheory.Integrable
      (fun y ↦ diffSecantWeight u h ε t x y * (f y - f x) * K (ε⁻¹ • (y - x)))
      MeasureTheory.volume := by
  rcases hf_per.bdd_of_continuous hf_cont with ⟨Mf, hMf⟩
  let Mf' := max Mf 0
  have hmeas : AEStronglyMeasurable
      (fun y ↦ diffSecantWeight u h ε t x y * (f y - f x) * K (ε⁻¹ • (y - x)))
      MeasureTheory.volume :=
    (((measurable_diffSecantWeight h ε t hu_cont x).mul
      (hf_cont.sub continuous_const).measurable).mul
      (hK.measurable.comp ((measurable_id.sub measurable_const).const_smul
        ε⁻¹))).aestronglyMeasurable
  refine ((hK.integrable_rescaled x hε).const_mul (2 * Mf')).mono' hmeas
    (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hK.nonneg _)]
  have hdiff : |f y - f x| ≤ 2 * Mf' := by
    calc
      |f y - f x| ≤ |f y| + |f x| := abs_sub _ _
      _ ≤ Mf' + Mf' := add_le_add ((hMf y).trans (le_max_left Mf 0))
          ((hMf x).trans (le_max_left Mf 0))
      _ = 2 * Mf' := by ring
  calc
    |diffSecantWeight u h ε t x y| * |f y - f x| * K (ε⁻¹ • (y - x))
      ≤ (1 * (2 * Mf')) * K (ε⁻¹ • (y - x)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (abs_diffSecantWeight_le_one u h ε t x y) hdiff (abs_nonneg _) zero_le_one)
          (hK.nonneg _)
    _ = 2 * Mf' * K (ε⁻¹ • (y - x)) := by ring

private lemma diffSecantWeight_pos_of_norm_fderiv_le
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (h : EuclideanSpace ℝ (Fin d))
    {M ε t : ℝ} (hM_pos : 0 < M) (hε_lt : ε < Real.pi / (4 * M))
    (hu_c1 : ContDiff ℝ 1 (u t)) (hderiv : ∀ z, ‖fderiv ℝ (u t) z‖ ≤ M)
    (x y : EuclideanSpace ℝ (Fin d)) :
    0 < diffSecantWeight u h ε t x y := by
  dsimp only [diffSecantWeight]
  split_ifs with hyx
  · have hLip := lipschitzWith_of_norm_fderiv_le hu_c1 hM_pos.le hderiv
    have hMε : M * ε ≤ Real.pi / 4 := by
      have h1 : M * ε < M * (Real.pi / (4 * M)) := mul_lt_mul_of_pos_left hε_lt hM_pos
      have h2 : M * (Real.pi / (4 * M)) = Real.pi / 4 := by field_simp [hM_pos.ne']
      linarith
    have hb : |u t y - u t x| ≤ Real.pi / 4 := by
      have h1 : dist (u t y) (u t x) ≤ M * dist y x := hLip.dist_le_mul y x
      rw [Real.dist_eq, dist_eq_norm] at h1
      exact h1.trans ((mul_le_mul_of_nonneg_left hyx hM_pos.le).trans hMε)
    have ha : |u t (y + h) - u t (x + h)| ≤ Real.pi / 4 := by
      have h1 : dist (u t (y + h)) (u t (x + h)) ≤ M * dist (y + h) (x + h) :=
        hLip.dist_le_mul (y + h) (x + h)
      rw [Real.dist_eq, dist_eq_norm, add_sub_add_right_eq_sub] at h1
      exact h1.trans ((mul_le_mul_of_nonneg_left hyx hM_pos.le).trans hMε)
    exact integral_cos_convex_pos ha hb
  · exact zero_lt_one

private lemma nonlocalSinOp_sub_translate_eq_linearOp (hK : IsInteractionKernel K) {ε : ℝ}
    (hε : 0 < ε) {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (h : EuclideanSpace ℝ (Fin d))
    (t : ℝ) (hu_cont : Continuous (u t)) (x : EuclideanSpace ℝ (Fin d)) :
    nonlocalSinOp d K ε (u t) (x + h) - nonlocalSinOp d K ε (u t) x =
      nonlocalLinearOp d K ε (diffSecantWeight u h ε t) (fun y ↦ u t (y + h) - u t y) x := by
  have hshift :
      (∫ z, Real.sin (u t z - u t (x + h)) * K (ε⁻¹ • (z - (x + h)))) =
      ∫ y, Real.sin (u t (y + h) - u t (x + h)) * K (ε⁻¹ • (y - x)) := by
    rw [← integral_add_right_eq_self
      (fun z ↦ Real.sin (u t z - u t (x + h)) * K (ε⁻¹ • (z - (x + h)))) h]
    congr 1; ext y
    rw [add_sub_add_right_eq_sub]
  have hint1 : MeasureTheory.Integrable
      (fun y ↦ Real.sin (u t (y + h) - u t (x + h)) * K (ε⁻¹ • (y - x)))
      MeasureTheory.volume := by
    have h1 := (integrable_sin_sub_mul_rescaled hK hε hu_cont (x + h)).comp_add_right h
    simpa only [Function.comp_apply, add_sub_add_right_eq_sub] using h1
  have hint2 := integrable_sin_sub_mul_rescaled hK hε hu_cont x
  rw [nonlocalSinOp_apply, nonlocalSinOp_apply, nonlocalLinearOp_apply, hshift, ← mul_sub,
    ← integral_sub hint1 hint2]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [← sub_mul]
  by_cases hyx : ‖y - x‖ ≤ ε
  · dsimp only [diffSecantWeight]
    split_ifs
    rw [sin_sub_sin_eq_integral_cos]
    have hdiff : (u t (y + h) - u t (x + h)) - (u t y - u t x) =
        (u t (y + h) - u t y) - (u t (x + h) - u t x) := by ring
    rw [hdiff]
  · have hnorm_gt : 1 < ‖ε⁻¹ • (y - x)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε)]
      have h1 : ε⁻¹ * ε < ε⁻¹ * ‖y - x‖ :=
        mul_lt_mul_of_pos_left (lt_of_not_ge hyx) (inv_pos.mpr hε)
      rwa [inv_mul_cancel₀ hε.ne'] at h1
    rw [hK.eq_zero_of_one_lt_norm hnorm_gt, mul_zero, mul_zero]

private lemma norm_fderiv_integralSol_le_of_bound_M (hK : IsInteractionKernel K) {ε : ℝ}
    (hε : 0 < ε) {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {k : Fin d → ℤ}
    (hu₀_per : IsPseudoPeriodicWith u₀ k) (hu₀_c1 : ContDiff ℝ 1 u₀)
    {M₁ : ℝ} (hM₁_nn : 0 ≤ M₁) (hM₁ : ∀ x, ‖fderiv ℝ u₀ x‖ ≤ M₁)
    {M T' : ℝ} (hM_pos : 0 < M) (hε_lt : ε < Real.pi / (4 * M)) (hT' : 0 ≤ T')
    (hM_bound : ∀ t ∈ Set.Icc 0 T', ∀ x, ‖fderiv ℝ (integralSol d K ε u₀ t) x‖ ≤ M) :
    ∀ t ∈ Set.Icc 0 T', ∀ x, ‖fderiv ℝ (integralSol d K ε u₀ t) x‖ ≤ (t + 1) * M₁ := by
  let u := integralSol d K ε u₀
  have hu₀_lip : ∀ x h : EuclideanSpace ℝ (Fin d), |u₀ (x + h) - u₀ x| ≤ M₁ * ‖h‖ := by
    intro x h
    have hLip := lipschitzWith_of_norm_fderiv_le hu₀_c1 hM₁_nn hM₁
    have h1 : dist (u₀ (x + h)) (u₀ x) ≤ M₁ * dist (x + h) x := hLip.dist_le_mul (x + h) x
    simpa [Real.dist_eq, dist_eq_norm] using h1
  have hinc_all : ∀ (h : EuclideanSpace ℝ (Fin d)) (t : ℝ) (_ht : t ∈ Set.Icc 0 T')
      (x : EuclideanSpace ℝ (Fin d)), u t (x + h) - u t x ≤ (t + 1) * M₁ * ‖h‖ := by
    intro h
    let w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦ u t (x + h) - u t x
    let wBar : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t _ ↦ (t + 1) * M₁ * ‖h‖
    let Ψ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
      diffSecantWeight u h ε
    have hu_cont_Icc : ContinuousOn (Function.uncurry u) (Set.Icc 0 T' ×ˢ Set.univ) :=
      (continuous_uncurry_integralSol hK hε hu₀_per hu₀_c1).mono
        (Set.prod_mono_left Set.Icc_subset_Ici_self)
    have hw_cont : ContinuousOn (Function.uncurry w) (Set.Icc 0 T' ×ˢ Set.univ) := by
      have h1 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ u p.1 (p.2 + h))
          (Set.Icc 0 T' ×ˢ Set.univ) :=
        hu_cont_Icc.comp (continuous_fst.prodMk (continuous_snd.add continuous_const)).continuousOn
          fun p hp ↦ ⟨hp.1, trivial⟩
      exact h1.sub hu_cont_Icc
    have hwBar_cont : ContinuousOn (Function.uncurry wBar) (Set.Icc 0 T' ×ˢ Set.univ) :=
      (((continuous_fst.add continuous_const).mul continuous_const).mul
        continuous_const).continuousOn
    refine nonlocal_comparison_principle_on_Icc hK hε hT' Ψ
      (fun t ht x y ↦ diffSecantWeight_pos_of_norm_fderiv_le h hM_pos hε_lt
        (contDiff_integralSol hK hε hu₀_per hu₀_c1 ht.1) (hM_bound t ht) x y)
      (fun t ht x f hf_cont hf_per ↦ diffSecantWeight_integrable hK hε h t
        (contDiff_integralSol hK hε hu₀_per hu₀_c1 ht.1).continuous x hf_cont hf_per)
      hwBar_cont hw_cont
      (fun _ _ _ _ ↦ by simp)
      (fun t ht ↦ (isPseudoPeriodicWith_integralSol hK hε hu₀_per hu₀_c1
        ht.1).translate_sub_isPeriodicTorus h)
      (fun x ↦ by
        dsimp only [w, wBar, u]
        rw [integralSol_zero, integralSol_zero]
        linarith [(le_abs_self (u₀ (x + h) - u₀ x)).trans (hu₀_lip x h)])
      (fun _ _ ↦ M₁ * ‖h‖)
      (fun t x ↦ nonlocalLinearOp d K ε (Ψ t) (w t) x)
      (fun t _ x ↦ by
        have hd : HasDerivAt (fun s : ℝ ↦ (s + 1) * M₁ * ‖h‖) (M₁ * ‖h‖) t := by
          have h1 := ((hasDerivAt_id t).add_const (1 : ℝ)).mul_const M₁ |>.mul_const ‖h‖
          refine h1.congr_deriv ?_
          ring
        exact hd.hasDerivWithinAt)
      (fun t ht x ↦ by
        have hd1 := hasDerivAt_integralSol hK hε hu₀_per hu₀_c1 ht.1 (x + h)
        have hd2 := hasDerivAt_integralSol hK hε hu₀_per hu₀_c1 ht.1 x
        have hsub : (fun s ↦ w s x) = fun s ↦ u s (x + h) - u s x := rfl
        rw [hsub, ← nonlocalSinOp_sub_translate_eq_linearOp hK hε h t
          (contDiff_integralSol hK hε hu₀_per hu₀_c1 ht.1.le).continuous x]
        exact (hd1.sub hd2).hasDerivWithinAt)
      (fun t _ x ↦ by
        have hlin_zero : nonlocalLinearOp d K ε (Ψ t) (wBar t) x = 0 := by
          rw [nonlocalLinearOp_def]
          dsimp only [wBar]
          simp only [sub_self, mul_zero, zero_mul, integral_zero]
        rw [hlin_zero, sub_zero]
        dsimp only [w]
        rw [sub_self]
        exact mul_nonneg hM₁_nn (norm_nonneg h))
  intro t ht x
  refine norm_fderiv_le_of_increment_le (contDiff_integralSol hK hε hu₀_per hu₀_c1 ht.1)
    (mul_nonneg (by linarith [ht.1]) hM₁_nn) (fun z h ↦ ?_) x
  rw [abs_le]
  constructor
  · have hneg := hinc_all (-h) t ht (z + h)
    have hpt : z + h + -h = z := add_neg_cancel_right z h
    rw [hpt, norm_neg] at hneg
    linarith
  · exact hinc_all h t ht z

private lemma norm_fderiv_integralSol_le_CT (hK : IsInteractionKernel K) {ε : ℝ} (hε_pos : 0 < ε)
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {k : Fin d → ℤ}
    (hu₀_per : IsPseudoPeriodicWith u₀ k) (hu₀_c1 : ContDiff ℝ 1 u₀)
    {M₁ T C_T M : ℝ} (hM₁_nn : 0 ≤ M₁) (hM₁ : ∀ x, ‖fderiv ℝ u₀ x‖ ≤ M₁)
    (hT : 0 < T) (hCT_eq : C_T = (T + 1) * M₁ + 1) (hM_pos : 0 < M)
    (hCT_lt_M : C_T < M) (hε_lt : ε < Real.pi / (4 * M)) :
    ∀ t ∈ Set.Icc 0 T, ∀ x, ‖fderiv ℝ (integralSol d K ε u₀ t) x‖ ≤ C_T := by
  have hderiv_cont : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        ‖fderiv ℝ (integralSol d K ε u₀ p.1) p.2‖)
      (Set.Icc 0 T ×ˢ Set.univ) :=
    (continuousOn_fderiv_integralSol_Icc hK hε_pos hu₀_per hu₀_c1 hT.le).norm
  let E : Set ℝ :=
    {t : ℝ | t ∈ Set.Icc 0 T ∧
      ¬ ∀ x : EuclideanSpace ℝ (Fin d), ‖fderiv ℝ (integralSol d K ε u₀ t) x‖ ≤ C_T}
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨t_bad, ht_bad, x_bad, hx_bad⟩
  have hE : E.Nonempty := ⟨t_bad, ht_bad, fun hall ↦ hx_bad.not_ge (hall x_bad)⟩
  have hE_bdd : BddBelow E := ⟨0, fun _ ht ↦ ht.1.1⟩
  obtain ⟨τ, hτ_eq⟩ : ∃ τ : ℝ, τ = sInf E := ⟨sInf E, rfl⟩
  have hτ_nn : 0 ≤ τ := hτ_eq ▸ le_csInf hE fun _ ht ↦ ht.1.1
  have hτ_le_T : τ ≤ T := by
    rw [hτ_eq]
    exact (csInf_le hE_bdd ⟨ht_bad, fun hall ↦ hx_bad.not_ge (hall x_bad)⟩).trans ht_bad.2
  have hIco_le : ∀ s ∈ Set.Ico 0 τ, ∀ x, ‖fderiv ℝ (integralSol d K ε u₀ s) x‖ ≤ C_T := by
    intro s hs
    by_contra hnot_s
    have hs_E : s ∈ E := ⟨⟨hs.1, hs.2.le.trans hτ_le_T⟩, hnot_s⟩
    have hle : τ ≤ s := hτ_eq ▸ csInf_le hE_bdd hs_E
    linarith [hs.2]
  have hτ_le : ∀ x, ‖fderiv ℝ (integralSol d K ε u₀ τ) x‖ ≤ C_T := by
    rcases eq_or_lt_of_le hτ_nn with hτ0 | hτ_pos
    · intro x
      have hu0 : integralSol d K ε u₀ τ = u₀ := by
        rw [← hτ0]; exact funext (integralSol_zero d K ε u₀)
      rw [hu0, hCT_eq]
      calc
        ‖fderiv ℝ u₀ x‖ ≤ M₁ := hM₁ x
        _ ≤ (T + 1) * M₁ + 1 := by nlinarith [hT, hM₁_nn]
    · intro x
      let φ : ℝ → ℝ × EuclideanSpace ℝ (Fin d) := fun s ↦ (s, x)
      have hφ_cont : Continuous φ := Continuous.prodMk continuous_id continuous_const
      have hcont_x : ContinuousOn
          (fun s : ℝ ↦ ‖fderiv ℝ (integralSol d K ε u₀ s) x‖) (Set.Icc 0 T) := by
        change ContinuousOn
          ((fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
            ‖fderiv ℝ (integralSol d K ε u₀ p.1) p.2‖) ∘ φ) (Set.Icc 0 T)
        exact hderiv_cont.comp hφ_cont.continuousOn fun s hs ↦ ⟨hs, trivial⟩
      have hsub_Ico : Set.Ico 0 τ ⊆ Set.Icc 0 T :=
        Set.Ico_subset_Icc_self.trans (Set.Icc_subset_Icc_right hτ_le_T)
      have hcont_within : ContinuousWithinAt
          (fun s : ℝ ↦ ‖fderiv ℝ (integralSol d K ε u₀ s) x‖) (Set.Ico 0 τ) τ :=
        (hcont_x τ ⟨hτ_nn, hτ_le_T⟩).mono hsub_Ico
      have hne_Ico : (𝓝[Set.Ico 0 τ] τ).NeBot := by
        rw [nhdsWithin_neBot]
        intro U hU
        rcases Metric.mem_nhds_iff.mp hU with ⟨rU, hrU, hball⟩
        let s : ℝ := max 0 (τ - rU / 2)
        refine ⟨s, hball ?_, le_max_left 0 _, max_lt hτ_pos (by linarith)⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have hs1 : τ - rU / 2 ≤ s := le_max_right _ _
        have hs2 : s < τ := max_lt hτ_pos (by linarith)
        exact ⟨by linarith, by linarith⟩
      exact le_of_tendsto hcont_within.tendsto
        (eventually_nhdsWithin_of_forall fun s hs ↦ hIco_le s hs x)
  have hτ_lt_T : τ < T := by
    refine lt_of_le_of_ne hτ_le_T fun hτT ↦ ?_
    have hT_le : ∀ x, ‖fderiv ℝ (integralSol d K ε u₀ T) x‖ ≤ C_T := hτT ▸ hτ_le
    rcases eq_or_lt_of_le ht_bad.2 with rfl | hlt
    · exact hx_bad.not_ge (hT_le x_bad)
    · exact hx_bad.not_ge (hIco_le t_bad ⟨ht_bad.1, hτT ▸ hlt⟩ x_bad)
  have hcover : ∀ x ∈ torusBox d,
      ∃ r > 0, ∀ p ∈ Metric.ball (τ, x) r ∩ (Set.Icc 0 T ×ˢ Set.univ),
        ‖fderiv ℝ (integralSol d K ε u₀ p.1) p.2‖ < M := by
    intro x _
    have hc := Metric.continuousWithinAt_iff.mp
      (hderiv_cont (τ, x) ⟨⟨hτ_nn, hτ_le_T⟩, trivial⟩)
      (M - C_T) (sub_pos.mpr hCT_lt_M)
    rcases hc with ⟨r, hr_pos, hr_spec⟩
    refine ⟨r, hr_pos, fun p hp ↦ ?_⟩
    have hdist := hr_spec hp.2 hp.1
    rw [Real.dist_eq, abs_lt] at hdist
    linarith [hτ_le x]
  choose r hr_pos hr_spec using hcover
  classical
  let r_ext : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ if hx : x ∈ torusBox d then r x hx else 1
  have hr_ext_pos : ∀ x, 0 < r_ext x := fun x ↦ by
    dsimp only [r_ext]
    split_ifs with hx
    · exact hr_pos x hx
    · exact zero_lt_one
  have hr_ext_spec : ∀ x ∈ torusBox d,
      ∀ p ∈ Metric.ball (τ, x) (r_ext x) ∩ (Set.Icc 0 T ×ˢ Set.univ),
        ‖fderiv ℝ (integralSol d K ε u₀ p.1) p.2‖ < M := by
    intro x hx p hp
    have hreq : r_ext x = r x hx := by
      dsimp only [r_ext]
      split_ifs
      rfl
    rw [hreq] at hp
    exact hr_spec x hx p hp
  have hsubcover := (isCompact_torusBox d).elim_nhds_subcover
    (fun x : EuclideanSpace ℝ (Fin d) ↦ Metric.ball x (r_ext x / 2))
    fun x _ ↦ Metric.ball_mem_nhds x (half_pos (hr_ext_pos x))
  rcases hsubcover with ⟨F, hF_mem, hF_cov⟩
  have hF_ne : F.Nonempty := by
    rcases torusBox_nonempty d with ⟨x₀, hx₀⟩
    have hmem := hF_cov hx₀
    simp only [Set.mem_iUnion] at hmem
    rcases hmem with ⟨x, hxF, _⟩
    exact ⟨x, hxF⟩
  let δ_box : ℝ := F.inf' hF_ne fun x ↦ r_ext x / 2
  have hδ_box_pos : 0 < δ_box := by
    rw [Finset.lt_inf'_iff]
    intro x _
    exact half_pos (hr_ext_pos x)
  obtain ⟨δ, hδ_eq⟩ : ∃ δ : ℝ, δ = min ((T - τ) / 2) δ_box := ⟨_, rfl⟩
  have hδ_pos : 0 < δ := by
    rw [hδ_eq]
    exact lt_min (half_pos (sub_pos.mpr hτ_lt_T)) hδ_box_pos
  have hτδ_le_T : τ + δ ≤ T := by
    have h1 : δ ≤ (T - τ) / 2 := hδ_eq ▸ min_le_left _ _
    linarith
  have hM_on : ∀ s ∈ Set.Icc 0 (τ + δ), ∀ z, ‖fderiv ℝ (integralSol d K ε u₀ s) z‖ ≤ M := by
    intro s hs z
    by_cases hsτ : s ≤ τ
    · rcases eq_or_lt_of_le hsτ with rfl | hlt
      · exact (hτ_le z).trans hCT_lt_M.le
      · exact (hIco_le s ⟨hs.1, hlt⟩ z).trans hCT_lt_M.le
    · push Not at hsτ
      have hmod_box : torusMod z ∈ torusBox d := torusMod_mem_torusBox z
      have hmem := hF_cov hmod_box
      simp only [Set.mem_iUnion] at hmem
      rcases hmem with ⟨x, hxF, hball⟩
      have hx_box : x ∈ torusBox d := hF_mem x hxF
      have hδ_le_r : δ ≤ r_ext x / 2 :=
        (hδ_eq ▸ min_le_right _ _).trans (Finset.inf'_le (f := fun y ↦ r_ext y / 2) hxF)
      have hp_ball : (s, torusMod z) ∈ Metric.ball (τ, x) (r_ext x) := by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        constructor
        · rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hsτ)]
          linarith [hs.2, hr_ext_pos x]
        · exact lt_trans hball (half_lt_self (hr_ext_pos x))
      have hp_Icc : (s, torusMod z) ∈ Set.Icc 0 T ×ˢ Set.univ :=
        ⟨⟨hs.1, hs.2.trans hτδ_le_T⟩, trivial⟩
      have hlt_M := hr_ext_spec x hx_box (s, torusMod z) ⟨hp_ball, hp_Icc⟩
      rcases torusMod_sub_eq_period z with ⟨m, hm⟩
      have hz_eq : z = torusMod z + periodShift m := by rw [← hm, add_sub_cancel]
      have hper_fd := (isPseudoPeriodicWith_integralSol hK hε_pos hu₀_per hu₀_c1
        hs.1).fderiv_periodic (torusMod z) m
      rw [hz_eq, hper_fd]
      exact hlt_M.le
  have hCT_on := norm_fderiv_integralSol_le_of_bound_M hK hε_pos hu₀_per hu₀_c1
    hM₁_nn hM₁ hM_pos hε_lt (hτ_nn.trans (le_add_of_nonneg_right hδ_pos.le)) hM_on
  have hlb : τ + δ ≤ τ := by
    conv_rhs => rw [hτ_eq]
    refine le_csInf hE fun t htE ↦ ?_
    by_contra hlt_t
    push Not at hlt_t
    have ht_sub : t ∈ Set.Icc 0 (τ + δ) := ⟨htE.1.1, hlt_t.le⟩
    refine htE.2 fun x ↦ (hCT_on t ht_sub x).trans ?_
    rw [hCT_eq]
    nlinarith [htE.1.2, hM₁_nn]
  linarith

/-- Lemma `lem:lip` (`main_black.tex`, lines 759--833): for every finite horizon $T > 0$ and
pseudo-periodic initial datum $u_0 \in C^1(\mathbb{R}^d)$, there exist $\varepsilon_0 > 0$ and
$C_T \ge 0$ such that $u^{I, \varepsilon}(t, \cdot)$ is $C_T$-Lipschitz on $\mathbb{R}^d$
uniformly for all $\varepsilon \in (0, \varepsilon_0)$ and $t \in [0, T]$. -/
theorem exists_uniform_lipschitz_integralSol (hK : IsInteractionKernel K)
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {k : Fin d → ℤ}
    (hu₀_per : IsPseudoPeriodicWith u₀ k) (hu₀_c1 : ContDiff ℝ 1 u₀)
    {T : ℝ} (hT : 0 < T) :
    ∃ ε₀ > 0, ∃ (C_T : ℝ) (hCT : 0 ≤ C_T),
      ∀ ε ∈ Set.Ioo 0 ε₀, ∀ t ∈ Set.Icc 0 T,
        LipschitzWith ⟨C_T, hCT⟩ (integralSol d K ε u₀ t) := by
  rcases bddAbove_norm_fderiv_of_isPseudoPeriodicWith hu₀_per hu₀_c1 with ⟨M₁', hM₁'⟩
  obtain ⟨M₁, hM₁_eq⟩ : ∃ M₁ : ℝ, M₁ = max M₁' 0 := ⟨_, rfl⟩
  have hM₁_nn : 0 ≤ M₁ := hM₁_eq ▸ le_max_right M₁' 0
  have hM₁ : ∀ x, ‖fderiv ℝ u₀ x‖ ≤ M₁ := fun x ↦ (hM₁' x).trans (hM₁_eq ▸ le_max_left M₁' 0)
  obtain ⟨C_T, hCT_eq⟩ : ∃ C_T : ℝ, C_T = (T + 1) * M₁ + 1 := ⟨_, rfl⟩
  have hCT_pos : 0 < C_T := by rw [hCT_eq]; positivity
  obtain ⟨M, hM_eq⟩ : ∃ M : ℝ, M = 2 * C_T := ⟨_, rfl⟩
  have hM_pos : 0 < M := by rw [hM_eq]; positivity
  have hCT_lt_M : C_T < M := by linarith
  obtain ⟨ε₀, hε₀_eq⟩ : ∃ ε₀ : ℝ, ε₀ = min 1 (Real.pi / (4 * M)) := ⟨_, rfl⟩
  have hε₀_pos : 0 < ε₀ := by
    rw [hε₀_eq]; exact lt_min zero_lt_one (div_pos Real.pi_pos (by positivity))
  refine ⟨ε₀, hε₀_pos, C_T, hCT_pos.le, fun ε hε ↦ ?_⟩
  have hε_pos : 0 < ε := hε.1
  have hε_lt : ε < Real.pi / (4 * M) :=
    lt_of_lt_of_le hε.2 (hε₀_eq ▸ min_le_right _ _)
  have hbound := norm_fderiv_integralSol_le_CT hK hε_pos hu₀_per hu₀_c1
    hM₁_nn hM₁ hT hCT_eq hM_pos hCT_lt_M hε_lt
  exact fun t ht ↦ lipschitzWith_of_norm_fderiv_le
    (contDiff_integralSol hK hε_pos hu₀_per hu₀_c1 ht.1) hCT_pos.le (hbound t ht)

end UniformLipschitz

/-! ### Time-derivative and time-Lipschitz estimates (`main_black.tex`, lines 1057--1066) -/

section TimeLipschitz

variable {d : ℕ} {K : EuclideanSpace ℝ (Fin d) → ℝ}

private lemma abs_sin_le_abs (x : ℝ) : |Real.sin x| ≤ |x| := by
  have h := convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun _ _ ↦ Real.differentiableAt_sin)
    (fun z _ ↦ by rw [Real.deriv_sin, Real.norm_eq_abs]; exact Real.abs_cos_le_one z)
    (Set.mem_univ 0) (Set.mem_univ x)
  simpa [Real.norm_eq_abs] using h

/-- Pointwise $O(\varepsilon^{-1})$ bound on the nonlocal sinusoidal operator for a spatially
$L$-Lipschitz function (`main_black.tex`, lines 1058--1061):
$|\mathcal{N}_\varepsilon(f)(x)| \le L \kappa_1 \varepsilon^{-1}$. -/
theorem abs_nonlocalSinOp_le_of_lipschitzWith (hK : IsInteractionKernel K) {ε : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ} (hL : 0 ≤ L) (hf : LipschitzWith ⟨L, hL⟩ f)
    (x : EuclideanSpace ℝ (Fin d)) :
    |nonlocalSinOp d K ε f x| ≤ L * kernelMoment K 1 * ε⁻¹ := by
  have hsf_pos : 0 < (unitBallVolume d * ε ^ (d + 2))⁻¹ :=
    inv_pos.mpr (mul_pos (unitBallVolume_pos d) (pow_pos hε (d + 2)))
  rw [nonlocalSinOp_apply, abs_mul, abs_of_pos hsf_pos, ← Real.norm_eq_abs]
  have hint_dom : MeasureTheory.Integrable
      (fun y ↦ L * (‖y - x‖ ^ 1 * K (ε⁻¹ • (y - x)))) MeasureTheory.volume :=
    (hK.integrable_norm_pow_rescaled x hε 1).const_mul L
  have hint_le :
      ‖∫ y, Real.sin (f y - f x) * K (ε⁻¹ • (y - x))‖ ≤
        L * (ε ^ (d + 1) * unitBallVolume d * kernelMoment K 1) := by
    calc
      ‖∫ y, Real.sin (f y - f x) * K (ε⁻¹ • (y - x))‖
        ≤ ∫ y, ‖Real.sin (f y - f x) * K (ε⁻¹ • (y - x))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y, L * (‖y - x‖ ^ 1 * K (ε⁻¹ • (y - x))) := by
          refine integral_mono (integrable_sin_sub_mul_rescaled hK hε hf.continuous x).norm
            hint_dom fun y ↦ ?_
          dsimp only
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK.nonneg _), pow_one, ← mul_assoc]
          have hlip_y : |f y - f x| ≤ L * ‖y - x‖ := by
            have h1 : dist (f y) (f x) ≤ L * dist y x := hf.dist_le_mul y x
            simpa [Real.dist_eq, dist_eq_norm] using h1
          exact mul_le_mul_of_nonneg_right
            ((abs_sin_le_abs (f y - f x)).trans hlip_y) (hK.nonneg _)
      _ = L * (ε ^ (d + 1) * unitBallVolume d * kernelMoment K 1) := by
          rw [integral_const_mul, integral_norm_pow_rescaled K x hε 1]
          simp
  calc
    (unitBallVolume d * ε ^ (d + 2))⁻¹ *
        ‖∫ y, Real.sin (f y - f x) * K (ε⁻¹ • (y - x))‖
      ≤ (unitBallVolume d * ε ^ (d + 2))⁻¹ *
          (L * (ε ^ (d + 1) * unitBallVolume d * kernelMoment K 1)) :=
        mul_le_mul_of_nonneg_left hint_le hsf_pos.le
    _ = L * kernelMoment K 1 * ε⁻¹ := by
        have hvol : unitBallVolume d ≠ 0 := unitBallVolume_ne_zero d
        have hε0 : ε ≠ 0 := hε.ne'
        have hpow : ε ^ (d + 2) = ε ^ (d + 1) * ε := pow_succ ε (d + 1)
        rw [hpow]
        field_simp [hvol, hε0]

/-- Time-Lipschitz estimate on $[0, T]$ (`main_black.tex`, lines 1063--1066): if
$u^{I, \varepsilon}(t, \cdot)$ is $L$-Lipschitz for every $t \in [0, T]$, then
$|u^{I, \varepsilon}(t_1, x) - u^{I, \varepsilon}(t_2, x)| \le
  L \kappa_1 \varepsilon^{-1} |t_1 - t_2|$
for all $t_1, t_2 \in [0, T]$ and $x \in \mathbb{R}^d$. -/
theorem abs_integralSol_sub_le (hK : IsInteractionKernel K) {ε : ℝ} (hε : 0 < ε)
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {k : Fin d → ℤ}
    (hu₀_per : IsPseudoPeriodicWith u₀ k) (hu₀_c1 : ContDiff ℝ 1 u₀)
    {T L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ t ∈ Set.Icc 0 T, LipschitzWith ⟨L, hL⟩ (integralSol d K ε u₀ t))
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc 0 T) (ht₂ : t₂ ∈ Set.Icc 0 T)
    (x : EuclideanSpace ℝ (Fin d)) :
    |integralSol d K ε u₀ t₁ x - integralSol d K ε u₀ t₂ x| ≤
      L * kernelMoment K 1 * ε⁻¹ * |t₁ - t₂| := by
  have hg_cont : ContinuousOn (fun s ↦ nonlocalSinOp d K ε (integralSol d K ε u₀ s) x)
      (Set.Icc 0 T) :=
    continuousOn_nonlocalSinOp_integralSol_Icc hK hε hu₀_per hu₀_c1 T x
  have h0T : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, ht₁.1.trans ht₁.2⟩
  have hInt02 : IntervalIntegrable
      (fun s ↦ nonlocalSinOp d K ε (integralSol d K ε u₀ s) x) MeasureTheory.volume 0 t₂ :=
    (hg_cont.mono (Set.uIcc_subset_Icc h0T ht₂)).intervalIntegrable
  have hInt21 : IntervalIntegrable
      (fun s ↦ nonlocalSinOp d K ε (integralSol d K ε u₀ s) x) MeasureTheory.volume t₂ t₁ :=
    (hg_cont.mono (Set.uIcc_subset_Icc ht₂ ht₁)).intervalIntegrable
  have hdiff_eq : integralSol d K ε u₀ t₁ x - integralSol d K ε u₀ t₂ x =
      ∫ s in t₂..t₁, nonlocalSinOp d K ε (integralSol d K ε u₀ s) x := by
    rw [integralSol_eq_fixedPoint hK hε hu₀_per hu₀_c1 ht₁.1 x,
      integralSol_eq_fixedPoint hK hε hu₀_per hu₀_c1 ht₂.1 x,
      nonlocalPicardMap_apply, nonlocalPicardMap_apply, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_add_adjacent_intervals hInt02 hInt21, add_sub_cancel_left]
  rw [hdiff_eq, ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
  rw [Real.norm_eq_abs]
  have hs_Icc : s ∈ Set.Icc 0 T :=
    Set.uIcc_subset_Icc ht₂ ht₁ (Set.Ioc_subset_Icc_self hs)
  exact abs_nonlocalSinOp_le_of_lipschitzWith hK hε hL (hLip s hs_Icc) x

end TimeLipschitz

end Papers.arxiv_2402_15311
