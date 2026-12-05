module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangting Yu, Shiwei Lan, Kookjin Lee, Alex
   Mahalov, "The Reconstruction of the Space-Dependent Thermal Conductivity from Sparse
   Temperature Measurements", arXiv:2410.22822, https://arxiv.org/abs/2410.22822. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22822.ContinuousModel1D

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Continuous Periodic Thermal Conductivity Model (2D Torus)

This module formalizes the two-dimensional continuous periodic thermal diffusion theorems on
`AddCircle (1 : ℝ) × AddCircle (1 : ℝ)` (`ℝ² / ℤ²`) from Section 2.1 of Yu, Lan, Lee, and
Mahalov (`arXiv:2410.22822`):

1. **2D Non-recoverability of conductivity**: when `∇u(0, ·) = 0` and `∇f(t, ·) = 0`, any
   classical 2D periodic solution reduces to `u(t, x, y) = u₀(0, 0) + ∫₀ᵗ f(s, 0, 0) ds`,
   independent of `a(x, y)`.
2. **2D Lipschitz dependence on conductivity**: for non-degenerate smooth conductivities bounded
   below by `m > 0`, the forward map `a ↦ u(·, ·; a)` is Lipschitz from `L^∞([0, 1]²)` to
   `L²_t L²_x([0, T] × [0, 1]²)`, proved via 2D periodic energy estimates and Grönwall's
   inequality.

All proofs use standard Lean axioms.

## Source correspondence

- Proposition 2.1 (2D): `non_recoverability_2d`, `non_recoverability_indistinguishable_2d`,
  `non_recoverability_concrete_2d`.
- Lemma 2.2 (2D): `lipschitz_dependence_2d`, `joint_hypotheses_concrete_2d`.
-/

public section

namespace Papers.arxiv_2410_22822

open MeasureTheory Set Filter

/-! ### 1. 2D Calculus & Double-Integral Helpers -/

private lemma hasDerivAt_t_2d {u : ℝ → ℝ × ℝ → ℝ} (hu : ContDiff ℝ 2 (Function.uncurry u))
    (t : ℝ) (p : ℝ × ℝ) : HasDerivAt (fun s ↦ u s p) (deriv (fun s ↦ u s p) t) t :=
  ((hu.differentiable (by decide)).comp (differentiable_id.prodMk (differentiable_const p))
    t).hasDerivAt

private lemma hasDerivAt_x_2d {u : ℝ → ℝ × ℝ → ℝ} (hu : ContDiff ℝ 2 (Function.uncurry u))
    (t x y : ℝ) : HasDerivAt (fun x' ↦ u t (x', y)) (deriv (fun x' ↦ u t (x', y)) x) x :=
  ((hu.differentiable (by decide)).comp
    ((differentiable_const t).prodMk (differentiable_id.prodMk (differentiable_const y)))
    x).hasDerivAt

private lemma hasDerivAt_y_2d {u : ℝ → ℝ × ℝ → ℝ} (hu : ContDiff ℝ 2 (Function.uncurry u))
    (t x y : ℝ) : HasDerivAt (fun y' ↦ u t (x, y')) (deriv (fun y' ↦ u t (x, y')) y) y :=
  ((hu.differentiable (by decide)).comp
    ((differentiable_const t).prodMk ((differentiable_const x).prodMk differentiable_id))
    y).hasDerivAt

private lemma continuous_slice_2d {g : ℝ → ℝ × ℝ → ℝ}
    (hg : Continuous (Function.uncurry g)) (t : ℝ) : Continuous (g t) :=
  hg.comp (continuous_const.prodMk continuous_id)

private lemma hasDerivAt_intervalIntegral_zero_one_2d {F : ℝ → ℝ → ℝ}
    (hF : ContDiff ℝ 1 (Function.uncurry F)) (t : ℝ) :
    HasDerivAt (fun s ↦ ∫ x in (0 : ℝ)..1, F s x)
      (∫ x in (0 : ℝ)..1, deriv (fun s ↦ F s x) t) t := by
  have h := (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (a := 0) (b := 1) Filter.univ_mem hF.contDiffOn (x₀ := t)).hasDerivAt
  have hcont_fderiv : Continuous (fun x ↦ fderiv ℝ (fun s ↦ F s x) t) := by
    have heq : (fun x ↦ fderiv ℝ (fun s ↦ F s x) t) =
        fun x ↦ ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ →L[ℝ] ℝ)
          (fderiv ℝ (Function.uncurry F) (t, x) (1, 0)) := by
      funext x; refine ContinuousLinearMap.ext fun y ↦ ?_
      have h1 : HasFDerivAt (Function.uncurry F) (fderiv ℝ (Function.uncurry F) (t, x)) (t, x) :=
        (hF.differentiable (by decide) (t, x)).hasFDerivAt
      have h2 : HasFDerivAt (fun s : ℝ ↦ (s, x)) (ContinuousLinearMap.inl ℝ ℝ ℝ) t :=
        (hasFDerivAt_id t).prodMk (hasFDerivAt_const x t)
      have h3 := DFunLike.congr_fun (h1.comp t h2).fderiv 1
      simp only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
        ContinuousLinearMap.toSpanSingleton_apply, smul_apply,
        one_apply_eq_self, smul_eq_mul] at h3 ⊢
      calc (fderiv ℝ (fun s ↦ F s x) t) y = (fderiv ℝ (fun s ↦ F s x) t) (y • 1) := by simp
        _ = y * (fderiv ℝ (fun x_1 ↦ Function.uncurry F (x_1, x)) t) 1 := by
          rw [map_smul, smul_eq_mul, mul_comm]; simp [Function.uncurry, mul_comm]
        _ = fderiv ℝ (Function.uncurry F) (t, x) (1, 0) * y := by rw [h3, mul_comm]
    rw [heq]
    exact (ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ →L[ℝ] ℝ)).continuous.comp
      ((hF.continuous_fderiv_apply (by decide)).comp
        ((continuous_const.prodMk continuous_id).prodMk continuous_const))
  have hint : IntegrableOn (fun x ↦ fderiv ℝ (fun s ↦ F s x) t) (Set.Ioc 0 1) volume :=
    hcont_fderiv.integrableOn_Ioc
  have happly : (∫ x in (0 : ℝ)..1, fderiv ℝ (fun s ↦ F s x) t) 1 =
      ∫ x in (0 : ℝ)..1, deriv (fun s ↦ F s x) t := by
    simp only [intervalIntegral.integral_of_le zero_le_one]
    exact ContinuousLinearMap.integral_apply hint 1
  rwa [happly] at h

private lemma contDiff_fderiv_dir_2d {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} (hg : ContDiff ℝ 2 g) (v : E) : ContDiff ℝ 1 (fun p : E ↦ fderiv ℝ g p v) :=
  (hg.comp contDiff_snd).fderiv_apply contDiff_id contDiff_const
    (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)

private lemma hasDerivAt_pair_left_2d (x y : ℝ) :
    HasDerivAt (fun x' : ℝ ↦ (x', y)) ((1 : ℝ), (0 : ℝ)) x :=
  (hasDerivAt_id x).prodMk (hasDerivAt_const x y)

private lemma hasDerivAt_pair_right_2d (x y : ℝ) :
    HasDerivAt (fun y' : ℝ ↦ (x, y')) ((0 : ℝ), (1 : ℝ)) y :=
  (hasDerivAt_const y x).prodMk (hasDerivAt_id y)

private lemma hasDerivAt_triple_mid_2d (t x y : ℝ) :
    HasDerivAt (fun x' : ℝ ↦ (t, (x', y))) ((0 : ℝ), ((1 : ℝ), (0 : ℝ))) x :=
  (hasDerivAt_const x t).prodMk (hasDerivAt_pair_left_2d x y)

private lemma hasDerivAt_triple_right_2d (t x y : ℝ) :
    HasDerivAt (fun y' : ℝ ↦ (t, (x, y'))) ((0 : ℝ), ((0 : ℝ), (1 : ℝ))) y :=
  (hasDerivAt_const y t).prodMk (hasDerivAt_pair_right_2d x y)

private lemma deriv_comp_dir_2d {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} (hg : ContDiff ℝ 2 g) {γ : ℝ → E} {v : E} {x : ℝ} (hγ : HasDerivAt γ v x) :
    deriv (fun s ↦ g (γ s)) x = fderiv ℝ g (γ x) v :=
  ((hg.differentiable (by decide) (γ x)).hasFDerivAt.comp_hasDerivAt x hγ).deriv

private lemma contDiff_partial_x_2d {u : ℝ → ℝ × ℝ → ℝ} (hu : ContDiff ℝ 2 (Function.uncurry u)) :
    ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ deriv (fun x' ↦ u q.1 (x', q.2.2)) q.2.1) := by
  have heq : (fun q : ℝ × ℝ × ℝ ↦ deriv (fun x' ↦ u q.1 (x', q.2.2)) q.2.1) =
      fun q : ℝ × ℝ × ℝ ↦ fderiv ℝ (Function.uncurry u) q (0, (1, 0)) :=
    funext fun ⟨t, x, y⟩ ↦ deriv_comp_dir_2d hu (hasDerivAt_triple_mid_2d t x y)
  rw [heq]; exact contDiff_fderiv_dir_2d hu (0, (1, 0))

private lemma contDiff_partial_y_2d {u : ℝ → ℝ × ℝ → ℝ} (hu : ContDiff ℝ 2 (Function.uncurry u)) :
    ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ deriv (fun y' ↦ u q.1 (q.2.1, y')) q.2.2) := by
  have heq : (fun q : ℝ × ℝ × ℝ ↦ deriv (fun y' ↦ u q.1 (q.2.1, y')) q.2.2) =
      fun q : ℝ × ℝ × ℝ ↦ fderiv ℝ (Function.uncurry u) q (0, (0, 1)) :=
    funext fun ⟨t, x, y⟩ ↦ deriv_comp_dir_2d hu (hasDerivAt_triple_right_2d t x y)
  rw [heq]; exact contDiff_fderiv_dir_2d hu (0, (0, 1))

private lemma hasDerivAt_flux_x_2d {c : ℝ × ℝ → ℝ} {ux : ℝ → ℝ × ℝ → ℝ}
    (hc_diff : ContDiff ℝ 2 c) (hux_c1 : ContDiff ℝ 1 (Function.uncurry ux)) (t x y : ℝ) :
    HasDerivAt (fun x' ↦ c (x', y) * ux t (x', y))
      (fderiv ℝ c (x, y) (1, 0) * ux t (x, y) +
        c (x, y) * fderiv ℝ (Function.uncurry ux) (t, (x, y)) (0, (1, 0))) x := by
  have hc_d : HasDerivAt (fun x' ↦ c (x', y)) (fderiv ℝ c (x, y) (1, 0)) x := by
    simpa [Function.comp_def] using
      (hc_diff.differentiable (by decide) (x, y)).hasFDerivAt.comp_hasDerivAt x
        (hasDerivAt_pair_left_2d x y)
  have hux_d : HasDerivAt (fun x' ↦ ux t (x', y))
      (fderiv ℝ (Function.uncurry ux) (t, (x, y)) (0, (1, 0))) x := by
    simpa [Function.comp_def] using
      (hux_c1.differentiable (by decide) (t, (x, y))).hasFDerivAt.comp_hasDerivAt x
        (hasDerivAt_triple_mid_2d t x y)
  exact hc_d.mul hux_d

private lemma hasDerivAt_flux_y_2d {c : ℝ × ℝ → ℝ} {uy : ℝ → ℝ × ℝ → ℝ}
    (hc_diff : ContDiff ℝ 2 c) (huy_c1 : ContDiff ℝ 1 (Function.uncurry uy)) (t x y : ℝ) :
    HasDerivAt (fun y' ↦ c (x, y') * uy t (x, y'))
      (fderiv ℝ c (x, y) (0, 1) * uy t (x, y) +
        c (x, y) * fderiv ℝ (Function.uncurry uy) (t, (x, y)) (0, (0, 1))) y := by
  have hc_d : HasDerivAt (fun y' ↦ c (x, y')) (fderiv ℝ c (x, y) (0, 1)) y := by
    simpa [Function.comp_def] using
      (hc_diff.differentiable (by decide) (x, y)).hasFDerivAt.comp_hasDerivAt y
        (hasDerivAt_pair_right_2d x y)
  have huy_d : HasDerivAt (fun y' ↦ uy t (x, y'))
      (fderiv ℝ (Function.uncurry uy) (t, (x, y)) (0, (0, 1))) y := by
    simpa [Function.comp_def] using
      (huy_c1.differentiable (by decide) (t, (x, y))).hasFDerivAt.comp_hasDerivAt y
        (hasDerivAt_triple_right_2d t x y)
  exact hc_d.mul huy_d

private lemma continuous_deriv_flux_x_2d {c : ℝ × ℝ → ℝ} {ux : ℝ → ℝ × ℝ → ℝ}
    (hc_diff : ContDiff ℝ 2 c) (hux_c1 : ContDiff ℝ 1 (Function.uncurry ux)) (t : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (fun x' ↦ c (x', p.2) * ux t (x', p.2)) p.1) := by
  rw [show (fun p : ℝ × ℝ ↦ deriv (fun x' ↦ c (x', p.2) * ux t (x', p.2)) p.1) =
      fun p : ℝ × ℝ ↦ fderiv ℝ c (p.1, p.2) (1, 0) * ux t (p.1, p.2) +
        c (p.1, p.2) * fderiv ℝ (Function.uncurry ux) (t, (p.1, p.2)) (0, (1, 0)) from
    funext fun ⟨x, y⟩ ↦ (hasDerivAt_flux_x_2d hc_diff hux_c1 t x y).deriv]
  exact (((hc_diff.continuous_fderiv_apply (by decide)).comp
      (continuous_id.prodMk continuous_const)).mul (continuous_slice_2d hux_c1.continuous t)).add
    (hc_diff.continuous.mul ((hux_c1.continuous_fderiv_apply (by decide)).comp
      ((continuous_const.prodMk continuous_id).prodMk continuous_const)))

private lemma continuous_deriv_flux_y_2d {c : ℝ × ℝ → ℝ} {uy : ℝ → ℝ × ℝ → ℝ}
    (hc_diff : ContDiff ℝ 2 c) (huy_c1 : ContDiff ℝ 1 (Function.uncurry uy)) (t : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (fun y' ↦ c (p.1, y') * uy t (p.1, y')) p.2) := by
  rw [show (fun p : ℝ × ℝ ↦ deriv (fun y' ↦ c (p.1, y') * uy t (p.1, y')) p.2) =
      fun p : ℝ × ℝ ↦ fderiv ℝ c (p.1, p.2) (0, 1) * uy t (p.1, p.2) +
        c (p.1, p.2) * fderiv ℝ (Function.uncurry uy) (t, (p.1, p.2)) (0, (0, 1)) from
    funext fun ⟨x, y⟩ ↦ (hasDerivAt_flux_y_2d hc_diff huy_c1 t x y).deriv]
  exact (((hc_diff.continuous_fderiv_apply (by decide)).comp
      (continuous_id.prodMk continuous_const)).mul (continuous_slice_2d huy_c1.continuous t)).add
    (hc_diff.continuous.mul ((huy_c1.continuous_fderiv_apply (by decide)).comp
      ((continuous_const.prodMk continuous_id).prodMk continuous_const)))

private lemma continuous_inner_integral {g : ℝ × ℝ → ℝ} (hg : Continuous g) :
    Continuous (fun x ↦ ∫ y in (0 : ℝ)..1, g (x, y)) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun x y ↦ g (x, y)) hg 0 1

private lemma double_integral_const_mul (c : ℝ) (g : ℝ → ℝ → ℝ) :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, c * g x y) =
      c * ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, g x y := by
  simp only [intervalIntegral.integral_const_mul]

private lemma double_integral_add {g₁ g₂ : ℝ × ℝ → ℝ} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, g₁ (x, y)) +
      (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, g₂ (x, y)) =
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, (g₁ (x, y) + g₂ (x, y)) := by
  rw [← intervalIntegral.integral_add ((continuous_inner_integral hg₁).intervalIntegrable 0 1)
    ((continuous_inner_integral hg₂).intervalIntegrable 0 1)]
  exact intervalIntegral.integral_congr fun x _ ↦ (intervalIntegral.integral_add
    ((hg₁.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1)
    ((hg₂.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1)).symm

private lemma double_integral_sub {g₁ g₂ : ℝ × ℝ → ℝ} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, g₁ (x, y)) -
      (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, g₂ (x, y)) =
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, (g₁ (x, y) - g₂ (x, y)) := by
  have h := double_integral_add hg₁ hg₂.neg
  simp only [Pi.neg_apply, intervalIntegral.integral_neg, ← sub_eq_add_neg] at h; exact h

private lemma double_integral_mono_on {g₁ g₂ : ℝ × ℝ → ℝ}
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (hle : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, g₁ (x, y) ≤ g₂ (x, y)) :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, g₁ (x, y)) ≤
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, g₂ (x, y) :=
  intervalIntegral.integral_mono_on zero_le_one
    ((continuous_inner_integral hg₁).intervalIntegrable 0 1)
    ((continuous_inner_integral hg₂).intervalIntegrable 0 1) fun x hx ↦
      intervalIntegral.integral_mono_on zero_le_one
        ((hg₁.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1)
        ((hg₂.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1)
        fun y hy ↦ hle x hx y hy

private lemma continuous_double_integral_sq_add {u₁ u₂ : ℝ → ℝ × ℝ → ℝ}
    (hu₁ : Continuous (Function.uncurry u₁)) (hu₂ : Continuous (Function.uncurry u₂)) :
    Continuous (fun t ↦ ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
      ((u₁ t (x, y)) ^ 2 + (u₂ t (x, y)) ^ 2)) := by
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
  exact ((hu₁.comp ((continuous_fst.comp continuous_fst).prodMk
    ((continuous_snd.comp continuous_fst).prodMk continuous_snd))).pow 2).add
    ((hu₂.comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd))).pow 2)

private lemma continuous_double_integral_sq {u : ℝ → ℝ × ℝ → ℝ}
    (hu : Continuous (Function.uncurry u)) :
    Continuous (fun t ↦ ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, (u t (x, y)) ^ 2) := by
  simpa using continuous_double_integral_sq_add (u₂ := fun _ _ ↦ 0) hu continuous_const

private lemma contDiff_one_continuous_deriv_2d {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (deriv f) :=
  (hf.continuous_fderiv_apply (by decide)).comp (continuous_id.prodMk continuous_const)

private lemma double_integral_swap {g : ℝ × ℝ → ℝ} (hg : Continuous g) :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, g (x, y)) =
      ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, g (x, y) := by
  have hint : Integrable (Function.uncurry fun x y ↦ g (x, y))
      ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
    rw [MeasureTheory.Measure.prod_restrict]
    exact (hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  simp only [intervalIntegral.integral_of_le zero_le_one]
  exact MeasureTheory.integral_integral_swap hint

private lemma contDiff_sq_double_integral_2d {v : ℝ → ℝ × ℝ → ℝ}
    (hv : ContDiff ℝ 1 (Function.uncurry v)) :
    ContDiff ℝ 1 (fun t ↦ ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, (v t (x, y)) ^ 2) :=
  ((hv.comp ((contDiff_fst.comp contDiff_fst).prodMk
    ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd))).pow
      2).parametric_intervalIntegral.parametric_intervalIntegral

private lemma hasDerivAt_sq_double_integral_2d {v : ℝ → ℝ × ℝ → ℝ}
    (hv : ContDiff ℝ 1 (Function.uncurry v)) (t : ℝ) :
    HasDerivAt (fun s ↦ ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, (v s (x, y)) ^ 2)
      (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, 2 * v t (x, y) * deriv (fun s ↦ v s (x, y)) t) t := by
  have hv_sq : ContDiff ℝ 1 (fun q : (ℝ × ℝ) × ℝ ↦ (v q.1.1 (q.1.2, q.2)) ^ 2) :=
    (hv.comp ((contDiff_fst.comp contDiff_fst).prodMk
      ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd))).pow 2
  have h_outer := hasDerivAt_intervalIntegral_zero_one_2d
    (F := fun s x ↦ ∫ y in (0 : ℝ)..1, (v s (x, y)) ^ 2) hv_sq.parametric_intervalIntegral t
  have h_inner_eq : (∫ x in (0 : ℝ)..1, deriv (fun s ↦ ∫ y in (0 : ℝ)..1, (v s (x, y)) ^ 2) t) =
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, 2 * v t (x, y) * deriv (fun s ↦ v s (x, y)) t := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [(hasDerivAt_intervalIntegral_zero_one_2d (F := fun s y ↦ (v s (x, y)) ^ 2)
      (hv_sq.comp ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd)) t).deriv]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    have hs : HasDerivAt (fun s ↦ v s (x, y)) (deriv (fun s ↦ v s (x, y)) t) t :=
      ((hv.differentiable (by decide)).comp
        (differentiable_id.prodMk (differentiable_const (x, y))) t).hasDerivAt
    have hd := (hs.pow 2).deriv
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at hd; exact hd
  rwa [h_inner_eq] at h_outer

private lemma periodic1D_ibp_2d {v w : ℝ → ℝ} (hv : ContDiff ℝ 1 v) (hw : ContDiff ℝ 1 w)
    (hv_per : IsPeriodic1D v) (hw_per : IsPeriodic1D w) :
    ∫ x in (0 : ℝ)..1, v x * deriv w x = - ∫ x in (0 : ℝ)..1, deriv v x * w x := by
  have hv_cont := contDiff_one_continuous_deriv_2d hv
  have hw_cont := contDiff_one_continuous_deriv_2d hw
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ (hv.differentiable (by decide) x).hasDerivAt.mul
      (hw.differentiable (by decide) x).hasDerivAt)
    (((hv_cont.mul hw.continuous).add (hv.continuous.mul hw_cont)).intervalIntegrable 0 1)
  have hbc : v 1 * w 1 - v 0 * w 0 = 0 := by
    have hv1 : v 1 = v 0 := by simpa using (isPeriodic1D_def v).mp hv_per 0
    have hw1 : w 1 = w 0 := by simpa using (isPeriodic1D_def w).mp hw_per 0
    rw [hv1, hw1, sub_self]
  simp only [Pi.mul_apply] at hftc
  rw [hbc, intervalIntegral.integral_add
    (f := fun x ↦ deriv v x * w x) (g := fun x ↦ v x * deriv w x)
    ((hv_cont.mul hw.continuous).intervalIntegrable 0 1)
    ((hv.continuous.mul hw_cont).intervalIntegrable 0 1)] at hftc
  linarith

private lemma ibp_2d_x {v u_x : ℝ → ℝ × ℝ → ℝ} {a : ℝ × ℝ → ℝ} {t y : ℝ}
    (hv_c1 : ContDiff ℝ 1 (Function.uncurry v)) (ha_c1 : ContDiff ℝ 1 a)
    (hux_c1 : ContDiff ℝ 1 (Function.uncurry u_x))
    (hv_per : ∀ s, IsPeriodic2D (v s)) (ha_per : IsPeriodic2D a)
    (hux_per : ∀ s, IsPeriodic2D (u_x s)) :
    ∫ x in (0 : ℝ)..1, v t (x, y) * deriv (fun x' ↦ a (x', y) * u_x t (x', y)) x =
      - ∫ x in (0 : ℝ)..1, deriv (fun x' ↦ v t (x', y)) x * (a (x, y) * u_x t (x, y)) :=
  periodic1D_ibp_2d (hv_c1.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)))
    ((ha_c1.comp (contDiff_id.prodMk contDiff_const)).mul
      (hux_c1.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))))
    ((isPeriodic1D_def _).mpr fun x ↦ ((isPeriodic2D_def _).mp (hv_per t)).1 x y)
    ((isPeriodic1D_def _).mpr fun x ↦ by
      rw [((isPeriodic2D_def a).mp ha_per).1 x y, ((isPeriodic2D_def _).mp (hux_per t)).1 x y])

private lemma ibp_2d_y {v u_y : ℝ → ℝ × ℝ → ℝ} {a : ℝ × ℝ → ℝ} {t x : ℝ}
    (hv_c1 : ContDiff ℝ 1 (Function.uncurry v)) (ha_c1 : ContDiff ℝ 1 a)
    (huy_c1 : ContDiff ℝ 1 (Function.uncurry u_y))
    (hv_per : ∀ s, IsPeriodic2D (v s)) (ha_per : IsPeriodic2D a)
    (huy_per : ∀ s, IsPeriodic2D (u_y s)) :
    ∫ y in (0 : ℝ)..1, v t (x, y) * deriv (fun y' ↦ a (x, y') * u_y t (x, y')) y =
      - ∫ y in (0 : ℝ)..1, deriv (fun y' ↦ v t (x, y')) y * (a (x, y) * u_y t (x, y)) :=
  periodic1D_ibp_2d (hv_c1.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)))
    ((ha_c1.comp (contDiff_const.prodMk contDiff_id)).mul
      (huy_c1.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))))
    ((isPeriodic1D_def _).mpr fun y ↦ ((isPeriodic2D_def _).mp (hv_per t)).2 x y)
    ((isPeriodic1D_def _).mpr fun y ↦ by
      rw [((isPeriodic2D_def a).mp ha_per).2 x y, ((isPeriodic2D_def _).mp (huy_per t)).2 x y])

private lemma isPeriodic2D_partial_x {u : ℝ × ℝ → ℝ} (hu : IsPeriodic2D u) :
    IsPeriodic2D (fun p ↦ deriv (fun x' ↦ u (x', p.2)) p.1) := by
  have hu' := (isPeriodic2D_def u).mp hu
  refine (isPeriodic2D_def _).mpr ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
  · have heq : deriv (fun x' ↦ u (x' + 1, y)) x = deriv (fun x' ↦ u (x', y)) (x + 1) := by
      simpa [Function.comp_def] using deriv_comp_add_const (fun x' ↦ u (x', y)) 1 x
    rw [← heq, show (fun x' ↦ u (x' + 1, y)) = fun x' ↦ u (x', y) from funext fun x' ↦ hu'.1 x' y]
  · dsimp only
    rw [show (fun x' ↦ u (x', y + 1)) = fun x' ↦ u (x', y) from funext fun x' ↦ hu'.2 x' y]

private lemma isPeriodic2D_partial_y {u : ℝ × ℝ → ℝ} (hu : IsPeriodic2D u) :
    IsPeriodic2D (fun p ↦ deriv (fun y' ↦ u (p.1, y')) p.2) := by
  have hu' := (isPeriodic2D_def u).mp hu
  refine (isPeriodic2D_def _).mpr ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
  · dsimp only
    rw [show (fun y' ↦ u (x + 1, y')) = fun y' ↦ u (x, y') from funext fun y' ↦ hu'.1 x y']
  · have heq : deriv (fun y' ↦ u (x, y' + 1)) y = deriv (fun y' ↦ u (x, y')) (y + 1) := by
      simpa [Function.comp_def] using deriv_comp_add_const (fun y' ↦ u (x, y')) 1 y
    rw [← heq, show (fun y' ↦ u (x, y' + 1)) = fun y' ↦ u (x, y') from funext fun y' ↦ hu'.2 x y']

private lemma double_integral_ibp_x {v u_x : ℝ → ℝ × ℝ → ℝ} {a : ℝ × ℝ → ℝ} {t : ℝ}
    (hv_c1 : ContDiff ℝ 1 (Function.uncurry v)) (ha_c1 : ContDiff ℝ 1 a)
    (hux_c1 : ContDiff ℝ 1 (Function.uncurry u_x))
    (hv_per : ∀ s, IsPeriodic2D (v s)) (ha_per : IsPeriodic2D a)
    (hux_per : ∀ s, IsPeriodic2D (u_x s))
    (hvx_t_cont : Continuous (fun p : ℝ × ℝ ↦ deriv (fun x' ↦ v t (x', p.2)) p.1))
    (hflux_dx_cont :
      Continuous (fun p : ℝ × ℝ ↦ deriv (fun x' ↦ a (x', p.2) * u_x t (x', p.2)) p.1)) :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
      v t (x, y) * deriv (fun x' ↦ a (x', y) * u_x t (x', y)) x) =
    - ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
      deriv (fun x' ↦ v t (x', y)) x * (a (x, y) * u_x t (x, y)) := by
  have h_swap1 := double_integral_swap ((continuous_slice_2d hv_c1.continuous t).mul hflux_dx_cont)
  have h_swap2 := double_integral_swap
    (hvx_t_cont.mul (ha_c1.continuous.mul (continuous_slice_2d hux_c1.continuous t)))
  simp only [Pi.mul_apply] at h_swap1 h_swap2
  rw [h_swap1, intervalIntegral.integral_congr (fun _ _ ↦ ibp_2d_x hv_c1 ha_c1 hux_c1 hv_per ha_per
    hux_per), intervalIntegral.integral_neg, h_swap2]

private lemma double_integral_ibp_y {v u_y : ℝ → ℝ × ℝ → ℝ} {a : ℝ × ℝ → ℝ} {t : ℝ}
    (hv_c1 : ContDiff ℝ 1 (Function.uncurry v)) (ha_c1 : ContDiff ℝ 1 a)
    (huy_c1 : ContDiff ℝ 1 (Function.uncurry u_y))
    (hv_per : ∀ s, IsPeriodic2D (v s)) (ha_per : IsPeriodic2D a)
    (huy_per : ∀ s, IsPeriodic2D (u_y s)) :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
      v t (x, y) * deriv (fun y' ↦ a (x, y') * u_y t (x, y')) y) =
    - ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
      deriv (fun y' ↦ v t (x, y')) y * (a (x, y) * u_y t (x, y)) := by
  rw [intervalIntegral.integral_congr
    (fun _ _ ↦ ibp_2d_y hv_c1 ha_c1 huy_c1 hv_per ha_per huy_per), intervalIntegral.integral_neg]

private lemma isConst2D_of_partial_eq_zero {g : ℝ × ℝ → ℝ} (hg : Differentiable ℝ g)
    (hx : ∀ p : ℝ × ℝ, deriv (fun x ↦ g (x, p.2)) p.1 = 0)
    (hy : ∀ p : ℝ × ℝ, deriv (fun y ↦ g (p.1, y)) p.2 = 0) (p : ℝ × ℝ) :
    g p = g (0, 0) :=
  (is_const_of_deriv_eq_zero (hg.comp (differentiable_id.prodMk (differentiable_const p.2)))
    (fun x' ↦ hx (x', p.2)) p.1 0).trans
    (is_const_of_deriv_eq_zero (hg.comp ((differentiable_const 0).prodMk differentiable_id))
      (fun y' ↦ hy (0, y')) p.2 0)

private lemma intervalIntegral_eq_zero_of_nonneg_2d {g : ℝ → ℝ} (hg : Continuous g)
    (hnonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g x) (hle : ∫ x in (0 : ℝ)..1, g x ≤ 0) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, g x = 0 := by
  rw [intervalIntegral.integral_of_le zero_le_one] at hle
  have hnonneg_ae : 0 ≤ᶠ[ae (volume.restrict (Set.Ioc 0 1))] g :=
    Filter.eventually_of_mem (ae_restrict_mem measurableSet_Ioc) fun x hx ↦
      hnonneg x (Set.Ioc_subset_Icc_self hx)
  have heq_ae : g =ᵐ[volume.restrict (Set.Ioc 0 1)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnonneg_ae hg.integrableOn_Ioc).mp
      (le_antisymm hle (integral_nonneg_of_ae hnonneg_ae))
  have heq_on : Set.EqOn g 0 (Set.Ioc 0 1) := MeasureTheory.Measure.eqOn_of_ae_eq heq_ae
    hg.continuousOn continuousOn_const
    (by rw [interior_Ioc, closure_Ioo zero_ne_one]; exact Set.Ioc_subset_Icc_self)
  have hclosure := heq_on.closure hg continuous_const
  rw [closure_Ioc zero_ne_one] at hclosure; exact fun _ hx ↦ hclosure hx

private lemma isPeriodic1D_add_int_2d {g : ℝ → ℝ} (hg : ∀ x : ℝ, g (x + 1) = g x) (n : ℤ) (x : ℝ) :
    g (x + n) = g x := by
  have hnat : ∀ (m : ℕ) (y : ℝ), g (y + m) = g y := fun m y ↦ by
    induction m with
    | zero => simp
    | succ k ih => push_cast; rw [← add_assoc, hg, ih]
  cases n with
  | ofNat k => simpa using hnat k x
  | negSucc k =>
    have ha := hnat (k + 1) (x + Int.negSucc k)
    have hb : x + (Int.negSucc k : ℝ) + ((k + 1 : ℕ) : ℝ) = x := by push_cast; ring
    rw [hb] at ha; exact ha.symm

private lemma isPeriodic2D_eq_zero_of_integral_sq_le_zero {g : ℝ × ℝ → ℝ} (hg_cont : Continuous g)
    (hg_per : IsPeriodic2D g) (hle : ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, (g (x, y)) ^ 2 ≤ 0)
    (p : ℝ × ℝ) : g p = 0 := by
  have hg_per' := (isPeriodic2D_def g).mp hg_per
  have hG_zero := intervalIntegral_eq_zero_of_nonneg_2d (continuous_inner_integral (hg_cont.pow 2))
    (fun _ _ ↦ intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _) hle
  obtain ⟨kx, hkx⟩ : ∃ k : ℤ, p.1 - (k : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨⌊p.1⌋, by linarith [Int.floor_le p.1], by linarith [Int.lt_floor_add_one p.1]⟩
  obtain ⟨ky, hky⟩ : ∃ k : ℤ, p.2 - (k : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨⌊p.2⌋, by linarith [Int.floor_le p.2], by linarith [Int.lt_floor_add_one p.2]⟩
  have hy_zero := intervalIntegral_eq_zero_of_nonneg_2d ((hg_cont.comp
    (continuous_const.prodMk continuous_id)).pow 2) (fun _ _ ↦ sq_nonneg _) (hG_zero _ hkx).le
  have hper_shift : g p = g (p.1 - (kx : ℝ), p.2 - (ky : ℝ)) := by
    have hp : p = (p.1 - (kx : ℝ) + (kx : ℝ), p.2 - (ky : ℝ) + (ky : ℝ)) :=
      Prod.ext (by ring) (by ring)
    conv_lhs => rw [hp]
    rw [isPeriodic1D_add_int_2d (g := fun x ↦ g (x, p.2 - (ky : ℝ) + (ky : ℝ)))
          (fun x ↦ hg_per'.1 x _) kx,
        isPeriodic1D_add_int_2d (g := fun y ↦ g (p.1 - (kx : ℝ), y))
          (fun y ↦ hg_per'.2 _ y) ky]
  exact hper_shift.trans (sq_eq_zero_iff.mp (hy_zero _ hky))

private lemma gronwall_2d_bound {Y F G : ℝ → ℝ} {m T : ℝ}
    (hm : 0 < m) (hT : 0 < T)
    (hY_diff : Differentiable ℝ Y) (hY_deriv_cont : Continuous (deriv Y))
    (hY_nonneg : ∀ t ≥ 0, 0 ≤ Y t)
    (hF_cont : Continuous F) (hF_nonneg : ∀ t ≥ 0, 0 ≤ F t)
    (hG_cont : Continuous G) (hG_nonneg : ∀ t ≥ 0, 0 ≤ G t)
    (h_identity : ∀ t : ℝ, deriv Y t + 2 * m * G t ≤ Y t + F t) :
    ∫ t in (0 : ℝ)..T, G t ≤ (1 / (2 * m)) *
      (Y 0 + T * (Real.exp T * (Y 0 + ∫ s in (0 : ℝ)..T, F s)) + ∫ t in (0 : ℝ)..T, F t) := by
  let Z : ℝ → ℝ := fun t ↦ Real.exp (-t) * Y t - ∫ s in (0 : ℝ)..t, F s
  have hZ_deriv : ∀ t : ℝ, HasDerivAt Z (Real.exp (-t) * (deriv Y t - Y t) - F t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    have h3 := intervalIntegral.integral_hasDerivAt_right (hF_cont.intervalIntegrable 0 t)
      (hF_cont.stronglyMeasurableAtFilter _ _) hF_cont.continuousAt
    convert (h1.mul (hY_diff t).hasDerivAt).sub h3 using 1; ring
  have hZ_diff : Differentiable ℝ Z := fun s ↦ (hZ_deriv s).differentiableAt
  have hZ_nonpos : ∀ t ≥ 0, deriv Z t ≤ 0 := fun t ht ↦ by
    rw [(hZ_deriv t).deriv]
    have h_diff_le : deriv Y t - Y t ≤ F t := by
      have hG := mul_nonneg (by positivity : 0 ≤ 2 * m) (hG_nonneg t ht)
      linarith [h_identity t]
    have h1 : Real.exp (-t) * (deriv Y t - Y t) ≤ Real.exp (-t) * F t :=
      mul_le_mul_of_nonneg_left h_diff_le (Real.exp_pos (-t)).le
    have h2 : Real.exp (-t) * F t ≤ 1 * F t :=
      mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by linarith)) (hF_nonneg t ht)
    linarith
  let B₀ : ℝ := Real.exp T * (Y 0 + ∫ s in (0 : ℝ)..T, F s)
  have hY_bound : ∀ t ∈ Set.Icc (0 : ℝ) T, Y t ≤ B₀ := fun t ht ↦ by
    have hZt := antitoneOn_of_deriv_nonpos (convex_Ici 0)
      hZ_diff.continuous.continuousOn hZ_diff.differentiableOn
      (fun s hs ↦ hZ_nonpos s (le_of_lt (by simpa using hs)))
      (Set.mem_Ici.mpr le_rfl) ht.1 ht.1
    simp only [Z, neg_zero, Real.exp_zero, one_mul, intervalIntegral.integral_same, sub_zero] at hZt
    have hint_le : ∫ s in (0 : ℝ)..t, F s ≤ ∫ s in (0 : ℝ)..T, F s := by
      refine intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2 ?_
        (hF_cont.intervalIntegrable 0 T)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs; exact hF_nonneg s hs.1.le
    have hYt_exp : Real.exp (-t) * Y t ≤ Y 0 + ∫ s in (0 : ℝ)..T, F s := by linarith
    have hY0 := hY_nonneg 0 le_rfl
    have hFint : 0 ≤ ∫ s in (0 : ℝ)..T, F s :=
      intervalIntegral.integral_nonneg (μ := volume) hT.le fun s hs ↦ hF_nonneg s hs.1
    calc Y t = Real.exp t * (Real.exp (-t) * Y t) := by
          rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ ≤ Real.exp t * (Y 0 + ∫ s in (0 : ℝ)..T, F s) :=
          mul_le_mul_of_nonneg_left hYt_exp (Real.exp_pos t).le
      _ ≤ B₀ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ht.2) (by linarith)
  have h_int_ineq := intervalIntegral.integral_mono_on (μ := volume)
    (f := fun t ↦ deriv Y t + 2 * m * G t) (g := fun t ↦ B₀ + F t) hT.le
    ((hY_deriv_cont.add (hG_cont.const_mul (2 * m))).intervalIntegrable 0 T)
    (((continuous_const (y := B₀)).add hF_cont).intervalIntegrable 0 T)
    fun t ht ↦ by linarith [h_identity t, hY_bound t ht]
  rw [intervalIntegral.integral_add (f := deriv Y) (g := fun t ↦ 2 * m * G t)
      (hY_deriv_cont.intervalIntegrable 0 T) ((hG_cont.const_mul (2 * m)).intervalIntegrable 0 T),
    intervalIntegral.integral_deriv_eq_sub (fun t _ ↦ hY_diff t)
      (hY_deriv_cont.intervalIntegrable 0 T), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (f := fun _ ↦ B₀) (g := F)
      ((continuous_const (y := B₀)).intervalIntegrable 0 T) (hF_cont.intervalIntegrable 0 T),
    intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h_int_ineq
  have hYT : 0 ≤ Y T := hY_nonneg T hT.le
  rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]; linarith

/-! ### 2. Proposition 2.1 (2D): Non-Recoverability of Conductivity (`prop:non-recoverability`) -/

/-- **Proposition 2.1 (2D non-recoverability)**: if `∇u(0, x, y) = 0` and `∇f(t, x, y) = 0` for
all `(t, x, y)`, then any classical periodic 2D heat solution satisfies
`u(t, x, y) = u₀(0, 0) + ∫₀ᵗ f(s, 0, 0) ds`, independent of `a(x, y)`. -/
theorem non_recoverability_2d {a u₀ : ℝ × ℝ → ℝ} {f u : ℝ → ℝ × ℝ → ℝ}
    (ha_diff : ContDiff ℝ 2 a) (ha_pos : ∀ p : ℝ × ℝ, 0 < a p) (ha_per : IsPeriodic2D a)
    (hu₀_x : ∀ p : ℝ × ℝ, deriv (fun x ↦ u₀ (x, p.2)) p.1 = 0)
    (hu₀_y : ∀ p : ℝ × ℝ, deriv (fun y ↦ u₀ (p.1, y)) p.2 = 0)
    (hf_diff : ∀ t : ℝ, Differentiable ℝ (f t))
    (hf_x : ∀ t : ℝ, ∀ p : ℝ × ℝ, deriv (fun x ↦ f t (x, p.2)) p.1 = 0)
    (hf_y : ∀ t : ℝ, ∀ p : ℝ × ℝ, deriv (fun y ↦ f t (p.1, y)) p.2 = 0)
    (hf_cont : Continuous (fun t ↦ f t (0, 0)))
    (hu : IsClassicalHeatSol2D a u₀ f u) :
    ∀ t ≥ 0, ∀ p : ℝ × ℝ, u t p = spatiallyConstSol (u₀ (0, 0)) (fun s ↦ f s (0, 0)) t := by
  obtain ⟨hu_c2, hu_per, hu_init, hu_pde⟩ := (isClassicalHeatSol2D_iff a u₀ f u).mp hu
  have hu₀_c2 : ContDiff ℝ 2 u₀ := by
    rw [show u₀ = fun p ↦ Function.uncurry u (0, p) from funext fun p ↦ (hu_init p).symm]
    exact hu_c2.comp (contDiff_const.prodMk contDiff_id)
  have hu₀_eq := isConst2D_of_partial_eq_zero (hu₀_c2.differentiable (by decide)) hu₀_x hu₀_y
  have hf_eq : ∀ t : ℝ, ∀ p : ℝ × ℝ, f t p = f t (0, 0) :=
    fun t ↦ isConst2D_of_partial_eq_zero (hf_diff t) (hf_x t) (hf_y t)
  let U : ℝ → ℝ := spatiallyConstSol (u₀ (0, 0)) (fun s ↦ f s (0, 0))
  let v : ℝ → ℝ × ℝ → ℝ := fun t p ↦ u t p - U t
  let ux : ℝ → ℝ × ℝ → ℝ := fun t p ↦ deriv (fun x' ↦ u t (x', p.2)) p.1
  let uy : ℝ → ℝ × ℝ → ℝ := fun t p ↦ deriv (fun y' ↦ u t (p.1, y')) p.2
  have hU_c1 : ContDiff ℝ 1 U :=
    contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hasDerivAt_spatiallyConstSol hf_cont t).differentiableAt,
      by rw [show deriv U = fun s ↦ f s (0, 0) from
        funext fun t ↦ (hasDerivAt_spatiallyConstSol hf_cont t).deriv]; exact hf_cont⟩
  have hv_c1 : ContDiff ℝ 1 (Function.uncurry v) :=
    (hu_c2.of_le (by decide)).sub (hU_c1.comp contDiff_fst)
  have hux_c1 : ContDiff ℝ 1 (Function.uncurry ux) := contDiff_partial_x_2d hu_c2
  have huy_c1 : ContDiff ℝ 1 (Function.uncurry uy) := contDiff_partial_y_2d hu_c2
  have hv_per : ∀ s, IsPeriodic2D (v s) := fun s ↦
    (isPeriodic2D_def _).mpr
      ⟨fun x y ↦ by simp [v, ((isPeriodic2D_def _).mp (hu_per s)).1 x y],
       fun x y ↦ by simp [v, ((isPeriodic2D_def _).mp (hu_per s)).2 x y]⟩
  let E : ℝ → ℝ := fun t ↦ ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, (v t (x, y)) ^ 2
  have hE_hasDeriv := hasDerivAt_sq_double_integral_2d hv_c1
  have hE_deriv_nonpos : ∀ t ≥ 0, deriv E t ≤ 0 := fun t _ ↦ by
    rw [(hE_hasDeriv t).deriv]
    have hv_t_cont := continuous_slice_2d hv_c1.continuous t
    have hvx_t_cont : Continuous (fun p : ℝ × ℝ ↦ deriv (fun x' ↦ v t (x', p.2)) p.1) := by
      rw [show (fun p : ℝ × ℝ ↦ deriv (fun x' ↦ v t (x', p.2)) p.1) = ux t from
        funext fun ⟨x, y⟩ ↦ ((hasDerivAt_x_2d hu_c2 t x y).sub_const (U t)).deriv]
      exact continuous_slice_2d hux_c1.continuous t
    have hc_dx := continuous_deriv_flux_x_2d ha_diff hux_c1 t
    have hc_dy := continuous_deriv_flux_y_2d ha_diff huy_c1 t
    have h_in : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        (∫ y in (0 : ℝ)..1, 2 * v t (x, y) * deriv (fun s ↦ v s (x, y)) t) =
        2 * ∫ y in (0 : ℝ)..1, (v t (x, y) * deriv (fun x' ↦ a (x', y) * ux t (x', y)) x +
          v t (x, y) * deriv (fun y' ↦ a (x, y') * uy t (x, y')) y) := fun x _ ↦ by
      have h_pt : ∀ y ∈ Set.uIcc (0 : ℝ) 1, 2 * v t (x, y) * deriv (fun s ↦ v s (x, y)) t =
          2 * (v t (x, y) * deriv (fun x' ↦ a (x', y) * ux t (x', y)) x +
            v t (x, y) * deriv (fun y' ↦ a (x, y') * uy t (x, y')) y) := fun y _ ↦ by
        rw [show deriv (fun s ↦ v s (x, y)) t = deriv (fun s ↦ u s (x, y)) t - f t (0, 0) from
          ((hasDerivAt_t_2d hu_c2 t (x, y)).sub (hasDerivAt_spatiallyConstSol hf_cont t)).deriv]
        have hpde := hu_pde t (x, y); rw [hf_eq t (x, y)] at hpde
        rw [show deriv (fun s ↦ u s (x, y)) t - f t (0, 0) =
          deriv (fun x' ↦ a (x', y) * ux t (x', y)) x +
            deriv (fun y' ↦ a (x, y') * uy t (x, y')) y by dsimp [ux, uy]; linarith]; ring
      rw [intervalIntegral.integral_congr h_pt, intervalIntegral.integral_const_mul]
    have h_dadd := (double_integral_add (hv_t_cont.mul hc_dx) (hv_t_cont.mul hc_dy)).symm
    simp only [Pi.mul_apply] at h_dadd
    have ha_c1 : ContDiff ℝ 1 a := ha_diff.of_le (by decide)
    rw [intervalIntegral.integral_congr h_in, intervalIntegral.integral_const_mul, h_dadd,
      double_integral_ibp_x hv_c1 ha_c1 hux_c1 hv_per ha_per
        (fun s ↦ isPeriodic2D_partial_x (hu_per s)) hvx_t_cont hc_dx,
      double_integral_ibp_y hv_c1 ha_c1 huy_c1 hv_per ha_per
        (fun s ↦ isPeriodic2D_partial_y (hu_per s))]
    have h1_nonpos : 0 ≤ ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
        deriv (fun x' ↦ v t (x', y)) x * (a (x, y) * ux t (x, y)) :=
      intervalIntegral.integral_nonneg zero_le_one fun x _ ↦
        intervalIntegral.integral_nonneg zero_le_one fun y _ ↦ by
          rw [show deriv (fun x' ↦ v t (x', y)) x = ux t (x, y) from
            ((hasDerivAt_x_2d hu_c2 t x y).sub_const (U t)).deriv]
          nlinarith [(ha_pos (x, y)).le, sq_nonneg (ux t (x, y))]
    have h2_nonpos : 0 ≤ ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
        deriv (fun y' ↦ v t (x, y')) y * (a (x, y) * uy t (x, y)) :=
      intervalIntegral.integral_nonneg zero_le_one fun x _ ↦
        intervalIntegral.integral_nonneg zero_le_one fun y _ ↦ by
          rw [show deriv (fun y' ↦ v t (x, y')) y = uy t (x, y) from
            ((hasDerivAt_y_2d hu_c2 t x y).sub_const (U t)).deriv]
          nlinarith [(ha_pos (x, y)).le, sq_nonneg (uy t (x, y))]
    linarith
  have hE0 : E 0 = 0 := by simp [E, v, U, hu_init, hu₀_eq]
  have hE_diff : Differentiable ℝ E := fun s ↦ (hE_hasDeriv s).differentiableAt
  intro t ht p
  have hEt_le : E t ≤ 0 := hE0 ▸ antitoneOn_of_deriv_nonpos (convex_Ici 0)
    hE_diff.continuous.continuousOn hE_diff.differentiableOn
    (fun s hs ↦ hE_deriv_nonpos s (le_of_lt (by simpa using hs)))
    (Set.mem_Ici.mpr le_rfl) ht ht
  exact sub_eq_zero.mp (isPeriodic2D_eq_zero_of_integral_sq_le_zero
    (hv_c1.continuous.comp (continuous_const.prodMk continuous_id)) (hv_per t) hEt_le p)

/-- **Corollary to Proposition 2.1 (2D indistinguishability)**: any two positive smooth doubly
`1`-periodic conductivities `a` and `b` produce identical temperature fields `uₐ(t, x, y) =
u_b(t, x, y)` for all `t ≥ 0` and `(x, y) ∈ ℝ²` whenever `∇u₀ = 0` and `∇f = 0`. -/
theorem non_recoverability_indistinguishable_2d {a b u₀ : ℝ × ℝ → ℝ} {f uₐ u_b : ℝ → ℝ × ℝ → ℝ}
    (ha_diff : ContDiff ℝ 2 a) (ha_pos : ∀ p : ℝ × ℝ, 0 < a p) (ha_per : IsPeriodic2D a)
    (hb_diff : ContDiff ℝ 2 b) (hb_pos : ∀ p : ℝ × ℝ, 0 < b p) (hb_per : IsPeriodic2D b)
    (hu₀_x : ∀ p : ℝ × ℝ, deriv (fun x ↦ u₀ (x, p.2)) p.1 = 0)
    (hu₀_y : ∀ p : ℝ × ℝ, deriv (fun y ↦ u₀ (p.1, y)) p.2 = 0)
    (hf_diff : ∀ t : ℝ, Differentiable ℝ (f t))
    (hf_x : ∀ t : ℝ, ∀ p : ℝ × ℝ, deriv (fun x ↦ f t (x, p.2)) p.1 = 0)
    (hf_y : ∀ t : ℝ, ∀ p : ℝ × ℝ, deriv (fun y ↦ f t (p.1, y)) p.2 = 0)
    (hf_cont : Continuous (fun t ↦ f t (0, 0)))
    (huₐ : IsClassicalHeatSol2D a u₀ f uₐ)
    (hu_b : IsClassicalHeatSol2D b u₀ f u_b) :
    ∀ t ≥ 0, ∀ p : ℝ × ℝ, uₐ t p = u_b t p := fun t ht p ↦ by
  rw [non_recoverability_2d ha_diff ha_pos ha_per hu₀_x hu₀_y hf_diff hf_x hf_y hf_cont huₐ t ht p,
    non_recoverability_2d hb_diff hb_pos hb_per hu₀_x hu₀_y hf_diff hf_x hf_y hf_cont hu_b t ht p]

/-- Concrete witness for 2D non-recoverability: distinct positive conductivities `a ≡ 1/100`
and `b ≡ 2/100` produce identical classical 2D solutions `uₐ = u_b ≡ 1` under constant initial
data `u₀ ≡ 1` and zero source `f ≡ 0`. -/
theorem non_recoverability_concrete_2d :
    ∃ (a b u₀ : ℝ × ℝ → ℝ) (f uₐ u_b : ℝ → ℝ × ℝ → ℝ), a ≠ b ∧
      IsClassicalHeatSol2D a u₀ f uₐ ∧ IsClassicalHeatSol2D b u₀ f u_b ∧
      ∀ t ≥ 0, ∀ p : ℝ × ℝ, uₐ t p = u_b t p := by
  refine ⟨fun _ ↦ 1 / 100, fun _ ↦ 2 / 100, fun _ ↦ 1, fun _ _ ↦ 0, fun _ _ ↦ 1, fun _ _ ↦ 1,
    fun h ↦ by have h0 := congrFun h (0, 0); norm_num at h0,
    (isClassicalHeatSol2D_iff _ _ _ _).mpr ⟨contDiff_const,
      fun _ ↦ (isPeriodic2D_def _).mpr ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩,
      fun _ ↦ rfl, fun _ _ ↦ by simp⟩,
    (isClassicalHeatSol2D_iff _ _ _ _).mpr ⟨contDiff_const,
      fun _ ↦ (isPeriodic2D_def _).mpr ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩,
      fun _ ↦ rfl, fun _ _ ↦ by simp⟩,
    fun _ _ _ ↦ rfl⟩

/-! ### 3. Lemma 2.2 (2D): Lipschitz Dependence on Conductivity (`lemma:lipschitz-dep`) -/

/-- Space-time `L²([0, T] × [0, 1]²)` norm of a time-dependent 2D field `w : ℝ → ℝ × ℝ → ℝ`. -/
@[expose] noncomputable def l2SpaceTime2D (T : ℝ) (w : ℝ → ℝ × ℝ → ℝ) : ℝ :=
  Real.sqrt (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, (w t (x, y)) ^ 2)

@[simp] theorem l2SpaceTime2D_apply (T : ℝ) (w : ℝ → ℝ × ℝ → ℝ) : l2SpaceTime2D T w =
    Real.sqrt (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, (w t (x, y)) ^ 2) := rfl

/-- Spatial `L^∞([0, 1]²)` norm of a 2D function `g : ℝ × ℝ → ℝ`. -/
@[expose] noncomputable def linfSpace2D (g : ℝ × ℝ → ℝ) : ℝ :=
  sSup ((fun p ↦ |g p|) '' (Set.Icc 0 1 ×ˢ Set.Icc 0 1))

@[simp] theorem linfSpace2D_apply (g : ℝ × ℝ → ℝ) :
    linfSpace2D g = sSup ((fun p ↦ |g p|) '' (Set.Icc 0 1 ×ˢ Set.Icc 0 1)) := rfl

theorem abs_le_linfSpace2D {g : ℝ × ℝ → ℝ} (hg : Continuous g) {p : ℝ × ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) : |g p| ≤ linfSpace2D g :=
  le_csSup ((isCompact_Icc.prod isCompact_Icc).image hg.abs).bddAbove ⟨p, hp, rfl⟩

theorem linfSpace2D_nonneg (g : ℝ × ℝ → ℝ) : 0 ≤ linfSpace2D g := by
  have hmem : |g (0, 0)| ∈ (fun p ↦ |g p|) '' (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
    ⟨(0, 0), ⟨Set.left_mem_Icc.mpr zero_le_one, Set.left_mem_Icc.mpr zero_le_one⟩, rfl⟩
  by_cases hbdd : BddAbove ((fun p ↦ |g p|) '' (Set.Icc 0 1 ×ˢ Set.Icc 0 1))
  · exact (abs_nonneg (g (0, 0))).trans (le_csSup hbdd hmem)
  · rw [linfSpace2D, Real.sSup_of_not_bddAbove hbdd]

private lemma sq_le_linfSpace2D_sq {g : ℝ × ℝ → ℝ} (hg : Continuous g) {p : ℝ × ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) : (g p) ^ 2 ≤ (linfSpace2D g) ^ 2 := by
  simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_le_linfSpace2D hg hp) 2

private lemma young_coeff_diff_le_2d {m D a b u w : ℝ} (hm : 0 < m) (ha : m ≤ a)
    (hD : (a - b) ^ 2 ≤ D ^ 2) :
    -2 * a * w ^ 2 + 2 * (-w) * ((a - b) * u) ≤ (D ^ 2 / m) * u ^ 2 := by
  have hdiv : 0 ≤ (m * (-w) - (a - b) * u) ^ 2 / m := div_nonneg (sq_nonneg _) hm.le
  have hid : (m * (-w) - (a - b) * u) ^ 2 / m =
      m * w ^ 2 + ((a - b) * u) ^ 2 / m - 2 * (-w) * ((a - b) * u) := by
    field_simp [hm.ne']; ring
  have hyoung : 2 * (-w) * ((a - b) * u) ≤ m * w ^ 2 + ((a - b) * u) ^ 2 / m := by linarith
  have ha_le := mul_le_mul_of_nonneg_right ha (sq_nonneg w)
  have hq_sq : ((a - b) * u) ^ 2 / m ≤ (D ^ 2 / m) * u ^ 2 := by
    rw [mul_pow, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hD (sq_nonneg _)) hm.le
  nlinarith [sq_nonneg w]

private lemma energy_bound_2d {m T : ℝ} (hm : 0 < m) (hT : 0 < T)
    {u₀ b : ℝ × ℝ → ℝ} {f u_b : ℝ → ℝ × ℝ → ℝ}
    (hb_diff : ContDiff ℝ 2 b) (hb_per : IsPeriodic2D b) (hb_min : ∀ p : ℝ × ℝ, m ≤ b p)
    (hf_cont : Continuous (Function.uncurry f)) (hu_b : IsClassicalHeatSol2D b u₀ f u_b) :
    ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
      ((deriv (fun x' ↦ u_b t (x', y)) x) ^ 2 + (deriv (fun y' ↦ u_b t (x, y')) y) ^ 2) ≤
      (1 / (2 * m)) * ((∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, (u₀ (x, y)) ^ 2) +
        T * (Real.exp T * ((∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, (u₀ (x, y)) ^ 2) +
          ∫ s in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, (f s (x, y)) ^ 2)) +
        ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, (f t (x, y)) ^ 2) := by
  obtain ⟨hub_c2, hub_per, hub_init, hub_pde⟩ := (isClassicalHeatSol2D_iff b u₀ f u_b).mp hu_b
  let ubx : ℝ → ℝ × ℝ → ℝ := fun t p ↦ deriv (fun x' ↦ u_b t (x', p.2)) p.1
  let uby : ℝ → ℝ × ℝ → ℝ := fun t p ↦ deriv (fun y' ↦ u_b t (p.1, y')) p.2
  have hubx_c1 : ContDiff ℝ 1 (Function.uncurry ubx) := contDiff_partial_x_2d hub_c2
  have huby_c1 : ContDiff ℝ 1 (Function.uncurry uby) := contDiff_partial_y_2d hub_c2
  let Y : ℝ → ℝ := fun t ↦ ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, (u_b t (x, y)) ^ 2
  let F : ℝ → ℝ := fun t ↦ ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, (f t (x, y)) ^ 2
  let G : ℝ → ℝ := fun t ↦ ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
    ((ubx t (x, y)) ^ 2 + (uby t (x, y)) ^ 2)
  have hub_c1 : ContDiff ℝ 1 (Function.uncurry u_b) := hub_c2.of_le (by decide)
  have hY_hasDeriv := hasDerivAt_sq_double_integral_2d hub_c1
  have h_identity : ∀ t : ℝ, deriv Y t + 2 * m * G t ≤ Y t + F t := fun t ↦ by
    rw [(hY_hasDeriv t).deriv]
    have hub_t_cont := continuous_slice_2d hub_c2.continuous t
    have hf_t_cont := continuous_slice_2d hf_cont t
    have hubx_t_cont := continuous_slice_2d hubx_c1.continuous t
    have huby_t_cont := continuous_slice_2d huby_c1.continuous t
    have hc_dx := continuous_deriv_flux_x_2d hb_diff hubx_c1 t
    have hc_dy := continuous_deriv_flux_y_2d hb_diff huby_c1 t
    have h_in : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        (∫ y in (0 : ℝ)..1, 2 * u_b t (x, y) * deriv (fun s ↦ u_b s (x, y)) t) =
        ∫ y in (0 : ℝ)..1, (2 * (u_b t (x, y) * deriv (fun x' ↦ b (x', y) * ubx t (x', y)) x +
          u_b t (x, y) * deriv (fun y' ↦ b (x, y') * uby t (x, y')) y) +
          2 * u_b t (x, y) * f t (x, y)) := fun x _ ↦
      intervalIntegral.integral_congr fun y _ ↦ by
        have hpde := hub_pde t (x, y)
        rw [show deriv (fun s ↦ u_b s (x, y)) t =
          deriv (fun x' ↦ b (x', y) * ubx t (x', y)) x +
            deriv (fun y' ↦ b (x, y') * uby t (x, y')) y + f t (x, y)
          by dsimp [ubx, uby]; linarith]; ring
    have h_dadd_top := (double_integral_add
      (((hub_t_cont.mul hc_dx).add (hub_t_cont.mul hc_dy)).const_mul 2)
      ((hub_t_cont.const_mul 2).mul hf_t_cont)).symm
    have h_dadd_xy := (double_integral_add (hub_t_cont.mul hc_dx) (hub_t_cont.mul hc_dy)).symm
    simp only [Pi.mul_apply, Pi.add_apply] at h_dadd_top h_dadd_xy
    have hb_c1 : ContDiff ℝ 1 b := hb_diff.of_le (by decide)
    rw [intervalIntegral.integral_congr h_in, h_dadd_top, double_integral_const_mul 2 (fun x y ↦
        u_b t (x, y) * deriv (fun x' ↦ b (x', y) * ubx t (x', y)) x +
          u_b t (x, y) * deriv (fun y' ↦ b (x, y') * uby t (x, y')) y), h_dadd_xy,
      double_integral_ibp_x hub_c1 hb_c1 hubx_c1 hub_per hb_per
        (fun s ↦ isPeriodic2D_partial_x (hub_per s)) hubx_t_cont hc_dx,
      double_integral_ibp_y hub_c1 hb_c1 huby_c1 hub_per hb_per
        (fun s ↦ isPeriodic2D_partial_y (hub_per s))]
    have h_grad_bound : 2 * m * G t ≤
        2 * ((∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
            deriv (fun x' ↦ u_b t (x', y)) x * (b (x, y) * ubx t (x, y))) +
          (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
            deriv (fun y' ↦ u_b t (x, y')) y * (b (x, y) * uby t (x, y)))) := by
      dsimp [G]
      have h_dadd_g := double_integral_add (hubx_t_cont.mul (hb_diff.continuous.mul hubx_t_cont))
        (huby_t_cont.mul (hb_diff.continuous.mul huby_t_cont))
      simp only [Pi.mul_apply] at h_dadd_g
      rw [h_dadd_g, ← double_integral_const_mul (2 * m), ← double_integral_const_mul 2]
      refine double_integral_mono_on
        (((hubx_t_cont.pow 2).add (huby_t_cont.pow 2)).const_mul (2 * m))
        (((hubx_t_cont.mul (hb_diff.continuous.mul hubx_t_cont)).add
          (huby_t_cont.mul (hb_diff.continuous.mul huby_t_cont))).const_mul 2) fun x _ y _ ↦ ?_
      simp only [Pi.mul_apply, Pi.add_apply, Pi.pow_apply]
      have h1 := mul_le_mul_of_nonneg_right (hb_min (x, y)) (sq_nonneg (ubx t (x, y)))
      have h2 := mul_le_mul_of_nonneg_right (hb_min (x, y)) (sq_nonneg (uby t (x, y)))
      nlinarith
    have h_f_bound :
        (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, 2 * u_b t (x, y) * f t (x, y)) ≤ Y t + F t := by
      have h_dadd_yf := double_integral_add (hub_t_cont.pow 2) (hf_t_cont.pow 2)
      simp only [Pi.pow_apply] at h_dadd_yf
      rw [show Y t + F t = _ from h_dadd_yf]
      refine double_integral_mono_on ((hub_t_cont.const_mul 2).mul hf_t_cont)
        ((hub_t_cont.pow 2).add (hf_t_cont.pow 2)) fun x _ y _ ↦ ?_
      simp only [Pi.mul_apply, Pi.add_apply, Pi.pow_apply]
      nlinarith [sq_nonneg (u_b t (x, y) - f t (x, y))]
    linarith
  rw [show ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, (u₀ (x, y)) ^ 2 = Y 0 by simp [Y, hub_init]]
  exact gronwall_2d_bound hm hT (fun t ↦ (hY_hasDeriv t).differentiableAt)
    (contDiff_one_continuous_deriv_2d (contDiff_sq_double_integral_2d hub_c1))
    (fun t _ ↦ intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦
      intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _)
    (continuous_double_integral_sq hf_cont)
    (fun t _ ↦ intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦
      intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _)
    (continuous_double_integral_sq_add hubx_c1.continuous huby_c1.continuous)
    (fun t _ ↦ intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦
      intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ by positivity) h_identity

/-- **Lemma 2.2 (2D Lipschitz dependence on conductivity)**: for fixed `m > 0`, `M > 0`, `T > 0`,
initial datum `u₀`, and source `f`, there exists a constant `C > 0` such that for all smooth
doubly `1`-periodic conductivities `a, b` satisfying `m ≤ a, b` and `a + b ≤ M`, and any classical
2D solutions `uₐ, u_b`,
`‖uₐ - u_b‖_{L²_t L²_x([0, T] × [0, 1]²)} ≤ C ‖a - b‖_{L^∞([0, 1]²)}`. -/
theorem lipschitz_dependence_2d {m M T : ℝ} (hm : 0 < m) (_hM : 0 < M) (hT : 0 < T)
    {u₀ : ℝ × ℝ → ℝ} (_hu₀_diff : ContDiff ℝ 2 u₀) (_hu₀_per : IsPeriodic2D u₀)
    {f : ℝ → ℝ × ℝ → ℝ} (hf_diff : ContDiff ℝ 1 (Function.uncurry f))
    (_hf_per : ∀ t, IsPeriodic2D (f t)) :
    ∃ C > 0, ∀ (a b : ℝ × ℝ → ℝ) (uₐ u_b : ℝ → ℝ × ℝ → ℝ),
      ContDiff ℝ 2 a → ContDiff ℝ 2 b → IsPeriodic2D a → IsPeriodic2D b →
      (∀ p : ℝ × ℝ, m ≤ a p) → (∀ p : ℝ × ℝ, m ≤ b p) → (∀ p : ℝ × ℝ, a p + b p ≤ M) →
      IsClassicalHeatSol2D a u₀ f uₐ → IsClassicalHeatSol2D b u₀ f u_b →
      l2SpaceTime2D T (fun t p ↦ uₐ t p - u_b t p) ≤ C * linfSpace2D (fun p ↦ a p - b p) := by
  let B₁ : ℝ := (1 / (2 * m)) * ((∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, (u₀ (x, y)) ^ 2) +
    T * (Real.exp T * ((∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, (u₀ (x, y)) ^ 2) +
      ∫ s in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, (f s (x, y)) ^ 2)) +
    ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, (f t (x, y)) ^ 2)
  refine ⟨Real.sqrt (T * B₁ / m) + 1, by positivity, ?_⟩
  intro a b uₐ u_b ha_diff hb_diff ha_per hb_per ha_min hb_min _hab_max huₐ hu_b
  have hB₁_bound := energy_bound_2d hm hT hb_diff hb_per hb_min hf_diff.continuous hu_b
  obtain ⟨hua_c2, hua_per, hua_init, hua_pde⟩ := (isClassicalHeatSol2D_iff a u₀ f uₐ).mp huₐ
  obtain ⟨hub_c2, hub_per, hub_init, hub_pde⟩ := (isClassicalHeatSol2D_iff b u₀ f u_b).mp hu_b
  let w : ℝ → ℝ × ℝ → ℝ := fun t p ↦ uₐ t p - u_b t p
  let uax : ℝ → ℝ × ℝ → ℝ := fun t p ↦ deriv (fun x' ↦ uₐ t (x', p.2)) p.1
  let uay : ℝ → ℝ × ℝ → ℝ := fun t p ↦ deriv (fun y' ↦ uₐ t (p.1, y')) p.2
  let ubx : ℝ → ℝ × ℝ → ℝ := fun t p ↦ deriv (fun x' ↦ u_b t (x', p.2)) p.1
  let uby : ℝ → ℝ × ℝ → ℝ := fun t p ↦ deriv (fun y' ↦ u_b t (p.1, y')) p.2
  let wx : ℝ → ℝ × ℝ → ℝ := fun t p ↦ deriv (fun x' ↦ w t (x', p.2)) p.1
  let wy : ℝ → ℝ × ℝ → ℝ := fun t p ↦ deriv (fun y' ↦ w t (p.1, y')) p.2
  have hw_c1 : ContDiff ℝ 1 (Function.uncurry w) :=
    (hua_c2.of_le (by decide)).sub (hub_c2.of_le (by decide))
  have huax_c1 : ContDiff ℝ 1 (Function.uncurry uax) := contDiff_partial_x_2d hua_c2
  have huay_c1 : ContDiff ℝ 1 (Function.uncurry uay) := contDiff_partial_y_2d hua_c2
  have hubx_c1 : ContDiff ℝ 1 (Function.uncurry ubx) := contDiff_partial_x_2d hub_c2
  have huby_c1 : ContDiff ℝ 1 (Function.uncurry uby) := contDiff_partial_y_2d hub_c2
  have hwx_eq : ∀ t p, wx t p = uax t p - ubx t p := fun t ⟨x, y⟩ ↦
    ((hasDerivAt_x_2d hua_c2 t x y).sub (hasDerivAt_x_2d hub_c2 t x y)).deriv
  have hwy_eq : ∀ t p, wy t p = uay t p - uby t p := fun t ⟨x, y⟩ ↦
    ((hasDerivAt_y_2d hua_c2 t x y).sub (hasDerivAt_y_2d hub_c2 t x y)).deriv
  have hwx_c1 : ContDiff ℝ 1 (Function.uncurry wx) :=
    (show Function.uncurry wx = fun q ↦ Function.uncurry uax q - Function.uncurry ubx q from
      funext fun ⟨t, p⟩ ↦ hwx_eq t p) ▸ huax_c1.sub hubx_c1
  have hwy_c1 : ContDiff ℝ 1 (Function.uncurry wy) :=
    (show Function.uncurry wy = fun q ↦ Function.uncurry uay q - Function.uncurry uby q from
      funext fun ⟨t, p⟩ ↦ hwy_eq t p) ▸ huay_c1.sub huby_c1
  have hw_per : ∀ s, IsPeriodic2D (w s) := fun s ↦
    (isPeriodic2D_def _).mpr
      ⟨fun x y ↦ by simp [w, ((isPeriodic2D_def _).mp (hua_per s)).1 x y,
          ((isPeriodic2D_def _).mp (hub_per s)).1 x y],
       fun x y ↦ by simp [w, ((isPeriodic2D_def _).mp (hua_per s)).2 x y,
          ((isPeriodic2D_def _).mp (hub_per s)).2 x y]⟩
  let D : ℝ := linfSpace2D (fun p ↦ a p - b p)
  let E : ℝ → ℝ := fun t ↦ ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, (w t (x, y)) ^ 2
  let H : ℝ → ℝ := fun t ↦ ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
    ((ubx t (x, y)) ^ 2 + (uby t (x, y)) ^ 2)
  have hE_hasDeriv := hasDerivAt_sq_double_integral_2d hw_c1
  have hE_deriv_le : ∀ t : ℝ, deriv E t ≤ (D ^ 2 / m) * H t := fun t ↦ by
    rw [(hE_hasDeriv t).deriv]
    have hw_t_cont := continuous_slice_2d hw_c1.continuous t
    have hwx_t_cont := continuous_slice_2d hwx_c1.continuous t
    have hwy_t_cont := continuous_slice_2d hwy_c1.continuous t
    have huax_t_cont := continuous_slice_2d huax_c1.continuous t
    have huay_t_cont := continuous_slice_2d huay_c1.continuous t
    have hubx_t_cont := continuous_slice_2d hubx_c1.continuous t
    have huby_t_cont := continuous_slice_2d huby_c1.continuous t
    have h_adx := continuous_deriv_flux_x_2d ha_diff huax_c1 t
    have h_ady := continuous_deriv_flux_y_2d ha_diff huay_c1 t
    have h_bdx := continuous_deriv_flux_x_2d hb_diff hubx_c1 t
    have h_bdy := continuous_deriv_flux_y_2d hb_diff huby_c1 t
    have h_in : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        (∫ y in (0 : ℝ)..1, 2 * w t (x, y) * deriv (fun s ↦ w s (x, y)) t) =
        2 * ∫ y in (0 : ℝ)..1, ((w t (x, y) * deriv (fun x' ↦ a (x', y) * uax t (x', y)) x -
          w t (x, y) * deriv (fun x' ↦ b (x', y) * ubx t (x', y)) x) +
          (w t (x, y) * deriv (fun y' ↦ a (x, y') * uay t (x, y')) y -
          w t (x, y) * deriv (fun y' ↦ b (x, y') * uby t (x, y')) y)) := fun x _ ↦ by
      have h_pt : ∀ y ∈ Set.uIcc (0 : ℝ) 1, 2 * w t (x, y) * deriv (fun s ↦ w s (x, y)) t =
          2 * ((w t (x, y) * deriv (fun x' ↦ a (x', y) * uax t (x', y)) x -
            w t (x, y) * deriv (fun x' ↦ b (x', y) * ubx t (x', y)) x) +
            (w t (x, y) * deriv (fun y' ↦ a (x, y') * uay t (x, y')) y -
            w t (x, y) * deriv (fun y' ↦ b (x, y') * uby t (x, y')) y)) := fun y _ ↦ by
        rw [show deriv (fun s ↦ w s (x, y)) t =
            deriv (fun s ↦ uₐ s (x, y)) t - deriv (fun s ↦ u_b s (x, y)) t from
          ((hasDerivAt_t_2d hua_c2 t (x, y)).sub (hasDerivAt_t_2d hub_c2 t (x, y))).deriv]
        have hpdea := hua_pde t (x, y); have hpdeb := hub_pde t (x, y)
        rw [show deriv (fun s ↦ uₐ s (x, y)) t - deriv (fun s ↦ u_b s (x, y)) t =
            (deriv (fun x' ↦ a (x', y) * uax t (x', y)) x -
              deriv (fun x' ↦ b (x', y) * ubx t (x', y)) x) +
            (deriv (fun y' ↦ a (x, y') * uay t (x, y')) y -
              deriv (fun y' ↦ b (x, y') * uby t (x, y')) y)
          by dsimp [uax, uay, ubx, uby]; linarith]; ring
      rw [intervalIntegral.integral_congr h_pt, intervalIntegral.integral_const_mul]
    have h_dadd := double_integral_add ((hw_t_cont.mul h_adx).sub (hw_t_cont.mul h_bdx))
      ((hw_t_cont.mul h_ady).sub (hw_t_cont.mul h_bdy))
    have h_dsub1 := double_integral_sub (hw_t_cont.mul h_adx) (hw_t_cont.mul h_bdx)
    have h_dsub2 := double_integral_sub (hw_t_cont.mul h_ady) (hw_t_cont.mul h_bdy)
    simp only [Pi.mul_apply, Pi.sub_apply] at h_dadd h_dsub1 h_dsub2
    have ha_c1 : ContDiff ℝ 1 a := ha_diff.of_le (by decide)
    have hb_c1 : ContDiff ℝ 1 b := hb_diff.of_le (by decide)
    rw [intervalIntegral.integral_congr h_in, intervalIntegral.integral_const_mul,
      ← h_dadd, ← h_dsub1, ← h_dsub2, double_integral_ibp_x hw_c1 ha_c1 huax_c1 hw_per ha_per
        (fun s ↦ isPeriodic2D_partial_x (hua_per s)) hwx_t_cont h_adx,
      double_integral_ibp_x hw_c1 hb_c1 hubx_c1 hw_per hb_per
        (fun s ↦ isPeriodic2D_partial_x (hub_per s)) hwx_t_cont h_bdx,
      double_integral_ibp_y hw_c1 ha_c1 huay_c1 hw_per ha_per
        (fun s ↦ isPeriodic2D_partial_y (hua_per s)),
      double_integral_ibp_y hw_c1 hb_c1 huby_c1 hw_per hb_per
        (fun s ↦ isPeriodic2D_partial_y (hub_per s)), neg_sub_neg, neg_sub_neg]
    have h_dsub_x := double_integral_sub (hwx_t_cont.mul (hb_diff.continuous.mul hubx_t_cont))
      (hwx_t_cont.mul (ha_diff.continuous.mul huax_t_cont))
    have h_dsub_y := double_integral_sub (hwy_t_cont.mul (hb_diff.continuous.mul huby_t_cont))
      (hwy_t_cont.mul (ha_diff.continuous.mul huay_t_cont))
    have h_dadd_xy := double_integral_add
      ((hwx_t_cont.mul (hb_diff.continuous.mul hubx_t_cont)).sub
        (hwx_t_cont.mul (ha_diff.continuous.mul huax_t_cont)))
      ((hwy_t_cont.mul (hb_diff.continuous.mul huby_t_cont)).sub
        (hwy_t_cont.mul (ha_diff.continuous.mul huay_t_cont)))
    simp only [Pi.mul_apply, Pi.sub_apply] at h_dsub_x h_dsub_y h_dadd_xy
    rw [h_dsub_x, h_dsub_y, h_dadd_xy, ← double_integral_const_mul 2]
    have h_rew_lhs : (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, 2 *
          ((wx t (x, y) * (b (x, y) * ubx t (x, y)) - wx t (x, y) * (a (x, y) * uax t (x, y))) +
            (wy t (x, y) * (b (x, y) * uby t (x, y)) - wy t (x, y) * (a (x, y) * uay t (x, y))))) =
        ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ((-2 * a (x, y) * (wx t (x, y)) ^ 2 +
            2 * (-wx t (x, y)) * ((a (x, y) - b (x, y)) * ubx t (x, y))) +
          (-2 * a (x, y) * (wy t (x, y)) ^ 2 +
            2 * (-wy t (x, y)) * ((a (x, y) - b (x, y)) * uby t (x, y)))) := by
      refine intervalIntegral.integral_congr fun x _ ↦ intervalIntegral.integral_congr fun y _ ↦ ?_
      rw [show uax t (x, y) = wx t (x, y) + ubx t (x, y) by linarith [hwx_eq t (x, y)],
        show uay t (x, y) = wy t (x, y) + uby t (x, y) by linarith [hwy_eq t (x, y)]]; ring
    rw [h_rew_lhs, show (D ^ 2 / m) * H t = _ from (double_integral_const_mul (D ^ 2 / m) _).symm]
    refine double_integral_mono_on ((((ha_diff.continuous.const_mul (-2)).mul
        (hwx_t_cont.pow 2)).add ((hwx_t_cont.neg.const_mul 2).mul
          ((ha_diff.continuous.sub hb_diff.continuous).mul hubx_t_cont))).add
        (((ha_diff.continuous.const_mul (-2)).mul (hwy_t_cont.pow 2)).add
          ((hwy_t_cont.neg.const_mul 2).mul
            ((ha_diff.continuous.sub hb_diff.continuous).mul huby_t_cont))))
      (((hubx_t_cont.pow 2).add (huby_t_cont.pow 2)).const_mul (D ^ 2 / m)) fun x hx y hy ↦ ?_
    simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.pow_apply]
    have hD_xy : (a (x, y) - b (x, y)) ^ 2 ≤ D ^ 2 :=
      sq_le_linfSpace2D_sq (ha_diff.continuous.sub hb_diff.continuous) (p := (x, y)) ⟨hx, hy⟩
    have hx' :=
      young_coeff_diff_le_2d hm (ha_min (x, y)) hD_xy (u := ubx t (x, y)) (w := wx t (x, y))
    have hy' :=
      young_coeff_diff_le_2d hm (ha_min (x, y)) hD_xy (u := uby t (x, y)) (w := wy t (x, y))
    linarith [show (D ^ 2 / m) * ((ubx t (x, y)) ^ 2 + (uby t (x, y)) ^ 2) =
      (D ^ 2 / m) * (ubx t (x, y)) ^ 2 + (D ^ 2 / m) * (uby t (x, y)) ^ 2 by ring]
  have hE0 : E 0 = 0 := by simp [E, w, hua_init, hub_init]
  have hE_diff : Differentiable ℝ E := fun t ↦ (hE_hasDeriv t).differentiableAt
  have hE_deriv_cont : Continuous (deriv E) :=
    contDiff_one_continuous_deriv_2d (contDiff_sq_double_integral_2d hw_c1)
  have hH_cont : Continuous H :=
    continuous_double_integral_sq_add hubx_c1.continuous huby_c1.continuous
  have hH_nonneg : ∀ t ≥ 0, 0 ≤ H t := fun t _ ↦
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦
      intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ by positivity
  have hD_nonneg : 0 ≤ D := linfSpace2D_nonneg _
  have hEt_bound : ∀ s ∈ Set.Icc (0 : ℝ) T, E s ≤ (D ^ 2 / m) * B₁ := fun s hs ↦ by
    have h1 := intervalIntegral.integral_mono_on (μ := volume) hs.1
      (hE_deriv_cont.intervalIntegrable 0 s)
      ((hH_cont.const_mul (D ^ 2 / m)).intervalIntegrable 0 s) fun t _ ↦ hE_deriv_le t
    rw [intervalIntegral.integral_deriv_eq_sub (fun t _ ↦ hE_diff t)
      (hE_deriv_cont.intervalIntegrable 0 s), hE0, sub_zero,
      intervalIntegral.integral_const_mul] at h1
    have hH_mono : ∫ t in (0 : ℝ)..s, H t ≤ ∫ t in (0 : ℝ)..T, H t := by
      refine intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2 ?_
        (hH_cont.intervalIntegrable 0 T)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht; exact hH_nonneg t ht.1.le
    exact h1.trans (mul_le_mul_of_nonneg_left (hH_mono.trans hB₁_bound)
      (div_nonneg (sq_nonneg _) hm.le))
  have hB₁_nonneg : 0 ≤ B₁ :=
    (intervalIntegral.integral_nonneg hT.le fun t ht ↦ hH_nonneg t ht.1).trans hB₁_bound
  have h_double_int : ∫ s in (0 : ℝ)..T, E s ≤ (T * B₁ / m) * D ^ 2 := by
    have h1 := intervalIntegral.integral_mono_on (μ := volume) hT.le
      (hE_diff.continuous.intervalIntegrable 0 T)
      ((continuous_const (y := (D ^ 2 / m) * B₁)).intervalIntegrable 0 T) hEt_bound
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
    calc ∫ s in (0 : ℝ)..T, E s ≤ T * ((D ^ 2 / m) * B₁) := h1
      _ = (T * B₁ / m) * D ^ 2 := by ring
  have h_sqrt : Real.sqrt (∫ s in (0 : ℝ)..T, E s) ≤ Real.sqrt (T * B₁ / m) * D := by
    calc Real.sqrt (∫ s in (0 : ℝ)..T, E s) ≤ Real.sqrt ((T * B₁ / m) * D ^ 2) :=
          Real.sqrt_le_sqrt h_double_int
      _ = Real.sqrt (T * B₁ / m) * Real.sqrt (D ^ 2) := Real.sqrt_mul (by positivity) (D ^ 2)
      _ = Real.sqrt (T * B₁ / m) * D := by rw [Real.sqrt_sq hD_nonneg]
  exact h_sqrt.trans (mul_le_mul_of_nonneg_right (by linarith) hD_nonneg)

/-- Intended-domain joint hypothesis instantiation for 2D Lipschitz stability: non-degenerate
positive conductivities `a ≡ 1/100`, `b ≡ 2/100` on `[0, 1]²` with `m = 1/100`, `M = 1`, `T = 1`,
initial profile `u₀(x, y) = sin(2πx) cos(2πy)`, and source `f(t, x, y) = sin(πt)`. -/
theorem joint_hypotheses_concrete_2d :
    ∃ (m M T : ℝ) (u₀ a b : ℝ × ℝ → ℝ) (f : ℝ → ℝ × ℝ → ℝ),
      0 < m ∧ 0 < M ∧ 0 < T ∧ ContDiff ℝ 2 u₀ ∧ IsPeriodic2D u₀ ∧
      ContDiff ℝ 1 (Function.uncurry f) ∧ (∀ t, IsPeriodic2D (f t)) ∧
      ContDiff ℝ 2 a ∧ ContDiff ℝ 2 b ∧ IsPeriodic2D a ∧ IsPeriodic2D b ∧
      (∀ p : ℝ × ℝ, m ≤ a p) ∧ (∀ p : ℝ × ℝ, m ≤ b p) ∧ (∀ p : ℝ × ℝ, a p + b p ≤ M) :=
  ⟨1 / 100, 1, 1, fun p ↦ Real.sin (2 * Real.pi * p.1) * Real.cos (2 * Real.pi * p.2),
    fun _ ↦ 1 / 100, fun _ ↦ 2 / 100, fun t _ ↦ Real.sin (Real.pi * t),
    by norm_num, by norm_num, by norm_num,
    (Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst)).mul
      (Real.contDiff_cos.comp (contDiff_const.mul contDiff_snd)),
    (isPeriodic2D_def _).mpr ⟨fun x y ↦ by dsimp only; rw [show 2 * Real.pi * (x + 1) =
        2 * Real.pi * x + 2 * Real.pi by ring, Real.sin_add_two_pi],
      fun x y ↦ by dsimp only; rw [show 2 * Real.pi * (y + 1) =
        2 * Real.pi * y + 2 * Real.pi by ring, Real.cos_add_two_pi]⟩,
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst),
    fun _ ↦ (isPeriodic2D_def _).mpr ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩,
    contDiff_const, contDiff_const,
    (isPeriodic2D_def _).mpr ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩,
    (isPeriodic2D_def _).mpr ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩,
    fun _ ↦ le_rfl, fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩

end Papers.arxiv_2410_22822
