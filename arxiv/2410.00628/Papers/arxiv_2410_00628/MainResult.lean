/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Issa, "Weak-strong uniqueness
   principle for Hamilton-Jacobi equations", arXiv:2410.00628v1, https://arxiv.org/abs/2410.00628v1,
   DOI: https://doi.org/10.1090/proc/17426. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_00628.Characteristics
public import Papers.arxiv_2410_00628.HamiltonJacobi
public import Papers.arxiv_2410_00628.NullInitial

import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Weak-Strong Uniqueness Principle for Hamilton–Jacobi Equations

Complete formalization of Section 5 (*Proof of the main result*) and Section 1's main theorem
(Theorem 1.1, `\label{t.mainresult}`) and semi-convex variant from Victor Issa,
*Weak-Strong Uniqueness Principle for Hamilton-Jacobi Equations* (`arXiv:2410.00628`), on canonical
finite-dimensional Euclidean spaces `EuclideanSpace ℝ (Fin D)`.

1. **Difference estimate along characteristic curves (Lemma 5.1)**:
   `norm_sub_charFlow_le_integral` bounds `|f(t, X^t(x)) - g(t, X^t(x))|` by
   `c * ∫_0^t ‖∇ (f - g)(s, X^s(x))‖^2 ds` for almost every `x ∈ ℝ^D` and all `t ∈ [0, T)`.
2. **Weak-strong uniqueness principle (Theorem 1.1)**:
   `weak_strong_uniqueness` and `weak_strong_uniqueness_exists_unique` prove that whenever the
   Cauchy viscosity solution `g` of `∂_t g - H(∇ g) = 0`, `g(0, ·) = ψ` is differentiable on
   `(0, T) × ℝ^D` with uniformly spatial-Lipschitz gradient on `[0, T)`, `g` is the unique
   semi-concave weak solution on `[0, T] × ℝ^D` (without any convexity or concavity assumption on
   `H` or `ψ`).
3. **Semi-convex weak-strong uniqueness (Section 1 remark)**:
   `weak_strong_uniqueness_semiconvex` deduces the analogous uniqueness among semi-convex weak
   solutions via reflection `(ψ, H) ↦ (-ψ, p ↦ -H(-p))`.
4. **Intended-domain non-vacuity witness**:
   `exists_nontrivial_weak_strong_uniqueness_instance` constructs an explicit non-constant Cauchy
   viscosity solution in every positive dimension `D + 1` satisfying all hypotheses of Theorem 1.1.

## Main declarations

* `Papers.«arxiv-2410.00628».norm_sub_charFlow_le_integral`: quadratic gradient energy bound along
  characteristic trajectories (Lemma 5.1, `\label{l. control on the difference}`).
* `Papers.«arxiv-2410.00628».weak_strong_uniqueness`,
  `Papers.«arxiv-2410.00628».weak_strong_uniqueness_exists_unique`: weak-strong uniqueness for
  semi-concave weak solutions of Hamilton–Jacobi equations (Theorem 1.1, `\label{t.mainresult}`).
* `Papers.«arxiv-2410.00628».weak_strong_uniqueness_semiconvex`: weak-strong uniqueness for
  semi-convex weak solutions (Section 1 remark).
* `Papers.«arxiv-2410.00628».exists_nontrivial_weak_strong_uniqueness_instance`: non-trivial
  intended-domain witness in every positive dimension `D + 1`.

## Source correspondence

* `main.tex`, Section 1: Theorem 1.1 (`\label{t.mainresult}`,
  `weak_strong_uniqueness`, `weak_strong_uniqueness_exists_unique`) and semi-convex remark
  (`weak_strong_uniqueness_semiconvex`).
* `main.tex`, Section 5 (`\label{s.proof}`): Lemma 5.1
  (`\label{l. control on the difference}`, `norm_sub_charFlow_le_integral`) and proof of
  Theorem 1.1.
-/

public section

noncomputable section

open Filter Function intervalIntegral MeasureTheory Metric Set Topology
open scoped ENNReal Gradient NNReal RealInnerProductSpace

namespace Papers.arxiv_2410_00628

/-! ### Second-order Taylor bound, slice gradient bound, and measurability along flows -/

private lemma exists_taylor_bound_of_contDiff_two {D : ℕ}
    {H : EuclideanSpace ℝ (Fin D) → ℝ} (hH : ContDiff ℝ 2 H) {R : ℝ} (hR : 0 ≤ R) :
    ∃ c : ℝ, 0 < c ∧
      ∀ p q : EuclideanSpace ℝ (Fin D), ‖p‖ ≤ R → ‖q‖ ≤ R →
        |H (p + q) - H p - ⟪∇ H p, q⟫| ≤ c * ‖q‖ ^ 2 := by
  have hgrad_cd : ContDiff ℝ 1 (∇ H) := hH.gradient_right (m := 1) le_rfl
  have hfderiv_cont : Continuous (fderiv ℝ (∇ H)) := hgrad_cd.continuous_fderiv one_ne_zero
  obtain ⟨M, hM⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin D)) (2 * R)).exists_bound_of_continuousOn
      hfderiv_cont.continuousOn
  set c : ℝ := max M 0 + 1
  have hc : 0 < c := by positivity
  have hgrad_lip : ∀ z w : EuclideanSpace ℝ (Fin D),
      z ∈ Metric.closedBall 0 (2 * R) → w ∈ Metric.closedBall 0 (2 * R) →
        ‖∇ H z - ∇ H w‖ ≤ c * ‖z - w‖ := fun z w hz hw ↦
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin D)) (2 * R)).norm_image_sub_le_of_norm_fderiv_le
      (fun y _ ↦ hgrad_cd.differentiable one_ne_zero y)
      (fun y hy ↦ (hM y hy).trans (by linarith [le_max_left M 0])) hw hz
  refine ⟨c, hc, fun p q hp hq ↦ ?_⟩
  set γ : ℝ → ℝ := fun s ↦ H (p + s • q)
  have hγ_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt γ ⟪∇ H (p + s • q), q⟫ s := fun s _ ↦ by
    have hline : HasDerivAt (fun r : ℝ ↦ p + r • q) q s := by
      simpa using ((hasDerivAt_id s).smul_const q).const_add p
    have hgrad_at := (hH.differentiable two_ne_zero (p + s • q)).hasGradientAt
    simpa [γ, Function.comp_def, InnerProductSpace.toDual_apply_apply] using
      hgrad_at.hasFDerivAt.comp_hasDerivAt s hline
  have hcont_int : Continuous (fun s : ℝ ↦ ⟪∇ H (p + s • q), q⟫) :=
    ((hgrad_cd.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))).inner
      continuous_const)
  have hftc : ∫ s in (0 : ℝ)..1, ⟪∇ H (p + s • q), q⟫ = H (p + q) - H p := by
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hγ_deriv
      (hcont_int.intervalIntegrable 0 1)
    simpa [γ] using heq
  have hconst_int : ∫ _s in (0 : ℝ)..1, ⟪∇ H p, q⟫ = ⟪∇ H p, q⟫ := by
    simp
  have hsub_int := intervalIntegral.integral_sub
    (f := fun s : ℝ ↦ ⟪∇ H (p + s • q), q⟫) (g := fun _ : ℝ ↦ ⟪∇ H p, q⟫)
    (hcont_int.intervalIntegrable 0 1) (intervalIntegrable_const (μ := volume))
  have hdiff_eq : H (p + q) - H p - ⟪∇ H p, q⟫ =
      ∫ s in (0 : ℝ)..1, (⟪∇ H (p + s • q), q⟫ - ⟪∇ H p, q⟫) := by
    linarith [hftc, hconst_int, hsub_int]
  rw [hdiff_eq, ← Real.norm_eq_abs]
  have habs := intervalIntegral.norm_integral_le_integral_norm
    (μ := volume) (f := fun s : ℝ ↦ ⟪∇ H (p + s • q), q⟫ - ⟪∇ H p, q⟫) zero_le_one
  have hmono := intervalIntegral.integral_mono_on zero_le_one
    ((hcont_int.sub continuous_const).norm.intervalIntegrable 0 1)
    (intervalIntegrable_const (μ := volume)) fun s hs ↦ by
      dsimp only [Pi.sub_apply]
      have hp_mem : p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin D)) (2 * R) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        linarith
      have hps_mem : p + s • q ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin D)) (2 * R) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        calc ‖p + s • q‖ ≤ ‖p‖ + ‖s • q‖ := norm_add_le _ _
          _ = ‖p‖ + |s| * ‖q‖ := by rw [norm_smul, Real.norm_eq_abs]
          _ ≤ R + 1 * R := by
              rw [abs_of_nonneg hs.1]
              nlinarith [hs.2, norm_nonneg q]
          _ = 2 * R := by ring
      have hsub_inner : ⟪∇ H (p + s • q), q⟫ - ⟪∇ H p, q⟫ = ⟪∇ H (p + s • q) - ∇ H p, q⟫ :=
        (inner_sub_left _ _ _).symm
      rw [hsub_inner]
      calc ‖⟪∇ H (p + s • q) - ∇ H p, q⟫‖
        _ ≤ ‖∇ H (p + s • q) - ∇ H p‖ * ‖q‖ := norm_inner_le_norm _ _
        _ ≤ (c * ‖(p + s • q) - p‖) * ‖q‖ := by
            gcongr
            exact hgrad_lip (p + s • q) p hps_mem hp_mem
        _ = c * (|s| * ‖q‖) * ‖q‖ := by
            rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
        _ ≤ c * (1 * ‖q‖) * ‖q‖ := by
            rw [abs_of_nonneg hs.1]
            gcongr
            exact hs.2
        _ = c * ‖q‖ ^ 2 := by ring
  have hrhs : ∫ _s in (0 : ℝ)..1, c * ‖q‖ ^ 2 = c * ‖q‖ ^ 2 := by simp
  exact habs.trans (hmono.trans_eq hrhs)

private lemma norm_gradient_le_of_lipschitzOnWith {D : ℕ} {T t : ℝ} {Kw : ℝ≥0}
    {w : ℝ → EuclideanSpace ℝ (Fin D) → ℝ}
    (hw : LipschitzOnWith Kw (Function.uncurry w) (Set.Icc 0 T ×ˢ Set.univ))
    (ht : t ∈ Set.Icc 0 T) (x : EuclideanSpace ℝ (Fin D)) :
    ‖∇ (w t) x‖ ≤ Kw := by
  by_cases hdx : DifferentiableAt ℝ (w t) x
  · rw [TauCeti.norm_gradient_eq_norm_fderiv]
    have hwt_lip : LipschitzWith Kw (w t) := by
      refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
      have hd := hw.dist_le_mul (x := (t, u)) (y := (t, v)) ⟨ht, mem_univ u⟩ ⟨ht, mem_univ v⟩
      simpa [Prod.dist_eq] using hd
    exact norm_fderiv_le_of_lipschitz ℝ hwt_lip
  · rw [gradient_eq_zero_of_not_differentiableAt hdx, norm_zero]
    exact Kw.coe_nonneg

private lemma lipschitzOnWith_charCurve {D : ℕ} {T t M : ℝ}
    {H : EuclideanSpace ℝ (Fin D) → ℝ} {g : ℝ → EuclideanSpace ℝ (Fin D) → ℝ}
    (hT : 0 < T) (hH : ContDiff ℝ 2 H)
    (hg_lip : ∃ Kg : ℝ≥0, LipschitzOnWith Kg (Function.uncurry g) (Set.Icc 0 T ×ˢ Set.univ))
    (hg_diff : ∀ s ∈ Set.Ioo 0 T, ∀ x, DifferentiableAt ℝ (Function.uncurry g) (s, x))
    (hg_grad_lip : ∃ L : ℝ, 0 ≤ L ∧
      ∀ s ∈ Set.Ico 0 T, ∀ x y, ‖∇ (g s) x - ∇ (g s) y‖ ≤ L * ‖x - y‖)
    (hM : 0 ≤ M) (hMbdd : ∀ s ∈ Set.Ico 0 T, ∀ z, ‖charField H g s z‖ ≤ M)
    (ht : t ∈ Set.Ico 0 T) (x : EuclideanSpace ℝ (Fin D)) :
    LipschitzOnWith (max 1 M.toNNReal)
      (fun s ↦ (s, charFlow H g s x)) (Set.uIcc 0 t) := by
  rw [uIcc_of_le ht.1]
  refine LipschitzOnWith.of_dist_le_mul fun s₁ hs₁ s₂ hs₂ ↦ ?_
  rw [Prod.dist_eq, Real.dist_eq]
  have hflow_dist : dist (charFlow H g s₁ x) (charFlow H g s₂ x) ≤ M * |s₁ - s₂| := by
    rw [dist_comm, dist_eq_norm, abs_sub_comm]
    exact norm_charFlow_sub_le hT hH hg_lip hg_diff hg_grad_lip hMbdd ht hs₁ hs₂ x
  have h1 : |s₁ - s₂| ≤ (max (1 : ℝ≥0) M.toNNReal : ℝ) * |s₁ - s₂| := by
    have hle1 : (1 : ℝ) ≤ (max (1 : ℝ≥0) M.toNNReal : ℝ) := by
      exact_mod_cast le_max_left (1 : ℝ≥0) M.toNNReal
    nlinarith [abs_nonneg (s₁ - s₂)]
  have h2 : M * |s₁ - s₂| ≤ (max (1 : ℝ≥0) M.toNNReal : ℝ) * |s₁ - s₂| := by
    have hle2 : M ≤ (max (1 : ℝ≥0) M.toNNReal : ℝ) := by
      calc M = (M.toNNReal : ℝ) := (Real.coe_toNNReal M hM).symm
        _ ≤ (max (1 : ℝ≥0) M.toNNReal : ℝ) := by
            exact_mod_cast le_max_right (1 : ℝ≥0) M.toNNReal
    nlinarith [abs_nonneg (s₁ - s₂)]
  exact max_le h1 (hflow_dist.trans h2)

private lemma intervalIntegrable_norm_grad_sq_of_ae_diff {D : ℕ} {T t : ℝ} {Ku : ℝ≥0}
    {H : EuclideanSpace ℝ (Fin D) → ℝ} {g u : ℝ → EuclideanSpace ℝ (Fin D) → ℝ}
    (hT : 0 < T) (hH : ContDiff ℝ 2 H)
    (hg_lip : ∃ Kg : ℝ≥0, LipschitzOnWith Kg (Function.uncurry g) (Set.Icc 0 T ×ˢ Set.univ))
    (hg_diff : ∀ s ∈ Set.Ioo 0 T, ∀ x, DifferentiableAt ℝ (Function.uncurry g) (s, x))
    (hg_grad_lip : ∃ L : ℝ, 0 ≤ L ∧
      ∀ s ∈ Set.Ico 0 T, ∀ x y, ‖∇ (g s) x - ∇ (g s) y‖ ≤ L * ‖x - y‖)
    (hu_lip : LipschitzOnWith Ku (Function.uncurry u) (Set.Icc 0 T ×ˢ Set.univ))
    (ht : t ∈ Set.Ico 0 T) (x : EuclideanSpace ℝ (Fin D))
    (hae_diff : ∀ᵐ s ∂volume, s ∈ Set.Ioo 0 T →
      DifferentiableAt ℝ (Function.uncurry u) (s, charFlow H g s x)) :
    IntervalIntegrable (fun s ↦ ‖∇ (u s) (charFlow H g s x)‖ ^ 2) volume 0 t := by
  obtain ⟨_, M, _, hM, _, hMbdd⟩ :=
    exists_lipschitz_bound_charField hT hH hg_lip hg_diff hg_grad_lip
  have hcurve_lip :=
    lipschitzOnWith_charCurve hT hH hg_lip hg_diff hg_grad_lip hM hMbdd ht x
  let G_meas : ℝ → EuclideanSpace ℝ (Fin D) := fun s ↦
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin D))).symm
      ((fderiv ℝ (Function.uncurry u) (s, charFlow H g s x)).comp (ContinuousLinearMap.inr ℝ ℝ _))
  have hcurve_aem : AEMeasurable
      (fun s ↦ (s, charFlow H g s x)) (volume.restrict (Set.uIoc 0 t)) :=
    (hcurve_lip.continuousOn.mono Set.Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc
  let toVec := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin D))).symm
  have hG_aem : AEMeasurable G_meas (volume.restrict (Set.uIoc 0 t)) :=
    toVec.continuous.measurable.comp_aemeasurable
      (((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin D))
        (ℝ × EuclideanSpace ℝ (Fin D)) ℝ).flip
          (ContinuousLinearMap.inr ℝ ℝ _)).continuous.measurable.comp_aemeasurable
            ((measurable_fderiv ℝ (Function.uncurry u)).comp_aemeasurable hcurve_aem))
  have hae_eq_G : (fun s ↦ ‖∇ (u s) (charFlow H g s x)‖ ^ 2) =ᵐ[volume.restrict (Set.uIoc 0 t)]
      fun s ↦ ‖G_meas s‖ ^ 2 := by
    rw [uIoc_of_le ht.1, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hae_diff] with s hs hs_oo
    have hs_IooT : s ∈ Set.Ioo 0 T := ⟨hs_oo.1, hs_oo.2.trans ht.2⟩
    rw [gradient_eq_toDual_symm_fderiv (hs hs_IooT)]
  have hbdd_G : ∀ᵐ s ∂(volume.restrict (Set.uIoc 0 t)),
      ‖‖G_meas s‖ ^ 2‖ ≤ (Ku : ℝ) ^ 2 := by
    rw [uIoc_of_le ht.1, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hae_diff] with s hs hs_oo
    have hs_IooT : s ∈ Set.Ioo 0 T := ⟨hs_oo.1, hs_oo.2.trans ht.2⟩
    have hG_eq : G_meas s = ∇ (u s) (charFlow H g s x) :=
      (gradient_eq_toDual_symm_fderiv (hs hs_IooT)).symm
    rw [hG_eq, Real.norm_of_nonneg (sq_nonneg _)]
    have hnorm_le := norm_gradient_le_of_lipschitzOnWith hu_lip
      (Ioo_subset_Icc_self hs_IooT) (charFlow H g s x)
    gcongr
  have hmeas_fn : AEStronglyMeasurable
      (fun s ↦ ‖∇ (u s) (charFlow H g s x)‖ ^ 2) (volume.restrict (Set.uIoc 0 t)) :=
    ((continuous_norm.pow 2).measurable.comp_aemeasurable
      hG_aem).aestronglyMeasurable.congr hae_eq_G.symm
  have hbdd_fn : ∀ᵐ s ∂(volume.restrict (Set.uIoc 0 t)),
      ‖‖∇ (u s) (charFlow H g s x)‖ ^ 2‖ ≤ (Ku : ℝ) ^ 2 := by
    filter_upwards [hae_eq_G, hbdd_G] with s heq hb
    rwa [heq]
  rw [intervalIntegrable_iff]
  exact MeasureTheory.IntegrableOn.of_bound measure_Ioc_lt_top hmeas_fn ((Ku : ℝ) ^ 2) hbdd_fn

/-! ### Difference estimate along characteristic curves (Lemma 5.1) -/

/-- **Control on the difference along characteristics (Lemma 5.1,
`\label{l. control on the difference}`).**
Let `g` be a Cauchy viscosity solution of $\partial_t g - H(\nabla g) = 0$ on `[0, T] × ℝ^D`
(`T > 0`, `H` of class `C^2`) that is differentiable on `(0, T) × ℝ^D` with uniformly
spatial-Lipschitz gradient on `[0, T)`, and let `f` be any semi-concave weak solution with the same
initial datum `ψ`. Then there exists `c > 0` such that for almost every `x ∈ ℝ^D` and every
`t ∈ [0, T)`, `|f(t, X^t(x)) - g(t, X^t(x))| ≤ c * ∫_0^t ‖∇ (f - g)(s, X^s(x))‖^2 ds`. -/
theorem norm_sub_charFlow_le_integral {D : ℕ}
    {H : EuclideanSpace ℝ (Fin D) → ℝ} {ψ : EuclideanSpace ℝ (Fin D) → ℝ}
    {T : ℝ} {g f : ℝ → EuclideanSpace ℝ (Fin D) → ℝ}
    (hT : 0 < T) (hH : ContDiff ℝ 2 H)
    (hg_visc : IsHJCauchyViscositySol H ψ T g)
    (hg_diff : ∀ t ∈ Set.Ioo 0 T, ∀ x, DifferentiableAt ℝ (Function.uncurry g) (t, x))
    (hg_grad_lip : ∃ L : ℝ, 0 ≤ L ∧
      ∀ t ∈ Set.Ico 0 T, ∀ x y, ‖∇ (g t) x - ∇ (g t) y‖ ≤ L * ‖x - y‖)
    (hf : IsSemiConcaveWeakSolOn H ψ T f) :
    ∃ c : ℝ, 0 < c ∧
      ∀ᵐ x ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin D))),
        ∀ t ∈ Set.Ico 0 T,
          |f t (charFlow H g t x) - g t (charFlow H g t x)| ≤
            c * ∫ s in (0 : ℝ)..t,
              ‖∇ (fun y ↦ f s y - g s y) (charFlow H g s x)‖ ^ 2 := by
  rw [isHJCauchyViscositySol_iff] at hg_visc
  rcases hg_visc with ⟨⟨Kg, hKg⟩, hg_init, hvisc⟩
  rw [isSemiConcaveWeakSolOn_iff] at hf
  rcases hf with ⟨⟨Kf, hKf⟩, hf_init, hf_ae, _⟩
  let u : ℝ → EuclideanSpace ℝ (Fin D) → ℝ := fun t y ↦ f t y - g t y
  have hu_lip : LipschitzOnWith (Kf + Kg) (Function.uncurry u) (Set.Icc 0 T ×ˢ Set.univ) :=
    hKf.sub hKg
  set R : ℝ := (Kf : ℝ) + (Kg : ℝ)
  have hR : 0 ≤ R := by positivity
  obtain ⟨c, hc, hH_taylor⟩ := exists_taylor_bound_of_contDiff_two hH hR
  obtain ⟨_, M, _, hM, _, hMbdd⟩ :=
    exists_lipschitz_bound_charField hT hH ⟨Kg, hKg⟩ hg_diff hg_grad_lip
  let Bad : Set (ℝ × EuclideanSpace ℝ (Fin D)) :=
    {p ∈ Set.Ioo 0 T ×ˢ Set.univ |
      ¬ (DifferentiableAt ℝ (Function.uncurry f) p ∧
        deriv (fun r ↦ f r p.2) p.1 - H (∇ (f p.1) p.2) = 0)}
  have hBad_null : volume Bad = 0 := by
    rw [ae_restrict_iff' (measurableSet_Ioo.prod MeasurableSet.univ)] at hf_ae
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hf_ae] with p hp hmem
    exact hmem.2 (hp hmem.1)
  let B_pull : Set (ℝ × EuclideanSpace ℝ (Fin D)) :=
    {p ∈ Set.Ioo 0 T ×ˢ Set.univ | spaceTimeChar H g p ∈ Bad}
  have hB_pull_sub : B_pull ⊆ spaceTimeCharInv H g '' Bad := by
    rintro ⟨s, y⟩ ⟨hsy, hbad⟩
    have hs : s ∈ Set.Ico 0 T := Ioo_subset_Ico_self hsy.1
    refine ⟨spaceTimeChar H g (s, y), hbad, ?_⟩
    rw [spaceTimeChar_apply, spaceTimeCharInv_apply,
      charFlowInv_charFlow hT hH ⟨Kg, hKg⟩ hg_diff hg_grad_lip hs y]
  have hBad_sub : Bad ⊆ Set.Ico 0 T ×ˢ Set.univ := fun p hp ↦
    ⟨Ioo_subset_Ico_self hp.1.1, mem_univ _⟩
  have hB_pull_null : volume B_pull = 0 :=
    measure_mono_null hB_pull_sub
      (spaceTimeCharInv_image_ae_null hT hH ⟨Kg, hKg⟩ hg_diff hg_grad_lip hBad_sub hBad_null)
  let M_pull : Set (ℝ × EuclideanSpace ℝ (Fin D)) := toMeasurable volume B_pull
  have hM_pull_meas : MeasurableSet M_pull := measurableSet_toMeasurable volume B_pull
  have hM_pull_null : (volume.prod volume) (Prod.swap ⁻¹' M_pull) = 0 := by
    rw [← Measure.map_apply measurable_swap hM_pull_meas,
      Measure.prod_swap, ← Measure.volume_eq_prod, measure_toMeasurable]
    exact hB_pull_null
  rw [Measure.measure_prod_null (measurable_swap hM_pull_meas)] at hM_pull_null
  refine ⟨c, hc, ?_⟩
  filter_upwards [hM_pull_null] with x hx_null t ht
  simp only [Pi.zero_apply] at hx_null
  let γ : ℝ → ℝ := fun s ↦ u s (charFlow H g s x)
  have hγ0 : γ 0 = 0 := by
    simp [γ, u, charFlow_zero, hf_init, hg_init]
  have hcurve_lip :=
    lipschitzOnWith_charCurve hT hH ⟨Kg, hKg⟩ hg_diff hg_grad_lip hM hMbdd ht x
  have hγ_lip : LipschitzOnWith ((Kf + Kg) * max 1 M.toNNReal) γ (Set.uIcc 0 t) := by
    have hmaps : MapsTo (fun s ↦ (s, charFlow H g s x))
        (Set.uIcc 0 t) (Set.Icc 0 T ×ˢ Set.univ) := by
      intro s hs
      rw [uIcc_of_le ht.1] at hs
      exact ⟨Set.Icc_subset_Icc_right ht.2.le hs, mem_univ _⟩
    exact hu_lip.comp hcurve_lip hmaps
  have hγ_ac : AbsolutelyContinuousOnInterval γ 0 t := hγ_lip.absolutelyContinuousOnInterval
  have hftc : ∫ s in (0 : ℝ)..t, deriv γ s = γ t := by
    simpa [hγ0] using hγ_ac.integral_deriv_eq_sub
  have habs : |γ t| ≤ ∫ s in (0 : ℝ)..t, |deriv γ s| := by
    rw [← hftc]
    exact intervalIntegral.abs_integral_le_integral_abs ht.1
  have hae_s : ∀ᵐ s ∂volume, s ∈ Set.Ioo 0 T →
      DifferentiableAt ℝ (Function.uncurry f) (s, charFlow H g s x) ∧
        deriv (fun r ↦ f r (charFlow H g s x)) s -
          H (∇ (f s) (charFlow H g s x)) = 0 := by
    rw [ae_iff]
    refine measure_mono_null (fun s hs ↦ ?_) hx_null
    simp only [Set.mem_ofPred_eq, not_imp] at hs
    exact subset_toMeasurable volume B_pull ⟨⟨hs.1, mem_univ x⟩, ⟨⟨hs.1, mem_univ _⟩, hs.2⟩⟩
  have hae_u_diff : ∀ᵐ s ∂volume, s ∈ Set.Ioo 0 T →
      DifferentiableAt ℝ (Function.uncurry u) (s, charFlow H g s x) := by
    filter_upwards [hae_s] with s hs hs_oo
    exact (hs hs_oo).1.sub (hg_diff s hs_oo (charFlow H g s x))
  have hae_bound : ∀ᵐ s ∂(volume.restrict (Set.Ioo 0 t)),
      |deriv γ s| ≤ c * ‖∇ (u s) (charFlow H g s x)‖ ^ 2 := by
    have h0_ne : ∀ᵐ s ∂volume, s ≠ (0 : ℝ) := ae_iff.2 (by simp)
    have ht_ne : ∀ᵐ s ∂volume, s ≠ t := ae_iff.2 (by simp)
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hae_s, h0_ne, ht_ne] with s hs _ _ hs_oo
    have hs_IooT : s ∈ Set.Ioo 0 T := ⟨hs_oo.1, hs_oo.2.trans ht.2⟩
    have hs_IccT : s ∈ Set.Icc 0 T := Ioo_subset_Icc_self hs_IooT
    obtain ⟨hf_diff, hf_pde⟩ := hs hs_IooT
    set y : EuclideanSpace ℝ (Fin D) := charFlow H g s x
    have hg_diff_s : DifferentiableAt ℝ (Function.uncurry g) (s, y) := hg_diff s hs_IooT y
    have hg_pde : deriv (fun r ↦ g r y) s - H (∇ (g s) y) = 0 :=
      deriv_sub_hamiltonian_eq_zero_of_differentiableAt hvisc hs_IooT.1 hg_diff_s
    have hu_diff : DifferentiableAt ℝ (Function.uncurry u) (s, y) := hf_diff.sub hg_diff_s
    have hcurve_deriv : HasDerivAt (fun τ ↦ (τ, charFlow H g τ x))
        ((1 : ℝ), charField H g s y) s :=
      (hasDerivAt_id s).prodMk
        (hasDerivAt_charFlow_curve hT hH ⟨Kg, hKg⟩ hg_diff hg_grad_lip ht hs_oo x)
    have hchain : HasDerivAt γ
        (fderiv ℝ (Function.uncurry u) (s, y) ((1 : ℝ), charField H g s y)) s := by
      simpa [γ, Function.comp_def] using hu_diff.hasFDerivAt.comp_hasDerivAt s hcurve_deriv
    have hvec : ((1 : ℝ), charField H g s y) =
        ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin D))) +
          ContinuousLinearMap.inr ℝ ℝ _ (charField H g s y) := by
      ext <;> simp
    have hspatial : fderiv ℝ (Function.uncurry u) (s, y)
        (ContinuousLinearMap.inr ℝ ℝ _ (charField H g s y)) =
        ⟪∇ (u s) y, charField H g s y⟫ := by
      change (fderiv ℝ (Function.uncurry u) (s, y) ∘SL ContinuousLinearMap.inr ℝ ℝ _)
        (charField H g s y) = _
      rw [← InnerProductSpace.toDual_symm_apply, ← gradient_eq_toDual_symm_fderiv hu_diff]
    have hderiv_γ : deriv γ s =
        (H (∇ (f s) y) - H (∇ (g s) y)) - ⟪∇ H (∇ (g s) y), ∇ (u s) y⟫ := by
      rw [hchain.deriv, hvec, map_add,
        ← deriv_eq_fderiv_apply_one_zero hu_diff, hspatial,
        charField_def, inner_neg_right, real_inner_comm]
      have hu_dt : deriv (fun r ↦ u r y) s = H (∇ (f s) y) - H (∇ (g s) y) := by
        have hf_slice : DifferentiableAt ℝ (fun r ↦ f r y) s := by
          simpa [Function.comp_def] using hf_diff.comp s
            ((differentiableAt_id (𝕜 := ℝ) (x := s)).prodMk
              (differentiableAt_const (𝕜 := ℝ) (x := s) y))
        have hg_slice : DifferentiableAt ℝ (fun r ↦ g r y) s := by
          simpa [Function.comp_def] using hg_diff_s.comp s
            ((differentiableAt_id (𝕜 := ℝ) (x := s)).prodMk
              (differentiableAt_const (𝕜 := ℝ) (x := s) y))
        have heq_sub : deriv (fun r ↦ u r y) s =
            deriv (fun r ↦ f r y) s - deriv (fun r ↦ g r y) s :=
          deriv_sub hf_slice hg_slice
        linarith
      rw [hu_dt]
      ring
    have hgrad_sum : ∇ (f s) y = ∇ (g s) y + ∇ (u s) y := by
      have hfu : f s = g s + u s := by
        ext z
        simp [u]
      rw [hfu]
      exact TauCeti.gradient_add (differentiableAt_slice_of_uncurry hg_diff_s)
        (differentiableAt_slice_of_uncurry hu_diff)
    have hp_le : ‖∇ (g s) y‖ ≤ R :=
      (norm_gradient_le_of_lipschitzOnWith hKg hs_IccT y).trans (le_add_of_nonneg_left Kf.2)
    have hq_le : ‖∇ (u s) y‖ ≤ R := by
      simpa [R] using norm_gradient_le_of_lipschitzOnWith hu_lip hs_IccT y
    rw [hderiv_γ, hgrad_sum]
    exact hH_taylor (∇ (g s) y) (∇ (u s) y) hp_le hq_le
  have hae_oc : ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 t)),
      |deriv γ s| ≤ c * ‖∇ (u s) (charFlow H g s x)‖ ^ 2 := by
    rwa [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hrhs_int : IntervalIntegrable
      (fun s ↦ c * ‖∇ (u s) (charFlow H g s x)‖ ^ 2) volume 0 t :=
    (intervalIntegrable_norm_grad_sq_of_ae_diff hT hH ⟨Kg, hKg⟩ hg_diff hg_grad_lip hu_lip ht x
      hae_u_diff).const_mul c
  have hint_mono : ∫ s in (0 : ℝ)..t, |deriv γ s| ≤
      ∫ s in (0 : ℝ)..t, c * ‖∇ (u s) (charFlow H g s x)‖ ^ 2 := by
    refine intervalIntegral.integral_mono_ae_restrict ht.1
      hγ_ac.intervalIntegrable_deriv.abs hrhs_int ?_
    rw [Filter.EventuallyLE, ← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact hae_oc
  rw [intervalIntegral.integral_const_mul] at hint_mono
  exact habs.trans hint_mono

/-! ### Main weak-strong uniqueness theorem (Theorem 1.1) and semi-convex variant -/

/-- **Weak-strong uniqueness principle for Hamilton–Jacobi equations (Theorem 1.1,
`\label{t.mainresult}`).** Let `H : ℝ^D → ℝ` be `C^2`, `T > 0`, and `g` be a Cauchy viscosity
solution of $\partial_t g - H(\nabla g) = 0$ with initial condition `g(0, ·) = ψ` such that `g` is
differentiable on `(0, T) × ℝ^D` and `x ↦ ∇ g(t, x)` is uniformly `L`-Lipschitz for `t ∈ [0, T)`.
Then every semi-concave weak solution `f` on `[0, T] × ℝ^D` coincides identically with `g` on
`[0, T] × ℝ^D`. -/
theorem weak_strong_uniqueness {D : ℕ}
    {H : EuclideanSpace ℝ (Fin D) → ℝ} {ψ : EuclideanSpace ℝ (Fin D) → ℝ}
    {T : ℝ} {g f : ℝ → EuclideanSpace ℝ (Fin D) → ℝ}
    (hT : 0 < T) (hH : ContDiff ℝ 2 H)
    (hg_visc : IsHJCauchyViscositySol H ψ T g)
    (hg_diff : ∀ t ∈ Set.Ioo 0 T, ∀ x, DifferentiableAt ℝ (Function.uncurry g) (t, x))
    (hg_grad_lip : ∃ L : ℝ, 0 ≤ L ∧
      ∀ t ∈ Set.Ico 0 T, ∀ x y, ‖∇ (g t) x - ∇ (g t) y‖ ≤ L * ‖x - y‖)
    (hf : IsSemiConcaveWeakSolOn H ψ T f) :
    ∀ t ∈ Set.Icc 0 T, ∀ x, f t x = g t x := by
  have hg_weak := isSemiConcaveWeakSolOn_of_isHJCauchyViscositySol hT hg_visc hg_diff hg_grad_lip
  obtain ⟨c_diff, hc_diff, hae_char⟩ :=
    norm_sub_charFlow_le_integral hT hH hg_visc hg_diff hg_grad_lip hf
  rw [isHJCauchyViscositySol_iff] at hg_visc
  rcases hg_visc with ⟨⟨Kg, hKg⟩, hg_init, _⟩
  rw [isSemiConcaveWeakSolOn_iff] at hg_weak hf
  rcases hg_weak with ⟨_, _, _, ⟨cg, hcg, hg_sc⟩⟩
  rcases hf with ⟨⟨Kf, hKf⟩, hf_init, _, ⟨cf, hcf, hf_sc⟩⟩
  let u : ℝ → EuclideanSpace ℝ (Fin D) → ℝ := fun t x ↦ f t x - g t x
  have hu_lip : LipschitzOnWith (Kf + Kg) (Function.uncurry u) (Set.Icc 0 T ×ˢ Set.univ) :=
    hKf.sub hKg
  have hu_init : ∀ x, u 0 x = 0 := fun x ↦ by simp [u, hf_init x, hg_init x]
  have hu_cont_slice : ∀ t ∈ Set.Icc 0 T, Continuous (u t) := fun t ht ↦ by
    have hline : LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin D) ↦ (t, x)) :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by simp [Prod.dist_eq]
    exact continuousOn_univ.1
      ((hu_lip.comp hline.lipschitzOnWith fun _ _ ↦ ⟨ht, trivial⟩).continuousOn)
  have hu_bound : ∀ t ∈ Set.Icc 0 T, ∀ x, |u t x| ≤ ((Kf + Kg : ℝ≥0) : ℝ) * t := fun t ht x ↦ by
    have hdist := hu_lip.dist_le_mul (t, x) ⟨ht, trivial⟩ (0, x) ⟨left_mem_Icc.2 hT.le, trivial⟩
    rw [Real.dist_eq, Function.uncurry_apply_pair, Function.uncurry_apply_pair,
      hu_init x, sub_zero, Prod.dist_eq, dist_self, Real.dist_eq, sub_zero,
      abs_of_nonneg ht.1, max_eq_left ht.1] at hdist
    exact hdist
  have hu_memLp : ∀ t ∈ Set.Icc 0 T,
      MeasureTheory.MemLp (u t) ⊤ MeasureTheory.volume ∧
        (∀ x, |u t x| ≤ (MeasureTheory.eLpNorm (u t) ⊤ MeasureTheory.volume).toReal) ∧
        (MeasureTheory.eLpNorm (u t) ⊤ MeasureTheory.volume).toReal ≤
          ((Kf + Kg : ℝ≥0) : ℝ) * t := fun t ht ↦ by
    have hcont := hu_cont_slice t ht
    have hbdd : Bornology.IsBounded (Set.range (u t)) :=
      isBounded_iff_forall_norm_le.2 ⟨((Kf + Kg : ℝ≥0) : ℝ) * t, by
        rintro _ ⟨x, rfl⟩
        simpa [Real.norm_eq_abs] using hu_bound t ht x⟩
    obtain ⟨hmem, habs⟩ := memLp_top_of_continuous_of_isBounded hcont hbdd
    refine ⟨hmem, habs, ENNReal.toReal_le_of_le_ofReal (mul_nonneg (Kf + Kg).2 ht.1) ?_⟩
    rw [MeasureTheory.eLpNorm_exponent_top hcont.aestronglyMeasurable]
    refine MeasureTheory.eLpNormEssSup_le_of_ae_bound (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    exact hu_bound t ht x
  have ⟨L, hL, hL_lip⟩ := hg_grad_lip
  set cu : ℝ := cf + L + 1
  have hcu : 0 < cu := by positivity
  have hquad_conv : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin D) ↦ ‖x‖ ^ 2) :=
    (convexOn_norm convex_univ).pow (fun _ _ ↦ norm_nonneg _) 2
  have hu_sc : ∀ t ∈ Set.Ico 0 T, TauCeti.IsSemiConcaveOn cu Set.univ (u t) := fun t ht ↦ by
    rw [TauCeti.isSemiConcaveOn_iff_convexOn isOpen_univ convex_univ]
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · have hconv := hquad_conv.smul (by positivity : 0 ≤ cu / 2)
      refine hconv.congr fun x _ ↦ ?_
      dsimp only [Pi.smul_apply, smul_eq_mul, u]
      rw [hf_init x, hg_init x]
      ring
    · have hdiff_gt : Differentiable ℝ (g t) :=
        fun x ↦ differentiableAt_slice_of_uncurry (hg_diff t ⟨ht_pos, ht.2⟩ x)
      have hlip_gt : LipschitzWith ⟨L, hL⟩ (∇ (g t)) :=
        LipschitzWith.of_dist_le_mul fun x y ↦ hL_lip t ht x y
      have hg_sx : ConvexOn ℝ Set.univ (fun x ↦ g t x + L / 2 * ‖x‖ ^ 2) :=
        (TauCeti.isSemiConvexOn_iff_convexOn isOpen_univ convex_univ).1
          (isSemiConcaveOn_and_isSemiConvexOn_of_lipschitzWith_gradient hdiff_gt hlip_gt).2
      have hconv := ((hf_sc t ht).add hg_sx).add (hquad_conv.smul (by positivity : 0 ≤ (1 / 2 : ℝ)))
      refine hconv.congr fun x _ ↦ ?_
      dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, u, cu]
      ring
  set φ : ℝ → ℝ := fun t ↦ (MeasureTheory.eLpNorm (u t) ⊤ MeasureTheory.volume).toReal
  have hφ_cont : ContinuousOn φ (Set.Icc 0 T) := by
    have hφ_lip : LipschitzOnWith (Kf + Kg) φ (Set.Icc 0 T) := by
      refine LipschitzOnWith.of_dist_le_mul fun t₁ ht₁ t₂ ht₂ ↦ ?_
      have hm1 := (hu_memLp t₁ ht₁).1
      have hm2 := (hu_memLp t₂ ht₂).1
      have hdiff_bound : ∀ x, |u t₁ x - u t₂ x| ≤ ((Kf + Kg : ℝ≥0) : ℝ) * |t₁ - t₂| := fun x ↦ by
        have hd := hu_lip.dist_le_mul (t₁, x) ⟨ht₁, trivial⟩ (t₂, x) ⟨ht₂, trivial⟩
        simpa [Real.dist_eq, Prod.dist_eq] using hd
      have hdiff_norm : (MeasureTheory.eLpNorm (u t₁ - u t₂) ⊤ MeasureTheory.volume).toReal ≤
          ((Kf + Kg : ℝ≥0) : ℝ) * |t₁ - t₂| := by
        have hmem_sub := hm1.sub hm2
        refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
        rw [MeasureTheory.eLpNorm_exponent_top hmem_sub.aestronglyMeasurable]
        refine MeasureTheory.eLpNormEssSup_le_of_ae_bound (.of_forall fun x ↦ ?_)
        simpa [Real.norm_eq_abs] using hdiff_bound x
      have htri1 : φ t₁ ≤ φ t₂ +
          (MeasureTheory.eLpNorm (u t₁ - u t₂) ⊤ MeasureTheory.volume).toReal := by
        have h1 : MeasureTheory.eLpNorm (u t₂ + (u t₁ - u t₂)) ⊤ MeasureTheory.volume ≤
            MeasureTheory.eLpNorm (u t₂) ⊤ MeasureTheory.volume +
              MeasureTheory.eLpNorm (u t₁ - u t₂) ⊤ MeasureTheory.volume :=
          MeasureTheory.eLpNorm_add_le le_top
        rw [add_sub_cancel] at h1
        have hne : MeasureTheory.eLpNorm (u t₂) ⊤ MeasureTheory.volume +
            MeasureTheory.eLpNorm (u t₁ - u t₂) ⊤ MeasureTheory.volume ≠ ⊤ :=
          ENNReal.add_ne_top.2 ⟨hm2.eLpNorm_lt_top.ne, (hm1.sub hm2).eLpNorm_lt_top.ne⟩
        exact (ENNReal.toReal_mono hne h1).trans_eq
          (ENNReal.toReal_add hm2.eLpNorm_lt_top.ne (hm1.sub hm2).eLpNorm_lt_top.ne)
      have htri2 : φ t₂ ≤ φ t₁ +
          (MeasureTheory.eLpNorm (u t₁ - u t₂) ⊤ MeasureTheory.volume).toReal := by
        have h1 : MeasureTheory.eLpNorm (u t₁ + (u t₂ - u t₁)) ⊤ MeasureTheory.volume ≤
            MeasureTheory.eLpNorm (u t₁) ⊤ MeasureTheory.volume +
              MeasureTheory.eLpNorm (u t₂ - u t₁) ⊤ MeasureTheory.volume :=
          MeasureTheory.eLpNorm_add_le le_top
        rw [add_sub_cancel, eLpNorm_sub_comm] at h1
        have hne : MeasureTheory.eLpNorm (u t₁) ⊤ MeasureTheory.volume +
            MeasureTheory.eLpNorm (u t₁ - u t₂) ⊤ MeasureTheory.volume ≠ ⊤ :=
          ENNReal.add_ne_top.2 ⟨hm1.eLpNorm_lt_top.ne, (hm1.sub hm2).eLpNorm_lt_top.ne⟩
        exact (ENNReal.toReal_mono hne h1).trans_eq
          (ENNReal.toReal_add hm1.eLpNorm_lt_top.ne (hm1.sub hm2).eLpNorm_lt_top.ne)
      rw [Real.dist_eq, Real.dist_eq, abs_sub_le_iff]
      exact ⟨by linarith, by linarith⟩
    exact hφ_lip.continuousOn
  set K_gron : ℝ := 4 * c_diff * cu
  have hK_gron : 0 ≤ K_gron := by positivity
  have hgrad_le_φ : ∀ s ∈ Set.Ico 0 T, ∀ z, ‖∇ (u s) z‖ ^ 2 ≤ 4 * cu * φ s := fun s hs z ↦ by
    by_cases hdz : DifferentiableAt ℝ (u s) z
    · have hbdd_s : Bornology.IsBounded (Set.range (u s)) :=
        isBounded_iff_forall_norm_le.2 ⟨((Kf + Kg : ℝ≥0) : ℝ) * s, by
          rintro _ ⟨w, rfl⟩
          simpa [Real.norm_eq_abs] using hu_bound s (Ico_subset_Icc_self hs) w⟩
      exact norm_gradient_sq_le_four_mul_eLpNorm_top hcu (Or.inl (hu_sc s hs)) hbdd_s hdz
    · rw [gradient_eq_zero_of_not_differentiableAt hdz, norm_zero]
      have hφ_nonneg : 0 ≤ φ s := ENNReal.toReal_nonneg
      have : 0 ≤ 4 * cu * φ s := mul_nonneg (by positivity) hφ_nonneg
      simpa using this
  let Bad_u : Set (ℝ × EuclideanSpace ℝ (Fin D)) :=
    {p ∈ Set.Ioo 0 T ×ˢ Set.univ | ¬ DifferentiableAt ℝ (Function.uncurry u) p}
  have hBad_u_sub : Bad_u ⊆ Set.Ico 0 T ×ˢ Set.univ := fun p hp ↦
    ⟨Ioo_subset_Ico_self hp.1.1, mem_univ _⟩
  have hBad_u_null : volume Bad_u = 0 := by
    have hu_open : LipschitzOnWith (Kf + Kg) (Function.uncurry u) (Set.Ioo 0 T ×ˢ Set.univ) :=
      hu_lip.mono (prod_mono_left Ioo_subset_Icc_self)
    have hu_loc : LocallyLipschitzOn (Set.Ioo 0 T ×ˢ Set.univ) (Function.uncurry u) :=
      fun p hp ↦ ⟨Kf + Kg, Set.Ioo 0 T ×ˢ Set.univ,
        mem_nhdsWithin_of_mem_nhds ((isOpen_Ioo.prod isOpen_univ).mem_nhds hp), hu_open⟩
    have hae_u :=
      hu_loc.ae_differentiableAt_of_mem (μ := volume.prod volume) (isOpen_Ioo.prod isOpen_univ)
    rw [← Measure.volume_eq_prod, ae_iff] at hae_u
    convert hae_u using 2
    ext p
    simp [Bad_u, and_assoc]
  let B_u_pull : Set (ℝ × EuclideanSpace ℝ (Fin D)) :=
    {p ∈ Set.Ioo 0 T ×ˢ Set.univ | spaceTimeChar H g p ∈ Bad_u}
  have hB_u_sub : B_u_pull ⊆ spaceTimeCharInv H g '' Bad_u := by
    rintro ⟨s, y⟩ ⟨hsy, hbad⟩
    have hs : s ∈ Set.Ico 0 T := Ioo_subset_Ico_self hsy.1
    refine ⟨spaceTimeChar H g (s, y), hbad, ?_⟩
    rw [spaceTimeChar_apply, spaceTimeCharInv_apply,
      charFlowInv_charFlow hT hH ⟨Kg, hKg⟩ hg_diff hg_grad_lip hs y]
  have hB_u_null : volume B_u_pull = 0 :=
    measure_mono_null hB_u_sub
      (spaceTimeCharInv_image_ae_null hT hH ⟨Kg, hKg⟩ hg_diff hg_grad_lip hBad_u_sub hBad_u_null)
  let M_u_pull : Set (ℝ × EuclideanSpace ℝ (Fin D)) := toMeasurable volume B_u_pull
  have hM_u_meas : MeasurableSet M_u_pull := measurableSet_toMeasurable volume B_u_pull
  have hM_u_null : (volume.prod volume) (Prod.swap ⁻¹' M_u_pull) = 0 := by
    rw [← Measure.map_apply measurable_swap hM_u_meas,
      Measure.prod_swap, ← Measure.volume_eq_prod, measure_toMeasurable]
    exact hB_u_null
  rw [Measure.measure_prod_null (measurable_swap hM_u_meas)] at hM_u_null
  let N₁ : Set (EuclideanSpace ℝ (Fin D)) :=
    {x | ¬ ∀ᵐ s ∂volume, (s, x) ∉ M_u_pull}
  have hN₁_null : volume N₁ = 0 := by
    rw [Filter.EventuallyEq, ae_iff] at hM_u_null
    convert hM_u_null using 2
    ext x
    simp [N₁, measure_eq_zero_iff_ae_notMem]
  let N₀ : Set (EuclideanSpace ℝ (Fin D)) :=
    {x | ¬ ∀ t ∈ Set.Ico 0 T,
      |u t (charFlow H g t x)| ≤
        c_diff * ∫ s in (0 : ℝ)..t, ‖∇ (u s) (charFlow H g s x)‖ ^ 2} ∪ N₁
  have hN₀_null : volume N₀ = 0 :=
    measure_union_null (ae_iff.1 hae_char) hN₁_null
  have hgron_ico : ∀ t ∈ Set.Ico 0 T, φ t ≤ K_gron * ∫ s in (0 : ℝ)..t, φ s := by
    intro t ht
    have himg_null : volume (charFlow H g t '' N₀) = 0 :=
      charFlow_image_ae_null hT hH ⟨Kg, hKg⟩ hg_diff hg_grad_lip ht hN₀_null
    have hae_y : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin D))),
        |u t y| ≤ K_gron * ∫ s in (0 : ℝ)..t, φ s := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 himg_null] with y hy
      set x : EuclideanSpace ℝ (Fin D) := charFlowInv H g t y
      have hx_not_N₀ : x ∉ N₀ := fun hxN ↦
        hy ⟨x, hxN, charFlow_charFlowInv hT hH ⟨Kg, hKg⟩ hg_diff hg_grad_lip ht y⟩
      have hx_ineq :=
        Classical.not_not.1 (fun hnot ↦ hx_not_N₀ (Or.inl hnot)) t ht
      have hx_diff_s : ∀ᵐ s ∂volume, s ∈ Set.Ioo 0 T →
          DifferentiableAt ℝ (Function.uncurry u) (s, charFlow H g s x) := by
        have hx_m : ∀ᵐ s ∂volume, (s, x) ∉ M_u_pull :=
          Classical.not_not.1 (fun hnot ↦ hx_not_N₀ (Or.inr hnot))
        rw [ae_iff]
        refine measure_mono_null (fun s hs ↦ ?_) hx_m
        simp only [Set.mem_ofPred_eq, not_imp] at hs
        have hmem_B : (s, x) ∈ B_u_pull := by
          refine ⟨⟨hs.1, mem_univ x⟩, ?_⟩
          rw [spaceTimeChar_apply]
          exact ⟨⟨hs.1, mem_univ _⟩, hs.2⟩
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not]
        exact subset_toMeasurable volume B_u_pull hmem_B
      rw [charFlow_charFlowInv hT hH ⟨Kg, hKg⟩ hg_diff hg_grad_lip ht y] at hx_ineq
      have hint_u : IntervalIntegrable
          (fun s ↦ ‖∇ (u s) (charFlow H g s x)‖ ^ 2) volume 0 t :=
        intervalIntegrable_norm_grad_sq_of_ae_diff hT hH ⟨Kg, hKg⟩ hg_diff hg_grad_lip hu_lip ht x
          hx_diff_s
      have hint_φ : IntervalIntegrable (fun s ↦ 4 * cu * φ s) volume 0 t :=
        ((hφ_cont.mono (Set.Icc_subset_Icc_right ht.2.le)).const_mul
          (4 * cu)).intervalIntegrable_of_Icc ht.1
      have hint_mono : ∫ s in (0 : ℝ)..t, ‖∇ (u s) (charFlow H g s x)‖ ^ 2 ≤
          ∫ s in (0 : ℝ)..t, 4 * cu * φ s := by
        refine intervalIntegral.integral_mono_ae_restrict ht.1 hint_u hint_φ ?_
        rw [Filter.EventuallyLE, ← Measure.restrict_congr_set Ioo_ae_eq_Icc,
          ae_restrict_iff' measurableSet_Ioo]
        exact Eventually.of_forall fun s hs ↦
          hgrad_le_φ s ⟨hs.1.le, hs.2.trans ht.2⟩ (charFlow H g s x)
      rw [intervalIntegral.integral_const_mul] at hint_mono
      calc |u t y| ≤ c_diff * ∫ s in (0 : ℝ)..t, ‖∇ (u s) (charFlow H g s x)‖ ^ 2 := hx_ineq
        _ ≤ c_diff * (4 * cu * ∫ s in (0 : ℝ)..t, φ s) :=
            mul_le_mul_of_nonneg_left hint_mono hc_diff.le
        _ = K_gron * ∫ s in (0 : ℝ)..t, φ s := by
            simp only [K_gron]
            ring
    have hint_nonneg : 0 ≤ K_gron * ∫ s in (0 : ℝ)..t, φ s :=
      mul_nonneg hK_gron (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ ENNReal.toReal_nonneg)
    refine ENNReal.toReal_le_of_le_ofReal hint_nonneg ?_
    rw [MeasureTheory.eLpNorm_exponent_top
      (hu_cont_slice t (Ico_subset_Icc_self ht)).aestronglyMeasurable]
    exact MeasureTheory.eLpNormEssSup_le_of_ae_bound (hae_y.mono fun y hy ↦ by
      rwa [Real.norm_eq_abs])
  have hgron_hyp : ∀ t ∈ Set.Icc 0 T, φ t ≤ 0 + K_gron * ∫ s in (0 : ℝ)..t, φ s := by
    intro t ht
    rw [zero_add]
    rcases eq_or_lt_of_le ht.2 with ht_eq | ht_lt
    · rw [ht_eq]
      let τ : ℕ → ℝ := fun n ↦ T - T / ((n : ℝ) + 2)
      have hτ_mem : ∀ n : ℕ, τ n ∈ Set.Ico 0 T := fun n ↦ by
        have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hdiv_pos : 0 < T / ((n : ℝ) + 2) := div_pos hT (by positivity)
        have hdiv_le : T / ((n : ℝ) + 2) ≤ T := div_le_self hT.le (by linarith)
        exact ⟨sub_nonneg.2 hdiv_le, sub_lt_self T hdiv_pos⟩
      have hτ_lim : Tendsto τ atTop (𝓝 T) := by
        have hinv : Tendsto (fun n : ℕ ↦ T / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [τ] using tendsto_const_nhds.sub hinv
      have hτ_within : Tendsto τ atTop (𝓝[Set.Icc 0 T] T) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within τ hτ_lim
          (.of_forall fun n ↦ Ico_subset_Icc_self (hτ_mem n))
      have hrhs_cont : ContinuousOn (fun s ↦ K_gron * ∫ r in (0 : ℝ)..s, φ r) (Set.Icc 0 T) := by
        have hφ_uIcc : ContinuousOn φ (Set.uIcc 0 T) := by
          rwa [uIcc_of_le hT.le]
        have hprim := intervalIntegral.continuousOn_primitive_interval'
          (μ := volume) hφ_uIcc.intervalIntegrable (left_mem_uIcc (a := (0 : ℝ)) (b := T))
        rw [uIcc_of_le hT.le] at hprim
        exact continuousOn_const.mul hprim
      exact le_of_tendsto_of_tendsto'
        ((hφ_cont T (right_mem_Icc.2 hT.le)).tendsto.comp hτ_within)
        ((hrhs_cont T (right_mem_Icc.2 hT.le)).tendsto.comp hτ_within)
        fun n ↦ hgron_ico (τ n) (hτ_mem n)
    · exact hgron_ico t ⟨ht.1, ht_lt⟩
  have hgron := TauCeti.le_mul_exp_of_le_add_mul_integral hφ_cont hK_gron hgron_hyp
  intro t ht x
  have hφ0 : φ t ≤ 0 := by simpa using hgron t ht
  have hu0 : u t x = 0 := abs_nonpos_iff.1 (((hu_memLp t ht).2.1 x).trans hφ0)
  exact sub_eq_zero.1 hu0

/-- **Existence and uniqueness of semi-concave weak solutions (Theorem 1.1,
`\label{t.mainresult}`).** Under the regularity hypotheses of `weak_strong_uniqueness`, the
regular Cauchy viscosity solution `g` is itself a semi-concave weak solution on `[0, T] × ℝ^D` and
is the unique such solution. -/
theorem weak_strong_uniqueness_exists_unique {D : ℕ}
    {H : EuclideanSpace ℝ (Fin D) → ℝ} {ψ : EuclideanSpace ℝ (Fin D) → ℝ}
    {T : ℝ} {g : ℝ → EuclideanSpace ℝ (Fin D) → ℝ}
    (hT : 0 < T) (hH : ContDiff ℝ 2 H)
    (hg_visc : IsHJCauchyViscositySol H ψ T g)
    (hg_diff : ∀ t ∈ Set.Ioo 0 T, ∀ x, DifferentiableAt ℝ (Function.uncurry g) (t, x))
    (hg_grad_lip : ∃ L : ℝ, 0 ≤ L ∧
      ∀ t ∈ Set.Ico 0 T, ∀ x y, ‖∇ (g t) x - ∇ (g t) y‖ ≤ L * ‖x - y‖) :
    IsSemiConcaveWeakSolOn H ψ T g ∧
      ∀ f : ℝ → EuclideanSpace ℝ (Fin D) → ℝ,
        IsSemiConcaveWeakSolOn H ψ T f → ∀ t ∈ Set.Icc 0 T, ∀ x, f t x = g t x :=
  ⟨isSemiConcaveWeakSolOn_of_isHJCauchyViscositySol hT hg_visc hg_diff hg_grad_lip,
    fun _ hf ↦ weak_strong_uniqueness hT hH hg_visc hg_diff hg_grad_lip hf⟩

/-- **Weak-strong uniqueness for semi-convex weak solutions (Section 1 remark).** Under the same
regularity hypotheses on the Cauchy viscosity solution `g`, every semi-convex weak solution `f` on
`[0, T] × ℝ^D` also coincides identically with `g` on `[0, T] × ℝ^D`. -/
theorem weak_strong_uniqueness_semiconvex {D : ℕ}
    {H : EuclideanSpace ℝ (Fin D) → ℝ} {ψ : EuclideanSpace ℝ (Fin D) → ℝ}
    {T : ℝ} {g f : ℝ → EuclideanSpace ℝ (Fin D) → ℝ}
    (hT : 0 < T) (hH : ContDiff ℝ 2 H)
    (hg_visc : IsHJCauchyViscositySol H ψ T g)
    (hg_diff : ∀ t ∈ Set.Ioo 0 T, ∀ x, DifferentiableAt ℝ (Function.uncurry g) (t, x))
    (hg_grad_lip : ∃ L : ℝ, 0 ≤ L ∧
      ∀ t ∈ Set.Ico 0 T, ∀ x y, ‖∇ (g t) x - ∇ (g t) y‖ ≤ L * ‖x - y‖)
    (hf : IsSemiConvexWeakSolOn H ψ T f) :
    ∀ t ∈ Set.Icc 0 T, ∀ x, f t x = g t x := by
  let H_neg : EuclideanSpace ℝ (Fin D) → ℝ := fun p ↦ -H (-p)
  let ψ_neg : EuclideanSpace ℝ (Fin D) → ℝ := fun x ↦ -ψ x
  let g_neg : ℝ → EuclideanSpace ℝ (Fin D) → ℝ := fun t x ↦ -g t x
  let f_neg : ℝ → EuclideanSpace ℝ (Fin D) → ℝ := fun t x ↦ -f t x
  have hH_neg : ContDiff ℝ 2 H_neg := (hH.comp contDiff_neg).neg
  have hg_neg_visc : IsHJCauchyViscositySol H_neg ψ_neg T g_neg := by
    rw [isHJCauchyViscositySol_iff] at hg_visc ⊢
    rcases hg_visc with ⟨⟨Kg, hKg⟩, hg_init, hvisc⟩
    refine ⟨⟨Kg, hKg.neg⟩, fun x ↦ by simp [g_neg, ψ_neg, hg_init x], ?_⟩
    simpa [H_neg, g_neg] using hvisc.neg
  have hg_neg_diff : ∀ t ∈ Set.Ioo 0 T, ∀ x,
      DifferentiableAt ℝ (Function.uncurry g_neg) (t, x) := fun t ht x ↦
    (hg_diff t ht x).neg
  have hg_neg_grad_lip : ∃ L : ℝ, 0 ≤ L ∧
      ∀ t ∈ Set.Ico 0 T, ∀ x y, ‖∇ (g_neg t) x - ∇ (g_neg t) y‖ ≤ L * ‖x - y‖ := by
    obtain ⟨L, hL, hLgrad⟩ := hg_grad_lip
    refine ⟨L, hL, fun t ht x y ↦ ?_⟩
    have hgrad_t : ∇ (g_neg t) = -∇ (g t) := funext fun z ↦ TauCeti.gradient_neg
    rw [hgrad_t, Pi.neg_apply, Pi.neg_apply, neg_sub_neg, norm_sub_rev]
    exact hLgrad t ht x y
  have hf_neg_sc : IsSemiConcaveWeakSolOn H_neg ψ_neg T f_neg := by
    rw [isSemiConvexWeakSolOn_iff] at hf
    rw [isSemiConcaveWeakSolOn_iff]
    rcases hf with ⟨⟨Kf, hKf⟩, hf_init, hf_ae, ⟨c, hc, hf_sx⟩⟩
    refine ⟨⟨Kf, hKf.neg⟩, fun x ↦ by simp [f_neg, ψ_neg, hf_init x], ?_, ?_⟩
    · rw [ae_restrict_iff' (measurableSet_Ioo.prod MeasurableSet.univ)] at hf_ae ⊢
      filter_upwards [hf_ae] with p hp hp_mem
      obtain ⟨hp_diff, hp_pde⟩ := hp hp_mem
      refine ⟨hp_diff.neg, ?_⟩
      have hd_neg : deriv (fun s ↦ f_neg s p.2) p.1 = -deriv (fun s ↦ f s p.2) p.1 := deriv.neg
      have hg_neg : ∇ (f_neg p.1) p.2 = -∇ (f p.1) p.2 := TauCeti.gradient_neg
      rw [hd_neg, hg_neg]
      simp only [H_neg, neg_neg]
      linarith
    · refine ⟨c, hc, fun t ht ↦ (hf_sx t ht).congr fun x _ ↦ ?_⟩
      simp only [f_neg, sub_eq_add_neg, neg_neg]
  have heq_neg := weak_strong_uniqueness hT hH_neg hg_neg_visc hg_neg_diff hg_neg_grad_lip hf_neg_sc
  intro t ht x
  exact neg_injective (heq_neg t ht x)

/-! ### Intended-domain non-vacuity witness -/

/-- **Joint non-vacuity witness in every positive dimension `D + 1`.** For `T = 1`, quadratic
Hamiltonian `H(p) = (1 / 2) * ‖p‖ ^ 2`, linear initial condition `ψ(x) = ⟪e₀, x⟫`, and traveling
wave `g(t, x) = ⟪e₀, x⟫ + (1 / 2) * t` (with `e₀ = EuclideanSpace.single 0 1`), all hypotheses of
`weak_strong_uniqueness_exists_unique` hold with `g 1 0 ≠ g 0 0`. -/
theorem exists_nontrivial_weak_strong_uniqueness_instance (D : ℕ) :
    let e₀ : EuclideanSpace ℝ (Fin (D + 1)) := EuclideanSpace.single 0 1
    let H : EuclideanSpace ℝ (Fin (D + 1)) → ℝ := fun p ↦ (1 / 2 : ℝ) * ‖p‖ ^ 2
    let ψ : EuclideanSpace ℝ (Fin (D + 1)) → ℝ := fun x ↦ ⟪e₀, x⟫
    let g : ℝ → EuclideanSpace ℝ (Fin (D + 1)) → ℝ := fun t x ↦ ⟪e₀, x⟫ + (1 / 2 : ℝ) * t
    ContDiff ℝ 2 H ∧
      IsHJCauchyViscositySol H ψ 1 g ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ x, DifferentiableAt ℝ (Function.uncurry g) (t, x)) ∧
      (∃ L : ℝ, 0 ≤ L ∧
        ∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ x y, ‖∇ (g t) x - ∇ (g t) y‖ ≤ L * ‖x - y‖) ∧
      g 1 0 ≠ g 0 0 := by
  dsimp only
  set e₀ : EuclideanSpace ℝ (Fin (D + 1)) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let H : EuclideanSpace ℝ (Fin (D + 1)) → ℝ := fun p ↦ (1 / 2 : ℝ) * ‖p‖ ^ 2
  let ψ : EuclideanSpace ℝ (Fin (D + 1)) → ℝ := fun x ↦ ⟪e₀, x⟫
  let g : ℝ → EuclideanSpace ℝ (Fin (D + 1)) → ℝ := fun t x ↦ ⟪e₀, x⟫ + (1 / 2 : ℝ) * t
  have hH_c2 : ContDiff ℝ 2 H := contDiff_const.mul (contDiff_norm_sq ℝ)
  have hg_cd : ContDiff ℝ 2 (Function.uncurry g) :=
    ((innerSL ℝ e₀).contDiff.comp contDiff_snd).add (contDiff_const.mul contDiff_fst)
  have hgrad_gt : ∀ t x, ∇ (g t) x = e₀ := fun t x ↦ by
    have h1 : HasGradientAt (g t) e₀ x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      refine ((innerSL ℝ e₀).hasFDerivAt.add_const ((1 / 2 : ℝ) * t)).congr_fderiv ?_
      ext v
      simp
    exact h1.gradient
  refine ⟨hH_c2, ?_, ?_, ?_, ?_⟩
  · rw [isHJCauchyViscositySol_iff]
    refine ⟨⟨2, ?_⟩, fun x ↦ by simp, ?_⟩
    · refine LipschitzOnWith.of_dist_le_mul fun q₁ _ q₂ _ ↦ ?_
      rw [Real.dist_eq, NNReal.coe_ofNat]
      have h1 : |⟪e₀, q₁.2⟫ - ⟪e₀, q₂.2⟫| ≤ dist q₁ q₂ := by
        rw [← inner_sub_right]
        calc |⟪e₀, q₁.2 - q₂.2⟫| ≤ ‖e₀‖ * ‖q₁.2 - q₂.2‖ := abs_real_inner_le_norm _ _
          _ = ‖q₁.2 - q₂.2‖ := by rw [he₀_norm, one_mul]
          _ ≤ dist q₁ q₂ := norm_snd_le (q₁ - q₂)
      have h2 : |(1 / 2 : ℝ) * q₁.1 - (1 / 2 : ℝ) * q₂.1| ≤ dist q₁ q₂ := by
        rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have ht : |q₁.1 - q₂.1| ≤ dist q₁ q₂ := by
          rw [dist_eq_norm]
          simpa [Real.norm_eq_abs] using norm_fst_le (q₁ - q₂)
        nlinarith [abs_nonneg (q₁.1 - q₂.1)]
      calc |(⟪e₀, q₁.2⟫ + (1 / 2 : ℝ) * q₁.1) - (⟪e₀, q₂.2⟫ + (1 / 2 : ℝ) * q₂.1)|
        _ = |(⟪e₀, q₁.2⟫ - ⟪e₀, q₂.2⟫) + ((1 / 2 : ℝ) * q₁.1 - (1 / 2 : ℝ) * q₂.1)| := by ring_nf
        _ ≤ |⟪e₀, q₁.2⟫ - ⟪e₀, q₂.2⟫| + |(1 / 2 : ℝ) * q₁.1 - (1 / 2 : ℝ) * q₂.1| := abs_add_le _ _
        _ ≤ dist q₁ q₂ + dist q₁ q₂ := add_le_add h1 h2
        _ = 2 * dist q₁ q₂ := by ring
    · rw [TauCeti.PDE.isEvolutiveHJSolutionOn_iff_classical
        (isOpen_Ioi.prod isOpen_univ) (hg_cd.of_le (by decide)).contDiffOn]
      intro t₀ _ x₀ _
      have hd : deriv (fun s ↦ g s x₀) t₀ = 1 / 2 := by
        have h1 : HasDerivAt (fun s : ℝ ↦ ⟪e₀, x₀⟫ + (1 / 2 : ℝ) * s) (1 / 2) t₀ := by
          simpa using ((hasDerivAt_id t₀).const_mul (1 / 2 : ℝ)).const_add ⟪e₀, x₀⟫
        exact h1.deriv
      rw [hd, hgrad_gt t₀ x₀]
      simp [he₀_norm]
  · intro t _ x
    exact hg_cd.differentiable two_ne_zero (t, x)
  · refine ⟨0, le_rfl, fun t _ x y ↦ ?_⟩
    rw [hgrad_gt t x, hgrad_gt t y, sub_self, norm_zero, zero_mul]
  · simp

end Papers.arxiv_2410_00628
