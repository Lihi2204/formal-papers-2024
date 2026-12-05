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

public import Papers.arxiv_2410_00628.HamiltonJacobi

import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Null-Initial Weak-Strong Uniqueness and Non-Uniqueness Without Semi-Concavity

Formalization of Section 3 (*The case of null initial condition*) and Example 1.2 of Victor Issa,
*Weak-Strong Uniqueness Principle for Hamilton-Jacobi Equations* (`arXiv:2410.00628`), on canonical
finite-dimensional Euclidean spaces `EuclideanSpace ℝ (Fin D)`.

1. **Null-initial viscosity solution**: explicit affine-in-time viscosity solution
   `(t, x) ↦ t * H 0` for `ψ = 0` (`isHJCauchyViscositySol_null_initial`).
2. **Null-initial weak-strong uniqueness**: uniqueness among all semi-concave weak solutions on
   `[0, T] × ℝ^D` (`unique_of_null_initial`) via characteristic reparametrization
   `v(t, x) = f(t, x - t • ∇ H 0) - t * H 0`, `grad_control`, Fubini, absolute continuity along
   vertical lines, and Grönwall's inequality.
3. **Sharpness counterexample without semi-concavity**: explicit 1D non-uniqueness example
   `f(t, x) = max(|x| - t, 0)` vs. `g(t, x) = 0` for `∂_t g + (∂_x g)^2 = 0`
   (`example_nonuniqueness_without_semiconcave`).

## Main declarations

* `Papers.«arxiv-2410.00628».isHJCauchyViscositySol_null_initial`,
  `Papers.«arxiv-2410.00628».unique_of_null_initial`: existence and weak-strong uniqueness for null
  initial data `ψ = 0`.
* `Papers.«arxiv-2410.00628».example_nonuniqueness_without_semiconcave`: sharpness counterexample
  showing that semi-concavity cannot be omitted.

## Source correspondence

* `main.tex`, Section 1: Example 1.2
  (`example_nonuniqueness_without_semiconcave`).
* `main.tex`, Section 3 (`\label{s.psi=0}`): null-initial viscosity
  solution and uniqueness (`isHJCauchyViscositySol_null_initial`, `unique_of_null_initial`).
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Metric Set
open scoped ENNReal Gradient NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2410_00628

/-! ### Null-initial viscosity solution and weak-strong uniqueness (Section 3) -/

section NullInitial

private lemma lipschitzOnWith_fst_mul_const {E : Type*} [NormedAddCommGroup E] (c : ℝ) (T : ℝ) :
    LipschitzOnWith ‖c‖₊ (fun q : ℝ × E ↦ q.1 * c) (Set.Icc 0 T ×ˢ Set.univ) := by
  refine LipschitzOnWith.of_dist_le_mul fun q₁ _ q₂ _ ↦ ?_
  rw [Real.dist_eq, ← sub_mul, abs_mul, ← Real.norm_eq_abs c, mul_comm]
  have h1 : |q₁.1 - q₂.1| ≤ dist q₁ q₂ := by
    rw [dist_eq_norm]
    simpa [Real.norm_eq_abs] using norm_fst_le (q₁ - q₂)
  exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)

/-- **Viscosity solution for null initial datum.** For any Hamiltonian `H`, the spatially
constant function `(t, x) ↦ t * H 0` is a Cauchy viscosity solution of
$\partial_t g - H(\nabla g) = 0$ with initial condition `ψ = 0`. -/
theorem isHJCauchyViscositySol_null_initial {D : ℕ}
    (H : EuclideanSpace ℝ (Fin D) → ℝ) (T : ℝ) :
    IsHJCauchyViscositySol H (fun _ ↦ 0) T (fun t _ ↦ t * H 0) := by
  rw [isHJCauchyViscositySol_iff]
  refine ⟨⟨‖H 0‖₊, lipschitzOnWith_fst_mul_const (H 0) T⟩, fun _ ↦ zero_mul _, ?_⟩
  · let g : ℝ → EuclideanSpace ℝ (Fin D) → ℝ := fun t _ ↦ t * H 0
    have hcd : ContDiffOn ℝ 1 (Function.uncurry g) (Set.Ioi 0 ×ˢ Set.univ) :=
      (contDiff_fst.mul contDiff_const).contDiffOn
    rw [TauCeti.PDE.isEvolutiveHJSolutionOn_iff_classical
      (isOpen_Ioi.prod isOpen_univ) hcd]
    intro t₀ _ x₀ _
    have hd : deriv (fun t ↦ g t x₀) t₀ = H 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t * H 0) (1 * H 0) t₀ :=
        (hasDerivAt_id t₀).mul_const (H 0)
      simp [g, h1.deriv]
    have hg : ∇ (g t₀) x₀ = 0 := by
      rw [gradient, show g t₀ = fun _ ↦ t₀ * H 0 from rfl, fderiv_const_apply, map_zero]
    rw [hd, hg]
    ring

private lemma exists_quad_bound_of_contDiff_two {D : ℕ}
    {H₀ : EuclideanSpace ℝ (Fin D) → ℝ} (hH₀ : ContDiff ℝ 2 H₀)
    (h0 : H₀ 0 = 0) (hg0 : ∇ H₀ 0 = 0) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : EuclideanSpace ℝ (Fin D), ‖p‖ ≤ ℓ → |H₀ p| ≤ C * ‖p‖ ^ 2 := by
  have hgrad_cd : ContDiff ℝ 1 (∇ H₀) := hH₀.gradient_right (m := 1) le_rfl
  have hfderiv_cont : Continuous (fderiv ℝ (∇ H₀)) := hgrad_cd.continuous_fderiv one_ne_zero
  obtain ⟨M, hM⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin D)) ℓ).exists_bound_of_continuousOn
      hfderiv_cont.continuousOn
  set C : ℝ := max M 0
  have hC : 0 ≤ C := le_max_right M 0
  have hgrad_lip : ∀ q : EuclideanSpace ℝ (Fin D), ‖q‖ ≤ ℓ → ‖∇ H₀ q‖ ≤ C * ‖q‖ := fun q hq ↦ by
    have hq_mem : q ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin D)) ℓ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hq
    have hle :=
      (convex_closedBall (0 : EuclideanSpace ℝ (Fin D)) ℓ).norm_image_sub_le_of_norm_fderiv_le
        (fun z _ ↦ hgrad_cd.differentiable one_ne_zero z)
        (fun z hz ↦ (hM z hz).trans (le_max_left M 0)) (Metric.mem_closedBall_self hℓ) hq_mem
    simpa [hg0] using hle
  refine ⟨C, hC, fun p hp ↦ ?_⟩
  set γ : ℝ → ℝ := fun s ↦ H₀ (s • p)
  have hγ_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt γ ⟪∇ H₀ (s • p), p⟫ s := fun s _ ↦ by
    have hline : HasDerivAt (fun r : ℝ ↦ r • p) p s := by
      simpa using (hasDerivAt_id s).smul_const p
    have hgrad_at := (hH₀.differentiable two_ne_zero (s • p)).hasGradientAt
    simpa [γ, Function.comp_def, InnerProductSpace.toDual_apply_apply] using
      hgrad_at.hasFDerivAt.comp_hasDerivAt s hline
  have hcont_int : Continuous (fun s : ℝ ↦ ⟪∇ H₀ (s • p), p⟫) :=
    ((hgrad_cd.continuous.comp (continuous_id.smul continuous_const)).inner continuous_const)
  have hftc : ∫ s in (0 : ℝ)..1, ⟪∇ H₀ (s • p), p⟫ = H₀ p := by
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hγ_deriv
      (hcont_int.intervalIntegrable 0 1)
    simpa [γ, h0] using heq
  rw [← hftc, ← Real.norm_eq_abs]
  have habs := intervalIntegral.norm_integral_le_integral_norm
    (μ := volume) (f := fun s : ℝ ↦ ⟪∇ H₀ (s • p), p⟫) zero_le_one
  have hmono := intervalIntegral.integral_mono_on zero_le_one
    (hcont_int.norm.intervalIntegrable 0 1) (intervalIntegrable_const (μ := volume))
    fun s hs ↦ by
      have hs_norm : ‖s • p‖ ≤ ‖p‖ := by
        rw [norm_smul, Real.norm_of_nonneg hs.1]
        nlinarith [hs.1, hs.2, norm_nonneg p]
      calc ‖⟪∇ H₀ (s • p), p⟫‖ ≤ ‖∇ H₀ (s • p)‖ * ‖p‖ := norm_inner_le_norm _ _
        _ ≤ (C * ‖s • p‖) * ‖p‖ := by gcongr; exact hgrad_lip (s • p) (hs_norm.trans hp)
        _ ≤ (C * ‖p‖) * ‖p‖ := by gcongr
        _ = C * ‖p‖ ^ 2 := by ring
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hmono
  exact habs.trans hmono

private lemma lipschitzWith_spaceTimeShift {D : ℕ} (p₀ : EuclideanSpace ℝ (Fin D)) :
    LipschitzWith (1 + ‖p₀‖₊)
      (fun q : ℝ × EuclideanSpace ℝ (Fin D) ↦ (q.1, q.2 - q.1 • p₀)) := by
  refine LipschitzWith.of_dist_le_mul fun q₁ q₂ ↦ ?_
  rw [Prod.dist_eq, max_le_iff]
  dsimp only
  have h1 : dist q₁.1 q₂.1 ≤ dist q₁ q₂ := le_max_left _ _
  have h2 : dist q₁.2 q₂.2 ≤ dist q₁ q₂ := le_max_right _ _
  have h1_mul : dist q₁.1 q₂.1 ≤ ((1 + ‖p₀‖₊ : ℝ≥0) : ℝ) * dist q₁ q₂ := by
    calc dist q₁.1 q₂.1 ≤ 1 * dist q₁ q₂ := by linarith
      _ ≤ ((1 + ‖p₀‖₊ : ℝ≥0) : ℝ) * dist q₁ q₂ := by
          gcongr
          push_cast
          linarith [norm_nonneg p₀]
  refine ⟨h1_mul, ?_⟩
  rw [dist_eq_norm] at h2 ⊢
  have hdiff : (q₁.2 - q₁.1 • p₀) - (q₂.2 - q₂.1 • p₀) =
      (q₁.2 - q₂.2) - (q₁.1 - q₂.1) • p₀ := by module
  rw [hdiff]
  calc ‖(q₁.2 - q₂.2) - (q₁.1 - q₂.1) • p₀‖
    _ ≤ ‖q₁.2 - q₂.2‖ + ‖(q₁.1 - q₂.1) • p₀‖ := norm_sub_le _ _
    _ = ‖q₁.2 - q₂.2‖ + |q₁.1 - q₂.1| * ‖p₀‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ dist q₁ q₂ + dist q₁ q₂ * ‖p₀‖ := by
        gcongr
        simpa [Real.dist_eq] using h1
    _ = ((1 + ‖p₀‖₊ : ℝ≥0) : ℝ) * dist q₁ q₂ := by push_cast; ring

private lemma isSemiConcaveWeakSolOn_reparam {D : ℕ}
    {H : EuclideanSpace ℝ (Fin D) → ℝ} {T : ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin D) → ℝ}
    (hf : IsSemiConcaveWeakSolOn H (fun _ ↦ 0) T f) :
    let p₀ := ∇ H 0
    let H₀ := fun p ↦ H p - H 0 - ⟪p₀, p⟫
    let v := fun t x ↦ f t (x - t • p₀) - t * H 0
    IsSemiConcaveWeakSolOn H₀ (fun _ ↦ 0) T v := by
  intro p₀ H₀ v
  rw [isSemiConcaveWeakSolOn_iff] at hf ⊢
  rcases hf with ⟨⟨Kf, hKf⟩, hf_init, hf_ae, ⟨c, hc, hf_sc⟩⟩
  set Φ : ℝ × EuclideanSpace ℝ (Fin D) → ℝ × EuclideanSpace ℝ (Fin D) :=
    fun q ↦ (q.1, q.2 - q.1 • p₀)
  set Ψ : ℝ × EuclideanSpace ℝ (Fin D) → ℝ × EuclideanSpace ℝ (Fin D) :=
    fun p ↦ (p.1, p.2 + p.1 • p₀)
  have hΦ_lip : LipschitzWith (1 + ‖p₀‖₊) Φ := lipschitzWith_spaceTimeShift p₀
  have hΨ_lip : LipschitzWith (1 + ‖-p₀‖₊) Ψ := by
    simpa [Ψ, sub_eq_add_neg, smul_neg] using lipschitzWith_spaceTimeShift (-p₀)
  refine ⟨?_, fun x ↦ by simp [v, hf_init], ?_, ?_⟩
  · refine ⟨Kf * (1 + ‖p₀‖₊) + ‖H 0‖₊, ?_⟩
    have hmaps : MapsTo Φ (Set.Icc 0 T ×ˢ Set.univ) (Set.Icc 0 T ×ˢ Set.univ) :=
      fun _ hq ↦ ⟨hq.1, trivial⟩
    exact (hKf.comp hΦ_lip.lipschitzOnWith hmaps).sub
      (lipschitzOnWith_fst_mul_const (H 0) T)
  · set S_f : Set (ℝ × EuclideanSpace ℝ (Fin D)) :=
      {p | DifferentiableAt ℝ (Function.uncurry f) p ∧
        deriv (fun s ↦ f s p.2) p.1 - H (∇ (f p.1) p.2) = 0}
    set N : Set (ℝ × EuclideanSpace ℝ (Fin D)) := (Set.Ioo 0 T ×ˢ Set.univ) \ S_f
    have hN_null : volume N = 0 := by
      rw [ae_restrict_iff' (measurableSet_Ioo.prod MeasurableSet.univ)] at hf_ae
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hf_ae] with p hp hmem
      exact hmem.2 (hp hmem.1)
    have hΨN_null : (volume : Measure (ℝ × EuclideanSpace ℝ (Fin D))) (Ψ '' N) = 0 := by
      have : (volume : Measure (ℝ × EuclideanSpace ℝ (Fin D))).IsAddHaarMeasure :=
        Measure.prod.instIsAddHaarMeasure volume volume
      exact hΨ_lip.lipschitzOnWith.addHaar_image_eq_zero _ _ le_rfl hN_null
    rw [ae_restrict_iff' (measurableSet_Ioo.prod MeasurableSet.univ)]
    have hnot_mem : ∀ᵐ q ∂(volume : Measure (ℝ × EuclideanSpace ℝ (Fin D))), q ∉ Ψ '' N :=
      measure_eq_zero_iff_ae_notMem.1 hΨN_null
    filter_upwards [hnot_mem] with q hq_not hq_mem
    set p : ℝ × EuclideanSpace ℝ (Fin D) := Φ q
    have hp_Sf : p ∈ S_f := by
      by_contra hp_not
      exact hq_not ⟨p, ⟨⟨hq_mem.1, trivial⟩, hp_not⟩, by ext <;> simp [Ψ, Φ, p]⟩
    obtain ⟨hp_diff, hp_pde⟩ := hp_Sf
    have hΦ_diff : Differentiable ℝ Φ :=
      differentiable_fst.prodMk (differentiable_snd.sub (differentiable_fst.smul_const p₀))
    have hv_diff : DifferentiableAt ℝ (Function.uncurry v) q :=
      (hp_diff.comp q (hΦ_diff q)).fun_sub ((differentiable_fst.mul_const (H 0)) q)
    have hv_grad : ∇ (v q.1) q.2 = ∇ (f p.1) p.2 := by
      have hshift : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin D) ↦ y - q.1 • p₀)
          (ContinuousLinearMap.id ℝ _) q.2 :=
        (hasFDerivAt_id q.2).sub_const (q.1 • p₀)
      have hf_slice : DifferentiableAt ℝ (f p.1) p.2 := differentiableAt_slice_of_uncurry hp_diff
      have hv_slice : HasFDerivAt (v q.1) (fderiv ℝ (f p.1) p.2) q.2 := by
        simpa [v, p, Φ] using (hf_slice.hasFDerivAt.comp q.2 hshift).sub_const (q.1 * H 0)
      rw [gradient, gradient, hv_slice.fderiv]
    have hv_deriv : deriv (fun s ↦ v s q.2) q.1 =
        deriv (fun s ↦ f s p.2) p.1 - ⟪∇ (f p.1) p.2, p₀⟫ - H 0 := by
      have hpath : HasDerivAt (fun s : ℝ ↦ (s, q.2 - s • p₀)) (1, -p₀) q.1 := by
        have hsmul : HasDerivAt (fun s : ℝ ↦ s • p₀) p₀ q.1 := by
          simpa using (hasDerivAt_id q.1).smul_const p₀
        have h2 := (hasDerivAt_const q.1 q.2).sub hsmul
        rw [hasDerivAt_iff_hasFDerivAt] at h2 ⊢
        refine ((hasDerivAt_id q.1).hasFDerivAt.prodMk h2).congr_fderiv ?_
        ext <;> simp
      have hcomp : HasDerivAt (fun s : ℝ ↦ v s q.2)
          (fderiv ℝ (Function.uncurry f) p (1, -p₀) - H 0) q.1 := by
        have hlin_t : HasDerivAt (fun s : ℝ ↦ s * H 0) (H 0) q.1 := by
          simpa using (hasDerivAt_id q.1).mul_const (H 0)
        simpa [v, Function.comp_def] using
          (hp_diff.hasFDerivAt.comp_hasDerivAt q.1 hpath).fun_sub hlin_t
      have hvec : (1, -p₀) =
          ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin D))) - ContinuousLinearMap.inr ℝ ℝ _ p₀ := by
        ext <;> simp
      have hsplit : fderiv ℝ (Function.uncurry f) p (1, -p₀) =
          fderiv ℝ (Function.uncurry f) p (1, 0) -
            fderiv ℝ (Function.uncurry f) p (ContinuousLinearMap.inr ℝ ℝ _ p₀) := by
        rw [hvec, map_sub]
      have hterm1 : fderiv ℝ (Function.uncurry f) p (1, 0) = deriv (fun s ↦ f s p.2) p.1 :=
        (deriv_eq_fderiv_apply_one_zero hp_diff).symm
      have hterm2 : fderiv ℝ (Function.uncurry f) p (ContinuousLinearMap.inr ℝ ℝ _ p₀) =
          ⟪∇ (f p.1) p.2, p₀⟫ := by
        rw [gradient_eq_toDual_symm_fderiv hp_diff, InnerProductSpace.toDual_symm_apply]
        rfl
      rw [hcomp.deriv, hsplit, hterm1, hterm2]
    refine ⟨hv_diff, ?_⟩
    rw [hv_deriv, hv_grad]
    simp only [H₀]
    rw [real_inner_comm p₀]
    linarith
  · refine ⟨c, hc, fun t ht ↦ ?_⟩
    have hsc_f : TauCeti.IsSemiConcaveOn c Set.univ (f t) :=
      (TauCeti.isSemiConcaveOn_iff_convexOn isOpen_univ convex_univ).2 (hf_sc t ht)
    have hsc_v : TauCeti.IsSemiConcaveOn c Set.univ (v t) := by
      intro x _
      obtain ⟨p, hp⟩ := hsc_f (x - t • p₀) (mem_univ _)
      refine ⟨p, fun y _ ↦ ?_⟩
      have hpy := hp (y - t • p₀) (mem_univ _)
      have hdiff_yx : (y - t • p₀) - (x - t • p₀) = y - x := by module
      rw [hdiff_yx] at hpy
      simp only [v]
      linarith
    exact (TauCeti.isSemiConcaveOn_iff_convexOn isOpen_univ convex_univ).1 hsc_v

private lemma unique_of_null_initial_zero_jet {D : ℕ}
    {H₀ : EuclideanSpace ℝ (Fin D) → ℝ} {T : ℝ}
    {v : ℝ → EuclideanSpace ℝ (Fin D) → ℝ}
    (hH₀ : ContDiff ℝ 2 H₀) (h0 : H₀ 0 = 0) (hg0 : ∇ H₀ 0 = 0)
    (hT : 0 < T) (hv : IsSemiConcaveWeakSolOn H₀ (fun _ ↦ 0) T v) :
    ∀ t ∈ Set.Icc 0 T, ∀ x, v t x = 0 := by
  rw [isSemiConcaveWeakSolOn_iff] at hv
  rcases hv with ⟨⟨Kv, hKv⟩, hv_init, hv_ae, ⟨c, hc, hv_sc⟩⟩
  have hv_cont_slice : ∀ t ∈ Set.Icc 0 T, Continuous (v t) := fun t ht ↦ by
    have hline : LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin D) ↦ (t, x)) :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by simp [Prod.dist_eq]
    exact continuousOn_univ.1
      ((hKv.comp hline.lipschitzOnWith fun _ _ ↦ ⟨ht, trivial⟩).continuousOn)
  have hv_bound : ∀ t ∈ Set.Icc 0 T, ∀ x, |v t x| ≤ (Kv : ℝ) * t := fun t ht x ↦ by
    have hdist := hKv.dist_le_mul (t, x) ⟨ht, trivial⟩ (0, x) ⟨left_mem_Icc.2 hT.le, trivial⟩
    rw [Real.dist_eq, Function.uncurry_apply_pair, Function.uncurry_apply_pair,
      hv_init x, sub_zero, Prod.dist_eq, dist_self, Real.dist_eq, sub_zero,
      abs_of_nonneg ht.1, max_eq_left ht.1] at hdist
    exact hdist
  have hv_memLp : ∀ t ∈ Set.Icc 0 T,
      MeasureTheory.MemLp (v t) ⊤ MeasureTheory.volume ∧
        (∀ x, |v t x| ≤ (MeasureTheory.eLpNorm (v t) ⊤ MeasureTheory.volume).toReal) ∧
        (MeasureTheory.eLpNorm (v t) ⊤ MeasureTheory.volume).toReal ≤ (Kv : ℝ) * t :=
    fun t ht ↦ by
      have hcont := hv_cont_slice t ht
      have hbdd : Bornology.IsBounded (Set.range (v t)) :=
        isBounded_iff_forall_norm_le.2 ⟨(Kv : ℝ) * t, by
          rintro _ ⟨x, rfl⟩
          simpa [Real.norm_eq_abs] using hv_bound t ht x⟩
      obtain ⟨hmem, habs⟩ := memLp_top_of_continuous_of_isBounded hcont hbdd
      refine ⟨hmem, habs, ENNReal.toReal_le_of_le_ofReal (mul_nonneg Kv.2 ht.1) ?_⟩
      rw [MeasureTheory.eLpNorm_exponent_top hcont.aestronglyMeasurable]
      refine MeasureTheory.eLpNormEssSup_le_of_ae_bound (.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs]
      exact hv_bound t ht x
  set ℓ : ℝ := Real.sqrt (4 * c * ((Kv : ℝ) * T))
  obtain ⟨CH, hCH0, hH₀_quad⟩ := exists_quad_bound_of_contDiff_two hH₀ h0 hg0 (Real.sqrt_nonneg _)
  set K_gron : ℝ := 4 * c * CH
  have hK_gron : 0 ≤ K_gron := by positivity
  have hH₀_grad_le : ∀ t ∈ Set.Ico 0 T, ∀ x,
      |H₀ (∇ (v t) x)| ≤ K_gron * (MeasureTheory.eLpNorm (v t) ⊤ MeasureTheory.volume).toReal :=
    fun t ht x ↦ by
      by_cases hdx : DifferentiableAt ℝ (v t) x
      · have hsc_t : TauCeti.IsSemiConcaveOn c Set.univ (v t) :=
          (TauCeti.isSemiConcaveOn_iff_convexOn isOpen_univ convex_univ).2 (hv_sc t ht)
        have hbdd_T : ∀ y, |v t y| ≤ (Kv : ℝ) * T := fun y ↦
          (hv_bound t (Ico_subset_Icc_self ht) y).trans
            (mul_le_mul_of_nonneg_left ht.2.le Kv.2)
        have hbdd_t : Bornology.IsBounded (Set.range (v t)) :=
          isBounded_iff_forall_norm_le.2 ⟨(Kv : ℝ) * T, by
            rintro _ ⟨y, rfl⟩
            simpa [Real.norm_eq_abs] using hbdd_T y⟩
        have hnorm_le_ell : ‖∇ (v t) x‖ ≤ ℓ := Real.le_sqrt_of_sq_le
          (norm_gradient_sq_le_four_mul_bound hc (by positivity) (Or.inl hsc_t) hbdd_T hdx)
        have hnorm_sq := norm_gradient_sq_le_four_mul_eLpNorm_top hc (Or.inl hsc_t) hbdd_t hdx
        calc |H₀ (∇ (v t) x)| ≤ CH * ‖∇ (v t) x‖ ^ 2 := hH₀_quad (∇ (v t) x) hnorm_le_ell
          _ ≤ CH * (4 * c * (MeasureTheory.eLpNorm (v t) ⊤ MeasureTheory.volume).toReal) := by
              gcongr
          _ = K_gron * (MeasureTheory.eLpNorm (v t) ⊤ MeasureTheory.volume).toReal := by
              simp only [K_gron]
              ring
      · rw [gradient_eq_zero_of_not_differentiableAt hdx, h0, abs_zero]
        exact mul_nonneg hK_gron ENNReal.toReal_nonneg
  set S : Set (ℝ × EuclideanSpace ℝ (Fin D)) :=
    {p | DifferentiableAt ℝ (Function.uncurry v) p ∧
      fderiv ℝ (Function.uncurry v) p (1, 0) -
        H₀ ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin D))).symm
          ((fderiv ℝ (Function.uncurry v) p).comp (ContinuousLinearMap.inr ℝ ℝ _))) = 0}
  have hS_meas : MeasurableSet S := by
    let L_eval : ((ℝ × EuclideanSpace ℝ (Fin D)) →L[ℝ] ℝ) → ℝ := fun f ↦
      f (1, 0) - H₀ ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin D))).symm
        (f.comp (ContinuousLinearMap.inr ℝ ℝ _)))
    have hL_cont : Continuous L_eval :=
      (ContinuousLinearMap.apply ℝ ℝ (1, 0)).continuous.sub
        (hH₀.continuous.comp
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin D))).symm.continuous.comp
            ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin D))
              (ℝ × EuclideanSpace ℝ (Fin D)) ℝ).flip (ContinuousLinearMap.inr ℝ ℝ _)).continuous))
    exact (measurableSet_of_differentiableAt ℝ (Function.uncurry v)).inter
      ((isClosed_singleton.preimage hL_cont).measurableSet.preimage
        (measurable_fderiv ℝ (Function.uncurry v)))
  have hS_ae : ∀ᵐ p ∂((volume.restrict (Set.Ioo 0 T)).prod
      (volume : Measure (EuclideanSpace ℝ (Fin D)))), p ∈ S := by
    have hprod : (volume.restrict (Set.Ioo 0 T)).prod
        (volume : Measure (EuclideanSpace ℝ (Fin D))) =
        volume.restrict (Set.Ioo 0 T ×ˢ Set.univ) := by
      rw [Measure.volume_eq_prod ℝ (EuclideanSpace ℝ (Fin D)),
        ← Measure.prod_restrict, Measure.restrict_univ]
    rw [hprod]
    filter_upwards [hv_ae] with p ⟨hp_diff, hp_pde⟩
    refine ⟨hp_diff, ?_⟩
    rwa [← deriv_eq_fderiv_apply_one_zero hp_diff, ← gradient_eq_toDual_symm_fderiv hp_diff]
  have hfub : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin D))),
      ∀ᵐ s ∂(volume.restrict (Set.Ioo 0 T)), (s, x) ∈ S :=
    (Measure.ae_ae_comm hS_meas).1 ((Measure.ae_prod_iff_ae_ae hS_meas).1 hS_ae)
  set φ : ℝ → ℝ := fun t ↦ (MeasureTheory.eLpNorm (v t) ⊤ MeasureTheory.volume).toReal
  have hφ_cont : ContinuousOn φ (Set.Icc 0 T) := by
    have hφ_lip : LipschitzOnWith Kv φ (Set.Icc 0 T) := by
      refine LipschitzOnWith.of_dist_le_mul fun t₁ ht₁ t₂ ht₂ ↦ ?_
      have hm1 := (hv_memLp t₁ ht₁).1
      have hm2 := (hv_memLp t₂ ht₂).1
      have hdiff_bound : ∀ x, |v t₁ x - v t₂ x| ≤ (Kv : ℝ) * |t₁ - t₂| := fun x ↦ by
        have hd := hKv.dist_le_mul (t₁, x) ⟨ht₁, trivial⟩ (t₂, x) ⟨ht₂, trivial⟩
        simpa [Real.dist_eq, Prod.dist_eq] using hd
      have hdiff_norm : (MeasureTheory.eLpNorm (v t₁ - v t₂) ⊤ MeasureTheory.volume).toReal ≤
          (Kv : ℝ) * |t₁ - t₂| := by
        have hmem_sub := hm1.sub hm2
        refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
        rw [MeasureTheory.eLpNorm_exponent_top hmem_sub.aestronglyMeasurable]
        refine MeasureTheory.eLpNormEssSup_le_of_ae_bound (.of_forall fun x ↦ ?_)
        simpa [Real.norm_eq_abs] using hdiff_bound x
      have htri1 : φ t₁ ≤ φ t₂ +
          (MeasureTheory.eLpNorm (v t₁ - v t₂) ⊤ MeasureTheory.volume).toReal := by
        have h1 : MeasureTheory.eLpNorm (v t₂ + (v t₁ - v t₂)) ⊤ MeasureTheory.volume ≤
            MeasureTheory.eLpNorm (v t₂) ⊤ MeasureTheory.volume +
              MeasureTheory.eLpNorm (v t₁ - v t₂) ⊤ MeasureTheory.volume :=
          MeasureTheory.eLpNorm_add_le le_top
        rw [add_sub_cancel] at h1
        have hne : MeasureTheory.eLpNorm (v t₂) ⊤ MeasureTheory.volume +
            MeasureTheory.eLpNorm (v t₁ - v t₂) ⊤ MeasureTheory.volume ≠ ⊤ :=
          ENNReal.add_ne_top.2 ⟨hm2.eLpNorm_lt_top.ne, (hm1.sub hm2).eLpNorm_lt_top.ne⟩
        exact (ENNReal.toReal_mono hne h1).trans_eq
          (ENNReal.toReal_add hm2.eLpNorm_lt_top.ne (hm1.sub hm2).eLpNorm_lt_top.ne)
      have htri2 : φ t₂ ≤ φ t₁ +
          (MeasureTheory.eLpNorm (v t₁ - v t₂) ⊤ MeasureTheory.volume).toReal := by
        have h1 : MeasureTheory.eLpNorm (v t₁ + (v t₂ - v t₁)) ⊤ MeasureTheory.volume ≤
            MeasureTheory.eLpNorm (v t₁) ⊤ MeasureTheory.volume +
              MeasureTheory.eLpNorm (v t₂ - v t₁) ⊤ MeasureTheory.volume :=
          MeasureTheory.eLpNorm_add_le le_top
        rw [add_sub_cancel, eLpNorm_sub_comm] at h1
        have hne : MeasureTheory.eLpNorm (v t₁) ⊤ MeasureTheory.volume +
            MeasureTheory.eLpNorm (v t₁ - v t₂) ⊤ MeasureTheory.volume ≠ ⊤ :=
          ENNReal.add_ne_top.2 ⟨hm1.eLpNorm_lt_top.ne, (hm1.sub hm2).eLpNorm_lt_top.ne⟩
        exact (ENNReal.toReal_mono hne h1).trans_eq
          (ENNReal.toReal_add hm1.eLpNorm_lt_top.ne (hm1.sub hm2).eLpNorm_lt_top.ne)
      rw [Real.dist_eq, Real.dist_eq, abs_sub_le_iff]
      exact ⟨by linarith, by linarith⟩
    exact hφ_lip.continuousOn
  have hv_int_bound : ∀ t ∈ Set.Icc 0 T, ∀ x, |v t x| ≤ K_gron * ∫ s in (0 : ℝ)..t, φ s := by
    intro t ht
    have hgood : ∀ x, (∀ᵐ s ∂(volume.restrict (Set.Ioo 0 T)), (s, x) ∈ S) →
        |v t x| ≤ K_gron * ∫ s in (0 : ℝ)..t, φ s := fun x hxS ↦ by
      have hline_lip : LipschitzOnWith Kv (fun s : ℝ ↦ v s x) (Set.uIcc 0 t) := by
        rw [Set.uIcc_of_le ht.1]
        refine LipschitzOnWith.of_dist_le_mul fun s₁ hs₁ s₂ hs₂ ↦ ?_
        have hd := hKv.dist_le_mul (s₁, x) ⟨Set.Icc_subset_Icc_right ht.2 hs₁, trivial⟩
          (s₂, x) ⟨Set.Icc_subset_Icc_right ht.2 hs₂, trivial⟩
        simpa [Real.dist_eq, Prod.dist_eq] using hd
      have hac : AbsolutelyContinuousOnInterval (fun s : ℝ ↦ v s x) 0 t :=
        hline_lip.absolutelyContinuousOnInterval
      have hftc : ∫ s in (0 : ℝ)..t, deriv (fun r ↦ v r x) s = v t x := by
        have heq := hac.integral_deriv_eq_sub
        simpa [hv_init x] using heq
      have habs : |v t x| ≤ ∫ s in (0 : ℝ)..t, |deriv (fun r ↦ v r x) s| := by
        rw [← hftc]
        exact intervalIntegral.abs_integral_le_integral_abs ht.1
      have hae_sub : ∀ᵐ s ∂(volume.restrict (Set.Ioo 0 t)),
          |deriv (fun r ↦ v r x) s| ≤ K_gron * φ s := by
        have hsub_oo : Set.Ioo 0 t ⊆ Set.Ioo 0 T := Set.Ioo_subset_Ioo_right ht.2
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_oo hxS,
          ae_restrict_mem measurableSet_Ioo] with s hs_S hs_oo
        obtain ⟨hs_diff, hs_pde⟩ := hs_S
        have hd_eq : deriv (fun r ↦ v r x) s = H₀ (∇ (v s) x) := by
          rw [deriv_eq_fderiv_apply_one_zero hs_diff, gradient_eq_toDual_symm_fderiv hs_diff]
          exact sub_eq_zero.1 hs_pde
        rw [hd_eq]
        exact hH₀_grad_le s ⟨hs_oo.1.le, hs_oo.2.trans_le ht.2⟩ x
      have hae_oc : ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 t)),
          |deriv (fun r ↦ v r x) s| ≤ K_gron * φ s := by
        rwa [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      have hint_mono : ∫ s in (0 : ℝ)..t, |deriv (fun r ↦ v r x) s| ≤
          ∫ s in (0 : ℝ)..t, K_gron * φ s := by
        refine intervalIntegral.integral_mono_ae_restrict ht.1
          hac.intervalIntegrable_deriv.abs
          (((hφ_cont.mono (Set.Icc_subset_Icc_right ht.2)).const_mul
            K_gron).intervalIntegrable_of_Icc ht.1)
          ?_
        rw [Filter.EventuallyLE, ← Measure.restrict_congr_set Ioc_ae_eq_Icc]
        exact hae_oc
      rw [intervalIntegral.integral_const_mul] at hint_mono
      exact habs.trans hint_mono
    have hclosed : IsClosed {x : EuclideanSpace ℝ (Fin D) |
        |v t x| ≤ K_gron * ∫ s in (0 : ℝ)..t, φ s} :=
      isClosed_le (hv_cont_slice t ht).abs continuous_const
    intro x
    have hdense := Measure.dense_of_ae (hfub.mono fun y hy ↦ hgood y hy) x
    rwa [hclosed.closure_eq] at hdense
  have hgron_hyp : ∀ t ∈ Set.Icc 0 T, φ t ≤ 0 + K_gron * ∫ s in (0 : ℝ)..t, φ s := fun t ht ↦ by
    have hint_nonneg : 0 ≤ K_gron * ∫ s in (0 : ℝ)..t, φ s :=
      mul_nonneg hK_gron (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ ENNReal.toReal_nonneg)
    rw [zero_add]
    refine ENNReal.toReal_le_of_le_ofReal hint_nonneg ?_
    rw [MeasureTheory.eLpNorm_exponent_top (hv_cont_slice t ht).aestronglyMeasurable]
    exact MeasureTheory.eLpNormEssSup_le_of_ae_bound (.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; exact hv_int_bound t ht x)
  have hgron := TauCeti.le_mul_exp_of_le_add_mul_integral hφ_cont hK_gron hgron_hyp
  intro t ht x
  have hφ0 : φ t ≤ 0 := by simpa using hgron t ht
  exact abs_nonpos_iff.1 (((hv_memLp t ht).2.1 x).trans hφ0)

/-- **Weak-strong uniqueness for null initial datum (Section 3).** If `H` is `C^2`, `0 < T`, and
`f` is a semi-concave weak solution on `[0, T] × ℝ^D` of $\partial_t f - H(\nabla f) = 0$ with
initial condition `f(0, ·) = 0`, then `f(t, x) = t * H 0` for all `(t, x) ∈ [0, T] × ℝ^D`. -/
theorem unique_of_null_initial {D : ℕ}
    {H : EuclideanSpace ℝ (Fin D) → ℝ} {T : ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin D) → ℝ}
    (hH : ContDiff ℝ 2 H) (hT : 0 < T)
    (hf : IsSemiConcaveWeakSolOn H (fun _ ↦ 0) T f) :
    ∀ t ∈ Set.Icc 0 T, ∀ x, f t x = t * H 0 := by
  set p₀ : EuclideanSpace ℝ (Fin D) := ∇ H 0
  set H₀ : EuclideanSpace ℝ (Fin D) → ℝ := fun p ↦ H p - H 0 - ⟪p₀, p⟫
  set v : ℝ → EuclideanSpace ℝ (Fin D) → ℝ := fun t x ↦ f t (x - t • p₀) - t * H 0
  have hH₀_cd : ContDiff ℝ 2 H₀ := (hH.sub contDiff_const).sub ((innerSL ℝ p₀).contDiff)
  have hH₀_0 : H₀ 0 = 0 := by simp [H₀]
  have hH₀_grad0 : ∇ H₀ 0 = 0 := by
    have h1 : HasGradientAt H p₀ 0 := (hH.differentiable two_ne_zero 0).hasGradientAt
    have h2 : HasGradientAt (fun p ↦ ⟪p₀, p⟫) p₀ 0 := by
      rw [hasGradientAt_iff_hasFDerivAt]
      exact (innerSL ℝ p₀).hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun w ↦ by simp)
    have h3 : HasGradientAt H₀ 0 0 := by
      rw [hasGradientAt_iff_hasFDerivAt] at h1 h2 ⊢
      simpa [H₀] using (h1.sub_const (H 0)).fun_sub h2
    simpa using h3.gradient
  have hv_sol : IsSemiConcaveWeakSolOn H₀ (fun _ ↦ 0) T v := isSemiConcaveWeakSolOn_reparam hf
  have hv_zero := unique_of_null_initial_zero_jet hH₀_cd hH₀_0 hH₀_grad0 hT hv_sol
  intro t ht x
  have h1 := hv_zero t ht (x + t • p₀)
  simp only [v, add_sub_cancel_right] at h1
  linarith

end NullInitial

/-! ### Non-uniqueness without semi-concavity (Example 1.2) -/

section ExampleNonuniqueness

private lemma lipschitzWith_example_f :
    LipschitzWith 2
      (Function.uncurry
        (fun (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) ↦ if |x 0| ≤ t then |x 0| - t else 0)) := by
  have heq : Function.uncurry
      (fun (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) ↦ if |x 0| ≤ t then |x 0| - t else 0) =
      fun q : ℝ × EuclideanSpace ℝ (Fin 1) ↦ min 0 (|q.2 0| - q.1) := by
    ext q
    change (if |q.2 0| ≤ q.1 then |q.2 0| - q.1 else 0) = min 0 (|q.2 0| - q.1)
    split_ifs with h
    · exact (min_eq_right (sub_nonpos.2 h)).symm
    · push Not at h
      exact (min_eq_left (sub_pos.2 h).le).symm
  rw [heq]
  refine LipschitzWith.of_dist_le_mul fun q₁ q₂ ↦ ?_
  have hx : |(|q₁.2 0| - |q₂.2 0|)| ≤ dist q₁ q₂ := by
    have habs_diff : |(|q₁.2 0| - |q₂.2 0|)| ≤ |q₁.2 0 - q₂.2 0| := by
      rw [abs_le]
      refine ⟨?_, abs_sub_abs_le_abs_sub _ _⟩
      have h := abs_sub_abs_le_abs_sub (q₂.2 0) (q₁.2 0)
      rw [abs_sub_comm] at h
      linarith
    calc |(|q₁.2 0| - |q₂.2 0|)| ≤ |q₁.2 0 - q₂.2 0| := habs_diff
      _ ≤ ‖q₁.2 - q₂.2‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (q₁.2 - q₂.2) 0
      _ ≤ dist q₁ q₂ := norm_snd_le (q₁ - q₂)
  have ht : |q₁.1 - q₂.1| ≤ dist q₁ q₂ := by
    rw [dist_eq_norm]
    simpa [Real.norm_eq_abs] using norm_fst_le (q₁ - q₂)
  have hmin : |min 0 (|q₁.2 0| - q₁.1) - min 0 (|q₂.2 0| - q₂.1)| ≤
      |(|q₁.2 0| - q₁.1) - (|q₂.2 0| - q₂.1)| := by
    set a := |q₁.2 0| - q₁.1
    set b := |q₂.2 0| - q₂.1
    rcases le_total 0 a with h1 | h1 <;> rcases le_total 0 b with h2 | h2
    · rw [min_eq_left h1, min_eq_left h2, sub_self, abs_zero]; exact abs_nonneg _
    · rw [min_eq_left h1, min_eq_right h2, zero_sub, abs_neg, abs_of_nonpos h2,
        abs_of_nonneg (by linarith)]
      linarith
    · rw [min_eq_right h1, min_eq_left h2, sub_zero, abs_of_nonpos h1,
        abs_of_nonpos (by linarith)]
      linarith
    · rw [min_eq_right h1, min_eq_right h2]
  rw [Real.dist_eq, NNReal.coe_ofNat]
  calc |min 0 (|q₁.2 0| - q₁.1) - min 0 (|q₂.2 0| - q₂.1)|
    _ ≤ |(|q₁.2 0| - q₁.1) - (|q₂.2 0| - q₂.1)| := hmin
    _ = |(|q₁.2 0| - |q₂.2 0|) - (q₁.1 - q₂.1)| := by ring_nf
    _ ≤ |(|q₁.2 0| - |q₂.2 0|)| + |q₁.1 - q₂.1| := abs_sub _ _
    _ ≤ dist q₁ q₂ + dist q₁ q₂ := add_le_add hx ht
    _ = 2 * dist q₁ q₂ := by ring

private lemma volume_coord_sub_time_eq_zero (s c : ℝ) :
    (volume : Measure (ℝ × EuclideanSpace ℝ (Fin 1)))
      {p : ℝ × EuclideanSpace ℝ (Fin 1) | p.2 0 = s * p.1 + c} = 0 := by
  rw [Measure.volume_eq_prod ℝ (EuclideanSpace ℝ (Fin 1))]
  have hmeas : MeasurableSet {p : ℝ × EuclideanSpace ℝ (Fin 1) | p.2 0 = s * p.1 + c} := by
    have hc1 : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ p.2 0) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_snd
    have hc2 : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ s * p.1 + c) :=
      (continuous_const.mul continuous_fst).add continuous_const
    exact (isClosed_eq hc1 hc2).measurableSet
  rw [Measure.prod_apply hmeas]
  have hfiber : ∀ t : ℝ,
      (volume : Measure (EuclideanSpace ℝ (Fin 1)))
        (Prod.mk t ⁻¹' {p : ℝ × EuclideanSpace ℝ (Fin 1) | p.2 0 = s * p.1 + c}) = 0 := fun t ↦ by
    have heq : Prod.mk t ⁻¹' {p : ℝ × EuclideanSpace ℝ (Fin 1) | p.2 0 = s * p.1 + c} =
        {EuclideanSpace.single 0 (s * t + c)} := by
      ext x
      simp only [mem_preimage, mem_ofPred_eq, mem_singleton_iff]
      refine ⟨fun hx ↦ ?_, fun hx ↦ by simp [hx]⟩
      ext i
      fin_cases i
      simpa using hx
    rw [heq, measure_singleton]
  simp_rw [hfiber]
  simp

/-- **Non-uniqueness without semi-concavity (Example 1.2).** For `T > 0` in dimension `D = 1`
with Hamiltonian `H(p) = -‖p‖^2`, the zero function `g = 0` is a Cauchy viscosity solution of
$\partial_t g + (\partial_x g)^2 = 0$ with `g(0, ·) = 0`, while
`f(t, x) = if |x 0| ≤ t then |x 0| - t else 0` is globally Lipschitz, satisfies `f(0, ·) = 0`,
satisfies `∂_t f + (∂_x f)^2 = 0` almost everywhere on `(0, T) × ℝ`, and differs from `g` at
`(T / 2, 0)`. -/
theorem example_nonuniqueness_without_semiconcave {T : ℝ} (hT : 0 < T) :
    let H : EuclideanSpace ℝ (Fin 1) → ℝ := fun p ↦ -‖p‖ ^ 2
    let g : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ 0
    let f : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun t x ↦ if |x 0| ≤ t then |x 0| - t else 0
    IsHJCauchyViscositySol H (fun _ ↦ 0) T g ∧
      (∃ Kf : ℝ≥0, LipschitzWith Kf (Function.uncurry f)) ∧
      (∀ x, f 0 x = 0) ∧
      (∀ᵐ p : ℝ × EuclideanSpace ℝ (Fin 1)
        ∂(MeasureTheory.volume.restrict (Set.Ioo 0 T ×ˢ Set.univ)),
        DifferentiableAt ℝ (Function.uncurry f) p ∧
          deriv (fun t ↦ f t p.2) p.1 - H (∇ (f p.1) p.2) = 0) ∧
      f (T / 2) 0 ≠ g (T / 2) 0 := by
  intro H g f
  refine ⟨?_, ⟨2, lipschitzWith_example_f⟩, ?_, ?_, ?_⟩
  · have hg_eq : g = fun t _ ↦ t * H 0 := by ext t x; simp [g, H]
    rw [hg_eq]
    exact isHJCauchyViscositySol_null_initial H T
  · intro x
    simp only [f]
    split_ifs with h
    · have hx0 : |x 0| = 0 := le_antisymm h (abs_nonneg _)
      linarith
    · rfl
  · rw [ae_restrict_iff' (measurableSet_Ioo.prod MeasurableSet.univ)]
    have hN0 : ∀ᵐ p ∂(volume : Measure (ℝ × EuclideanSpace ℝ (Fin 1))), p.2 0 ≠ 0 := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 (volume_coord_sub_time_eq_zero 0 0)] with p hp
      simpa using hp
    have hN1 : ∀ᵐ p ∂(volume : Measure (ℝ × EuclideanSpace ℝ (Fin 1))), p.2 0 ≠ p.1 := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 (volume_coord_sub_time_eq_zero 1 0)] with p hp
      simpa using hp
    have hN2 : ∀ᵐ p ∂(volume : Measure (ℝ × EuclideanSpace ℝ (Fin 1))), p.2 0 ≠ -p.1 := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1
        (volume_coord_sub_time_eq_zero (-1) 0)] with p hp
      simpa using hp
    have hcoord_cont : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin 1) ↦ q.2 0) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_snd
    filter_upwards [hN0, hN1, hN2] with p hx0 hx1 hx2 _
    by_cases hle : |p.2 0| ≤ p.1
    · have hlt : |p.2 0| < p.1 := by
        refine lt_of_le_of_ne hle fun heq ↦ ?_
        rcases abs_cases (p.2 0) with ⟨hpos, _⟩ | ⟨hneg, _⟩
        · exact hx1 (hpos.symm.trans heq)
        · exact hx2 (by linarith)
      have hbranch : ∀ c : ℝ, |c| = 1 →
          (Function.uncurry f =ᶠ[𝓝 p] fun q : ℝ × EuclideanSpace ℝ (Fin 1) ↦ c * q.2 0 - q.1) →
          DifferentiableAt ℝ (Function.uncurry f) p ∧
            deriv (fun s ↦ f s p.2) p.1 - H (∇ (f p.1) p.2) = 0 := fun c hc hev ↦ by
        let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := c • (EuclideanSpace.proj (0 : Fin 1))
        have hlin : ContDiff ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin 1) ↦ c * q.2 0 - q.1) :=
          (L.contDiff.comp contDiff_snd).sub contDiff_fst
        have hdiff_p : DifferentiableAt ℝ (Function.uncurry f) p :=
          (hlin.differentiable one_ne_zero p).congr_of_eventuallyEq hev
        have hd_p : deriv (fun s ↦ f s p.2) p.1 = -1 := by
          have hslice : (fun s ↦ f s p.2) =ᶠ[𝓝 p.1] fun s ↦ c * p.2 0 - s :=
            ((continuous_id.prodMk continuous_const).continuousAt.tendsto).eventually hev
          have h1 : HasDerivAt (fun s : ℝ ↦ c * p.2 0 - s) (0 - 1) p.1 :=
            (hasDerivAt_const p.1 (c * p.2 0)).sub (hasDerivAt_id p.1)
          rw [hslice.deriv_eq, h1.deriv]; ring
        have hg_p : ∇ (f p.1) p.2 = EuclideanSpace.single 0 c := by
          have hslice : f p.1 =ᶠ[𝓝 p.2] fun y : EuclideanSpace ℝ (Fin 1) ↦ c * y 0 - p.1 :=
            ((continuous_const.prodMk continuous_id).continuousAt.tendsto).eventually hev
          rw [hslice.gradient_eq]
          have hgrad : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ c * y 0 - p.1)
              (EuclideanSpace.single 0 c) p.2 := by
            rw [hasGradientAt_iff_hasFDerivAt]
            refine (L.hasFDerivAt.sub_const p.1).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
            simp [L, EuclideanSpace.inner_single_left]
          exact hgrad.gradient
        have hc2 : c ^ 2 = 1 := by rw [← sq_abs, hc, one_pow]
        refine ⟨hdiff_p, ?_⟩
        rw [hd_p, hg_p]
        simp [H, hc2]
      rcases lt_or_gt_of_ne hx0 with hneg | hpos
      · have hU_open : IsOpen {q : ℝ × EuclideanSpace ℝ (Fin 1) | q.2 0 < 0 ∧ -q.2 0 < q.1} :=
          (isOpen_lt hcoord_cont continuous_const).inter (isOpen_lt hcoord_cont.neg continuous_fst)
        refine hbranch (-1) (by norm_num) ?_
        filter_upwards [hU_open.mem_nhds ⟨hneg, by rwa [abs_of_neg hneg] at hlt⟩] with q hq
        change (if |q.2 0| ≤ q.1 then |q.2 0| - q.1 else 0) = (-1) * q.2 0 - q.1
        rw [abs_of_neg hq.1, neg_one_mul]
        exact ite_eq_left_iff.2 fun hnot ↦ False.elim (hnot hq.2.le)
      · have hU_open : IsOpen {q : ℝ × EuclideanSpace ℝ (Fin 1) | 0 < q.2 0 ∧ q.2 0 < q.1} :=
          (isOpen_lt continuous_const hcoord_cont).inter (isOpen_lt hcoord_cont continuous_fst)
        refine hbranch 1 (by norm_num) ?_
        filter_upwards [hU_open.mem_nhds ⟨hpos, by rwa [abs_of_pos hpos] at hlt⟩] with q hq
        change (if |q.2 0| ≤ q.1 then |q.2 0| - q.1 else 0) = 1 * q.2 0 - q.1
        rw [abs_of_pos hq.1, one_mul]
        exact ite_eq_left_iff.2 fun hnot ↦ False.elim (hnot hq.2.le)
    · push Not at hle
      have hU_open : IsOpen {q : ℝ × EuclideanSpace ℝ (Fin 1) | q.1 < |q.2 0|} :=
        isOpen_lt continuous_fst hcoord_cont.abs
      have hev : Function.uncurry f =ᶠ[𝓝 p] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hU_open.mem_nhds hle] with q hq
        change (if |q.2 0| ≤ q.1 then |q.2 0| - q.1 else 0) = 0
        exact ite_eq_right_iff.2 fun hle' ↦ False.elim ((not_le.2 hq) hle')
      have hdiff_p : DifferentiableAt ℝ (Function.uncurry f) p :=
        (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq hev
      have hd_p : deriv (fun s ↦ f s p.2) p.1 = 0 := by
        have hslice : (fun s ↦ f s p.2) =ᶠ[𝓝 p.1] fun _ ↦ (0 : ℝ) :=
          ((continuous_id.prodMk continuous_const).continuousAt.tendsto).eventually hev
        rw [hslice.deriv_eq, deriv_const]
      have hg_p : ∇ (f p.1) p.2 = 0 := by
        have hslice : f p.1 =ᶠ[𝓝 p.2] fun _ ↦ (0 : ℝ) :=
          ((continuous_const.prodMk continuous_id).continuousAt.tendsto).eventually hev
        rw [hslice.gradient_eq, gradient, fderiv_const_apply, map_zero]
      exact ⟨hdiff_p, by rw [hd_p, hg_p]; simp [H]⟩
  · have hpos : 0 ≤ T / 2 := by positivity
    simp only [f, g, PiLp.zero_apply, abs_zero, hpos, ↓reduceIte, zero_sub, ne_eq, neg_eq_zero]
    linarith

end ExampleNonuniqueness
end Papers.arxiv_2410_00628
