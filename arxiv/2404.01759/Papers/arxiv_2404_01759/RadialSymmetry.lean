module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Anouar Bahrouni, Abdelhakim Sahbani, Ariel Salort,
"Maximum principles and moving planes method for the fractional p(x,·)-Laplacian",
arXiv:2404.01759 (v1), https://arxiv.org/abs/2404.01759.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2404.01759/README.md.
-/

public import Papers.arxiv_2404_01759.Defs
public import Papers.arxiv_2404_01759.OperatorRegularity
public import Papers.arxiv_2404_01759.MovingPlaneGeometry
public import Papers.arxiv_2404_01759.MaximumPrinciples

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Radial Symmetry of Positive Whole-Space Solutions on `ℝ^N`

This module formalizes Section 4, `Theorem 4.2` (`\label{th4}`) of Bahrouni–Sahbani–Salort,
*Maximum principles and moving planes method for the fractional `p(x, ·)`-Laplacian*
(`arXiv:2404.01759v1`):

If `(P₁)`–`(P₂)` hold and `u ∈ C^{1,1}_{loc}(ℝ^N) ∩ L_{s p(x,·)}` solves
`(-Δ)^s_{p(x,·)} u(x) = f(u(x))` on `ℝ^N` with `0 < u(x) < m`, `lim_{|x| → ∞} u(x) = 0`, and
`f'(t) ≤ 0` for `t ≤ 1`, then `u` is radially symmetric around some center `c ∈ ℝ^N`
(`exists_isRadiallySymmetricAround_of_wholeSpace_eq`).

## Main declarations

* `Papers.«arxiv-2404.01759».exists_isRadiallySymmetricAround_of_wholeSpace_eq`.

## Source correspondence

* `main.tex` (`arXiv:2404.01759v1`):
  * Section 4, Theorem `\ref{th4}` (lines 827–884):
    `exists_isRadiallySymmetricAround_of_wholeSpace_eq`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2404_01759

open Filter MeasureTheory Metric Set
open scoped InnerProductSpace Topology

/-! ### Section 4, Theorem 4.2 (`\label{th4}`): Radial Symmetry on `ℝ^N` -/

section WholeSpaceRadialSymmetry

variable {N : ℕ}

private theorem continuous_signedPow_of_two_lt {α : Type*} [TopologicalSpace α]
    {f g : α → ℝ} (hf : Continuous f) (hg : Continuous g) (hgt : ∀ x, 2 < f x) :
    Continuous fun x ↦ signedPow (f x) (g x) := by
  have heq : (fun x ↦ signedPow (f x) (g x)) = fun x ↦ |g x| ^ (f x - 2) * g x := by
    ext x
    rw [signedPow_def]
  rw [heq]
  exact (hg.abs.rpow (hf.sub continuous_const) fun x ↦ Or.inr (by dsimp; linarith [hgt x])).mul hg

private theorem wholeSpace_halfSpace_nonneg {s m : ℝ} {Q : ℝ → ℝ}
    {p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    (hp1 : IsVarExponentP1 s m p) (hp2 : IsRadialExponentP2 Q p)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} {f : ℝ → ℝ}
    (hu_reg : IsLocC11 u) (hu_tail : MemGlobalTailSpace s p u)
    (hu_range : ∀ x, u x ∈ Set.Ioo 0 m)
    (hu_decay : Tendsto u (Bornology.cobounded _) (𝓝 0))
    (hf_anti : AntitoneOn f (Set.Iic 1))
    (hu_sol : ∀ x, fracVarPLaplacian s p u x = f (u x))
    {ν : EuclideanSpace ℝ (Fin N)} (hν : ‖ν‖ = 1) (lam : ℝ) :
    ∀ x ∈ leftHalfSpaceDir ν lam, 0 ≤ antiSymmDiffDir ν lam u x := by
  have hu_bounds : ∀ z, u z ∈ Set.Icc 0 m := fun z ↦ ⟨(hu_range z).1.le, (hu_range z).2.le⟩
  by_contra hnot
  push Not at hnot
  obtain ⟨x₁, hx₁_half, hx₁_neg⟩ := hnot
  let w : EuclideanSpace ℝ (Fin N) → ℝ := antiSymmDiffDir ν lam u
  have hw_cont : Continuous w := (hu_reg.antiSymmDiffDir hν lam).continuous
  let η : ℝ := -w x₁
  have hη_pos : 0 < η := neg_pos.mpr hx₁_neg
  have href_cob : Tendsto (reflectDir ν lam) (Bornology.cobounded _) (Bornology.cobounded _) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    have hiso : ∀ x, ‖x - reflectDir ν lam 0‖ = ‖reflectDir ν lam x‖ := fun x ↦ by
      simpa [dist_eq_norm, reflectDir_involutive hν lam x, zero_sub, norm_neg] using
        (isometry_reflectDir hν lam).dist_eq (reflectDir ν lam x) 0
    have htri : Tendsto (fun x : EuclideanSpace ℝ (Fin N) ↦
        ‖x‖ - ‖reflectDir ν lam 0‖) (Bornology.cobounded _) atTop :=
      tendsto_atTop_add_const_right (Bornology.cobounded (EuclideanSpace ℝ (Fin N)))
        (-‖reflectDir ν lam 0‖)
        (tendsto_norm_atTop_iff_cobounded.mpr
          (tendsto_id : Tendsto id (Bornology.cobounded _) (Bornology.cobounded _)))
    refine tendsto_atTop_mono (fun x ↦ ?_) htri
    have hsub : ‖x‖ ≤ ‖reflectDir ν lam x‖ + ‖reflectDir ν lam 0‖ := by
      rw [← hiso]
      conv_lhs => rw [← sub_add_cancel x (reflectDir ν lam 0)]
      exact norm_add_le _ _
    linarith
  have hw_decay : Tendsto w (Bornology.cobounded _) (𝓝 0) := by
    have h1 : Tendsto (fun x ↦ u (reflectDir ν lam x)) (Bornology.cobounded _) (𝓝 0) :=
      hu_decay.comp href_cob
    have hsub : Tendsto (fun x ↦ u (reflectDir ν lam x) - u x) (Bornology.cobounded _) (𝓝 0) := by
      simpa only [sub_zero] using h1.sub hu_decay
    exact hsub
  have hex_R₀ : ∃ R₀ : ℝ, ∀ y : EuclideanSpace ℝ (Fin N), R₀ ≤ ‖y‖ → dist (w y) 0 < η / 2 := by
    by_contra hno
    push Not at hno
    choose y hy_norm hy_dist using fun k : ℕ ↦ hno (k : ℝ)
    have htend : Tendsto y atTop (Bornology.cobounded _) := by
      rw [← tendsto_norm_atTop_iff_cobounded]
      exact tendsto_atTop_mono hy_norm tendsto_natCast_atTop_atTop
    have hev : ∀ᶠ k in atTop, dist (w (y k)) 0 < η / 2 :=
      htend.eventually (Metric.tendsto_nhds.mp hw_decay (η / 2) (half_pos hη_pos))
    obtain ⟨k, hk⟩ := hev.exists
    linarith [hy_dist k]
  obtain ⟨R₀, hR₀⟩ := hex_R₀
  let R : ℝ := max (max R₀ 1) (‖x₁‖ + 1)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans (le_max_left _ _))
  let K : Set (EuclideanSpace ℝ (Fin N)) :=
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R ∩ {y | inner ℝ y ν ≤ lam}
  have hK_comp : IsCompact K := (isCompact_closedBall 0 R).inter_right
    (isClosed_le (continuous_id.inner continuous_const) continuous_const)
  have hx₁_mem_K : x₁ ∈ K := by
    refine ⟨?_, ((mem_leftHalfSpaceDir_iff ν lam x₁).mp hx₁_half).le⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)
  obtain ⟨x₀, hx₀_K, hx₀_min⟩ := hK_comp.exists_isMinOn ⟨x₁, hx₁_mem_K⟩ hw_cont.continuousOn
  have hx₀_lt : w x₀ < 0 := (hx₀_min hx₁_mem_K).trans_lt hx₁_neg
  have hx₀_ne_lam : inner ℝ x₀ ν ≠ lam := by
    intro heq
    have hz := antiSymmDiffDir_eq_zero_of_mem_splittingPlaneDir hν lam u
      ((mem_splittingPlaneDir_iff ν lam x₀).mpr heq)
    change w x₀ = 0 at hz
    linarith
  have hx₀_half : x₀ ∈ leftHalfSpaceDir ν lam :=
    (mem_leftHalfSpaceDir_iff ν lam x₀).mpr (lt_of_le_of_ne hx₀_K.2 hx₀_ne_lam)
  have hx₀_global_min : ∀ y ∈ leftHalfSpaceDir ν lam, w x₀ ≤ w y := by
    intro y hy
    by_cases hyK : y ∈ K
    · exact hx₀_min hyK
    · have hy_norm : R ≤ ‖y‖ := by
        by_contra hlt
        push Not at hlt
        exact hyK ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact hlt.le,
          ((mem_leftHalfSpaceDir_iff ν lam y).mp hy).le⟩
      have hy_R₀ : R₀ ≤ ‖y‖ := ((le_max_left _ _).trans (le_max_left _ _)).trans hy_norm
      have hwy_small := hR₀ y hy_R₀
      rw [Real.dist_eq, sub_zero, abs_lt] at hwy_small
      have hmin1 : w x₀ ≤ w x₁ := hx₀_min hx₁_mem_K
      have hx₀_le_negη : w x₀ ≤ -η := by dsimp [η]; linarith
      linarith [hwy_small.1]
  have hpde_ge : 0 ≤ fracVarPLaplacian s p (reflectedFunDir ν lam u) x₀ -
      fracVarPLaplacian s p u x₀ := by
    rw [fracVarPLaplacian_reflectedFunDir hp2 hν lam u x₀,
      hu_sol (reflectDir ν lam x₀), hu_sol x₀]
    have hle_u : u (reflectDir ν lam x₀) ≤ u x₀ := by
      change w x₀ < 0 at hx₀_lt
      simp only [w, antiSymmDiffDir_apply, reflectedFunDir_apply] at hx₀_lt
      linarith
    have hux₀_le1 : u x₀ ≤ 1 := ((hu_range x₀).2.trans hp1.m_lt_one).le
    have huxl_le1 : u (reflectDir ν lam x₀) ≤ 1 := hle_u.trans hux₀_le1
    linarith [hf_anti huxl_le1 hux₀_le1 hle_u]
  let d₀ : ℝ := lam - inner ℝ x₀ ν
  have hd₀_pos : 0 < d₀ := sub_pos.mpr ((mem_leftHalfSpaceDir_iff ν lam x₀).mp hx₀_half)
  let γ : ℝ → EuclideanSpace ℝ (Fin N) := fun t ↦ x₀ + t • ν
  have hγ_end : w (γ d₀) = 0 := by
    apply antiSymmDiffDir_eq_zero_of_mem_splittingPlaneDir hν lam u
    rw [mem_splittingPlaneDir_iff]
    dsimp [γ, d₀]
    rw [inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial,
      real_inner_self_eq_norm_sq, hν, one_pow, mul_one]
    ring
  have hγ_cont : Continuous (fun t ↦ w (γ t)) :=
    hw_cont.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hγ_lim : w x₀ / 2 < (fun t ↦ w (γ t)) d₀ := by
    change w x₀ / 2 < w (γ d₀)
    rw [hγ_end]
    linarith
  obtain ⟨δt, hδt_pos, hδt_nhds⟩ := Metric.nhds_basis_ball.mem_iff.mp
    ((hγ_cont.continuousAt (x := d₀)).eventually (Ioi_mem_nhds hγ_lim))
  let t₀ : ℝ := d₀ - min (d₀ / 2) (δt / 2)
  have ht₀_lt_d₀ : t₀ < d₀ := by
    have : 0 < min (d₀ / 2) (δt / 2) := lt_min (half_pos hd₀_pos) (half_pos hδt_pos)
    dsimp [t₀]; linarith
  let y₀ : EuclideanSpace ℝ (Fin N) := γ t₀
  have hy₀_half : y₀ ∈ leftHalfSpaceDir ν lam := by
    rw [mem_leftHalfSpaceDir_iff]
    dsimp [y₀, γ, d₀] at ht₀_lt_d₀ ⊢
    rw [inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial,
      real_inner_self_eq_norm_sq, hν, one_pow, mul_one]
    linarith
  have hy₀_gt : w x₀ < w y₀ := by
    have ht₀_mem : t₀ ∈ Metric.ball d₀ δt := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]
      have : min (d₀ / 2) (δt / 2) ≤ δt / 2 := min_le_right _ _
      dsimp [t₀]; linarith
    have hw_gt : w x₀ / 2 < w y₀ := hδt_nhds ht₀_mem
    linarith
  have hy₀_ne_x₀ : y₀ ≠ x₀ := fun h ↦ by rw [h] at hy₀_gt; linarith
  have hpair_neg : reflectedPairIntegrand s p u ν lam x₀ y₀ < 0 := by
    rw [reflectedPairIntegrand_eq hp2 hν lam u x₀ y₀]
    have hker : 0 < reflectedKernelDiff s p ν lam x₀ y₀ :=
      reflectedKernelDiff_pos hp1 hp2 hν lam hx₀_half hy₀_half hy₀_ne_x₀.symm
    have hdiff_lt : reflectedFunDir ν lam u x₀ - reflectedFunDir ν lam u y₀ < u x₀ - u y₀ := by
      simp only [w, antiSymmDiffDir_apply] at hy₀_gt
      linarith
    have hterm1 : reflectedKernelDiff s p ν lam x₀ y₀ *
        (signedPow (p (x₀, y₀)) (reflectedFunDir ν lam u x₀ - reflectedFunDir ν lam u y₀) -
          signedPow (p (x₀, y₀)) (u x₀ - u y₀)) < 0 :=
      mul_neg_of_pos_of_neg hker
        (sub_neg.mpr (strictMono_signedPow (one_lt_two.trans (hp1.two_lt (x₀, y₀))) hdiff_lt))
    have hp12 : p (x₀, y₀) ≤ p (x₀, reflectDir ν lam y₀) := by
      rw [hp2.eq_apply (x₀, y₀), hp2.eq_apply (x₀, reflectDir ν lam y₀)]
      exact hp2.monotoneOn (norm_nonneg _) (norm_nonneg _)
        (norm_sub_lt_norm_sub_reflectDir hν lam hx₀_half hy₀_half).le
    have huxl_le : reflectedFunDir ν lam u x₀ ≤ u x₀ := by
      simp only [w, antiSymmDiffDir_apply] at hx₀_lt; linarith
    have hsub_le : reflectedFunDir ν lam u x₀ - u x₀ ≤ reflectedFunDir ν lam u y₀ - u y₀ := by
      simpa only [w, antiSymmDiffDir_apply] using hx₀_global_min y₀ hy₀_half
    have hfour := fourTerm_signedPow_nonpos hp1.m_pos hp1.m_lt_one (hp1.two_lt (x₀, y₀))
      ((hp1.one_sub_inv_log_le).trans (hp1.expLowerBound_le (x₀, y₀))) hp12
      (hu_bounds x₀) (hu_bounds (reflectDir ν lam x₀))
      (hu_bounds y₀) (hu_bounds (reflectDir ν lam y₀)) huxl_le hsub_le
    have hterm2 :
        (signedPow (p (x₀, y₀)) (reflectedFunDir ν lam u x₀ - reflectedFunDir ν lam u y₀) -
            signedPow (p (x₀, y₀)) (u x₀ - u y₀) +
            signedPow (p (x₀, reflectDir ν lam y₀)) (reflectedFunDir ν lam u x₀ - u y₀) -
            signedPow (p (x₀, reflectDir ν lam y₀)) (u x₀ - reflectedFunDir ν lam u y₀)) /
          ‖x₀ - reflectDir ν lam y₀‖ ^ ((N : ℝ) + s * p (x₀, reflectDir ν lam y₀)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hfour (Real.rpow_nonneg (norm_nonneg _) _)
    linarith
  have hcont_pair : ContinuousAt (reflectedPairIntegrand s p u ν lam x₀) y₀ := by
    have href_cont : Continuous (reflectDir ν lam) := (isometry_reflectDir hν lam).continuous
    have hu_cont : Continuous u := hu_reg.continuous
    have hul_cont : Continuous (reflectedFunDir ν lam u) := hu_cont.comp href_cont
    have hp_id : Continuous (fun y : EuclideanSpace ℝ (Fin N) ↦ p (x₀, y)) :=
      hp1.continuous.comp (continuous_const.prodMk continuous_id)
    have hp_ref : Continuous (fun y : EuclideanSpace ℝ (Fin N) ↦ p (x₀, reflectDir ν lam y)) :=
      hp1.continuous.comp (continuous_const.prodMk href_cont)
    have hne_ref : x₀ ≠ reflectDir ν lam y₀ := by
      intro heq
      have hlt := norm_sub_lt_norm_sub_reflectDir hν lam hx₀_half hy₀_half
      rw [← heq, sub_self, norm_zero] at hlt
      exact not_lt_of_ge (norm_nonneg _) hlt
    have h1 : ContinuousAt (fun y ↦
        varPLaplacianIntegrand s p (reflectedFunDir ν lam u) x₀ y) y₀ := by
      simp only [varPLaplacianIntegrand_def]
      refine ContinuousAt.div ?_ ?_ ?_
      · exact (continuous_signedPow_of_two_lt hp_id (continuous_const.sub hul_cont)
          fun y ↦ hp1.two_lt (x₀, y)).continuousAt
      · exact (((continuous_const.sub continuous_id).norm.continuousAt (x := y₀)).rpow
          ((continuous_const.add (continuous_const.mul hp_id)).continuousAt (x := y₀))
          (Or.inl (norm_sub_pos_iff.mpr hy₀_ne_x₀.symm).ne'))
      · exact (Real.rpow_pos_of_pos (norm_sub_pos_iff.mpr hy₀_ne_x₀.symm) _).ne'
    have h2 : ContinuousAt (fun y ↦ varPLaplacianIntegrand s p u x₀ y) y₀ := by
      simp only [varPLaplacianIntegrand_def]
      refine ContinuousAt.div ?_ ?_ ?_
      · exact (continuous_signedPow_of_two_lt hp_id (continuous_const.sub hu_cont)
          fun y ↦ hp1.two_lt (x₀, y)).continuousAt
      · exact (((continuous_const.sub continuous_id).norm.continuousAt (x := y₀)).rpow
          ((continuous_const.add (continuous_const.mul hp_id)).continuousAt (x := y₀))
          (Or.inl (norm_sub_pos_iff.mpr hy₀_ne_x₀.symm).ne'))
      · exact (Real.rpow_pos_of_pos (norm_sub_pos_iff.mpr hy₀_ne_x₀.symm) _).ne'
    have h3 : ContinuousAt (fun y ↦
        varPLaplacianIntegrand s p (reflectedFunDir ν lam u) x₀ (reflectDir ν lam y)) y₀ := by
      simp only [varPLaplacianIntegrand_def]
      refine ContinuousAt.div ?_ ?_ ?_
      · exact (continuous_signedPow_of_two_lt hp_ref
          (continuous_const.sub (hul_cont.comp href_cont))
          fun y ↦ hp1.two_lt (x₀, reflectDir ν lam y)).continuousAt
      · exact (((continuous_const.sub href_cont).norm.continuousAt (x := y₀)).rpow
          ((continuous_const.add (continuous_const.mul hp_ref)).continuousAt (x := y₀))
          (Or.inl (norm_sub_pos_iff.mpr hne_ref).ne'))
      · exact (Real.rpow_pos_of_pos (norm_sub_pos_iff.mpr hne_ref) _).ne'
    have h4 : ContinuousAt (fun y ↦
        varPLaplacianIntegrand s p u x₀ (reflectDir ν lam y)) y₀ := by
      simp only [varPLaplacianIntegrand_def]
      refine ContinuousAt.div ?_ ?_ ?_
      · exact (continuous_signedPow_of_two_lt hp_ref
          (continuous_const.sub (hu_cont.comp href_cont))
          fun y ↦ hp1.two_lt (x₀, reflectDir ν lam y)).continuousAt
      · exact (((continuous_const.sub href_cont).norm.continuousAt (x := y₀)).rpow
          ((continuous_const.add (continuous_const.mul hp_ref)).continuousAt (x := y₀))
          (Or.inl (norm_sub_pos_iff.mpr hne_ref).ne'))
      · exact (Real.rpow_pos_of_pos (norm_sub_pos_iff.mpr hne_ref) _).ne'
    exact (h1.sub h2).add (h3.sub h4)
  let c : ℝ := (-reflectedPairIntegrand s p u ν lam x₀ y₀) / 2
  have hc_pos : 0 < c := half_pos (neg_pos.mpr hpair_neg)
  have hc_bound : reflectedPairIntegrand s p u ν lam x₀ y₀ < -c := by dsimp [c]; linarith
  obtain ⟨δ₁, hδ₁_pos, hδ₁_ball⟩ := Metric.nhds_basis_ball.mem_iff.mp
    (hcont_pair.eventually (Iic_mem_nhds hc_bound))
  have hH_open : IsOpen (leftHalfSpaceDir ν lam) := by
    have heq : leftHalfSpaceDir ν lam = (fun y ↦ inner ℝ y ν) ⁻¹' Iio lam := by
      ext y; simp [mem_leftHalfSpaceDir_iff]
    rw [heq]; exact isOpen_Iio.preimage (continuous_id.inner continuous_const)
  obtain ⟨δ₂, hδ₂_pos, hδ₂_ball⟩ := Metric.nhds_basis_ball.mem_iff.mp
    (hH_open.mem_nhds hy₀_half)
  let r : ℝ := min (min δ₁ δ₂) (‖x₀ - y₀‖ / 3)
  have hr_pos : 0 < r := lt_min (lt_min hδ₁_pos hδ₂_pos)
    (by have := norm_sub_pos_iff.mpr hy₀_ne_x₀.symm; linarith)
  have hball_sep : Disjoint (Metric.ball y₀ r) (Metric.ball x₀ r) := by
    rw [Set.disjoint_left]
    intro y hy1 hy2
    rw [Metric.mem_ball, dist_eq_norm] at hy1 hy2
    have htri : ‖x₀ - y₀‖ ≤ ‖y - x₀‖ + ‖y - y₀‖ := by
      have : x₀ - y₀ = (y - y₀) - (y - x₀) := by abel
      rw [this]
      exact (norm_sub_le _ _).trans (by rw [add_comm])
    have hr_le : r ≤ ‖x₀ - y₀‖ / 3 := min_le_right _ _
    have hpos : 0 < ‖x₀ - y₀‖ := norm_sub_pos_iff.mpr hy₀_ne_x₀.symm
    linarith
  have hdiff_le := fracVarPLaplacian_sub_le_neg_of_ball hp1 hp2 hν lam hu_reg hu_tail hu_bounds
    hx₀_half hx₀_lt.le hx₀_global_min hr_pos hc_pos
    (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) |>.trans hδ₂_ball)
    hball_sep
    (fun y hy ↦ hδ₁_ball
      (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hy))
  have hb_pos : 0 < volume.real (Metric.ball y₀ r) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume y₀ hr_pos).ne' measure_ball_lt_top.ne
  have hneg : -c * volume.real (Metric.ball y₀ r) < 0 := by nlinarith
  linarith [hpde_ge]

/-- **Theorem 4.2 (`\label{th4}`)**:
if `(P₁)`–`(P₂)` hold and `u ∈ C^{1,1}_{loc}(ℝ^N) ∩ L_{s p(x,·)}` solves
`(-Δ)^s_{p(x,·)} u(x) = f(u(x))` on `ℝ^N` with `0 < u(x) < m`, `lim_{|x| → ∞} u(x) = 0`, and
`f'(t) ≤ 0` for all `t ≤ 1`, then `u` is radially symmetric around some center `c ∈ ℝ^N`. -/
theorem exists_isRadiallySymmetricAround_of_wholeSpace_eq {s m : ℝ} {Q : ℝ → ℝ}
    {p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    (hp1 : IsVarExponentP1 s m p) (hp2 : IsRadialExponentP2 Q p)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} {f : ℝ → ℝ}
    (hu_reg : IsLocC11 u) (hu_tail : MemGlobalTailSpace s p u)
    (hu_range : ∀ x, u x ∈ Set.Ioo 0 m)
    (hu_decay : Tendsto u (Bornology.cobounded _) (𝓝 0))
    (hf_diff : Differentiable ℝ f)
    (hf_deriv : ∀ t ≤ 1, deriv f t ≤ 0)
    (hu_sol : ∀ x, fracVarPLaplacian s p u x = f (u x)) :
    ∃ c : EuclideanSpace ℝ (Fin N), IsRadiallySymmetricAround c u := by
  have hf_anti : AntitoneOn f (Set.Iic 1) :=
    antitoneOn_of_deriv_nonpos (convex_Iic 1) hf_diff.continuous.continuousOn
      hf_diff.differentiableOn (fun t ht ↦ hf_deriv t (interior_subset ht))
  refine exists_isRadiallySymmetricAround_of_all_directions
    (fun x ↦ (hu_range x).1) hu_decay fun ν hν ↦ ?_
  refine ⟨0, fun x ↦ ?_⟩
  have hneg_ν : ‖-ν‖ = 1 := by simp [norm_neg, hν]
  have hdir1 := wholeSpace_halfSpace_nonneg hp1 hp2 hu_reg hu_tail hu_range hu_decay
    hf_anti hu_sol hν 0
  have hdir2 := wholeSpace_halfSpace_nonneg hp1 hp2 hu_reg hu_tail hu_range hu_decay
    hf_anti hu_sol hneg_ν 0
  rcases lt_trichotomy (inner ℝ x ν) 0 with hlt | heq | hgt
  · have hx1 : x ∈ leftHalfSpaceDir ν 0 := (mem_leftHalfSpaceDir_iff ν 0 x).mpr hlt
    have hx_ref : reflectDir ν 0 x ∈ leftHalfSpaceDir (-ν) 0 := by
      rw [mem_leftHalfSpaceDir_iff, inner_neg_right, inner_reflectDir_left hν 0]
      linarith
    have h1 := hdir1 x hx1
    have h2 := hdir2 (reflectDir ν 0 x) hx_ref
    have href_neg : reflectDir (-ν) 0 (reflectDir ν 0 x) = x := by
      ext i
      rw [reflectDir_def, inner_neg_right, inner_reflectDir_left hν 0]
      simp only [reflectDir_def, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    simp only [antiSymmDiffDir_apply, reflectedFunDir_apply, href_neg] at h1 h2 ⊢
    linarith
  · have hplane : x ∈ splittingPlaneDir ν 0 := (mem_splittingPlaneDir_iff ν 0 x).mpr heq
    have hz := antiSymmDiffDir_eq_zero_of_mem_splittingPlaneDir hν 0 u hplane
    simp only [antiSymmDiffDir_apply, reflectedFunDir_apply] at hz ⊢
    linarith
  · have hx2 : x ∈ leftHalfSpaceDir (-ν) 0 := by
      rw [mem_leftHalfSpaceDir_iff, inner_neg_right]
      linarith
    have h2 := hdir2 x hx2
    have href_neg : reflectDir (-ν) 0 x = reflectDir ν 0 x := by
      ext i
      simp only [reflectDir_def, inner_neg_right, PiLp.add_apply, PiLp.neg_apply,
        PiLp.smul_apply, smul_eq_mul]
      ring
    have hx_ref : reflectDir ν 0 x ∈ leftHalfSpaceDir ν 0 := by
      rw [mem_leftHalfSpaceDir_iff, inner_reflectDir_left hν 0]
      linarith
    have h1 := hdir1 (reflectDir ν 0 x) hx_ref
    simp only [antiSymmDiffDir_apply, reflectedFunDir_apply, href_neg,
      reflectDir_reflectDir hν 0] at h1 h2 ⊢
    linarith

end WholeSpaceRadialSymmetry

end Papers.arxiv_2404_01759
