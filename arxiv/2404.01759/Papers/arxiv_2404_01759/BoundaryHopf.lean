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
public import Mathlib.Order.LiminfLimsup

/-!
# Antisymmetric Maximum Principle and Boundary Hopf Estimate

This module formalizes Section 3, `Theorem 3.2` (`\label{th2b}`) and `Theorem 3.3` (`\label{le1}`)
of Bahrouni–Sahbani–Salort, *Maximum principles and moving planes method for the fractional
`p(x, ·)`-Laplacian* (`arXiv:2404.01759v1`):

1. **Antisymmetric Strong Maximum Principle (`Theorem 3.2`, `\label{th2b}`)**:
   both in general unit directions `ν` on bounded open subsets `Ω ⊆ H_{ν,λ}`
   (`antiSymmStrongMaxPrincipleDir`) and specialized to `Ω_λ = H_λ ∩ B_1(0)`
   (`antiSymmStrongMaxPrinciple_ball`).
2. **Hopf-type boundary estimate (`Theorem 3.3`, `\label{le1}`)**:
   quantitative negative upper bound and negative `limsup` for the rescaled operator difference
   `((-Δ)^s_{p(x^k,·)} u_{λ_k}(x^k) - (-Δ)^s_{p(x^k,·)} u(x^k)) / δ_k` along sequences
   `x^k ∈ H_{λ_k}` approaching `x⁰ ∈ T_{λ_0}` (`boundaryHopfEstimateDir`,
   `boundaryHopfEstimateDir_limsup_neg`, `boundaryHopfEstimate`,
   `boundaryHopfEstimate_limsup_neg`).

## Main declarations

* `Papers.«arxiv-2404.01759».antiSymmStrongMaxPrincipleDir`,
  `Papers.«arxiv-2404.01759».antiSymmStrongMaxPrinciple_ball`.
* `Papers.«arxiv-2404.01759».boundaryHopfEstimateDir`,
  `Papers.«arxiv-2404.01759».boundaryHopfEstimateDir_limsup_neg`,
  `Papers.«arxiv-2404.01759».boundaryHopfEstimate`,
  `Papers.«arxiv-2404.01759».boundaryHopfEstimate_limsup_neg`.

## Source correspondence

* `main.tex` (`arXiv:2404.01759v1`):
  * Section 3, Theorem `\ref{th2b}` (lines 425–446, 473–583):
    `antiSymmStrongMaxPrincipleDir`, `antiSymmStrongMaxPrinciple_ball`.
  * Section 3, Theorem `\ref{le1}` (lines 588–650):
    `boundaryHopfEstimateDir`, `boundaryHopfEstimateDir_limsup_neg`,
    `boundaryHopfEstimate`, `boundaryHopfEstimate_limsup_neg`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2404_01759

open Filter MeasureTheory Metric Set
open scoped InnerProductSpace Topology

/-! ### Continuity and Uniform Lower-Bound Helpers -/

section ContinuityHelpers

private theorem continuous_signedPow_of_two_lt {α : Type*} [TopologicalSpace α]
    {f g : α → ℝ} (hf : Continuous f) (hg : Continuous g) (hgt : ∀ x, 2 < f x) :
    Continuous fun x ↦ signedPow (f x) (g x) := by
  have heq : (fun x ↦ signedPow (f x) (g x)) = fun x ↦ |g x| ^ (f x - 2) * g x := by
    ext x
    rw [signedPow_def]
  rw [heq]
  exact (hg.abs.rpow (hf.sub continuous_const) fun x ↦
    Or.inr (by simp only [Pi.sub_apply]; linarith [hgt x])).mul hg

end ContinuityHelpers

/-! ### Section 3, Theorem 3.2 (`\label{th2b}`): Antisymmetric Strong Maximum Principle -/

section AntiSymmMaxPrinciple

variable {N : ℕ}

private theorem antiSymmDiffDir_eq_zero_of_exists_zero {s m : ℝ} {Q : ℝ → ℝ}
    {p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    (hp1 : IsVarExponentP1 s m p) (hp2 : IsRadialExponentP2 Q p)
    {ν : EuclideanSpace ℝ (Fin N)} (hν : ‖ν‖ = 1) (lam : ℝ)
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_reg : IsLocC11 u) (hu_tail : MemGlobalTailSpace s p u)
    (hu_bounds : ∀ z, u z ∈ Set.Icc 0 m)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ_sub : Ω ⊆ leftHalfSpaceDir ν lam)
    (hsub : ∀ x ∈ Ω,
      0 ≤ fracVarPLaplacian s p (reflectedFunDir ν lam u) x - fracVarPLaplacian s p u x)
    (hhalf_nonneg : ∀ x ∈ leftHalfSpaceDir ν lam, 0 ≤ antiSymmDiffDir ν lam u x)
    {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀_mem : x₀ ∈ Ω)
    (hx₀_zero : antiSymmDiffDir ν lam u x₀ = 0) :
    ∀ y : EuclideanSpace ℝ (Fin N), antiSymmDiffDir ν lam u y = 0 := by
  by_contra hnot
  push Not at hnot
  obtain ⟨y₁, hy₁_ne⟩ := hnot
  have hy₀_ex : ∃ y₀ ∈ leftHalfSpaceDir ν lam, 0 < antiSymmDiffDir ν lam u y₀ := by
    by_cases hy₁_mem : y₁ ∈ leftHalfSpaceDir ν lam
    · exact ⟨y₁, hy₁_mem, lt_of_le_of_ne (hhalf_nonneg y₁ hy₁_mem) (Ne.symm hy₁_ne)⟩
    · have hy₁_not_plane : y₁ ∉ splittingPlaneDir ν lam := fun hp ↦
        hy₁_ne (antiSymmDiffDir_eq_zero_of_mem_splittingPlaneDir hν lam u hp)
      have hy₁_gt : lam < inner ℝ y₁ ν := by
        rw [mem_leftHalfSpaceDir_iff, not_lt] at hy₁_mem
        rw [mem_splittingPlaneDir_iff] at hy₁_not_plane
        exact lt_of_le_of_ne hy₁_mem (Ne.symm hy₁_not_plane)
      have href_mem : reflectDir ν lam y₁ ∈ leftHalfSpaceDir ν lam := by
        rw [mem_leftHalfSpaceDir_iff, inner_reflectDir_left hν lam]
        linarith
      have href_ne : antiSymmDiffDir ν lam u (reflectDir ν lam y₁) ≠ 0 := by
        rw [antiSymmDiffDir_reflectDir hν lam]
        exact neg_ne_zero.mpr hy₁_ne
      exact ⟨reflectDir ν lam y₁, href_mem,
        lt_of_le_of_ne (hhalf_nonneg _ href_mem) (Ne.symm href_ne)⟩
  obtain ⟨y₀, hy₀_mem, hy₀_pos⟩ := hy₀_ex
  have hx₀_half : x₀ ∈ leftHalfSpaceDir ν lam := hΩ_sub hx₀_mem
  have hy₀_ne_x₀ : y₀ ≠ x₀ := fun h ↦ by subst h; linarith
  have hpair_neg : reflectedPairIntegrand s p u ν lam x₀ y₀ < 0 := by
    rw [reflectedPairIntegrand_eq hp2 hν lam u x₀ y₀]
    have hker : 0 < reflectedKernelDiff s p ν lam x₀ y₀ :=
      reflectedKernelDiff_pos hp1 hp2 hν lam hx₀_half hy₀_mem hy₀_ne_x₀.symm
    have hdiff_lt : reflectedFunDir ν lam u x₀ - reflectedFunDir ν lam u y₀ < u x₀ - u y₀ := by
      simp only [antiSymmDiffDir_apply] at hx₀_zero hy₀_pos
      linarith
    have hpow_neg :
        signedPow (p (x₀, y₀)) (reflectedFunDir ν lam u x₀ - reflectedFunDir ν lam u y₀) -
          signedPow (p (x₀, y₀)) (u x₀ - u y₀) < 0 :=
      sub_neg.mpr (strictMono_signedPow (one_lt_two.trans (hp1.two_lt (x₀, y₀))) hdiff_lt)
    have hterm1 : reflectedKernelDiff s p ν lam x₀ y₀ *
        (signedPow (p (x₀, y₀)) (reflectedFunDir ν lam u x₀ - reflectedFunDir ν lam u y₀) -
          signedPow (p (x₀, y₀)) (u x₀ - u y₀)) < 0 :=
      mul_neg_of_pos_of_neg hker hpow_neg
    have hp12 : p (x₀, y₀) ≤ p (x₀, reflectDir ν lam y₀) := by
      rw [hp2.eq_apply (x₀, y₀), hp2.eq_apply (x₀, reflectDir ν lam y₀)]
      exact hp2.monotoneOn (norm_nonneg _) (norm_nonneg _)
        (norm_sub_lt_norm_sub_reflectDir hν lam hx₀_half hy₀_mem).le
    have huxl_le : reflectedFunDir ν lam u x₀ ≤ u x₀ := by
      simp only [antiSymmDiffDir_apply] at hx₀_zero; linarith
    have hsub_le : reflectedFunDir ν lam u x₀ - u x₀ ≤ reflectedFunDir ν lam u y₀ - u y₀ := by
      simp only [antiSymmDiffDir_apply] at hx₀_zero hy₀_pos; linarith
    have hfour : signedPow (p (x₀, y₀)) (reflectedFunDir ν lam u x₀ - reflectedFunDir ν lam u y₀) -
        signedPow (p (x₀, y₀)) (u x₀ - u y₀) +
        signedPow (p (x₀, reflectDir ν lam y₀)) (reflectedFunDir ν lam u x₀ - u y₀) -
        signedPow (p (x₀, reflectDir ν lam y₀)) (u x₀ - reflectedFunDir ν lam u y₀) ≤ 0 :=
      fourTerm_signedPow_nonpos hp1.m_pos hp1.m_lt_one (hp1.two_lt (x₀, y₀))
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
    have hne_ref : x₀ ≠ reflectDir ν lam y₀ := by
      intro heq
      have hlt := norm_sub_lt_norm_sub_reflectDir hν lam hx₀_half hy₀_mem
      rw [← heq, sub_self, norm_zero] at hlt
      exact not_lt_of_ge (norm_nonneg _) hlt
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
    (hH_open.mem_nhds hy₀_mem)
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
    hx₀_half (by linarith) (fun y hy ↦ by linarith [hhalf_nonneg y hy])
    hr_pos hc_pos
    (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) |>.trans hδ₂_ball)
    hball_sep
    (fun y hy ↦ hδ₁_ball
      (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hy))
  have hb_pos : 0 < volume.real (Metric.ball y₀ r) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume y₀ hr_pos).ne' measure_ball_lt_top.ne
  have hneg : -c * volume.real (Metric.ball y₀ r) < 0 := by nlinarith
  linarith [hsub x₀ hx₀_mem]

/-- **Theorem 3.2 (`\label{th2b}`), directional formulation**:
if `Ω` is a bounded open subset of the open half-space `H_{ν,λ}` (`‖ν‖ = 1`), `(P₁)`–`(P₂)` hold,
`u ∈ C^{1,1}_{loc}(ℝ^N) ∩ L_{s p(x,·)}` takes values in `[0, m]`, and
`(-Δ)^s_{p(x,·)} u_λ(x) - (-Δ)^s_{p(x,·)} u(x) ≥ 0` on `Ω` with `w_λ(x) ≥ 0` on `H_{ν,λ} \ Ω`,
then `w_λ(x) ≥ 0` for all `x ∈ H_{ν,λ}`, and if `w_λ(x⁰) = 0` at some `x⁰ ∈ Ω`, then
`w_λ(y) = 0` for all `y ∈ ℝ^N` (and hence a.e. in `ℝ^N`). -/
theorem antiSymmStrongMaxPrincipleDir {s m : ℝ} {Q : ℝ → ℝ}
    {p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} {ν : EuclideanSpace ℝ (Fin N)} (hν : ‖ν‖ = 1) (lam : ℝ)
    {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hp1 : IsVarExponentP1 s m p) (hp2 : IsRadialExponentP2 Q p)
    (hu_reg : IsLocC11 u) (hu_tail : MemGlobalTailSpace s p u)
    (hu_bounds : ∀ z, u z ∈ Set.Icc 0 m)
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_sub : Ω ⊆ leftHalfSpaceDir ν lam)
    (hsub : ∀ x ∈ Ω,
      0 ≤ fracVarPLaplacian s p (reflectedFunDir ν lam u) x - fracVarPLaplacian s p u x)
    (hout : ∀ x ∈ leftHalfSpaceDir ν lam \ Ω, 0 ≤ antiSymmDiffDir ν lam u x) :
    (∀ x ∈ leftHalfSpaceDir ν lam, 0 ≤ antiSymmDiffDir ν lam u x) ∧
      ((∃ x ∈ Ω, antiSymmDiffDir ν lam u x = 0) → antiSymmDiffDir ν lam u =ᵐ[volume] 0) := by
  have _ := hΩ_open
  have hhalf_nonneg : ∀ x ∈ leftHalfSpaceDir ν lam, 0 ≤ antiSymmDiffDir ν lam u x := by
    by_contra hnot
    push Not at hnot
    obtain ⟨x₁, hx₁_half, hx₁_neg⟩ := hnot
    have hx₁_mem : x₁ ∈ Ω := by
      by_contra hx₁_not
      linarith [hout x₁ ⟨hx₁_half, hx₁_not⟩]
    let w : EuclideanSpace ℝ (Fin N) → ℝ := antiSymmDiffDir ν lam u
    have hw_cont : Continuous w := (hu_reg.antiSymmDiffDir hν lam).continuous
    obtain ⟨x₀, hx₀_cl, hx₀_min⟩ :=
      hΩ_bdd.isCompact_closure.exists_isMinOn ⟨x₁, subset_closure hx₁_mem⟩ hw_cont.continuousOn
    have hx₀_lt : w x₀ < 0 := (hx₀_min (subset_closure hx₁_mem)).trans_lt hx₁_neg
    have hcl_sub : closure Ω ⊆ {y | inner ℝ y ν ≤ lam} := by
      have hclosed : IsClosed {y : EuclideanSpace ℝ (Fin N) | inner ℝ y ν ≤ lam} :=
        isClosed_le (continuous_id.inner continuous_const) continuous_const
      refine hclosed.closure_subset_iff.mpr fun y hy ↦ ?_
      exact ((mem_leftHalfSpaceDir_iff ν lam y).mp (hΩ_sub hy)).le
    have hx₀_le_lam : inner ℝ x₀ ν ≤ lam := hcl_sub hx₀_cl
    have hx₀_ne_lam : inner ℝ x₀ ν ≠ lam := by
      intro heq
      have hz := antiSymmDiffDir_eq_zero_of_mem_splittingPlaneDir hν lam u
        ((mem_splittingPlaneDir_iff ν lam x₀).mpr heq)
      change w x₀ = 0 at hz
      linarith
    have hx₀_half : x₀ ∈ leftHalfSpaceDir ν lam :=
      (mem_leftHalfSpaceDir_iff ν lam x₀).mpr (lt_of_le_of_ne hx₀_le_lam hx₀_ne_lam)
    have hx₀_mem : x₀ ∈ Ω := by
      by_contra hx₀_not
      linarith [hout x₀ ⟨hx₀_half, hx₀_not⟩]
    have hx₀_global_min : ∀ y ∈ leftHalfSpaceDir ν lam, w x₀ ≤ w y := by
      intro y hy
      by_cases hy_cl : y ∈ closure Ω
      · exact hx₀_min hy_cl
      · have hy_not : y ∉ Ω := fun h ↦ hy_cl (subset_closure h)
        linarith [hout y ⟨hy, hy_not⟩]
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
    have ht₀_pos : 0 < t₀ := by dsimp [t₀]; linarith [min_le_left (d₀ / 2) (δt / 2)]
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
      have hpow_neg :
          signedPow (p (x₀, y₀)) (reflectedFunDir ν lam u x₀ - reflectedFunDir ν lam u y₀) -
            signedPow (p (x₀, y₀)) (u x₀ - u y₀) < 0 :=
        sub_neg.mpr (strictMono_signedPow (one_lt_two.trans (hp1.two_lt (x₀, y₀))) hdiff_lt)
      have hterm1 : reflectedKernelDiff s p ν lam x₀ y₀ *
          (signedPow (p (x₀, y₀)) (reflectedFunDir ν lam u x₀ - reflectedFunDir ν lam u y₀) -
            signedPow (p (x₀, y₀)) (u x₀ - u y₀)) < 0 :=
        mul_neg_of_pos_of_neg hker hpow_neg
      have hp12 : p (x₀, y₀) ≤ p (x₀, reflectDir ν lam y₀) := by
        rw [hp2.eq_apply (x₀, y₀), hp2.eq_apply (x₀, reflectDir ν lam y₀)]
        exact hp2.monotoneOn (norm_nonneg _) (norm_nonneg _)
          (norm_sub_lt_norm_sub_reflectDir hν lam hx₀_half hy₀_half).le
      have huxl_le : reflectedFunDir ν lam u x₀ ≤ u x₀ := by
        simp only [w, antiSymmDiffDir_apply] at hx₀_lt; linarith
      have hsub_le : reflectedFunDir ν lam u x₀ - u x₀ ≤ reflectedFunDir ν lam u y₀ - u y₀ := by
        simpa only [w, antiSymmDiffDir_apply] using hx₀_global_min y₀ hy₀_half
      have hfour :
          signedPow (p (x₀, y₀)) (reflectedFunDir ν lam u x₀ - reflectedFunDir ν lam u y₀) -
            signedPow (p (x₀, y₀)) (u x₀ - u y₀) +
            signedPow (p (x₀, reflectDir ν lam y₀)) (reflectedFunDir ν lam u x₀ - u y₀) -
            signedPow (p (x₀, reflectDir ν lam y₀)) (u x₀ - reflectedFunDir ν lam u y₀) ≤ 0 :=
        fourTerm_signedPow_nonpos hp1.m_pos hp1.m_lt_one (hp1.two_lt (x₀, y₀))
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
      hx₀_half (by linarith) hx₀_global_min
      hr_pos hc_pos
      (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) |>.trans hδ₂_ball)
      hball_sep
      (fun y hy ↦ hδ₁_ball
        (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hy))
    have hb_pos : 0 < volume.real (Metric.ball y₀ r) :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume y₀ hr_pos).ne' measure_ball_lt_top.ne
    have hneg : -c * volume.real (Metric.ball y₀ r) < 0 := by nlinarith
    linarith [hsub x₀ hx₀_mem]
  refine ⟨hhalf_nonneg, ?_⟩
  rintro ⟨x₀, hx₀_mem, hx₀_zero⟩
  exact Eventually.of_forall
    (antiSymmDiffDir_eq_zero_of_exists_zero hp1 hp2 hν lam hu_reg hu_tail hu_bounds
      hΩ_sub hsub hhalf_nonneg hx₀_mem hx₀_zero)

/-- **Theorem 3.2 (`\label{th2b}`)** on `Ω_λ = H_λ ∩ B_1(0)`:
if `(P₁)`–`(P₂)` hold, `u ∈ C^{1,1}_{loc}(ℝ^N) ∩ L_{s p(x,·)}` takes values in `[0, m]`,
`(-Δ)^s_{p(x,·)} u_λ(x) - (-Δ)^s_{p(x,·)} u(x) ≥ 0` in `B_1(0)`, and `w_λ(x) ≥ 0` in
`H_λ \ B_1(0)`, then `w_λ(x) ≥ 0` for all `x ∈ H_λ`, and if `w_λ(x) = 0` at some point in
`Ω_λ`, then `w_λ = 0` a.e. in `ℝ^N`. -/
theorem antiSymmStrongMaxPrinciple_ball [NeZero N] {s m : ℝ} {Q : ℝ → ℝ}
    {p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (lam : ℝ)
    (hp1 : IsVarExponentP1 s m p) (hp2 : IsRadialExponentP2 Q p)
    (hu_reg : IsLocC11 u) (hu_tail : MemGlobalTailSpace s p u)
    (hu_bounds : ∀ z, u z ∈ Set.Icc 0 m)
    (hsub : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
      0 ≤ fracVarPLaplacian s p (reflectedFun lam u) x - fracVarPLaplacian s p u x)
    (hout : ∀ x ∈ leftHalfSpace lam \ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
      0 ≤ antiSymmDiff lam u x) :
    (∀ x ∈ leftHalfSpace lam, 0 ≤ antiSymmDiff lam u x) ∧
      ((∃ x ∈ leftHalfSpace lam ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
        antiSymmDiff lam u x = 0) → antiSymmDiff lam u =ᵐ[volume] 0) := by
  let e₀ : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single (0 : Fin N) (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin N)).norm_eq_one 0
  have hinner : ∀ x : EuclideanSpace ℝ (Fin N), inner ℝ x e₀ = x 0 := fun x ↦ by
    simpa [e₀] using EuclideanSpace.inner_single_right (0 : Fin N) (1 : ℝ) x
  have hH_eq : leftHalfSpace (N := N) lam = leftHalfSpaceDir e₀ lam := by
    ext x
    rw [mem_leftHalfSpace_iff, mem_leftHalfSpaceDir_iff, hinner]
  have href_eq : reflectedFun lam u = reflectedFunDir e₀ lam u := by
    ext x
    simp [reflectedFun_apply, reflectedFunDir_apply, reflectCoord_def, e₀]
  have hw_eq : antiSymmDiff lam u = antiSymmDiffDir e₀ lam u := by
    ext x
    simp [antiSymmDiff_apply, antiSymmDiffDir_apply, reflectedFun_apply, reflectedFunDir_apply,
      reflectCoord_def, e₀]
  rw [hH_eq, hw_eq] at hout ⊢
  have hH_open : IsOpen (leftHalfSpaceDir e₀ lam) := by
    have heq : leftHalfSpaceDir e₀ lam = (fun x ↦ inner ℝ x e₀) ⁻¹' Iio lam := by
      ext x; simp [mem_leftHalfSpaceDir_iff]
    rw [heq]; exact isOpen_Iio.preimage (continuous_id.inner continuous_const)
  have hΩ_open : IsOpen (leftHalfSpaceDir e₀ lam ∩ Metric.ball 0 1) :=
    hH_open.inter Metric.isOpen_ball
  have hΩ_bdd : Bornology.IsBounded (leftHalfSpaceDir e₀ lam ∩ Metric.ball 0 1) :=
    Metric.isBounded_ball.subset Set.inter_subset_right
  have hΩ_sub : leftHalfSpaceDir e₀ lam ∩ Metric.ball 0 1 ⊆ leftHalfSpaceDir e₀ lam :=
    Set.inter_subset_left
  exact antiSymmStrongMaxPrincipleDir he₀ lam hp1 hp2 hu_reg hu_tail hu_bounds
    hΩ_open hΩ_bdd hΩ_sub (fun x hx ↦ by rw [← href_eq]; exact hsub x hx.2)
    (fun x hx ↦ hout x ⟨hx.1, fun hb ↦ hx.2 ⟨hx.1, hb⟩⟩)

end AntiSymmMaxPrinciple

/-! ### Section 3, Theorem 3.3 (`\label{le1}`): Boundary Hopf Estimate -/

section BoundaryHopfEstimate

variable {N : ℕ}

private theorem eventually_rescaled_kernel_div_dist_ge_ball {s m : ℝ} {Q : ℝ → ℝ}
    {p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    (hp1 : IsVarExponentP1 s m p) (hp2 : IsRadialExponentP2 Q p)
    {ν : EuclideanSpace ℝ (Fin N)} (hν : ‖ν‖ = 1)
    {lam_seq : ℕ → ℝ} {lam₀ : ℝ} (hlam_lim : Tendsto lam_seq atTop (𝓝 lam₀))
    {x_seq : ℕ → EuclideanSpace ℝ (Fin N)} {x₀ : EuclideanSpace ℝ (Fin N)}
    (hx_lim : Tendsto x_seq atTop (𝓝 x₀))
    (hx₀_mem : x₀ ∈ splittingPlaneDir ν lam₀)
    (hx_mem : ∀ k, x_seq k ∈ leftHalfSpaceDir ν (lam_seq k))
    {y₀ : EuclideanSpace ℝ (Fin N)} (hy₀_mem : y₀ ∈ leftHalfSpaceDir ν lam₀) :
    ∃ r > 0, ∃ c > 0, ∀ᶠ k in atTop, ∀ y ∈ Metric.ball y₀ r,
      c ≤ reflectedKernelDiff s p ν (lam_seq k) (x_seq k) y /
        (lam_seq k - inner ℝ (x_seq k) ν) := by
  have hx₀_in : inner ℝ x₀ ν = lam₀ := (mem_splittingPlaneDir_iff ν lam₀ x₀).mp hx₀_mem
  have hy₀_in : inner ℝ y₀ ν < lam₀ := (mem_leftHalfSpaceDir_iff ν lam₀ y₀).mp hy₀_mem
  have hx₀_ne_y₀ : x₀ ≠ y₀ := by
    intro h
    rw [h] at hx₀_in
    linarith
  have hd0_pos : 0 < ‖x₀ - y₀‖ := norm_sub_pos_iff.mpr hx₀_ne_y₀
  have hnorm_ref0 : ‖x₀ - reflectDir ν lam₀ y₀‖ = ‖x₀ - y₀‖ := by
    have hsq := norm_sub_reflectDir_sq_sub hν lam₀ x₀ y₀
    rw [hx₀_in, sub_self, mul_zero, zero_mul, sub_eq_zero] at hsq
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  let K_lb : ℝ × EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ := fun q ↦
    4 * (N : ℝ) * (q.1 - inner ℝ q.2.2 ν) /
      (‖q.2.1 - q.2.2‖ ^ (s * Q ‖q.2.1 - q.2.2‖) *
        ‖q.2.1 - reflectDir ν q.1 q.2.2‖ ^ (N + 1) *
        (‖q.2.1 - q.2.2‖ + ‖q.2.1 - reflectDir ν q.1 q.2.2‖))
  have hK0_pos : 0 < K_lb (lam₀, x₀, y₀) := by
    dsimp [K_lb]
    rw [hnorm_ref0]
    have hN : (0 : ℝ) < N := Nat.cast_pos.mpr hp1.dim_pos
    have hdy : 0 < lam₀ - inner ℝ y₀ ν := sub_pos.mpr hy₀_in
    positivity
  have hK_cont : ContinuousAt K_lb (lam₀, x₀, y₀) := by
    have href : Continuous (fun z : ℝ × EuclideanSpace ℝ (Fin N) ↦ reflectDir ν z.1 z.2) := by
      simp only [reflectDir_def]
      exact continuous_snd.add
        ((continuous_const.mul (continuous_fst.sub
          (continuous_snd.inner continuous_const))).smul continuous_const)
    have hr1 : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
        ‖q.2.1 - q.2.2‖) :=
      (continuous_snd.fst.sub continuous_snd.snd).norm
    have hr2 : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
        ‖q.2.1 - reflectDir ν q.1 q.2.2‖) :=
      (continuous_snd.fst.sub (href.comp (continuous_fst.prodMk continuous_snd.snd))).norm
    have hQ_at : ContinuousAt (fun q : ℝ × EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
        s * Q ‖q.2.1 - q.2.2‖) (lam₀, x₀, y₀) := by
      have h1 : ContinuousAt (fun r : ℝ ↦ Q r) ‖x₀ - y₀‖ :=
        hp2.continuousOn.continuousAt (Ici_mem_nhds hd0_pos)
      have h2 : ContinuousAt (fun q : ℝ × EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
          Q ‖q.2.1 - q.2.2‖) (lam₀, x₀, y₀) :=
        ContinuousAt.comp (g := fun r : ℝ ↦ Q r)
          (f := fun q : ℝ × EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦ ‖q.2.1 - q.2.2‖)
          h1 (hr1.continuousAt (x := (lam₀, x₀, y₀)))
      exact h2.const_mul s
    have hrpow_at : ContinuousAt (fun q : ℝ × EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
        ‖q.2.1 - q.2.2‖ ^ (s * Q ‖q.2.1 - q.2.2‖)) (lam₀, x₀, y₀) :=
      (hr1.continuousAt (x := (lam₀, x₀, y₀))).rpow hQ_at (Or.inl hd0_pos.ne')
    have hnum_cont : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
        4 * (N : ℝ) * (q.1 - inner ℝ q.2.2 ν)) :=
      continuous_const.mul (continuous_fst.sub (continuous_snd.snd.inner continuous_const))
    have hden_at : ContinuousAt (fun q : ℝ × EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
        ‖q.2.1 - q.2.2‖ ^ (s * Q ‖q.2.1 - q.2.2‖) *
          ‖q.2.1 - reflectDir ν q.1 q.2.2‖ ^ (N + 1) *
          (‖q.2.1 - q.2.2‖ + ‖q.2.1 - reflectDir ν q.1 q.2.2‖)) (lam₀, x₀, y₀) :=
      (hrpow_at.mul ((hr2.pow (N + 1)).continuousAt (x := (lam₀, x₀, y₀)))).mul
        ((hr1.add hr2).continuousAt (x := (lam₀, x₀, y₀)))
    have hden0_ne : ‖x₀ - y₀‖ ^ (s * Q ‖x₀ - y₀‖) *
        ‖x₀ - reflectDir ν lam₀ y₀‖ ^ (N + 1) *
        (‖x₀ - y₀‖ + ‖x₀ - reflectDir ν lam₀ y₀‖) ≠ 0 := by
      rw [hnorm_ref0]
      positivity
    exact (hnum_cont.continuousAt (x := (lam₀, x₀, y₀))).div hden_at hden0_ne
  let c : ℝ := K_lb (lam₀, x₀, y₀) / 2
  have hc_pos : 0 < c := half_pos hK0_pos
  have hc_lt : c < K_lb (lam₀, x₀, y₀) := half_lt_self hK0_pos
  obtain ⟨δ, hδ_pos, hδ_nhds⟩ := Metric.nhds_basis_ball.mem_iff.mp
    (hK_cont.eventually (Ici_mem_nhds hc_lt))
  let d_y : ℝ := lam₀ - inner ℝ y₀ ν
  have hd_y_pos : 0 < d_y := sub_pos.mpr hy₀_in
  let r : ℝ := min (δ / 2) (min (d_y / 3) (‖x₀ - y₀‖ / 3))
  have hr_pos : 0 < r := lt_min (half_pos hδ_pos) (lt_min (by linarith) (by linarith))
  refine ⟨r, hr_pos, c, hc_pos, ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp hlam_lim r hr_pos,
    Metric.tendsto_nhds.mp hx_lim r hr_pos] with k hk_lam hk_x y hy
  have hmem : (lam_seq k, x_seq k, y) ∈ Metric.ball (lam₀, x₀, y₀) δ := by
    rw [Metric.mem_ball] at hy ⊢
    rw [Prod.dist_eq, Prod.dist_eq]
    have hr_lt_δ : r < δ := (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
    exact max_lt (hk_lam.trans hr_lt_δ) (max_lt (hk_x.trans hr_lt_δ) (hy.trans hr_lt_δ))
  have hy_half : y ∈ leftHalfSpaceDir ν (lam_seq k) := by
    rw [Metric.mem_ball, dist_eq_norm] at hy
    rw [Real.dist_eq, abs_lt] at hk_lam
    rw [mem_leftHalfSpaceDir_iff]
    have hy_in : inner ℝ y ν ≤ inner ℝ y₀ ν + ‖y - y₀‖ := by
      have hid : inner ℝ y ν = inner ℝ y₀ ν + inner ℝ (y - y₀) ν := by
        rw [← inner_add_left, add_sub_cancel]
      have habs : inner ℝ (y - y₀) ν ≤ ‖y - y₀‖ := by
        have h1 := abs_real_inner_le_norm (y - y₀) ν
        rw [hν, mul_one] at h1
        exact (le_abs_self _).trans h1
      linarith
    have hr_le : r ≤ d_y / 3 := (min_le_right _ _).trans (min_le_left _ _)
    dsimp [d_y] at hr_le
    linarith [hk_lam.1]
  have hne : x_seq k ≠ y := by
    intro heq
    rw [Metric.mem_ball, dist_eq_norm] at hy
    rw [dist_eq_norm] at hk_x
    have htri : ‖x₀ - y₀‖ ≤ ‖x_seq k - x₀‖ + ‖y - y₀‖ := by
      have hid : x₀ - y₀ = (y - y₀) - (x_seq k - x₀) := by rw [heq]; abel
      rw [hid]
      exact (norm_sub_le _ _).trans (by rw [add_comm])
    have hr_le : r ≤ ‖x₀ - y₀‖ / 3 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  exact (hδ_nhds hmem).trans
    (reflectedKernelDiff_div_dist_ge hp1 hp2 hν (lam_seq k) (hx_mem k) hy_half hne)

private def signedPowPairDiff (p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (ν : EuclideanSpace ℝ (Fin N))
    (q : ℝ × EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) : ℝ :=
  signedPow (p (q.2.1, q.2.2))
      (reflectedFunDir ν q.1 u q.2.1 - reflectedFunDir ν q.1 u q.2.2) -
    signedPow (p (q.2.1, q.2.2)) (u q.2.1 - u q.2.2)

private theorem continuous_signedPowPairDiff {s m : ℝ}
    {p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    (hp1 : IsVarExponentP1 s m p)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu_cont : Continuous u)
    (ν : EuclideanSpace ℝ (Fin N)) :
    Continuous (signedPowPairDiff p u ν) := by
  have href : Continuous (fun z : ℝ × EuclideanSpace ℝ (Fin N) ↦ reflectDir ν z.1 z.2) :=
    continuous_snd.add
      ((continuous_const.mul (continuous_fst.sub
        (continuous_snd.inner continuous_const))).smul continuous_const)
  have h1 : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
      p (q.2.1, q.2.2)) :=
    hp1.continuous.comp (continuous_snd.fst.prodMk continuous_snd.snd)
  have h2 : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
      reflectedFunDir ν q.1 u q.2.1 - reflectedFunDir ν q.1 u q.2.2) :=
    (hu_cont.comp (href.comp (continuous_fst.prodMk continuous_snd.fst))).sub
      (hu_cont.comp (href.comp (continuous_fst.prodMk continuous_snd.snd)))
  have h3 : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
      u q.2.1 - u q.2.2) :=
    (hu_cont.comp continuous_snd.fst).sub (hu_cont.comp continuous_snd.snd)
  exact (continuous_signedPow_of_two_lt h1 h2 fun q ↦ hp1.two_lt (q.2.1, q.2.2)).sub
    (continuous_signedPow_of_two_lt h1 h3 fun q ↦ hp1.two_lt (q.2.1, q.2.2))

private theorem eventually_signedPow_diff_upper_bound {s m : ℝ}
    {p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    (hp1 : IsVarExponentP1 s m p)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu_cont : Continuous u)
    {ν : EuclideanSpace ℝ (Fin N)}
    {lam_seq : ℕ → ℝ} {lam₀ : ℝ} (hlam_lim : Tendsto lam_seq atTop (𝓝 lam₀))
    {x_seq : ℕ → EuclideanSpace ℝ (Fin N)} {x₀ : EuclideanSpace ℝ (Fin N)}
    (hx_lim : Tendsto x_seq atTop (𝓝 x₀))
    (hx_nonpos : ∀ k, antiSymmDiffDir ν (lam_seq k) u (x_seq k) ≤ 0)
    {y₀ : EuclideanSpace ℝ (Fin N)} (hy₀_pos : 0 < antiSymmDiffDir ν lam₀ u y₀) :
    ∃ r > 0, ∃ c > 0, ∀ᶠ k in atTop, ∀ y ∈ Metric.ball y₀ r,
      signedPowPairDiff p u ν (lam_seq k, x_seq k, y) ≤ -c := by
  let w0 : ℝ := antiSymmDiffDir ν lam₀ u y₀
  have hw0_pos : 0 < w0 := hy₀_pos
  have hF_cont : Continuous (signedPowPairDiff p u ν) :=
    continuous_signedPowPairDiff hp1 hu_cont ν
  have hF0_neg : signedPowPairDiff p u ν (lam₀, x₀, y₀) < 0 := by
    dsimp [signedPowPairDiff]
    have hlt : reflectedFunDir ν lam₀ u x₀ - reflectedFunDir ν lam₀ u y₀ < u x₀ - u y₀ := by
      have hx₀_le : antiSymmDiffDir ν lam₀ u x₀ ≤ 0 := by
        have href_q : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ reflectDir ν q.1 q.2) :=
          continuous_snd.add
            ((continuous_const.mul (continuous_fst.sub
              (continuous_snd.inner continuous_const))).smul continuous_const)
        have h1 : Tendsto (fun k ↦ u (reflectDir ν (lam_seq k) (x_seq k))) atTop
            (𝓝 (u (reflectDir ν lam₀ x₀))) :=
          (hu_cont.tendsto _).comp
            ((href_q.tendsto (lam₀, x₀)).comp (hlam_lim.prodMk_nhds hx_lim))
        have h2 : Tendsto (fun k ↦ u (x_seq k)) atTop (𝓝 (u x₀)) :=
          (hu_cont.tendsto x₀).comp hx_lim
        have hw_tendsto : Tendsto (fun k ↦ antiSymmDiffDir ν (lam_seq k) u (x_seq k)) atTop
            (𝓝 (antiSymmDiffDir ν lam₀ u x₀)) := h1.sub h2
        exact le_of_tendsto hw_tendsto (Eventually.of_forall hx_nonpos)
      simp only [antiSymmDiffDir_apply, w0] at hx₀_le hw0_pos
      linarith
    exact sub_neg.mpr (strictMono_signedPow (one_lt_two.trans (hp1.two_lt (x₀, y₀))) hlt)
  let c : ℝ := (-signedPowPairDiff p u ν (lam₀, x₀, y₀)) / 2
  have hc_pos : 0 < c := half_pos (neg_pos.mpr hF0_neg)
  have hc_lt : signedPowPairDiff p u ν (lam₀, x₀, y₀) < -c := by dsimp [c]; linarith
  obtain ⟨δ, hδ_pos, hδ_nhds⟩ := Metric.nhds_basis_ball.mem_iff.mp
    ((hF_cont.continuousAt (x := (lam₀, x₀, y₀))).eventually (Iic_mem_nhds hc_lt))
  refine ⟨δ / 2, half_pos hδ_pos, c, hc_pos, ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp hlam_lim (δ / 2) (half_pos hδ_pos),
    Metric.tendsto_nhds.mp hx_lim (δ / 2) (half_pos hδ_pos)] with k hlam_k hx_k y hy
  have hmem : (lam_seq k, x_seq k, y) ∈ Metric.ball (lam₀, x₀, y₀) δ := by
    rw [Metric.mem_ball] at hy ⊢
    rw [Prod.dist_eq, Prod.dist_eq]
    exact max_lt (hlam_k.trans (half_lt_self hδ_pos))
      (max_lt (hx_k.trans (half_lt_self hδ_pos)) (hy.trans (half_lt_self hδ_pos)))
  exact hδ_nhds hmem

/-- **Theorem 3.3 (`\label{le1}`), single-witness variant**:
under `(P₁)`–`(P₂)`, if `u ∈ C^{1,1}_{loc}(ℝ^N) ∩ L_{s p(x,·)}` takes values in `[0, m]`,
`λ_k → λ_0`, `x^k ∈ H_{ν,λ_k}` minimizes `w_{ν,λ_k}` on `H_{ν,λ_k}` with `w_{ν,λ_k}(x^k) ≤ 0` and
`x^k → x⁰ ∈ T_{ν,λ_0}`, and there exists a point `y₀ ∈ H_{ν,λ_0}` where `w_{ν,λ_0}(y₀) > 0`,
then eventually `((-Δ)^s_{p(x^k,·)} u_{λ_k}(x^k) - (-Δ)^s_{p(x^k,·)} u(x^k)) / δ_k ≤ -c < 0`. -/
theorem boundaryHopfEstimateDir_of_exists_pos {s m : ℝ} {Q : ℝ → ℝ}
    {p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    (hp1 : IsVarExponentP1 s m p) (hp2 : IsRadialExponentP2 Q p)
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_reg : IsLocC11 u) (hu_tail : MemGlobalTailSpace s p u)
    (hu_bounds : ∀ z, u z ∈ Set.Icc 0 m)
    {ν : EuclideanSpace ℝ (Fin N)} (hν : ‖ν‖ = 1)
    {lam_seq : ℕ → ℝ} {lam₀ : ℝ} (hlam_lim : Tendsto lam_seq atTop (𝓝 lam₀))
    {x_seq : ℕ → EuclideanSpace ℝ (Fin N)} {x₀ : EuclideanSpace ℝ (Fin N)}
    (hx_lim : Tendsto x_seq atTop (𝓝 x₀))
    (hx₀_mem : x₀ ∈ splittingPlaneDir ν lam₀)
    (hx_mem : ∀ k, x_seq k ∈ leftHalfSpaceDir ν (lam_seq k))
    (hx_min : ∀ k, IsMinOn (antiSymmDiffDir ν (lam_seq k) u)
      (leftHalfSpaceDir ν (lam_seq k)) (x_seq k))
    (hx_nonpos : ∀ k, antiSymmDiffDir ν (lam_seq k) u (x_seq k) ≤ 0)
    {y₀ : EuclideanSpace ℝ (Fin N)}
    (hy₀_mem : y₀ ∈ leftHalfSpaceDir ν lam₀)
    (hy₀_pos : 0 < antiSymmDiffDir ν lam₀ u y₀) :
    ∃ c > 0, ∀ᶠ k in atTop,
      (fracVarPLaplacian s p (reflectedFunDir ν (lam_seq k) u) (x_seq k) -
        fracVarPLaplacian s p u (x_seq k)) / (lam_seq k - inner ℝ (x_seq k) ν) ≤ -c := by
  let d_y : ℝ := lam₀ - inner ℝ y₀ ν
  have hd_y_pos : 0 < d_y := sub_pos.mpr ((mem_leftHalfSpaceDir_iff ν lam₀ y₀).mp hy₀_mem)
  have hx₀_ne_y₀ : x₀ ≠ y₀ := by
    intro h
    have hx₀_eq : inner ℝ x₀ ν = lam₀ := (mem_splittingPlaneDir_iff ν lam₀ x₀).mp hx₀_mem
    rw [h] at hx₀_eq
    linarith
  have hd_xy_pos : 0 < ‖x₀ - y₀‖ := norm_sub_pos_iff.mpr hx₀_ne_y₀
  obtain ⟨r₁, hr₁_pos, c₁, hc₁_pos, hev_ker⟩ :=
    eventually_rescaled_kernel_div_dist_ge_ball hp1 hp2 hν hlam_lim hx_lim hx₀_mem hx_mem hy₀_mem
  obtain ⟨r₂, hr₂_pos, c₂, hc₂_pos, hev_pow⟩ :=
    eventually_signedPow_diff_upper_bound hp1 hu_reg.continuous hlam_lim hx_lim
      hx_nonpos hy₀_pos
  let r : ℝ := min (min r₁ r₂) (min (d_y / 4) (‖x₀ - y₀‖ / 4))
  have hr_pos : 0 < r := lt_min (lt_min hr₁_pos hr₂_pos) (lt_min (by linarith) (by linarith))
  have hr_le_r₁ : r ≤ r₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hr_le_r₂ : r ≤ r₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hr_le_dy : r ≤ d_y / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hr_le_xy : r ≤ ‖x₀ - y₀‖ / 4 := (min_le_right _ _).trans (min_le_right _ _)
  let c : ℝ := (c₁ * c₂) * volume.real (Metric.ball y₀ r)
  have hb_pos : 0 < volume.real (Metric.ball y₀ r) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume y₀ hr_pos).ne' measure_ball_lt_top.ne
  have hc_pos : 0 < c := by dsimp [c]; positivity
  refine ⟨c, hc_pos, ?_⟩
  filter_upwards [hev_ker, hev_pow,
    Metric.tendsto_nhds.mp hlam_lim (d_y / 4) (by linarith),
    Metric.tendsto_nhds.mp hx_lim (‖x₀ - y₀‖ / 4) (by linarith)] with k hk_ker hk_pow hk_lam hk_x
  have hδ_pos : 0 < lam_seq k - inner ℝ (x_seq k) ν :=
    sub_pos.mpr ((mem_leftHalfSpaceDir_iff ν (lam_seq k) (x_seq k)).mp (hx_mem k))
  have hball_sub : Metric.ball y₀ r ⊆ leftHalfSpaceDir ν (lam_seq k) := by
    intro y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    rw [Real.dist_eq, abs_lt] at hk_lam
    rw [mem_leftHalfSpaceDir_iff]
    have hy_in : inner ℝ y ν ≤ inner ℝ y₀ ν + ‖y - y₀‖ := by
      have hid : inner ℝ y ν = inner ℝ y₀ ν + inner ℝ (y - y₀) ν := by
        rw [← inner_add_left, add_sub_cancel]
      have habs : inner ℝ (y - y₀) ν ≤ ‖y - y₀‖ := by
        have h1 := abs_real_inner_le_norm (y - y₀) ν
        rw [hν, mul_one] at h1
        exact (le_abs_self _).trans h1
      linarith
    dsimp [d_y] at hk_lam hr_le_dy
    linarith [hk_lam.1]
  have hball_sep : Disjoint (Metric.ball y₀ r) (Metric.ball (x_seq k) r) := by
    rw [Set.disjoint_left]
    intro y hy1 hy2
    rw [Metric.mem_ball, dist_eq_norm] at hy1 hy2
    rw [dist_eq_norm] at hk_x
    have htri : ‖x₀ - y₀‖ ≤ ‖x₀ - x_seq k‖ + ‖y - x_seq k‖ + ‖y - y₀‖ := by
      have hid : x₀ - y₀ = (x₀ - x_seq k) - (y - x_seq k) + (y - y₀) := by abel
      rw [hid]
      exact (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
    rw [norm_sub_rev] at hk_x
    linarith
  have hball_le : ∀ y ∈ Metric.ball y₀ r,
      reflectedPairIntegrand s p u ν (lam_seq k) (x_seq k) y ≤
        -(c₁ * c₂) * (lam_seq k - inner ℝ (x_seq k) ν) := by
    intro y hy
    have hy1 : y ∈ Metric.ball y₀ r₁ := Metric.ball_subset_ball hr_le_r₁ hy
    have hy2 : y ∈ Metric.ball y₀ r₂ := Metric.ball_subset_ball hr_le_r₂ hy
    have hy_half : y ∈ leftHalfSpaceDir ν (lam_seq k) := hball_sub hy
    rw [reflectedPairIntegrand_eq hp2 hν (lam_seq k) u (x_seq k) y]
    have hker_ge : c₁ * (lam_seq k - inner ℝ (x_seq k) ν) ≤
        reflectedKernelDiff s p ν (lam_seq k) (x_seq k) y :=
      (le_div_iff₀ hδ_pos).mp (hk_ker y hy1)
    have hpow_le : signedPow (p (x_seq k, y))
          (reflectedFunDir ν (lam_seq k) u (x_seq k) -
            reflectedFunDir ν (lam_seq k) u y) -
        signedPow (p (x_seq k, y)) (u (x_seq k) - u y) ≤ -c₂ := hk_pow y hy2
    have hker_pos : 0 < reflectedKernelDiff s p ν (lam_seq k) (x_seq k) y := by
      have : 0 < c₁ * (lam_seq k - inner ℝ (x_seq k) ν) := mul_pos hc₁_pos hδ_pos
      linarith
    have hterm1 : reflectedKernelDiff s p ν (lam_seq k) (x_seq k) y *
        (signedPow (p (x_seq k, y))
            (reflectedFunDir ν (lam_seq k) u (x_seq k) -
              reflectedFunDir ν (lam_seq k) u y) -
          signedPow (p (x_seq k, y)) (u (x_seq k) - u y)) ≤
        -(c₁ * c₂) * (lam_seq k - inner ℝ (x_seq k) ν) := by
      calc
        reflectedKernelDiff s p ν (lam_seq k) (x_seq k) y *
            (signedPow (p (x_seq k, y))
                (reflectedFunDir ν (lam_seq k) u (x_seq k) -
                  reflectedFunDir ν (lam_seq k) u y) -
              signedPow (p (x_seq k, y)) (u (x_seq k) - u y))
            ≤ reflectedKernelDiff s p ν (lam_seq k) (x_seq k) y * (-c₂) :=
              mul_le_mul_of_nonneg_left hpow_le hker_pos.le
        _ = -c₂ * reflectedKernelDiff s p ν (lam_seq k) (x_seq k) y := by ring
        _ ≤ -c₂ * (c₁ * (lam_seq k - inner ℝ (x_seq k) ν)) :=
              mul_le_mul_of_nonpos_left hker_ge (by linarith)
        _ = -(c₁ * c₂) * (lam_seq k - inner ℝ (x_seq k) ν) := by ring
    have hp12 : p (x_seq k, y) ≤ p (x_seq k, reflectDir ν (lam_seq k) y) := by
      rw [hp2.eq_apply (x_seq k, y), hp2.eq_apply (x_seq k, reflectDir ν (lam_seq k) y)]
      exact hp2.monotoneOn (norm_nonneg _) (norm_nonneg _)
        (norm_sub_lt_norm_sub_reflectDir hν (lam_seq k) (hx_mem k) hy_half).le
    have huxl_le : reflectedFunDir ν (lam_seq k) u (x_seq k) ≤ u (x_seq k) := by
      have := hx_nonpos k
      simp only [antiSymmDiffDir_apply] at this
      linarith
    have hsub_le : reflectedFunDir ν (lam_seq k) u (x_seq k) - u (x_seq k) ≤
        reflectedFunDir ν (lam_seq k) u y - u y := by
      have hmin : antiSymmDiffDir ν (lam_seq k) u (x_seq k) ≤
          antiSymmDiffDir ν (lam_seq k) u y := hx_min k hy_half
      simpa only [antiSymmDiffDir_apply] using hmin
    have hfour : signedPow (p (x_seq k, y))
          (reflectedFunDir ν (lam_seq k) u (x_seq k) -
            reflectedFunDir ν (lam_seq k) u y) -
        signedPow (p (x_seq k, y)) (u (x_seq k) - u y) +
        signedPow (p (x_seq k, reflectDir ν (lam_seq k) y))
          (reflectedFunDir ν (lam_seq k) u (x_seq k) - u y) -
        signedPow (p (x_seq k, reflectDir ν (lam_seq k) y))
          (u (x_seq k) - reflectedFunDir ν (lam_seq k) u y) ≤ 0 :=
      fourTerm_signedPow_nonpos hp1.m_pos hp1.m_lt_one (hp1.two_lt (x_seq k, y))
        ((hp1.one_sub_inv_log_le).trans (hp1.expLowerBound_le (x_seq k, y))) hp12
        (hu_bounds (x_seq k)) (hu_bounds (reflectDir ν (lam_seq k) (x_seq k)))
        (hu_bounds y) (hu_bounds (reflectDir ν (lam_seq k) y)) huxl_le hsub_le
    have hterm2 : (signedPow (p (x_seq k, y))
            (reflectedFunDir ν (lam_seq k) u (x_seq k) -
              reflectedFunDir ν (lam_seq k) u y) -
          signedPow (p (x_seq k, y)) (u (x_seq k) - u y) +
          signedPow (p (x_seq k, reflectDir ν (lam_seq k) y))
            (reflectedFunDir ν (lam_seq k) u (x_seq k) - u y) -
          signedPow (p (x_seq k, reflectDir ν (lam_seq k) y))
            (u (x_seq k) - reflectedFunDir ν (lam_seq k) u y)) /
        ‖x_seq k - reflectDir ν (lam_seq k) y‖ ^
          ((N : ℝ) + s * p (x_seq k, reflectDir ν (lam_seq k) y)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hfour (Real.rpow_nonneg (norm_nonneg _) _)
    linarith
  have hop_le := fracVarPLaplacian_sub_le_neg_of_ball hp1 hp2 hν (lam_seq k)
    hu_reg hu_tail hu_bounds (hx_mem k) (hx_nonpos k) (fun y hy ↦ hx_min k hy)
    hr_pos (mul_pos (mul_pos hc₁_pos hc₂_pos) hδ_pos) hball_sub hball_sep
    (fun y hy ↦ by
      have := hball_le y hy
      linarith [show -(c₁ * c₂ * (lam_seq k - inner ℝ (x_seq k) ν)) =
        -(c₁ * c₂) * (lam_seq k - inner ℝ (x_seq k) ν) by ring])
  rw [div_le_iff₀ hδ_pos]
  calc
    fracVarPLaplacian s p (reflectedFunDir ν (lam_seq k) u) (x_seq k) -
        fracVarPLaplacian s p u (x_seq k)
        ≤ -((c₁ * c₂) * (lam_seq k - inner ℝ (x_seq k) ν)) * volume.real (Metric.ball y₀ r) :=
          hop_le
    _ = -c * (lam_seq k - inner ℝ (x_seq k) ν) := by dsimp [c]; ring

/-- **Theorem 3.3 (`\label{le1}`), directional quantitative bound**:
under `(P₁)`–`(P₂)`, if `u ∈ C^{1,1}_{loc}(ℝ^N) ∩ L_{s p(x,·)}` takes values in `[0, m]`,
`λ_k → λ_0`, `x^k ∈ H_{ν,λ_k}` minimizes `w_{ν,λ_k}` on `H_{ν,λ_k}` with `w_{ν,λ_k}(x^k) ≤ 0` and
`x^k → x⁰ ∈ T_{ν,λ_0}`, and `w_{ν,λ_0} > 0` on `H_{ν,λ_0}`, then there exists `c > 0` such that
eventually `((-Δ)^s_{p(x^k,·)} u_{λ_k}(x^k) - (-Δ)^s_{p(x^k,·)} u(x^k)) / δ_k ≤ -c`, where
`δ_k = λ_k - ⟪x^k, ν⟫ > 0`. -/
theorem boundaryHopfEstimateDir {s m : ℝ} {Q : ℝ → ℝ}
    {p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    (hp1 : IsVarExponentP1 s m p) (hp2 : IsRadialExponentP2 Q p)
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_reg : IsLocC11 u) (hu_tail : MemGlobalTailSpace s p u)
    (hu_bounds : ∀ z, u z ∈ Set.Icc 0 m)
    {ν : EuclideanSpace ℝ (Fin N)} (hν : ‖ν‖ = 1)
    {lam_seq : ℕ → ℝ} {lam₀ : ℝ} (hlam_lim : Tendsto lam_seq atTop (𝓝 lam₀))
    {x_seq : ℕ → EuclideanSpace ℝ (Fin N)} {x₀ : EuclideanSpace ℝ (Fin N)}
    (hx_lim : Tendsto x_seq atTop (𝓝 x₀))
    (hx₀_mem : x₀ ∈ splittingPlaneDir ν lam₀)
    (hx_mem : ∀ k, x_seq k ∈ leftHalfSpaceDir ν (lam_seq k))
    (hx_min : ∀ k, IsMinOn (antiSymmDiffDir ν (lam_seq k) u)
      (leftHalfSpaceDir ν (lam_seq k)) (x_seq k))
    (hx_nonpos : ∀ k, antiSymmDiffDir ν (lam_seq k) u (x_seq k) ≤ 0)
    (hw₀_pos : ∀ x ∈ leftHalfSpaceDir ν lam₀, 0 < antiSymmDiffDir ν lam₀ u x) :
    ∃ c > 0, ∀ᶠ k in atTop,
      (fracVarPLaplacian s p (reflectedFunDir ν (lam_seq k) u) (x_seq k) -
        fracVarPLaplacian s p u (x_seq k)) / (lam_seq k - inner ℝ (x_seq k) ν) ≤ -c := by
  let y₀ : EuclideanSpace ℝ (Fin N) := x₀ - ν
  have hy₀_mem : y₀ ∈ leftHalfSpaceDir ν lam₀ := by
    rw [mem_leftHalfSpaceDir_iff]
    have hx₀_eq : inner ℝ x₀ ν = lam₀ := (mem_splittingPlaneDir_iff ν lam₀ x₀).mp hx₀_mem
    dsimp [y₀]
    rw [inner_sub_left, real_inner_self_eq_norm_sq, hν, one_pow, hx₀_eq]
    linarith
  exact boundaryHopfEstimateDir_of_exists_pos hp1 hp2 hu_reg hu_tail hu_bounds hν
    hlam_lim hx_lim hx₀_mem hx_mem hx_min hx_nonpos hy₀_mem (hw₀_pos y₀ hy₀_mem)

/-- **Theorem 3.3 (`\label{le1}`)** (`Filter.limsup` form in general unit direction `ν`):
under the hypotheses of `boundaryHopfEstimateDir` (with the difference quotient bounded below so
that `limsup` is finite in `ℝ`),
`limsup_{k → ∞} ((-Δ)^s_{p(x^k,·)} u_{λ_k}(x^k) - (-Δ)^s_{p(x^k,·)} u(x^k)) / δ_k < 0`. -/
theorem boundaryHopfEstimateDir_limsup_neg {s m : ℝ} {Q : ℝ → ℝ}
    {p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    (hp1 : IsVarExponentP1 s m p) (hp2 : IsRadialExponentP2 Q p)
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_reg : IsLocC11 u) (hu_tail : MemGlobalTailSpace s p u)
    (hu_bounds : ∀ z, u z ∈ Set.Icc 0 m)
    {ν : EuclideanSpace ℝ (Fin N)} (hν : ‖ν‖ = 1)
    {lam_seq : ℕ → ℝ} {lam₀ : ℝ} (hlam_lim : Tendsto lam_seq atTop (𝓝 lam₀))
    {x_seq : ℕ → EuclideanSpace ℝ (Fin N)} {x₀ : EuclideanSpace ℝ (Fin N)}
    (hx_lim : Tendsto x_seq atTop (𝓝 x₀))
    (hx₀_mem : x₀ ∈ splittingPlaneDir ν lam₀)
    (hx_mem : ∀ k, x_seq k ∈ leftHalfSpaceDir ν (lam_seq k))
    (hx_min : ∀ k, IsMinOn (antiSymmDiffDir ν (lam_seq k) u)
      (leftHalfSpaceDir ν (lam_seq k)) (x_seq k))
    (hx_nonpos : ∀ k, antiSymmDiffDir ν (lam_seq k) u (x_seq k) ≤ 0)
    (hw₀_pos : ∀ x ∈ leftHalfSpaceDir ν lam₀, 0 < antiSymmDiffDir ν lam₀ u x)
    (hbdd : Filter.IsCoboundedUnder (· ≤ ·) atTop (fun k : ℕ ↦
      (fracVarPLaplacian s p (reflectedFunDir ν (lam_seq k) u) (x_seq k) -
        fracVarPLaplacian s p u (x_seq k)) / (lam_seq k - inner ℝ (x_seq k) ν))) :
    Filter.limsup (fun k : ℕ ↦
      (fracVarPLaplacian s p (reflectedFunDir ν (lam_seq k) u) (x_seq k) -
        fracVarPLaplacian s p u (x_seq k)) / (lam_seq k - inner ℝ (x_seq k) ν)) atTop < 0 := by
  obtain ⟨c, hc_pos, hev⟩ := boundaryHopfEstimateDir hp1 hp2 hu_reg hu_tail hu_bounds hν
    hlam_lim hx_lim hx₀_mem hx_mem hx_min hx_nonpos hw₀_pos
  exact (Filter.limsup_le_of_le hbdd hev).trans_lt (neg_lt_zero.mpr hc_pos)

/-- **Theorem 3.3 (`\label{le1}`)** in coordinate-`0` form with `δ_k = |λ_k - x^k_0|`:
eventually
`((-Δ)^s_{p(x^k,·)} u_{λ_k}(x^k) - (-Δ)^s_{p(x^k,·)} u(x^k)) / |λ_k - x^k_0| ≤ -c < 0`. -/
theorem boundaryHopfEstimate [NeZero N] {s m : ℝ} {Q : ℝ → ℝ}
    {p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    (hp1 : IsVarExponentP1 s m p) (hp2 : IsRadialExponentP2 Q p)
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_reg : IsLocC11 u) (hu_tail : MemGlobalTailSpace s p u)
    (hu_bounds : ∀ z, u z ∈ Set.Icc 0 m)
    {lam_seq : ℕ → ℝ} {lam₀ : ℝ} (hlam_lim : Tendsto lam_seq atTop (𝓝 lam₀))
    {x_seq : ℕ → EuclideanSpace ℝ (Fin N)} {x₀ : EuclideanSpace ℝ (Fin N)}
    (hx_lim : Tendsto x_seq atTop (𝓝 x₀))
    (hx₀_mem : x₀ ∈ splittingPlane lam₀)
    (hx_mem : ∀ k, x_seq k ∈ leftHalfSpace (lam_seq k))
    (hx_min : ∀ k, IsMinOn (antiSymmDiff (lam_seq k) u)
      (leftHalfSpace (lam_seq k)) (x_seq k))
    (hx_nonpos : ∀ k, antiSymmDiff (lam_seq k) u (x_seq k) ≤ 0)
    (hw₀_pos : ∀ x ∈ leftHalfSpace lam₀, 0 < antiSymmDiff lam₀ u x) :
    ∃ c > 0, ∀ᶠ k in atTop,
      (fracVarPLaplacian s p (reflectedFun (lam_seq k) u) (x_seq k) -
        fracVarPLaplacian s p u (x_seq k)) / |lam_seq k - x_seq k 0| ≤ -c := by
  let e₀ : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single (0 : Fin N) (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin N)).norm_eq_one 0
  have hinner : ∀ x : EuclideanSpace ℝ (Fin N), inner ℝ x e₀ = x 0 := fun x ↦ by
    simpa [e₀] using EuclideanSpace.inner_single_right (0 : Fin N) (1 : ℝ) x
  have hplane_eq : ∀ lam : ℝ, splittingPlane (N := N) lam = splittingPlaneDir e₀ lam := by
    intro lam; ext x; rw [mem_splittingPlane_iff, mem_splittingPlaneDir_iff, hinner]
  have hhalf_eq : ∀ lam : ℝ, leftHalfSpace (N := N) lam = leftHalfSpaceDir e₀ lam := by
    intro lam; ext x; rw [mem_leftHalfSpace_iff, mem_leftHalfSpaceDir_iff, hinner]
  have href_eq : ∀ lam : ℝ, reflectedFun lam u = reflectedFunDir e₀ lam u := by
    intro lam; ext x
    simp [reflectedFun_apply, reflectedFunDir_apply, reflectCoord_def, e₀]
  have hw_eq : ∀ lam : ℝ, antiSymmDiff lam u = antiSymmDiffDir e₀ lam u := by
    intro lam; ext x
    simp [antiSymmDiff_apply, antiSymmDiffDir_apply, reflectedFun_apply, reflectedFunDir_apply,
      reflectCoord_def, e₀]
  obtain ⟨c, hc_pos, hev⟩ := boundaryHopfEstimateDir hp1 hp2 hu_reg hu_tail hu_bounds he₀
    hlam_lim hx_lim
    (hplane_eq lam₀ ▸ hx₀_mem)
    (fun k ↦ hhalf_eq (lam_seq k) ▸ hx_mem k)
    (fun k ↦ by rw [← hhalf_eq (lam_seq k), ← hw_eq (lam_seq k)]; exact hx_min k)
    (fun k ↦ by rw [← hw_eq (lam_seq k)]; exact hx_nonpos k)
    (fun x hx ↦ by
      rw [← hhalf_eq lam₀] at hx
      rw [← hw_eq lam₀]
      exact hw₀_pos x hx)
  refine ⟨c, hc_pos, ?_⟩
  filter_upwards [hev] with k hk
  have hlt : x_seq k 0 < lam_seq k := (mem_leftHalfSpace_iff (lam_seq k) (x_seq k)).mp (hx_mem k)
  have habs : |lam_seq k - x_seq k 0| = lam_seq k - inner ℝ (x_seq k) e₀ := by
    rw [hinner, abs_of_pos (by linarith)]
  rw [habs, href_eq (lam_seq k)]
  exact hk

/-- **Theorem 3.3 (`\label{le1}`)** (`Filter.limsup` form in coordinate `0`):
`limsup_{k → ∞} ((-Δ)^s_{p(x^k,·)} u_{λ_k}(x^k) - (-Δ)^s_{p(x^k,·)} u(x^k)) / |λ_k - x^k_0| < 0`. -/
theorem boundaryHopfEstimate_limsup_neg [NeZero N] {s m : ℝ} {Q : ℝ → ℝ}
    {p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    (hp1 : IsVarExponentP1 s m p) (hp2 : IsRadialExponentP2 Q p)
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_reg : IsLocC11 u) (hu_tail : MemGlobalTailSpace s p u)
    (hu_bounds : ∀ z, u z ∈ Set.Icc 0 m)
    {lam_seq : ℕ → ℝ} {lam₀ : ℝ} (hlam_lim : Tendsto lam_seq atTop (𝓝 lam₀))
    {x_seq : ℕ → EuclideanSpace ℝ (Fin N)} {x₀ : EuclideanSpace ℝ (Fin N)}
    (hx_lim : Tendsto x_seq atTop (𝓝 x₀))
    (hx₀_mem : x₀ ∈ splittingPlane lam₀)
    (hx_mem : ∀ k, x_seq k ∈ leftHalfSpace (lam_seq k))
    (hx_min : ∀ k, IsMinOn (antiSymmDiff (lam_seq k) u)
      (leftHalfSpace (lam_seq k)) (x_seq k))
    (hx_nonpos : ∀ k, antiSymmDiff (lam_seq k) u (x_seq k) ≤ 0)
    (hw₀_pos : ∀ x ∈ leftHalfSpace lam₀, 0 < antiSymmDiff lam₀ u x)
    (hbdd : Filter.IsCoboundedUnder (· ≤ ·) atTop (fun k : ℕ ↦
      (fracVarPLaplacian s p (reflectedFun (lam_seq k) u) (x_seq k) -
        fracVarPLaplacian s p u (x_seq k)) / |lam_seq k - x_seq k 0|)) :
    Filter.limsup (fun k : ℕ ↦
      (fracVarPLaplacian s p (reflectedFun (lam_seq k) u) (x_seq k) -
        fracVarPLaplacian s p u (x_seq k)) / |lam_seq k - x_seq k 0|) atTop < 0 := by
  obtain ⟨c, hc_pos, hev⟩ := boundaryHopfEstimate hp1 hp2 hu_reg hu_tail hu_bounds
    hlam_lim hx_lim hx₀_mem hx_mem hx_min hx_nonpos hw₀_pos
  exact (Filter.limsup_le_of_le hbdd hev).trans_lt (neg_lt_zero.mpr hc_pos)

end BoundaryHopfEstimate

end Papers.arxiv_2404_01759
