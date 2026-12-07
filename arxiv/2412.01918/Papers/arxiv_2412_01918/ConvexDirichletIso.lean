module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph W. Jerome, "Linear Reduction and
   Homotopy Control for Steady Drift-Diffusion Systems in Narrow Convex Domains",
   arXiv:2412.01918 (v1), https://arxiv.org/abs/2412.01918. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_01918.ConvexDirichletTwoD

import Papers.arxiv_2412_01918.NarrowConvexSobolev

/-!
# Unified Convex Dirichlet Poisson $H^2$ Solvability and Laplacian Isomorphism

This module combines the 2D (`exists_convex_dirichlet_poisson_h2_two`) and 3D
(`exists_convex_dirichlet_poisson_h2_three`) Grisvard global $H^2$ regularity theorems on
nonempty bounded open convex domains $\Omega \subset \mathbb{R}^N$ ($N \in \{2, 3\}$) into:

* `exists_convex_dirichlet_poisson_h2`: unified global solvability and $W^{2,2}$ estimate for
  $-\Delta W = f \in L^2(\Omega)$.
* `convexDirichletLaplacianCLE`: the continuous linear equivalence
  $-\Delta : W^{2,2}(\Omega) \cap H^1_0(\Omega) \simeqL[ℝ] L^2(\Omega)$ with explicit inverse
  norm bound.

All declarations are proved unconditionally under standard Lean axioms.
-/

public section

noncomputable section

open Bornology MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2412_01918

section UnifiedRegularity

/-- Grisvard's global $W^{2,2}(\Omega) \cap H^1_0(\Omega)$ solvability and $H^2$ estimate for
$-\Delta W = f \in L^2(\Omega)$ on nonempty bounded open convex domains
$\Omega \subset \mathbb{R}^N$ ($N \in \{2, 3\}$). -/
theorem exists_convex_dirichlet_poisson_h2 {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N)))) :
    ∃ C_reg : ℝ, 0 < C_reg ∧
      ∀ f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))),
        ∃ W : TauCeti.PDE.DirichletW2p.ZeroTraceW2p volume Omega 2,
          -wkpLaplacian (W : TauCeti.Wkp volume Omega 2 2) = f ∧
          ‖W‖ ≤ C_reg * ‖f‖ := by
  rcases hN with rfl | rfl
  · exact exists_convex_dirichlet_poisson_h2_two hne hbdd hconv
  · exact exists_convex_dirichlet_poisson_h2_three hne hbdd hconv

private def negDirichletLaplacianCLM {N : ℕ}
    (Omega : Opens (EuclideanSpace ℝ (Fin N))) :
    TauCeti.PDE.DirichletW2p.ZeroTraceW2p volume Omega 2 →L[ℝ]
      Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) :=
  -(wkpLaplacianL N Omega).comp
    (TauCeti.PDE.DirichletW2p.zeroTraceW2pSubmodule volume Omega 2).subtypeL

private lemma negDirichletLaplacianCLM_apply {N : ℕ}
    (Omega : Opens (EuclideanSpace ℝ (Fin N)))
    (W : TauCeti.PDE.DirichletW2p.ZeroTraceW2p volume Omega 2) :
    negDirichletLaplacianCLM Omega W =
      -wkpLaplacian (W : TauCeti.Wkp volume Omega 2 2) := by
  change -wkpLaplacianL N Omega (W : TauCeti.Wkp volume Omega 2 2) = _
  rw [wkpLaplacianL_apply]

private lemma negDirichletLaplacianCLM_injective {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N)))) :
    Function.Injective (negDirichletLaplacianCLM Omega) := by
  have : NeZero N := ⟨by omega⟩
  rw [injective_iff_map_eq_zero]
  intro W hW
  rw [negDirichletLaplacianCLM_apply, neg_eq_zero] at hW
  let W_raw : TauCeti.Wkp volume Omega 2 2 := W
  let w₀ : TauCeti.W1p0 volume Omega 2 :=
    ⟨TauCeti.Wkp.firstOrder 1 W_raw,
      TauCeti.PDE.DirichletW2p.mem_zeroTraceW2pSubmodule.1 W.2⟩
  have hibp := setIntegral_inner_gradient_wkp2_w1p0 W_raw w₀
  rw [hW] at hibp
  have hzeroR :
      - ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
        (0 : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))) x *
          TauCeti.W1p.value (w₀ : TauCeti.W1p volume Omega 2) x = 0 := by
    have hae : ∀ᵐ x ∂(volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))),
        (0 : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))) x *
          TauCeti.W1p.value (w₀ : TauCeti.W1p volume Omega 2) x = 0 := by
      filter_upwards [Lp.coeFn_zero ℝ 2
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))] with x hx
      rw [hx, Pi.zero_apply, zero_mul]
    rw [integral_congr_ae hae, integral_zero, neg_zero]
  rw [hzeroR] at hibp
  have hgrad0 : ‖TauCeti.W1p.gradient (w₀ : TauCeti.W1p volume Omega 2)‖ ^ 2 = 0 := by
    rw [← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
    have hsq : ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
        ‖TauCeti.W1p.gradient (w₀ : TauCeti.W1p volume Omega 2) x‖ ^ 2 =
        ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
          ⟪TauCeti.W1p.gradient (w₀ : TauCeti.W1p volume Omega 2) x,
            TauCeti.W1p.gradient (w₀ : TauCeti.W1p volume Omega 2) x⟫_ℝ :=
      integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ (real_inner_self_eq_norm_sq _).symm)
    rw [hsq]
    exact hibp
  have hg0 : TauCeti.W1p.gradient (w₀ : TauCeti.W1p volume Omega 2) = 0 :=
    norm_eq_zero.1 (sq_eq_zero_iff.1 hgrad0)
  obtain ⟨x₀, _⟩ := hne
  obtain ⟨R, hR, hsub⟩ := hbdd.subset_ball_lt 0 x₀
  have hd := hasDomainWidth_of_subset_ball hR hsub
  have hpoinc := poincare_l2_le_width_div_sqrt_two hd w₀
  rw [hg0, norm_zero, mul_zero] at hpoinc
  have hv0 : TauCeti.W1p.value (w₀ : TauCeti.W1p volume Omega 2) = 0 :=
    norm_eq_zero.1 (le_antisymm hpoinc (norm_nonneg _))
  have hw0 : (w₀ : TauCeti.W1p volume Omega 2) = 0 := by
    have h0v : TauCeti.W1p.value (0 : TauCeti.W1p volume Omega 2) = 0 := by
      rw [← TauCeti.W1p.valueL_apply, map_zero]
    have h0g : TauCeti.W1p.gradient (0 : TauCeti.W1p volume Omega 2) = 0 := by
      rw [← TauCeti.W1p.gradientL_apply, map_zero]
    exact TauCeti.W1p.ext (hv0.trans h0v.symm) (hg0.trans h0g.symm)
  have hlap0 : TauCeti.Wkp.iteratedGradient 1 W_raw = 0 := by
    refine Lp.ext ?_
    have hweak := TauCeti.Wkp.hasWeakFDerivOn_iteratedGradient 0
      (W_raw : TauCeti.Wkp volume Omega 2 (0 + 2))
    have hiter0 : TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 W_raw) =
        TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 W_raw) :=
      (TauCeti.Wkp.iteratedGradient_zero (TauCeti.Wkp.lowerOrder 1 W_raw)).trans
        (congrArg TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder_one W_raw).symm)
    rw [hiter0] at hweak
    have hg_zero : TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 W_raw) = 0 := hg0
    rw [hg_zero] at hweak
    have hweak0 : TauCeti.HasWeakFDerivOn volume Omega
        (0 : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) 0 :=
      TauCeti.hasWeakFDerivOn_zero
    have hae_z := hweak.congr_ae (Lp.coeFn_zero (EuclideanSpace ℝ (Fin N)) 2
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))))
    exact (hae_z.ae_eq hweak0).trans (Lp.coeFn_zero _ 2 _).symm
  apply Subtype.ext
  have hsq : ‖W_raw‖ ^ 2 = 0 := by
    have hnorm := TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq_succ
      (k := 0) (W_raw : TauCeti.Wkp volume Omega 2 (0 + 2))
    rw [← TauCeti.Wkp.firstOrder_one] at hnorm
    have hlo : TauCeti.Wkp.firstOrder 1 W_raw = (w₀ : TauCeti.W1p volume Omega 2) := rfl
    have hg1 : TauCeti.Wkp.iteratedGradient (0 + 1) W_raw = 0 := hlap0
    have h0a : ‖(0 : TauCeti.W1p volume Omega 2)‖ = 0 := norm_zero
    have h0b : ‖(0 : Lp (TauCeti.IteratedGradient (EuclideanSpace ℝ (Fin N)) (0 + 1)) 2
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))))‖ = 0 := norm_zero
    rw [hnorm, hlo, hw0, hg1]
    exact (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).2
      ⟨sq_eq_zero_iff.2 h0a, sq_eq_zero_iff.2 h0b⟩
  exact norm_eq_zero.1 (sq_eq_zero_iff.1 hsq)

/-- The continuous linear isomorphism
$-\Delta : W^{2,2}(\Omega) \cap H^1_0(\Omega) \simeqL[ℝ] L^2(\Omega)$ on a nonempty bounded open
convex domain $\Omega \subset \mathbb{R}^N$ ($N \in \{2, 3\}$), together with its uniform inverse
operator norm bound. -/
def convexDirichletLaplacianCLE {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N)))) :
    TauCeti.PDE.DirichletW2p.ZeroTraceW2p volume Omega 2 ≃L[ℝ]
      Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) :=
  ContinuousLinearEquiv.ofBijective (negDirichletLaplacianCLM Omega)
    (LinearMap.ker_eq_bot.2 (negDirichletLaplacianCLM_injective hN hne hbdd))
    (LinearMap.range_eq_top.2 fun f ↦ by
      obtain ⟨_, _, hsol⟩ := exists_convex_dirichlet_poisson_h2 hN hne hbdd hconv
      obtain ⟨W, hW, _⟩ := hsol f
      exact ⟨W, (negDirichletLaplacianCLM_apply Omega W).trans hW⟩)

/-- Action of `convexDirichletLaplacianCLE` as `-wkpLaplacian`. -/
theorem convexDirichletLaplacianCLE_apply {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (W : TauCeti.PDE.DirichletW2p.ZeroTraceW2p volume Omega 2) :
    convexDirichletLaplacianCLE hN hne hbdd hconv W =
      -wkpLaplacian (W : TauCeti.Wkp volume Omega 2 2) :=
  negDirichletLaplacianCLM_apply Omega W

/-- Uniform $W^{2,2}$ operator bound on the inverse convex Dirichlet Laplacian. -/
theorem exists_convex_dirichlet_laplacian_symm_bound {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N)))) :
    ∃ C_reg : ℝ, 0 < C_reg ∧
      ∀ f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))),
        ‖(convexDirichletLaplacianCLE hN hne hbdd hconv).symm f‖ ≤ C_reg * ‖f‖ := by
  obtain ⟨C_reg, hC_pos, hsol⟩ := exists_convex_dirichlet_poisson_h2 hN hne hbdd hconv
  refine ⟨C_reg, hC_pos, fun f ↦ ?_⟩
  obtain ⟨W, hW, hW_norm⟩ := hsol f
  have hsymm : (convexDirichletLaplacianCLE hN hne hbdd hconv).symm f = W := by
    apply (convexDirichletLaplacianCLE hN hne hbdd hconv).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, convexDirichletLaplacianCLE_apply, hW]
  rw [hsymm]
  exact hW_norm

end UnifiedRegularity

end Papers.arxiv_2412_01918
