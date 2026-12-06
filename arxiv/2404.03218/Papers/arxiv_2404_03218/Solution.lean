/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinian Jin, Qin Huang, "An adaptive heavy
   ball method for ill-posed inverse problems", arXiv:2404.03218,
   https://arxiv.org/abs/2404.03218. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Papers.arxiv_2404_03218.Defs

import PaperLib.Analysis.Variational.DirectMethod
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Existence, Uniqueness, and Properties of the R-Minimizing Solution

Weak lower semicontinuity of the Bregman distance, existence and uniqueness of the
$\mathcal{R}$-minimizing solution $x^\dagger$ of $F(x) = y$, localization $x^\dagger \in
B_\rho(x_0) \subseteq B_{2\rho}(x_0)$, and the orthogonal-kernel optimality condition in the
quadratic regularization case $\mathcal{R}(x) = \frac{1}{2}\|x\|^2$.

## Main declarations

- `InverseProblemAssumptions.bregmanDistReal_le_liminf_of_tendsto_weak`
- `InverseProblemAssumptions.existsUnique_rMinimizer`
- `rMinimizer`, `rMinimizer_spec`, `rMinimizer_mem_domain`, `rMinimizer_apply_eq`,
  `rMinimizer_ne_top`, `bregmanDistReal_rMinimizer_le`, `eq_rMinimizer_of_le`,
  `rMinimizer_mem_closedBall_rho`, `rMinimizer_mem_closedBall_two_rho`,
  `rMinimizer_sub_mem_orthogonal_ker_quadratic`.

## Source correspondence

- `main_2024.tex` (`arXiv:2404.03218`):
  - $\mathcal{R}$-minimizing solution: `existsUnique_rMinimizer`, `rMinimizer`.
  - Localization $x^\dagger \in B_\rho(x_0)$ (Section 2.1): `rMinimizer_mem_closedBall_rho`.
  - Orthogonal-kernel characterization of the $x_0$-minimum norm solution (Theorem 3.1):
    `rMinimizer_sub_mem_orthogonal_ker_quadratic`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2404_03218

section RMinimizerWeak

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {R : X → EReal} {σ : ℝ} {F : X → Y} {D : Set X} {y : Y}
  {x₀ ξ₀ : X} {ρ : ℝ} {L : X → (X →L[ℝ] Y)} {η Lmax : ℝ}

/-- Weak lower semicontinuity of `bregmanDistReal R ξ₀ · x₀` on `dom(R)` along weakly
convergent sequences in `dom(R)`. -/
theorem InverseProblemAssumptions.bregmanDistReal_le_liminf_of_tendsto_weak
    (hA : InverseProblemAssumptions R σ F D y x₀ ξ₀ ρ L η Lmax)
    {u : ℕ → X} {x : X} (hu_top : ∀ n, R (u n) ≠ ⊤)
    (hu_weak : Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X x)))
    {M : ℝ} (hM : ∀ n, bregmanDistReal R ξ₀ (u n) x₀ ≤ M) :
    R x ≠ ⊤ ∧ bregmanDistReal R ξ₀ x x₀ ≤ M := by
  have hinner_lim : Tendsto (fun n ↦ ⟪ξ₀, u n - x₀⟫_ℝ) atTop (𝓝 ⟪ξ₀, x - x₀⟫_ℝ) := by
    have heval := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu_weak) (innerSL ℝ ξ₀)
    simp only [innerSL_apply_apply] at heval
    have hsub : (fun n ↦ ⟪ξ₀, u n - x₀⟫_ℝ) = fun n ↦ ⟪ξ₀, u n⟫_ℝ - ⟪ξ₀, x₀⟫_ℝ :=
      funext fun n ↦ inner_sub_right _ _ _
    rw [hsub, inner_sub_right]
    exact heval.sub tendsto_const_nhds
  have hR_bound : ∀ n, R (u n) ≤ (((R x₀).toReal + M + ⟪ξ₀, u n - x₀⟫_ℝ : ℝ) : EReal) := by
    intro n
    have h1 := hM n
    rw [bregmanDistReal_eq_of_mem_subdiff hA.mem_subdiff_x₀ (hu_top n)] at h1
    rw [← EReal.coe_toReal (hu_top n) (hA.isRegPotential.isProperPotential.ne_bot (u n)),
      EReal.coe_le_coe_iff]
    linarith
  have hR_lim : R x ≤ (((R x₀).toReal + M + ⟪ξ₀, x - x₀⟫_ℝ : ℝ) : EReal) := by
    have hep_closed : IsClosed ((toWeakSpace ℝ (X × ℝ)) '' {p : X × ℝ | R p.1 ≤ p.2}) := by
      have hc : IsClosed {p : X × ℝ | R p.1 ≤ (p.2 : EReal)} :=
        hA.isRegPotential.lowerSemicontinuous.isClosed_epigraph.preimage
          (continuous_fst.prodMk (continuous_coe_real_ereal.comp continuous_snd))
      rw [← hc.closure_eq, hA.isRegPotential.convex_epigraph.toWeakSpace_closure ℝ]
      exact isClosed_closure
    have hmem_seq : ∀ n, toWeakSpace ℝ (X × ℝ) (u n, (R x₀).toReal + M + ⟪ξ₀, u n - x₀⟫_ℝ) ∈
        (toWeakSpace ℝ (X × ℝ)) '' {p : X × ℝ | R p.1 ≤ p.2} :=
      fun n ↦ mem_image_of_mem _ (hR_bound n)
    have hweak_prod : Tendsto (fun n ↦ toWeakSpace ℝ (X × ℝ)
        (u n, (R x₀).toReal + M + ⟪ξ₀, u n - x₀⟫_ℝ))
        atTop (𝓝 (toWeakSpace ℝ (X × ℝ) (x, (R x₀).toReal + M + ⟪ξ₀, x - x₀⟫_ℝ))) := by
      rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hu_weak ⊢
      intro g
      let g1 : StrongDual ℝ X := g.comp (ContinuousLinearMap.inl ℝ X ℝ)
      let g2 : StrongDual ℝ ℝ := g.comp (ContinuousLinearMap.inr ℝ X ℝ)
      have hdecomp : ∀ z : X, ∀ r : ℝ, g (z, r) = g1 z + g2 r := fun z r ↦ by
        simp [g1, g2, ← map_add]
      simp_rw [hdecomp]
      have hr_lim : Tendsto (fun n ↦ (R x₀).toReal + M + ⟪ξ₀, u n - x₀⟫_ℝ) atTop
          (𝓝 ((R x₀).toReal + M + ⟪ξ₀, x - x₀⟫_ℝ)) :=
        tendsto_const_nhds.add hinner_lim
      exact (hu_weak g1).add ((g2.continuous.tendsto _).comp hr_lim)
    have hmem_lim := hep_closed.mem_of_tendsto hweak_prod (Eventually.of_forall hmem_seq)
    rcases hmem_lim with ⟨⟨x', r'⟩, hp, heq⟩
    have hpair : (x', r') = (x, (R x₀).toReal + M + ⟪ξ₀, x - x₀⟫_ℝ) :=
      (toWeakSpace ℝ (X × ℝ)).injective heq
    cases hpair
    exact hp
  have hx_top : R x ≠ ⊤ := fun ht ↦ by
    rw [ht] at hR_lim; exact EReal.coe_ne_top _ (top_le_iff.mp hR_lim)
  refine ⟨hx_top, ?_⟩
  rw [bregmanDistReal_eq_of_mem_subdiff hA.mem_subdiff_x₀ hx_top]
  rw [← EReal.coe_toReal hx_top (hA.isRegPotential.isProperPotential.ne_bot x),
    EReal.coe_le_coe_iff] at hR_lim
  linarith

end RMinimizerWeak

section RMinimizer

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {R : X → EReal} {σ : ℝ} {F : X → Y} {D : Set X} {y : Y}
  {x₀ ξ₀ : X} {ρ : ℝ} {L : X → (X →L[ℝ] Y)} {η Lmax : ℝ}

/-- Existence and uniqueness of the $\mathcal{R}$-minimizing solution $x^\dagger \in D$ of
$F(x) = y$ satisfying $x^\dagger \in B_\rho(x_0)$ and minimizing
$D_{\mathcal{R}}^{\xi_0}(x, x_0)$ over all solutions in $D$. -/
theorem InverseProblemAssumptions.existsUnique_rMinimizer
    (hA : InverseProblemAssumptions R σ F D y x₀ ξ₀ ρ L η Lmax) :
    ∃! xDag : X, xDag ∈ D ∧ F xDag = y ∧ R xDag ≠ ⊤ ∧
      ∀ x ∈ D, F x = y → R x ≠ ⊤ → bregmanDistReal R ξ₀ xDag x₀ ≤ bregmanDistReal R ξ₀ x x₀ := by
  have hσ_pos : 0 < σ := hA.isRegPotential.sigma_pos
  have hρ_pos : 0 < ρ := hA.rho_pos
  obtain ⟨xbar, hxbarD, hxbarF, hxbarB⟩ := hA.exists_admissible_sol
  obtain ⟨hxbar_top, _⟩ := hA.mem_closedBall_rho_of_bregmanDist_le hxbarB
  let S : Set X := {x ∈ D | F x = y ∧ R x ≠ ⊤}
  have hS_ne : S.Nonempty := ⟨xbar, hxbarD, hxbarF, hxbar_top⟩
  have hS_bdd : BddBelow ((fun x ↦ bregmanDistReal R ξ₀ x x₀) '' S) :=
    ⟨0, by
      rintro _ ⟨x, ⟨_, _, hx_top⟩, rfl⟩
      exact bregmanDistReal_nonneg_of_mem_subdiff hA.isRegPotential hA.mem_subdiff_x₀ hx_top⟩
  set m : ℝ := sInf ((fun x ↦ bregmanDistReal R ξ₀ x x₀) '' S)
  have hm_le_xbar : m ≤ bregmanDistReal R ξ₀ xbar x₀ :=
    csInf_le hS_bdd (mem_image_of_mem _ ⟨hxbarD, hxbarF, hxbar_top⟩)
  have hxbar_le_rho : bregmanDistReal R ξ₀ xbar x₀ ≤ σ * ρ ^ 2 := by
    rw [bregmanDistReal_def]
    have hbot : bregmanDist R ξ₀ xbar x₀ ≠ ⊥ := by
      intro hb
      have h1 := bregmanDist_ge_of_mem_subdiff hA.isRegPotential hA.mem_subdiff_x₀ xbar
      rw [hb] at h1; exact EReal.coe_ne_bot _ (le_bot_iff.mp h1)
    exact (EReal.toReal_le_toReal hxbarB hbot (EReal.coe_ne_top _)).trans_eq (EReal.toReal_coe _)
  have hex_seq : ∀ n : ℕ, ∃ u : X, u ∈ S ∧ bregmanDistReal R ξ₀ u x₀ < m + 1 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨_, ⟨u, huS, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (hS_ne.image _)
      (lt_add_of_pos_right m (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
    exact ⟨u, huS, hlt⟩
  choose u huS hu_lt using hex_seq
  obtain ⟨N, hN_lt⟩ := exists_nat_one_div_lt (by positivity : (0 : ℝ) < 3 * σ * ρ ^ 2)
  have hN_spec : 1 / ((N : ℝ) + 1) ≤ 3 * σ * ρ ^ 2 := hN_lt.le
  have hu_ball : ∀ n, u (n + N) ∈ Metric.closedBall x₀ (2 * ρ) := by
    intro n
    have h1 : 1 / (((n + N : ℕ) : ℝ) + 1) ≤ 3 * σ * ρ ^ 2 := by
      have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have hle_den : (N : ℝ) + 1 ≤ ((n + N : ℕ) : ℝ) + 1 := by
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
      calc 1 / (((n + N : ℕ) : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
            one_div_le_one_div_of_le hN1 hle_den
        _ ≤ 3 * σ * ρ ^ 2 := hN_spec
    have h2 : bregmanDistReal R ξ₀ (u (n + N)) x₀ ≤ σ * (2 * ρ) ^ 2 := by
      have hlt := hu_lt (n + N)
      have h4 : σ * (2 * ρ) ^ 2 = σ * ρ ^ 2 + 3 * σ * ρ ^ 2 := by ring
      linarith
    have hquad := bregmanDistReal_ge_of_mem_subdiff hA.isRegPotential hA.mem_subdiff_x₀
      (huS (n + N)).2.2
    have hsq : ‖u (n + N) - x₀‖ ^ 2 ≤ (2 * ρ) ^ 2 :=
      le_of_mul_le_mul_left (hquad.trans h2) hσ_pos
    have hnorm : ‖u (n + N) - x₀‖ ≤ 2 * ρ := by
      nlinarith [norm_nonneg (u (n + N) - x₀)]
    simpa [Metric.mem_closedBall, dist_eq_norm] using hnorm
  have hcomp : IsCompact (closure (toWeakSpace ℝ X '' Metric.closedBall x₀ (2 * ρ))) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded
      (TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace (H := X))
      Metric.isBounded_closedBall
  obtain ⟨xDag, φ, hφ_mono, hφ_weak⟩ :=
    TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp hu_ball
  have hF_lim : Tendsto (fun k ↦ F (u (φ k + N))) atTop (𝓝 y) := by
    have hconst : (fun k : ℕ ↦ F (u (φ k + N))) = fun _ ↦ y :=
      funext fun k ↦ (huS (φ k + N)).2.1
    rw [hconst]; exact tendsto_const_nhds
  obtain ⟨hxDagD, hxDagF⟩ := hA.weaklyClosedOn (fun k ↦ (huS (φ k + N)).1) hφ_weak hF_lim
  have hxDag_le_tail : ∀ K : ℕ, R xDag ≠ ⊤ ∧
      bregmanDistReal R ξ₀ xDag x₀ ≤ m + 1 / (((φ K + N : ℕ) : ℝ) + 1) := by
    intro K
    refine hA.bregmanDistReal_le_liminf_of_tendsto_weak (fun k ↦ (huS (φ (k + K) + N)).2.2)
      (hφ_weak.comp (tendsto_add_atTop_nat K)) (fun k ↦ ?_)
    have hmono : φ K ≤ φ (k + K) := hφ_mono.monotone (Nat.le_add_left K k)
    have hden : (0 : ℝ) < ((φ K + N : ℕ) : ℝ) + 1 := by positivity
    have hcast : (φ K : ℝ) ≤ (φ (k + K) : ℝ) := Nat.cast_le.mpr hmono
    have hden' : ((φ K + N : ℕ) : ℝ) + 1 ≤ ((φ (k + K) + N : ℕ) : ℝ) + 1 := by
      push_cast; linarith
    have hdiv : 1 / (((φ (k + K) + N : ℕ) : ℝ) + 1) ≤ 1 / (((φ K + N : ℕ) : ℝ) + 1) :=
      one_div_le_one_div_of_le hden hden'
    linarith [hu_lt (φ (k + K) + N)]
  have hxDag_top : R xDag ≠ ⊤ := (hxDag_le_tail 0).1
  have hxDag_le_m : bregmanDistReal R ξ₀ xDag x₀ ≤ m := by
    have hphi_top : Tendsto (fun K : ℕ ↦ (((φ K + N : ℕ) : ℝ) + 1)) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1
        (tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat N).comp hφ_mono.tendsto_atTop))
    have hinv : Tendsto (fun K : ℕ ↦ 1 / (((φ K + N : ℕ) : ℝ) + 1)) atTop (𝓝 0) := by
      simp only [one_div]; exact tendsto_inv_atTop_zero.comp hphi_top
    have hlim : Tendsto (fun K : ℕ ↦ m + 1 / (((φ K + N : ℕ) : ℝ) + 1)) atTop (𝓝 m) := by
      simpa using tendsto_const_nhds.add hinv
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim
      (Eventually.of_forall fun K ↦ (hxDag_le_tail K).2)
  refine ⟨xDag, ⟨hxDagD, hxDagF, hxDag_top, fun x hxD hxF hx_top ↦
    hxDag_le_m.trans (csInf_le hS_bdd (mem_image_of_mem _ ⟨hxD, hxF, hx_top⟩))⟩, ?_⟩
  rintro x' ⟨hx'D, hx'F, hx'_top, hx'_min⟩
  have h1_le : bregmanDistReal R ξ₀ xDag x₀ ≤ σ * ρ ^ 2 :=
    hxDag_le_m.trans (hm_le_xbar.trans hxbar_le_rho)
  have h2_le : bregmanDistReal R ξ₀ x' x₀ ≤ σ * ρ ^ 2 :=
    (hx'_min xDag hxDagD hxDagF hxDag_top).trans h1_le
  have hxDag_ball : xDag ∈ Metric.closedBall x₀ (2 * ρ) := by
    have hquad := bregmanDistReal_ge_of_mem_subdiff hA.isRegPotential hA.mem_subdiff_x₀ hxDag_top
    have hsq : ‖xDag - x₀‖ ^ 2 ≤ (2 * ρ) ^ 2 := by
      have : σ * ‖xDag - x₀‖ ^ 2 ≤ σ * (2 * ρ) ^ 2 := by
        nlinarith [hA.isRegPotential.sigma_pos, hA.rho_pos]
      exact le_of_mul_le_mul_left this hA.isRegPotential.sigma_pos
    have hnorm : ‖xDag - x₀‖ ≤ 2 * ρ := by nlinarith [norm_nonneg (xDag - x₀), hA.rho_pos]
    simpa [Metric.mem_closedBall, dist_eq_norm] using hnorm
  have hx'_ball : x' ∈ Metric.closedBall x₀ (2 * ρ) := by
    have hquad := bregmanDistReal_ge_of_mem_subdiff hA.isRegPotential hA.mem_subdiff_x₀ hx'_top
    have hsq : ‖x' - x₀‖ ^ 2 ≤ (2 * ρ) ^ 2 := by
      have : σ * ‖x' - x₀‖ ^ 2 ≤ σ * (2 * ρ) ^ 2 := by
        nlinarith [hA.isRegPotential.sigma_pos, hA.rho_pos]
      exact le_of_mul_le_mul_left this hA.isRegPotential.sigma_pos
    have hnorm : ‖x' - x₀‖ ≤ 2 * ρ := by nlinarith [norm_nonneg (x' - x₀), hA.rho_pos]
    simpa [Metric.mem_closedBall, dist_eq_norm] using hnorm
  set z : X := (1 / 2 : ℝ) • xDag + (1 / 2 : ℝ) • x'
  have hz_sol := hA.convex_sol_inter_closedBall ⟨hxDag_ball, hxDagF⟩ ⟨hx'_ball, hx'F⟩
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hcomb := (isRegPotential_iff_comb.mp hA.isRegPotential).2.2.2 hxDag_top hx'_top
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hcomb
  have hz_top : R z ≠ ⊤ := fun ht ↦ by
    dsimp only [z] at ht; rw [ht, EReal.top_add_coe] at hcomb
    exact EReal.coe_ne_top _ (top_le_iff.mp hcomb)
  rw [← EReal.coe_toReal hz_top (hA.isRegPotential.isProperPotential.ne_bot z),
    ← EReal.coe_add, EReal.coe_le_coe_iff] at hcomb
  have hz_min : bregmanDistReal R ξ₀ xDag x₀ ≤ bregmanDistReal R ξ₀ z x₀ :=
    hxDag_le_m.trans
      (csInf_le hS_bdd
        (mem_image_of_mem _ ⟨hA.closedBall_two_rho_subset hz_sol.1, hz_sol.2, hz_top⟩))
  rw [bregmanDistReal_eq_of_mem_subdiff hA.mem_subdiff_x₀ hxDag_top,
    bregmanDistReal_eq_of_mem_subdiff hA.mem_subdiff_x₀ hz_top] at hz_min
  have hx'_eq : bregmanDistReal R ξ₀ x' x₀ = bregmanDistReal R ξ₀ xDag x₀ :=
    le_antisymm (hx'_min xDag hxDagD hxDagF hxDag_top)
      (hxDag_le_m.trans (csInf_le hS_bdd (mem_image_of_mem _ ⟨hx'D, hx'F, hx'_top⟩)))
  rw [bregmanDistReal_eq_of_mem_subdiff hA.mem_subdiff_x₀ hx'_top,
    bregmanDistReal_eq_of_mem_subdiff hA.mem_subdiff_x₀ hxDag_top] at hx'_eq
  have hinner_z : ⟪ξ₀, z - x₀⟫_ℝ = (1 / 2) * ⟪ξ₀, xDag - x₀⟫_ℝ + (1 / 2) * ⟪ξ₀, x' - x₀⟫_ℝ := by
    have hdiff : z - x₀ = (1 / 2 : ℝ) • (xDag - x₀) + (1 / 2 : ℝ) • (x' - x₀) := by
      dsimp only [z]; module
    rw [hdiff, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hnorm_sq_le : σ * (1 / 2) * (1 / 2) * ‖xDag - x'‖ ^ 2 ≤ 0 := by linarith
  have hnorm_zero : ‖xDag - x'‖ = 0 := by
    have hpos : 0 < σ * (1 / 2) * (1 / 2) := by positivity [hA.isRegPotential.sigma_pos]
    have hsq0 : ‖xDag - x'‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hnorm_sq_le hpos
    nlinarith [norm_nonneg (xDag - x')]
  exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)).symm

/-- The unique $\mathcal{R}$-minimizing solution $x^\dagger$ of $F(x) = y$ in $\mathrm{dom}(F)$
minimizing $D_{\mathcal{R}}^{\xi_0}(x, x_0)$. -/
@[nolint defsWithUnderscore]
noncomputable def rMinimizer (R : X → EReal) (σ : ℝ) (F : X → Y) (D : Set X) (y : Y)
    (x₀ ξ₀ : X) (ρ : ℝ) (L : X → (X →L[ℝ] Y)) (η Lmax : ℝ) : X := by
  classical
  exact if h : InverseProblemAssumptions R σ F D y x₀ ξ₀ ρ L η Lmax then
    h.existsUnique_rMinimizer.choose
  else x₀

/-- Specification of `rMinimizer` under `InverseProblemAssumptions`. -/
theorem rMinimizer_spec (hA : InverseProblemAssumptions R σ F D y x₀ ξ₀ ρ L η Lmax) :
    let xDag := rMinimizer R σ F D y x₀ ξ₀ ρ L η Lmax
    xDag ∈ D ∧ F xDag = y ∧ R xDag ≠ ⊤ ∧
      ∀ x ∈ D, F x = y → R x ≠ ⊤ → bregmanDistReal R ξ₀ xDag x₀ ≤ bregmanDistReal R ξ₀ x x₀ := by
  dsimp only [rMinimizer]
  split_ifs
  exact hA.existsUnique_rMinimizer.choose_spec.1

/-- `rMinimizer` belongs to the domain $D$ of $F$. -/
theorem rMinimizer_mem_domain (hA : InverseProblemAssumptions R σ F D y x₀ ξ₀ ρ L η Lmax) :
    rMinimizer R σ F D y x₀ ξ₀ ρ L η Lmax ∈ D := (rMinimizer_spec hA).1

/-- `rMinimizer` solves $F(x^\dagger) = y$. -/
theorem rMinimizer_apply_eq (hA : InverseProblemAssumptions R σ F D y x₀ ξ₀ ρ L η Lmax) :
    F (rMinimizer R σ F D y x₀ ξ₀ ρ L η Lmax) = y := (rMinimizer_spec hA).2.1

/-- `rMinimizer` belongs to the effective domain of $\mathcal{R}$. -/
theorem rMinimizer_ne_top (hA : InverseProblemAssumptions R σ F D y x₀ ξ₀ ρ L η Lmax) :
    R (rMinimizer R σ F D y x₀ ξ₀ ρ L η Lmax) ≠ ⊤ := (rMinimizer_spec hA).2.2.1

/-- Minimality of `rMinimizer` among all solutions of $F(x) = y$ in
$D \cap \mathrm{dom}(\mathcal{R})$. -/
theorem bregmanDistReal_rMinimizer_le (hA : InverseProblemAssumptions R σ F D y x₀ ξ₀ ρ L η Lmax)
    {x : X} (hxD : x ∈ D) (hxF : F x = y) (hx_top : R x ≠ ⊤) :
    bregmanDistReal R ξ₀ (rMinimizer R σ F D y x₀ ξ₀ ρ L η Lmax) x₀ ≤
      bregmanDistReal R ξ₀ x x₀ :=
  (rMinimizer_spec hA).2.2.2 x hxD hxF hx_top

/-- Uniqueness characterization of `rMinimizer`. -/
theorem eq_rMinimizer_of_le (hA : InverseProblemAssumptions R σ F D y x₀ ξ₀ ρ L η Lmax)
    {x : X} (hxD : x ∈ D) (hxF : F x = y) (hx_top : R x ≠ ⊤)
    (hle : bregmanDistReal R ξ₀ x x₀ ≤
      bregmanDistReal R ξ₀ (rMinimizer R σ F D y x₀ ξ₀ ρ L η Lmax) x₀) :
    x = rMinimizer R σ F D y x₀ ξ₀ ρ L η Lmax := by
  classical
  have huniq := hA.existsUnique_rMinimizer.choose_spec.2 x ⟨hxD, hxF, hx_top, fun z hzD hzF hz_top ↦
    hle.trans (bregmanDistReal_rMinimizer_le hA hzD hzF hz_top)⟩
  dsimp only [rMinimizer]
  split_ifs
  exact huniq

/-- `rMinimizer` satisfies $D_{\mathcal{R}}^{\xi_0}(x^\dagger, x_0) \le \sigma \rho^2$ and hence
$x^\dagger \in B_\rho(x_0) \subseteq B_{2\rho}(x_0)$. -/
theorem rMinimizer_mem_closedBall_rho (hA : InverseProblemAssumptions R σ F D y x₀ ξ₀ ρ L η Lmax) :
    bregmanDistReal R ξ₀ (rMinimizer R σ F D y x₀ ξ₀ ρ L η Lmax) x₀ ≤ σ * ρ ^ 2 ∧
      rMinimizer R σ F D y x₀ ξ₀ ρ L η Lmax ∈ Metric.closedBall x₀ ρ := by
  obtain ⟨xbar, hxbarD, hxbarF, hxbarB⟩ := hA.exists_admissible_sol
  obtain ⟨hxbar_top, _⟩ := hA.mem_closedBall_rho_of_bregmanDist_le hxbarB
  have hxbar_real : bregmanDistReal R ξ₀ xbar x₀ ≤ σ * ρ ^ 2 := by
    rw [bregmanDistReal_def]
    have hbot : bregmanDist R ξ₀ xbar x₀ ≠ ⊥ := by
      intro hb
      have h1 := bregmanDist_ge_of_mem_subdiff hA.isRegPotential hA.mem_subdiff_x₀ xbar
      rw [hb] at h1; exact EReal.coe_ne_bot _ (le_bot_iff.mp h1)
    exact (EReal.toReal_le_toReal hxbarB hbot (EReal.coe_ne_top _)).trans_eq (EReal.toReal_coe _)
  have hle := (bregmanDistReal_rMinimizer_le hA hxbarD hxbarF hxbar_top).trans hxbar_real
  refine ⟨hle, ?_⟩
  have hquad := bregmanDistReal_ge_of_mem_subdiff hA.isRegPotential hA.mem_subdiff_x₀
    (rMinimizer_ne_top hA)
  have hsq : ‖rMinimizer R σ F D y x₀ ξ₀ ρ L η Lmax - x₀‖ ^ 2 ≤ ρ ^ 2 :=
    le_of_mul_le_mul_left (hquad.trans hle) hA.isRegPotential.sigma_pos
  have hnorm : ‖rMinimizer R σ F D y x₀ ξ₀ ρ L η Lmax - x₀‖ ≤ ρ := by
    nlinarith [norm_nonneg (rMinimizer R σ F D y x₀ ξ₀ ρ L η Lmax - x₀), hA.rho_pos]
  simpa [Metric.mem_closedBall, dist_eq_norm] using hnorm

/-- `rMinimizer` lies in $B_{2\rho}(x_0)$. -/
theorem rMinimizer_mem_closedBall_two_rho
    (hA : InverseProblemAssumptions R σ F D y x₀ ξ₀ ρ L η Lmax) :
    rMinimizer R σ F D y x₀ ξ₀ ρ L η Lmax ∈ Metric.closedBall x₀ (2 * ρ) := by
  have hb := (rMinimizer_mem_closedBall_rho hA).2
  simp only [Metric.mem_closedBall, dist_eq_norm] at hb ⊢
  linarith [hA.rho_pos]

/-- Orthogonal-kernel characterization of the $x_0$-minimum norm solution when
$\mathcal{R}(x) = \frac{1}{2} \|x\|^2$:
$x^\dagger - x_0 \in \ker(L(x^\dagger))^\perp$. -/
theorem rMinimizer_sub_mem_orthogonal_ker_quadratic
    (hA : InverseProblemAssumptions (fun z : X ↦ (((1 / 2 : ℝ) * ‖z‖ ^ 2 : ℝ) : EReal))
      σ F D y x₀ ξ₀ ρ L η Lmax) :
    rMinimizer (fun z : X ↦ (((1 / 2 : ℝ) * ‖z‖ ^ 2 : ℝ) : EReal))
      σ F D y x₀ ξ₀ ρ L η Lmax - x₀ ∈
      (LinearMap.ker (L (rMinimizer (fun z : X ↦ (((1 / 2 : ℝ) * ‖z‖ ^ 2 : ℝ) : EReal))
        σ F D y x₀ ξ₀ ρ L η Lmax) : X →ₗ[ℝ] Y))ᗮ := by
  set xDag := rMinimizer (fun z : X ↦ (((1 / 2 : ℝ) * ‖z‖ ^ 2 : ℝ) : EReal))
    σ F D y x₀ ξ₀ ρ L η Lmax
  have hξ₀_eq : ξ₀ = x₀ := by
    have hsub := toReal_add_inner_le_of_mem_subdiff hA.mem_subdiff_x₀
      (z := ξ₀) (EReal.coe_ne_top _)
    simp only [EReal.toReal_coe] at hsub
    have hsq : ‖ξ₀ - x₀‖ ^ 2 = ‖ξ₀‖ ^ 2 - 2 * ⟪ξ₀, x₀⟫_ℝ + ‖x₀‖ ^ 2 := norm_sub_sq_real _ _
    have hinner : ⟪ξ₀, ξ₀ - x₀⟫_ℝ = ‖ξ₀‖ ^ 2 - ⟪ξ₀, x₀⟫_ℝ := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq]
    have hnorm0 : ‖ξ₀ - x₀‖ ^ 2 ≤ 0 := by linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm hnorm0 (sq_nonneg _))))
  rw [Submodule.mem_orthogonal']
  intro w hw
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hw
  by_cases hw0 : w = 0
  · simp [hw0]
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hxDag_rho : ‖xDag - x₀‖ ≤ ρ := by
    have hb := (rMinimizer_mem_closedBall_rho hA).2
    rw [Metric.mem_closedBall, dist_eq_norm] at hb
    exact hb
  have hrho : 0 < ρ := hA.rho_pos
  have hquad_breg : ∀ z : X,
      bregmanDistReal (fun u : X ↦ (((1 / 2 : ℝ) * ‖u‖ ^ 2 : ℝ) : EReal)) ξ₀ z x₀ =
        (1 / 2) * ‖z - x₀‖ ^ 2 := by
    intro z
    rw [hξ₀_eq]
    rw [bregmanDistReal_eq_sub (R := fun u : X ↦ (((1 / 2 : ℝ) * ‖u‖ ^ 2 : ℝ) : EReal))
      (EReal.coe_ne_top _) (EReal.coe_ne_bot _) (EReal.coe_ne_top _) (EReal.coe_ne_bot _)]
    simp only [EReal.toReal_coe]
    have hnorm : ‖z‖ ^ 2 = ‖z - x₀‖ ^ 2 + 2 * ⟪x₀, z - x₀⟫_ℝ + ‖x₀‖ ^ 2 := by
      calc ‖z‖ ^ 2 = ‖(z - x₀) + x₀‖ ^ 2 := by congr 2; abel
        _ = ‖z - x₀‖ ^ 2 + 2 * ⟪z - x₀, x₀⟫_ℝ + ‖x₀‖ ^ 2 := norm_add_sq_real _ _
        _ = ‖z - x₀‖ ^ 2 + 2 * ⟪x₀, z - x₀⟫_ℝ + ‖x₀‖ ^ 2 := by rw [real_inner_comm]
    linarith
  have hpert : ∀ t : ℝ, |t| ≤ ρ / ‖w‖ → ‖xDag - x₀‖ ^ 2 ≤ ‖(xDag + t • w) - x₀‖ ^ 2 := by
    intro t ht
    have hz_ball : xDag + t • w ∈ Metric.closedBall x₀ (2 * ρ) := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have htw : ‖t • w‖ ≤ ρ := by
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_right ht (norm_nonneg w)).trans_eq
          (div_mul_cancel₀ ρ hw_pos.ne')
      calc ‖(xDag + t • w) - x₀‖ = ‖(xDag - x₀) + t • w‖ := by congr 1; abel
        _ ≤ ‖xDag - x₀‖ + ‖t • w‖ := norm_add_le _ _
        _ ≤ ρ + ρ := add_le_add hxDag_rho htw
        _ = 2 * ρ := by ring
    have hker : L xDag ((xDag + t • w) - xDag) = 0 := by
      rw [add_sub_cancel_left, map_smul, hw, smul_zero]
    have hFz : F (xDag + t • w) = y :=
      (apply_eq_of_sub_mem_ker_of_tangentialConeOn hA.tangentialConeOn
        hz_ball (rMinimizer_mem_closedBall_two_rho hA) hker).trans (rMinimizer_apply_eq hA)
    have hmin := bregmanDistReal_rMinimizer_le hA (hA.closedBall_two_rho_subset hz_ball)
      hFz (EReal.coe_ne_top _)
    rw [hquad_breg, hquad_breg] at hmin
    linarith
  set r₀ : ℝ := ρ / ‖w‖
  have hr₀ : 0 < r₀ := div_pos hrho hw_pos
  have hexp : ∀ t : ℝ, ‖(xDag + t • w) - x₀‖ ^ 2 =
      ‖xDag - x₀‖ ^ 2 + 2 * t * ⟪xDag - x₀, w⟫_ℝ + t ^ 2 * ‖w‖ ^ 2 := by
    intro t
    have : (xDag + t • w) - x₀ = (xDag - x₀) + t • w := by abel
    rw [this, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs]
    ring
  by_contra hne
  rcases lt_trichotomy ⟪xDag - x₀, w⟫_ℝ 0 with hlt | heq | hgt
  · set t : ℝ := min r₀ (-⟪xDag - x₀, w⟫_ℝ / ‖w‖ ^ 2)
    have ht_pos : 0 < t := lt_min hr₀ (div_pos (neg_pos.mpr hlt) (sq_pos_of_pos hw_pos))
    have ht_abs : |t| ≤ r₀ := by rw [abs_of_pos ht_pos]; exact min_le_left _ _
    have ht_le : t ≤ -⟪xDag - x₀, w⟫_ℝ / ‖w‖ ^ 2 := min_le_right _ _
    have hmul : t * ‖w‖ ^ 2 ≤ -⟪xDag - x₀, w⟫_ℝ :=
      (le_div_iff₀ (sq_pos_of_pos hw_pos)).mp ht_le
    have h1 := hpert t ht_abs
    rw [hexp] at h1
    nlinarith
  · exact hne heq
  · set t : ℝ := -min r₀ (⟪xDag - x₀, w⟫_ℝ / ‖w‖ ^ 2)
    have ht_neg : t < 0 := neg_lt_zero.mpr (lt_min hr₀ (div_pos hgt (sq_pos_of_pos hw_pos)))
    have ht_abs : |t| ≤ r₀ := by
      dsimp only [t]; rw [abs_neg, abs_of_pos (lt_min hr₀ (div_pos hgt (sq_pos_of_pos hw_pos)))]
      exact min_le_left _ _
    have ht_le : -t ≤ ⟪xDag - x₀, w⟫_ℝ / ‖w‖ ^ 2 := by
      dsimp only [t]; rw [neg_neg]; exact min_le_right _ _
    have hmul : (-t) * ‖w‖ ^ 2 ≤ ⟪xDag - x₀, w⟫_ℝ :=
      (le_div_iff₀ (sq_pos_of_pos hw_pos)).mp ht_le
    have h1 := hpert t ht_abs
    rw [hexp] at h1
    nlinarith

end RMinimizer

end Papers.arxiv_2404_03218
