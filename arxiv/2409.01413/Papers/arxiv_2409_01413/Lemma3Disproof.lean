module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Bergamaschi, Andrea Cristofari,
   Vyacheslav Kungurtsev, Francesco Rinaldi, "Probabilistic Iterative Hard Thresholding for
   Sparse Learning", arXiv:2409.01413, https://arxiv.org/abs/2409.01413. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_01413.Algorithm

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Universal Refutation of Lemma 3 in PIHT

This module formalizes the universal refutation of Lemma 3 (`\label{lem:gooddec2}`,
`main_rev_coap.tex:704–729`, `arXiv:2409.01413`), showing that condition `\eqref{cond_delta_b}`
is impossible for all `x ∈ sparseSet n K`, that the joint hypothesis bundles of both Lemma 3 and
its first-order-accuracy variant are unsatisfiable for every objective `f`, and that the standing
and remaining local hypotheses are jointly non-vacuous on `EuclideanSpace ℝ (Fin 2)`. All results
are proved in Lean with standard axioms.

## Main declarations

- `Papers.arxiv_2409_01413.errata_lemma3_cond_delta_b_impossible`: Strict inequality
  `a * ‖x - z‖ < δ ∧ a₄ * ‖x - z‖ < δ` for all `x ∈ sparseSet n K` and every `f`.
- `Papers.arxiv_2409_01413.errata_lemma3_cond_delta_b_firstOrder_impossible`: Strict inequality
  `a₁ * ‖x - z‖ < δ` in the first-order-accuracy regime for all `x ∈ sparseSet n K`.
- `Papers.arxiv_2409_01413.errata_lemma3_hypotheses_unsatisfiable`: Formal refutation showing
  that the joint hypotheses of Lemma 3 (`IsModelAccurate` + `\eqref{param_alpha}` +
  `\eqref{cond_delta_b}`) are unsatisfiable for every `f`.
- `Papers.arxiv_2409_01413.errata_lemma3_firstOrder_hypotheses_unsatisfiable`: Formal refutation
  for the first-order-accuracy variant (`IsFirstOrderAccurate`).
- `Papers.arxiv_2409_01413.errata_lemma3_standing_hypotheses_nonvacuous`: Joint non-vacuity
  witness on `EuclideanSpace ℝ (Fin 2)` (`K = 1`) satisfying all standing and remaining local
  hypotheses simultaneously.

## Source correspondence

Corresponds to `main_rev_coap.tex` (`arXiv:2409.01413`),
`\label{lem:gooddec2}` (lines 704–729, `\eqref{cond_delta_b}`, `\eqref{param_a}`,
`\eqref{param_alpha}`, `\eqref{eq:gooddec2}`). Since `norm_sub_pihtTrialPoint_le_sqrt_three` gives
`‖x - P_{I_k}(x - τ(∇f(x)) ∇f(x))‖ ≤ √3 * δ` while `√3 < 2 * √K` for all `K ≥ 1`, condition
`\eqref{cond_delta_b}` is universally violated for every `x ∈ sparseSet n K` and every `f`.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2409_01413

/-! ### 1. Universal impossibility of `\eqref{cond_delta_b}` and joint unsatisfiability -/

section Lemma3Refutation

private lemma sqrt_three_lt_two_mul_sqrt {K : ℕ} (hK1 : 1 ≤ K) :
    Real.sqrt 3 < 2 * Real.sqrt K := by
  have hK : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hsq : (Real.sqrt 3) ^ 2 < (2 * Real.sqrt K) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num), mul_pow, Real.sq_sqrt (by positivity)]
    linarith
  exact (sq_lt_sq₀ (Real.sqrt_nonneg 3) (by positivity)).mp hsq

private lemma one_div_mul_norm_sub_pihtTrialPoint_lt {n K : ℕ} (hKn : K ≤ n) {α δ D : ℝ}
    (hα : 0 ≤ α) (hδ : 0 < δ) (hD : Real.sqrt 3 < D)
    {x g : EuclideanSpace ℝ (Fin n)} (hx : x ∈ sparseSet n K) {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ sortingPerms (absVec (pihtClippedPoint α δ x g)))
    (v : EuclideanSpace ℝ (Fin n)) :
    (1 / D) * ‖x - pihtTrialPoint α δ (topKIndices K σ) x v‖ < δ := by
  have hD_pos : 0 < D := lt_trans (Real.sqrt_pos.mpr (by norm_num)) hD
  have hnorm := norm_sub_pihtTrialPoint_le_sqrt_three hKn hα hδ.le hx hσ v
  calc (1 / D) * ‖x - pihtTrialPoint α δ (topKIndices K σ) x v‖
      ≤ (1 / D) * (Real.sqrt 3 * δ) := mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ = (Real.sqrt 3 / D) * δ := by ring
    _ < 1 * δ := mul_lt_mul_of_pos_right ((div_lt_one hD_pos).mpr hD) hδ
    _ = δ := one_mul δ

/-- Universal impossibility of the trial-step norm lower bound `δ ≤ a * ‖x - z‖` (and its
`4 * α * κf * δmax` variant) for all `x ∈ sparseSet n K` and all objectives `f`: since
`‖x - z‖ ≤ √3 * δ` and `√3 < 2 * √K`, both `a * ‖x - z‖ < δ` and `a₄ * ‖x - z‖ < δ` hold
unconditionally. -/
theorem errata_lemma3_cond_delta_b_impossible {n K : ℕ} (hK1 : 1 ≤ K) (hKn : K ≤ n)
    {α δ δmax κf : ℝ} (hα : 0 < α) (hδ : 0 < δ) (hδmax : δ ≤ δmax) (hκf : 0 < κf)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) {x g : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ sparseSet n K) {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ sortingPerms (absVec (pihtClippedPoint α δ x g))) :
    let I := topKIndices K σ
    let z := pihtTrialPoint α δ I x (gradient f x)
    let a := 1 / (2 * α * κf * δmax + 2 * Real.sqrt K)
    let a₄ := 1 / (4 * α * κf * δmax + 2 * Real.sqrt K)
    a * ‖x - z‖ < δ ∧ a₄ * ‖x - z‖ < δ := by
  dsimp only
  have hδmax_pos : 0 < δmax := lt_of_lt_of_le hδ hδmax
  have hsqrt : Real.sqrt 3 < 2 * Real.sqrt K := sqrt_three_lt_two_mul_sqrt hK1
  have hpos2 : 0 < 2 * α * κf * δmax := by positivity
  have hpos4 : 0 < 4 * α * κf * δmax := by positivity
  exact ⟨one_div_mul_norm_sub_pihtTrialPoint_lt hKn hα.le hδ (by linarith only [hsqrt, hpos2])
    hx hσ (gradient f x),
    one_div_mul_norm_sub_pihtTrialPoint_lt hKn hα.le hδ (by linarith only [hsqrt, hpos4])
    hx hσ (gradient f x)⟩

/-- Universal impossibility of the first-order-accuracy variant `δ ≤ a₁ * ‖x - z‖` for all
`x ∈ sparseSet n K` and all objectives `f`, with `a₁ = 1 / (4 * α * κf + 2 * √K)`. -/
theorem errata_lemma3_cond_delta_b_firstOrder_impossible {n K : ℕ} (hK1 : 1 ≤ K) (hKn : K ≤ n)
    {α δ κf : ℝ} (hα : 0 < α) (hδ : 0 < δ) (hκf : 0 < κf)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) {x g : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ sparseSet n K) {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ sortingPerms (absVec (pihtClippedPoint α δ x g))) :
    let I := topKIndices K σ
    let z := pihtTrialPoint α δ I x (gradient f x)
    let a₁ := 1 / (4 * α * κf + 2 * Real.sqrt K)
    a₁ * ‖x - z‖ < δ := by
  dsimp only
  have hsqrt : Real.sqrt 3 < 2 * Real.sqrt K := sqrt_three_lt_two_mul_sqrt hK1
  have hpos : 0 < 4 * α * κf := by positivity
  exact one_div_mul_norm_sub_pihtTrialPoint_lt hKn hα.le hδ (by linarith only [hsqrt, hpos])
    hx hσ (gradient f x)

/-- Formal refutation showing that the joint hypotheses of the model-accurate descent result
(`Differentiable`, globally Lipschitz gradient, `IsModelAccurate`, `√K / (κf * δmax) < α`, and
`δ ≤ a * ‖x - z‖`) are unsatisfiable for every `f : EuclideanSpace ℝ (Fin n) → ℝ`. -/
theorem errata_lemma3_hypotheses_unsatisfiable {n K : ℕ} (hK1 : 1 ≤ K) (hKn : K ≤ n)
    {α δ δmax κf κg : ℝ} (hα : 0 < α) (hδ : 0 < δ) (hδmax : δ ≤ δmax) (hκf : 0 < κf)
    (_hκg : 0 ≤ κg) {x g : EuclideanSpace ℝ (Fin n)} (hx : x ∈ sparseSet n K)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ sortingPerms (absVec (pihtClippedPoint α δ x g)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    ¬ (Differentiable ℝ f ∧
      (∃ L : ℝ, 0 < L ∧ LipschitzWith (Real.toNNReal L) (gradient f)) ∧
      IsModelAccurate κf κg δ (topKIndices K σ) f x g ∧
      Real.sqrt K / (κf * δmax) < α ∧
      δ ≤ (1 / (2 * α * κf * δmax + 2 * Real.sqrt K)) *
        ‖x - pihtTrialPoint α δ (topKIndices K σ) x (gradient f x)‖) := by
  rintro ⟨_, _, _, _, hcond⟩
  have hpair := errata_lemma3_cond_delta_b_impossible hK1 hKn hα hδ hδmax hκf f hx hσ
  dsimp only at hpair
  exact (not_le.mpr hpair.1) hcond

/-- Formal refutation showing that the joint hypotheses of the first-order-accuracy variant
(`Differentiable`, globally Lipschitz gradient, `IsFirstOrderAccurate`, `√K / κf < α`, and
`δ ≤ a₁ * ‖x - z‖`) are unsatisfiable for every `f : EuclideanSpace ℝ (Fin n) → ℝ`. -/
theorem errata_lemma3_firstOrder_hypotheses_unsatisfiable {n K : ℕ} (hK1 : 1 ≤ K) (hKn : K ≤ n)
    {α δ κf κg : ℝ} (hα : 0 < α) (hδ : 0 < δ) (hκf : 0 < κf) (_hκg : 0 ≤ κg)
    {x g : EuclideanSpace ℝ (Fin n)} (hx : x ∈ sparseSet n K) {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ sortingPerms (absVec (pihtClippedPoint α δ x g)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    ¬ (Differentiable ℝ f ∧
      (∃ L : ℝ, 0 < L ∧ LipschitzWith (Real.toNNReal L) (gradient f)) ∧
      IsFirstOrderAccurate κf κg δ f x g ∧
      Real.sqrt K / κf < α ∧
      δ ≤ (1 / (4 * α * κf + 2 * Real.sqrt K)) *
        ‖x - pihtTrialPoint α δ (topKIndices K σ) x (gradient f x)‖) := by
  rintro ⟨_, _, _, _, hcond⟩
  have hlt :=
    errata_lemma3_cond_delta_b_firstOrder_impossible hK1 hKn hα hδ hκf f hx hσ
  dsimp only at hlt
  exact (not_le.mpr hlt) hcond

end Lemma3Refutation

/-! ### 2. Joint non-vacuity witness for standing and remaining local hypotheses -/

section NonVacuityWitness

/-- Joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` (`K = 1`) for the standing and
remaining local hypotheses: `f(u) = -u_0` at `x = (1, 0)^T ≠ 0` with `α = 20`, `δ = δmax = 1/4`,
`κf = 1/4`, and `κg = 1` satisfies sparsity, differentiability, Lipschitz gradient, sorting,
both `IsModelAccurate` and `IsFirstOrderAccurate`, the stepsize condition
`√1 / (κf * δmax) < α`, and `0 < c`, while `a * ‖x - z‖ < δ` fails as proved above. -/
theorem errata_lemma3_standing_hypotheses_nonvacuous :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ -u 0
    let x : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
    let g : EuclideanSpace ℝ (Fin 2) := gradient f x
    let σ : Equiv.Perm (Fin 2) := Equiv.refl (Fin 2)
    let I := topKIndices 1 σ
    let a : ℝ := 1 / (2 * 20 * (1 / 4) * (1 / 4) + 2 * Real.sqrt 1)
    let c : ℝ := (1 - 4 * a * Real.sqrt 1) / (2 * 20)
    x ∈ sparseSet 2 1 ∧
      x ≠ 0 ∧
      Differentiable ℝ f ∧
      LipschitzWith (Real.toNNReal 1) (gradient f) ∧
      σ ∈ sortingPerms (absVec (pihtClippedPoint 20 (1 / 4) x g)) ∧
      IsModelAccurate (1 / 4) 1 (1 / 4) I f x g ∧
      IsFirstOrderAccurate (1 / 4) 1 (1 / 4) f x g ∧
      Real.sqrt 1 / ((1 / 4) * (1 / 4)) < 20 ∧
      0 < c ∧
      a * ‖x - pihtTrialPoint 20 (1 / 4) I x (gradient f x)‖ < 1 / 4 := by
  intro f x g σ I a c
  let gVec : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-1, 0]
  have hgrad : ∀ u : EuclideanSpace ℝ (Fin 2), HasGradientAt f gVec u := fun _ ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hlin : f = ⇑(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) gVec) := by
      ext v
      rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
      simp [f, gVec]
    rw [hlin]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) gVec).hasFDerivAt
  have hg_eq : g = gVec := (hgrad x).gradient
  have hgrad_all : ∀ u, gradient f u = gVec := fun u ↦ (hgrad u).gradient
  have hDiff : Differentiable ℝ f := fun u ↦ (hgrad u).differentiableAt
  have hLip : LipschitzWith (Real.toNNReal 1) (gradient f) := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    rw [hgrad_all u, hgrad_all v, dist_self, Real.coe_toNNReal 1 zero_le_one, one_mul]
    exact dist_nonneg
  have hinact : inactiveSet x = {0} := by ext i; fin_cases i <;> simp [x]
  have hx_mem : x ∈ sparseSet 2 1 :=
    mem_sparseSet_iff.mpr (by rw [← card_inactiveSet_eq_l0Norm, hinact, Finset.card_singleton])
  have hx_ne : x ≠ 0 := fun h ↦ by
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [x] at h0
  have hg_val : g 0 = -1 ∧ g 1 = 0 := by rw [hg_eq]; simp [gVec]
  have hsort : σ ∈ sortingPerms (absVec (pihtClippedPoint 20 (1 / 4) x g)) := by
    rw [mem_sortingPerms_iff]
    intro i j hij
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact le_rfl
    · simp only [σ, Equiv.refl_apply, absVec_apply, pihtClippedPoint_apply]
      have hx1 : x 1 = 0 := by simp [x]
      rw [hx1, hg_val.2, mul_zero, sub_zero, abs_zero]
      exact abs_nonneg _
    · exact absurd hij (by decide)
    · exact le_rfl
  have hlin : ∀ y : EuclideanSpace ℝ (Fin 2), f y - f x - ⟪g, y - x⟫_ℝ = 0 := fun y ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [f, hg_val.1, hg_val.2]
    ring
  have hM : IsModelAccurate (1 / 4) 1 (1 / 4) I f x g := by
    rw [isModelAccurate_iff]
    intro y _
    refine ⟨by rw [hgrad_all y, hg_eq, sub_self, norm_zero]; norm_num, ?_⟩
    rw [hlin y, abs_zero]
    positivity
  have hFO : IsFirstOrderAccurate (1 / 4) 1 (1 / 4) f x g := by
    rw [isFirstOrderAccurate_iff]
    intro y _
    refine ⟨by rw [hgrad_all y, hg_eq, sub_self, norm_zero]; norm_num, ?_⟩
    rw [hlin y, abs_zero]
    positivity
  have hα_cond : Real.sqrt 1 / ((1 / 4 : ℝ) * (1 / 4)) < 20 := by
    rw [Real.sqrt_one]
    norm_num
  have hc_pos : 0 < c := by
    dsimp only [c, a]
    rw [Real.sqrt_one]
    norm_num
  have himp : a * ‖x - pihtTrialPoint 20 (1 / 4) I x (gradient f x)‖ < 1 / 4 := by
    have hlt : Real.sqrt 3 < 2 * 20 * (1 / 4) * (1 / 4) + 2 * Real.sqrt 1 := by
      have h3 : Real.sqrt 3 < 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      rw [Real.sqrt_one]
      linarith only [h3]
    exact one_div_mul_norm_sub_pihtTrialPoint_lt (by decide : 1 ≤ 2)
      (by norm_num : (0 : ℝ) ≤ 20) (by norm_num : (0 : ℝ) < 1 / 4) hlt hx_mem hsort
      (gradient f x)
  exact ⟨hx_mem, hx_ne, hDiff, hLip, hsort, hM, hFO, hα_cond, hc_pos, himp⟩

end NonVacuityWitness

end Papers.arxiv_2409_01413
