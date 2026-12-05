module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Betty Shea, Mark Schmidt, "Don't Be So
   Positive: Negative Step Sizes in Second-Order Methods", arXiv:2411.11224 (v1),
   https://arxiv.org/abs/2411.11224v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Zoutendijk
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2411_11224.Defs

import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Global Convergence of Ascent-Descent Methods (Proposition 1)

Formalization of Section 3 and Appendix B of *Don't Be So Positive: Negative Step Sizes in
Second-Order
Methods* (`arXiv:2411.11224v1`), proving Zoutendijk's condition and global convergence for
iterative methods that combine descent directions with positive step sizes and ascent directions
with negative step sizes under the signed Wolfe conditions.

## Main declarations

- **Sublevel invariance & strict descent**:
  `Papers.arxiv_2411_11224.strictAnti_and_mem_sublevelSet_of_signedWolfe`.
- **Ascent-step curvature and step-length bounds (Appendix B)**:
  `Papers.arxiv_2411_11224.ascent_grad_diff_inner_ge` (`\eqref{eq:prop1_proof_a}`),
  `Papers.arxiv_2411_11224.ascent_grad_diff_inner_le` (`\eqref{eq:prop1_proof_b}`),
  `Papers.arxiv_2411_11224.ascent_step_le` (`\eqref{eq:prop1_proof_c}`),
  `Papers.arxiv_2411_11224.ascent_zoutendijk_step_le`.
- **Unified Zoutendijk inequalities & Proposition 1**:
  `Papers.arxiv_2411_11224.signedWolfe_step_decrease`,
  `Papers.arxiv_2411_11224.signedWolfe_partial_sum_le`,
  `Papers.arxiv_2411_11224.prop_global_convergence_zoutendijk`,
  `Papers.arxiv_2411_11224.prop_global_convergence_tendsto`,
  `Papers.arxiv_2411_11224.prop_global_convergence`,
  `Papers.arxiv_2411_11224.prop_global_convergence_euclidean`.

## Source correspondence

Read against `negativeStepSize.tex` (`arXiv:2411.11224v1`):
- Proposition 1 (`\label{prop:global_convergence}`, lines 107–110):
  `prop_global_convergence` and `prop_global_convergence_euclidean`.
- Appendix B (`\label{sec:app_proofProp1}`, lines 227–283):
  - `\eqref{eq:prop1_proof_a}` (line 235): `ascent_grad_diff_inner_ge`.
  - `\eqref{eq:prop1_proof_b}` (line 249): `ascent_grad_diff_inner_le`.
  - `\eqref{eq:prop1_proof_c}` (line 261): `ascent_step_le`.
  - Single-step & telescoping decrease (lines 268–275): `signedWolfe_step_decrease`,
    `signedWolfe_partial_sum_le`.
  - Zoutendijk summability & vanishing limit (lines 277–279):
    `prop_global_convergence_zoutendijk`.
  - Full gradient convergence `‖∇ f (x k)‖ → 0` and global convergence
    `liminf_{k → ∞} ‖∇ f (x k)‖ = 0` (lines 280–282): `prop_global_convergence_tendsto` and
    `prop_global_convergence`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_11224

open Filter Optimization
open scoped Gradient InnerProductSpace RealInnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

section SublevelInvariance

/-! ### Monotone objective decrease and sublevel-set invariance -/

/-- Any trajectory `x (k + 1) = x k + α k • p k` satisfying `SatisfiesSignedWolfe` with `0 < c₁`
strictly decreases the objective at every step and remains inside `sublevelSet f (x 0)`. -/
theorem strictAnti_and_mem_sublevelSet_of_signedWolfe {f : E → ℝ} {x p : ℕ → E} {α : ℕ → ℝ}
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hstep : ∀ k, x (k + 1) = x k + α k • p k)
    (hwolfe : ∀ k, SatisfiesSignedWolfe f (x k) (p k) c₁ c₂ (α k)) :
    StrictAnti (fun k ↦ f (x k)) ∧ ∀ k, x k ∈ sublevelSet f (x 0) := by
  have hlt : ∀ k, f (x (k + 1)) < f (x k) := by
    intro k
    have harm : f (x k + α k • p k) ≤ f (x k) + c₁ * α k * ⟪∇ f (x k), p k⟫_ℝ :=
      (satisfiesSignedArmijo_iff _ _ _ _ _).mp (hwolfe k).armijo
    have hneg : α k * ⟪∇ f (x k), p k⟫_ℝ < 0 := (hwolfe k).step_mul_inner_neg
    have hprod : c₁ * α k * ⟪∇ f (x k), p k⟫_ℝ < 0 := by
      have h1 : c₁ * (α k * ⟪∇ f (x k), p k⟫_ℝ) < 0 := mul_neg_of_pos_of_neg hc₁ hneg
      linarith [show c₁ * α k * ⟪∇ f (x k), p k⟫_ℝ = c₁ * (α k * ⟪∇ f (x k), p k⟫_ℝ) by ring]
    rw [hstep k]
    linarith
  have hstrict : StrictAnti (fun k ↦ f (x k)) := strictAnti_nat_of_succ_lt hlt
  refine ⟨hstrict, fun k ↦ ?_⟩
  rw [mem_sublevelSet_iff]
  exact hstrict.antitone (Nat.zero_le k)

end SublevelInvariance

section StepDecreaseBounds

/-! ### Ascent and descent step-length and single-step decrease bounds -/

/-- Appendix B, `\eqref{eq:prop1_proof_a}`: for an ascent step `xNext = x + α • p` satisfying
`SatisfiesAscentCurvature f x p c₂ α`,
`(1 - c₂) * ⟪∇ f x, p⟫_ℝ ≤ ⟪∇ f x - ∇ f xNext, p⟫_ℝ`. -/
theorem ascent_grad_diff_inner_ge {f : E → ℝ} {x xNext p : E} {c₂ α : ℝ}
    (hstep : xNext = x + α • p)
    (hcurv : SatisfiesAscentCurvature f x p c₂ α) :
    (1 - c₂) * ⟪∇ f x, p⟫_ℝ ≤ ⟪∇ f x - ∇ f xNext, p⟫_ℝ := by
  rw [satisfiesAscentCurvature_iff, ← hstep] at hcurv
  rw [inner_sub_left]
  linarith [hcurv.2]

/-- Appendix B, `\eqref{eq:prop1_proof_b}`: for a nonpositive step `xNext = x + α • p` (`α ≤ 0`)
with `L`-Lipschitz gradient increment `‖∇ f x - ∇ f xNext‖ ≤ L * ‖x - xNext‖`,
`⟪∇ f x - ∇ f xNext, p⟫_ℝ ≤ -α * L * ‖p‖ ^ 2`. -/
theorem ascent_grad_diff_inner_le {f : E → ℝ} {x xNext p : E} {L α : ℝ}
    (hα : α ≤ 0) (hstep : xNext = x + α • p)
    (hlip : ‖∇ f x - ∇ f xNext‖ ≤ L * ‖x - xNext‖) :
    ⟪∇ f x - ∇ f xNext, p⟫_ℝ ≤ -α * L * ‖p‖ ^ 2 := by
  have hcs : ⟪∇ f x - ∇ f xNext, p⟫_ℝ ≤ ‖∇ f x - ∇ f xNext‖ * ‖p‖ :=
    real_inner_le_norm _ _
  have hdiff_norm : ‖x - xNext‖ = -α * ‖p‖ := by
    have hsub : x - xNext = (-α) • p := by
      rw [hstep]
      module
    rw [hsub, norm_smul, Real.norm_of_nonneg (neg_nonneg.mpr hα)]
  have h1 : ‖∇ f x - ∇ f xNext‖ * ‖p‖ ≤ L * (-α * ‖p‖) * ‖p‖ := by
    have hmul := mul_le_mul_of_nonneg_right hlip (norm_nonneg p)
    rwa [hdiff_norm] at hmul
  have h2 : L * (-α * ‖p‖) * ‖p‖ = -α * L * ‖p‖ ^ 2 := by ring
  linarith

/-- Appendix B, `\eqref{eq:prop1_proof_c}`: combining `\eqref{eq:prop1_proof_a}` and
`\eqref{eq:prop1_proof_b}` for an ascent direction `IsAscentDirection f x p` and negative step
`α < 0` with `c₂ < 1` and `0 < L` yields
`α ≤ -((1 - c₂) / L) * (⟪∇ f x, p⟫_ℝ / ‖p‖ ^ 2) < 0`. -/
theorem ascent_step_le {f : E → ℝ} {x xNext p : E} {c₂ L α : ℝ}
    (hc₂ : c₂ < 1) (hL : 0 < L)
    (hstep : xNext = x + α • p)
    (hasc : IsAscentDirection f x p) (hα : α < 0)
    (hcurv : SatisfiesAscentCurvature f x p c₂ α)
    (hlip : ‖∇ f x - ∇ f xNext‖ ≤ L * ‖x - xNext‖) :
    α ≤ -((1 - c₂) / L) * (⟪∇ f x, p⟫_ℝ / ‖p‖ ^ 2) ∧
      -((1 - c₂) / L) * (⟪∇ f x, p⟫_ℝ / ‖p‖ ^ 2) < 0 := by
  rw [isAscentDirection_iff] at hasc
  have hp_ne : p ≠ 0 := by
    intro hp0
    rw [hp0, inner_zero_right] at hasc
    exact lt_irrefl 0 hasc
  have hp_sq_pos : 0 < ‖p‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hp_ne)
  have h1 := ascent_grad_diff_inner_ge hstep hcurv
  have h2 := ascent_grad_diff_inner_le hα.le hstep hlip
  have h3 : (1 - c₂) * ⟪∇ f x, p⟫_ℝ ≤ -α * L * ‖p‖ ^ 2 := h1.trans h2
  have hL_p_pos : 0 < L * ‖p‖ ^ 2 := mul_pos hL hp_sq_pos
  have hdiv : ((1 - c₂) * ⟪∇ f x, p⟫_ℝ) / (L * ‖p‖ ^ 2) ≤ -α := by
    rw [div_le_iff₀ hL_p_pos]
    linarith
  have hrew : ((1 - c₂) * ⟪∇ f x, p⟫_ℝ) / (L * ‖p‖ ^ 2) =
      ((1 - c₂) / L) * (⟪∇ f x, p⟫_ℝ / ‖p‖ ^ 2) := by
    field_simp [hL.ne', hp_sq_pos.ne']
  have hpos_rhs : 0 < ((1 - c₂) / L) * (⟪∇ f x, p⟫_ℝ / ‖p‖ ^ 2) :=
    mul_pos (div_pos (sub_pos.mpr hc₂) hL) (div_pos hasc hp_sq_pos)
  exact ⟨by linarith, by linarith⟩

/-- Single-step Zoutendijk objective decrease for an ascent step with negative step size `α < 0`. -/
theorem ascent_zoutendijk_step_le {f : E → ℝ} {x xNext p : E} {c₁ c₂ L α : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : c₂ < 1) (hL : 0 < L)
    (hstep : xNext = x + α • p)
    (hasc : IsAscentDirection f x p) (hα : α < 0)
    (harm : SatisfiesSignedArmijo f x p c₁ α)
    (hcurv : SatisfiesAscentCurvature f x p c₂ α)
    (hlip : ‖∇ f x - ∇ f xNext‖ ≤ L * ‖x - xNext‖) :
    (c₁ * (1 - c₂) / L) * (⟪∇ f x, p⟫_ℝ ^ 2 / ‖p‖ ^ 2) ≤ f x - f xNext := by
  have hbound := (ascent_step_le hc₂ hL hstep hasc hα hcurv hlip).1
  rw [isAscentDirection_iff] at hasc
  rw [satisfiesSignedArmijo_iff, ← hstep] at harm
  have hc₁_inner_pos : 0 < c₁ * ⟪∇ f x, p⟫_ℝ := mul_pos hc₁ hasc
  have hmul : c₁ * ⟪∇ f x, p⟫_ℝ * α ≤
      c₁ * ⟪∇ f x, p⟫_ℝ * (-((1 - c₂) / L) * (⟪∇ f x, p⟫_ℝ / ‖p‖ ^ 2)) :=
    mul_le_mul_of_nonneg_left hbound hc₁_inner_pos.le
  have hrew1 : c₁ * α * ⟪∇ f x, p⟫_ℝ = c₁ * ⟪∇ f x, p⟫_ℝ * α := by ring
  have hrew2 : c₁ * ⟪∇ f x, p⟫_ℝ * (-((1 - c₂) / L) * (⟪∇ f x, p⟫_ℝ / ‖p‖ ^ 2)) =
      -((c₁ * (1 - c₂) / L) * (⟪∇ f x, p⟫_ℝ ^ 2 / ‖p‖ ^ 2)) := by
    ring
  linarith

/-- Single-step Zoutendijk objective decrease for a descent step with positive step size `0 < α`,
deduced directly from `Optimization.zoutendijk_step_le`. -/
theorem descent_zoutendijk_step_le {f : E → ℝ} {x xNext p : E} {c₁ c₂ L α : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : c₂ < 1) (hL : 0 < L)
    (hstep : xNext = x + α • p)
    (hdesc : IsDescentDirection f x p) (hα : 0 < α)
    (harm : SatisfiesSignedArmijo f x p c₁ α)
    (hcurv : SatisfiesDescentCurvature f x p c₂ α)
    (hlip : ‖∇ f x - ∇ f xNext‖ ≤ L * ‖x - xNext‖) :
    (c₁ * (1 - c₂) / L) * (⟪∇ f x, p⟫_ℝ ^ 2 / ‖p‖ ^ 2) ≤ f x - f xNext := by
  rw [isDescentDirection_iff] at hdesc
  rw [satisfiesSignedArmijo_iff, ← hstep] at harm
  rw [satisfiesDescentCurvature_iff, ← hstep] at hcurv
  have hlip' : ‖∇ f xNext - ∇ f x‖ ≤ L * ‖xNext - x‖ := by
    simpa only [norm_sub_rev] using hlip
  exact zoutendijk_step_le hc₁ hc₂ hL hα hstep hdesc harm hcurv.2 hlip'

/-- **Unified single-step decrease bound (Appendix B, lines 268–273)**: for either a descent step
(`α > 0`) or an ascent step (`α < 0`) satisfying `SatisfiesSignedWolfe`,
`f xNext ≤ f x - (c₁ * (1 - c₂) / L) * (cosineSimilarity f x p ^ 2 * ‖∇ f x‖ ^ 2)`. -/
theorem signedWolfe_step_decrease {f : E → ℝ} {x xNext p : E} {c₁ c₂ L α : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : c₂ < 1) (hL : 0 < L)
    (hstep : xNext = x + α • p)
    (hwolfe : SatisfiesSignedWolfe f x p c₁ c₂ α)
    (hlip : ‖∇ f x - ∇ f xNext‖ ≤ L * ‖x - xNext‖) :
    f xNext ≤ f x - (c₁ * (1 - c₂) / L) * (cosineSimilarity f x p ^ 2 * ‖∇ f x‖ ^ 2) := by
  have hraw : (c₁ * (1 - c₂) / L) * (⟪∇ f x, p⟫_ℝ ^ 2 / ‖p‖ ^ 2) ≤ f x - f xNext := by
    rcases hwolfe with ⟨harm, ⟨hdesc, hα, hcurv⟩ | ⟨hasc, hα, hcurv⟩⟩
    · exact descent_zoutendijk_step_le hc₁ hc₂ hL hstep hdesc hα harm hcurv hlip
    · exact ascent_zoutendijk_step_le hc₁ hc₂ hL hstep hasc hα harm hcurv hlip
  have hcos : cosineSimilarity f x p ^ 2 * ‖∇ f x‖ ^ 2 = ⟪∇ f x, p⟫_ℝ ^ 2 / ‖p‖ ^ 2 := by
    by_cases hg : ∇ f x = 0
    · simp [cosineSimilarity_of_gradient_eq_zero hg, hg]
    · exact sq_cosineSimilarity_mul_norm_sq hg
  rw [hcos]
  linarith

/-- **Telescoping partial-sum bound (Appendix B, line 275)**: summing `signedWolfe_step_decrease`
over iterations `0, ..., N - 1` gives
`f (x N) ≤ f (x 0) - (c₁ * (1 - c₂) / L) * ∑ j ∈ Finset.range N, cos² θ_j * ‖∇ f (x j)‖ ^ 2`. -/
theorem signedWolfe_partial_sum_le {f : E → ℝ} {x p : ℕ → E} {α : ℕ → ℝ} {c₁ c₂ L : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : c₂ < 1) (hL : 0 < L)
    (hstep : ∀ k, x (k + 1) = x k + α k • p k)
    (hwolfe : ∀ k, SatisfiesSignedWolfe f (x k) (p k) c₁ c₂ (α k))
    (hlip : ∀ k, ‖∇ f (x k) - ∇ f (x (k + 1))‖ ≤ L * ‖x k - x (k + 1)‖)
    (N : ℕ) :
    f (x N) ≤ f (x 0) - (c₁ * (1 - c₂) / L) *
      ∑ j ∈ Finset.range N, cosineSimilarity f (x j) (p j) ^ 2 * ‖∇ f (x j)‖ ^ 2 := by
  have hsum : ∑ j ∈ Finset.range N,
      (c₁ * (1 - c₂) / L) * (cosineSimilarity f (x j) (p j) ^ 2 * ‖∇ f (x j)‖ ^ 2) ≤
      f (x 0) - f (x N) := by
    calc ∑ j ∈ Finset.range N,
          (c₁ * (1 - c₂) / L) * (cosineSimilarity f (x j) (p j) ^ 2 * ‖∇ f (x j)‖ ^ 2)
        ≤ ∑ j ∈ Finset.range N, (f (x j) - f (x (j + 1))) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hj := signedWolfe_step_decrease hc₁ hc₂ hL (hstep j) (hwolfe j) (hlip j)
          linarith
      _ = f (x 0) - f (x N) := Finset.sum_range_sub' (fun j ↦ f (x j)) N
  rw [← Finset.mul_sum] at hsum
  linarith

end StepDecreaseBounds

section GlobalConvergence

/-! ### Proposition 1: Zoutendijk's condition and global convergence -/

/-- **Zoutendijk's condition for ascent-descent methods (Proposition 1, first part)**: if `f` is
bounded below on `sublevelSet f (x 0) ⊆ N`, `∇ f` is `L`-Lipschitz on `N`, and every step satisfies
`SatisfiesSignedWolfe` with `0 < c₁` and `c₂ < 1`, then `SatisfiesZoutendijk f x p` holds and
`cosineSimilarity f (x k) (p k) ^ 2 * ‖∇ f (x k)‖ ^ 2 → 0`. -/
theorem prop_global_convergence_zoutendijk {f : E → ℝ} {N : Set E} {x p : ℕ → E} {α : ℕ → ℝ}
    {c₁ c₂ L : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : c₂ < 1) (hL : 0 < L)
    (hbdd : BddBelow (f '' sublevelSet f (x 0)))
    (hsub : sublevelSet f (x 0) ⊆ N)
    (hlip : ∀ u ∈ N, ∀ v ∈ N, ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖)
    (hstep : ∀ k, x (k + 1) = x k + α k • p k)
    (hwolfe : ∀ k, SatisfiesSignedWolfe f (x k) (p k) c₁ c₂ (α k)) :
    SatisfiesZoutendijk f x p ∧
      Tendsto (fun k ↦ cosineSimilarity f (x k) (p k) ^ 2 * ‖∇ f (x k)‖ ^ 2) atTop (𝓝 0) := by
  have hmem : ∀ k, x k ∈ sublevelSet f (x 0) :=
    (strictAnti_and_mem_sublevelSet_of_signedWolfe hc₁ hstep hwolfe).2
  have hlip_step : ∀ k, ‖∇ f (x k) - ∇ f (x (k + 1))‖ ≤ L * ‖x k - x (k + 1)‖ := fun k ↦
    hlip (x k) (hsub (hmem k)) (x (k + 1)) (hsub (hmem (k + 1)))
  obtain ⟨m, hm⟩ := hbdd
  have hc_pos : 0 < c₁ * (1 - c₂) / L := div_pos (mul_pos hc₁ (sub_pos.mpr hc₂)) hL
  have hzout : SatisfiesZoutendijk f x p := by
    rw [satisfiesZoutendijk_iff]
    refine summable_of_sum_range_le
      (c := (L / (c₁ * (1 - c₂))) * (f (x 0) - m))
      (fun k ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) fun K ↦ ?_
    have hpart := signedWolfe_partial_sum_le hc₁ hc₂ hL hstep hwolfe hlip_step K
    have hmK : m ≤ f (x K) := hm ⟨x K, hmem K, rfl⟩
    have hsum_le : (c₁ * (1 - c₂) / L) *
        ∑ j ∈ Finset.range K, cosineSimilarity f (x j) (p j) ^ 2 * ‖∇ f (x j)‖ ^ 2 ≤
        f (x 0) - m := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsum_le
      (div_pos hL (mul_pos hc₁ (sub_pos.mpr hc₂))).le
    have hinv : (L / (c₁ * (1 - c₂))) * (c₁ * (1 - c₂) / L) = 1 := by
      field_simp [hc₁.ne', (sub_pos.mpr hc₂).ne', hL.ne']
    rwa [← mul_assoc, hinv, one_mul] at hmul
  exact ⟨hzout, hzout.tendsto_zero⟩

/-- **Full gradient convergence (Appendix B, line 281)**: adding the non-orthogonality margin
`NotOrthogonalToGradient f (x k) (p k) δ` (`0 < δ`) to `prop_global_convergence_zoutendijk`
yields `TendstoGradientZero f x` (`‖∇ f (x k)‖ → 0`). -/
theorem prop_global_convergence_tendsto {f : E → ℝ} {N : Set E} {x p : ℕ → E} {α : ℕ → ℝ}
    {c₁ c₂ L δ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : c₂ < 1) (hL : 0 < L) (hδ : 0 < δ)
    (hbdd : BddBelow (f '' sublevelSet f (x 0)))
    (hsub : sublevelSet f (x 0) ⊆ N)
    (hlip : ∀ u ∈ N, ∀ v ∈ N, ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖)
    (hstep : ∀ k, x (k + 1) = x k + α k • p k)
    (hnonorth : ∀ k, NotOrthogonalToGradient f (x k) (p k) δ)
    (hwolfe : ∀ k, SatisfiesSignedWolfe f (x k) (p k) c₁ c₂ (α k)) :
    TendstoGradientZero f x := by
  have htend_prod :=
    (prop_global_convergence_zoutendijk hc₁ hc₂ hL hbdd hsub hlip hstep hwolfe).2
  have hδ_sq_pos : 0 < δ ^ 2 := sq_pos_of_pos hδ
  have hsq_tend : Tendsto (fun k ↦ ‖∇ f (x k)‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ sq_nonneg _) (fun k ↦ ?_)
      (by simpa using htend_prod.div_const (δ ^ 2))
    have hcos_sq : δ ^ 2 ≤ cosineSimilarity f (x k) (p k) ^ 2 :=
      (hnonorth k).sq_le hδ.le
    rw [le_div_iff₀ hδ_sq_pos]
    calc ‖∇ f (x k)‖ ^ 2 * δ ^ 2 = δ ^ 2 * ‖∇ f (x k)‖ ^ 2 := by ring
      _ ≤ cosineSimilarity f (x k) (p k) ^ 2 * ‖∇ f (x k)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hcos_sq (sq_nonneg _)
  rw [tendstoGradientZero_iff]
  have hsqrt : Tendsto (fun k ↦ Real.sqrt (‖∇ f (x k)‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hsq_tend
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt

/-- **Proposition 1**: Consider any iterative update
`x (k + 1) = x k + α k • p k` where `p k` is uniformly non-orthogonal to `∇ f (x k)`
(`NotOrthogonalToGradient f (x k) (p k) δ` with `0 < δ`) and step sizes `α k` satisfy the signed
Wolfe conditions (`SatisfiesSignedWolfe f (x k) (p k) c₁ c₂ (α k)` with `0 < c₁` and `c₂ < 1`,
in particular `0 < c₁ < c₂ < 1`). If `f` is bounded below on `E` and `∇ f` is `L`-Lipschitz
continuous on a domain `N` containing `sublevelSet f (x 0)`, then the algorithm satisfies
Zoutendijk's condition (`SatisfiesZoutendijk f x p`), `‖∇ f (x k)‖ → 0` (`TendstoGradientZero`),
and is globally convergent (`IsGloballyConvergent f x`). -/
theorem prop_global_convergence {f : E → ℝ} {N : Set E} {x p : ℕ → E} {α : ℕ → ℝ}
    {c₁ c₂ L δ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : c₂ < 1) (hL : 0 < L) (hδ : 0 < δ)
    (hbdd : BddBelow (Set.range f))
    (hsub : sublevelSet f (x 0) ⊆ N)
    (hlip : ∀ u ∈ N, ∀ v ∈ N, ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖)
    (hstep : ∀ k, x (k + 1) = x k + α k • p k)
    (hnonorth : ∀ k, NotOrthogonalToGradient f (x k) (p k) δ)
    (hwolfe : ∀ k, SatisfiesSignedWolfe f (x k) (p k) c₁ c₂ (α k)) :
    SatisfiesZoutendijk f x p ∧ TendstoGradientZero f x ∧ IsGloballyConvergent f x := by
  have hbdd_sub : BddBelow (f '' sublevelSet f (x 0)) :=
    hbdd.mono (Set.image_subset_range f (sublevelSet f (x 0)))
  have hzout :=
    (prop_global_convergence_zoutendijk hc₁ hc₂ hL hbdd_sub hsub hlip hstep hwolfe).1
  have htend :=
    prop_global_convergence_tendsto hc₁ hc₂ hL hδ hbdd_sub hsub hlip hstep hnonorth hwolfe
  exact ⟨hzout, htend, htend.isGloballyConvergent⟩

/-- Specialization of Proposition 1 to `ℝ^n`
(`EuclideanSpace ℝ (Fin n)`). -/
theorem prop_global_convergence_euclidean {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {N : Set (EuclideanSpace ℝ (Fin n))} {x p : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ}
    {c₁ c₂ L δ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : c₂ < 1) (hL : 0 < L) (hδ : 0 < δ)
    (hbdd : BddBelow (Set.range f))
    (hsub : sublevelSet f (x 0) ⊆ N)
    (hlip : ∀ u ∈ N, ∀ v ∈ N, ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖)
    (hstep : ∀ k, x (k + 1) = x k + α k • p k)
    (hnonorth : ∀ k, NotOrthogonalToGradient f (x k) (p k) δ)
    (hwolfe : ∀ k, SatisfiesSignedWolfe f (x k) (p k) c₁ c₂ (α k)) :
    SatisfiesZoutendijk f x p ∧ TendstoGradientZero f x ∧ IsGloballyConvergent f x :=
  prop_global_convergence hc₁ hc₂ hL hδ hbdd hsub hlip hstep hnonorth hwolfe

end GlobalConvergence

end Papers.arxiv_2411_11224
