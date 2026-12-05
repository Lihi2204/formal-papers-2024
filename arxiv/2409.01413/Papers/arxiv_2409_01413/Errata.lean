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

public import Papers.arxiv_2409_01413.ErrataAlgorithm

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Convergence and Parameter-Bound Counterexamples for Compiled Source Discrepancies in PIHT

This module formalizes concrete counterexamples on `EuclideanSpace ℝ (Fin 2)` with globally
smooth, Lipschitz-gradient objectives for Theorem 4 (full-norm clipping stall and strictly sparse
cluster points) and the parameter bounds `\eqref{eq:thmvarf}` and `\eqref{eq:thmetaacc}` in
`arXiv:2409.01413` (`main_rev_coap.tex`), building on `ErrataBasic` and `ErrataAlgorithm`. All
results are proved in Lean with standard axioms.

## Main declarations

- `Papers.arxiv_2409_01413.errata_thm3_full_clipping_stall`: Deterministic trajectory under the
  literal acceptance rule where `∑ δ_k^2 < ∞`, yet `‖[∇ f(x_k)]_{I_k}‖ = 100` never tends to `0`
  and the limit is neither Basic Feasible nor `LBar`-stationary.
- `Papers.arxiv_2409_01413.errata_thm3_strict_sparse_cluster_not_bf`: Trajectory converging to
  `0` (`‖0‖_0 < K`) with `[∇ f(x_k)]_{I_k} = 0` for all `k`, where `0` is neither Basic
  Feasible nor `LBar`-stationary.
- `Papers.arxiv_2409_01413.errata_lemma5_eps_f_factor_half`: Counterexample showing that
  `\eqref{eq:thmvarf}` (`εf ≤ min {κf, η₁ * η₂}`) allows objective increase on accepted steps.
- `Papers.arxiv_2409_01413.errata_thm2_eta2_bound_subspace`: Counterexample showing that
  `\eqref{eq:thmetaacc}` (`η₂ ≥ 3 * κf * α`) allows objective increase under `IsAcceptedLiteral`
  on `A_k ∩ B_k^c`.
-/

public section

open Filter Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2409_01413

/-! ### 8. Theorem 4 full-norm clipping stall and strictly sparse cluster points -/

section Theorem3Errata

private lemma errataThm3Stall_step (k : ℕ) :
    let x : ℕ → EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
    let δ : ℕ → ℝ := fun k ↦ (1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ k
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ (-100 : ℝ) * u 0 + 10000 * u 1
    let g : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ gradient f (x k)
    let σ : ℕ → Equiv.Perm (Fin 2) := fun _ ↦ Equiv.refl (Fin 2)
    let I : ℕ → Finset (Fin 2) := fun k ↦ topKIndices 1 (σ k)
    let xHat : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ pihtTrialPoint 1 (δ k) (I k) (x k) (g k)
    x k ∈ sparseSet 2 1 ∧
      0 < δ k ∧ δ k ≤ 1 / 4 ∧
      σ k ∈ sortingPerms (absVec (pihtClippedPoint 1 (δ k) (x k) (g k))) ∧
      IsModelAccurate 8 1 (δ k) (I k) f (x k) (g k) ∧
      δ k ≤ min (1 / (24 : ℝ)) ((1 - 1 / 2) / (2 * 1 + 8 * (1 / 4))) *
        ‖subspaceProj (I k) (g k)‖ ∧
      ¬ IsAcceptedLiteral (1 / 2) 24 (δ k) (I k) (g k) (f (x k)) (f (xHat k)) ∧
      x (k + 1) = nextIterate (x k) (xHat k) false ∧
      δ (k + 1) = nextRadius 2 (1 / 4) (δ k) false ∧
      ‖subspaceProj (I k) (gradient f (x k))‖ = 100 := by
  intro x δ f g σ I xHat
  have hf_eq : f = errataCoordLinear (-100) 10000 := by
    ext u; simp [errataCoordLinear_apply, f]
  have hgrad_eq : ∀ u, gradient f u = errataVec2 (-100) 10000 :=
    hf_eq ▸ errataCoordLinear_gradient_eq (-100) 10000
  have hinact : inactiveSet (x k) = {0} := by ext i; fin_cases i <;> simp [x]
  have hx_feas : x k ∈ sparseSet 2 1 := by
    rw [mem_sparseSet_iff, ← card_inactiveSet_eq_l0Norm, hinact, Finset.card_singleton]
  have hI_eq : I k = {0} := by ext i; fin_cases i <;> simp [I, σ, mem_topKIndices_iff]
  have hδ_pos : 0 < δ k := by simp only [δ]; positivity
  have hpow_le : ((2 : ℝ)⁻¹) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hδ_le : δ k ≤ 1 / 4 := by dsimp only [δ]; nlinarith
  have hg_eq : g k = errataVec2 (-100) 10000 := hgrad_eq (x k)
  have hg_norm_sq : ‖g k‖ ^ 2 = 100010000 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hg_eq]
    norm_num [errataVec2_zero, errataVec2_one]
  have hg_norm_ge : 10000 < ‖g k‖ := by nlinarith [norm_nonneg (g k)]
  have hscale : clippedStepScale 1 (δ k) (g k) = δ k / ‖g k‖ :=
    clippedStepScale_eq_div_of_le zero_lt_one
      (fun h ↦ by rw [h, norm_zero] at hg_norm_ge; linarith) (by linarith)
  have hsort : σ k ∈ sortingPerms (absVec (pihtClippedPoint 1 (δ k) (x k) (g k))) := by
    have hsc_pos : 0 < clippedStepScale 1 (δ k) (g k) := by rw [hscale]; positivity
    have hsc_lt : clippedStepScale 1 (δ k) (g k) < 1 / 40000 := by
      rw [hscale, div_lt_iff₀ (by linarith)]; linarith
    have hp0 : pihtClippedPoint 1 (δ k) (x k) (g k) 0 =
        1 + 100 * clippedStepScale 1 (δ k) (g k) := by
      rw [pihtClippedPoint_apply, hg_eq]; simp [x, errataVec2_zero]; ring
    have hp1 : pihtClippedPoint 1 (δ k) (x k) (g k) 1 =
        -(10000 * clippedStepScale 1 (δ k) (g k)) := by
      rw [pihtClippedPoint_apply, hg_eq]; simp [x, errataVec2_one]; ring
    refine errataRefl_mem_sortingPerms_absVec_fin_two ?_
    rw [hp0, hp1, abs_neg, abs_of_pos (by nlinarith), abs_of_pos (by nlinarith)]
    nlinarith
  have hAcc : IsModelAccurate 8 1 (δ k) (I k) f (x k) (g k) := by
    rw [hg_eq, hf_eq]
    exact errataCoordLinear_isModelAccurate 8 1 (δ k) (by norm_num) zero_le_one hδ_pos.le (I k)
      (-100) 10000 (x k)
  have hgI_norm : ‖subspaceProj (I k) (g k)‖ = 100 := by
    have hsq : ‖subspaceProj (I k) (g k)‖ ^ 2 = 10000 := by
      rw [norm_subspaceProj_sq, hI_eq, Finset.sum_singleton, hg_eq]
      norm_num [errataVec2_zero]
    nlinarith [norm_nonneg (subspaceProj (I k) (g k))]
  have hcond : δ k ≤ min (1 / (24 : ℝ)) ((1 - 1 / 2) / (2 * 1 + 8 * (1 / 4))) *
      ‖subspaceProj (I k) (g k)‖ := by
    rw [hgI_norm]
    have hmin : min (1 / (24 : ℝ)) ((1 - 1 / 2) / (2 * 1 + 8 * (1 / 4))) * 100 = 25 / 6 := by
      norm_num
    linarith
  have hnot_acc : ¬ IsAcceptedLiteral (1 / 2) 24 (δ k) (I k) (g k) (f (x k)) (f (xHat k)) := by
    rw [isAcceptedLiteral_iff, hgI_norm]
    rintro ⟨h1, _⟩
    have hxHat0 : xHat k 0 = 1 + 100 * δ k / ‖g k‖ := by
      dsimp only [xHat]
      rw [pihtTrialPoint_apply, ite_eq_left (by rw [hI_eq]; simp), hscale, hg_eq]
      simp [x, errataVec2_zero]; ring
    have hxHat1 : xHat k 1 = 0 := by simp [xHat, hI_eq]
    have hdiff_val : f (x k) - f (xHat k) = 10000 * δ k / ‖g k‖ := by
      simp [f, x, hxHat0, hxHat1]; ring
    rw [hdiff_val] at h1
    have h2 : (1 / 2 : ℝ) * (100 * δ k) ≤ 10000 * δ k / ‖g k‖ :=
      (le_div_iff₀ (by positivity)).mp h1
    have h2' : 50 * δ k ≤ 10000 * δ k / ‖g k‖ := by linarith
    have h3 : (50 * δ k) * ‖g k‖ ≤ 10000 * δ k := (le_div_iff₀ (by linarith)).mp h2'
    nlinarith
  have hx_next : x (k + 1) = nextIterate (x k) (xHat k) false := (nextIterate_false _ _).symm
  have hδ_next : δ (k + 1) = nextRadius 2 (1 / 4) (δ k) false := by
    rw [nextRadius_false]; simp only [δ, pow_succ]; ring
  exact ⟨hx_feas, hδ_pos, hδ_le, hsort, hAcc, hcond, hnot_acc, hx_next, hδ_next, hgI_norm⟩

/-- Deterministic trajectory counterexample for Theorem 4 under the literal acceptance rule
`IsAcceptedLiteral`: on `EuclideanSpace ℝ (Fin 2)` with `K = 1`, `f(u) = -100 * u 0 + 10000 * u 1`,
`x_k = (1, 0)^T`, `δ_k = (1/4) * 2⁻¹ ^ k`, `γ = 2`, `α = 1`, `η₁ = 1/2`, `η₂ = 24`, every step
satisfies all hypotheses of Algorithm 1 and Lemma 4 (`Summable (fun k ↦ (δ_k) ^ 2)`), yet every
step rejects, `x_k` stays at `(1, 0)^T`, `‖[∇ f(x_k)]_{I_k}‖ = 100` never tends to `0`, and
`(1, 0)^T` is neither Basic Feasible nor `LBar`-stationary. -/
theorem errata_thm3_full_clipping_stall :
    let x : ℕ → EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
    let δ : ℕ → ℝ := fun k ↦ (1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ k
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ (-100 : ℝ) * u 0 + 10000 * u 1
    let g : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ gradient f (x k)
    let σ : ℕ → Equiv.Perm (Fin 2) := fun _ ↦ Equiv.refl (Fin 2)
    let I : ℕ → Finset (Fin 2) := fun k ↦ topKIndices 1 (σ k)
    let xHat : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ pihtTrialPoint 1 (δ k) (I k) (x k) (g k)
    let xStar : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
    Differentiable ℝ f ∧
      LipschitzWith 0 (gradient f) ∧
      Summable (fun k ↦ (δ k) ^ 2) ∧
      Tendsto x atTop (𝓝 xStar) ∧
      (∀ k : ℕ,
        x k ∈ sparseSet 2 1 ∧
        0 < δ k ∧ δ k ≤ 1 / 4 ∧
        σ k ∈ sortingPerms (absVec (pihtClippedPoint 1 (δ k) (x k) (g k))) ∧
        IsModelAccurate 8 1 (δ k) (I k) f (x k) (g k) ∧
        δ k ≤ min (1 / (24 : ℝ)) ((1 - 1 / 2) / (2 * 1 + 8 * (1 / 4))) *
          ‖subspaceProj (I k) (g k)‖ ∧
        ¬ IsAcceptedLiteral (1 / 2) 24 (δ k) (I k) (g k) (f (x k)) (f (xHat k)) ∧
        x (k + 1) = nextIterate (x k) (xHat k) false ∧
        δ (k + 1) = nextRadius 2 (1 / 4) (δ k) false ∧
        ‖subspaceProj (I k) (gradient f (x k))‖ = 100) ∧
      ¬ IsBasicFeasible 1 f xStar ∧
      (∀ LBar : ℝ, 0 < LBar → ¬ IsLStationary 1 LBar f xStar) := by
  intro x δ f g σ I xHat xStar
  have hf_eq : f = errataCoordLinear (-100) 10000 := by
    ext u; simp [errataCoordLinear_apply, f]
  have hgrad_eq : ∀ u, gradient f u = errataVec2 (-100) 10000 :=
    hf_eq ▸ errataCoordLinear_gradient_eq (-100) 10000
  have hDiff : Differentiable ℝ f := hf_eq ▸ errataCoordLinear_differentiable (-100) 10000
  have hLip : LipschitzWith 0 (gradient f) :=
    hf_eq ▸ errataCoordLinear_lipschitzWith_gradient (-100) 10000
  have hsum : Summable (fun k ↦ (δ k) ^ 2) := by
    have hgeom : Summable (fun k : ℕ ↦ ((4 : ℝ)⁻¹) ^ k) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hfun : (fun k : ℕ ↦ (δ k) ^ 2) = fun k : ℕ ↦ (1 / 16 : ℝ) * ((4 : ℝ)⁻¹) ^ k := by
      ext k
      simp only [δ, mul_pow, ← pow_mul]
      rw [mul_comm k 2, pow_mul]
      norm_num
    rw [hfun]
    exact hgeom.mul_left _
  have hnot_bf : ¬ IsBasicFeasible 1 f xStar := by
    intro hbf
    have h0 := (isBasicFeasible_iff_forall_inactive.mp hbf).2.2 0 (by simp [xStar])
    rw [hgrad_eq] at h0
    simp [errataVec2_zero] at h0
  have hnot_stat : ∀ LBar : ℝ, 0 < LBar → ¬ IsLStationary 1 LBar f xStar :=
    fun LBar hL hstat ↦ hnot_bf (hstat.isBasicFeasible (by decide) (by decide) hL)
  exact ⟨hDiff, hLip, hsum, tendsto_const_nhds, errataThm3Stall_step, hnot_bf, hnot_stat⟩

/-- Counterexample showing that a strictly sparse cluster point (`‖x*‖_0 < K < n`) with
`[∇ f(x_k)]_{I_k} = 0` for every `k` need not be Basic Feasible or `LBar`-stationary: on
`EuclideanSpace ℝ (Fin 2)` with `K = 1`, `f(u) = u 1`, `x_k = (2⁻¹ ^ k, 0)^T`, `δ_k = 4⁻¹ ^ k`,
and `g_k = (0, 1)^T`, `σ_k = Equiv.refl (Fin 2)` sorts `|pihtClippedPoint 1 (δ_k) (x_k) (g_k)|`,
`subspaceProj (topKIndices 1 (σ_k)) (gradient f (x_k)) = 0` for all `k`, `x_k → 0`,
`0 ∈ sparseSet 2 1` (`0.l0Norm = 0 < 1`), and yet `¬ IsBasicFeasible 1 f 0` and
`∀ LBar > 0, ¬ IsLStationary 1 LBar f 0`. -/
theorem errata_thm3_strict_sparse_cluster_not_bf :
    let x : ℕ → EuclideanSpace ℝ (Fin 2) :=
      fun k ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![(2 : ℝ)⁻¹ ^ k, 0]
    let δ : ℕ → ℝ := fun k ↦ (4 : ℝ)⁻¹ ^ k
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ (0 : ℝ) * u 0 + 1 * u 1
    let g : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ gradient f (x k)
    let σ : Equiv.Perm (Fin 2) := Equiv.refl (Fin 2)
    let I := topKIndices 1 σ
    Differentiable ℝ f ∧
      LipschitzWith 0 (gradient f) ∧
      (∀ k : ℕ, x k ∈ sparseSet 2 1) ∧
      Summable (fun k ↦ (δ k) ^ 2) ∧
      Tendsto x atTop (𝓝 (0 : EuclideanSpace ℝ (Fin 2))) ∧
      (∀ k : ℕ, σ ∈ sortingPerms (absVec (pihtClippedPoint 1 (δ k) (x k) (g k)))) ∧
      (∀ k : ℕ, ‖subspaceProj I (gradient f (x k))‖ = 0) ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ sparseSet 2 1 ∧
      (0 : EuclideanSpace ℝ (Fin 2)).l0Norm < 1 ∧
      ¬ IsBasicFeasible 1 f 0 ∧
      (∀ LBar : ℝ, 0 < LBar → ¬ IsLStationary 1 LBar f 0) := by
  intro x δ f g σ I
  have hf_eq : f = errataCoordLinear 0 1 := by
    ext u; simp [errataCoordLinear_apply, f]
  have hgrad_eq : ∀ u, gradient f u = errataVec2 0 1 :=
    hf_eq ▸ errataCoordLinear_gradient_eq 0 1
  have hDiff : Differentiable ℝ f := hf_eq ▸ errataCoordLinear_differentiable 0 1
  have hLip : LipschitzWith 0 (gradient f) :=
    hf_eq ▸ errataCoordLinear_lipschitzWith_gradient 0 1
  have hx_feas : ∀ k : ℕ, x k ∈ sparseSet 2 1 := fun k ↦ by
    have hinact : inactiveSet (x k) = {0} := by
      ext i; fin_cases i <;> simp [x]
    rw [mem_sparseSet_iff, ← card_inactiveSet_eq_l0Norm, hinact, Finset.card_singleton]
  have hsum : Summable (fun k ↦ (δ k) ^ 2) := by
    have hgeom : Summable (fun k : ℕ ↦ ((16 : ℝ)⁻¹) ^ k) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hfun : (fun k : ℕ ↦ (δ k) ^ 2) = fun k : ℕ ↦ ((16 : ℝ)⁻¹) ^ k := by
      ext k; simp only [δ, ← pow_mul]; rw [mul_comm, pow_mul]; norm_num
    rw [hfun]
    exact hgeom
  have htend : Tendsto x atTop (𝓝 (0 : EuclideanSpace ℝ (Fin 2))) := by
    have ht0 : Tendsto (fun k : ℕ ↦ ((2 : ℝ)⁻¹) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm : (fun k : ℕ ↦ ‖x k - 0‖) = fun k : ℕ ↦ ((2 : ℝ)⁻¹) ^ k := by
      ext k
      have hsq : ‖x k - 0‖ ^ 2 = (((2 : ℝ)⁻¹) ^ k) ^ 2 := by
        rw [sub_zero, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        simp [x]
      exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    rw [hnorm]
    exact ht0
  have hsort : ∀ k : ℕ, σ ∈ sortingPerms (absVec (pihtClippedPoint 1 (δ k) (x k) (g k))) := by
    intro k
    have hg_eq : g k = errataVec2 0 1 := hgrad_eq (x k)
    have hg_norm : ‖g k‖ = 1 := by
      have hsq : ‖g k‖ ^ 2 = 1 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hg_eq]
        norm_num [errataVec2_zero, errataVec2_one]
      nlinarith [norm_nonneg (g k)]
    have hpow_le : (4 : ℝ)⁻¹ ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hsc : clippedStepScale 1 (δ k) (g k) = δ k := by
      have h1 := clippedStepScale_eq_div_of_le (α := 1) (δ := δ k) (g := g k) zero_lt_one
        (fun h ↦ by rw [h, norm_zero] at hg_norm; norm_num at hg_norm)
        (by rw [hg_norm, one_mul]; exact hpow_le)
      rwa [hg_norm, div_one] at h1
    have hpow_cmp : (4 : ℝ)⁻¹ ^ k ≤ (2 : ℝ)⁻¹ ^ k :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) k
    have hp0 : pihtClippedPoint 1 (δ k) (x k) (g k) 0 = (2 : ℝ)⁻¹ ^ k := by
      rw [pihtClippedPoint_apply, hsc, hg_eq]; simp [x, errataVec2_zero]
    have hp1 : pihtClippedPoint 1 (δ k) (x k) (g k) 1 = -(4 : ℝ)⁻¹ ^ k := by
      rw [pihtClippedPoint_apply, hsc, hg_eq]; simp [x, errataVec2_one, δ]
    refine errataRefl_mem_sortingPerms_absVec_fin_two ?_
    rw [hp0, hp1, abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    exact hpow_cmp
  have hI : I = {0} := by ext i; fin_cases i <;> simp [I, σ, mem_topKIndices_iff]
  have hproj_zero : ∀ k : ℕ, ‖subspaceProj I (gradient f (x k))‖ = 0 := fun k ↦ by
    rw [hI, hgrad_eq]
    have h0 : subspaceProj ({0} : Finset (Fin 2)) (errataVec2 0 1) = 0 := by
      ext i; fin_cases i <;> simp [errataVec2_zero]
    rw [h0, norm_zero]
  have h0_l0 : (0 : EuclideanSpace ℝ (Fin 2)).l0Norm < 1 := by simp
  have hnot_bf : ¬ IsBasicFeasible 1 f 0 := by
    intro hbf
    have hg0 := (isBasicFeasible_iff_forall_inactive.mp hbf).2.1 h0_l0
    have hcoord := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hg0
    rw [hgrad_eq] at hcoord
    simp [errataVec2_one] at hcoord
  have hnot_stat : ∀ LBar : ℝ, 0 < LBar → ¬ IsLStationary 1 LBar f 0 :=
    fun LBar hL hstat ↦ hnot_bf (hstat.isBasicFeasible (by decide) (by decide) hL)
  exact ⟨hDiff, hLip, hx_feas, hsum, htend, hsort, hproj_zero, zero_mem_sparseSet 2 1,
    h0_l0, hnot_bf, hnot_stat⟩

end Theorem3Errata

/-! ### 9. Parameter-bound counterexamples (`\eqref{eq:thmvarf}` and `\eqref{eq:thmetaacc}`) -/

section Lemma5AndTheorem2ScalingErrata

private lemma errataLemma5_isModelAccurate :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ (1 / 4 : ℝ) * u 0
    let x : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
    let g : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-1, 0]
    IsModelAccurate 2 2 1 ({0} : Finset (Fin 2)) f x g := by
  intro f x g
  have hf_eq : f = errataCoordLinear (1 / 4) 0 := by
    ext u; simp [errataCoordLinear_apply, f]
  have hgrad_eq : ∀ u, gradient f u = errataVec2 (1 / 4) 0 :=
    hf_eq ▸ errataCoordLinear_gradient_eq (1 / 4) 0
  rw [isModelAccurate_iff]
  intro y _
  refine ⟨?_, ?_⟩
  · rw [hgrad_eq, ← sq_le_sq₀ (norm_nonneg _) (by norm_num),
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [errataVec2_zero, errataVec2_one, g]; norm_num
  · have hinner : ⟪g, y - x⟫_ℝ = -(y 0 - 1) := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [g, x]
    have hdiff_eq : f y - f x - ⟪g, y - x⟫_ℝ = (5 / 4 : ℝ) * (y 0 - 1) := by
      rw [hinner]; simp [f, x]; ring
    have hy0_le : |y 0 - 1| ≤ ‖y - x‖ := by
      have hsq : (y 0 - 1) ^ 2 ≤ ‖y - x‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        have hx0 : x 0 = 1 := by simp [x]
        have hx1 : x 1 = 0 := by simp [x]
        simp only [PiLp.sub_apply, hx0, hx1]
        linarith [sq_nonneg (y 1 - 0)]
      exact abs_le.mpr ⟨by nlinarith [norm_nonneg (y - x)], by nlinarith [norm_nonneg (y - x)]⟩
    rw [hdiff_eq, abs_mul, abs_of_nonneg (by norm_num)]
    calc (5 / 4 : ℝ) * |y 0 - 1|
        ≤ 2 * |y 0 - 1| := by gcongr; norm_num
      _ ≤ 2 * ‖y - x‖ := by gcongr
      _ = 2 * ‖y - x‖ * (1 : ℝ) ^ 2 := by ring

/-- Counterexample showing that `\eqref{eq:thmvarf}` (`εf ≤ min {κf, η₁ * η₂}`) is insufficient
for Lemma 5 and Theorem 3 without the strict factor `1 / 2` (`εf < η₁ * η₂ / 2`): on
`EuclideanSpace ℝ (Fin 2)` with `K = 1`, `f(u) = (1 / 4) * u 0`, `x = (1, 0)^T`, `g = (-1, 0)^T`,
`I = {0}`, `α = δ = 1`, `η₁ = 1 / 2`, `η₂ = 1`, `εf = 1 / 2`, `κf = κg = 2`, `f0 = 3 / 4`, and
`fs = 0`, all literal hypotheses of `\eqref{eq:thmvarf}`, `IsModelAccurate`,
`IsFuncEstimateAccurate`, `IsAcceptedLiteral`, and `IsAcceptedModel` hold, yet
`f xHat - f x = 1 / 4 > 0`. -/
theorem errata_lemma5_eps_f_factor_half :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ (1 / 4 : ℝ) * u 0
    let x : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
    let g : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-1, 0]
    let I : Finset (Fin 2) := {0}
    let xHat : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![2, 0]
    let f0 : ℝ := 3 / 4
    let fs : ℝ := 0
    Differentiable ℝ f ∧
      LipschitzWith 0 (gradient f) ∧
      x ∈ sparseSet 2 1 ∧
      xHat = subspaceClippedTrialPoint 1 1 I x g ∧
      xHat = pihtTrialPoint 1 1 I x g ∧
      (1 / 2 : ℝ) ≤ min (2 : ℝ) ((1 / 2 : ℝ) * (1 : ℝ)) ∧
      IsModelAccurate 2 2 1 I f x g ∧
      IsFuncEstimateAccurate (1 / 2) 1 f x xHat f0 fs ∧
      IsAcceptedLiteral (1 / 2) 1 1 I g f0 fs ∧
      IsAcceptedModel (1 / 2) 1 1 g x xHat f0 fs ∧
      f xHat - f x = 1 / 4 ∧
      0 < f xHat - f x := by
  intro f x g I xHat f0 fs
  have hf_eq : f = errataCoordLinear (1 / 4) 0 := by
    ext u; simp [errataCoordLinear_apply, f]
  have hDiff : Differentiable ℝ f := hf_eq ▸ errataCoordLinear_differentiable (1 / 4) 0
  have hLip : LipschitzWith 0 (gradient f) :=
    hf_eq ▸ errataCoordLinear_lipschitzWith_gradient (1 / 4) 0
  have hinact : inactiveSet x = {0} := by ext i; fin_cases i <;> simp [x]
  have hx_feas : x ∈ sparseSet 2 1 := by
    rw [mem_sparseSet_iff, ← card_inactiveSet_eq_l0Norm, hinact, Finset.card_singleton]
  have hg_proj : subspaceProj I g = g := by
    ext i; fin_cases i <;> simp [I, g]
  have hg_norm : ‖g‖ = 1 := by
    have hsq : ‖g‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num [g]
    nlinarith [norm_nonneg g]
  have hgI_norm : ‖subspaceProj I g‖ = 1 := by rw [hg_proj, hg_norm]
  have hsc : clippedStepScale 1 1 g = 1 :=
    clippedStepScale_eq_self_of_le zero_lt_one
      (fun h ↦ by rw [h, norm_zero] at hg_norm; norm_num at hg_norm)
      (by rw [hg_norm]; norm_num)
  have hscI : clippedStepScale 1 1 (subspaceProj I g) = 1 := by rw [hg_proj, hsc]
  have hxHat_sub : xHat = subspaceClippedTrialPoint 1 1 I x g := by
    ext i
    rw [subspaceClippedTrialPoint_apply, hscI]
    fin_cases i
    · simp [xHat, I, x, g]; norm_num
    · simp [xHat, I]
  have hxHat_piht : xHat = pihtTrialPoint 1 1 I x g := by
    ext i
    rw [pihtTrialPoint_apply, hsc]
    fin_cases i
    · simp [xHat, I, x, g]; norm_num
    · simp [xHat, I]
  have hF : IsFuncEstimateAccurate (1 / 2) 1 f x xHat f0 fs := by
    rw [isFuncEstimateAccurate_iff]
    have hfx : f x = 1 / 4 := by simp [f, x]
    have hfxHat : f xHat = 1 / 2 := by simp [f, xHat]; norm_num
    rw [hfx, hfxHat]
    norm_num [f0, fs]
  have hLit : IsAcceptedLiteral (1 / 2) 1 1 I g f0 fs := by
    rw [isAcceptedLiteral_iff, hgI_norm]
    norm_num [f0, fs]
  have hpred : predictedDecrease g x xHat = 1 := by
    rw [predictedDecrease_def, PiLp.inner_apply, Fin.sum_univ_two]
    simp [g, xHat, x]; norm_num
  have hMod : IsAcceptedModel (1 / 2) 1 1 g x xHat f0 fs := by
    rw [isAcceptedModel_iff, hpred]
    norm_num [f0, fs]
  have hfdiff : f xHat - f x = 1 / 4 := by simp [f, xHat, x]; norm_num
  exact ⟨hDiff, hLip, hx_feas, hxHat_sub, hxHat_piht, by norm_num, errataLemma5_isModelAccurate,
    hF, hLit, hMod, hfdiff, by linarith⟩

private lemma errataEta2_isModelAccurate :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ (9 : ℝ) * u 0
    let x : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
    let g : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-1, 0]
    IsModelAccurate 10 10 1 ({0} : Finset (Fin 2)) f x g := by
  intro f x g
  have hf_eq : f = errataCoordLinear 9 0 := by
    ext u; simp [errataCoordLinear_apply, f]
  have hgrad_eq : ∀ u, gradient f u = errataVec2 9 0 :=
    hf_eq ▸ errataCoordLinear_gradient_eq 9 0
  rw [isModelAccurate_iff]
  intro y _
  refine ⟨?_, ?_⟩
  · rw [hgrad_eq, ← sq_le_sq₀ (norm_nonneg _) (by norm_num),
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [errataVec2_zero, errataVec2_one, g]; norm_num
  · have hinner : ⟪g, y - x⟫_ℝ = -(y 0 - 1) := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [g, x]
    have hdiff_eq : f y - f x - ⟪g, y - x⟫_ℝ = 10 * (y 0 - 1) := by
      rw [hinner]; simp [f, x]; ring
    have hy0_le : |y 0 - 1| ≤ ‖y - x‖ := by
      have hsq : (y 0 - 1) ^ 2 ≤ ‖y - x‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        have hx0 : x 0 = 1 := by simp [x]
        have hx1 : x 1 = 0 := by simp [x]
        simp only [PiLp.sub_apply, hx0, hx1]
        linarith [sq_nonneg (y 1 - 0)]
      exact abs_le.mpr ⟨by nlinarith [norm_nonneg (y - x)], by nlinarith [norm_nonneg (y - x)]⟩
    rw [hdiff_eq, abs_mul, abs_of_nonneg (by norm_num)]
    calc (10 : ℝ) * |y 0 - 1|
        ≤ 10 * ‖y - x‖ := by gcongr
      _ = 10 * ‖y - x‖ * (1 : ℝ) ^ 2 := by ring

/-- Counterexample showing that `\eqref{eq:thmetaacc}` (`η₂ ≥ 3 * κf * α`) does not force
objective decrease in Case 2(b) (`A_k ∩ B_k^c`): on `EuclideanSpace ℝ (Fin 2)` with `K = 1`,
`f(u) = 9 * u 0`, `x = (1, 0)^T`, `g = (-1, 0)^T`, `I = {0}`, `α = 1 / 100`, `δ = δmax = 1`,
`η₁ = 99 / 100`, `η₂ = 1`, `εf = 1 / 1000`, `κf = κg = 10`, we have `η₂ ≥ 3 * κf * α`,
`εf < η₁ * η₂ / 2`, `(1 - η₁) / (2 * εf + κf * δmax) ≤ α`, `IsModelAccurate 10 10 1 I f x g`,
and `IsAcceptedLiteral` at inaccurate estimates `(0, -1)`, yet `f xHat - f x = 9 / 100 > 0`. -/
theorem errata_thm2_eta2_bound_subspace :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ (9 : ℝ) * u 0
    let x : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
    let g : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-1, 0]
    let I : Finset (Fin 2) := {0}
    let α : ℝ := 1 / 100
    let δ : ℝ := 1
    let δmax : ℝ := 1
    let η₁ : ℝ := 99 / 100
    let η₂ : ℝ := 1
    let εf : ℝ := 1 / 1000
    let κf : ℝ := 10
    let κg : ℝ := 10
    let xHat := subspaceClippedTrialPoint α δ I x g
    Differentiable ℝ f ∧
      LipschitzWith 0 (gradient f) ∧
      x ∈ sparseSet 2 1 ∧
      inactiveSet x ⊆ I ∧
      3 * κf * α ≤ η₂ ∧
      εf < η₁ * η₂ / 2 ∧
      (1 - η₁) / (2 * εf + κf * δmax) ≤ α ∧
      IsModelAccurate κf κg δ I f x g ∧
      IsAcceptedLiteral η₁ η₂ δ I g 0 (-1) ∧
      f xHat - f x = 9 / 100 ∧
      0 < f xHat - f x := by
  intro f x g I α δ δmax η₁ η₂ εf κf κg xHat
  have hf_eq : f = errataCoordLinear 9 0 := by
    ext u; simp [errataCoordLinear_apply, f]
  have hDiff : Differentiable ℝ f := hf_eq ▸ errataCoordLinear_differentiable 9 0
  have hLip : LipschitzWith 0 (gradient f) :=
    hf_eq ▸ errataCoordLinear_lipschitzWith_gradient 9 0
  have hinact : inactiveSet x = {0} := by ext i; fin_cases i <;> simp [x]
  have hx_feas : x ∈ sparseSet 2 1 := by
    rw [mem_sparseSet_iff, ← card_inactiveSet_eq_l0Norm, hinact, Finset.card_singleton]
  have hsub : inactiveSet x ⊆ I := by rw [hinact]
  have hg_proj : subspaceProj I g = g := by
    ext i; fin_cases i <;> simp [I, g]
  have hg_norm : ‖g‖ = 1 := by
    have hsq : ‖g‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num [g]
    nlinarith [norm_nonneg g]
  have hgI_norm : ‖subspaceProj I g‖ = 1 := by rw [hg_proj, hg_norm]
  have hsc : clippedStepScale α δ (subspaceProj I g) = α := by
    rw [hg_proj]
    exact clippedStepScale_eq_self_of_le (by norm_num [α])
      (fun h ↦ by rw [h, norm_zero] at hg_norm; norm_num at hg_norm)
      (by rw [hg_norm]; norm_num [α, δ])
  have hxHat0 : xHat 0 = 101 / 100 := by
    dsimp only [xHat]
    rw [subspaceClippedTrialPoint_apply, ite_eq_left (by simp [I]), hsc]
    simp [x, g, α]; norm_num
  have hLit : IsAcceptedLiteral η₁ η₂ δ I g 0 (-1) := by
    rw [isAcceptedLiteral_iff, hgI_norm]
    norm_num [η₁, η₂, δ]
  have hfdiff : f xHat - f x = 9 / 100 := by
    simp [f, hxHat0, x]; norm_num
  exact ⟨hDiff, hLip, hx_feas, hsub, by norm_num [κf, α, η₂], by norm_num [εf, η₁, η₂],
    by norm_num [η₁, εf, κf, δmax, α], errataEta2_isModelAccurate, hLit, hfdiff, by linarith⟩

end Lemma5AndTheorem2ScalingErrata

end Papers.arxiv_2409_01413
