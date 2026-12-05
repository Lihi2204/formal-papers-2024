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
# Basic Counterexamples for Compiled Source Discrepancies in PIHT

This module provides shared two-dimensional linear-functional and sorting helpers together with
concrete counterexamples on `EuclideanSpace ℝ (Fin 2)` for the foundational projection, sorting,
and single-step descent discrepancies in `arXiv:2409.01413` (`main_rev_coap.tex`). All results
are proved in Lean with standard axioms.

## Main declarations

- `Papers.arxiv_2409_01413.errata_sparseProj_signed_entry`: Counterexample showing that taking
  unsigned magnitudes `[z]_{σ(i)} = M_i(x)` in the hard-thresholding projection formula omits
  negative entries of `x`.
- `Papers.arxiv_2409_01413.errata_signed_sorting_support_exclusion`: Counterexample showing that
  sorting `x*` directly (rather than `|x*|`) can exclude `inactiveSet x*` from `topKIndices K σ`.
- `Papers.arxiv_2409_01413.errata_support_swap_descent_constant`: Counterexample showing that
  support-swapping trial steps violate the `1 / α` predicted-decrease inequality.
- `Papers.arxiv_2409_01413.errata_lemma2_constant_half_alpha`: Counterexample showing that
  the literal constant `1 / (2 * α)` in Lemma 2 fails under support swapping.
-/

public section

open Set
open scoped InnerProductSpace

namespace Papers.arxiv_2409_01413

/-! ### Helper gradients and Lipschitz bounds on `EuclideanSpace ℝ (Fin 2)` -/

section Helpers

/-- Two-dimensional linear functional `c₀ * u 0 + c₁ * u 1` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def errataCoordLinear (c₀ c₁ : ℝ) : EuclideanSpace ℝ (Fin 2) → ℝ :=
  fun u ↦ c₀ * u 0 + c₁ * u 1

/-- Evaluation formula for `errataCoordLinear`. -/
lemma errataCoordLinear_apply (c₀ c₁ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    errataCoordLinear c₀ c₁ u = c₀ * u 0 + c₁ * u 1 := by rfl

/-- Two-dimensional Euclidean vector `(a, b)^T` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def errataVec2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![a, b]

/-- First coordinate of `errataVec2 a b`. -/
lemma errataVec2_zero (a b : ℝ) : errataVec2 a b 0 = a := by simp [errataVec2]

/-- Second coordinate of `errataVec2 a b`. -/
lemma errataVec2_one (a b : ℝ) : errataVec2 a b 1 = b := by simp [errataVec2]

private lemma errataCoordLinear_hasGradientAt (c₀ c₁ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (errataCoordLinear c₀ c₁) (errataVec2 c₀ c₁) u := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hlin : errataCoordLinear c₀ c₁ =
      ⇑(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (errataVec2 c₀ c₁)) := by
    ext v
    rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
    simp [errataCoordLinear, errataVec2]; ring
  rw [hlin]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
    (errataVec2 c₀ c₁)).hasFDerivAt

/-- Exact gradient of `errataCoordLinear c₀ c₁` at `u`. -/
lemma errataCoordLinear_gradient_eq (c₀ c₁ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    gradient (errataCoordLinear c₀ c₁) u = errataVec2 c₀ c₁ :=
  (errataCoordLinear_hasGradientAt c₀ c₁ u).gradient

/-- Differentiability of `errataCoordLinear c₀ c₁`. -/
lemma errataCoordLinear_differentiable (c₀ c₁ : ℝ) :
    Differentiable ℝ (errataCoordLinear c₀ c₁) :=
  fun u ↦ (errataCoordLinear_hasGradientAt c₀ c₁ u).differentiableAt

/-- Zero Lipschitz constant for the gradient of `errataCoordLinear c₀ c₁`. -/
lemma errataCoordLinear_lipschitzWith_gradient (c₀ c₁ : ℝ) :
    LipschitzWith 0 (gradient (errataCoordLinear c₀ c₁)) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [errataCoordLinear_gradient_eq, errataCoordLinear_gradient_eq, dist_self]
  norm_num

/-- Exact model accuracy of `errataCoordLinear c₀ c₁` with exact gradient `errataVec2 c₀ c₁`. -/
lemma errataCoordLinear_isModelAccurate (κf κg δ : ℝ) (hκf : 0 ≤ κf) (hκg : 0 ≤ κg)
    (hδ : 0 ≤ δ) (I : Finset (Fin 2)) (c₀ c₁ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    IsModelAccurate κf κg δ I (errataCoordLinear c₀ c₁) x (errataVec2 c₀ c₁) := by
  rw [isModelAccurate_iff]
  intro y _
  rw [errataCoordLinear_gradient_eq, sub_self, norm_zero]
  refine ⟨mul_nonneg hκg hδ, ?_⟩
  have hzero : errataCoordLinear c₀ c₁ y - errataCoordLinear c₀ c₁ x -
      ⟪errataVec2 c₀ c₁, y - x⟫_ℝ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [errataCoordLinear, errataVec2]; ring
  rw [hzero, abs_zero]
  exact mul_nonneg (mul_nonneg hκf (norm_nonneg _)) (sq_nonneg δ)

private lemma errataHalfSqCoord_hasGradientAt {n : ℕ} (i : Fin n)
    (u : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun v : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * (v i) ^ 2)
      (EuclideanSpace.single i (u i)) u := by
  let ei : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace.single i (1 : ℝ))
  have hei : ∀ v : EuclideanSpace ℝ (Fin n), ei v = v i := fun v ↦ by
    rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fintype.sum_eq_single i]
    · simp
    · intro j hj; simp [hj]
  have hci : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) ei u := by
    have hfun : (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) = ⇑ei := funext fun v ↦ (hei v).symm
    rw [hfun]; exact ei.hasFDerivAt
  have hsq : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin n) ↦ (v i) ^ 2) ((2 * u i) • ei) u := by
    have hm := hci.mul hci
    have hfun : (fun v : EuclideanSpace ℝ (Fin n) ↦ (v i) ^ 2) = fun v ↦ v i * v i := by
      ext v; ring
    rw [hfun]; convert hm using 1; ext v; simp [smul_eq_mul]; ring
  have hhalf := hsq.const_mul (1 / 2 : ℝ)
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hhalf using 1
  ext v
  rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fintype.sum_eq_single i]
  · simp [hei v]; ring
  · intro j hj; simp [hj]

/-- The identity permutation sorts `absVec v` in nonincreasing order when `|v 1| ≤ |v 0|`. -/
lemma errataRefl_mem_sortingPerms_absVec_fin_two {v : EuclideanSpace ℝ (Fin 2)}
    (h : |v 1| ≤ |v 0|) :
    Equiv.refl (Fin 2) ∈ sortingPerms (absVec v) := by
  rw [mem_sortingPerms_iff]
  intro i j hij
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  · exact le_rfl
  · simp only [Equiv.refl_apply, absVec_apply]; exact h
  · exact absurd hij (by decide)
  · exact le_rfl

/-- The transposition `swap 0 1` sorts `absVec v` in nonincreasing order when `|v 0| ≤ |v 1|`. -/
lemma errataSwap_mem_sortingPerms_absVec_fin_two {v : EuclideanSpace ℝ (Fin 2)}
    (h : |v 0| ≤ |v 1|) :
    Equiv.swap (0 : Fin 2) 1 ∈ sortingPerms (absVec v) := by
  rw [mem_sortingPerms_iff]
  intro i j hij
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  · exact le_rfl
  · simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, absVec_apply]; exact h
  · exact absurd hij (by decide)
  · exact le_rfl

end Helpers

/-! ### 1. Unsigned projection entry formula (Section 2, line 198) -/

section SparseProjErratum

/-- Counterexample showing that assigning nonnegative magnitude entries `[z]_{σ(i)} = M_i(x)`
produces a vector outside `sparseProj 1 x` whenever the dominant entries of `x` are negative:
on `EuclideanSpace ℝ (Fin 2)` with `K = 1` and `x = (-3, 0)^T ∈ sparseSet 2 1`,
`sparseProj 1 x = {x}`, whereas setting coordinate `σ(0) = 0` to `kthLargestAbs 1 x = 3` gives
`zUnsigned = (3, 0)^T ∉ sparseProj 1 x`. -/
theorem errata_sparseProj_signed_entry :
    let x : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-3, 0]
    let σ : Equiv.Perm (Fin 2) := Equiv.refl (Fin 2)
    let zUnsigned : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 (fun i : Fin 2 ↦ if i = σ 0 then kthLargestAbs 1 x else 0)
    x ∈ sparseSet 2 1 ∧
      σ ∈ sortingPerms (absVec x) ∧
      sparseProj 1 x = {x} ∧
      zUnsigned = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![3, 0] ∧
      zUnsigned ∉ sparseProj 1 x ∧
      ‖zUnsigned - x‖ = 6 ∧
      ‖x - x‖ = 0 := by
  intro x σ zUnsigned
  have hx_inact : inactiveSet x = {0} := by ext i; fin_cases i <;> simp [x]
  have hx_feas : x ∈ sparseSet 2 1 := by
    rw [mem_sparseSet_iff, ← card_inactiveSet_eq_l0Norm, hx_inact, Finset.card_singleton]
  have hσ : σ ∈ sortingPerms (absVec x) := by
    rw [mem_sortingPerms_iff]
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | simp [σ, x]
  have hproj_eq : sparseProj 1 x = {x} := by
    ext z
    rw [mem_sparseProj_iff]
    simp only [Set.mem_singleton_iff]
    refine ⟨fun ⟨_, hzmin⟩ ↦ ?_, by rintro rfl; exact ⟨hx_feas, fun _ _ ↦ by simp⟩⟩
    have h0 : ‖z - x‖ ≤ ‖x - x‖ := hzmin x hx_feas
    rw [sub_self, norm_zero] at h0
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)
  have hM1 : kthLargestAbs 1 x = 3 := by
    rw [kthLargestAbs_eq_abs_apply_of_mem_sortingPerms (by decide) (by decide) hσ]
    simp [σ, x]
  have hz_eq : zUnsigned = errataVec2 3 0 := by
    ext i; fin_cases i <;> simp [zUnsigned, σ, hM1, errataVec2]
  have hz_norm : ‖zUnsigned - x‖ = 6 := by
    have hsq : ‖zUnsigned - x‖ ^ 2 = 36 := by
      rw [hz_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      norm_num [x, errataVec2]
    nlinarith [norm_nonneg (zUnsigned - x)]
  have hz_not_mem : zUnsigned ∉ sparseProj 1 x := by
    rw [hproj_eq, Set.mem_singleton_iff]
    intro hzx
    rw [hzx, sub_self, norm_zero] at hz_norm
    norm_num at hz_norm
  exact ⟨hx_feas, hσ, hproj_eq, hz_eq, hz_not_mem, hz_norm, by simp⟩

end SparseProjErratum

/-! ### 2. Signed sorting vs. magnitude sorting (Section 3 & Theorem 4) -/

section SignedSortingErratum

/-- Counterexample showing that sorting `x*` directly (without componentwise absolute values) can
exclude `inactiveSet x*` from `topKIndices K σ`, and can even make `[∇ f(x*)]_{topKIndices K σ}`
vanish while `x*` is not Basic Feasible: on `EuclideanSpace ℝ (Fin 2)` with `K = 1`,
`xStar = (-2, 0)^T`, and `f(x) = (1 / 2) * (x 0) ^ 2` (`1`-Lipschitz gradient),
`σ = Equiv.swap 0 1 ∈ sortingPerms xStar`, `topKIndices 1 σ = {1}` is disjoint from
`inactiveSet xStar = {0}`, and `subspaceProj (topKIndices 1 σ) (gradient f xStar) = 0`, yet
`¬ IsBasicFeasible 1 f xStar`. -/
theorem errata_signed_sorting_support_exclusion :
    let xStar : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-2, 0]
    let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * (x 0) ^ 2
    xStar ∈ sparseSet 2 1 ∧
      Differentiable ℝ f ∧
      LipschitzWith 1 (gradient f) ∧
      σ ∈ sortingPerms xStar ∧
      Disjoint (inactiveSet xStar) (topKIndices 1 σ) ∧
      ¬ (inactiveSet xStar ⊆ topKIndices 1 σ) ∧
      subspaceProj (topKIndices 1 σ) (gradient f xStar) = 0 ∧
      ¬ IsBasicFeasible 1 f xStar := by
  intro xStar σ f
  have hgrad : ∀ u : EuclideanSpace ℝ (Fin 2),
      HasGradientAt f (EuclideanSpace.single 0 (u 0)) u :=
    fun u ↦ errataHalfSqCoord_hasGradientAt 0 u
  have hgrad_eq : ∀ u, gradient f u = EuclideanSpace.single 0 (u 0) :=
    fun u ↦ (hgrad u).gradient
  have hDiff : Differentiable ℝ f := fun u ↦ (hgrad u).differentiableAt
  have hLip : LipschitzWith 1 (gradient f) := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    have hLHS : ‖EuclideanSpace.single (0 : Fin 2) (u 0) -
        EuclideanSpace.single (0 : Fin 2) (v 0)‖ ^ 2 = (u 0 - v 0) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [PiLp.sub_apply]
    have hRHS : ‖u - v‖ ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [PiLp.sub_apply]
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, hgrad_eq, hgrad_eq,
      ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), hLHS, hRHS]
    linarith [sq_nonneg (u 1 - v 1)]
  have hinact : inactiveSet xStar = {0} := by ext i; fin_cases i <;> simp [xStar]
  have hx_feas : xStar ∈ sparseSet 2 1 := by
    rw [mem_sparseSet_iff, ← card_inactiveSet_eq_l0Norm, hinact, Finset.card_singleton]
  have hσ : σ ∈ sortingPerms xStar := by
    rw [mem_sortingPerms_iff]
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | norm_num [σ, xStar, Equiv.swap_apply_def]
  have hI : topKIndices 1 σ = {1} := by
    ext i; fin_cases i <;> simp [σ, mem_topKIndices_iff]
  have hdisj : Disjoint (inactiveSet xStar) (topKIndices 1 σ) := by
    rw [hinact, hI]; simp
  have hnot_sub : ¬ (inactiveSet xStar ⊆ topKIndices 1 σ) := by
    rw [hinact, hI]; decide
  have hproj_grad : subspaceProj (topKIndices 1 σ) (gradient f xStar) = 0 := by
    rw [hI, hgrad_eq]
    ext i; fin_cases i <;> simp
  have hnot_bf : ¬ IsBasicFeasible 1 f xStar := by
    intro hbf
    have h0 := (isBasicFeasible_iff_forall_inactive.mp hbf).2.2 0 (by simp [xStar])
    rw [hgrad_eq] at h0
    simp [xStar] at h0
  exact ⟨hx_feas, hDiff, hLip, hσ, hdisj, hnot_sub, hproj_grad, hnot_bf⟩

end SignedSortingErratum

/-! ### 3. Support-swapping descent constant `1 / α` vs. `1 / (2 α)` (Section 3 & Lemma 2) -/

section SupportSwapConstantErratum

/-- Counterexample showing that support-swapping trial steps violate the `1 / α` linear-model
descent inequality `\eqref{eq:desc}`: on `EuclideanSpace ℝ (Fin 2)` with `K = 1`, `α = 1`,
`δ = 2`, `x = (1, 0)^T`, and exact gradient `g = (0, -3/2)^T` of the `0`-smooth linear objective
`f(u) = -(3/2) * u 1`, `u = (1, 3/2)^T` is uniquely sorted by `σ = Equiv.swap 0 1`, `I = {1}`,
`xHat = (0, 3/2)^T`, and `⟪g, xHat - x⟫_ℝ = -9/4 > -13/4 = -(1 / α) * ‖xHat - x‖ ^ 2`. -/
theorem errata_support_swap_descent_constant :
    let x : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ (0 : ℝ) * u 0 + -(3 / 2 : ℝ) * u 1
    let g : EuclideanSpace ℝ (Fin 2) := gradient f x
    let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    let I := topKIndices 1 σ
    let xHat := pihtTrialPoint 1 2 I x g
    x ∈ sparseSet 2 1 ∧
      Differentiable ℝ f ∧
      LipschitzWith 0 (gradient f) ∧
      IsModelAccurate 1 1 2 I f x g ∧
      σ ∈ sortingPerms (absVec (pihtClippedPoint 1 2 x g)) ∧
      I = {1} ∧
      xHat = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, (3 / 2 : ℝ)] ∧
      ⟪g, xHat - x⟫_ℝ = -(9 / 4 : ℝ) ∧
      -(1 / (1 : ℝ)) * ‖xHat - x‖ ^ 2 = -(13 / 4 : ℝ) ∧
      ¬ (⟪g, xHat - x⟫_ℝ ≤ -(1 / (1 : ℝ)) * ‖xHat - x‖ ^ 2) := by
  intro x f g σ I xHat
  have hgrad_eq : ∀ u, gradient f u = errataVec2 0 (-(3 / 2 : ℝ)) :=
    errataCoordLinear_gradient_eq 0 (-(3 / 2 : ℝ))
  have hg_eq : g = errataVec2 0 (-(3 / 2 : ℝ)) := hgrad_eq x
  have hDiff : Differentiable ℝ f := errataCoordLinear_differentiable 0 (-(3 / 2 : ℝ))
  have hLip : LipschitzWith 0 (gradient f) :=
    errataCoordLinear_lipschitzWith_gradient 0 (-(3 / 2 : ℝ))
  have hAcc : IsModelAccurate 1 1 2 I f x g := by
    rw [hg_eq]
    exact errataCoordLinear_isModelAccurate 1 1 2 zero_le_one zero_le_one (by norm_num) I 0
      (-(3 / 2 : ℝ)) x
  have hinact : inactiveSet x = {0} := by ext i; fin_cases i <;> simp [x]
  have hx_feas : x ∈ sparseSet 2 1 := by
    rw [mem_sparseSet_iff, ← card_inactiveSet_eq_l0Norm, hinact, Finset.card_singleton]
  have hg_norm : ‖g‖ = 3 / 2 := by
    have hsq : ‖g‖ ^ 2 = (3 / 2 : ℝ) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hg_eq]
      norm_num [errataVec2]
    nlinarith [norm_nonneg g]
  have hscale : clippedStepScale 1 2 g = 1 :=
    clippedStepScale_eq_self_of_le zero_lt_one
      (fun h ↦ by rw [h, norm_zero] at hg_norm; norm_num at hg_norm)
      (by rw [hg_norm]; norm_num)
  have hsort : σ ∈ sortingPerms (absVec (pihtClippedPoint 1 2 x g)) := by
    have hp0 : pihtClippedPoint 1 2 x g 0 = 1 := by
      rw [pihtClippedPoint_apply, hg_eq]; simp [x, errataVec2]
    have hp1 : pihtClippedPoint 1 2 x g 1 = (3 / 2 : ℝ) := by
      rw [pihtClippedPoint_apply, hscale, hg_eq]; simp [x, errataVec2]
    refine errataSwap_mem_sortingPerms_absVec_fin_two ?_
    rw [hp0, hp1]; norm_num
  have hI : I = {1} := by
    ext i; fin_cases i <;> simp [I, σ, mem_topKIndices_iff]
  have hxHat_eq : xHat = errataVec2 0 (3 / 2) := by
    dsimp only [xHat]
    rw [pihtTrialPoint_def, hI, pihtClippedPoint_def, hscale, hg_eq]
    ext i; fin_cases i <;> simp [x, errataVec2]
  have hinner : ⟪g, xHat - x⟫_ℝ = -(9 / 4 : ℝ) := by
    rw [PiLp.inner_apply, Fin.sum_univ_two, hg_eq, hxHat_eq]
    norm_num [x, errataVec2]
  have hnorm_sq : -(1 / (1 : ℝ)) * ‖xHat - x‖ ^ 2 = -(13 / 4 : ℝ) := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hxHat_eq]
    norm_num [x, errataVec2]
  have hfail : ¬ (⟪g, xHat - x⟫_ℝ ≤ -(1 / (1 : ℝ)) * ‖xHat - x‖ ^ 2) := by
    rw [hinner, hnorm_sq]; norm_num
  exact ⟨hx_feas, hDiff, hLip, hAcc, hsort, hI, hxHat_eq, hinner, hnorm_sq, hfail⟩

/-- Counterexample showing that the literal constant `1 / (2 * α)` in Lemma 2 fails under
support swapping: on `EuclideanSpace ℝ (Fin 2)` with `K = 1`, `α = 1`, `δ = δmax = 1`,
`κf = 1 / 5`, `κg = 2 / 5`, `x = (9 / 10, 0)^T`, and the `(2 / 5)`-smooth convex quadratic
`f(u) = -u 1 + (1 / 5) * (u 1) ^ 2`, every hypothesis of Lemma 2 holds literally
(`IsModelAccurate` on `‖P_I(y - x)‖ ≤ 1`, `δ ≤ (1 / (2 * α * κf * δmax)) * ‖x - xHat‖`),
yet `f x - f xHat = 4 / 5 < 181 / 200 = (1 / (2 * α)) * ‖xHat - x‖ ^ 2`. -/
theorem errata_lemma2_constant_half_alpha :
    let x : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![(9 / 10 : ℝ), 0]
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ -u 1 + (1 / 5 : ℝ) * (u 1) ^ 2
    let g : EuclideanSpace ℝ (Fin 2) := gradient f x
    let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    let I := topKIndices 1 σ
    let xHat := pihtTrialPoint 1 1 I x g
    x ∈ sparseSet 2 1 ∧
      Differentiable ℝ f ∧
      LipschitzWith (Real.toNNReal (2 / 5 : ℝ)) (gradient f) ∧
      σ ∈ sortingPerms (absVec (pihtClippedPoint 1 1 x g)) ∧
      I = {1} ∧
      IsModelAccurate (1 / 5) (2 / 5) 1 I f x g ∧
      (1 : ℝ) ≤ (1 / (2 * (1 : ℝ) * (1 / 5) * 1)) * ‖x - xHat‖ ∧
      f x - f xHat = 4 / 5 ∧
      (1 / (2 * (1 : ℝ))) * ‖xHat - x‖ ^ 2 = 181 / 200 ∧
      ¬ ((1 / (2 * (1 : ℝ))) * ‖xHat - x‖ ^ 2 ≤ f x - f xHat) := by
  intro x f g σ I xHat
  let gradMap : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun u ↦ errataVec2 0 (-1 + (2 / 5 : ℝ) * u 1)
  have hgrad : ∀ u : EuclideanSpace ℝ (Fin 2), HasGradientAt f (gradMap u) u := fun u ↦ by
    have h1 : HasGradientAt (errataCoordLinear 0 (-1)) (errataVec2 0 (-1)) u :=
      errataCoordLinear_hasGradientAt 0 (-1) u
    have h2 : HasGradientAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * (v 1) ^ 2)
        (EuclideanSpace.single 1 (u 1)) u :=
      errataHalfSqCoord_hasGradientAt 1 u
    have hcomb := h1.hasFDerivAt.add (h2.hasFDerivAt.const_smul (2 / 5 : ℝ))
    have hEq_grad :
        errataVec2 0 (-1) + (2 / 5 : ℝ) • EuclideanSpace.single 1 (u 1) = gradMap u := by
      ext i; fin_cases i <;> simp [gradMap, errataVec2]
    have hf_eq : f = errataCoordLinear 0 (-1) +
        (2 / 5 : ℝ) • (fun v : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * (v 1) ^ 2) := by
      ext v; simp [errataCoordLinear, f, smul_eq_mul]; ring
    rw [hasGradientAt_iff_hasFDerivAt, hf_eq, ← hEq_grad, map_add, map_smul]
    exact hcomb
  have hgrad_eq : ∀ u, gradient f u = gradMap u := fun u ↦ (hgrad u).gradient
  have hDiff : Differentiable ℝ f := fun u ↦ (hgrad u).differentiableAt
  have hLip : LipschitzWith (Real.toNNReal (2 / 5 : ℝ)) (gradient f) := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    rw [Real.coe_toNNReal (2 / 5) (by norm_num), dist_eq_norm, dist_eq_norm, hgrad_eq, hgrad_eq,
      ← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))]
    have hLHS : ‖gradMap u - gradMap v‖ ^ 2 = (4 / 25 : ℝ) * (u 1 - v 1) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [PiLp.sub_apply, gradMap, errataVec2]; ring
    have hRHS : ((2 / 5 : ℝ) * ‖u - v‖) ^ 2 =
        (4 / 25 : ℝ) * ((u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2) := by
      rw [mul_pow, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply]; ring
    rw [hLHS, hRHS]
    nlinarith [sq_nonneg (u 0 - v 0)]
  have hinact : inactiveSet x = {0} := by ext i; fin_cases i <;> norm_num [x]
  have hx_feas : x ∈ sparseSet 2 1 := by
    rw [mem_sparseSet_iff, ← card_inactiveSet_eq_l0Norm, hinact, Finset.card_singleton]
  have hg_eq : g = errataVec2 0 (-1) := by
    rw [show g = gradient f x from rfl, hgrad_eq]
    ext i; fin_cases i <;> simp [gradMap, x, errataVec2]
  have hg_norm : ‖g‖ = 1 := by
    have hsq : ‖g‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hg_eq]; norm_num [errataVec2]
    nlinarith [norm_nonneg g]
  have hscale : clippedStepScale 1 1 g = 1 :=
    clippedStepScale_eq_self_of_le zero_lt_one
      (fun h ↦ by rw [h, norm_zero] at hg_norm; norm_num at hg_norm)
      (by rw [hg_norm]; norm_num)
  have hsort : σ ∈ sortingPerms (absVec (pihtClippedPoint 1 1 x g)) := by
    have hp0 : pihtClippedPoint 1 1 x g 0 = 9 / 10 := by
      rw [pihtClippedPoint_apply, hg_eq]; simp [x, errataVec2]
    have hp1 : pihtClippedPoint 1 1 x g 1 = 1 := by
      rw [pihtClippedPoint_apply, hscale, hg_eq]; simp [x, errataVec2]
    refine errataSwap_mem_sortingPerms_absVec_fin_two ?_
    rw [hp0, hp1]; norm_num
  have hI : I = {1} := by
    ext i; fin_cases i <;> simp [I, σ, mem_topKIndices_iff]
  have hAcc : IsModelAccurate (1 / 5) (2 / 5) 1 I f x g := by
    rw [isModelAccurate_iff]
    intro y hy
    have hy1 : |y 1| ≤ 1 := by
      have hsq : (y 1) ^ 2 ≤ 1 := by
        have hproj : ‖subspaceProj I (y - x)‖ ^ 2 ≤ 1 ^ 2 :=
          (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr hy
        rw [norm_subspaceProj_sq, hI, Finset.sum_singleton] at hproj
        simpa [PiLp.sub_apply, x] using hproj
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    refine ⟨?_, ?_⟩
    · rw [hgrad_eq, hg_eq, ← sq_le_sq₀ (norm_nonneg _) (by norm_num)]
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [PiLp.sub_apply, gradMap, errataVec2]
      have hsq : (y 1) ^ 2 ≤ 1 := by nlinarith [abs_le.mp hy1]
      nlinarith
    · have hfx : f x = 0 := by simp [f, x]
      have hinner : ⟪g, y - x⟫_ℝ = -y 1 := by
        rw [PiLp.inner_apply, Fin.sum_univ_two, hg_eq]; simp [x, errataVec2]
      have hdiff_eq : f y - f x - ⟪g, y - x⟫_ℝ = (1 / 5 : ℝ) * (y 1) ^ 2 := by
        rw [hfx, hinner]; simp [f]
      rw [hdiff_eq, abs_of_nonneg (by positivity)]
      have hnorm_y1 : |y 1| ≤ ‖y - x‖ := by
        have hsq : (y 1) ^ 2 ≤ ‖y - x‖ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
          have hx1 : x 1 = 0 := by simp [x]
          simp only [PiLp.sub_apply, hx1, sub_zero]
          linarith [sq_nonneg (y 0 - x 0)]
        exact abs_le.mpr ⟨by nlinarith [norm_nonneg (y - x)], by nlinarith [norm_nonneg (y - x)]⟩
      calc (1 / 5 : ℝ) * (y 1) ^ 2
          = (1 / 5 : ℝ) * |y 1| * |y 1| := by rw [← sq_abs (y 1)]; ring
        _ ≤ (1 / 5 : ℝ) * ‖y - x‖ * 1 := by gcongr
        _ = (1 / 5 : ℝ) * ‖y - x‖ * 1 ^ 2 := by ring
  have hxHat_eq : xHat = errataVec2 0 1 := by
    dsimp only [xHat]
    rw [pihtTrialPoint_def, hI, pihtClippedPoint_def, hscale, hg_eq]
    ext i; fin_cases i <;> simp [x, errataVec2]
  have hnorm_sq : ‖xHat - x‖ ^ 2 = 181 / 100 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hxHat_eq]
    norm_num [x, errataVec2]
  have hnorm_ge : 1 ≤ ‖x - xHat‖ := by
    rw [norm_sub_rev]
    nlinarith [norm_nonneg (xHat - x), hnorm_sq]
  have hstep : (1 : ℝ) ≤ (1 / (2 * (1 : ℝ) * (1 / 5) * 1)) * ‖x - xHat‖ := by linarith
  have hfx_diff : f x - f xHat = 4 / 5 := by simp [f, x, hxHat_eq, errataVec2]; norm_num
  have hrhs : (1 / (2 * (1 : ℝ))) * ‖xHat - x‖ ^ 2 = 181 / 200 := by rw [hnorm_sq]; norm_num
  have hfail : ¬ ((1 / (2 * (1 : ℝ))) * ‖xHat - x‖ ^ 2 ≤ f x - f xHat) := by
    rw [hfx_diff, hrhs]; norm_num
  exact ⟨hx_feas, hDiff, hLip, hsort, hI, hAcc, hstep, hfx_diff, hrhs, hfail⟩

end SupportSwapConstantErratum

end Papers.arxiv_2409_01413
