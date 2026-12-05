module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashish Khisti, M. Reza Ebrahimi, Hassan
   Dbouk, Arash Behboodi, Roland Memisevic, Christos Louizos, "Multi-Draft Speculative Sampling:
   Canonical Decomposition and Theoretical Limits", arXiv:2410.18234 (v1),
   https://arxiv.org/abs/2410.18234. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_18234.TruncatedLp

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Truncated Alphabet, Multi-Stage Grouping, and Unsorted Truncated LP (`arXiv:2410.18234v1`)

This module formalizes the truncated-alphabet schemes (`restrictedProbDist`,
`truncatedAlphabetPostKernel`, `truncatedAlphabetComposedKernel`,
`nonIidTruncatedAlphabet_targetPreserving`), multi-stage pairwise draft grouping
(`twoStageThreeDraftKernel`, `importanceMarginal_twoStageThreeDraftKernel`,
`sequentialPairwiseKernel`), and sorting-free truncated LP variant (`complexityHeuristicWeights`,
`complexityTruncatedFormulaLiteral`, `complexityTruncatedFormulaRepaired`,
`sum_complexityTruncatedFormulaLiteral_eq`, `complexityTruncatedFormulaLiteral_counterexample`,
`complexityTruncated_suboptimality_bound`, `complexityTruncated_algorithm_acceptProb_ge`).

## Source correspondence

* `iclr2025.tex` (Section 4, lines 392--393; Remark
  `\ref{rem:tokens}`, lines 415--418) and `appendix/noniid_bin.tex`
  (Appendix I, lines 27--28): truncated-alphabet and multi-stage grouping schemes.
* `appendix/complexity.tex` (Appendix G.1,
  `\eqref{eq:heur2}`--`\eqref{eq:p_Ieq3}`, lines 36--58): sorting-free truncated LP variant
  (see `README.md#formalization-notes` for the literal vs. repaired marginal formula).
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2410_18234

open ProbabilityTheory

private lemma isProbDist_sum_mul {α β : Type*} [Fintype α] [Fintype β]
    {μ : α → ℝ} (hμ : IsProbDist μ) {M : α → β → ℝ} (hM : ∀ a, IsProbDist (M a)) :
    IsProbDist (fun b ↦ ∑ a : α, μ a * M a b) := by
  refine isProbDist_iff.mpr ⟨fun b ↦ Finset.sum_nonneg fun a _ ↦
    mul_nonneg (hμ.nonneg a) ((hM a).nonneg b), ?_⟩
  rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, (hM _).sum_eq_one, mul_one, hμ.sum_eq_one]

/-! ### Truncated-alphabet schemes (`iclr2025.tex` lines 392--393, `appendix/noniid_bin.tex`
lines 27--28) -/

section TruncatedAlphabet

variable {Ω : Type*} [DecidableEq Ω]

/-- Re-normalized restriction `p̃(x) = 1_{x ∈ Ω₀} p(x) / ∑_{y ∈ Ω₀} p(y)` of `p` to `Ω₀ ⊆ Ω`. -/
noncomputable def restrictedProbDist (Ω₀ : Finset Ω) (p : Ω → ℝ) (x : Ω) : ℝ :=
  if x ∈ Ω₀ then p x / ∑ y ∈ Ω₀, p y else 0
lemma restrictedProbDist_def (Ω₀ : Finset Ω) (p : Ω → ℝ) :
    restrictedProbDist Ω₀ p = fun x ↦ if x ∈ Ω₀ then p x / ∑ y ∈ Ω₀, p y else 0 := rfl
@[simp, grind =] lemma restrictedProbDist_apply (Ω₀ : Finset Ω) (p : Ω → ℝ) (x : Ω) :
    restrictedProbDist Ω₀ p x = if x ∈ Ω₀ then p x / ∑ y ∈ Ω₀, p y else 0 := rfl

/-- Outside `Ω₀`, `restrictedProbDist Ω₀ p` assigns zero probability mass. -/
theorem restrictedProbDist_eq_zero_of_notMem (Ω₀ : Finset Ω) (p : Ω → ℝ) {x : Ω} (hx : x ∉ Ω₀) :
    restrictedProbDist Ω₀ p x = 0 := by rw [restrictedProbDist_apply, ite_eq_right hx]

/-- Conditional-law identity: whenever `0 < ∑ y ∈ Ω₀, p y`, multiplying `restrictedProbDist Ω₀ p x`
by `∑ y ∈ Ω₀, p y` recovers `if x ∈ Ω₀ then p x else 0`. -/
theorem mul_restrictedProbDist_eq_ite {Ω₀ : Finset Ω} {p : Ω → ℝ}
    (hpos : 0 < ∑ y ∈ Ω₀, p y) (x : Ω) :
    (∑ y ∈ Ω₀, p y) * restrictedProbDist Ω₀ p x = if x ∈ Ω₀ then p x else 0 := by
  rw [restrictedProbDist_apply]; split_ifs
  · exact mul_div_cancel₀ (p x) hpos.ne'
  · exact mul_zero _

variable [Fintype Ω]

/-- Whenever `p` is a probability distribution on `Ω` and `0 < ∑ y ∈ Ω₀, p y`,
`restrictedProbDist Ω₀ p` is a probability distribution on `Ω`. -/
theorem isProbDist_restrictedProbDist {Ω₀ : Finset Ω} {p : Ω → ℝ}
    (hp : IsProbDist p) (hpos : 0 < ∑ y ∈ Ω₀, p y) :
    IsProbDist (restrictedProbDist Ω₀ p) := by
  refine isProbDist_iff.mpr ⟨fun x ↦ ?_, ?_⟩
  · rw [restrictedProbDist_apply]; split_ifs
    · exact div_nonneg (hp.nonneg x) hpos.le
    · exact le_rfl
  · simp_rw [restrictedProbDist_apply, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter, ← Finset.sum_div]; exact div_self hpos.ne'

/-- Post-processing transition kernel on `Ω` for `Ω₀ ⊆ Ω`: retains `y` with probability
`p_a = ∑_{x ∈ Ω₀} q(x)` and resamples `z ∉ Ω₀` proportionally to `q(z)` with probability `1 - p_a`
(using uniform fallback on `Ω \ Ω₀` when `1 - p_a = 0`). -/
noncomputable def truncatedAlphabetPostKernel (Ω₀ : Finset Ω) (q : Ω → ℝ) (y z : Ω) : ℝ :=
  let pa : ℝ := ∑ x ∈ Ω₀, q x; let pr : ℝ := 1 - pa
  (if z = y then pa else 0) + pr * (if z ∉ Ω₀ then
    if pr = 0 then (1 : ℝ) / ((Finset.univ \ Ω₀).card : ℝ) else q z / pr else 0)
lemma truncatedAlphabetPostKernel_def (Ω₀ : Finset Ω) (q : Ω → ℝ) :
    truncatedAlphabetPostKernel Ω₀ q = fun y z ↦
      let pa : ℝ := ∑ x ∈ Ω₀, q x; let pr : ℝ := 1 - pa
      (if z = y then pa else 0) + pr * (if z ∉ Ω₀ then
        if pr = 0 then (1 : ℝ) / ((Finset.univ \ Ω₀).card : ℝ) else q z / pr else 0) := rfl
@[simp, grind =] lemma truncatedAlphabetPostKernel_apply (Ω₀ : Finset Ω) (q : Ω → ℝ) (y z : Ω) :
    truncatedAlphabetPostKernel Ω₀ q y z =
      let pa : ℝ := ∑ x ∈ Ω₀, q x; let pr : ℝ := 1 - pa
      (if z = y then pa else 0) + pr * (if z ∉ Ω₀ then
        if pr = 0 then (1 : ℝ) / ((Finset.univ \ Ω₀).card : ℝ) else q z / pr else 0) := rfl

private lemma truncatedAlphabetPostKernel_eq_of_isProbDist {Ω₀ : Finset Ω} {q : Ω → ℝ}
    (hq : IsProbDist q) (y z : Ω) :
    truncatedAlphabetPostKernel Ω₀ q y z =
      (if z = y then ∑ x ∈ Ω₀, q x else 0) + (if z ∈ Ω₀ then 0 else q z) := by
  rw [truncatedAlphabetPostKernel_apply]; dsimp only; congr 1
  by_cases hz : z ∈ Ω₀
  · rw [ite_eq_right (not_not.2 hz), ite_eq_left hz, mul_zero]
  · rw [ite_eq_left hz, ite_eq_right hz]
    by_cases hpr0 : 1 - ∑ x ∈ Ω₀, q x = 0
    · rw [ite_eq_left hpr0, hpr0, zero_mul]
      have hsdiff : ∑ x ∈ Finset.univ \ Ω₀, q x = 0 := by
        linarith [Finset.sum_sdiff (Finset.subset_univ Ω₀) (f := q), hq.sum_eq_one, hpr0]
      exact (le_antisymm (hsdiff ▸ Finset.single_le_sum (fun x _ ↦ hq.nonneg x)
        (Finset.mem_sdiff.2 ⟨Finset.mem_univ z, hz⟩)) (hq.nonneg z)).symm
    · rw [ite_eq_right hpr0]; exact mul_div_cancel₀ (q z) hpr0

/-- Whenever `q` is a probability distribution on `Ω` with `0 < ∑ x ∈ Ω₀, q x`, every row of
`truncatedAlphabetPostKernel Ω₀ q` is a probability distribution on `Ω`, and pushing
`restrictedProbDist Ω₀ q` forward through `truncatedAlphabetPostKernel Ω₀ q` recovers `q`. -/
theorem sum_mul_truncatedAlphabetPostKernel_eq {Ω₀ : Finset Ω} {q : Ω → ℝ}
    (hq : IsProbDist q) (hpos : 0 < ∑ x ∈ Ω₀, q x) :
    (∀ y : Ω, IsProbDist (truncatedAlphabetPostKernel Ω₀ q y)) ∧
      (∀ z : Ω,
        ∑ y : Ω, restrictedProbDist Ω₀ q y * truncatedAlphabetPostKernel Ω₀ q y z = q z) := by
  have htail_eq : ∀ z : Ω, (if z ∈ Ω₀ then 0 else q z) = if z ∉ Ω₀ then q z else 0 := fun z ↦ by
    by_cases hz : z ∈ Ω₀ <;> simp [hz]
  have hfilt : (Finset.univ.filter fun x : Ω ↦ x ∉ Ω₀) = Finset.univ \ Ω₀ := by ext x; simp
  refine ⟨fun y ↦ isProbDist_iff.mpr ⟨fun z ↦ ?_, ?_⟩, fun z ↦ ?_⟩
  · rw [truncatedAlphabetPostKernel_eq_of_isProbDist hq]; refine add_nonneg ?_ ?_ <;>
      (split_ifs <;> first | exact hpos.le | exact le_rfl | exact hq.nonneg z)
  · simp_rw [truncatedAlphabetPostKernel_eq_of_isProbDist hq, htail_eq, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.sum_filter, hfilt]
    linarith [Finset.sum_sdiff (Finset.subset_univ Ω₀) (f := q), hq.sum_eq_one]
  · have hq_prob := isProbDist_restrictedProbDist hq hpos
    have hrow : ∀ y : Ω, restrictedProbDist Ω₀ q y * truncatedAlphabetPostKernel Ω₀ q y z =
        (if z = y then (∑ x ∈ Ω₀, q x) * restrictedProbDist Ω₀ q z else 0) +
          restrictedProbDist Ω₀ q y * (if z ∈ Ω₀ then 0 else q z) := fun y ↦ by
      rw [truncatedAlphabetPostKernel_eq_of_isProbDist hq, mul_add]; congr 1
      by_cases hzy : z = y
      · subst hzy; rw [ite_eq_left rfl, ite_eq_left rfl, mul_comm]
      · rw [ite_eq_right hzy, ite_eq_right hzy, mul_zero]
    simp_rw [hrow, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      ← Finset.sum_mul, hq_prob.sum_eq_one, one_mul, mul_restrictedProbDist_eq_ite hpos]
    by_cases hz : z ∈ Ω₀ <;> simp [hz]

/-- Multi-draft selection kernel composing `P₀` with `truncatedAlphabetPostKernel Ω₀ q`. -/
noncomputable def truncatedAlphabetComposedKernel {K : ℕ}
    (Ω₀ : Finset Ω) (q : Ω → ℝ) (P₀ : (Fin K → Ω) → Ω → ℝ) (x : Fin K → Ω) (z : Ω) : ℝ :=
  ∑ y : Ω, P₀ x y * truncatedAlphabetPostKernel Ω₀ q y z
lemma truncatedAlphabetComposedKernel_def {K : ℕ}
    (Ω₀ : Finset Ω) (q : Ω → ℝ) (P₀ : (Fin K → Ω) → Ω → ℝ) :
    truncatedAlphabetComposedKernel Ω₀ q P₀ = fun x z ↦
      ∑ y : Ω, P₀ x y * truncatedAlphabetPostKernel Ω₀ q y z := rfl
@[simp, grind =] lemma truncatedAlphabetComposedKernel_apply {K : ℕ}
    (Ω₀ : Finset Ω) (q : Ω → ℝ) (P₀ : (Fin K → Ω) → Ω → ℝ) (x : Fin K → Ω) (z : Ω) :
    truncatedAlphabetComposedKernel Ω₀ q P₀ x z =
      ∑ y : Ω, P₀ x y * truncatedAlphabetPostKernel Ω₀ q y z := rfl

/-- Whenever `P₀` is target-preserving for `(pJoint, restrictedProbDist Ω₀ q)` and `Ω₀` has positive
target mass, `truncatedAlphabetComposedKernel Ω₀ q P₀` is target-preserving for `(pJoint, q)` with
acceptance rate at least `(∑ x ∈ Ω₀, q x) * selectionAcceptProb pJoint P₀`. -/
theorem truncatedAlphabetComposedKernel_targetPreserving_and_acceptProb_ge {K : ℕ}
    {pJoint : (Fin K → Ω) → ℝ} (hp : IsProbDist pJoint) {q : Ω → ℝ} (hq : IsProbDist q)
    {Ω₀ : Finset Ω} (hpos : 0 < ∑ x ∈ Ω₀, q x) {P₀ : (Fin K → Ω) → Ω → ℝ}
    (hP₀ : IsTargetPreservingKernel pJoint (restrictedProbDist Ω₀ q) P₀) :
    IsTargetPreservingKernel pJoint q (truncatedAlphabetComposedKernel Ω₀ q P₀) ∧
      (∑ x ∈ Ω₀, q x) * selectionAcceptProb pJoint P₀ ≤
        selectionAcceptProb pJoint (truncatedAlphabetComposedKernel Ω₀ q P₀) := by
  obtain ⟨hrow_post, hmarg_post⟩ := sum_mul_truncatedAlphabetPostKernel_eq hq hpos
  rcases (isTargetPreservingKernel_iff _ _ _).mp hP₀ with ⟨hP₀_sel, hP₀_marg⟩
  rw [isSelectionKernel_iff] at hP₀_sel
  refine ⟨(isTargetPreservingKernel_iff _ _ _).mpr
    ⟨(isSelectionKernel_iff _).mpr fun x ↦ isProbDist_sum_mul (hP₀_sel x) hrow_post, fun z ↦ ?_⟩,
    ?_⟩
  · simp_rw [truncatedAlphabetComposedKernel_apply, Finset.mul_sum]; rw [Finset.sum_comm]
    have hswap : ∀ y : Ω, (∑ x : Fin K → Ω, pJoint x * (P₀ x y *
        truncatedAlphabetPostKernel Ω₀ q y z)) =
        restrictedProbDist Ω₀ q y * truncatedAlphabetPostKernel Ω₀ q y z := fun y ↦ by
      rw [← hP₀_marg y, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hswap]; exact hmarg_post z
  · rw [selectionAcceptProb_apply, selectionAcceptProb_apply, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun z _ ↦ ?_
    have hdiag : (∑ w ∈ Ω₀, q w) ≤ truncatedAlphabetPostKernel Ω₀ q z z := by
      rw [truncatedAlphabetPostKernel_eq_of_isProbDist hq, ite_eq_left rfl]
      refine le_add_of_nonneg_right ?_; split_ifs <;> first | exact le_rfl | exact hq.nonneg z
    have hpt : P₀ x z * (∑ w ∈ Ω₀, q w) ≤ truncatedAlphabetComposedKernel Ω₀ q P₀ x z := by
      rw [truncatedAlphabetComposedKernel_apply]
      exact (mul_le_mul_of_nonneg_left hdiag ((hP₀_sel x).nonneg z)).trans (Finset.single_le_sum
        (fun y _ ↦ mul_nonneg ((hP₀_sel x).nonneg y) ((hrow_post y).nonneg z)) (Finset.mem_univ z))
    exact (by ring : (∑ w ∈ Ω₀, q w) * (pJoint x * P₀ x z) =
      pJoint x * (P₀ x z * ∑ w ∈ Ω₀, q w)).trans_le (mul_le_mul_of_nonneg_left hpt (hp.nonneg x))

/-- For two independent non-identical draft distributions `p₁, p₂` restricted to `Ω₀ ⊆ Ω` with
positive subset masses and any two-draft importance-weighted kernel `β`, both restricted draft laws
are probability distributions supported on `Ω₀`, and composing `β` with single-draft speculative
sampling toward `q` is target-preserving and dominates `importanceAcceptProb`. -/
theorem nonIidTruncatedAlphabet_targetPreserving
    {p₁ p₂ q : Ω → ℝ} (hp₁ : IsProbDist p₁) (hp₂ : IsProbDist p₂) (hq : IsProbDist q)
    {Ω₀ : Finset Ω} (hpos₁ : 0 < ∑ x ∈ Ω₀, p₁ x) (hpos₂ : 0 < ∑ x ∈ Ω₀, p₂ x)
    {β : (Fin 2 → Ω) → Ω → ℝ} (hβ : IsImportanceWeightedKernel β) :
    let pJoint := nonIidProductDraftDist ![restrictedProbDist Ω₀ p₁, restrictedProbDist Ω₀ p₂]
    IsProbDist (restrictedProbDist Ω₀ p₁) ∧ IsProbDist (restrictedProbDist Ω₀ p₂) ∧
      (∀ x ∉ Ω₀, restrictedProbDist Ω₀ p₁ x = 0 ∧ restrictedProbDist Ω₀ p₂ x = 0) ∧
      IsTargetPreservingKernel pJoint q (composedSpeculativeKernel pJoint q β) ∧
      importanceAcceptProb pJoint q β ≤
        selectionAcceptProb pJoint (composedSpeculativeKernel pJoint q β) := by
  intro pJoint
  have hp1 := isProbDist_restrictedProbDist hp₁ hpos₁
  have hp2 := isProbDist_restrictedProbDist hp₂ hpos₂
  obtain ⟨htp, hge⟩ := suboptimalTwoStepScheme_joint_targetPreserving_and_ge
    (isProbDist_nonIidProductDraftDist (pVec := ![restrictedProbDist Ω₀ p₁,
      restrictedProbDist Ω₀ p₂]) fun i ↦ by fin_cases i <;> assumption) hq hβ
  exact ⟨hp1, hp2, fun x hx ↦ ⟨restrictedProbDist_eq_zero_of_notMem Ω₀ p₁ hx,
    restrictedProbDist_eq_zero_of_notMem Ω₀ p₂ hx⟩, htp, hge⟩

end TruncatedAlphabet

/-! ### Multi-stage pairwise grouping for `K ≥ 3` drafts (`iclr2025.tex` Remark `\ref{rem:tokens}`,
lines 415--418) -/

section MultiStageGrouping

variable {Ω : Type*} [Fintype Ω]

/-- Two-stage three-draft selection kernel on `Ω`: applies `β₁` to `(x 0, x 1)` to produce `u`, and
then applies `β₂` to `(u, x 2)`. -/
def twoStageThreeDraftKernel (β₁ β₂ : (Fin 2 → Ω) → Ω → ℝ) (x : Fin 3 → Ω) (y : Ω) : ℝ :=
  ∑ u : Ω, β₁ ![x 0, x 1] u * β₂ ![u, x 2] y
lemma twoStageThreeDraftKernel_def (β₁ β₂ : (Fin 2 → Ω) → Ω → ℝ) :
    twoStageThreeDraftKernel β₁ β₂ = fun x y ↦ ∑ u : Ω, β₁ ![x 0, x 1] u * β₂ ![u, x 2] y := rfl
@[simp, grind =] lemma twoStageThreeDraftKernel_apply (β₁ β₂ : (Fin 2 → Ω) → Ω → ℝ)
    (x : Fin 3 → Ω) (y : Ω) :
    twoStageThreeDraftKernel β₁ β₂ x y = ∑ u : Ω, β₁ ![x 0, x 1] u * β₂ ![u, x 2] y := rfl

/-- Under three independent drafts with marginals `p : Fin 3 → Ω → ℝ`, the intermediate marginal of
`twoStageThreeDraftKernel β₁ β₂` equals the intermediate marginal of `β₂` applied to two
independent tokens with marginals `importanceMarginal (nonIidProductDraftDist ![p 0, p 1]) β₁` and
`p 2`. -/
theorem importanceMarginal_twoStageThreeDraftKernel
    (p : Fin 3 → Ω → ℝ) (β₁ β₂ : (Fin 2 → Ω) → Ω → ℝ) :
    importanceMarginal (nonIidProductDraftDist p) (twoStageThreeDraftKernel β₁ β₂) =
      importanceMarginal (nonIidProductDraftDist
        ![importanceMarginal (nonIidProductDraftDist ![p 0, p 1]) β₁, p 2]) β₂ := by
  let e₃ : (Fin 3 → Ω) ≃ (Fin 2 → Ω) × Ω :=
    { toFun := fun x ↦ (![x 0, x 1], x 2), invFun := fun q ↦ ![q.1 0, q.1 1, q.2]
      left_inv := fun x ↦ funext fun i ↦ by fin_cases i <;> rfl
      right_inv := fun ⟨z, a⟩ ↦ Prod.ext (funext fun j ↦ by fin_cases j <;> rfl) rfl }
  ext y; let p₁ : Ω → ℝ := importanceMarginal (nonIidProductDraftDist ![p 0, p 1]) β₁
  rw [importanceMarginal_apply, importanceMarginal_apply]
  conv_lhs =>
    rw [Fintype.sum_equiv e₃ _ (fun q ↦ (nonIidProductDraftDist ![p 0, p 1] q.1 * p 2 q.2) *
        ∑ u : Ω, β₁ q.1 u * β₂ ![u, q.2] y) (fun x ↦ by
        have hp_eq : nonIidProductDraftDist p x =
            nonIidProductDraftDist ![p 0, p 1] ![x 0, x 1] * p 2 (x 2) := by
          simp [nonIidProductDraftDist_apply, Fin.prod_univ_three, Fin.prod_univ_two, mul_assoc]
        rw [hp_eq, twoStageThreeDraftKernel_apply]; rfl), Fintype.sum_prod_type]
  have h2sum (g : (Fin 2 → Ω) → ℝ) : ∑ w : Fin 2 → Ω, g w = ∑ a : Ω, ∑ b : Ω, g ![a, b] := by
    rw [← Fintype.sum_prod_type (fun q : Ω × Ω ↦ g ![q.1, q.2])]
    exact Fintype.sum_equiv (finTwoArrowEquiv Ω) _ _ fun w ↦
      congrArg g (funext fun k ↦ by fin_cases k <;> rfl)
  conv_rhs =>
    rw [h2sum]
    simp only [nonIidProductDraftDist_apply, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  have hinner : ∀ a : Ω, (∑ z : Fin 2 → Ω, ∑ u : Ω,
      (nonIidProductDraftDist ![p 0, p 1] z * p 2 a) * (β₁ z u * β₂ ![u, a] y)) =
      ∑ u : Ω, (p₁ u * p 2 a) * β₂ ![u, a] y := fun a ↦ by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    dsimp only [p₁]; rw [importanceMarginal_apply, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hinner]; exact Finset.sum_comm

variable [DecidableEq Ω]

/-- Sequential `(m + 1)`-draft pairwise reduction kernel: returns `x 0` deterministically when
`m = 0`, and at stage `m + 1` combines `Fin.init x` with `x (Fin.last (m + 1))` via `βStep m`. -/
def sequentialPairwiseKernel (βStep : ℕ → (Fin 2 → Ω) → Ω → ℝ) :
    (m : ℕ) → (Fin (m + 1) → Ω) → Ω → ℝ
  | 0, x, y => if y = x 0 then 1 else 0
  | m + 1, x, y =>
    ∑ u : Ω, sequentialPairwiseKernel βStep m (Fin.init x) u *
      βStep m ![u, x (Fin.last (m + 1))] y
@[simp, grind =] lemma sequentialPairwiseKernel_zero (βStep : ℕ → (Fin 2 → Ω) → Ω → ℝ)
    (x : Fin 1 → Ω) (y : Ω) :
    sequentialPairwiseKernel βStep 0 x y = if y = x 0 then 1 else 0 := rfl
@[simp, grind =] lemma sequentialPairwiseKernel_succ (βStep : ℕ → (Fin 2 → Ω) → Ω → ℝ) (m : ℕ)
    (x : Fin (m + 2) → Ω) (y : Ω) :
    sequentialPairwiseKernel βStep (m + 1) x y =
      ∑ u : Ω, sequentialPairwiseKernel βStep m (Fin.init x) u *
        βStep m ![u, x (Fin.last (m + 1))] y := rfl

/-- For every `m : ℕ`, whenever each `βStep k` is a two-draft importance-weighted kernel,
`sequentialPairwiseKernel βStep m` is an `(m + 1)`-draft importance-weighted kernel, and composing
it with single-draft speculative sampling is target-preserving for `(pJoint, q)`. -/
theorem sequentialPairwiseKernel_valid_and_targetPreserving
    (βStep : ℕ → (Fin 2 → Ω) → Ω → ℝ)
    (hβ : ∀ k : ℕ, IsImportanceWeightedKernel (βStep k)) (m : ℕ)
    {pJoint : (Fin (m + 1) → Ω) → ℝ} (hp : IsProbDist pJoint) {q : Ω → ℝ} (hq : IsProbDist q) :
    IsImportanceWeightedKernel (sequentialPairwiseKernel βStep m) ∧
      IsTargetPreservingKernel pJoint q
        (composedSpeculativeKernel pJoint q (sequentialPairwiseKernel βStep m)) := by
  have hkern : ∀ k : ℕ, IsImportanceWeightedKernel (sequentialPairwiseKernel βStep k) := fun k ↦ by
    induction k with
    | zero =>
      rw [isImportanceWeightedKernel_iff, isSelectionKernel_iff]
      refine ⟨fun x ↦ isProbDist_ite_eq (x 0), fun x y hy ↦ ?_⟩
      rw [sequentialPairwiseKernel_zero]; split_ifs with h
      · exact False.elim (hy (h ▸ Finset.mem_image_of_mem x (Finset.mem_univ 0)))
      · rfl
    | succ k ih =>
      rcases (isImportanceWeightedKernel_iff _).mp ih with ⟨ih_sel, ih_supp⟩
      rcases (isImportanceWeightedKernel_iff _).mp (hβ k) with ⟨hk_sel, hk_supp⟩
      rw [isSelectionKernel_iff] at ih_sel hk_sel
      rw [isImportanceWeightedKernel_iff, isSelectionKernel_iff]
      refine ⟨fun x ↦ isProbDist_sum_mul (ih_sel (Fin.init x))
        (fun u ↦ hk_sel ![u, x (Fin.last (k + 1))]), fun x y hy ↦ ?_⟩
      rw [sequentialPairwiseKernel_succ]; refine Finset.sum_eq_zero fun u _ ↦ ?_
      by_cases hu : u ∈ Finset.univ.image (Fin.init x)
      · have hy2 : y ∉ Finset.univ.image ![u, x (Fin.last (k + 1))] := by
          rintro him; rcases Finset.mem_image.1 him with ⟨j, _, rfl⟩; fin_cases j
          · rcases Finset.mem_image.1 hu with ⟨i, _, rfl⟩
            exact hy (Fin.init_def ▸ Finset.mem_image_of_mem x (Finset.mem_univ i.castSucc))
          · exact hy (Finset.mem_image_of_mem x (Finset.mem_univ (Fin.last (k + 1))))
        rw [hk_supp ![u, x (Fin.last (k + 1))] y hy2, mul_zero]
      · rw [ih_supp (Fin.init x) u hu, zero_mul]
  exact ⟨hkern m, isTargetPreservingKernel_composedSpeculativeKernel hp hq
    ((isImportanceWeightedKernel_iff _).mp (hkern m)).1⟩

/-- For any two-draft importance-weighted kernels `β₁` and `β₂`, `twoStageThreeDraftKernel β₁ β₂` is
a three-draft importance-weighted kernel, and composing it with single-draft speculative sampling
is target-preserving for `(pJoint, q)`. -/
theorem twoStageThreeDraftKernel_valid_and_targetPreserving
    {β₁ β₂ : (Fin 2 → Ω) → Ω → ℝ}
    (hβ₁ : IsImportanceWeightedKernel β₁) (hβ₂ : IsImportanceWeightedKernel β₂)
    {pJoint : (Fin 3 → Ω) → ℝ} (hp : IsProbDist pJoint) {q : Ω → ℝ} (hq : IsProbDist q) :
    IsImportanceWeightedKernel (twoStageThreeDraftKernel β₁ β₂) ∧
      IsTargetPreservingKernel pJoint q
        (composedSpeculativeKernel pJoint q (twoStageThreeDraftKernel β₁ β₂)) := by
  let βStep : ℕ → (Fin 2 → Ω) → Ω → ℝ := fun k ↦ if k = 0 then β₁ else β₂
  have heq : sequentialPairwiseKernel βStep 2 = twoStageThreeDraftKernel β₁ β₂ := by
    ext x y; simp only [sequentialPairwiseKernel_succ, sequentialPairwiseKernel_zero, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      twoStageThreeDraftKernel_apply]; rfl
  exact heq ▸ sequentialPairwiseKernel_valid_and_targetPreserving βStep
    (fun k ↦ by dsimp only [βStep]; split_ifs <;> assumption) 2 hp hq

end MultiStageGrouping

/-! ### Sorting-free variant of the truncated LP (`appendix/complexity.tex` Appendix G.1,
Eqs. `\eqref{eq:heur2}` and `\eqref{eq:p_Ieq3}`, lines 36--58) -/

section ComplexityVariantTruncatedLP

private lemma finset_univ_eq_union_cutoff (n s : ℕ) :
    (Finset.univ : Finset (Fin n)) = (Finset.univ.filter fun i : Fin n ↦ i.val < s) ∪
      (Finset.univ.filter fun i : Fin n ↦ s ≤ i.val) := by
  ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
  exact lt_or_ge i.val s

private lemma disjoint_filter_cutoff (n s : ℕ) :
    Disjoint (Finset.univ.filter fun i : Fin n ↦ i.val < s)
      (Finset.univ.filter fun i : Fin n ↦ s ≤ i.val) := by
  rw [Finset.disjoint_left]; intro i hi1 hi2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2; omega

private lemma erase_eq_union_cutoff {n : ℕ} (s : ℕ) (k : Fin n) :
    Finset.univ.erase k = (Finset.univ.filter fun i : Fin n ↦ i.val < s).erase k ∪
      (Finset.univ.filter fun i : Fin n ↦ s ≤ i.val).erase k := by
  ext i; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
    Finset.mem_filter, true_and]; omega

variable {n : ℕ}

/-- Sorting-free heuristic pairwise weight completion on `Fin n` with cutoff `s : ℕ`: sets
`w_{i,j} = 1` for `i < s ≤ j`, `w_{i,j} = 0` for `j < s ≤ i`, and `w_{i,j} = 1 / 2` for distinct
`i, j ≥ s`, retaining `w i j` on `i, j < s`. -/
noncomputable def complexityHeuristicWeights (s : ℕ) (w : Fin n → Fin n → ℝ) (i j : Fin n) : ℝ :=
  if i.val < s ∧ s ≤ j.val then 1
  else if s ≤ i.val ∧ j.val < s then 0
  else if s ≤ i.val ∧ s ≤ j.val ∧ i ≠ j then 1 / 2 else w i j
lemma complexityHeuristicWeights_def (s : ℕ) (w : Fin n → Fin n → ℝ) :
    complexityHeuristicWeights s w = fun i j ↦
      if i.val < s ∧ s ≤ j.val then 1 else if s ≤ i.val ∧ j.val < s then 0
      else if s ≤ i.val ∧ s ≤ j.val ∧ i ≠ j then 1 / 2 else w i j := rfl
@[simp, grind =] lemma complexityHeuristicWeights_apply (s : ℕ) (w : Fin n → Fin n → ℝ)
    (i j : Fin n) : complexityHeuristicWeights s w i j =
      if i.val < s ∧ s ≤ j.val then 1 else if s ≤ i.val ∧ j.val < s then 0
      else if s ≤ i.val ∧ s ≤ j.val ∧ i ≠ j then 1 / 2 else w i j := rfl

/-- Whenever `w` satisfies `IsSymmPairWeightMatrix w`, `complexityHeuristicWeights s w` also
satisfies `IsSymmPairWeightMatrix (complexityHeuristicWeights s w)`. -/
theorem complexityHeuristicWeights_valid (s : ℕ) {w : Fin n → Fin n → ℝ}
    (hw : IsSymmPairWeightMatrix w) :
    IsSymmPairWeightMatrix (complexityHeuristicWeights s w) := by
  rcases (isSymmPairWeightMatrix_iff w).mp hw with ⟨hw_nn, hw_sum⟩
  rw [isSymmPairWeightMatrix_iff]; refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [complexityHeuristicWeights_apply]
    split_ifs <;> first | exact zero_le_one | exact le_rfl | (norm_num; done) | exact hw_nn i j hij
  · have hji : j ≠ i := hij.symm
    rw [complexityHeuristicWeights_apply, complexityHeuristicWeights_apply]
    split_ifs <;> first | omega | (norm_num; done) | linarith [hw_sum i j hij]

/-- Literal un-restricted tail formula on `Fin n` with cutoff `s : ℕ`, where the `s ≤ k.val` branch
sums `p(i) p(k)` over all `i ∈ Finset.univ.erase k` rather than restricting `i` to `s ≤ i.val`. -/
def complexityTruncatedFormulaLiteral (s : ℕ) (p : Fin n → ℝ)
    (w : Fin n → Fin n → ℝ) (k : Fin n) : ℝ :=
  if k.val < s then p k ^ 2 +
    (∑ i ∈ (Finset.univ.filter fun i : Fin n ↦ i.val < s).erase k, 2 * p i * p k * w k i) +
    ∑ i ∈ Finset.univ.filter fun i : Fin n ↦ s ≤ i.val, 2 * p i * p k
  else p k ^ 2 + ∑ i ∈ Finset.univ.erase k, p i * p k
lemma complexityTruncatedFormulaLiteral_def (s : ℕ) (p : Fin n → ℝ) (w : Fin n → Fin n → ℝ) :
    complexityTruncatedFormulaLiteral s p w = fun k ↦
      if k.val < s then p k ^ 2 +
        (∑ i ∈ (Finset.univ.filter fun i : Fin n ↦ i.val < s).erase k, 2 * p i * p k * w k i) +
        ∑ i ∈ Finset.univ.filter fun i : Fin n ↦ s ≤ i.val, 2 * p i * p k
      else p k ^ 2 + ∑ i ∈ Finset.univ.erase k, p i * p k := rfl
@[simp, grind =] lemma complexityTruncatedFormulaLiteral_apply (s : ℕ) (p : Fin n → ℝ)
    (w : Fin n → Fin n → ℝ) (k : Fin n) : complexityTruncatedFormulaLiteral s p w k =
      if k.val < s then p k ^ 2 +
        (∑ i ∈ (Finset.univ.filter fun i : Fin n ↦ i.val < s).erase k, 2 * p i * p k * w k i) +
        ∑ i ∈ Finset.univ.filter fun i : Fin n ↦ s ≤ i.val, 2 * p i * p k
      else p k ^ 2 + ∑ i ∈ Finset.univ.erase k, p i * p k := rfl

/-- Repaired closed-form intermediate marginal on `Fin n` for `complexityHeuristicWeights s w`,
restricting the `s ≤ k.val` sum to distinct tail indices `s ≤ i.val`. -/
def complexityTruncatedFormulaRepaired (s : ℕ) (p : Fin n → ℝ)
    (w : Fin n → Fin n → ℝ) (k : Fin n) : ℝ :=
  if k.val < s then p k ^ 2 +
    (∑ i ∈ (Finset.univ.filter fun i : Fin n ↦ i.val < s).erase k, 2 * p i * p k * w k i) +
    ∑ i ∈ Finset.univ.filter fun i : Fin n ↦ s ≤ i.val, 2 * p i * p k
  else p k ^ 2 + ∑ i ∈ (Finset.univ.filter fun i : Fin n ↦ s ≤ i.val).erase k, p i * p k
lemma complexityTruncatedFormulaRepaired_def (s : ℕ) (p : Fin n → ℝ) (w : Fin n → Fin n → ℝ) :
    complexityTruncatedFormulaRepaired s p w = fun k ↦
      if k.val < s then p k ^ 2 +
        (∑ i ∈ (Finset.univ.filter fun i : Fin n ↦ i.val < s).erase k, 2 * p i * p k * w k i) +
        ∑ i ∈ Finset.univ.filter fun i : Fin n ↦ s ≤ i.val, 2 * p i * p k
      else p k ^ 2 + ∑ i ∈ (Finset.univ.filter fun i : Fin n ↦ s ≤ i.val).erase k, p i * p k := rfl
@[simp, grind =] lemma complexityTruncatedFormulaRepaired_apply (s : ℕ) (p : Fin n → ℝ)
    (w : Fin n → Fin n → ℝ) (k : Fin n) : complexityTruncatedFormulaRepaired s p w k =
      if k.val < s then p k ^ 2 +
        (∑ i ∈ (Finset.univ.filter fun i : Fin n ↦ i.val < s).erase k, 2 * p i * p k * w k i) +
        ∑ i ∈ Finset.univ.filter fun i : Fin n ↦ s ≤ i.val, 2 * p i * p k
      else p k ^ 2 + ∑ i ∈ (Finset.univ.filter fun i : Fin n ↦ s ≤ i.val).erase k, p i * p k := rfl

/-- The intermediate marginal `symmPairWeightsMarginal p (complexityHeuristicWeights s w)`
coincides identically with `complexityTruncatedFormulaRepaired s p w`. -/
theorem symmPairWeightsMarginal_complexityHeuristicWeights (s : ℕ)
    (p : Fin n → ℝ) (w : Fin n → Fin n → ℝ) :
    symmPairWeightsMarginal p (complexityHeuristicWeights s w) =
      complexityTruncatedFormulaRepaired s p w := by
  ext k; rw [symmPairWeightsMarginal_apply, complexityTruncatedFormulaRepaired_apply]
  let Ω₁ : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.val < s
  let Ω₂ : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ s ≤ i.val
  have hdisj' : Disjoint (Ω₁.erase k) (Ω₂.erase k) :=
    (disjoint_filter_cutoff n s).mono (Finset.erase_subset k Ω₁) (Finset.erase_subset k Ω₂)
  split_ifs with hks
  · have hk2 : k ∉ Ω₂ := fun hk ↦ by have := (Finset.mem_filter.1 hk).2; omega
    rw [erase_eq_union_cutoff s k, Finset.sum_union hdisj', Finset.erase_eq_of_notMem hk2,
      ← add_assoc]; congr 1
    · congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
      have his : i.val < s := (Finset.mem_filter.1 (Finset.mem_of_mem_erase hi)).2
      rw [complexityHeuristicWeights_apply]; split_ifs <;> first | rfl | omega
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [complexityHeuristicWeights_apply, ite_eq_left ⟨hks, (Finset.mem_filter.1 hi).2⟩, mul_one]
  · have hsk : s ≤ k.val := Nat.le_of_not_lt hks
    have hk1 : k ∉ Ω₁ := fun hk ↦ hks (Finset.mem_filter.1 hk).2
    rw [erase_eq_union_cutoff s k, Finset.sum_union hdisj', Finset.erase_eq_of_notMem hk1]
    have h0 : (∑ i ∈ Ω₁, 2 * p i * p k * complexityHeuristicWeights s w k i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have his : i.val < s := (Finset.mem_filter.1 hi).2
        rw [complexityHeuristicWeights_apply, ite_eq_right (by omega), ite_eq_left ⟨hsk, his⟩,
          mul_zero]
    rw [h0, zero_add]; congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hki : k ≠ i := (Finset.ne_of_mem_erase hi).symm
    have hsi : s ≤ i.val := (Finset.mem_filter.1 (Finset.mem_of_mem_erase hi)).2
    rw [complexityHeuristicWeights_apply, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left ⟨hsk, hsi, hki⟩]; ring

/-- Whenever `p` is a probability distribution on `Fin n` and `w` satisfies
`IsSymmPairWeightMatrix w`, `complexityTruncatedFormulaRepaired s p w` is a probability
distribution on `Fin n`. -/
theorem isProbDist_complexityTruncatedFormulaRepaired (s : ℕ) {p : Fin n → ℝ}
    (hp : IsProbDist p) {w : Fin n → Fin n → ℝ} (hw : IsSymmPairWeightMatrix w) :
    IsProbDist (complexityTruncatedFormulaRepaired s p w) := by
  rw [← symmPairWeightsMarginal_complexityHeuristicWeights]
  exact isProbDist_symmPairWeightsMarginal hp (complexityHeuristicWeights_valid s hw)

/-- Universal cross-mass excess identity: for any probability distribution `p` on `Fin n` and
symmetric pairwise weight matrix `w`, summing `complexityTruncatedFormulaLiteral s p w` over
`Fin n` equals `1 + (∑_{i < s} p(i)) * (∑_{k ≥ s} p(k))`. -/
theorem sum_complexityTruncatedFormulaLiteral_eq (s : ℕ) {p : Fin n → ℝ}
    (hp : IsProbDist p) {w : Fin n → Fin n → ℝ} (hw : IsSymmPairWeightMatrix w) :
    (∑ k : Fin n, complexityTruncatedFormulaLiteral s p w k) =
      1 + (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < s), p i) *
        (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ s ≤ k.val), p k) := by
  let Ω₁ : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.val < s
  let Ω₂ : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ s ≤ k.val
  have hdiff : ∀ k : Fin n, complexityTruncatedFormulaLiteral s p w k =
      complexityTruncatedFormulaRepaired s p w k +
        if s ≤ k.val then ∑ i ∈ Ω₁, p i * p k else 0 := fun k ↦ by
    rw [complexityTruncatedFormulaLiteral_apply, complexityTruncatedFormulaRepaired_apply]
    split_ifs with hks hsk <;> try omega
    · exact (add_zero _).symm
    · have hk1 : k ∉ Ω₁ := fun hk ↦ hks (Finset.mem_filter.1 hk).2
      rw [erase_eq_union_cutoff s k, Finset.erase_eq_of_notMem hk1,
        Finset.sum_union ((disjoint_filter_cutoff n s).mono_right (Finset.erase_subset k Ω₂))]; ring
  simp_rw [hdiff, Finset.sum_add_distrib,
    (isProbDist_complexityTruncatedFormulaRepaired s hp hw).sum_eq_one, ← Finset.sum_filter]
  congr 1; simp_rw [← Finset.sum_mul, ← Finset.mul_sum]; rfl

/-- Explicit `Fin 2` counterexample with `s = 1`, `p = ![1/2, 1/2]`, `q = ![3/4, 1/4]`
(`StrictAnti (fun i ↦ q i - p i ^ 2)`), and `w i j = if i = j then 0 else 1/2`, for which
`complexityTruncatedFormulaLiteral 1 p w` sums to `5 / 4 ≠ 1`. -/
theorem complexityTruncatedFormulaLiteral_counterexample :
    let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let q : Fin 2 → ℝ := ![3 / 4, 1 / 4]
    let w : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 0 else 1 / 2
    IsProbDist p ∧ IsProbDist q ∧ p ≠ q ∧ StrictAnti (fun i : Fin 2 ↦ q i - p i ^ 2) ∧
      IsSymmPairWeightMatrix w ∧
      (∑ k : Fin 2, complexityTruncatedFormulaLiteral 1 p w k) = 5 / 4 ∧
      (∑ k : Fin 2, complexityTruncatedFormulaLiteral 1 p w k) ≠ 1 := by
  intro p q w
  have hp : IsProbDist p := isProbDist_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> dsimp [p] <;> norm_num, by simp [Fin.sum_univ_two, p]; norm_num⟩
  have hq : IsProbDist q := isProbDist_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> dsimp [q] <;> norm_num, by simp [Fin.sum_univ_two, q]; norm_num⟩
  have hpq : p ≠ q := fun h ↦ by have h0 := congr_fun h 0; simp [p, q] at h0; norm_num at h0
  have hanti : StrictAnti (fun i : Fin 2 ↦ q i - p i ^ 2) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | (dsimp [p, q]; norm_num)
  have hw : IsSymmPairWeightMatrix w := (isSymmPairWeightMatrix_iff w).mpr
    ⟨fun i j hij ↦ by dsimp [w]; rw [ite_eq_right hij]; norm_num,
      fun i j hij ↦ by dsimp [w]; rw [ite_eq_right hij, ite_eq_right hij.symm]; norm_num⟩
  have hsum : (∑ k : Fin 2, complexityTruncatedFormulaLiteral 1 p w k) = 5 / 4 := by
    rw [sum_complexityTruncatedFormulaLiteral_eq 1 hp hw,
      show (Finset.univ.filter fun i : Fin 2 ↦ i.val < 1) = {0} by decide,
      show (Finset.univ.filter fun k : Fin 2 ↦ 1 ≤ k.val) = {1} by decide,
      Finset.sum_singleton, Finset.sum_singleton]; dsimp [p]; norm_num
  exact ⟨hp, hq, hpq, hanti, hw, hsum, by linarith⟩

/-- The full acceptance objective `∑ i, min (q i) (complexityTruncatedFormulaRepaired s p w i)`
splits into the `s`-token prefix objective plus a `w`-independent tail over `s ≤ i.val`. -/
theorem complexityTruncatedObjective_split (s : ℕ) (p q : Fin n → ℝ) (w : Fin n → Fin n → ℝ) :
    (∑ i : Fin n, min (q i) (complexityTruncatedFormulaRepaired s p w i)) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < s),
        min (q i) (complexityTruncatedFormulaRepaired s p w i)) +
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ s ≤ i.val), min (q i)
        (p i ^ 2 + ∑ j ∈ (Finset.univ.filter fun j : Fin n ↦ s ≤ j.val).erase i, p j * p i) := by
  conv_lhs => rw [finset_univ_eq_union_cutoff n s, Finset.sum_union (disjoint_filter_cutoff n s)]
  congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [complexityTruncatedFormulaRepaired_apply, ite_eq_right (not_lt.2 (Finset.mem_filter.1 hi).2)]

/-- Maximizing `∑ i : Fin n, min (q i) (complexityTruncatedFormulaRepaired s p w i)` over `S` is
equivalent to maximizing the `s`-token prefix objective over `S`. -/
theorem isMaxOn_complexityTruncatedObjective_iff (s : ℕ) (p q : Fin n → ℝ)
    (S : Set (Fin n → Fin n → ℝ)) (w₀ : Fin n → Fin n → ℝ) :
    IsMaxOn (fun w ↦ ∑ i : Fin n, min (q i) (complexityTruncatedFormulaRepaired s p w i)) S w₀ ↔
      IsMaxOn (fun w ↦ ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < s),
        min (q i) (complexityTruncatedFormulaRepaired s p w i)) S w₀ := by
  simp_rw [complexityTruncatedObjective_split s p q]
  exact ⟨fun h w hw ↦ le_of_add_le_add_right (h hw), fun h w hw ↦ add_le_add (h hw) le_rfl⟩

/-- For any `s : ℕ` and vectors `p, q : Fin n → ℝ`, the `s`-token prefix objective
`w ↦ ∑_{i < s} min (q i) (complexityTruncatedFormulaRepaired s p w i)` attains its maximum on
`{w | IsSymmPairWeightMatrix w}`. -/
theorem exists_isMaxOn_complexityTruncatedPrefixObjective (s : ℕ) (p q : Fin n → ℝ) :
    ∃ wAlg : Fin n → Fin n → ℝ, IsSymmPairWeightMatrix wAlg ∧
      IsMaxOn (fun w ↦ ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < s),
        min (q i) (complexityTruncatedFormulaRepaired s p w i))
        {w | IsSymmPairWeightMatrix w} wAlg := by
  have hobj : (fun w ↦ ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < s),
      min (q i) (complexityTruncatedFormulaRepaired s p w i)) =
    (fun w ↦ ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < s),
      min (q i) (truncatedLpMarginal s p w i)) := funext fun w ↦
    Finset.sum_congr rfl fun i hi ↦ by
      have his := (Finset.mem_filter.1 hi).2
      rw [complexityTruncatedFormulaRepaired_apply, truncatedLpMarginal_apply,
        ite_eq_left his, ite_eq_left his]
  rw [hobj]; exact exists_isMaxOn_truncatedLpPrefixObjective s p q

/-- For any optimal full-alphabet symmetric weight matrix `wStar`, `complexityHeuristicWeights`
induces a target-preserving two-step speculative kernel whose repaired objective and selection
acceptance rate are at least `optimalSelectionAcceptProb (iidDraftDist 2 p) q -
∑_{i ≥ s} max (q i - p i ^ 2) 0`. -/
theorem complexityTruncated_suboptimality_bound (s : ℕ)
    {p q : Fin n → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    {wStar : Fin n → Fin n → ℝ} (hwStar : IsSymmPairWeightMatrix wStar)
    (hmax : IsMaxOn (fun w ↦ ∑ i : Fin n, min (q i) (symmPairWeightsMarginal p w i))
      {w | IsSymmPairWeightMatrix w} wStar) :
    IsTargetPreservingKernel (iidDraftDist 2 p) q (composedSpeculativeKernel (iidDraftDist 2 p) q
      (symmPairWeightsKernel (complexityHeuristicWeights s wStar))) ∧
    optimalSelectionAcceptProb (iidDraftDist 2 p) q -
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ s ≤ i.val), max (q i - p i ^ 2) 0) ≤
      ∑ i : Fin n, min (q i) (complexityTruncatedFormulaRepaired s p wStar i) ∧
    optimalSelectionAcceptProb (iidDraftDist 2 p) q -
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ s ≤ i.val), max (q i - p i ^ 2) 0) ≤
      selectionAcceptProb (iidDraftDist 2 p) (composedSpeculativeKernel (iidDraftDist 2 p) q
        (symmPairWeightsKernel (complexityHeuristicWeights s wStar))) := by
  obtain ⟨hopt_eq, _, _⟩ := symmPairWeightsLP_attains_optimalSelectionAcceptProb hp hq hwStar hmax
  obtain ⟨htp, hcomp_ge⟩ := suboptimalTwoStepScheme_targetPreserving_and_ge hp hq
    (isImportanceWeightedKernel_symmPairWeightsKernel (complexityHeuristicWeights_valid s hwStar))
  rw [importanceAcceptProb_symmPairWeightsKernel,
    symmPairWeightsMarginal_complexityHeuristicWeights] at hcomp_ge
  let Ω₁ : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.val < s
  let Ω₂ : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ s ≤ i.val
  have hle1 : ∀ i : Fin n, i.val < s →
      symmPairWeightsMarginal p wStar i ≤ complexityTruncatedFormulaRepaired s p wStar i := by
    intro i his; have hi2 : i ∉ Ω₂ := fun hi ↦ by have := (Finset.mem_filter.1 hi).2; omega
    rw [symmPairWeightsMarginal_apply, complexityTruncatedFormulaRepaired_apply, ite_eq_left his,
      erase_eq_union_cutoff s i, Finset.erase_eq_of_notMem hi2,
      Finset.sum_union ((disjoint_filter_cutoff n s).mono_left (Finset.erase_subset i Ω₁)),
      ← add_assoc]
    exact add_le_add le_rfl (Finset.sum_le_sum fun j hj ↦ mul_le_of_le_one_right
      (mul_nonneg (mul_nonneg (by norm_num) (hp.nonneg j)) (hp.nonneg i))
      (hwStar.le_one fun h ↦ hi2 (h ▸ hj)))
  have hle2 : ∀ i : Fin n, s ≤ i.val →
      p i ^ 2 ≤ complexityTruncatedFormulaRepaired s p wStar i := fun i hsi ↦ by
    rw [complexityTruncatedFormulaRepaired_apply, ite_eq_right (not_lt.2 hsi)]
    exact le_add_of_nonneg_right
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hp.nonneg j) (hp.nonneg i))
  have hlp_ge : optimalSelectionAcceptProb (iidDraftDist 2 p) q -
      (∑ i ∈ Ω₂, max (q i - p i ^ 2) 0) ≤
      ∑ i : Fin n, min (q i) (complexityTruncatedFormulaRepaired s p wStar i) := by
    rw [← hopt_eq]; simp_rw [min_comm (q _)]; exact truncatedLp_penalty_sandwich s hle1 hle2
  exact ⟨htp, hlp_ge, hlp_ge.trans hcomp_ge⟩

/-- For any symmetric pairwise weight matrix `wAlg` maximizing the `s`-token prefix objective on
`{w | IsSymmPairWeightMatrix w}`, composing
`symmPairWeightsKernel (complexityHeuristicWeights s wAlg)` with single-draft speculative sampling
is target-preserving with acceptance rate at least
`optimalSelectionAcceptProb (iidDraftDist 2 p) q - ∑_{i ≥ s} max (q i - p i ^ 2) 0`. -/
theorem complexityTruncated_algorithm_acceptProb_ge (s : ℕ)
    {p q : Fin n → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    {wAlg : Fin n → Fin n → ℝ} (hwAlg : IsSymmPairWeightMatrix wAlg)
    (hmax : IsMaxOn (fun w ↦ ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < s),
      min (q i) (complexityTruncatedFormulaRepaired s p w i))
      {w | IsSymmPairWeightMatrix w} wAlg) :
    IsTargetPreservingKernel (iidDraftDist 2 p) q (composedSpeculativeKernel (iidDraftDist 2 p) q
      (symmPairWeightsKernel (complexityHeuristicWeights s wAlg))) ∧
    optimalSelectionAcceptProb (iidDraftDist 2 p) q -
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ s ≤ i.val), max (q i - p i ^ 2) 0) ≤
      selectionAcceptProb (iidDraftDist 2 p) (composedSpeculativeKernel (iidDraftDist 2 p) q
        (symmPairWeightsKernel (complexityHeuristicWeights s wAlg))) := by
  obtain ⟨wStar, hwStar, hmaxStar⟩ := exists_isMaxOn_symmPairWeightsLP p q
  obtain ⟨_, hstar_ge, _⟩ := complexityTruncated_suboptimality_bound s hp hq hwStar hmaxStar
  have hdom := ((isMaxOn_complexityTruncatedObjective_iff s p q
    {w | IsSymmPairWeightMatrix w} wAlg).mpr hmax) hwStar
  obtain ⟨htp, hcomp_ge⟩ := suboptimalTwoStepScheme_targetPreserving_and_ge hp hq
    (isImportanceWeightedKernel_symmPairWeightsKernel (complexityHeuristicWeights_valid s hwAlg))
  rw [importanceAcceptProb_symmPairWeightsKernel,
    symmPairWeightsMarginal_complexityHeuristicWeights] at hcomp_ge
  exact ⟨htp, (hstar_ge.trans hdom).trans hcomp_ge⟩

end ComplexityVariantTruncatedLP

end Papers.arxiv_2410_18234
