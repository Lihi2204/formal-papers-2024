module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charles Guille-Escuret, Eugene Ndiaye,
   "Finite Sample Confidence Regions for Linear Regression Parameters Using Arbitrary
   Predictors", arXiv:2401.15254 (v1), https://arxiv.org/abs/2401.15254. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_15254.SettingAndCoverage
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.ProperSpace

import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# MILP Representation and Boundedness of Residual-Interval Confidence Regions

This module formalizes the binary-slack and Big-M mixed-integer linear programming (MILP)
formulations of residual-interval confidence regions, exact Big-M equivalence under boundedness,
an unbounded sharpness counterexample, and geometric criteria for unboundedness/emptiness,
boundedness, closedness, and compactness, proved in Lean under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2401_15254.binarySlackFeasible`,
  `Papers.arxiv_2401_15254.mem_confidenceRegion_iff_exists_binarySlack`,
  `Papers.arxiv_2401_15254.mem_riiConfidenceRegion_iff_exists_binarySlack`: binary-slack
  formulation of residual-interval confidence regions.
* `Papers.arxiv_2401_15254.bigMFeasible`,
  `Papers.arxiv_2401_15254.milpShadowSet`,
  `Papers.arxiv_2401_15254.bigMFeasible.to_binarySlackFeasible`,
  `Papers.arxiv_2401_15254.milpShadowSet_subset_confidenceRegion`,
  `Papers.arxiv_2401_15254.bigMThreshold`,
  `Papers.arxiv_2401_15254.bigMThreshold_nonneg`,
  `Papers.arxiv_2401_15254.confidenceRegion_eq_milpShadowSet_of_le`,
  `Papers.arxiv_2401_15254.exists_bigMThreshold_of_isBounded`,
  `Papers.arxiv_2401_15254.exists_bigMThreshold_rii_of_isBounded`,
  `Papers.arxiv_2401_15254.milpShadowSet_strict_subset_of_unbounded_example`,
  `Papers.arxiv_2401_15254.milpShadowSet_ne_of_unbounded_example`: Big-M MILP
  feasible set projection, universal inclusion, exact Big-M equivalence for bounded regions, and
  strict-inclusion counterexample for unbounded regions.
* `Papers.arxiv_2401_15254.not_isBounded_confidenceRegion_of_exists_span_lt`,
  `Papers.arxiv_2401_15254.confidenceRegion_empty_or_not_isBounded_of_span_lt`,
  `Papers.arxiv_2401_15254.confidenceRegion_empty_or_not_isBounded_of_lt_dim`,
  `Papers.arxiv_2401_15254.riiConfidenceRegion_empty_or_not_isBounded_of_lt_dim`,
  `Papers.arxiv_2401_15254.isClosed_confidenceRegion`,
  `Papers.arxiv_2401_15254.isBounded_confidenceRegion_of_forall_span_eq_top`,
  `Papers.arxiv_2401_15254.isCompact_confidenceRegion_of_forall_span_eq_top`,
  `Papers.arxiv_2401_15254.isCompact_riiConfidenceRegion_of_forall_span_eq_top`,
  `Papers.arxiv_2401_15254.exists_bigMThreshold_of_forall_span_eq_top`,
  `Papers.arxiv_2401_15254.generalPosition_2d_compact_milp_benchmark`: geometric span criteria
  for unboundedness/emptiness, boundedness, closedness, compactness, Big-M validity, and a
  general-position two-dimensional benchmark.

## Source correspondence

* `binarySlackFeasible` and `mem_confidenceRegion_iff_exists_binarySlack` formalize the binary
  slack reformulation in Eq. (11) of Guille-Escuret and Ndiaye (`arXiv:2401.15254v1`,
  Section 4.3).
* `bigMFeasible`, `milpShadowSet`, `milpShadowSet_subset_confidenceRegion`,
  `confidenceRegion_eq_milpShadowSet_of_le`, and `exists_bigMThreshold_of_isBounded` formalize the
  Big-M MILP representation in Eq. (12) and its equivalence with the confidence region when
  bounded and `M` is sufficiently large (Section 4.3).
* `not_isBounded_confidenceRegion_of_exists_span_lt`,
  `confidenceRegion_empty_or_not_isBounded_of_lt_dim`,
  `riiConfidenceRegion_empty_or_not_isBounded_of_lt_dim`,
  `isBounded_confidenceRegion_of_forall_span_eq_top`, and
  `isCompact_confidenceRegion_of_forall_span_eq_top` formalize the boundedness and
  unboundedness/emptiness characterization in Section 4.4.
-/

@[expose] public section

namespace Papers.arxiv_2401_15254

open Finset

open scoped InnerProductSpace

attribute [local instance] Classical.propDecidable

/-! ### Binary Slack MILP Formulation -/

/-- Binary-slack feasibility predicate for level-`k` residual-interval membership: `a` takes values
in `{0, 1}`, has sum at least `k`, and activates `⟪θ, X i⟫_ℝ ∈ residualInterval (Y i) (Yhat i)`
whenever `a i = 1`. -/
def binarySlackFeasible {m d : ℕ} (k : ℕ) (X : Fin m → EuclideanSpace ℝ (Fin d))
    (Y Yhat : Fin m → ℝ) (θ : EuclideanSpace ℝ (Fin d)) (a : Fin m → ℕ) : Prop :=
  (∀ i, a i = 0 ∨ a i = 1) ∧ k ≤ ∑ i : Fin m, a i ∧
    ∀ i, a i = 1 → ⟪θ, X i⟫_ℝ ∈ residualInterval (Y i) (Yhat i)

/-- Definitional unfolding lemma for `binarySlackFeasible`. -/
@[simp] theorem binarySlackFeasible_def {m d : ℕ} (k : ℕ)
    (X : Fin m → EuclideanSpace ℝ (Fin d)) (Y Yhat : Fin m → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (a : Fin m → ℕ) :
    binarySlackFeasible k X Y Yhat θ a ↔
      (∀ i, a i = 0 ∨ a i = 1) ∧ k ≤ ∑ i : Fin m, a i ∧
        ∀ i, a i = 1 → ⟪θ, X i⟫_ℝ ∈ residualInterval (Y i) (Yhat i) := Iff.rfl

/-- Membership in `confidenceRegion k X Y Yhat` is equivalent to the existence of binary slack
variables satisfying `binarySlackFeasible`. -/
theorem mem_confidenceRegion_iff_exists_binarySlack {m d : ℕ} (k : ℕ)
    (X : Fin m → EuclideanSpace ℝ (Fin d)) (Y Yhat : Fin m → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    θ ∈ confidenceRegion k X Y Yhat ↔
      ∃ a : Fin m → ℕ, binarySlackFeasible k X Y Yhat θ a := by
  rw [mem_confidenceRegion_iff, coverageCount_def]
  constructor
  · intro hk
    refine ⟨fun i => if ⟪θ, X i⟫_ℝ ∈ residualInterval (Y i) (Yhat i) then 1 else 0,
      fun i => by dsimp only; split_ifs <;> simp, ?_, fun i hi => by
        dsimp only at hi; split_ifs at hi with h; exact h⟩
    rw [Finset.card_filter] at hk
    exact hk
  · rintro ⟨a, ha_bin, ha_sum, ha_mem⟩
    rw [Finset.card_filter]
    refine ha_sum.trans (Finset.sum_le_sum fun i _ => ?_)
    rcases ha_bin i with hi | hi
    · rw [hi]; exact Nat.zero_le _
    · by_cases h : ⟪θ, X i⟫_ℝ ∈ residualInterval (Y i) (Yhat i)
      · simp [hi, h]
      · exact absurd (ha_mem i hi) h

/-- Membership in `riiConfidenceRegion α b X Y Yhat` is equivalent to the existence of binary
slack variables at threshold `kThreshold m α b`. -/
theorem mem_riiConfidenceRegion_iff_exists_binarySlack {m d : ℕ} (α b : ℝ)
    (X : Fin m → EuclideanSpace ℝ (Fin d)) (Y Yhat : Fin m → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    θ ∈ riiConfidenceRegion α b X Y Yhat ↔
      ∃ a : Fin m → ℕ, binarySlackFeasible (kThreshold m α b) X Y Yhat θ a := by
  rw [riiConfidenceRegion_def, mem_confidenceRegion_iff_exists_binarySlack]

/-! ### Big-M MILP Formulation and Equivalence -/

/-- Big-M mixed-integer linear feasibility predicate with binary slack variables `a` and big-M
constant `M`. -/
def bigMFeasible {m d : ℕ} (k : ℕ) (M : ℝ) (X : Fin m → EuclideanSpace ℝ (Fin d))
    (Y Yhat : Fin m → ℝ) (θ : EuclideanSpace ℝ (Fin d)) (a : Fin m → ℕ) : Prop :=
  (∀ i, a i = 0 ∨ a i = 1) ∧ k ≤ ∑ i : Fin m, a i ∧
    (∀ i, min (Y i) (Yhat i) - (1 - (a i : ℝ)) * M ≤ ⟪θ, X i⟫_ℝ) ∧
    (∀ i, ⟪θ, X i⟫_ℝ ≤ max (Y i) (Yhat i) + (1 - (a i : ℝ)) * M)

/-- Definitional unfolding lemma for `bigMFeasible`. -/
@[simp] theorem bigMFeasible_def {m d : ℕ} (k : ℕ) (M : ℝ)
    (X : Fin m → EuclideanSpace ℝ (Fin d)) (Y Yhat : Fin m → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (a : Fin m → ℕ) :
    bigMFeasible k M X Y Yhat θ a ↔
      (∀ i, a i = 0 ∨ a i = 1) ∧ k ≤ ∑ i : Fin m, a i ∧
        (∀ i, min (Y i) (Yhat i) - (1 - (a i : ℝ)) * M ≤ ⟪θ, X i⟫_ℝ) ∧
        (∀ i, ⟪θ, X i⟫_ℝ ≤ max (Y i) (Yhat i) + (1 - (a i : ℝ)) * M) := Iff.rfl

/-- Parameter projection (`θ`-shadow) of the Big-M MILP feasible set for parameter `M`. -/
def milpShadowSet {m d : ℕ} (k : ℕ) (M : ℝ) (X : Fin m → EuclideanSpace ℝ (Fin d))
    (Y Yhat : Fin m → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {θ | ∃ a, bigMFeasible k M X Y Yhat θ a}

/-- Definitional unfolding lemma for `milpShadowSet`. -/
theorem milpShadowSet_def {m d : ℕ} (k : ℕ) (M : ℝ) (X : Fin m → EuclideanSpace ℝ (Fin d))
    (Y Yhat : Fin m → ℝ) :
    milpShadowSet k M X Y Yhat = {θ | ∃ a, bigMFeasible k M X Y Yhat θ a} := rfl

/-- Membership characterization for `milpShadowSet`. -/
@[simp] theorem mem_milpShadowSet_iff {m d : ℕ} (k : ℕ) (M : ℝ)
    (X : Fin m → EuclideanSpace ℝ (Fin d)) (Y Yhat : Fin m → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    θ ∈ milpShadowSet k M X Y Yhat ↔ ∃ a, bigMFeasible k M X Y Yhat θ a := Iff.rfl

/-- Every feasible solution `(θ, a)` of the Big-M MILP satisfies the binary-slack constraints for
every value of `M : ℝ`. -/
theorem bigMFeasible.to_binarySlackFeasible {m d : ℕ} {k : ℕ} {M : ℝ}
    {X : Fin m → EuclideanSpace ℝ (Fin d)} {Y Yhat : Fin m → ℝ}
    {θ : EuclideanSpace ℝ (Fin d)} {a : Fin m → ℕ}
    (h : bigMFeasible k M X Y Yhat θ a) :
    binarySlackFeasible k X Y Yhat θ a := by
  rcases h with ⟨ha_bin, ha_sum, hmin, hmax⟩
  refine ⟨ha_bin, ha_sum, fun i hi => ?_⟩
  have hmin_i := hmin i
  have hmax_i := hmax i
  rw [hi, Nat.cast_one, sub_self, zero_mul] at hmin_i hmax_i
  rw [sub_zero] at hmin_i
  rw [add_zero] at hmax_i
  exact (mem_residualInterval_iff _ _ _).mpr ⟨hmin_i, hmax_i⟩

/-- The Big-M MILP parameter projection is always a subset of `confidenceRegion k X Y Yhat`, for
every real value of `M`. -/
theorem milpShadowSet_subset_confidenceRegion {m d : ℕ} (k : ℕ) (M : ℝ)
    (X : Fin m → EuclideanSpace ℝ (Fin d)) (Y Yhat : Fin m → ℝ) :
    milpShadowSet k M X Y Yhat ⊆ confidenceRegion k X Y Yhat := by
  intro θ hθ
  rw [mem_milpShadowSet_iff] at hθ
  rcases hθ with ⟨a, ha⟩
  exact (mem_confidenceRegion_iff_exists_binarySlack k X Y Yhat θ).mpr
    ⟨a, ha.to_binarySlackFeasible⟩

/-- Explicit Big-M threshold associated with a norm bound `R` on `θ`:
`∑ i, (|Y i| + |Yhat i| + R * ‖X i‖)`. -/
noncomputable def bigMThreshold {m d : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin d))
    (Y Yhat : Fin m → ℝ) (R : ℝ) : ℝ :=
  ∑ i : Fin m, (|Y i| + |Yhat i| + R * ‖X i‖)

/-- Definitional unfolding lemma for `bigMThreshold`. -/
@[simp] theorem bigMThreshold_def {m d : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin d))
    (Y Yhat : Fin m → ℝ) (R : ℝ) :
    bigMThreshold X Y Yhat R = ∑ i : Fin m, (|Y i| + |Yhat i| + R * ‖X i‖) := rfl

/-- `bigMThreshold X Y Yhat R` is nonnegative whenever `0 ≤ R`. -/
theorem bigMThreshold_nonneg {m d : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin d))
    (Y Yhat : Fin m → ℝ) {R : ℝ} (hR : 0 ≤ R) :
    0 ≤ bigMThreshold X Y Yhat R := by
  rw [bigMThreshold_def]
  exact Finset.sum_nonneg fun i _ =>
    add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (mul_nonneg hR (norm_nonneg _))

private lemma inner_bound_of_bigMThreshold {m d : ℕ}
    {X : Fin m → EuclideanSpace ℝ (Fin d)} {Y Yhat : Fin m → ℝ} {R M : ℝ}
    (hR0 : 0 ≤ R) {θ : EuclideanSpace ℝ (Fin d)} (hθ : ‖θ‖ ≤ R)
    (hM : bigMThreshold X Y Yhat R ≤ M) (i : Fin m) :
    min (Y i) (Yhat i) - M ≤ ⟪θ, X i⟫_ℝ ∧ ⟪θ, X i⟫_ℝ ≤ max (Y i) (Yhat i) + M := by
  have hterm : |Y i| + |Yhat i| + R * ‖X i‖ ≤ M := by
    refine le_trans ?_ hM
    rw [bigMThreshold_def]
    exact Finset.single_le_sum (fun j _ =>
      add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (mul_nonneg hR0 (norm_nonneg (X j))))
      (Finset.mem_univ i)
  have hinner : |⟪θ, X i⟫_ℝ| ≤ R * ‖X i‖ :=
    (abs_real_inner_le_norm θ (X i)).trans (mul_le_mul_of_nonneg_right hθ (norm_nonneg _))
  have hmin_le : min (Y i) (Yhat i) ≤ |Y i| + |Yhat i| :=
    (min_le_left _ _).trans ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))
  have hneg_le_max : -(|Y i| + |Yhat i|) ≤ max (Y i) (Yhat i) := by
    have h1 : -(|Y i| + |Yhat i|) ≤ Y i := by linarith [neg_abs_le (Y i), abs_nonneg (Yhat i)]
    exact h1.trans (le_max_left _ _)
  exact ⟨by linarith [(abs_le.mp hinner).1], by linarith [(abs_le.mp hinner).2]⟩

/-- When `confidenceRegion k X Y Yhat` is contained in the closed ball of radius `R ≥ 0` and
`bigMThreshold X Y Yhat R ≤ M`, the Big-M MILP projection equals `confidenceRegion k X Y Yhat`. -/
theorem confidenceRegion_eq_milpShadowSet_of_le {m d : ℕ} (k : ℕ) (M : ℝ)
    (X : Fin m → EuclideanSpace ℝ (Fin d)) (Y Yhat : Fin m → ℝ) {R : ℝ}
    (hR0 : 0 ≤ R) (hR : ∀ θ ∈ confidenceRegion k X Y Yhat, ‖θ‖ ≤ R)
    (hM : bigMThreshold X Y Yhat R ≤ M) :
    milpShadowSet k M X Y Yhat = confidenceRegion k X Y Yhat := by
  refine subset_antisymm (milpShadowSet_subset_confidenceRegion k M X Y Yhat) fun θ hθ => ?_
  rw [mem_milpShadowSet_iff]
  obtain ⟨a, ha_bin, ha_sum, ha_mem⟩ :=
    (mem_confidenceRegion_iff_exists_binarySlack k X Y Yhat θ).mp hθ
  refine ⟨a, ha_bin, ha_sum, fun i => ?_, fun i => ?_⟩
  · rcases ha_bin i with hi | hi
    · rw [hi, Nat.cast_zero, sub_zero, one_mul]
      exact (inner_bound_of_bigMThreshold hR0 (hR θ hθ) hM i).1
    · rw [hi, Nat.cast_one, sub_self, zero_mul, sub_zero]
      exact ((mem_residualInterval_iff _ _ _).mp (ha_mem i hi)).1
  · rcases ha_bin i with hi | hi
    · rw [hi, Nat.cast_zero, sub_zero, one_mul]
      exact (inner_bound_of_bigMThreshold hR0 (hR θ hθ) hM i).2
    · rw [hi, Nat.cast_one, sub_self, zero_mul, add_zero]
      exact ((mem_residualInterval_iff _ _ _).mp (ha_mem i hi)).2

/-- If `confidenceRegion k X Y Yhat` is bounded, then there exists a threshold `M₀` such that
`milpShadowSet k M X Y Yhat = confidenceRegion k X Y Yhat` for all `M ≥ M₀`. -/
theorem exists_bigMThreshold_of_isBounded {m d : ℕ} (k : ℕ)
    (X : Fin m → EuclideanSpace ℝ (Fin d)) (Y Yhat : Fin m → ℝ)
    (hbdd : Bornology.IsBounded (confidenceRegion k X Y Yhat)) :
    ∃ M₀ : ℝ, ∀ M, M₀ ≤ M → milpShadowSet k M X Y Yhat = confidenceRegion k X Y Yhat := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbdd
  refine ⟨bigMThreshold X Y Yhat (max C 0), fun M hM => ?_⟩
  exact confidenceRegion_eq_milpShadowSet_of_le k M X Y Yhat (le_max_right C 0)
    (fun θ hθ => (hC θ hθ).trans (le_max_left C 0)) hM

/-- If `riiConfidenceRegion α b X Y Yhat` is bounded, then there exists a threshold `M₀` such that
`milpShadowSet (kThreshold m α b) M X Y Yhat = riiConfidenceRegion α b X Y Yhat` for all
`M ≥ M₀`. -/
theorem exists_bigMThreshold_rii_of_isBounded {m d : ℕ} (α b : ℝ)
    (X : Fin m → EuclideanSpace ℝ (Fin d)) (Y Yhat : Fin m → ℝ)
    (hbdd : Bornology.IsBounded (riiConfidenceRegion α b X Y Yhat)) :
    ∃ M₀ : ℝ, ∀ M, M₀ ≤ M →
      milpShadowSet (kThreshold m α b) M X Y Yhat = riiConfidenceRegion α b X Y Yhat := by
  rw [riiConfidenceRegion_def] at hbdd ⊢
  exact exists_bigMThreshold_of_isBounded (kThreshold m α b) X Y Yhat hbdd

/-- Sharpness counterexample for boundedness in Big-M equivalence: for `d = 2`, `m = 2`, `k = 1`,
standard basis predictors `X 0 = e_0`, `X 1 = e_1`, and `Y = Yhat = 0`, the confidence region is
unbounded and `milpShadowSet 1 M X 0 0` is a strict subset of `confidenceRegion 1 X 0 0` (hence
not equal to it) for every `M : ℝ`. -/
theorem milpShadowSet_strict_subset_of_unbounded_example (M : ℝ) :
    let X : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i => EuclideanSpace.single i (1 : ℝ)
    milpShadowSet 1 M X 0 0 ⊂ confidenceRegion 1 X 0 0 := by
  intro X
  refine ssubset_iff_subset_ne.mpr
    ⟨milpShadowSet_subset_confidenceRegion 1 M X 0 0, fun heq => ?_⟩
  let θ : EuclideanSpace ℝ (Fin 2) := (max M 0 + 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hinner0 : ⟪θ, X 0⟫_ℝ = 0 := by
    simp [θ, X, inner_smul_left, EuclideanSpace.inner_single_right]
  have hinner1 : ⟪θ, X 1⟫_ℝ = max M 0 + 1 := by simp [θ, X, inner_smul_left]
  have hmem_cr : θ ∈ confidenceRegion 1 X 0 0 := by
    rw [mem_confidenceRegion_iff, coverageCount_def]
    have h0_mem : (0 : Fin 2) ∈ Finset.univ.filter
        (fun i : Fin 2 => ⟪θ, X i⟫_ℝ ∈ residualInterval (0 : ℝ) 0) := by
      simp [hinner0]
    exact Finset.one_le_card.mpr ⟨0, h0_mem⟩
  have hmem_milp : θ ∈ milpShadowSet 1 M X 0 0 := heq ▸ hmem_cr
  rw [mem_milpShadowSet_iff] at hmem_milp
  obtain ⟨a, ha_bin, ha_sum, _, hmax⟩ := hmem_milp
  have hmax1 := hmax 1
  simp only [Pi.zero_apply, max_self, zero_add] at hmax1
  rw [hinner1] at hmax1
  rcases ha_bin 1 with ha1 | ha1
  · rw [ha1, Nat.cast_zero, sub_zero, one_mul] at hmax1
    linarith [le_max_left M 0]
  · rw [ha1, Nat.cast_one, sub_self, zero_mul] at hmax1
    linarith [le_max_right M 0]

/-- Sharpness counterexample in inequality form: for `d = 2`, `m = 2`, `k = 1`, standard basis
predictors `X 0 = e_0`, `X 1 = e_1`, and `Y = Yhat = 0`, `milpShadowSet 1 M X 0 0` is not equal to
`confidenceRegion 1 X 0 0` for any `M : ℝ`. -/
theorem milpShadowSet_ne_of_unbounded_example (M : ℝ) :
    let X : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i => EuclideanSpace.single i (1 : ℝ)
    milpShadowSet 1 M X 0 0 ≠ confidenceRegion 1 X 0 0 :=
  (milpShadowSet_strict_subset_of_unbounded_example M).ne

/-! ### Boundedness, Unboundedness/Emptiness, Closedness, and Compactness -/

/-- If there exist `k` predictors `S` whose linear span has dimension strictly less than `d` and
whose residual intervals simultaneously contain `⟪θ₀, X i⟫_ℝ` for some `θ₀`, then
`confidenceRegion k X Y Yhat` is unbounded. -/
theorem not_isBounded_confidenceRegion_of_exists_span_lt {m d : ℕ} (k : ℕ)
    (X : Fin m → EuclideanSpace ℝ (Fin d)) (Y Yhat : Fin m → ℝ)
    (S : Finset (Fin m)) (hS_card : S.card = k)
    {θ₀ : EuclideanSpace ℝ (Fin d)}
    (hθ₀ : ∀ i ∈ S, ⟪θ₀, X i⟫_ℝ ∈ residualInterval (Y i) (Yhat i))
    (hfin : Module.finrank ℝ (Submodule.span ℝ (S.image X : Set (EuclideanSpace ℝ (Fin d)))) < d) :
    ¬ Bornology.IsBounded (confidenceRegion k X Y Yhat) := by
  intro hbdd
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    Submodule.span ℝ (S.image X : Set (EuclideanSpace ℝ (Fin d)))
  have hV_lt : Module.finrank ℝ V < d := hfin
  have hsum_dim : Module.finrank ℝ V + Module.finrank ℝ Vᗮ = d := by
    rw [V.finrank_add_finrank_orthogonal, finrank_euclideanSpace_fin]
  have horth_pos : 0 < Module.finrank ℝ Vᗮ := by omega
  have horth_ne : Vᗮ ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at horth_pos
    omega
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
  have hv_inner : ∀ i ∈ S, ⟪v, X i⟫_ℝ = 0 := fun i hi => by
    have hXi : X i ∈ V := Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem X hi))
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal V v).mp hv_mem (X i) hXi
  have hline : ∀ t : ℝ, θ₀ + t • v ∈ confidenceRegion k X Y Yhat := fun t => by
    rw [mem_confidenceRegion_iff, coverageCount_def, ← hS_card]
    refine Finset.card_le_card fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
    rw [inner_add_left, inner_smul_left, hv_inner i hi, mul_zero, add_zero]
    exact hθ₀ i hi
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hbdd
  have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let t : ℝ := (max R 0 + ‖θ₀‖ + 1) / ‖v‖
  have ht_nonneg : 0 ≤ t :=
    div_nonneg (by linarith [le_max_right R 0, norm_nonneg θ₀]) hv_norm_pos.le
  have hnorm_tv : ‖t • v‖ = max R 0 + ‖θ₀‖ + 1 := by
    rw [norm_smul, Real.norm_of_nonneg ht_nonneg]
    exact div_mul_cancel₀ _ hv_norm_pos.ne'
  have hsub : ‖(θ₀ + t • v) - θ₀‖ ≤ ‖θ₀ + t • v‖ + ‖θ₀‖ := norm_sub_le _ _
  rw [add_sub_cancel_left] at hsub
  have hR_tv := hR (θ₀ + t • v) (hline t)
  linarith [le_max_left R 0]

/-- If every `k`-element subset of predictors spans a subspace of dimension strictly less than `d`,
then `confidenceRegion k X Y Yhat` is either empty or unbounded. -/
theorem confidenceRegion_empty_or_not_isBounded_of_span_lt {m d : ℕ} (k : ℕ)
    (X : Fin m → EuclideanSpace ℝ (Fin d)) (Y Yhat : Fin m → ℝ)
    (hspan : ∀ S : Finset (Fin m), S.card = k →
      Module.finrank ℝ (Submodule.span ℝ (S.image X : Set (EuclideanSpace ℝ (Fin d)))) < d) :
    confidenceRegion k X Y Yhat = ∅ ∨ ¬ Bornology.IsBounded (confidenceRegion k X Y Yhat) := by
  rcases Set.eq_empty_or_nonempty (confidenceRegion k X Y Yhat) with hempty | ⟨θ₀, hθ₀⟩
  · exact Or.inl hempty
  · refine Or.inr ?_
    rw [mem_confidenceRegion_iff, coverageCount_def] at hθ₀
    obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hθ₀
    exact not_isBounded_confidenceRegion_of_exists_span_lt k X Y Yhat S hS_card
      (fun i hi => (Finset.mem_filter.mp (hS_sub hi)).2) (hspan S hS_card)

/-- If `k < d`, then `confidenceRegion k X Y Yhat` is either empty or unbounded. -/
theorem confidenceRegion_empty_or_not_isBounded_of_lt_dim {m d : ℕ} {k : ℕ} (hkd : k < d)
    (X : Fin m → EuclideanSpace ℝ (Fin d)) (Y Yhat : Fin m → ℝ) :
    confidenceRegion k X Y Yhat = ∅ ∨ ¬ Bornology.IsBounded (confidenceRegion k X Y Yhat) := by
  refine confidenceRegion_empty_or_not_isBounded_of_span_lt k X Y Yhat fun S hS_card => ?_
  have hle1 : Module.finrank ℝ (Submodule.span ℝ (S.image X : Set (EuclideanSpace ℝ (Fin d)))) ≤
      (S.image X).card := by
    simpa using finrank_span_le_card (R := ℝ) (S.image X : Set (EuclideanSpace ℝ (Fin d)))
  exact hle1.trans_lt ((Finset.card_image_le.trans_eq hS_card).trans_lt hkd)

/-- If `kThreshold m α b < d`, then `riiConfidenceRegion α b X Y Yhat` is either empty or
unbounded. -/
theorem riiConfidenceRegion_empty_or_not_isBounded_of_lt_dim {m d : ℕ} {α b : ℝ}
    (hkd : kThreshold m α b < d) (X : Fin m → EuclideanSpace ℝ (Fin d)) (Y Yhat : Fin m → ℝ) :
    riiConfidenceRegion α b X Y Yhat = ∅ ∨
      ¬ Bornology.IsBounded (riiConfidenceRegion α b X Y Yhat) := by
  rw [riiConfidenceRegion_def]
  exact confidenceRegion_empty_or_not_isBounded_of_lt_dim hkd X Y Yhat

private lemma confidenceRegion_eq_biUnion_powersetCard {m d : ℕ} (k : ℕ)
    (X : Fin m → EuclideanSpace ℝ (Fin d)) (Y Yhat : Fin m → ℝ) :
    confidenceRegion k X Y Yhat =
      ⋃ S ∈ Finset.powersetCard k Finset.univ,
        {θ : EuclideanSpace ℝ (Fin d) | ∀ i ∈ S, ⟪θ, X i⟫_ℝ ∈ residualInterval (Y i) (Yhat i)} := by
  ext θ
  simp only [mem_confidenceRegion_iff, coverageCount_def, Set.mem_iUnion,
    Finset.mem_powersetCard, Finset.subset_univ, true_and, Set.mem_ofPred_eq, exists_prop]
  constructor
  · intro hk
    obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hk
    exact ⟨S, hS_card, fun i hi => (Finset.mem_filter.mp (hS_sub hi)).2⟩
  · rintro ⟨S, hS_card, hS_mem⟩
    rw [← hS_card]
    exact Finset.card_le_card fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i, hS_mem i hi⟩

private lemma isClosed_slice {m d : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin d))
    (Y Yhat : Fin m → ℝ) (S : Finset (Fin m)) :
    IsClosed {θ : EuclideanSpace ℝ (Fin d) |
      ∀ i ∈ S, ⟪θ, X i⟫_ℝ ∈ residualInterval (Y i) (Yhat i)} := by
  induction S using Finset.induction_on with
  | empty => simp [isClosed_univ]
  | @insert a S ha ih =>
    have heq : {θ : EuclideanSpace ℝ (Fin d) |
        ∀ i ∈ insert a S, ⟪θ, X i⟫_ℝ ∈ residualInterval (Y i) (Yhat i)} =
        ((fun θ : EuclideanSpace ℝ (Fin d) => ⟪θ, X a⟫_ℝ) ⁻¹'
          residualInterval (Y a) (Yhat a)) ∩
        {θ : EuclideanSpace ℝ (Fin d) |
          ∀ i ∈ S, ⟪θ, X i⟫_ℝ ∈ residualInterval (Y i) (Yhat i)} := by
      ext θ; simp [Finset.mem_insert]
    rw [heq]
    refine IsClosed.inter ?_ ih
    have hIcc : IsClosed (residualInterval (Y a) (Yhat a)) := by
      rw [residualInterval_def]; exact isClosed_Icc
    exact hIcc.preimage (Continuous.inner continuous_id continuous_const)

/-- `confidenceRegion k X Y Yhat` is closed in `EuclideanSpace ℝ (Fin d)` for all
`k, X, Y, Yhat`. -/
theorem isClosed_confidenceRegion {m d : ℕ} (k : ℕ)
    (X : Fin m → EuclideanSpace ℝ (Fin d)) (Y Yhat : Fin m → ℝ) :
    IsClosed (confidenceRegion k X Y Yhat) := by
  rw [confidenceRegion_eq_biUnion_powersetCard]
  exact (Finset.powersetCard k Finset.univ).finite_toSet.isClosed_biUnion fun S _ =>
    isClosed_slice X Y Yhat S

/-- `riiConfidenceRegion α b X Y Yhat` is closed in `EuclideanSpace ℝ (Fin d)`. -/
theorem isClosed_riiConfidenceRegion {m d : ℕ} (α b : ℝ)
    (X : Fin m → EuclideanSpace ℝ (Fin d)) (Y Yhat : Fin m → ℝ) :
    IsClosed (riiConfidenceRegion α b X Y Yhat) := by
  rw [riiConfidenceRegion_def]
  exact isClosed_confidenceRegion (kThreshold m α b) X Y Yhat

private lemma isBounded_slice_of_span_eq_top {m d : ℕ}
    (X : Fin m → EuclideanSpace ℝ (Fin d)) (Y Yhat : Fin m → ℝ) (S : Finset (Fin m))
    (hS : Submodule.span ℝ (S.image X : Set (EuclideanSpace ℝ (Fin d))) = ⊤) :
    Bornology.IsBounded {θ : EuclideanSpace ℝ (Fin d) |
      ∀ i ∈ S, ⟪θ, X i⟫_ℝ ∈ residualInterval (Y i) (Yhat i)} := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] (S → ℝ) :=
    ContinuousLinearMap.pi fun i : S => innerSL ℝ (X i.1)
  have hL_inj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro θ hθ
    have h_orth : ∀ y ∈ Submodule.span ℝ (S.image X : Set (EuclideanSpace ℝ (Fin d))),
        ⟪y, θ⟫_ℝ = 0 := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem z hz =>
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hz) with ⟨i, hi, rfl⟩
        have hi_eval := congrFun hθ ⟨i, hi⟩
        simpa [L] using hi_eval
      | zero => exact inner_zero_left θ
      | add y₁ y₂ _ _ h1 h2 => rw [inner_add_left, h1, h2, add_zero]
      | smul c y _ h => rw [inner_smul_left, h, mul_zero]
    have hθ_top : θ ∈ Submodule.span ℝ (S.image X : Set (EuclideanSpace ℝ (Fin d))) := by
      rw [hS]; exact Submodule.mem_top
    exact inner_self_eq_zero.mp (h_orth θ hθ_top)
  obtain ⟨K, -, hK⟩ := L.toLinearMap.injective_iff_antilipschitz.mp hL_inj
  let B : ℝ := ∑ i : S, (|Y i.1| + |Yhat i.1|)
  have hB_nonneg : 0 ≤ B :=
    Finset.sum_nonneg fun i _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hsub : {θ : EuclideanSpace ℝ (Fin d) |
      ∀ i ∈ S, ⟪θ, X i⟫_ℝ ∈ residualInterval (Y i) (Yhat i)} ⊆
      L ⁻¹' Metric.closedBall 0 B := by
    intro θ hθ
    rw [Set.mem_preimage, mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hB_nonneg]
    intro i
    have hi_mem := (mem_residualInterval_iff _ _ _).mp (hθ i.1 i.2)
    have habs : |⟪θ, X i.1⟫_ℝ| ≤ |Y i.1| + |Yhat i.1| := by
      refine abs_le.mpr ⟨?_, ?_⟩
      · have h1 : -(|Y i.1| + |Yhat i.1|) ≤ Y i.1 := by
          linarith [neg_abs_le (Y i.1), abs_nonneg (Yhat i.1)]
        have h2 : -(|Y i.1| + |Yhat i.1|) ≤ Yhat i.1 := by
          linarith [neg_abs_le (Yhat i.1), abs_nonneg (Y i.1)]
        exact (le_min h1 h2).trans hi_mem.1
      · have h1 : Y i.1 ≤ |Y i.1| + |Yhat i.1| :=
          (le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))
        have h2 : Yhat i.1 ≤ |Y i.1| + |Yhat i.1| :=
          (le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))
        exact hi_mem.2.trans (max_le h1 h2)
    have hterm : |Y i.1| + |Yhat i.1| ≤ B :=
      Finset.single_le_sum (fun j _ => add_nonneg (abs_nonneg (Y j.1)) (abs_nonneg (Yhat j.1)))
        (Finset.mem_univ i)
    have hnorm_i : ‖L θ i‖ = |⟪θ, X i.1⟫_ℝ| := by
      simp [L, Real.norm_eq_abs, real_inner_comm]
    rw [hnorm_i]
    exact habs.trans hterm
  exact (hK.isBounded_preimage Metric.isBounded_closedBall).subset hsub

/-- If every `k`-element subset of predictors spans `EuclideanSpace ℝ (Fin d)`, then
`confidenceRegion k X Y Yhat` is bounded. -/
theorem isBounded_confidenceRegion_of_forall_span_eq_top {m d : ℕ} (k : ℕ)
    (X : Fin m → EuclideanSpace ℝ (Fin d)) (Y Yhat : Fin m → ℝ)
    (hspan : ∀ S : Finset (Fin m), S.card = k →
      Submodule.span ℝ (S.image X : Set (EuclideanSpace ℝ (Fin d))) = ⊤) :
    Bornology.IsBounded (confidenceRegion k X Y Yhat) := by
  rw [confidenceRegion_eq_biUnion_powersetCard]
  refine (Bornology.isBounded_biUnion_finset (Finset.powersetCard k Finset.univ)).mpr fun S hS => ?_
  exact isBounded_slice_of_span_eq_top X Y Yhat S (hspan S (Finset.mem_powersetCard.mp hS).2)

/-- If every `kThreshold m α b`-element subset of predictors spans `EuclideanSpace ℝ (Fin d)`, then
`riiConfidenceRegion α b X Y Yhat` is bounded. -/
theorem isBounded_riiConfidenceRegion_of_forall_span_eq_top {m d : ℕ} (α b : ℝ)
    (X : Fin m → EuclideanSpace ℝ (Fin d)) (Y Yhat : Fin m → ℝ)
    (hspan : ∀ S : Finset (Fin m), S.card = kThreshold m α b →
      Submodule.span ℝ (S.image X : Set (EuclideanSpace ℝ (Fin d))) = ⊤) :
    Bornology.IsBounded (riiConfidenceRegion α b X Y Yhat) := by
  rw [riiConfidenceRegion_def]
  exact isBounded_confidenceRegion_of_forall_span_eq_top (kThreshold m α b) X Y Yhat hspan

/-- If every `k`-element subset of predictors spans `EuclideanSpace ℝ (Fin d)`, then
`confidenceRegion k X Y Yhat` is compact. -/
theorem isCompact_confidenceRegion_of_forall_span_eq_top {m d : ℕ} (k : ℕ)
    (X : Fin m → EuclideanSpace ℝ (Fin d)) (Y Yhat : Fin m → ℝ)
    (hspan : ∀ S : Finset (Fin m), S.card = k →
      Submodule.span ℝ (S.image X : Set (EuclideanSpace ℝ (Fin d))) = ⊤) :
    IsCompact (confidenceRegion k X Y Yhat) :=
  Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨isClosed_confidenceRegion k X Y Yhat,
      isBounded_confidenceRegion_of_forall_span_eq_top k X Y Yhat hspan⟩

/-- If every `kThreshold m α b`-element subset of predictors spans `EuclideanSpace ℝ (Fin d)`, then
`riiConfidenceRegion α b X Y Yhat` is compact. -/
theorem isCompact_riiConfidenceRegion_of_forall_span_eq_top {m d : ℕ} (α b : ℝ)
    (X : Fin m → EuclideanSpace ℝ (Fin d)) (Y Yhat : Fin m → ℝ)
    (hspan : ∀ S : Finset (Fin m), S.card = kThreshold m α b →
      Submodule.span ℝ (S.image X : Set (EuclideanSpace ℝ (Fin d))) = ⊤) :
    IsCompact (riiConfidenceRegion α b X Y Yhat) := by
  rw [riiConfidenceRegion_def]
  exact isCompact_confidenceRegion_of_forall_span_eq_top (kThreshold m α b) X Y Yhat hspan

/-- If every `k`-element subset of predictors spans `EuclideanSpace ℝ (Fin d)`, then there exists a
threshold `M₀` such that `milpShadowSet k M X Y Yhat = confidenceRegion k X Y Yhat` for all
`M ≥ M₀`. -/
theorem exists_bigMThreshold_of_forall_span_eq_top {m d : ℕ} (k : ℕ)
    (X : Fin m → EuclideanSpace ℝ (Fin d)) (Y Yhat : Fin m → ℝ)
    (hspan : ∀ S : Finset (Fin m), S.card = k →
      Submodule.span ℝ (S.image X : Set (EuclideanSpace ℝ (Fin d))) = ⊤) :
    ∃ M₀ : ℝ, ∀ M, M₀ ≤ M → milpShadowSet k M X Y Yhat = confidenceRegion k X Y Yhat :=
  exists_bigMThreshold_of_isBounded k X Y Yhat
    (isBounded_confidenceRegion_of_forall_span_eq_top k X Y Yhat hspan)

/-! ### Non-Vacuity Benchmark on General-Position Two-Dimensional Predictors -/

/-- Concrete intended-domain non-vacuity benchmark: for `d = 2`, `m = 3`, `k = 2`, general-position
predictors `X 0 = e_0`, `X 1 = e_1`, `X 2 = e_0 + e_1`, and symmetric residual bounds
`Y = ![1, -1, 2]`, `Yhat = ![-1, 1, -2]`, every `2`-element subset of predictors spans
`EuclideanSpace ℝ (Fin 2)`, so the confidence region is nonempty, compact, and coincides with
`milpShadowSet 2 M X Y Yhat` for all sufficiently large `M`. -/
theorem generalPosition_2d_compact_milp_benchmark :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
    let X : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e₀, e₁, e₀ + e₁]
    let Y : Fin 3 → ℝ := ![1, -1, 2]
    let Yhat : Fin 3 → ℝ := ![-1, 1, -2]
    (confidenceRegion 2 X Y Yhat).Nonempty ∧
      IsCompact (confidenceRegion 2 X Y Yhat) ∧
      ∃ M₀ : ℝ, ∀ M, M₀ ≤ M → milpShadowSet 2 M X Y Yhat = confidenceRegion 2 X Y Yhat := by
  intro e₀ e₁ X Y Yhat
  have hspan : ∀ S : Finset (Fin 3), S.card = 2 →
      Submodule.span ℝ (S.image X : Set (EuclideanSpace ℝ (Fin 2))) = ⊤ := by
    intro S hS
    let V := Submodule.span ℝ (S.image X : Set (EuclideanSpace ℝ (Fin 2)))
    have hmemV : ∀ i ∈ S, X i ∈ V := fun i hi =>
      Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem X hi))
    have hbasis : e₀ ∈ V ∧ e₁ ∈ V := by
      by_cases h0 : (0 : Fin 3) ∈ S <;> by_cases h1 : (1 : Fin 3) ∈ S <;>
        by_cases h2 : (2 : Fin 3) ∈ S
      · exact ⟨hmemV 0 h0, hmemV 1 h1⟩
      · exact ⟨hmemV 0 h0, hmemV 1 h1⟩
      · have he0 : e₀ ∈ V := hmemV 0 h0
        have he01 : e₀ + e₁ ∈ V := hmemV 2 h2
        have he1 : e₁ ∈ V := by
          simpa [add_sub_cancel_left] using V.sub_mem he01 he0
        exact ⟨he0, he1⟩
      · have hsub : S ⊆ ({0} : Finset (Fin 3)) := fun i hi => by
          fin_cases i
          · exact Finset.mem_singleton_self 0
          · exact absurd hi h1
          · exact absurd hi h2
        have hcard_le := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton 0)
        omega
      · have he1 : e₁ ∈ V := hmemV 1 h1
        have he01 : e₀ + e₁ ∈ V := hmemV 2 h2
        have he0 : e₀ ∈ V := by
          simpa [add_sub_cancel_right] using V.sub_mem he01 he1
        exact ⟨he0, he1⟩
      · have hsub : S ⊆ ({1} : Finset (Fin 3)) := fun i hi => by
          fin_cases i
          · exact absurd hi h0
          · exact Finset.mem_singleton_self 1
          · exact absurd hi h2
        have hcard_le := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton 1)
        omega
      · have hsub : S ⊆ ({2} : Finset (Fin 3)) := fun i hi => by
          fin_cases i
          · exact absurd hi h0
          · exact absurd hi h1
          · exact Finset.mem_singleton_self 2
        have hcard_le := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton 2)
        omega
      · have hsub : S ⊆ (∅ : Finset (Fin 3)) := fun i hi => by
          fin_cases i
          · exact absurd hi h0
          · exact absurd hi h1
          · exact absurd hi h2
        have hcard_le := (Finset.card_le_card hsub).trans_eq Finset.card_empty
        omega
    rw [Submodule.eq_top_iff']
    intro θ
    have hdecomp : θ = θ 0 • e₀ + θ 1 • e₁ := by
      ext i
      fin_cases i <;> simp [e₀, e₁]
    rw [hdecomp]
    exact V.add_mem (V.smul_mem (θ 0) hbasis.1) (V.smul_mem (θ 1) hbasis.2)
  have hnonempty : (confidenceRegion 2 X Y Yhat).Nonempty := by
    refine ⟨0, ?_⟩
    rw [mem_confidenceRegion_iff, coverageCount_def]
    have hall : Finset.univ.filter
        (fun i : Fin 3 => ⟪(0 : EuclideanSpace ℝ (Fin 2)), X i⟫_ℝ ∈
          residualInterval (Y i) (Yhat i)) = Finset.univ := by
      rw [Finset.filter_eq_self]
      intro i _
      fin_cases i <;> simp [Y, Yhat, mem_residualInterval_iff]
    rw [hall, Finset.card_univ, Fintype.card_fin]
    decide
  exact ⟨hnonempty,
    isCompact_confidenceRegion_of_forall_span_eq_top 2 X Y Yhat hspan,
    exists_bigMThreshold_of_forall_span_eq_top 2 X Y Yhat hspan⟩

end Papers.arxiv_2401_15254
