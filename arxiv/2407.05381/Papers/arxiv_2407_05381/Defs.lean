module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiyi Huang, Zhihao Gavin Tang, David Wajc,
   "Online Matching: A Brief Survey", arXiv:2407.05381, https://arxiv.org/abs/2407.05381.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.MaxFlow.BipartiteMatching
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Finite.Range
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Online Vertex-Weighted Bipartite Matching: LP Relaxation, Online Algorithms, and Potential

Core definitions and foundational lemmas for Appendix A ("ADDENDUM: A Teachable Moment",
`main.tex:519-626`) of Zhiyi Huang, Zhihao Gavin Tang, and David Wajc,
*Online Matching: A Brief Survey* (`arXiv:2407.05381`).

## Main definitions

* `Papers.arxiv_2407_05381.BipartiteInstance`: a vertex-weighted bipartite matching instance with
  offline vertices `I`, vertex weights `w : I → ℝ`, and online arrivals `Fin T` with neighborhoods
  `neighbors : Fin T → Finset I`.
* `Papers.arxiv_2407_05381.BipartiteInstance.IsIntegralMatching`: integral bipartite matching,
  directly reusing `Cslib.Algorithms.Lean.MaxFlow.IsMatching`.
* `Papers.arxiv_2407_05381.BipartiteInstance.IsPrimalFeasible`, `primalObj`, `optFractional`,
  `IsDualFeasible`, `dualObj`: primal LP `(P)` and dual LP `(D)` (`main.tex:530-535`).
* `Papers.arxiv_2407_05381.OnlineAlgorithm`: causal history-dependent fractional online bipartite
  matching algorithm.
* `Papers.arxiv_2407_05381.balancePotential`: the exponential price function
  `g(x) = (e^x - 1) / (e - 1)` (`main.tex:540`).

## Main results

* `Papers.arxiv_2407_05381.BipartiteInstance.primalObj_le_dualObj`,
  `optFractional_le_dualObj`, `optMatching_le_optFractional`, `optMatching_le_dualObj`:
  weak LP duality and fractional relaxation dominance (`main.tex:567`).
* `Papers.arxiv_2407_05381.balancePotential_sub_le` and
  `hasDerivAt_balancePotential`: analytic properties of `g(x) = (e^x - 1) / (e - 1)`.
-/

public section

namespace Papers.arxiv_2407_05381

open Finset

/-! ### Vertex-weighted bipartite instances and integral matchings -/

/-- A vertex-weighted online bipartite matching instance (`main.tex:523-524`): finite offline
vertices `I` with weights `weight : I → ℝ` and `T` sequentially arriving online vertices, where
online vertex `t : Fin T` reveals its neighborhood `neighbors t : Finset I`. -/
@[ext]
structure BipartiteInstance (I : Type*) (T : ℕ) where
  /-- Offline vertex weights `w_i`. -/
  weight : I → ℝ
  /-- Neighborhood `N(t) ⊆ I` of online vertex `t`. -/
  neighbors : Fin T → Finset I

namespace BipartiteInstance

/-- An unweighted online bipartite matching instance (`w_i = 1` for all offline vertices `i`). -/
@[expose] def unweighted {I : Type*} {T : ℕ} (neighbors : Fin T → Finset I) :
    BipartiteInstance I T where
  weight := fun _ ↦ 1
  neighbors := neighbors

@[simp]
theorem unweighted_weight {I : Type*} {T : ℕ} (neighbors : Fin T → Finset I) (i : I) :
    (unweighted neighbors).weight i = 1 := rfl

@[simp]
theorem unweighted_neighbors {I : Type*} {T : ℕ} (neighbors : Fin T → Finset I) (t : Fin T) :
    (unweighted neighbors).neighbors t = neighbors t := rfl

/-- Boolean edge indicator `I × Fin T → Bool` associated to a `BipartiteInstance`, bridging to
`Cslib.Algorithms.Lean.MaxFlow.IsMatching`. -/
@[expose] def adjBool {I : Type*} [DecidableEq I] {T : ℕ} (G : BipartiteInstance I T) :
    I × Fin T → Bool :=
  fun p ↦ decide (p.1 ∈ G.neighbors p.2)

@[simp]
theorem adjBool_eq_true {I : Type*} [DecidableEq I] {T : ℕ} (G : BipartiteInstance I T)
    (i : I) (t : Fin T) : G.adjBool (i, t) = true ↔ i ∈ G.neighbors t := by
  simp [adjBool]

/-- An integral matching `M ⊆ E` in `G`, reusing `Cslib.Algorithms.Lean.MaxFlow.IsMatching`. -/
def IsIntegralMatching {I : Type*} [DecidableEq I] {T : ℕ} (G : BipartiteInstance I T)
    (M : Finset (I × Fin T)) : Prop :=
  Cslib.Algorithms.Lean.MaxFlow.IsMatching G.adjBool M

theorem IsIntegralMatching.toMaxFlow {I : Type*} [DecidableEq I] {T : ℕ}
    {G : BipartiteInstance I T} {M : Finset (I × Fin T)} (hM : G.IsIntegralMatching M) :
    Cslib.Algorithms.Lean.MaxFlow.IsMatching G.adjBool M :=
  hM

theorem isIntegralMatching_iff {I : Type*} [DecidableEq I] {T : ℕ} (G : BipartiteInstance I T)
    (M : Finset (I × Fin T)) :
    G.IsIntegralMatching M ↔
      (∀ e ∈ M, e.1 ∈ G.neighbors e.2) ∧
      (∀ i t₁ t₂, (i, t₁) ∈ M → (i, t₂) ∈ M → t₁ = t₂) ∧
      (∀ i₁ i₂ t, (i₁, t) ∈ M → (i₂, t) ∈ M → i₁ = i₂) := by
  simp only [IsIntegralMatching, Cslib.Algorithms.Lean.MaxFlow.IsMatching, adjBool,
    decide_eq_true_eq]

theorem isIntegralMatching_empty {I : Type*} [DecidableEq I] {T : ℕ} (G : BipartiteInstance I T) :
    G.IsIntegralMatching ∅ := by
  rw [isIntegralMatching_iff]
  simp

/-- The vertex-weighted value `∑_{(i, t) ∈ M} w_i` of an integral matching `M`. -/
def matchingWeight {I : Type*} {T : ℕ} (G : BipartiteInstance I T)
    (M : Finset (I × Fin T)) : ℝ :=
  ∑ e ∈ M, G.weight e.1

theorem matchingWeight_eq_sum {I : Type*} {T : ℕ} (G : BipartiteInstance I T)
    (M : Finset (I × Fin T)) : G.matchingWeight M = ∑ e ∈ M, G.weight e.1 := by
  rfl

@[simp]
theorem matchingWeight_empty {I : Type*} {T : ℕ} (G : BipartiteInstance I T) :
    G.matchingWeight ∅ = 0 := by
  simp [matchingWeight]

theorem matchingWeight_unweighted {I : Type*} {T : ℕ} (neighbors : Fin T → Finset I)
    (M : Finset (I × Fin T)) :
    (unweighted neighbors).matchingWeight M = (M.card : ℝ) := by
  simp [matchingWeight]

/-- Indicator matrix `x_{i, t} ∈ {0, 1}` of an integral matching `M`. -/
def matchingIndicator {I : Type*} [DecidableEq I] {T : ℕ} (M : Finset (I × Fin T)) :
    I → Fin T → ℝ :=
  fun i t ↦ if (i, t) ∈ M then 1 else 0

/-- Maximum weight `OPT` of an integral vertex-weighted matching in `G` (`main.tex:559`). -/
noncomputable def optMatching {I : Type*} [DecidableEq I] {T : ℕ} (G : BipartiteInstance I T) :
    ℝ :=
  sSup { v : ℝ | ∃ M : Finset (I × Fin T), G.IsIntegralMatching M ∧ G.matchingWeight M = v }

private theorem integralMatchingWeights_nonempty {I : Type*} [DecidableEq I] {T : ℕ}
    (G : BipartiteInstance I T) :
    { v : ℝ | ∃ M : Finset (I × Fin T), G.IsIntegralMatching M ∧
      G.matchingWeight M = v }.Nonempty :=
  ⟨0, ∅, G.isIntegralMatching_empty, G.matchingWeight_empty⟩

private theorem integralMatchingWeights_finite {I : Type*} [Finite I] [DecidableEq I] {T : ℕ}
    (G : BipartiteInstance I T) :
    { v : ℝ | ∃ M : Finset (I × Fin T), G.IsIntegralMatching M ∧
      G.matchingWeight M = v }.Finite := by
  let _ : Fintype I := Fintype.ofFinite I
  refine (Set.finite_range G.matchingWeight).subset ?_
  rintro v ⟨M, _, rfl⟩
  exact ⟨M, rfl⟩

theorem matchingWeight_le_optMatching {I : Type*} [Finite I] [DecidableEq I] {T : ℕ}
    (G : BipartiteInstance I T) {M : Finset (I × Fin T)} (hM : G.IsIntegralMatching M) :
    G.matchingWeight M ≤ G.optMatching :=
  le_csSup G.integralMatchingWeights_finite.bddAbove ⟨M, hM, rfl⟩

theorem optMatching_le_of_forall {I : Type*} [DecidableEq I] {T : ℕ}
    (G : BipartiteInstance I T) {c : ℝ}
    (hc : ∀ M : Finset (I × Fin T), G.IsIntegralMatching M → G.matchingWeight M ≤ c) :
    G.optMatching ≤ c := by
  refine csSup_le G.integralMatchingWeights_nonempty ?_
  rintro v ⟨M, hM, rfl⟩
  exact hc M hM

theorem exists_isIntegralMatching_weight_eq_optMatching {I : Type*} [Finite I] [DecidableEq I]
    {T : ℕ} (G : BipartiteInstance I T) :
    ∃ M : Finset (I × Fin T), G.IsIntegralMatching M ∧ G.matchingWeight M = G.optMatching := by
  have hmem := G.integralMatchingWeights_nonempty.csSup_mem G.integralMatchingWeights_finite
  simpa only [optMatching, Set.mem_ofPred_eq] using hmem

/-! ### Primal LP relaxation `(P)` and dual LP `(D)` (`main.tex:530-535`) -/

section LP

variable {I : Type*} [Fintype I] {T : ℕ}

/-- Primal feasibility of a fractional matching `x : I → Fin T → ℝ` for LP `(P)`
(`main.tex:531-534`): nonnegativity, zero outside `E`, offline degree `≤ 1`, online degree `≤ 1`. -/
structure IsPrimalFeasible (G : BipartiteInstance I T) (x : I → Fin T → ℝ) : Prop where
  /-- Nonnegativity `x_{i, t} ≥ 0`. -/
  nonneg : ∀ i t, 0 ≤ x i t
  /-- Support on edges: `x_{i, t} = 0` whenever `(i, t) ∉ E`. -/
  support : ∀ i t, i ∉ G.neighbors t → x i t = 0
  /-- Offline capacity: `∑_t x_{i, t} ≤ 1` for every offline vertex `i`. -/
  offline_le : ∀ i, ∑ t : Fin T, x i t ≤ 1
  /-- Online capacity: `∑_i x_{i, t} ≤ 1` for every online vertex `t`. -/
  online_le : ∀ t, ∑ i : I, x i t ≤ 1

/-- The zero fractional allocation is always primal feasible. -/
theorem isPrimalFeasible_zero (G : BipartiteInstance I T) :
    G.IsPrimalFeasible (fun _ _ ↦ 0) where
  nonneg _ _ := le_rfl
  support _ _ _ := rfl
  offline_le _ := by simp
  online_le _ := by simp

/-- Primal LP objective `∑_{(i, t) ∈ E} w_i · x_{i, t}` (`main.tex:531`). -/
def primalObj (G : BipartiteInstance I T) (x : I → Fin T → ℝ) : ℝ :=
  ∑ t : Fin T, ∑ i : I, G.weight i * x i t

theorem primalObj_zero (G : BipartiteInstance I T) :
    G.primalObj (fun _ _ ↦ 0) = 0 := by
  simp [primalObj]

theorem primalObj_eq_sum_offline (G : BipartiteInstance I T) (x : I → Fin T → ℝ) :
    G.primalObj x = ∑ i : I, ∑ t : Fin T, G.weight i * x i t := by
  unfold primalObj
  exact Finset.sum_comm

theorem primalObj_eq_sum_neighbors (G : BipartiteInstance I T) {x : I → Fin T → ℝ}
    (hx : G.IsPrimalFeasible x) :
    G.primalObj x = ∑ t : Fin T, ∑ i ∈ G.neighbors t, G.weight i * x i t := by
  unfold primalObj
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
  rw [hx.support i t hi, mul_zero]

theorem primalObj_unweighted (neighbors : Fin T → Finset I) (x : I → Fin T → ℝ) :
    (unweighted neighbors).primalObj x = ∑ t : Fin T, ∑ i : I, x i t := by
  simp [primalObj]

/-- Optimal fractional LP value `OPT_LP` of primal program `(P)` (`main.tex:531-534`). -/
noncomputable def optFractional (G : BipartiteInstance I T) : ℝ :=
  sSup { v : ℝ | ∃ x : I → Fin T → ℝ, G.IsPrimalFeasible x ∧ G.primalObj x = v }

/-- Dual feasibility of `(y, z)` for LP `(D)` (`main.tex:531-533`): `y_i ≥ 0`, `z_t ≥ 0`, and
`y_i + z_t ≥ w_i` for every edge `(i, t) ∈ E`. -/
structure IsDualFeasible (G : BipartiteInstance I T) (y : I → ℝ) (z : Fin T → ℝ) : Prop where
  /-- Nonnegativity of offline dual variables `y_i ≥ 0`. -/
  y_nonneg : ∀ i, 0 ≤ y i
  /-- Nonnegativity of online dual variables `z_t ≥ 0`. -/
  z_nonneg : ∀ t, 0 ≤ z t
  /-- Edge covering constraints `y_i + z_t ≥ w_i` for `(i, t) ∈ E`. -/
  edge_cover : ∀ i t, i ∈ G.neighbors t → G.weight i ≤ y i + z t

/-- Dual LP objective `∑_i y_i + ∑_t z_t` (`main.tex:531`). -/
def dualObj (y : I → ℝ) (z : Fin T → ℝ) : ℝ :=
  (∑ i : I, y i) + ∑ t : Fin T, z t

theorem dualObj_eq (y : I → ℝ) (z : Fin T → ℝ) :
    dualObj y z = (∑ i : I, y i) + ∑ t : Fin T, z t := by
  rfl

/-- **Weak LP duality** for `(P)` and `(D)` (`main.tex:567`): every primal-feasible fractional
matching has value at most the cost of any dual-feasible `(y, z)`. -/
theorem primalObj_le_dualObj (G : BipartiteInstance I T) {x : I → Fin T → ℝ}
    {y : I → ℝ} {z : Fin T → ℝ}
    (hx : G.IsPrimalFeasible x) (hd : G.IsDualFeasible y z) :
    G.primalObj x ≤ dualObj y z := by
  have h1 : G.primalObj x ≤ ∑ t : Fin T, ∑ i : I, (y i + z t) * x i t := by
    unfold primalObj
    refine Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hmem : i ∈ G.neighbors t
    · exact mul_le_mul_of_nonneg_right (hd.edge_cover i t hmem) (hx.nonneg i t)
    · rw [hx.support i t hmem, mul_zero, mul_zero]
  have h2 : ∑ t : Fin T, ∑ i : I, (y i + z t) * x i t =
      (∑ i : I, y i * ∑ t : Fin T, x i t) + ∑ t : Fin T, z t * ∑ i : I, x i t := by
    simp_rw [add_mul, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
    · refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Finset.mul_sum]
  have h3 : (∑ i : I, y i * ∑ t : Fin T, x i t) + ∑ t : Fin T, z t * ∑ i : I, x i t ≤
      dualObj y z := by
    unfold dualObj
    refine add_le_add ?_ ?_
    · refine Finset.sum_le_sum fun i _ ↦ ?_
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hx.offline_le i) (hd.y_nonneg i)
    · refine Finset.sum_le_sum fun t _ ↦ ?_
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hx.online_le t) (hd.z_nonneg t)
  linarith

private theorem primalValues_nonempty (G : BipartiteInstance I T) :
    { v : ℝ | ∃ x : I → Fin T → ℝ, G.IsPrimalFeasible x ∧ G.primalObj x = v }.Nonempty :=
  ⟨0, fun _ _ ↦ 0, G.isPrimalFeasible_zero, G.primalObj_zero⟩

private theorem primalValues_bddAbove (G : BipartiteInstance I T) :
    BddAbove { v : ℝ | ∃ x : I → Fin T → ℝ, G.IsPrimalFeasible x ∧ G.primalObj x = v } := by
  refine ⟨∑ i : I, max (G.weight i) 0, ?_⟩
  rintro v ⟨x, hx, rfl⟩
  rw [G.primalObj_eq_sum_offline]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  calc ∑ t : Fin T, G.weight i * x i t
      = G.weight i * ∑ t : Fin T, x i t := (Finset.mul_sum _ _ _).symm
    _ ≤ max (G.weight i) 0 * ∑ t : Fin T, x i t := by
        refine mul_le_mul_of_nonneg_right (le_max_left _ _) ?_
        exact Finset.sum_nonneg fun t _ ↦ hx.nonneg i t
    _ ≤ max (G.weight i) 0 * 1 :=
        mul_le_mul_of_nonneg_left (hx.offline_le i) (le_max_right _ _)
    _ = max (G.weight i) 0 := mul_one _

theorem primalObj_le_optFractional (G : BipartiteInstance I T) {x : I → Fin T → ℝ}
    (hx : G.IsPrimalFeasible x) : G.primalObj x ≤ G.optFractional :=
  le_csSup G.primalValues_bddAbove ⟨x, hx, rfl⟩

theorem optFractional_le_dualObj (G : BipartiteInstance I T) {y : I → ℝ} {z : Fin T → ℝ}
    (hd : G.IsDualFeasible y z) : G.optFractional ≤ dualObj y z := by
  refine csSup_le G.primalValues_nonempty ?_
  rintro v ⟨x, hx, rfl⟩
  exact G.primalObj_le_dualObj hx hd

/-- Every integral matching induces a primal-feasible fractional matching. -/
theorem isPrimalFeasible_matchingIndicator [DecidableEq I] (G : BipartiteInstance I T)
    {M : Finset (I × Fin T)} (hM : G.IsIntegralMatching M) :
    G.IsPrimalFeasible (matchingIndicator M) := by
  rw [isIntegralMatching_iff] at hM
  rcases hM with ⟨hEdge, hLeft, hRight⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i t
    unfold matchingIndicator
    split_ifs <;> norm_num
  · intro i t hi
    unfold matchingIndicator
    split_ifs with hmem
    · exact absurd (hEdge (i, t) hmem) hi
    · rfl
  · intro i
    unfold matchingIndicator
    by_cases hex : ∃ t : Fin T, (i, t) ∈ M
    · rcases hex with ⟨t₀, ht₀⟩
      rw [Finset.sum_eq_single t₀]
      · simp [ht₀]
      · intro t _ hne
        simp only [ite_eq_right_iff, one_ne_zero, imp_false]
        intro hmem
        exact hne (hLeft i t t₀ hmem ht₀)
      · intro hnot
        exact absurd (Finset.mem_univ t₀) hnot
    · push Not at hex
      simp [hex]
  · intro t
    unfold matchingIndicator
    by_cases hex : ∃ i : I, (i, t) ∈ M
    · rcases hex with ⟨i₀, hi₀⟩
      rw [Finset.sum_eq_single i₀]
      · simp [hi₀]
      · intro i _ hne
        simp only [ite_eq_right_iff, one_ne_zero, imp_false]
        intro hmem
        exact hne (hRight i i₀ t hmem hi₀)
      · intro hnot
        exact absurd (Finset.mem_univ i₀) hnot
    · push Not at hex
      simp [hex]

theorem primalObj_matchingIndicator [DecidableEq I] (G : BipartiteInstance I T)
    (M : Finset (I × Fin T)) :
    G.primalObj (matchingIndicator M) = G.matchingWeight M := by
  unfold primalObj matchingIndicator matchingWeight
  rw [Finset.sum_comm]
  calc ∑ i : I, ∑ t : Fin T, G.weight i * (if (i, t) ∈ M then (1 : ℝ) else 0)
      = ∑ e : I × Fin T, if e ∈ M then G.weight e.1 else 0 := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
          split_ifs <;> ring
    _ = ∑ e ∈ M, G.weight e.1 := by
          rw [← Finset.sum_filter]
          congr 1
          ext e
          simp

/-- The fractional LP `(P)` is a relaxation of integral vertex-weighted matching:
`OPT ≤ OPT_LP`. -/
theorem optMatching_le_optFractional [DecidableEq I] (G : BipartiteInstance I T) :
    G.optMatching ≤ G.optFractional := by
  refine G.optMatching_le_of_forall fun M hM ↦ ?_
  rw [← G.primalObj_matchingIndicator M]
  exact G.primalObj_le_optFractional (G.isPrimalFeasible_matchingIndicator hM)

/-- Weak duality against integral matching optimum (`main.tex:559,567`): every dual-feasible
`(y, z)` satisfies `OPT ≤ ∑_i y_i + ∑_t z_t`. -/
theorem optMatching_le_dualObj [DecidableEq I] (G : BipartiteInstance I T)
    {y : I → ℝ} {z : Fin T → ℝ} (hd : G.IsDualFeasible y z) :
    G.optMatching ≤ dualObj y z :=
  G.optMatching_le_optFractional.trans (G.optFractional_le_dualObj hd)

end LP

end BipartiteInstance

/-! ### Causal online fractional matching algorithms -/

/-- A causal (history-dependent) fractional online bipartite matching algorithm for offline
vertices `I`, fixed vertex weights `w : I → ℝ`, and `T` online arrivals (`main.tex:523-524`).
At arrival `t : Fin T`, `step t` observes only the revealed neighborhood prefix
`Fin (t.val + 1) → Finset I` and cannot depend on future neighborhoods `s > t`. -/
structure OnlineAlgorithm (I : Type*) [Fintype I] (T : ℕ) (w : I → ℝ) where
  /-- Fractional allocation chosen for online vertex `t` given the prefix of neighborhoods
  revealed up to and including round `t`. -/
  step : (t : Fin T) → (Fin (t.val + 1) → Finset I) → I → ℝ
  /-- Primal feasibility of the resulting fractional matching on every arrival sequence. -/
  feasible : ∀ neighbors : Fin T → Finset I,
    ({ weight := w, neighbors := neighbors } : BipartiteInstance I T).IsPrimalFeasible
      (fun i t ↦ step t (fun s ↦ neighbors ⟨s.val, Nat.lt_of_lt_of_le s.isLt t.isLt⟩) i)

namespace OnlineAlgorithm

variable {I : Type*} [Fintype I] {T : ℕ} {w : I → ℝ}

/-- Execute an online algorithm on an arrival sequence `neighbors : Fin T → Finset I`. -/
def run (alg : OnlineAlgorithm I T w) (neighbors : Fin T → Finset I) : I → Fin T → ℝ :=
  fun i t ↦ alg.step t (fun s ↦ neighbors ⟨s.val, Nat.lt_of_lt_of_le s.isLt t.isLt⟩) i

theorem run_isPrimalFeasible (alg : OnlineAlgorithm I T w) (neighbors : Fin T → Finset I) :
    ({ weight := w, neighbors := neighbors } : BipartiteInstance I T).IsPrimalFeasible
      (alg.run neighbors) :=
  alg.feasible neighbors

/-- Causality: if two arrival sequences agree on rounds `0, …, t`, then `alg.run` produces the
exact same allocation at round `t`. -/
theorem run_congr_prefix (alg : OnlineAlgorithm I T w)
    {N₁ N₂ : Fin T → Finset I} (t : Fin T)
    (h : ∀ s : Fin T, s.val ≤ t.val → N₁ s = N₂ s) (i : I) :
    alg.run N₁ i t = alg.run N₂ i t := by
  unfold run
  congr 1
  funext s
  exact h ⟨s.val, Nat.lt_of_lt_of_le s.isLt t.isLt⟩ (Nat.lt_succ_iff.mp s.isLt)

/-- Total weighted value accrued by `alg` on an arrival sequence `neighbors`. -/
def value (alg : OnlineAlgorithm I T w) (neighbors : Fin T → Finset I) : ℝ :=
  ({ weight := w, neighbors := neighbors } : BipartiteInstance I T).primalObj (alg.run neighbors)

theorem value_eq_primalObj (alg : OnlineAlgorithm I T w) (neighbors : Fin T → Finset I) :
    alg.value neighbors =
      ({ weight := w, neighbors := neighbors } : BipartiteInstance I T).primalObj
        (alg.run neighbors) := by
  rfl

theorem run_apply (alg : OnlineAlgorithm I T w) (neighbors : Fin T → Finset I)
    (i : I) (t : Fin T) :
    alg.run neighbors i t =
      alg.step t (fun s ↦ neighbors ⟨s.val, Nat.lt_of_lt_of_le s.isLt t.isLt⟩) i := by
  rfl

/-- An online algorithm is `c`-competitive against the fractional LP optimum `OPT_LP` if for every
arrival sequence it achieves value at least `c * OPT_LP`. -/
def IsCompetitiveFractional (alg : OnlineAlgorithm I T w) (c : ℝ) : Prop :=
  ∀ neighbors : Fin T → Finset I,
    c * ({ weight := w, neighbors := neighbors } : BipartiteInstance I T).optFractional ≤
      alg.value neighbors

theorem isCompetitiveFractional_iff (alg : OnlineAlgorithm I T w) (c : ℝ) :
    alg.IsCompetitiveFractional c ↔
      ∀ neighbors : Fin T → Finset I,
        c * ({ weight := w, neighbors := neighbors } : BipartiteInstance I T).optFractional ≤
          alg.value neighbors := by
  rfl

/-- An online algorithm is `c`-competitive against the integral matching optimum `OPT` if for every
arrival sequence it achieves value at least `c * OPT`. -/
def IsCompetitive [DecidableEq I] (alg : OnlineAlgorithm I T w) (c : ℝ) : Prop :=
  ∀ neighbors : Fin T → Finset I,
    c * ({ weight := w, neighbors := neighbors } : BipartiteInstance I T).optMatching ≤
      alg.value neighbors

theorem isCompetitive_iff [DecidableEq I] (alg : OnlineAlgorithm I T w) (c : ℝ) :
    alg.IsCompetitive c ↔
      ∀ neighbors : Fin T → Finset I,
        c * ({ weight := w, neighbors := neighbors } : BipartiteInstance I T).optMatching ≤
          alg.value neighbors := by
  rfl

theorem IsCompetitiveFractional.toIsCompetitive [DecidableEq I]
    {alg : OnlineAlgorithm I T w} {c : ℝ} (hc : 0 ≤ c)
    (h : alg.IsCompetitiveFractional c) : alg.IsCompetitive c := by
  intro neighbors
  exact (mul_le_mul_of_nonneg_left
    ({ weight := w, neighbors := neighbors } : BipartiteInstance I T).optMatching_le_optFractional
    hc).trans (h neighbors)

end OnlineAlgorithm

/-! ### The exponential potential function `g(x) = (e^x - 1) / (e - 1)` (`main.tex:540`) -/

/-- The exponential pricing function `g(x) := (e^x - 1) / (e - 1)` used in `BALANCE`
(`main.tex:540`). -/
noncomputable def balancePotential (x : ℝ) : ℝ :=
  (Real.exp x - 1) / (Real.exp 1 - 1)

theorem exp_one_sub_one_pos : 0 < Real.exp 1 - 1 :=
  sub_pos.mpr (Real.one_lt_exp_iff.mpr one_pos)

theorem one_sub_inv_exp_one_pos : 0 < 1 - 1 / Real.exp 1 := by
  have he : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  have hpos : 0 < Real.exp 1 := Real.exp_pos 1
  rw [sub_pos, div_lt_one hpos]
  exact he

theorem one_sub_inv_exp_one_eq :
    1 - 1 / Real.exp 1 = (Real.exp 1 - 1) / Real.exp 1 := by
  have hne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
  field_simp

@[simp]
theorem balancePotential_zero : balancePotential 0 = 0 := by
  simp [balancePotential]

@[simp]
theorem balancePotential_one : balancePotential 1 = 1 := by
  unfold balancePotential
  exact div_self exp_one_sub_one_pos.ne'

theorem balancePotential_strictMono : StrictMono balancePotential := by
  intro a b hab
  unfold balancePotential
  exact div_lt_div_of_pos_right (sub_lt_sub_right (Real.exp_lt_exp.mpr hab) 1) exp_one_sub_one_pos

theorem balancePotential_mono : Monotone balancePotential :=
  balancePotential_strictMono.monotone

theorem balancePotential_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ balancePotential x := by
  simpa only [balancePotential_zero] using balancePotential_mono hx

theorem balancePotential_le_one {x : ℝ} (hx : x ≤ 1) : balancePotential x ≤ 1 := by
  simpa only [balancePotential_one] using balancePotential_mono hx

@[fun_prop]
theorem continuous_balancePotential : Continuous balancePotential := by
  unfold balancePotential
  exact (Real.continuous_exp.sub continuous_const).div_const _

/-- Derivative identity `g'(x) = g(x) + 1 / (e - 1)` (`main.tex:585`). -/
theorem hasDerivAt_balancePotential (x : ℝ) :
    HasDerivAt balancePotential (balancePotential x + 1 / (Real.exp 1 - 1)) x := by
  have hval : Real.exp x / (Real.exp 1 - 1) = balancePotential x + 1 / (Real.exp 1 - 1) := by
    unfold balancePotential
    have hne : Real.exp 1 - 1 ≠ 0 := exp_one_sub_one_pos.ne'
    field_simp
    ring
  rw [← hval]
  unfold balancePotential
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp t - 1) (Real.exp x) x := by
    simpa only [sub_zero] using (Real.hasDerivAt_exp x).sub_const 1
  exact h1.div_const (Real.exp 1 - 1)

/-- Convexity increment bound (`main.tex:578,585`):
`g(a + δ) - g(a) ≤ δ · (g(a + δ) + 1 / (e - 1))` for all `a, δ : ℝ`. -/
theorem balancePotential_sub_le (a δ : ℝ) :
    balancePotential (a + δ) - balancePotential a ≤
      δ * (balancePotential (a + δ) + 1 / (Real.exp 1 - 1)) := by
  have hden : 0 < Real.exp 1 - 1 := exp_one_sub_one_pos
  have h1 : 1 - Real.exp (-δ) ≤ δ := by linarith [Real.add_one_le_exp (-δ)]
  have h2 : Real.exp (a + δ) - Real.exp a = Real.exp (a + δ) * (1 - Real.exp (-δ)) := by
    rw [mul_sub, mul_one, ← Real.exp_add]
    congr 2
    ring
  have h3 : Real.exp (a + δ) - Real.exp a ≤ δ * Real.exp (a + δ) := by
    rw [h2]
    nlinarith [Real.exp_pos (a + δ)]
  have h4 : balancePotential (a + δ) - balancePotential a =
      (Real.exp (a + δ) - Real.exp a) / (Real.exp 1 - 1) := by
    unfold balancePotential
    ring
  have h5 : δ * (balancePotential (a + δ) + 1 / (Real.exp 1 - 1)) =
      (δ * Real.exp (a + δ)) / (Real.exp 1 - 1) := by
    unfold balancePotential
    have hne : Real.exp 1 - 1 ≠ 0 := hden.ne'
    field_simp
    ring
  rw [h4, h5]
  exact div_le_div_of_nonneg_right h3 hden.le

/-- Identity `e - (1 - g(x)) · (e - 1) = e^x`. -/
theorem exp_one_sub_one_sub_balancePotential (x : ℝ) :
    Real.exp 1 - (1 - balancePotential x) * (Real.exp 1 - 1) = Real.exp x := by
  unfold balancePotential
  have hne : Real.exp 1 - 1 ≠ 0 := exp_one_sub_one_pos.ne'
  field_simp
  ring

/-- For any `q ≤ 1`, the argument `e - q · (e - 1)` of the inverse water-filling map is at least
`1` (hence strictly positive). -/
theorem one_le_exp_one_sub_mul {q : ℝ} (hq : q ≤ 1) :
    1 ≤ Real.exp 1 - q * (Real.exp 1 - 1) := by
  have h := mul_le_mul_of_nonneg_right hq exp_one_sub_one_pos.le
  linarith

/-- Closed-form inverse of `1 - g`: for `q ≤ 1`,
`1 - g(log (e - q · (e - 1))) = q`. -/
theorem one_sub_balancePotential_log {q : ℝ} (hq : q ≤ 1) :
    1 - balancePotential (Real.log (Real.exp 1 - q * (Real.exp 1 - 1))) = q := by
  have hpos : 0 < Real.exp 1 - q * (Real.exp 1 - 1) := by linarith [one_le_exp_one_sub_mul hq]
  unfold balancePotential
  rw [Real.exp_log hpos]
  have hne : Real.exp 1 - 1 ≠ 0 := exp_one_sub_one_pos.ne'
  field_simp
  ring

/-- The inverse water-filling map recovers `x` at `q = 1 - g(x)`. -/
theorem log_exp_one_sub_one_sub_balancePotential (x : ℝ) :
    Real.log (Real.exp 1 - (1 - balancePotential x) * (Real.exp 1 - 1)) = x := by
  rw [exp_one_sub_one_sub_balancePotential, Real.log_exp]

end Papers.arxiv_2407_05381
