module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilgam Latypov, Yuriy Dorn,
   "$\gamma$-Competitiveness: An Approach to Multi-Objective Optimization with High Computation
   Costs in Lipschitz Functions", arXiv:2410.03023, https://arxiv.org/abs/2410.03023v2, DOI:
   https://doi.org/10.1007/s43069-024-00411-y. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Combinatorics.Network.Flow
public import TauCeti.Combinatorics.Network.AugmentingPath
public import PaperLib.Combinatorics.Network.MinCostFlow
public import PaperLib.Combinatorics.Network.MultiCommodity

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.Compact
import TauCeti.Combinatorics.Network.Bounds

/-!
# Maximum Flow and Minimum-Cost Concurrent Flow Lipschitz and Monotonicity Properties

This module formalizes the network optimization benchmarks from Section 5 of Latypov and Dorn
(`arXiv:2410.03023v2`) on canonical `TauCeti` network carriers (`TauCeti.Assignment`,
`TauCeti.Flow`, `TauCeti.ExcessFlow`, `TauCeti.Flow.IsMaximum`):

1. **Vertex–arrow incidence matrix & conservation bridge**: defines `incidenceMulVec` and
   `demandSupply`, relates `incidenceMulVec` to `-excessAt`, proves zero row-sum of
   `demandSupply`, and connects `TauCeti.Flow` conservation to `(e_t - e_s) f + A x = 0`.
2. **Maximum flow value**: defines `maxFlowValue`, establishes attainment
   (`exists_isMaximum_flow`) via compactness in the finite-dimensional assignment space,
   deduces max-flow min-cut equality, monotonicity in capacities, and `1`-Lipschitz continuity in
   `ℓ₁` (with `LipschitzOnWith` on `PiLp 1` and `EuclideanSpace ℝ`).
3. **Minimum-cost concurrent flow with penalty (`MCCF`)**: defines `MccfFeasible`, `mccfCost`, and
   `mccfOptCost`, bridges feasibility to `TauCeti.ExcessFlow` and `demandSupply`, establishes
   nonemptiness under uncapacitated feasibility, lower boundedness, antitone monotonicity in edge
   capacities `b`, and Lipschitz continuity in `b` on `PiLp 1` and `EuclideanSpace ℝ`.
-/

public section

namespace Papers.arxiv_2410_03023

open TauCeti Finset
open scoped ENNReal NNReal

section Incidence

variable {V : Type*} {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)]

/-- Vertex–arrow incidence matrix action `(A f)_v = outflowAt f v - inflowAt f v`, where each
arrow `e : Q x y` contributes `+1` to row `x` and `-1` to row `y`. -/
def incidenceMulVec (f : Assignment Q ℝ) (v : V) : ℝ :=
  outflowAt f v - inflowAt f v

/-- Definitional unfolding of `incidenceMulVec`. -/
theorem incidenceMulVec_def (f : Assignment Q ℝ) :
    incidenceMulVec f = fun v ↦ outflowAt f v - inflowAt f v := by
  rfl

/-- Applying `incidenceMulVec` at a vertex `v` equals `outflowAt f v - inflowAt f v`. -/
theorem incidenceMulVec_apply (f : Assignment Q ℝ) (v : V) :
    incidenceMulVec f v = outflowAt f v - inflowAt f v := by
  rfl

/-- The incidence matrix action at `v` is the negation of `TauCeti.excessAt`. -/
theorem incidenceMulVec_eq_neg_excessAt (f : Assignment Q ℝ) (v : V) :
    incidenceMulVec f v = -excessAt f v := by
  rw [incidenceMulVec_apply, excessAt_eq_inflowAt_sub_outflowAt, neg_sub]

/-- Explicit matrix-vector product formula for `incidenceMulVec` with `+1` at the source row and
`-1` at the target row of each arrow. -/
theorem incidenceMulVec_eq_sum_sigma [DecidableEq V] (f : Assignment Q ℝ) (v : V) :
    incidenceMulVec f v =
      ∑ a : Σ x y, Q x y, ((if v = a.1 then (1 : ℝ) else 0) -
        (if v = a.2.1 then 1 else 0)) * f a.2.2 := by
  simp only [sub_mul, Finset.sum_sub_distrib, Fintype.sum_sigma, ite_mul, one_mul, zero_mul]
  rw [incidenceMulVec_apply, outflowAt_eq_sum, inflowAt_eq_sum]
  congr 1
  · rw [Fintype.sum_eq_single v (fun x hx ↦
      Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun e _ ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h.symm hx)]
    simp
  · rw [Finset.sum_comm]
    rw [Fintype.sum_eq_single v (fun y hy ↦
      Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun e _ ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h.symm hy)]
    simp

@[simp, grind =]
theorem incidenceMulVec_zero (v : V) : incidenceMulVec (0 : Assignment Q ℝ) v = 0 := by
  simp [incidenceMulVec_eq_neg_excessAt]

@[simp, grind =]
theorem incidenceMulVec_add (f g : Assignment Q ℝ) (v : V) :
    incidenceMulVec (f + g) v = incidenceMulVec f v + incidenceMulVec g v := by
  simp [incidenceMulVec_eq_neg_excessAt, add_comm]

@[simp, grind =]
theorem incidenceMulVec_neg (f : Assignment Q ℝ) (v : V) :
    incidenceMulVec (-f) v = -incidenceMulVec f v := by
  simp [incidenceMulVec_eq_neg_excessAt]

@[simp, grind =]
theorem incidenceMulVec_sub (f g : Assignment Q ℝ) (v : V) :
    incidenceMulVec (f - g) v = incidenceMulVec f v - incidenceMulVec g v := by
  simp [incidenceMulVec_eq_neg_excessAt, sub_eq_add_neg, add_comm]

/-- The total incidence action over all vertices vanishes. -/
theorem sum_incidenceMulVec (f : Assignment Q ℝ) : ∑ v, incidenceMulVec f v = 0 := by
  simp [incidenceMulVec_eq_neg_excessAt, sum_excessAt]

/-- Supply vector entry `d_{ij}` built from a pairwise demand matrix `D`: total outgoing demand
`∑_{k ≠ j} D_{ik}` on the diagonal `i = j`, and `-D_{ij}` off the diagonal `i ≠ j`. -/
def demandSupply [DecidableEq V] (D : V → V → ℝ) (i j : V) : ℝ :=
  if i = j then ∑ k ∈ Finset.univ.erase j, D i k else -D i j

/-- Definitional unfolding of `demandSupply`. -/
theorem demandSupply_def [DecidableEq V] (D : V → V → ℝ) (i : V) :
    demandSupply D i =
      fun j ↦ if i = j then ∑ k ∈ Finset.univ.erase j, D i k else -D i j := by
  rfl

@[simp, grind =]
theorem demandSupply_diag [DecidableEq V] (D : V → V → ℝ) (i : V) :
    demandSupply D i i = ∑ k ∈ Finset.univ.erase i, D i k := by
  rw [demandSupply_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

@[simp, grind =]
theorem demandSupply_of_ne [DecidableEq V] (D : V → V → ℝ) {i j : V} (hij : i ≠ j) :
    demandSupply D i j = -D i j := by
  rw [demandSupply_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hij

/-- Every row of the supply matrix `demandSupply D` has sum zero. -/
theorem sum_demandSupply [DecidableEq V] (D : V → V → ℝ) (i : V) :
    ∑ j, demandSupply D i j = 0 := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), demandSupply_diag]
  have hrest :
      ∑ j ∈ Finset.univ.erase i, demandSupply D i j =
        ∑ j ∈ Finset.univ.erase i, -D i j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    exact demandSupply_of_ne D (Finset.ne_of_mem_erase hj).symm
  rw [hrest, Finset.sum_neg_distrib, add_neg_cancel]

/-- Equivalence between incidence conservation `A f = d_i` and prescribed excess `-d_i`. -/
theorem incidenceMulVec_eq_demandSupply_iff [DecidableEq V] (f : Assignment Q ℝ)
    (D : V → V → ℝ) (i : V) :
    incidenceMulVec f = demandSupply D i ↔ ∀ v, excessAt f v = -demandSupply D i v := by
  rw [funext_iff]
  refine forall_congr' fun v ↦ ?_
  rw [incidenceMulVec_eq_neg_excessAt, neg_eq_iff_eq_neg]

/-- Componentwise expansion of `excessAt f = -demandSupply D i`. -/
theorem excessAt_eq_neg_demandSupply_iff [DecidableEq V] (f : Assignment Q ℝ)
    (D : V → V → ℝ) (i : V) :
    (∀ v, excessAt f v = -demandSupply D i v) ↔
      excessAt f i = -(∑ k ∈ Finset.univ.erase i, D i k) ∧ ∀ j ≠ i, excessAt f j = D i j := by
  constructor
  · intro h
    refine ⟨?_, fun j hj ↦ ?_⟩
    · simpa only [demandSupply_diag] using h i
    · simpa only [demandSupply_of_ne D hj.symm, neg_neg] using h j
  · rintro ⟨hi, hne⟩ v
    rcases eq_or_ne v i with rfl | hvi
    · simpa only [demandSupply_diag] using hi
    · simpa only [demandSupply_of_ne D hvi.symm, neg_neg] using hne v hvi

/-- Every `TauCeti.Flow` satisfies `(e_t - e_s) f.val + A f.toFun = 0`. -/
theorem flow_incidence_conservation [DecidableEq V] {cap : Assignment Q ℝ} {s t : V}
    (f : Flow cap s t) :
    (Pi.single t f.val - Pi.single s f.val : V → ℝ) + incidenceMulVec f.toFun = 0 := by
  ext v
  simp only [Pi.add_apply, Pi.zero_apply, incidenceMulVec_eq_neg_excessAt]
  have h := congrFun f.toBoundedFlow.excessAt_eq_single_sub_single v
  linarith

/-- Reconstruct a `TauCeti.Flow` from a nonnegative capacity-bounded assignment `x` satisfying
`(e_t - e_s) val + A x = 0` for distinct terminals `s ≠ t` and `0 ≤ val`. -/
def flowOfIncidence [DecidableEq V] {cap : Assignment Q ℝ} {s t : V} (hst : s ≠ t)
    (x : Assignment Q ℝ) (val : ℝ) (hx0 : 0 ≤ x) (hxb : x ≤ cap) (hval : 0 ≤ val)
    (hcons : (Pi.single t val - Pi.single s val : V → ℝ) + incidenceMulVec x = 0) :
    Flow cap s t where
  toFun := x
  mem_Icc := ⟨hx0, hxb⟩
  conserve v hvs hvt := by
    have hv := congrFun hcons v
    simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply, Pi.zero_apply,
      incidenceMulVec_eq_neg_excessAt, ite_eq_right_iff.mpr fun h ↦ absurd h hvt,
      ite_eq_right_iff.mpr fun h ↦ absurd h hvs, sub_self, zero_add, neg_eq_zero] at hv
    exact hv
  excessAt_sink_nonneg := by
    have ht := congrFun hcons t
    simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply, Pi.zero_apply, ↓reduceIte,
      ite_eq_right_iff.mpr fun h ↦ absurd h hst.symm, sub_zero,
      incidenceMulVec_eq_neg_excessAt] at ht
    linarith

@[simp, grind =]
theorem flowOfIncidence_toFun [DecidableEq V] {cap : Assignment Q ℝ} {s t : V} (hst : s ≠ t)
    (x : Assignment Q ℝ) (val : ℝ) (hx0 : 0 ≤ x) (hxb : x ≤ cap) (hval : 0 ≤ val)
    (hcons : (Pi.single t val - Pi.single s val : V → ℝ) + incidenceMulVec x = 0) :
    (flowOfIncidence hst x val hx0 hxb hval hcons).toFun = x := by
  rfl

@[simp, grind =]
theorem flowOfIncidence_val [DecidableEq V] {cap : Assignment Q ℝ} {s t : V} (hst : s ≠ t)
    (x : Assignment Q ℝ) (val : ℝ) (hx0 : 0 ≤ x) (hxb : x ≤ cap) (hval : 0 ≤ val)
    (hcons : (Pi.single t val - Pi.single s val : V → ℝ) + incidenceMulVec x = 0) :
    (flowOfIncidence hst x val hx0 hxb hval hcons).val = val := by
  have ht := congrFun hcons t
  simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply, Pi.zero_apply, ↓reduceIte,
    ite_eq_right_iff.mpr fun h ↦ absurd h hst.symm, sub_zero,
    incidenceMulVec_eq_neg_excessAt] at ht
  rw [BoundedFlow.val_def, flowOfIncidence_toFun]
  linarith

/-- View a `TauCeti.Flow` as a `TauCeti.ExcessFlow` with terminal demand
`Pi.single t f.val - Pi.single s f.val`. -/
def flowToTerminalExcessFlow [DecidableEq V] {cap : Assignment Q ℝ} {s t : V}
    (f : Flow cap s t) : ExcessFlow 0 cap (Pi.single t f.val - Pi.single s f.val) :=
  ⟨f.toFun, f.mem_Icc, f.toBoundedFlow.excessAt_eq_single_sub_single⟩

@[simp, grind =]
theorem flowToTerminalExcessFlow_val [DecidableEq V] {cap : Assignment Q ℝ} {s t : V}
    (f : Flow cap s t) : (flowToTerminalExcessFlow f).val = f.toFun := by
  rfl

/-- For distinct terminals `s ≠ t` and `0 ≤ val`, existence of a `TauCeti.Flow cap s t` of value
`val` is equivalent to the LP feasibility system `(e_t - e_s) val + A x = 0`, `0 ≤ x ≤ cap`. -/
theorem exists_flow_val_eq_iff_incidence [DecidableEq V] {cap : Assignment Q ℝ} {s t : V}
    (hst : s ≠ t) {val : ℝ} (hval : 0 ≤ val) :
    (∃ f : Flow cap s t, f.val = val) ↔
      ∃ x : Assignment Q ℝ, 0 ≤ x ∧ x ≤ cap ∧
        (Pi.single t val - Pi.single s val : V → ℝ) + incidenceMulVec x = 0 := by
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨f.toFun, f.mem_Icc.1, f.mem_Icc.2, flow_incidence_conservation f⟩
  · rintro ⟨x, hx0, hxb, hcons⟩
    exact ⟨flowOfIncidence hst x val hx0 hxb hval hcons,
      flowOfIncidence_val hst x val hx0 hxb hval hcons⟩

end Incidence

section LpBridge

variable {V : Type*} {Q : V → V → Type*}

/-- Interpret a `PiLp p` vector indexed by arrows `(Σ u v, Q u v)` as a `TauCeti.Assignment`. -/
def lpToAssignment {p : ℝ≥0∞} (x : PiLp p (fun _ : Σ u v, Q u v ↦ ℝ)) : Assignment Q ℝ :=
  fun _ _ e ↦ x ⟨_, _, e⟩

/-- Definitional unfolding of `lpToAssignment`. -/
theorem lpToAssignment_def {p : ℝ≥0∞} (x : PiLp p (fun _ : Σ u v, Q u v ↦ ℝ)) :
    lpToAssignment x = fun _ _ e ↦ x ⟨_, _, e⟩ := by
  rfl

@[simp, grind =]
theorem lpToAssignment_apply {p : ℝ≥0∞} (x : PiLp p (fun _ : Σ u v, Q u v ↦ ℝ)) {u v : V}
    (e : Q u v) : lpToAssignment x e = x ⟨u, v, e⟩ := by
  rfl

/-- Embed a `TauCeti.Assignment` into `PiLp p` over all arrows `Σ u v, Q u v`. -/
noncomputable def assignmentToLp (p : ℝ≥0∞) (f : Assignment Q ℝ) :
    PiLp p (fun _ : Σ u v, Q u v ↦ ℝ) :=
  WithLp.toLp p fun a ↦ f a.2.2

/-- Definitional unfolding of `assignmentToLp`. -/
theorem assignmentToLp_def (p : ℝ≥0∞) (f : Assignment Q ℝ) :
    assignmentToLp p f = WithLp.toLp p (fun a ↦ f a.2.2) := by
  rfl

@[simp, grind =]
theorem assignmentToLp_apply (p : ℝ≥0∞) (f : Assignment Q ℝ) (a : Σ u v, Q u v) :
    assignmentToLp p f a = f a.2.2 := by
  rfl

@[simp, grind =]
theorem lpToAssignment_assignmentToLp (p : ℝ≥0∞) (f : Assignment Q ℝ) :
    lpToAssignment (assignmentToLp p f) = f := by
  rfl

@[simp, grind =]
theorem assignmentToLp_lpToAssignment {p : ℝ≥0∞}
    (x : PiLp p (fun _ : Σ u v, Q u v ↦ ℝ)) :
    assignmentToLp p (lpToAssignment x) = x := by
  ext a
  rw [assignmentToLp_apply, lpToAssignment_apply]

/-- Nonnegativity in `EuclideanSpace ℝ (Σ u v, Q u v)` matches nonnegativity of the induced
assignment. -/
theorem euclidean_nonneg_iff_lpToAssignment (x : EuclideanSpace ℝ (Σ u v, Q u v)) :
    0 ≤ x ↔ 0 ≤ lpToAssignment x := by
  constructor
  · intro hx u v e
    exact hx ⟨u, v, e⟩
  · intro hx a
    exact hx a.1 a.2.1 a.2.2

/-- The Euclidean `ℓ₂`-norm of `assignmentToLp 2 c` equals
`√(∑ u, ∑ v, ∑ e : Q u v, (c e) ^ 2)`. -/
theorem norm_assignmentToLp_two [Fintype V] [∀ u v, Fintype (Q u v)] (c : Assignment Q ℝ) :
    ‖assignmentToLp 2 c‖ = √(∑ u, ∑ v, ∑ e : Q u v, (c e) ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs, sq_abs, assignmentToLp_apply, Fintype.sum_sigma]

end LpBridge

section MaxFlow

variable {V : Type*} (Q : V → V → Type*) [Fintype V] [∀ u v, Fintype (Q u v)]

/-- Maximum `s`–`t` flow value as the supremum of values of all feasible `TauCeti.Flow`s. -/
noncomputable def maxFlowValue (cap : Assignment Q ℝ) (s t : V) : ℝ :=
  sSup { r : ℝ | ∃ f : Flow cap s t, f.val = r }

/-- Definitional unfolding of `maxFlowValue`. -/
theorem maxFlowValue_def (cap : Assignment Q ℝ) (s t : V) :
    maxFlowValue Q cap s t = sSup { r : ℝ | ∃ f : Flow cap s t, f.val = r } := by
  rfl

variable {Q}

private def assignmentToVec (f : Assignment Q ℝ) : (Σ u v, Q u v) → ℝ :=
  fun a ↦ f a.2.2

private def vecToAssignment (x : (Σ u v, Q u v) → ℝ) : Assignment Q ℝ :=
  fun _ _ e ↦ x ⟨_, _, e⟩

private lemma continuous_excessAt_vec (Q : V → V → Type*) [∀ u v, Fintype (Q u v)] (v : V) :
    Continuous (fun x : (Σ u v, Q u v) → ℝ ↦ excessAt (vecToAssignment (Q := Q) x) v) := by
  have hfun :
      (fun x : (Σ u v, Q u v) → ℝ ↦ excessAt (vecToAssignment (Q := Q) x) v) =
        fun x ↦ (∑ w, ∑ e : Q w v, x ⟨w, v, e⟩) - (∑ w, ∑ e : Q v w, x ⟨v, w, e⟩) := by
    funext x
    simp [excessAt_def, vecToAssignment]
  rw [hfun]
  refine Continuous.sub ?_ ?_
  · exact continuous_finsetSum _ fun w _ ↦ continuous_finsetSum _ fun e _ ↦ continuous_apply _
  · exact continuous_finsetSum _ fun w _ ↦ continuous_finsetSum _ fun e _ ↦ continuous_apply _

/-- The set of feasible `s`–`t` flow values is bounded above. -/
theorem bddAbove_flow_vals (cap : Assignment Q ℝ) (s t : V) :
    BddAbove { r : ℝ | ∃ f : Flow cap s t, f.val = r } := by
  refine ⟨∑ w, ∑ e : Q w t, cap e, ?_⟩
  rintro r ⟨f, rfl⟩
  rw [BoundedFlow.val_def]
  exact excessAt_le_of_mem_Icc f.mem_Icc t

/-- Every feasible flow has value at most `maxFlowValue`. -/
theorem flow_val_le_maxFlowValue {cap : Assignment Q ℝ} {s t : V} (f : Flow cap s t) :
    f.val ≤ maxFlowValue Q cap s t :=
  le_csSup (bddAbove_flow_vals cap s t) ⟨f, rfl⟩

/-- `maxFlowValue` is always nonnegative (including via the empty-supremum convention). -/
theorem maxFlowValue_nonneg (cap : Assignment Q ℝ) (s t : V) :
    0 ≤ maxFlowValue Q cap s t := by
  by_cases hne : ({ r : ℝ | ∃ f : Flow cap s t, f.val = r }).Nonempty
  · obtain ⟨r, f, rfl⟩ := hne
    exact f.val_nonneg.trans (flow_val_le_maxFlowValue f)
  · rw [maxFlowValue_def, Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

@[simp, grind =]
theorem maxFlowValue_self (cap : Assignment Q ℝ) (s : V) :
    maxFlowValue Q cap s s = 0 := by
  by_cases hne : ({ r : ℝ | ∃ f : Flow cap s s, f.val = r }).Nonempty
  · refine le_antisymm ?_ (maxFlowValue_nonneg cap s s)
    refine csSup_le hne ?_
    rintro r ⟨f, rfl⟩
    exact (BoundedFlow.val_eq_zero_of_eq rfl f.toBoundedFlow).le
  · rw [maxFlowValue_def, Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

/-- For nonnegative capacities `0 ≤ cap`, a maximum `s`–`t` flow exists by compactness of the
bounded conserved flow polytope in `(Σ u v, Q u v) → ℝ`. -/
theorem exists_isMaximum_flow {cap : Assignment Q ℝ} (hcap : 0 ≤ cap) (s t : V) :
    ∃ f : Flow cap s t, f.IsMaximum := by
  let B : Set ((Σ u v, Q u v) → ℝ) := Set.Icc 0 (assignmentToVec cap)
  let C : Set ((Σ u v, Q u v) → ℝ) :=
    { x | (∀ v, v ≠ s → v ≠ t → excessAt (vecToAssignment (Q := Q) x) v = 0) ∧
      0 ≤ excessAt (vecToAssignment (Q := Q) x) t }
  have hB : IsCompact B := isCompact_Icc
  have hC1 : IsClosed { x : (Σ u v, Q u v) → ℝ |
      ∀ v, v ≠ s → v ≠ t → excessAt (vecToAssignment (Q := Q) x) v = 0 } := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun v ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
      isClosed_eq (continuous_excessAt_vec Q v) continuous_const
  have hC : IsClosed C :=
    hC1.inter (isClosed_le (continuous_const : Continuous fun _ ↦ (0 : ℝ))
      (continuous_excessAt_vec Q t))
  have hBC : IsCompact (B ∩ C) := hB.inter_right hC
  have h0_mem : (0 : (Σ u v, Q u v) → ℝ) ∈ B ∩ C := by
    refine ⟨⟨le_rfl, fun a ↦ hcap a.1 a.2.1 a.2.2⟩, ?_, ?_⟩
    · intro v _ _
      exact excessAt_zero v
    · exact (excessAt_zero t).ge
  obtain ⟨x₀, hx₀, hx₀_max⟩ :=
    hBC.exists_isMaxOn ⟨0, h0_mem⟩ (continuous_excessAt_vec Q t).continuousOn
  let f₀ : Flow cap s t :=
    { toFun := vecToAssignment x₀
      mem_Icc := ⟨fun u v e ↦ hx₀.1.1 ⟨u, v, e⟩, fun u v e ↦ hx₀.1.2 ⟨u, v, e⟩⟩
      conserve := hx₀.2.1
      excessAt_sink_nonneg := hx₀.2.2 }
  refine ⟨f₀, Flow.isMaximum_iff.mpr fun g ↦ ?_⟩
  have hg_mem : assignmentToVec g.toFun ∈ B ∩ C :=
    ⟨⟨fun a ↦ g.mem_Icc.1 a.1 a.2.1 a.2.2, fun a ↦ g.mem_Icc.2 a.1 a.2.1 a.2.2⟩,
      g.conserve, g.excessAt_sink_nonneg⟩
  rw [BoundedFlow.val_def, BoundedFlow.val_def]
  exact hx₀_max hg_mem

/-- Any maximum flow attains `maxFlowValue`. -/
theorem val_eq_maxFlowValue_of_isMaximum {cap : Assignment Q ℝ} {s t : V} {f : Flow cap s t}
    (hf : f.IsMaximum) : f.val = maxFlowValue Q cap s t := by
  refine le_antisymm (flow_val_le_maxFlowValue f) ?_
  refine csSup_le ⟨f.val, f, rfl⟩ ?_
  rintro r ⟨g, rfl⟩
  exact Flow.isMaximum_iff.mp hf g

/-- For `0 ≤ cap`, `maxFlowValue` is attained by a maximum flow. -/
theorem exists_flow_val_eq_maxFlowValue {cap : Assignment Q ℝ} (hcap : 0 ≤ cap) (s t : V) :
    ∃ f : Flow cap s t, f.IsMaximum ∧ f.val = maxFlowValue Q cap s t := by
  obtain ⟨f, hf⟩ := exists_isMaximum_flow hcap s t
  exact ⟨f, hf, val_eq_maxFlowValue_of_isMaximum hf⟩

/-- Weak duality for `maxFlowValue`: every `s`–`t` cut capacity bounds `maxFlowValue` above. -/
theorem maxFlowValue_le_arrowSum [DecidableEq V] {cap : Assignment Q ℝ} (hcap : 0 ≤ cap)
    {s t : V} {S : Finset V} (hs : s ∈ S) (ht : t ∉ S) :
    maxFlowValue Q cap s t ≤ arrowSum cap S Sᶜ := by
  obtain ⟨f, -, hfval⟩ := exists_flow_val_eq_maxFlowValue hcap s t
  rw [← hfval]
  exact f.val_le_arrowSum hs ht

/-- **Max-flow min-cut equality** for `maxFlowValue`: when `0 ≤ cap` and `s ≠ t`, there exists an
`s`–`t` cut `S` whose capacity equals `maxFlowValue` and minimizes cut capacity over all `s`–`t`
cuts. -/
theorem maxFlowValue_eq_arrowSum_minCut [DecidableEq V] {cap : Assignment Q ℝ} (hcap : 0 ≤ cap)
    {s t : V} (hst : s ≠ t) :
    ∃ S : Finset V, s ∈ S ∧ t ∉ S ∧ maxFlowValue Q cap s t = arrowSum cap S Sᶜ ∧
      ∀ T : Finset V, s ∈ T → t ∉ T → maxFlowValue Q cap s t ≤ arrowSum cap T Tᶜ := by
  obtain ⟨f, hfmax, hfval⟩ := exists_flow_val_eq_maxFlowValue hcap s t
  obtain ⟨S, hs, ht, hcut⟩ := hfmax.exists_val_eq_arrowSum hst
  exact ⟨S, hs, ht, hfval.symm.trans hcut, fun T hTs hTt ↦ maxFlowValue_le_arrowSum hcap hTs hTt⟩

/-- Monotonicity of `maxFlowValue` in the arrow capacities. -/
theorem maxFlowValue_mono {cap cap' : Assignment Q ℝ} (hcap : cap ≤ cap') (s t : V) :
    maxFlowValue Q cap s t ≤ maxFlowValue Q cap' s t := by
  by_cases hne : ({ r : ℝ | ∃ f : Flow cap s t, f.val = r }).Nonempty
  · refine csSup_le_csSup (bddAbove_flow_vals cap' s t) hne ?_
    rintro r ⟨f, rfl⟩
    exact ⟨f.mono hcap, f.val_mono hcap⟩
  · rw [maxFlowValue_def, Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact maxFlowValue_nonneg cap' s t

/-- One-sided `ℓ₁` perturbation bound for `maxFlowValue`. -/
theorem maxFlowValue_sub_le {cap cap' : Assignment Q ℝ} (hcap : 0 ≤ cap) (hcap' : 0 ≤ cap')
    (s t : V) :
    maxFlowValue Q cap' s t - maxFlowValue Q cap s t ≤
      ∑ u, ∑ v, ∑ e : Q u v, |cap e - cap' e| := by
  classical
  have hnonneg : 0 ≤ ∑ u, ∑ v, ∑ e : Q u v, |cap e - cap' e| :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  rcases eq_or_ne s t with rfl | hst
  · simpa [maxFlowValue_self] using hnonneg
  · obtain ⟨S, hs, ht, hcut, -⟩ := maxFlowValue_eq_arrowSum_minCut hcap hst
    have hle : maxFlowValue Q cap' s t ≤ arrowSum cap' S Sᶜ :=
      maxFlowValue_le_arrowSum hcap' hs ht
    calc
      maxFlowValue Q cap' s t - maxFlowValue Q cap s t
        ≤ arrowSum cap' S Sᶜ - arrowSum cap S Sᶜ := by linarith
      _ = ∑ u ∈ S, ∑ v ∈ Sᶜ, ∑ e : Q u v, (cap' e - cap e) := by
            simp only [arrowSum_def, Finset.sum_sub_distrib]
      _ ≤ ∑ u ∈ S, ∑ v ∈ Sᶜ, ∑ e : Q u v, |cap e - cap' e| := by
            refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦
              Finset.sum_le_sum fun e _ ↦ ?_
            rw [abs_sub_comm]
            exact le_abs_self _
      _ ≤ ∑ u, ∑ v, ∑ e : Q u v, |cap e - cap' e| := by
            let absDiff : Assignment Q ℝ := fun _ _ e ↦ |cap e - cap' e|
            have h0 : 0 ≤ absDiff := fun _ _ _ ↦ abs_nonneg _
            have hmono := (arrowSum_mono_left h0 (Finset.subset_univ S) Sᶜ).trans
              (arrowSum_mono_right h0 Finset.univ (Finset.subset_univ Sᶜ))
            simpa only [arrowSum_def, absDiff] using hmono

/-- `1`-Lipschitz continuity of `maxFlowValue` in the `ℓ₁`-norm on nonnegative capacities. -/
theorem abs_maxFlowValue_sub_le {cap cap' : Assignment Q ℝ} (hcap : 0 ≤ cap) (hcap' : 0 ≤ cap')
    (s t : V) :
    |maxFlowValue Q cap s t - maxFlowValue Q cap' s t| ≤
      ∑ u, ∑ v, ∑ e : Q u v, |cap e - cap' e| := by
  refine abs_sub_le_iff.mpr ⟨?_, maxFlowValue_sub_le hcap hcap' s t⟩
  have hsymm :
      (∑ u, ∑ v, ∑ e : Q u v, |cap' e - cap e|) =
        ∑ u, ∑ v, ∑ e : Q u v, |cap e - cap' e| := by
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦
      Finset.sum_congr rfl fun e _ ↦ abs_sub_comm _ _
  exact (maxFlowValue_sub_le hcap' hcap s t).trans_eq hsymm

/-- `maxFlowValue` is `1`-Lipschitz on nonnegative capacities in the `ℓ₁` space `PiLp 1`. -/
theorem lipschitzOnWith_maxFlowValue_piLp1 (s t : V) :
    LipschitzOnWith 1
      (fun x : PiLp 1 (fun _ : Σ u v, Q u v ↦ ℝ) ↦ maxFlowValue Q (lpToAssignment x) s t)
      { x | 0 ≤ lpToAssignment x } := by
  refine LipschitzOnWith.mk_one fun x hx y hy ↦ ?_
  rw [Real.dist_eq, PiLp.dist_eq_of_L1, Fintype.sum_sigma]
  have h := abs_maxFlowValue_sub_le hx hy s t
  simpa only [lpToAssignment_apply, Real.dist_eq, Fintype.sum_sigma] using h

/-- `maxFlowValue` is `√|E|`-Lipschitz on nonnegative capacities in `EuclideanSpace ℝ`. -/
theorem lipschitzOnWith_maxFlowValue_euclidean (s t : V) :
    LipschitzOnWith (Real.sqrt (Fintype.card (Σ u v, Q u v))).toNNReal
      (fun x : EuclideanSpace ℝ (Σ u v, Q u v) ↦ maxFlowValue Q (lpToAssignment x) s t)
      { x | 0 ≤ x } := by
  refine LipschitzOnWith.of_dist_le' fun x hx y hy ↦ ?_
  have hx' : 0 ≤ lpToAssignment x := (euclidean_nonneg_iff_lpToAssignment x).mp hx
  have hy' : 0 ≤ lpToAssignment y := (euclidean_nonneg_iff_lpToAssignment y).mp hy
  have h1 :
      |maxFlowValue Q (lpToAssignment x) s t - maxFlowValue Q (lpToAssignment y) s t| ≤
        ∑ a : Σ u v, Q u v, |x a - y a| := by
    simpa only [Fintype.sum_sigma, lpToAssignment_apply] using
      abs_maxFlowValue_sub_le hx' hy' s t
  have hcs :
      (∑ a : Σ u v, Q u v, |x a - y a|) ^ 2 ≤
        (Fintype.card (Σ u v, Q u v) : ℝ) * dist x y ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq]
    simpa only [Finset.card_univ, Real.dist_eq, sq_abs] using
      sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun a : Σ u v, Q u v ↦ |x a - y a|)
  have h2 :
      ∑ a : Σ u v, Q u v, |x a - y a| ≤
        Real.sqrt (Fintype.card (Σ u v, Q u v)) * dist x y := by
    calc
      ∑ a : Σ u v, Q u v, |x a - y a|
        ≤ Real.sqrt ((Fintype.card (Σ u v, Q u v) : ℝ) * dist x y ^ 2) :=
            Real.le_sqrt_of_sq_le hcs
      _ = Real.sqrt (Fintype.card (Σ u v, Q u v)) * dist x y := by
            rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq dist_nonneg]
  rw [Real.dist_eq]
  exact h1.trans h2

end MaxFlow

section Mccf

variable {V : Type*} (Q : V → V → Type*) {κ : Type*}
  [Fintype V] [∀ u v, Fintype (Q u v)] [Fintype κ]

/-- Feasibility predicate for the penalized Minimum-Cost Concurrent Flow problem (`MCCF`):
nonnegative commodity flows `F k`, nonnegative capacity rental penalties `y`, aggregate flow
bounded by `b + y` on every edge, and prescribed excess `d k` at every vertex. -/
def MccfFeasible (d : κ → V → ℝ) (b : Assignment Q ℝ)
    (F : κ → Assignment Q ℝ) (y : Assignment Q ℝ) : Prop :=
  (∀ k u v (e : Q u v), 0 ≤ F k e) ∧
    (∀ u v (e : Q u v), 0 ≤ y e) ∧
    (∀ u v (e : Q u v), (∑ k, F k e) ≤ b e + y e) ∧
    (∀ k v, excessAt (F k) v = d k v)

/-- Definitional unfolding of `MccfFeasible`. -/
theorem mccfFeasible_def (d : κ → V → ℝ) (b : Assignment Q ℝ)
    (F : κ → Assignment Q ℝ) (y : Assignment Q ℝ) :
    MccfFeasible Q d b F y =
      ((∀ k u v (e : Q u v), 0 ≤ F k e) ∧
        (∀ u v (e : Q u v), 0 ≤ y e) ∧
        (∀ u v (e : Q u v), (∑ k, F k e) ≤ b e + y e) ∧
        (∀ k v, excessAt (F k) v = d k v)) := by
  rfl

@[simp, grind =]
theorem mccfFeasible_iff (d : κ → V → ℝ) (b : Assignment Q ℝ)
    (F : κ → Assignment Q ℝ) (y : Assignment Q ℝ) :
    MccfFeasible Q d b F y ↔
      (∀ k u v (e : Q u v), 0 ≤ F k e) ∧
        (∀ u v (e : Q u v), 0 ≤ y e) ∧
        (∀ u v (e : Q u v), (∑ k, F k e) ≤ b e + y e) ∧
        (∀ k v, excessAt (F k) v = d k v) :=
  Iff.rfl

variable {Q}

/-- Aggregate-flow formulation of `MccfFeasible` using `TauCeti.totalArcFlow`. -/
theorem mccfFeasible_iff_totalArcFlow (d : κ → V → ℝ) (b : Assignment Q ℝ)
    (F : κ → Assignment Q ℝ) (y : Assignment Q ℝ) :
    MccfFeasible Q d b F y ↔
      (∀ k, 0 ≤ F k) ∧ 0 ≤ y ∧ totalArcFlow F ≤ b + y ∧ (∀ k, excessAt (F k) = d k) := by
  simp only [mccfFeasible_iff, funext_iff, Pi.le_def, totalArcFlow_apply, Pi.add_apply]
  rfl

/-- Equivalence between `MccfFeasible` and per-commodity `TauCeti.ExcessFlow 0 (b + y) (d k)`. -/
theorem mccfFeasible_iff_excessFlow (d : κ → V → ℝ) (b : Assignment Q ℝ)
    (F : κ → Assignment Q ℝ) (y : Assignment Q ℝ) :
    MccfFeasible Q d b F y ↔
      0 ≤ y ∧ (∀ u v (e : Q u v), (∑ k, F k e) ≤ b e + y e) ∧
        ∀ k, ∃ f : ExcessFlow 0 (b + y) (d k), f.val = F k := by
  constructor
  · rintro ⟨hF, hy, hcap, hex⟩
    refine ⟨hy, hcap, fun k ↦ ?_⟩
    have hmem : F k ∈ Set.Icc 0 (b + y) := by
      refine ⟨fun u v e ↦ hF k u v e, fun u v e ↦ ?_⟩
      have hsingle : F k e ≤ ∑ k', F k' e :=
        Finset.single_le_sum (fun k' _ ↦ hF k' u v e) (Finset.mem_univ k)
      exact hsingle.trans (hcap u v e)
    exact ⟨⟨F k, hmem, funext (hex k)⟩, rfl⟩
  · rintro ⟨hy, hcap, hEF⟩
    refine ⟨fun k u v e ↦ ?_, hy, hcap, fun k v ↦ ?_⟩
    · obtain ⟨f, hf⟩ := hEF k
      rw [← hf]
      exact f.mem_Icc.1 u v e
    · obtain ⟨f, hf⟩ := hEF k
      rw [← hf]
      exact f.excessAt_eq v

/-- Bridge between the matrix formulation `A F_i = d_i` of `MCCF` and `MccfFeasible`. -/
theorem mccfFeasible_demandSupply_iff [DecidableEq V] (D : V → V → ℝ)
    (b : Assignment Q ℝ) (F : V → Assignment Q ℝ) (y : Assignment Q ℝ) :
    MccfFeasible Q (fun i j ↦ -demandSupply D i j) b F y ↔
      (∀ k u v (e : Q u v), 0 ≤ F k e) ∧
        (∀ u v (e : Q u v), 0 ≤ y e) ∧
        (∀ u v (e : Q u v), (∑ k, F k e) ≤ b e + y e) ∧
        (∀ k, incidenceMulVec (F k) = demandSupply D k) := by
  simp only [mccfFeasible_iff, incidenceMulVec_eq_demandSupply_iff]

/-- Objective function of `MCCF`: total routing cost `∑ k, ⟨c, F k⟩` plus rental penalty
`⟨cₐ, y⟩`. -/
def mccfCost (c cₐ : Assignment Q ℝ) (F : κ → Assignment Q ℝ) (y : Assignment Q ℝ) : ℝ :=
  (∑ k, assignmentCost c (F k)) + assignmentCost cₐ y

/-- Definitional unfolding of `mccfCost`. -/
theorem mccfCost_def (c cₐ : Assignment Q ℝ) (F : κ → Assignment Q ℝ) (y : Assignment Q ℝ) :
    mccfCost c cₐ F y = (∑ k, assignmentCost c (F k)) + assignmentCost cₐ y := by
  rfl

/-- Equivalence with the aggregate flow vector formulation `c^T (F 1) + cₐ^T y`. -/
theorem mccfCost_eq_assignmentCost_totalArcFlow (c cₐ : Assignment Q ℝ)
    (F : κ → Assignment Q ℝ) (y : Assignment Q ℝ) :
    mccfCost c cₐ F y = assignmentCost c (totalArcFlow F) + assignmentCost cₐ y := by
  rw [mccfCost_def]
  congr 1
  simp only [assignmentCost_def, totalArcFlow_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Finset.sum_comm]

/-- Specialization of `MccfFeasible` to zero rental penalty (`y = 0`), recovering the unpenalized
multi-commodity LP constraints `F 1 ≤ b` and `excessAt (F k) = d k`. -/
theorem mccfFeasible_zero_penalty_iff (d : κ → V → ℝ) (b : Assignment Q ℝ)
    (F : κ → Assignment Q ℝ) :
    MccfFeasible Q d b F 0 ↔
      (∀ k u v (e : Q u v), 0 ≤ F k e) ∧
        (∀ u v (e : Q u v), (∑ k, F k e) ≤ b e) ∧
        (∀ k v, excessAt (F k) v = d k v) := by
  simp [mccfFeasible_iff]

/-- With zero rental penalty `y = 0`, `mccfCost` reduces to `∑ k, assignmentCost c (F k)`. -/
@[simp, grind =]
theorem mccfCost_zero_penalty (c cₐ : Assignment Q ℝ) (F : κ → Assignment Q ℝ) :
    mccfCost c cₐ F 0 = ∑ k, assignmentCost c (F k) := by
  simp [mccfCost_def]

/-- Nonnegativity of `mccfCost` for nonnegative costs, flows, and penalties. -/
theorem mccfCost_nonneg {c cₐ : Assignment Q ℝ} (hc : 0 ≤ c) (hcₐ : 0 ≤ cₐ)
    {F : κ → Assignment Q ℝ} (hF : ∀ k u v (e : Q u v), 0 ≤ F k e)
    {y : Assignment Q ℝ} (hy : ∀ u v (e : Q u v), 0 ≤ y e) :
    0 ≤ mccfCost c cₐ F y := by
  rw [mccfCost_def]
  refine add_nonneg (Finset.sum_nonneg fun k _ ↦ ?_) ?_
  · refine Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦
      Finset.sum_nonneg fun e _ ↦ ?_
    exact mul_nonneg (hF k u v e) (hc u v e)
  · refine Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦
      Finset.sum_nonneg fun e _ ↦ ?_
    exact mul_nonneg (hy u v e) (hcₐ u v e)

/-- A single-commodity `TauCeti.ExcessFlow.IsMinCost` minimizes `mccfCost` for fixed rental
penalty `y`. -/
theorem mccfCost_le_of_excessFlow_isMinCost {c cₐ : Assignment Q ℝ} {d : V → ℝ}
    {b y : Assignment Q ℝ} (f : ExcessFlow 0 (b + y) d) (hf : ExcessFlow.IsMinCost c f)
    {g : Assignment Q ℝ} (hg : MccfFeasible Q (fun _ : Unit ↦ d) b (fun _ ↦ g) y) :
    mccfCost c cₐ (fun _ : Unit ↦ f.val) y ≤ mccfCost c cₐ (fun _ : Unit ↦ g) y := by
  rw [mccfCost_def, mccfCost_def]
  obtain ⟨-, -, hEF⟩ := (mccfFeasible_iff_excessFlow (fun _ : Unit ↦ d) b (fun _ ↦ g) y).mp hg
  obtain ⟨g', hg'⟩ := hEF ()
  have hcost := (ExcessFlow.isMinCost_iff.mp hf) g'
  rw [hg'] at hcost
  simpa only [Finset.univ_unique, Finset.sum_singleton] using add_le_add hcost le_rfl

variable (Q)

/-- Optimal objective value of `MCCF` as the infimum of `mccfCost` over feasible `(F, y)`. -/
noncomputable def mccfOptCost (c cₐ : Assignment Q ℝ) (d : κ → V → ℝ)
    (b : Assignment Q ℝ) : ℝ :=
  sInf { r : ℝ | ∃ F y, MccfFeasible Q d b F y ∧ mccfCost c cₐ F y = r }

/-- Definitional unfolding of `mccfOptCost`. -/
theorem mccfOptCost_def (c cₐ : Assignment Q ℝ) (d : κ → V → ℝ)
    (b : Assignment Q ℝ) :
    mccfOptCost Q c cₐ d b =
      sInf { r : ℝ | ∃ F y, MccfFeasible Q d b F y ∧ mccfCost c cₐ F y = r } := by
  rfl

variable {Q}

/-- Whenever demands `d` are feasible on the uncapacitated network, penalized `MCCF` is feasible
for any capacity `b : Assignment Q ℝ` by choosing `y e = max ((∑ k, F k e) - b e) 0`. -/
theorem mccfFeasible_nonempty {d : κ → V → ℝ}
    (huncap : ∃ F : κ → Assignment Q ℝ,
      (∀ k u v (e : Q u v), 0 ≤ F k e) ∧ (∀ k v, excessAt (F k) v = d k v))
    (b : Assignment Q ℝ) :
    ∃ F y, MccfFeasible Q d b F y := by
  obtain ⟨F, hF0, hFex⟩ := huncap
  let y : Assignment Q ℝ := fun _ _ e ↦ max ((∑ k, F k e) - b e) 0
  refine ⟨F, y, hF0, fun u v e ↦ le_max_right _ _, fun u v e ↦ ?_, hFex⟩
  have h : (∑ k, F k e) - b e ≤ y e := le_max_left _ _
  linarith

/-- For nonnegative flow and penalty costs `0 ≤ c` and `0 ≤ cₐ`, the feasible objective set of
`MCCF` is bounded below by `0`. -/
theorem bddBelow_mccfCost {c cₐ : Assignment Q ℝ} (hc : 0 ≤ c) (hcₐ : 0 ≤ cₐ)
    (d : κ → V → ℝ) (b : Assignment Q ℝ) :
    BddBelow { r : ℝ | ∃ F y, MccfFeasible Q d b F y ∧ mccfCost c cₐ F y = r } := by
  refine ⟨0, ?_⟩
  rintro r ⟨F, y, ⟨hF, hy, -, -⟩, rfl⟩
  exact mccfCost_nonneg hc hcₐ hF hy

/-- `mccfOptCost` is nonnegative when `0 ≤ c` and `0 ≤ cₐ`. -/
theorem mccfOptCost_nonneg {c cₐ : Assignment Q ℝ} (hc : 0 ≤ c) (hcₐ : 0 ≤ cₐ)
    (d : κ → V → ℝ) (b : Assignment Q ℝ) :
    0 ≤ mccfOptCost Q c cₐ d b := by
  by_cases hne :
      ({ r : ℝ | ∃ F y, MccfFeasible Q d b F y ∧ mccfCost c cₐ F y = r }).Nonempty
  · refine le_csInf hne ?_
    rintro r ⟨F, y, ⟨hF, hy, -, -⟩, rfl⟩
    exact mccfCost_nonneg hc hcₐ hF hy
  · rw [mccfOptCost_def, Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

/-- Any feasible `(F, y)` bounds `mccfOptCost` from above when `0 ≤ c` and `0 ≤ cₐ`. -/
theorem mccfOptCost_le_mccfCost {c cₐ : Assignment Q ℝ} (hc : 0 ≤ c) (hcₐ : 0 ≤ cₐ)
    {d : κ → V → ℝ} {b : Assignment Q ℝ} {F : κ → Assignment Q ℝ} {y : Assignment Q ℝ}
    (h : MccfFeasible Q d b F y) :
    mccfOptCost Q c cₐ d b ≤ mccfCost c cₐ F y :=
  csInf_le (bddBelow_mccfCost hc hcₐ d b) ⟨F, y, h, rfl⟩

/-- Feasibility of `MCCF` is monotone in edge capacities `b`. -/
theorem mccfFeasible_mono {d : κ → V → ℝ} {b b' : Assignment Q ℝ} (hb : b ≤ b')
    {F : κ → Assignment Q ℝ} {y : Assignment Q ℝ} (h : MccfFeasible Q d b F y) :
    MccfFeasible Q d b' F y := by
  rcases h with ⟨hF, hy, hcap, hex⟩
  exact ⟨hF, hy, fun u v e ↦ (hcap u v e).trans (add_le_add (hb u v e) le_rfl), hex⟩

/-- **Antitone monotonicity** of `mccfOptCost`: increasing capacities `b ≤ b'` never increases
the optimal `MCCF` cost when `0 ≤ c` and `0 ≤ cₐ`. -/
theorem mccfOptCost_antitone {c cₐ : Assignment Q ℝ} (hc : 0 ≤ c) (hcₐ : 0 ≤ cₐ)
    (d : κ → V → ℝ) {b b' : Assignment Q ℝ} (hb : b ≤ b') :
    mccfOptCost Q c cₐ d b' ≤ mccfOptCost Q c cₐ d b := by
  by_cases hne :
      ({ r : ℝ | ∃ F y, MccfFeasible Q d b F y ∧ mccfCost c cₐ F y = r }).Nonempty
  · refine csInf_le_csInf (bddBelow_mccfCost hc hcₐ d b') hne ?_
    rintro r ⟨F, y, hfeas, rfl⟩
    exact ⟨F, y, mccfFeasible_mono hb hfeas, rfl⟩
  · have hne' :
        ¬ ({ r : ℝ | ∃ F y, MccfFeasible Q d b' F y ∧ mccfCost c cₐ F y = r }).Nonempty := by
      rintro ⟨r, F, y, ⟨hF, -, -, hex⟩, rfl⟩
      obtain ⟨F', y', hfeas'⟩ := mccfFeasible_nonempty ⟨F, hF, hex⟩ b
      exact hne ⟨mccfCost c cₐ F' y', F', y', hfeas', rfl⟩
    rw [mccfOptCost_def (b := b), mccfOptCost_def (b := b'),
      Set.not_nonempty_iff_eq_empty.mp hne, Set.not_nonempty_iff_eq_empty.mp hne',
      Real.sInf_empty]

/-- One-sided Lipschitz perturbation bound for `mccfOptCost` with respect to capacities `b`. -/
theorem mccfOptCost_sub_le {c cₐ : Assignment Q ℝ} (hc : 0 ≤ c) (hcₐ : 0 ≤ cₐ)
    (d : κ → V → ℝ) (b b' : Assignment Q ℝ) :
    mccfOptCost Q c cₐ d b - mccfOptCost Q c cₐ d b' ≤
      ∑ u, ∑ v, ∑ e : Q u v, max (cₐ e) 0 * |b e - b' e| := by
  have hrhs : 0 ≤ ∑ u, ∑ v, ∑ e : Q u v, max (cₐ e) 0 * |b e - b' e| :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (le_max_right _ _) (abs_nonneg _)
  by_cases hne :
      ({ r : ℝ | ∃ F y, MccfFeasible Q d b' F y ∧ mccfCost c cₐ F y = r }).Nonempty
  · rw [sub_le_iff_le_add, add_comm]
    have hle :
        mccfOptCost Q c cₐ d b - ∑ u, ∑ v, ∑ e : Q u v, max (cₐ e) 0 * |b e - b' e| ≤
          mccfOptCost Q c cₐ d b' := by
      refine le_csInf hne ?_
      rintro r ⟨F, y, ⟨hF, hy, hcap, hex⟩, rfl⟩
      let δ : Assignment Q ℝ := fun _ _ e ↦ max (b' e - b e) 0
      let y' : Assignment Q ℝ := y + δ
      have hy' : ∀ u v (e : Q u v), 0 ≤ y' e :=
        fun u v e ↦ add_nonneg (hy u v e) (le_max_right _ _)
      have hfeas' : MccfFeasible Q d b F y' := by
        refine ⟨hF, hy', fun u v e ↦ ?_, hex⟩
        have hδ : b' e - b e ≤ δ e := le_max_left _ _
        have hcap_e := hcap u v e
        change ∑ k, F k e ≤ b e + (y e + δ e)
        linarith
      have hopt : mccfOptCost Q c cₐ d b ≤ mccfCost c cₐ F y' :=
        mccfOptCost_le_mccfCost hc hcₐ hfeas'
      have hcost_diff :
          mccfCost c cₐ F y' - mccfCost c cₐ F y ≤
            ∑ u, ∑ v, ∑ e : Q u v, max (cₐ e) 0 * |b e - b' e| := by
        rw [mccfCost_def, mccfCost_def]
        have hy_add :
            assignmentCost cₐ y' - assignmentCost cₐ y = assignmentCost cₐ δ := by
          rw [← assignmentCost_sub_right]
          congr 1
          ext u v e
          simp [y']
        have hlin :
            (∑ k, assignmentCost c (F k)) + assignmentCost cₐ y' -
              ((∑ k, assignmentCost c (F k)) + assignmentCost cₐ y) = assignmentCost cₐ δ := by
          linarith
        rw [hlin, assignmentCost_def]
        refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦
          Finset.sum_le_sum fun e _ ↦ ?_
        have hδabs : δ e ≤ |b e - b' e| := by
          rw [abs_sub_comm]
          exact max_le (le_abs_self _) (abs_nonneg _)
        have hca0 : (0 : ℝ) ≤ cₐ e := hcₐ u v e
        rw [smul_eq_mul]
        calc
          δ e * cₐ e = cₐ e * δ e := mul_comm _ _
          _ = max (cₐ e) 0 * δ e := by rw [max_eq_left hca0]
          _ ≤ max (cₐ e) 0 * |b e - b' e| := mul_le_mul_of_nonneg_left hδabs (le_max_right _ _)
      linarith
    linarith
  · have hne_b :
        ¬ ({ r : ℝ | ∃ F y, MccfFeasible Q d b F y ∧ mccfCost c cₐ F y = r }).Nonempty := by
      rintro ⟨r, F, y, ⟨hF, -, -, hex⟩, rfl⟩
      obtain ⟨F', y', hfeas'⟩ := mccfFeasible_nonempty ⟨F, hF, hex⟩ b'
      exact hne ⟨mccfCost c cₐ F' y', F', y', hfeas', rfl⟩
    rw [mccfOptCost_def (b := b), mccfOptCost_def (b := b'),
      Set.not_nonempty_iff_eq_empty.mp hne, Set.not_nonempty_iff_eq_empty.mp hne_b,
      Real.sInf_empty, sub_self]
    exact hrhs

/-- **Lipschitz continuity** of `mccfOptCost` in edge capacities `b`. -/
theorem abs_mccfOptCost_sub_le {c cₐ : Assignment Q ℝ} (hc : 0 ≤ c) (hcₐ : 0 ≤ cₐ)
    (d : κ → V → ℝ) (b b' : Assignment Q ℝ) :
    |mccfOptCost Q c cₐ d b - mccfOptCost Q c cₐ d b'| ≤
      ∑ u, ∑ v, ∑ e : Q u v, max (cₐ e) 0 * |b e - b' e| := by
  refine abs_sub_le_iff.mpr ⟨mccfOptCost_sub_le hc hcₐ d b b', ?_⟩
  have hsymm :
      (∑ u, ∑ v, ∑ e : Q u v, max (cₐ e) 0 * |b' e - b e|) =
        ∑ u, ∑ v, ∑ e : Q u v, max (cₐ e) 0 * |b e - b' e| := by
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦
      Finset.sum_congr rfl fun e _ ↦ by rw [abs_sub_comm]
  exact (mccfOptCost_sub_le hc hcₐ d b' b).trans_eq hsymm

/-- Global Lipschitz continuity of `mccfOptCost` on `PiLp 1` with constant `‖cₐ‖_∞`. -/
theorem lipschitzWith_mccfOptCost_piLp1 {c cₐ : Assignment Q ℝ} (hc : 0 ≤ c) (hcₐ : 0 ≤ cₐ)
    (d : κ → V → ℝ) :
    LipschitzWith (Finset.univ.sup fun a : Σ u v, Q u v ↦ (cₐ a.2.2).toNNReal)
      (fun x : PiLp 1 (fun _ : Σ u v, Q u v ↦ ℝ) ↦
        mccfOptCost Q c cₐ d (lpToAssignment x)) := by
  let K : ℝ≥0 := Finset.univ.sup fun a : Σ u v, Q u v ↦ (cₐ a.2.2).toNNReal
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, PiLp.dist_eq_of_L1]
  simp only [Fintype.sum_sigma, Finset.mul_sum, Real.dist_eq]
  refine (abs_mccfOptCost_sub_le hc hcₐ d (lpToAssignment x) (lpToAssignment y)).trans ?_
  refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦
    Finset.sum_le_sum fun e _ ↦ ?_
  have hca_nonneg : 0 ≤ cₐ e := hcₐ u v e
  have hmax : max (cₐ e) 0 = cₐ e := max_eq_left hca_nonneg
  have hle_K : cₐ e ≤ (K : ℝ) := by
    have hnn : (cₐ e).toNNReal ≤ K :=
      Finset.le_sup (f := fun a : Σ u v, Q u v ↦ (cₐ a.2.2).toNNReal)
        (Finset.mem_univ (⟨u, v, e⟩ : Σ u v, Q u v))
    calc
      cₐ e = ((cₐ e).toNNReal : ℝ) := (Real.coe_toNNReal _ hca_nonneg).symm
      _ ≤ (K : ℝ) := NNReal.coe_le_coe.mpr hnn
  rw [hmax, lpToAssignment_apply, lpToAssignment_apply]
  exact mul_le_mul_of_nonneg_right hle_K (abs_nonneg _)

/-- Global Lipschitz continuity of `mccfOptCost` on `EuclideanSpace ℝ` with constant `‖cₐ‖₂`. -/
theorem lipschitzWith_mccfOptCost_euclidean {c cₐ : Assignment Q ℝ} (hc : 0 ≤ c) (hcₐ : 0 ≤ cₐ)
    (d : κ → V → ℝ) :
    LipschitzWith ‖assignmentToLp 2 cₐ‖₊
      (fun x : EuclideanSpace ℝ (Σ u v, Q u v) ↦
        mccfOptCost Q c cₐ d (lpToAssignment x)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, coe_nnNorm, norm_assignmentToLp_two]
  have h1 := abs_mccfOptCost_sub_le hc hcₐ d (lpToAssignment x) (lpToAssignment y)
  have h2 :
      (∑ u, ∑ v, ∑ e : Q u v, max (cₐ e) 0 * |lpToAssignment x e - lpToAssignment y e|) =
        ∑ a : Σ u v, Q u v, cₐ a.2.2 * |x a - y a| := by
    simp only [Fintype.sum_sigma, lpToAssignment_apply]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦
      Finset.sum_congr rfl fun e _ ↦ ?_
    have hca0 : (0 : ℝ) ≤ cₐ e := hcₐ u v e
    rw [max_eq_left hca0]
  have hcs :
      (∑ a : Σ u v, Q u v, cₐ a.2.2 * |x a - y a|) ^ 2 ≤
        (∑ a : Σ u v, Q u v, (cₐ a.2.2) ^ 2) * dist x y ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq]
    simpa only [Real.dist_eq, sq_abs] using
      sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
        (f := fun a : Σ u v, Q u v ↦ cₐ a.2.2) (g := fun a : Σ u v, Q u v ↦ |x a - y a|)
  have h3 :
      ∑ a : Σ u v, Q u v, cₐ a.2.2 * |x a - y a| ≤
        √(∑ u, ∑ v, ∑ e : Q u v, (cₐ e) ^ 2) * dist x y := by
    have hsq_eq : (∑ a : Σ u v, Q u v, (cₐ a.2.2) ^ 2) = ∑ u, ∑ v, ∑ e : Q u v, (cₐ e) ^ 2 := by
      simp only [Fintype.sum_sigma]
    rw [← hsq_eq]
    calc
      ∑ a : Σ u v, Q u v, cₐ a.2.2 * |x a - y a|
        ≤ √((∑ a : Σ u v, Q u v, (cₐ a.2.2) ^ 2) * dist x y ^ 2) :=
            Real.le_sqrt_of_sq_le hcs
      _ = √(∑ a : Σ u v, Q u v, (cₐ a.2.2) ^ 2) * dist x y := by
            rw [Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Real.sqrt_sq dist_nonneg]
  exact h1.trans (h2 ▸ h3)

end Mccf

end Papers.arxiv_2410_03023
