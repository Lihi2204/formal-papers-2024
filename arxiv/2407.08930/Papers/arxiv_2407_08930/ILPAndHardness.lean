module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debasmita Bhoumik, Ritajit Majumdar,
   Susmita Sur-Kolay, "Resource-aware scheduling of multiple quantum circuits on a hardware
   device", arXiv:2407.08930, https://arxiv.org/abs/2407.08930. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.BinPacking.Basic
public import CslibFrontier.Computability.Complexity.Problems.IndependentSet
public import CslibFrontier.Computability.Complexity.Problems.Partition
public import CslibFrontier.Computability.PCP.Approximation.BinPacking
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2407_08930.Overlap
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# ILP Formulation, Disjoint-Circuit Marginalization, and NP-Hardness (Section 3.2)

This module formalizes Section 3.2 (and the mirrored-circuit identity in Section 5) of
*Resource-aware scheduling of multiple quantum circuits on a hardware device* (`arXiv:2407.08930`,
`main.tex`):

- **ILP formulation (`main.tex:223-297`)**:
  - `ilp_constraint2_literal_counterexample`: concrete counterexample on `P₃` showing that literal
    `eq:constraint2` (`main.tex:270`) rejects a valid non-overlapping parallel placement whenever
    an unscheduled circuit's layout overlaps two scheduled circuits.
  - `satisfiesILPPairwise_iff_satisfiesILPBigM` and `satisfiesILPPairwise_iff_isClique`: exact
    equivalence between the repaired pairwise ILP, the big-M linearized ILP, valid parallel batch
    placements, and cliques in `compatibilityGraph`.
  - `ilpObjective_le_zero`, `ilpObjective_neg_of_strict_score`,
    `ilpObjective_without_subtraction_nonneg`, and `ilpObjective_trades_off_cardinality_vs_noise`:
    properties of `eq:obj` (`main.tex:281-287`) and clarification of `main.tex:294`.
- **Outcome marginalization (`main.tex:298-302`) and mirrored circuits (`main.tex:477`)**:
  - `marginalDist_prodBitstringDist`: exact marginalization of a product distribution over
    disjoint quantum circuits recovers each circuit's individual distribution without information
    loss.
  - `mirrored_unitary_apply`: for any unitary `U`, `(U† U) |ψ⟩ = |ψ⟩`, so a mirrored circuit
    starting from `|0⟩^{⊗n}` returns `|0⟩^{⊗n}` with unit probability.
- **NP-Hardness (`main.tex:303-307, 373`)**:
  - `BinPackingDecision_npHard`: polynomial-time reduction from `Cslib.Complexity.Partition` to
    `BinPackingDecision` (`Cslib.Algorithms.Lean.BinPacking.IsPacking`).
  - `NoiseAwareIDS_npHard`: polynomial-time reduction from `BinPackingDecision` to
    `NoiseAwareIDS` (batch minimization with hardware qubit capacity and pairwise `b`-overlap
    conflicts), matching Section 3.2.2 (`main.tex:304-306`).
  - `exists_hardwareBatchSchedule_iff_binPacking`: exact combinatorial equivalence between bin
    packing and concrete `m`-qubit hardware-graph layout batch scheduling.
  - `HardwareSingleBatch_npHard`: polynomial-time reduction from `Cslib.Complexity.IndependentSet`
    proving NP-hardness of explicit hardware-graph single-batch non-overlapping layout scheduling.

All declarations live in `namespace Papers.arxiv_2407_08930` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2407_08930

open Cslib.Complexity Cslib.Algorithms.Lean.BinPacking Turing.MultiTapeTM ComputableInPolyTime
open scoped List Matrix

section ILPFormulation

variable {V C L : Type*}

/-- Every solution satisfying literal `eq:constraint2` (`main.tex:270`) satisfies the repaired
pairwise ILP constraints. -/
theorem satisfiesILPLiteral_implies_satisfiesILPPairwise [Fintype C] [Fintype L]
    {inst : SchedulingInstance V C L} {x : C → L → ℕ} (h : SatisfiesILPLiteral inst x) :
    SatisfiesILPPairwise inst x where
  binary := h.binary
  feasible_only := h.feasible_only
  at_most_one := h.at_most_one
  no_overlap := fun i j k l hik hov ↦ by
    by_cases hj : j ∈ inst.feasible i
    · by_cases hl : l ∈ inst.feasible k
      · have hle := le_ilpOverlapSum hik.symm hl hov (x := x)
        have hlit := h.overlap_literal i j hj
        omega
      · have hxkl : x k l = 0 := h.feasible_only k l hl
        rcases h.binary i j with h0 | h1 <;> omega
    · have hxij : x i j = 0 := h.feasible_only i j hj
      rcases h.binary k l with h0 | h1 <;> omega

/-- **Equivalence of repaired pairwise ILP and big-M linearized ILP (`eq:constraint2` repair)**:
a binary assignment `x` satisfies pairwise non-overlap iff it satisfies the big-M constraint
`|C| · x_{ij} + ∑_{k ≠ i} ∑_{l ∈ L_k, j ∩_b l ≠ ∅} x_{kl} ≤ |C|`. -/
theorem satisfiesILPPairwise_iff_satisfiesILPBigM [Fintype C] [Fintype L]
    {inst : SchedulingInstance V C L} {x : C → L → ℕ} :
    SatisfiesILPPairwise inst x ↔ SatisfiesILPBigM inst x := by
  constructor
  · intro h
    refine ⟨h.binary, h.feasible_only, h.at_most_one, fun i j _ ↦ ?_⟩
    rcases h.binary i j with h0 | h1
    · rw [h0, mul_zero, zero_add]
      exact ilpOverlapSum_le_card h.at_most_one i j
    · rw [h1, mul_one]
      have hzero : ilpOverlapSum inst x i j = 0 := by
        rw [ilpOverlapSum_eq_zero_iff]
        intro k hk l _ hov
        have hno := h.no_overlap i j k l hk.symm hov
        omega
      rw [hzero, add_zero]
  · intro h
    refine ⟨h.binary, h.feasible_only, h.at_most_one, fun i j k l hik hov ↦ ?_⟩
    by_cases hj : j ∈ inst.feasible i
    · by_cases hl : l ∈ inst.feasible k
      · rcases h.binary i j with h0 | h1
        · rcases h.binary k l with hk0 | hk1 <;> omega
        · have hbig := h.overlap_bigM i j hj
          rw [h1, mul_one] at hbig
          have hle := le_ilpOverlapSum hik.symm hl hov (x := x)
          omega
      · have hxkl : x k l = 0 := h.feasible_only k l hl
        rcases h.binary i j with h0 | h1 <;> omega
    · have hxij : x i j = 0 := h.feasible_only i j hj
      rcases h.binary k l with h0 | h1 <;> omega

/-- The set of compatibility-graph vertices selected by a binary ILP assignment `x`. -/
def scheduleOfILP {inst : SchedulingInstance V C L} (x : C → L → ℕ) :
    Set (CompatVertex inst) :=
  {v | x v.circuit v.layout = 1}

/-- The binary ILP indicator assignment corresponding to a vertex subset `S` of the compatibility
graph. -/
noncomputable def ilpOfSchedule {inst : SchedulingInstance V C L} (S : Set (CompatVertex inst))
    (i : C) (j : L) : ℕ := by
  classical
  exact if h : j ∈ inst.feasible i then if (⟨i, j, h⟩ : CompatVertex inst) ∈ S then 1 else 0 else 0

/-- **Bijection (ILP → Clique)**: every feasible solution of the repaired ILP defines a clique in
`compatibilityGraph inst` (and hence a valid simultaneous batch placement). -/
theorem isClique_scheduleOfILP [Fintype C] [Fintype L]
    {inst : SchedulingInstance V C L} {x : C → L → ℕ} (h : SatisfiesILPPairwise inst x) :
    (compatibilityGraph inst).IsClique (scheduleOfILP x) := by
  intro u hu v hv huv
  rw [compatibilityGraph_adj_iff]
  have hu1 : x u.circuit u.layout = 1 := hu
  have hv1 : x v.circuit v.layout = 1 := hv
  have hneq : u.circuit ≠ v.circuit := by
    intro hceq
    have hneqL : u.layout ≠ v.layout := fun hleq ↦ huv (CompatVertex.ext hceq hleq)
    have hsum := h.at_most_one u.circuit
    have hv1' : x u.circuit v.layout = 1 := by simpa [hceq] using hv1
    have h2 : x u.circuit u.layout + x u.circuit v.layout ≤ ∑ j : L, x u.circuit j := by
      classical
      have hpair : ({u.layout, v.layout} : Finset L) ⊆ Finset.univ := Finset.subset_univ _
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j ↦ x u.circuit j) hpair
        (fun _ _ _ ↦ Nat.zero_le _)
      simpa [Finset.sum_pair hneqL] using hsub
    omega
  refine ⟨hneq, ?_⟩
  rw [isBNonOverlapping_iff_not_hasBOverlap]
  intro hov
  have hno := h.no_overlap u.circuit u.layout v.circuit v.layout hneq hov
  omega

/-- **Bijection (Clique → ILP)**: every clique `S` in `compatibilityGraph inst` induces a
feasible solution `ilpOfSchedule S` of the repaired ILP (`SatisfiesILPPairwise`) whose recovered
vertex set equals `S`. -/
theorem satisfiesILPPairwise_ilpOfSchedule [Fintype C] [Fintype L]
    {inst : SchedulingInstance V C L} {S : Set (CompatVertex inst)}
    (hS : (compatibilityGraph inst).IsClique S) :
    SatisfiesILPPairwise inst (ilpOfSchedule S) ∧ scheduleOfILP (ilpOfSchedule S) = S := by
  classical
  have hbin : ∀ i j, ilpOfSchedule S i j = 0 ∨ ilpOfSchedule S i j = 1 := fun i j ↦ by
    unfold ilpOfSchedule
    split_ifs <;> simp
  have hfeas : ∀ i j, j ∉ inst.feasible i → ilpOfSchedule S i j = 0 := fun i j hj ↦ by
    unfold ilpOfSchedule
    simp [hj]
  have hmem_of_eq_one : ∀ {i j}, ilpOfSchedule S i j = 1 →
      ∃ hf : j ∈ inst.feasible i, (⟨i, j, hf⟩ : CompatVertex inst) ∈ S := by
    intro i j h1
    unfold ilpOfSchedule at h1
    split_ifs at h1 with hf hmem
    exact ⟨hf, hmem⟩
  have hat1 : ∀ i, ∑ j : L, ilpOfSchedule S i j ≤ 1 := fun i ↦ by
    by_cases hex : ∃ j, ilpOfSchedule S i j = 1
    · obtain ⟨j₀, hj₀⟩ := hex
      obtain ⟨hf₀, hmem₀⟩ := hmem_of_eq_one hj₀
      have huniq : ∀ j, j ≠ j₀ → ilpOfSchedule S i j = 0 := fun j hj ↦ by
        rcases hbin i j with h0 | h1
        · exact h0
        · exfalso
          obtain ⟨hf, hmem⟩ := hmem_of_eq_one h1
          have hne : (⟨i, j, hf⟩ : CompatVertex inst) ≠ ⟨i, j₀, hf₀⟩ :=
            fun heq ↦ hj (congrArg CompatVertex.layout heq)
          exact (compatibilityGraph_adj_iff.1 (hS hmem hmem₀ hne)).1 rfl
      have hsum : ∑ j : L, ilpOfSchedule S i j = ilpOfSchedule S i j₀ := by
        refine Finset.sum_eq_single j₀ (fun j _ hj ↦ huniq j hj)
          (fun h ↦ absurd (Finset.mem_univ _) h)
      rw [hsum, hj₀]
    · push Not at hex
      have hzero : ∀ j, ilpOfSchedule S i j = 0 := fun j ↦
        (hbin i j).resolve_right (hex j)
      simp [hzero]
  have hnoov : ∀ i j k l, i ≠ k →
      HasBOverlap inst.hardware inst.buffer (inst.qubits j : Set V) (inst.qubits l : Set V) →
      ilpOfSchedule S i j + ilpOfSchedule S k l ≤ 1 := fun i j k l hik hov ↦ by
    rcases hbin i j with h0 | h1
    · rcases hbin k l with hk0 | hk1 <;> omega
    · rcases hbin k l with hk0 | hk1
      · omega
      · exfalso
        obtain ⟨hfi, hmi⟩ := hmem_of_eq_one h1
        obtain ⟨hfk, hmk⟩ := hmem_of_eq_one hk1
        have hne : (⟨i, j, hfi⟩ : CompatVertex inst) ≠ ⟨k, l, hfk⟩ :=
          fun heq ↦ hik (congrArg CompatVertex.circuit heq)
        have hadj := (compatibilityGraph_adj_iff.1 (hS hmi hmk hne)).2
        exact isBNonOverlapping_iff_not_hasBOverlap.1 hadj hov
  refine ⟨⟨hbin, hfeas, hat1, hnoov⟩, ?_⟩
  ext v
  simp only [scheduleOfILP, Set.mem_ofPred_eq, ilpOfSchedule, v.mem_feasible, ↓reduceDIte]
  split_ifs with hv <;> simp [hv]

/-- **Counterexample to literal `eq:constraint2` (`main.tex:270`)**:
On `P₃` (`0 - 1 - 2`) with buffer `b = 1`, 3 circuits `Fin 3`, and layouts
`L = {{0}, {2}, {0, 1, 2}}`, scheduling circuit 1 on `{0}` and circuit 2 on `{2}` (leaving
circuit 0 unscheduled) is a valid `1`-non-overlapping parallel placement (`SatisfiesILPPairwise`
and `SatisfiesILPBigM`), yet violates literal `eq:constraint2` at `(i = 0, j = {0, 1, 2})`
because `0 + 1 + 1 = 2 > 1`. -/
theorem ilp_constraint2_literal_counterexample :
    ∃ (inst : SchedulingInstance (Fin 3) (Fin 3) (Fin 3)) (x : Fin 3 → Fin 3 → ℕ),
      SatisfiesILPPairwise inst x ∧
      SatisfiesILPBigM inst x ∧
      ¬ SatisfiesILPLiteral inst x := by
  let qbs : Fin 3 → Finset (Fin 3)
    | ⟨0, _⟩ => {0}
    | ⟨1, _⟩ => {2}
    | ⟨2, _⟩ => {0, 1, 2}
  let inst : SchedulingInstance (Fin 3) (Fin 3) (Fin 3) :=
    { hardware := pathGraph 3
      buffer := 1
      qubits := qbs
      feasible := fun _ ↦ Finset.univ
      score := fun _ _ ↦ 0
      normArea := fun _ ↦ 1
      score_nonneg := fun _ _ ↦ le_rfl
      score_le_one := fun _ _ ↦ zero_le_one
      normArea_pos := fun _ ↦ zero_lt_one
      normArea_le_one := fun _ ↦ le_rfl }
  let x : Fin 3 → Fin 3 → ℕ := fun i j ↦
    if (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 1) then 1 else 0
  have hpair : SatisfiesILPPairwise inst x := by
    refine ⟨fun i j ↦ by simp only [x]; split_ifs <;> simp,
      fun i j hj ↦ absurd (Finset.mem_univ j) hj,
      fun i ↦ ?_, fun i j k l hik hov ↦ ?_⟩
    · fin_cases i <;> decide
    · by_contra hgt
      have h1 : x i j = 1 := by
        have hbi : x i j = 0 ∨ x i j = 1 := by simp only [x]; split_ifs <;> simp
        have hbk : x k l = 0 ∨ x k l = 1 := by simp only [x]; split_ifs <;> simp
        omega
      have h2 : x k l = 1 := by
        have hbi : x i j = 0 ∨ x i j = 1 := by simp only [x]; split_ifs <;> simp
        have hbk : x k l = 0 ∨ x k l = 1 := by simp only [x]; split_ifs <;> simp
        omega
      have hij : (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 1) := by
        simp only [x] at h1
        split_ifs at h1 with h
        exact h
      have hkl : (k = 1 ∧ l = 0) ∨ (k = 2 ∧ l = 1) := by
        simp only [x] at h2
        split_ifs at h2 with h
        exact h
      have hno02 : ¬ HasBOverlap (pathGraph 3) 1 ({0} : Set (Fin 3)) ({2} : Set (Fin 3)) := by
        rw [hasBOverlap_iff]
        rintro ⟨a, ha, b, hb, hd⟩
        rw [Set.mem_singleton_iff] at ha hb
        subst ha hb
        have hne : (0 : Fin 3) ≠ 2 := by decide
        have hpos := SimpleGraph.edist_pos_of_ne (G := pathGraph 3) hne
        have hge : (1 : ℕ∞) ≤ (pathGraph 3).edist 0 2 := Order.one_le_iff_pos.2 hpos
        exact not_lt_of_ge hge hd
      rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hkl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hik rfl
      · exact hno02 (by simpa [inst, qbs] using hov)
      · exact hno02 (by simpa [inst, qbs] using hov.symm)
      · exact hik rfl
  refine ⟨inst, x, hpair, satisfiesILPPairwise_iff_satisfiesILPBigM.1 hpair, fun hlit ↦ ?_⟩
  have hcon := hlit.overlap_literal 0 2 (Finset.mem_univ 2)
  have hov20 : HasBOverlap inst.hardware inst.buffer
      (inst.qubits 2 : Set (Fin 3)) (inst.qubits 0 : Set (Fin 3)) := by
    rw [hasBOverlap_iff]
    refine ⟨0, by simp [inst, qbs], 0, by simp [inst, qbs], ?_⟩
    rw [SimpleGraph.edist_self]
    exact zero_lt_one
  have hov21 : HasBOverlap inst.hardware inst.buffer
      (inst.qubits 2 : Set (Fin 3)) (inst.qubits 1 : Set (Fin 3)) := by
    rw [hasBOverlap_iff]
    refine ⟨2, by simp [inst, qbs], 2, by simp [inst, qbs], ?_⟩
    rw [SimpleGraph.edist_self]
    exact zero_lt_one
  have hsum2 : 2 ≤ ilpOverlapSum inst x 0 2 := by
    have hadd := add_le_ilpOverlapSum (x := x) (i := 0) (k₁ := 1) (k₂ := 2) (j := 2)
      (l₁ := 0) (l₂ := 1) (by decide) (by decide) (by decide)
      (Finset.mem_univ 0) (Finset.mem_univ 1) hov20 hov21
    simpa [x] using hadd
  omega

/-- Because `0 ≤ q_{ij} ≤ 1` and `0 < A_i ≤ 1`, every feasible indicator assignment has
nonpositive ILP objective (`eq:obj`, `main.tex:281-287`). -/
theorem ilpObjective_le_zero [Fintype C] [Fintype L]
    (inst : SchedulingInstance V C L) (x : C → L → ℕ) :
    ilpObjective inst x ≤ 0 := by
  rw [ilpObjective_eq_sum_sub_one]
  refine Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun j _ ↦ ?_
  have hprod : inst.score i j * inst.normArea i ≤ 1 := by
    have := mul_le_mul (inst.score_le_one i j) (inst.normArea_le_one i)
      (le_of_lt (inst.normArea_pos i)) zero_le_one
    linarith
  have hx : (0 : ℝ) ≤ (x i j : ℝ) := Nat.cast_nonneg _
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hx

/-- Scheduling no circuit attains objective `0` (`main.tex:287`). -/
theorem ilpObjective_zero [Fintype C] [Fintype L] (inst : SchedulingInstance V C L) :
    ilpObjective inst (fun _ _ ↦ 0) = 0 := by
  rw [ilpObjective_eq_sum_sub_one inst]
  simp

/-- Scheduling at least one circuit `(i₀, j₀)` with `q_{i₀, j₀} A_{i₀} < 1` makes the ILP
objective strictly negative (`main.tex:287`). -/
theorem ilpObjective_neg_of_strict [Fintype C] [Fintype L]
    (inst : SchedulingInstance V C L) (x : C → L → ℕ) {i₀ : C} {j₀ : L}
    (hx0 : 1 ≤ x i₀ j₀) (hstrict : inst.score i₀ j₀ * inst.normArea i₀ < 1) :
    ilpObjective inst x < 0 := by
  rw [ilpObjective_eq_sum_sub_one]
  have hterm_nonpos : ∀ i j, (inst.score i j * inst.normArea i - 1) * (x i j : ℝ) ≤ 0 := by
    intro i j
    have hprod : inst.score i j * inst.normArea i ≤ 1 := by
      have := mul_le_mul (inst.score_le_one i j) (inst.normArea_le_one i)
        (le_of_lt (inst.normArea_pos i)) zero_le_one
      linarith
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)
  have hinner_nonpos : ∀ i, ∑ j : L, (inst.score i j * inst.normArea i - 1) * (x i j : ℝ) ≤ 0 :=
    fun i ↦ Finset.sum_nonpos fun j _ ↦ hterm_nonpos i j
  have hstrict_term : (inst.score i₀ j₀ * inst.normArea i₀ - 1) * (x i₀ j₀ : ℝ) < 0 := by
    have hxpos : (0 : ℝ) < (x i₀ j₀ : ℝ) := by exact_mod_cast (by omega : 0 < x i₀ j₀)
    exact mul_neg_of_neg_of_pos (by linarith) hxpos
  have hinner_neg : ∑ j : L, (inst.score i₀ j * inst.normArea i₀ - 1) * (x i₀ j : ℝ) < 0 := by
    calc
      ∑ j : L, (inst.score i₀ j * inst.normArea i₀ - 1) * (x i₀ j : ℝ)
        ≤ (inst.score i₀ j₀ * inst.normArea i₀ - 1) * (x i₀ j₀ : ℝ) := by
          classical
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
          have hrest : ∑ j ∈ Finset.univ.erase j₀,
              (inst.score i₀ j * inst.normArea i₀ - 1) * (x i₀ j : ℝ) ≤ 0 :=
            Finset.sum_nonpos fun j _ ↦ hterm_nonpos i₀ j
          linarith
      _ < 0 := hstrict_term
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  have hrest : ∑ i ∈ Finset.univ.erase i₀,
      ∑ j : L, (inst.score i j * inst.normArea i - 1) * (x i j : ℝ) ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ hinner_nonpos i
  linarith

/-- Without the `- ∑ x_{ij}` term in `eq:obj`, the score-weighted objective is always `≥ 0`,
with global minimum `0` attained by scheduling no circuit (`main.tex:287`). -/
theorem ilpObjective_without_subtraction_nonneg [Fintype C] [Fintype L]
    (inst : SchedulingInstance V C L) (x : C → L → ℕ) :
    0 ≤ ∑ i : C, ∑ j : L, inst.score i j * inst.normArea i * (x i j : ℝ) := by
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  exact mul_nonneg (mul_nonneg (inst.score_nonneg i j) (le_of_lt (inst.normArea_pos i)))
    (Nat.cast_nonneg _)

/-- Clarification of `main.tex:294`: minimizing `eq:obj` balances fidelity against batch size
and does not strictly maximize batch cardinality — a single clean circuit (`q = 0, A = 1`,
objective `-1`) beats two noisy circuits (`q = 9/10, A = 1`, objective `-1/5`). -/
theorem ilpObjective_trades_off_cardinality_vs_noise :
    ∃ (inst : SchedulingInstance (Fin 2) (Fin 3) (Fin 2)) (x₁ x₂ : Fin 3 → Fin 2 → ℕ),
      SatisfiesILPPairwise inst x₁ ∧
      SatisfiesILPPairwise inst x₂ ∧
      (∑ i : Fin 3, ∑ j : Fin 2, x₁ i j) = 1 ∧
      (∑ i : Fin 3, ∑ j : Fin 2, x₂ i j) = 2 ∧
      ilpObjective inst x₁ < ilpObjective inst x₂ := by
  let qbs : Fin 2 → Finset (Fin 2)
    | ⟨0, _⟩ => {0}
    | ⟨1, _⟩ => {1}
  let scores : Fin 3 → Fin 2 → ℝ
    | ⟨0, _⟩, _ => 0
    | ⟨1, _⟩, _ => 9 / 10
    | ⟨2, _⟩, _ => 9 / 10
  let inst : SchedulingInstance (Fin 2) (Fin 3) (Fin 2) :=
    { hardware := pathGraph 2
      buffer := 1
      qubits := qbs
      feasible := fun _ ↦ Finset.univ
      score := scores
      normArea := fun _ ↦ 1
      score_nonneg := fun i j ↦ by fin_cases i <;> norm_num [scores]
      score_le_one := fun i j ↦ by fin_cases i <;> norm_num [scores]
      normArea_pos := fun _ ↦ zero_lt_one
      normArea_le_one := fun _ ↦ le_rfl }
  let x₁ : Fin 3 → Fin 2 → ℕ := fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  let x₂ : Fin 3 → Fin 2 → ℕ := fun i j ↦ if (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 1) then 1 else 0
  have hx1 : SatisfiesILPPairwise inst x₁ := by
    refine ⟨fun i j ↦ by simp only [x₁]; split_ifs <;> simp,
      fun i j hj ↦ absurd (Finset.mem_univ j) hj,
      fun i ↦ by fin_cases i <;> decide,
      fun i j k l hik _ ↦ ?_⟩
    fin_cases i <;> fin_cases k <;> fin_cases j <;> fin_cases l <;> simp_all [x₁]
  have hx2 : SatisfiesILPPairwise inst x₂ := by
    refine ⟨fun i j ↦ by simp only [x₂]; split_ifs <;> simp,
      fun i j hj ↦ absurd (Finset.mem_univ j) hj,
      fun i ↦ by fin_cases i <;> decide,
      fun i j k l hik hov ↦ ?_⟩
    have hno01 : ¬ HasBOverlap (pathGraph 2) 1 ({0} : Set (Fin 2)) ({1} : Set (Fin 2)) := by
      rw [hasBOverlap_iff]
      rintro ⟨a, ha, b, hb, hd⟩
      rw [Set.mem_singleton_iff] at ha hb
      subst ha hb
      have hadj : (pathGraph 2).Adj 0 1 := pathGraph_adj_iff.2 (Or.inl rfl)
      rw [SimpleGraph.edist_eq_one_iff_adj.2 hadj] at hd
      exact lt_irrefl _ hd
    by_contra hgt
    have hxij : x₂ i j = 1 := by
      have hbi : x₂ i j = 0 ∨ x₂ i j = 1 := by simp only [x₂]; split_ifs <;> simp
      have hbk : x₂ k l = 0 ∨ x₂ k l = 1 := by simp only [x₂]; split_ifs <;> simp
      omega
    have hxkl : x₂ k l = 1 := by
      have hbi : x₂ i j = 0 ∨ x₂ i j = 1 := by simp only [x₂]; split_ifs <;> simp
      have hbk : x₂ k l = 0 ∨ x₂ k l = 1 := by simp only [x₂]; split_ifs <;> simp
      omega
    have hij : (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 1) := by
      simp only [x₂] at hxij; split_ifs at hxij with h
      exact h
    have hkl : (k = 1 ∧ l = 0) ∨ (k = 2 ∧ l = 1) := by
      simp only [x₂] at hxkl; split_ifs at hxkl with h
      exact h
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hkl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hik rfl
    · exact hno01 (by simpa [inst, qbs] using hov)
    · exact hno01 (by simpa [inst, qbs] using hov.symm)
    · exact hik rfl
  refine ⟨inst, x₁, x₂, hx1, hx2, by decide, by decide, ?_⟩
  rw [ilpObjective_eq_sum_sub_one, ilpObjective_eq_sum_sub_one]
  simp only [Fin.sum_univ_three, Fin.sum_univ_two, inst, scores, x₁, x₂]
  norm_num

end ILPFormulation

section MarginalizationAndMirrored

/-- Joint product probability distribution over `r` disjoint quantum circuits executed
simultaneously on a hardware device (`main.tex:298-302`). -/
def prodBitstringDist {r : ℕ} {n : Fin r → ℕ}
    (p : ∀ i : Fin r, (Fin (n i) → Bool) → ℝ)
    (x : ∀ i : Fin r, Fin (n i) → Bool) : ℝ :=
  ∏ i : Fin r, p i (x i)

/-- Marginal probability distribution of circuit `i₀` obtained by summing the joint distribution
over all outcomes of the remaining `r - 1` circuits (`main.tex:299`). -/
def marginalDist {r : ℕ} {n : Fin r → ℕ}
    (P : (∀ i : Fin r, Fin (n i) → Bool) → ℝ) (i₀ : Fin r) (y : Fin (n i₀) → Bool) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x : ∀ i : Fin r, Fin (n i) → Bool ↦ x i₀ = y), P x

/-- **Marginalization of disjoint circuits (`main.tex:298-302`)**:
When `r` disjoint unentangled circuits with probability distributions `p i` (`∑ y, p i y = 1`)
are executed simultaneously as a single combined circuit of `∑ nᵢ` qubits, marginalizing the
joint outcome distribution over all other registers recovers `p i₀` identically. -/
theorem marginalDist_prodBitstringDist {r : ℕ} {n : Fin r → ℕ}
    (p : ∀ i : Fin r, (Fin (n i) → Bool) → ℝ)
    (hsum : ∀ i : Fin r, ∑ y : Fin (n i) → Bool, p i y = 1)
    (i₀ : Fin r) (y : Fin (n i₀) → Bool) :
    marginalDist (prodBitstringDist p) i₀ y = p i₀ y := by
  unfold marginalDist prodBitstringDist
  let α : Fin r → Type := fun i ↦ Fin (n i) → Bool
  let S : Finset (∀ i : Fin r, α i) := Finset.univ.filter (fun x ↦ x i₀ = y)
  let T : ∀ i : Fin r, Finset (α i) := fun i ↦ if h : i = i₀ then {h ▸ y} else Finset.univ
  have hST : S = Fintype.piFinset T := by
    ext x
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, T]
    constructor
    · intro hx i
      split_ifs with hi
      · subst hi; simp [hx]
      · exact Finset.mem_univ _
    · intro hx
      have h0 := hx i₀
      simp only [↓reduceDIte, Finset.mem_singleton] at h0
      exact h0
  change ∑ x ∈ S, ∏ i : Fin r, p i (x i) = p i₀ y
  rw [hST, ← Finset.prod_univ_sum]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
  have hmain : ∑ a ∈ T i₀, p i₀ a = p i₀ y := by simp [T]
  have hrest : ∏ i ∈ Finset.univ.erase i₀, ∑ a ∈ T i, p i a = 1 := by
    refine Finset.prod_eq_one fun i hi ↦ ?_
    have hne : i ≠ i₀ := (Finset.mem_erase.1 hi).1
    simp only [T, hne, ↓reduceDIte]
    exact hsum i
  rw [hmain, hrest, mul_one]

/-- **Mirrored circuit identity (`main.tex:477`)**:
Appending `U†` to a unitary quantum circuit `U` yields the identity operator, so the ideal
output state on any input `ψ` (in particular `|0⟩^{⊗n}`) is unchanged. -/
theorem mirrored_unitary_apply {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) (ψ : Fin d → ℂ) :
    ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ * (U : Matrix (Fin d) (Fin d) ℂ)).mulVec ψ = ψ := by
  have hmem : (U : Matrix (Fin d) (Fin d) ℂ)ᴴ * (U : Matrix (Fin d) (Fin d) ℂ) = 1 :=
    (Matrix.mem_unitaryGroup_iff'.1 U.2)
  rw [hmem, Matrix.one_mulVec]

end MarginalizationAndMirrored

section NPHardness

/-- Binary encoding of a bin-packing decision instance `((items, capacity), maxBins)`. -/
def encBinPackingDecision : (List ℕ × ℕ) × ℕ ↪ List Bool :=
  encPair BinPacking.encBinPacking encNat

/-- Decision version of Bin Packing (`main.tex:304`): can the item sizes `l` be packed into at
most `k` bins of capacity `C`? Reuses `Cslib.Algorithms.Lean.BinPacking.IsPacking`. -/
def BinPackingDecision : Set ((List ℕ × ℕ) × ℕ) :=
  {x | ∃ bins, IsPacking x.1.2 x.1.1 bins ∧ bins.length ≤ x.2}

/-- Polynomial-time reduction from `Cslib.Complexity.Partition` to `BinPackingDecision`:
`l ↦ ((l, ⌊l.sum / 2⌋), 2)`. -/
def partitionToBinPacking (l : List ℕ) : (List ℕ × ℕ) × ℕ :=
  ((l, l.sum / 2), 2)

/-- Correctness of `partitionToBinPacking`. -/
theorem partitionToBinPacking_mem_iff (l : List ℕ) :
    partitionToBinPacking l ∈ BinPackingDecision ↔ l ∈ Partition := by
  simp only [BinPackingDecision, partitionToBinPacking, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨bins, hpack, hlen⟩
    have htot := hpack.sum_eq
    match bins, hpack, hlen with
    | [], hpack, _ =>
      rw [List.map_nil, List.sum_nil] at htot
      exact mem_Partition_iff.2 ⟨0, Multiset.zero_le _, by simp [htot]⟩
    | [b], hpack, _ =>
      have h1 := hpack.sum_le b List.mem_cons_self
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at htot
      exact mem_Partition_iff.2 ⟨0, Multiset.zero_le _, by simp only [Multiset.sum_zero]; omega⟩
    | [b₁, b₂], hpack, _ =>
      have h1 := hpack.sum_le b₁ List.mem_cons_self
      have h2 := hpack.sum_le b₂ (List.mem_cons_of_mem _ List.mem_cons_self)
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at htot
      have hperm := hpack.perm
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hperm
      exact mem_Partition_iff.2 ⟨(b₁ : Multiset ℕ),
        Multiset.coe_le.2 ((List.sublist_append_left b₁ b₂).subperm.trans hperm.subperm),
        by rw [Multiset.sum_coe]; omega⟩
  · intro hl
    obtain ⟨s, hs, hsum⟩ := mem_Partition_iff_sublist.1 hl
    obtain ⟨t, ht⟩ := hs.exists_perm_append
    have htsum : l.sum = s.sum + t.sum := by rw [ht.sum_eq, List.sum_append]
    refine ⟨[s, t], ⟨by simpa using ht.symm, ?_⟩, by simp⟩
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> omega

/-- `partitionToBinPacking` is computable in polynomial time. -/
theorem computableInPolyTime_partitionToBinPacking :
    ComputableInPolyTime partitionToBinPacking (encList encNat) encBinPackingDecision := by
  unfold partitionToBinPacking encBinPackingDecision BinPacking.encBinPacking
  fun_prop

/-- `Partition` reduces in polynomial time to `BinPackingDecision`. -/
theorem polyTimeReducible_Partition_BinPackingDecision :
    PolyTimeReducible (encList encNat) encBinPackingDecision Partition BinPackingDecision :=
  ⟨partitionToBinPacking, computableInPolyTime_partitionToBinPacking,
    fun l ↦ (partitionToBinPacking_mem_iff l).symm⟩

/-- **Bin Packing (decision version) is NP-Hard** (`main.tex:304`), proved via polynomial-time
reduction from `Cslib.Complexity.Partition_npHard`. -/
theorem BinPackingDecision_npHard :
    NPHard encBinPackingDecision BinPackingDecision :=
  Partition_npHard.trans polyTimeReducible_Partition_BinPackingDecision

/-- Binary encoding of a Noise-Aware Intra-Device Scheduling (NIDS) batch-minimization instance
`((circuitQubits, hwQubits), (conflicts, maxBatches))` (`main.tex:304-306`). -/
def encNIDS : (List ℕ × ℕ) × (List (ℕ × ℕ) × ℕ) ↪ List Bool :=
  encPair (encPair (encList encNat) encNat) (encPair (encList (encPair encNat encNat)) encNat)

/-- A valid batch schedule for a NIDS instance: `batches` partitions the circuit indices
`0, ..., N - 1`, each batch's total qubit count is at most `hwQubits`, and no two circuits in
the same batch form a `b`-overlap conflict (`main.tex:88, 304-306`). -/
structure IsValidNIDSSchedule (circuitQubits : List ℕ) (hwQubits : ℕ)
    (conflicts : List (ℕ × ℕ)) (batches : List (List ℕ)) : Prop where
  /-- Every circuit `0, ..., N - 1` is scheduled in exactly one batch. -/
  perm : batches.flatten ~ List.range circuitQubits.length
  /-- Each batch's total qubit requirement fits within hardware capacity `hwQubits`. -/
  cap_le : ∀ B ∈ batches, (B.map fun i ↦ circuitQubits.getD i 0).sum ≤ hwQubits
  /-- No two circuits placed in the same batch have a `b`-overlap conflict. -/
  conflict_free : ∀ B ∈ batches, ∀ i ∈ B, ∀ j ∈ B, (i, j) ∉ conflicts ∧ (j, i) ∉ conflicts

/-- Decision version of **Noise-Aware Intra-Device Scheduling** (`main.tex:303-307`): can all
circuits be scheduled into at most `maxBatches` valid conflict-free hardware batches? -/
def NoiseAwareIDS : Set ((List ℕ × ℕ) × (List (ℕ × ℕ) × ℕ)) :=
  {x | ∃ batches, IsValidNIDSSchedule x.1.1 x.1.2 x.2.1 batches ∧ batches.length ≤ x.2.2}

/-- Polynomial-time reduction from `BinPackingDecision` to `NoiseAwareIDS` (`main.tex:304-306`):
circuits have qubit counts equal to item sizes, hardware has capacity `C`, and there are no
additional `b`-overlap conflicts. -/
def binPackingToNIDS (x : (List ℕ × ℕ) × ℕ) : (List ℕ × ℕ) × (List (ℕ × ℕ) × ℕ) :=
  (x.1, ([], x.2))

/-- Helper: split a list into consecutive blocks of specified lengths `lens`. -/
private def splitByLengths {α : Type*} : List ℕ → List α → List (List α)
  | [], _ => []
  | k :: ks, xs => xs.take k :: splitByLengths ks (xs.drop k)

private theorem splitByLengths_length {α : Type*} (lens : List ℕ) (xs : List α) :
    (splitByLengths lens xs).length = lens.length := by
  induction lens generalizing xs with
  | nil => rfl
  | cons k ks ih => simp [splitByLengths, ih]

private theorem splitByLengths_flatten {α : Type*} (lens : List ℕ) (xs : List α)
    (hsum : lens.sum = xs.length) :
    (splitByLengths lens xs).flatten = xs := by
  induction lens generalizing xs with
  | nil =>
    simp only [List.sum_nil] at hsum
    have hnil : xs = [] := List.eq_nil_of_length_eq_zero hsum.symm
    subst hnil; rfl
  | cons k ks ih =>
    simp only [List.sum_cons] at hsum
    simp only [splitByLengths, List.flatten_cons]
    have hdrop : ks.sum = (xs.drop k).length := by
      rw [List.length_drop]; omega
    rw [ih (xs.drop k) hdrop, List.take_append_drop]

private theorem splitByLengths_map {α β : Type*} (f : α → β) (lens : List ℕ) (xs : List α) :
    (splitByLengths lens xs).map (List.map f) = splitByLengths lens (xs.map f) := by
  induction lens generalizing xs with
  | nil => rfl
  | cons k ks ih => simp [splitByLengths, List.map_take, List.map_drop, ih]

private theorem splitByLengths_flatten_eq {α : Type*} (bins : List (List α)) :
    splitByLengths (bins.map List.length) bins.flatten = bins := by
  induction bins with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons, List.flatten_cons, splitByLengths, List.take_left, List.drop_left, ih]

/-- Helper: given `l' ~ l`, lift `l'` to a permutation `idxs` of `List.range l.length` such that
`idxs.map (l.getD · 0) = l'`. -/
private theorem exists_index_perm_of_perm {l l' : List ℕ} (h : l' ~ l) :
    ∃ idxs : List ℕ, idxs ~ List.range l.length ∧ idxs.map (fun i ↦ l.getD i 0) = l' := by
  have hbase : (List.range l.length).map (fun i ↦ l.getD i 0) = l := by
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
    simp [List.getD_eq_getElem?_getD, hi₂]
  have hzip : l' ~ (List.range l.length).map (fun i ↦ l.getD i 0) := by rwa [hbase]
  -- Lift permutation through `map` by induction on `List.Perm`.
  suffices ∀ {xs ys : List ℕ} {f : ℕ → ℕ}, ys ~ xs.map f →
      ∃ zs : List ℕ, zs ~ xs ∧ zs.map f = ys from this hzip
  intro xs ys f hperm
  generalize hxf : xs.map f = xsf at hperm
  induction hperm generalizing xs with
  | nil =>
    have hxs : xs = [] := List.map_eq_nil_iff.1 hxf
    subst hxs
    exact ⟨[], List.Perm.nil, rfl⟩
  | @cons a l₁ l₂ h₁ ih =>
    cases xs with
    | nil => simp at hxf
    | cons x xs' =>
      simp only [List.map_cons, List.cons.injEq] at hxf
      obtain ⟨rfl, hxf'⟩ := hxf
      obtain ⟨zs, hzp, hzm⟩ := ih hxf'
      exact ⟨x :: zs, hzp.cons x, by simp [hzm]⟩
  | @swap a b l₁ =>
    cases xs with
    | nil => simp at hxf
    | cons x₁ xs₁ =>
      cases xs₁ with
      | nil => simp at hxf
      | cons x₂ xs₂ =>
        simp only [List.map_cons, List.cons.injEq] at hxf
        obtain ⟨rfl, rfl, rfl⟩ := hxf
        exact ⟨x₂ :: x₁ :: xs₂, List.Perm.swap x₁ x₂ xs₂, rfl⟩
  | @trans l₁ l₂ l₃ h₁₂ h₂₃ ih₁ ih₂ =>
    obtain ⟨zs₂, hz₂p, hz₂m⟩ := ih₂ hxf
    obtain ⟨zs₁, hz₁p, hz₁m⟩ := ih₁ hz₂m
    exact ⟨zs₁, hz₁p.trans hz₂p, hz₁m⟩

/-- Helper: mapping over a list of lists commutes with `List.flatten`. -/
private theorem list_flatten_map {α β : Type*} (f : α → β) (l : List (List α)) :
    (l.map (List.map f)).flatten = l.flatten.map f := by
  induction l with
  | nil => rfl
  | cons a as ih => simp only [List.map_cons, List.flatten_cons, List.map_append, ih]

/-- Helper: for a duplicate-free list `l`, `(l.map f).sum = ∑ x ∈ l.toFinset, f x`. -/
private theorem list_sum_map_eq_finset_sum {α : Type*} [DecidableEq α] (f : α → ℕ)
    {l : List α} (hl : l.Nodup) :
    (l.map f).sum = ∑ x ∈ l.toFinset, f x := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, List.sum_cons, List.toFinset_cons,
      Finset.sum_insert (List.mem_toFinset.not.2 hl.1), ih hl.2]

/-- Correctness of `binPackingToNIDS` (`main.tex:304-306`). -/
theorem binPackingToNIDS_mem_iff (x : (List ℕ × ℕ) × ℕ) :
    binPackingToNIDS x ∈ NoiseAwareIDS ↔ x ∈ BinPackingDecision := by
  obtain ⟨⟨l, C⟩, k⟩ := x
  simp only [NoiseAwareIDS, BinPackingDecision, binPackingToNIDS, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨batches, hsched, hlen⟩
    refine ⟨batches.map (List.map fun i ↦ l.getD i 0), ⟨?_, ?_⟩, by simpa using hlen⟩
    · rw [list_flatten_map]
      have hbase : (List.range l.length).map (fun i ↦ l.getD i 0) = l := by
        refine List.ext_getElem (by simp) fun i _ hi₂ ↦ ?_
        simp [List.getD_eq_getElem?_getD, hi₂]
      exact (hsched.perm.map _).trans (by rw [hbase])
    · intro b hb
      obtain ⟨B, hB, rfl⟩ := List.mem_map.1 hb
      exact hsched.cap_le B hB
  · rintro ⟨bins, hpack, hlen⟩
    obtain ⟨idxs, hidx_perm, hidx_map⟩ := exists_index_perm_of_perm hpack.perm
    let lens := bins.map List.length
    let batches := splitByLengths lens idxs
    have hsum_lens : lens.sum = idxs.length := by
      have h1 : lens.sum = bins.flatten.length := by simp [lens, List.length_flatten]
      have h2 : idxs.length = bins.flatten.length := by
        rw [hidx_perm.length_eq, List.length_range, hpack.perm.length_eq]
      omega
    have hmap_batches : batches.map (List.map fun i ↦ l.getD i 0) = bins := by
      simp only [batches]
      rw [splitByLengths_map, hidx_map]
      exact splitByLengths_flatten_eq bins
    refine ⟨batches, ⟨?_, ?_, fun _ _ _ _ _ _ ↦ ⟨by simp, by simp⟩⟩, ?_⟩
    · rw [splitByLengths_flatten lens idxs hsum_lens]
      exact hidx_perm
    · intro B hB
      have hm : B.map (fun i ↦ l.getD i 0) ∈ bins := by
        rw [← hmap_batches]
        exact List.mem_map_of_mem hB
      exact hpack.sum_le _ hm
    · rw [splitByLengths_length, List.length_map]
      exact hlen

/-- `binPackingToNIDS` is computable in polynomial time. -/
theorem computableInPolyTime_binPackingToNIDS :
    ComputableInPolyTime binPackingToNIDS encBinPackingDecision encNIDS := by
  unfold binPackingToNIDS encBinPackingDecision BinPacking.encBinPacking encNIDS
  fun_prop

/-- `BinPackingDecision` reduces in polynomial time to `NoiseAwareIDS`. -/
theorem polyTimeReducible_BinPackingDecision_NoiseAwareIDS :
    PolyTimeReducible encBinPackingDecision encNIDS BinPackingDecision NoiseAwareIDS :=
  ⟨binPackingToNIDS, computableInPolyTime_binPackingToNIDS,
    fun x ↦ (binPackingToNIDS_mem_iff x).symm⟩

/-- **Noise-Aware Intra-Device Scheduling is NP-Hard** (Section 3.2.2, `main.tex:303-307`),
proved via the exact polynomial-time reduction chain
`Partition ≤_p BinPackingDecision ≤_p NoiseAwareIDS`. -/
theorem NoiseAwareIDS_npHard :
    NPHard encNIDS NoiseAwareIDS :=
  BinPackingDecision_npHard.trans polyTimeReducible_BinPackingDecision_NoiseAwareIDS

/-- Exact combinatorial equivalence between Bin Packing and concrete `m`-qubit hardware-graph
layout batch scheduling (`main.tex:304`): on an `m`-qubit hardware graph where every circuit `i`
of size `s_i` may use any `s_i`-qubit subset of `Fin m` and layouts in each batch must be
pairwise `1`-non-overlapping (disjoint on `⊤ : SimpleGraph (Fin m)`), a `k`-batch hardware
layout schedule exists iff `(s, m, k) ∈ BinPackingDecision`. -/
theorem exists_hardwareBatchSchedule_iff_binPacking (s : List ℕ) (m k : ℕ) :
    (∃ (numBatches : ℕ) (batchOf : Fin s.length → Fin numBatches)
      (layoutOf : Fin s.length → Finset (Fin m)),
        numBatches ≤ k ∧
        (∀ i, (layoutOf i).card = s[i]) ∧
        (∀ i j, i ≠ j → batchOf i = batchOf j →
          IsBNonOverlapping (⊤ : SimpleGraph (Fin m)) 1
            (layoutOf i : Set (Fin m)) (layoutOf j : Set (Fin m)))) ↔
      ((s, m), k) ∈ BinPackingDecision := by
  constructor
  · rintro ⟨numBatches, batchOf, layoutOf, hle, hcard, hnonov⟩
    let bins : List (List ℕ) :=
      (List.finRange numBatches).map fun b ↦
        ((List.finRange s.length).filter fun i ↦ decide (batchOf i = b)).map fun i ↦ s[i]
    refine ⟨bins, ⟨?_, ?_⟩, by simpa [bins] using hle⟩
    · have hperm_idx :
          ((List.finRange numBatches).map fun b ↦
            (List.finRange s.length).filter fun i ↦ decide (batchOf i = b)).flatten ~
            List.finRange s.length := by
        rw [List.perm_iff_count]
        intro i
        rw [List.count_flatten]
        have hnodup : (List.finRange s.length).Nodup := List.nodup_finRange _
        have h1 : (List.finRange s.length).count i = 1 :=
          List.count_eq_one_of_mem hnodup (List.mem_finRange i)
        rw [h1]
        have hcount_b : ∀ b : Fin numBatches,
            ((List.finRange s.length).filter fun j ↦ decide (batchOf j = b)).count i =
              if batchOf i = b then 1 else 0 := fun b ↦ by
          by_cases hb : batchOf i = b
          · simp only [hb, ↓reduceIte]
            exact List.count_eq_one_of_mem (hnodup.filter _)
              (List.mem_filter.2 ⟨List.mem_finRange i, decide_eq_true hb⟩)
          · simp only [hb, ↓reduceIte]
            refine List.count_eq_zero.2 fun hmem ↦ hb ?_
            exact of_decide_eq_true (List.mem_filter.1 hmem).2
        simp only [List.map_map, Function.comp_def, hcount_b]
        rw [list_sum_map_eq_finset_sum _ (List.nodup_finRange _)]
        have huniv : (List.finRange numBatches).toFinset = Finset.univ := by
          ext b; simp
        rw [huniv]
        simp
      have hmap_s : (List.finRange s.length).map (fun i : Fin s.length ↦ s[i]) = s := by
        refine List.ext_getElem (by simp) fun j _ hj₂ ↦ ?_
        simp
      have hflat : bins.flatten =
          ((List.finRange numBatches).map fun b ↦
            (List.finRange s.length).filter fun i ↦ decide (batchOf i = b)).flatten.map
            (fun i : Fin s.length ↦ s[i]) := by
        rw [← list_flatten_map]
        simp only [bins, List.map_map, Function.comp_def]
      rw [hflat]
      simpa [hmap_s] using hperm_idx.map (fun i : Fin s.length ↦ s[i])
    · intro bin hbin
      obtain ⟨b, _, rfl⟩ := List.mem_map.1 hbin
      let S : Finset (Fin s.length) := Finset.univ.filter fun i ↦ batchOf i = b
      have hsum_eq :
          (((List.finRange s.length).filter fun i ↦ decide (batchOf i = b)).map
            fun i ↦ s[i]).sum = ∑ i ∈ S, (layoutOf i).card := by
        have hnd : ((List.finRange s.length).filter fun i ↦ decide (batchOf i = b)).Nodup :=
          (List.nodup_finRange _).filter _
        rw [list_sum_map_eq_finset_sum _ hnd]
        have hto :
            ((List.finRange s.length).filter fun i ↦ decide (batchOf i = b)).toFinset = S := by
          ext i; simp [S]
        rw [hto]
        exact Finset.sum_congr rfl fun i _ ↦ (hcard i).symm
      rw [hsum_eq]
      have hdisj : Set.PairwiseDisjoint (S : Set (Fin s.length)) layoutOf := by
        intro i hi j hj hij
        have hbi : batchOf i = b := (Finset.mem_filter.1 hi).2
        have hbj : batchOf j = b := (Finset.mem_filter.1 hj).2
        have hdj := (hnonov i j hij (hbi.trans hbj.symm)).disjoint le_rfl
        exact Finset.disjoint_coe.1 hdj
      rw [← Finset.card_biUnion hdisj]
      exact (Finset.card_le_univ _).trans (by simp)
  · intro hx
    have hx' : binPackingToNIDS ((s, m), k) ∈ NoiseAwareIDS :=
      (binPackingToNIDS_mem_iff ((s, m), k)).2 hx
    obtain ⟨batches, hsched, hlen⟩ := hx'
    let numBatches := batches.length
    have hmem_batch : ∀ i : Fin s.length, ∃ b : Fin numBatches, i.val ∈ batches[b] := fun i ↦ by
      have hi : i.val ∈ batches.flatten := hsched.perm.mem_iff.2 (List.mem_range.2 i.isLt)
      obtain ⟨B, hB, hiB⟩ := List.mem_flatten.1 hi
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hB
      exact ⟨⟨idx, hidx⟩, hiB⟩
    classical
    let batchOf : Fin s.length → Fin numBatches := fun i ↦ (hmem_batch i).choose
    have hbatchOf_mem : ∀ i : Fin s.length, i.val ∈ batches[batchOf i] := fun i ↦
      (hmem_batch i).choose_spec
    let offset : Fin s.length → ℕ := fun i ↦
      ((batches[batchOf i]).take ((batches[batchOf i]).idxOf i.val)).map
        (fun idx ↦ s.getD idx 0) |>.sum
    have hoff_bound : ∀ i : Fin s.length, offset i + s[i] ≤ m := fun i ↦ by
      let B := batches[batchOf i]
      let pos := B.idxOf i.val
      have hpos_lt : pos < B.length := List.idxOf_lt_length_of_mem (hbatchOf_mem i)
      have hget : B[pos] = i.val := List.getElem_idxOf hpos_lt
      have hsplit : B = B.take pos ++ B[pos] :: B.drop (pos + 1) := by
        have h1 := (List.take_append_drop (pos + 1) B).symm
        rwa [List.take_succ_eq_append_getElem hpos_lt, List.append_assoc,
          List.singleton_append] at h1
      have hcap : (B.map fun idx ↦ s.getD idx 0).sum ≤ m := hsched.cap_le B (List.getElem_mem _)
      have hgetD : s.getD i.val 0 = s[i] := by simp [List.getD_eq_getElem?_getD, i.isLt]
      have hsum_eq : (B.map fun idx ↦ s.getD idx 0).sum =
          offset i + s[i] + ((B.drop (pos + 1)).map fun idx ↦ s.getD idx 0).sum := by
        conv_lhs => rw [hsplit]
        simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, hget, hgetD]
        change offset i + (s[i] + ((B.drop (pos + 1)).map fun idx ↦ s.getD idx 0).sum) = _
        omega
      omega
    let layoutOf : Fin s.length → Finset (Fin m) := fun i ↦
      Finset.univ.filter fun q : Fin m ↦ offset i ≤ q.val ∧ q.val < offset i + s[i]
    refine ⟨numBatches, batchOf, layoutOf, hlen, fun i ↦ ?_, fun i j hij hbeq ↦ ?_⟩
    · have hcard_eq : (layoutOf i).card = s[i] := by
        have hbi : (layoutOf i).card = (Finset.Ico (offset i) (offset i + s[i])).card := by
          refine Finset.card_bij (fun q _ ↦ q.val) (fun q hq ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
            (fun n hn ↦ ?_)
          · simp only [layoutOf, Finset.mem_filter, Finset.mem_univ, true_and] at hq
            exact Finset.mem_Ico.2 hq
          · rw [Finset.mem_Ico] at hn
            have hlt : n < m := lt_of_lt_of_le hn.2 (hoff_bound i)
            refine ⟨⟨n, hlt⟩, ?_, rfl⟩
            simp only [layoutOf, Finset.mem_filter, Finset.mem_univ, true_and]
            exact hn
        rw [hbi, Nat.card_Ico]
        omega
      exact hcard_eq
    · rw [isBNonOverlapping_iff]
      intro q₁ hq₁ q₂ hq₂
      have hq1' : offset i ≤ q₁.val ∧ q₁.val < offset i + s[i] := by
        simpa [layoutOf] using hq₁
      have hq2' : offset j ≤ q₂.val ∧ q₂.val < offset j + s[j] := by
        simpa [layoutOf] using hq₂
      have hqne : q₁ ≠ q₂ := by
        intro heq
        subst heq
        let B := batches[batchOf i]
        have hiB : i.val ∈ B := hbatchOf_mem i
        have hjB : j.val ∈ B := by simpa [B, hbeq] using hbatchOf_mem j
        have hpi : B.idxOf i.val < B.length := List.idxOf_lt_length_of_mem hiB
        have hpj : B.idxOf j.val < B.length := List.idxOf_lt_length_of_mem hjB
        have hpne : B.idxOf i.val ≠ B.idxOf j.val := by
          intro hp
          have h1 := List.getElem_idxOf hpi
          have h2 := List.getElem_idxOf hpj
          have h12 : B[B.idxOf i.val] = B[B.idxOf j.val] := by congr 1
          rw [h1, h2] at h12
          exact hij (Fin.ext h12)
        have hsep : ∀ (a b : Fin s.length), batchOf a = batchOf i → batchOf b = batchOf i →
            B.idxOf a.val < B.idxOf b.val → offset a + s[a] ≤ offset b := by
          intro a b hba hbb hlt
          have hpa : B.idxOf a.val < B.length :=
            List.idxOf_lt_length_of_mem (by simpa [B, hba] using hbatchOf_mem a)
          have hle1 : B.idxOf a.val + 1 ≤ B.idxOf b.val := hlt
          have htake : B.take (B.idxOf a.val + 1) <+: B.take (B.idxOf b.val) :=
            List.take_prefix_take_left hle1
          obtain ⟨rest, hrest⟩ := htake
          have ha_eq : B[B.idxOf a.val] = a.val := List.getElem_idxOf hpa
          have htake_a : B.take (B.idxOf a.val + 1) = B.take (B.idxOf a.val) ++ [a.val] := by
            rw [List.take_succ_eq_append_getElem hpa, ha_eq]
          have hoff_a : offset a = ((B.take (B.idxOf a.val)).map fun idx ↦ s.getD idx 0).sum := by
            simp [offset, B, hba]
          have hoff_b : offset b = ((B.take (B.idxOf b.val)).map fun idx ↦ s.getD idx 0).sum := by
            simp [offset, B, hbb]
          have hga : s.getD a.val 0 = s[a] := by simp [List.getD_eq_getElem?_getD, a.isLt]
          rw [hoff_b, ← hrest, htake_a, List.append_assoc, List.singleton_append,
            List.map_append, List.sum_append, ← hoff_a, List.map_cons, List.sum_cons, hga]
          omega
        rcases lt_or_gt_of_ne hpne with hlt | hgt
        · have := hsep i j rfl hbeq.symm hlt; omega
        · have := hsep j i hbeq.symm rfl hgt; omega
      have htop : (⊤ : SimpleGraph (Fin m)).edist q₁ q₂ = 1 := SimpleGraph.edist_top_of_ne hqne
      rw [htop]
      simp

/-- Binary encoding of an explicit hardware-graph single-batch layout scheduling instance
`(circuitLayouts, targetBatchSize)` where each layout is a list of qubit pairs `ℕ × ℕ`
(modeling explicit physical qubits on a device). -/
def encHardwareSingleBatch : List (List (List (ℕ × ℕ))) × ℕ ↪ List Bool :=
  encPair (encList (encList (encList (encPair encNat encNat)))) encNat

/-- Decision version of **explicit hardware-graph single-batch scheduling** (`main.tex:306, 373`):
given for each circuit `i` a list of candidate layouts (each a list of physical qubit identifiers)
and a target batch size `m`, can at least `m` distinct circuits be scheduled simultaneously with
pairwise disjoint (`1`-non-overlapping) layouts? -/
def HardwareSingleBatch : Set (List (List (List (ℕ × ℕ))) × ℕ) :=
  {x | ∃ (S : Finset (Fin x.1.length)) (choice : Fin x.1.length → List (ℕ × ℕ)),
    S.card = x.2 ∧
    (∀ i ∈ S, choice i ∈ x.1[i]) ∧
    (S : Set (Fin x.1.length)).Pairwise fun i j ↦
      ∀ q, q ∈ choice i → q ∉ choice j}

/-- Helper constructing the single qubit-layout assigned to vertex `v` in the reduction from
`IndependentSet` to `HardwareSingleBatch`: dummy qubit `(0, v)` plus one edge qubit
`(min e.1 e.2 + 1, max e.1 e.2)` for every non-loop incident edge `e ∈ G.edges`. -/
def indepVertexLayout (G : Graph) (v : ℕ) : List (ℕ × ℕ) :=
  (0, v) ::
    ((G.edges.filter fun e ↦ decide (e.1 ≠ e.2) && (decide (e.1 = v) || decide (e.2 = v))).map
      fun e ↦ (min e.1 e.2 + 1, max e.1 e.2))

/-- Polynomial-time reduction from `Cslib.Complexity.IndependentSet` to `HardwareSingleBatch`. -/
def indepToHardwareSingleBatch (x : IndependentSetInstance) :
    List (List (List (ℕ × ℕ))) × ℕ :=
  (x.graph.distinctVertices.map fun v ↦ [indepVertexLayout x.graph v], x.m)

/-- Two distinct vertices `u ≠ v` have overlapping layouts under `indepVertexLayout G` iff they
are adjacent in `G.toSimpleGraph`. -/
private theorem indepVertexLayout_overlap_iff {G : Graph} {u v : ℕ} (huv : u ≠ v) :
    (∃ q, q ∈ indepVertexLayout G u ∧ q ∈ indepVertexLayout G v) ↔ G.toSimpleGraph.Adj u v := by
  rw [Graph.toSimpleGraph_adj]
  constructor
  · rintro ⟨q, hqu, hqv⟩
    simp only [indepVertexLayout, List.mem_cons, List.mem_map, List.mem_filter, Bool.and_eq_true,
      Bool.or_eq_true, decide_eq_true_eq] at hqu hqv
    rcases hqu with rfl | ⟨e₁, ⟨he₁, hne₁, hinc₁⟩, rfl⟩
    · rcases hqv with heq | ⟨e₂, _, heq⟩
      · exact absurd (Prod.mk.inj heq).2 huv
      · exact absurd (Prod.mk.inj heq).1 (Nat.succ_ne_zero _)
    · rcases hqv with heq | ⟨e₂, ⟨he₂, hne₂, hinc₂⟩, heq⟩
      · exact absurd (Prod.mk.inj heq).1 (Nat.succ_ne_zero _)
      · have hmin : min e₁.1 e₁.2 = min e₂.1 e₂.2 := Nat.succ.inj (Prod.mk.inj heq).1.symm
        have hmax : max e₁.1 e₁.2 = max e₂.1 e₂.2 := (Prod.mk.inj heq).2.symm
        have hpair : (e₁.1 = e₂.1 ∧ e₁.2 = e₂.2) ∨ (e₁.1 = e₂.2 ∧ e₁.2 = e₂.1) := by
          omega
        refine ⟨huv, ?_⟩
        rcases hinc₁ with h1 | h1 <;> rcases hinc₂ with h2 | h2 <;>
          rcases hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact absurd (h1.symm.trans (ha.trans h2)) huv
        · exact Or.inl (by cases e₁; simp_all)
        · exact Or.inl (by cases e₁; simp_all)
        · exact absurd (h1.symm.trans (ha.trans h2)) huv
        · exact Or.inr (by cases e₁; simp_all)
        · exact absurd (h1.symm.trans (hb.trans h2)) huv
        · exact absurd (h1.symm.trans (hb.trans h2)) huv
        · exact Or.inr (by cases e₁; simp_all)
  · rintro ⟨_, hed | hed⟩
    · refine ⟨(min u v + 1, max u v), ?_, ?_⟩
      · simp only [indepVertexLayout, List.mem_cons, List.mem_map, List.mem_filter,
          Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
        exact Or.inr ⟨(u, v), ⟨hed, huv, Or.inl rfl⟩, rfl⟩
      · simp only [indepVertexLayout, List.mem_cons, List.mem_map, List.mem_filter,
          Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
        exact Or.inr ⟨(u, v), ⟨hed, huv, Or.inr rfl⟩, rfl⟩
    · refine ⟨(min v u + 1, max v u), ?_, ?_⟩
      · simp only [indepVertexLayout, List.mem_cons, List.mem_map, List.mem_filter,
          Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
        exact Or.inr ⟨(v, u), ⟨hed, huv.symm, Or.inr rfl⟩, rfl⟩
      · simp only [indepVertexLayout, List.mem_cons, List.mem_map, List.mem_filter,
          Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
        exact Or.inr ⟨(v, u), ⟨hed, huv.symm, Or.inl rfl⟩, rfl⟩

/-- Correctness of `indepToHardwareSingleBatch`. -/
theorem indepToHardwareSingleBatch_mem_iff (x : IndependentSetInstance) :
    indepToHardwareSingleBatch x ∈ HardwareSingleBatch ↔ x ∈ IndependentSet := by
  obtain ⟨G, m⟩ := x
  rw [mem_IndependentSet_iff_mk]
  simp only [HardwareSingleBatch, indepToHardwareSingleBatch, Set.mem_ofPred_eq]
  have hlen : (G.distinctVertices.map fun v ↦ [indepVertexLayout G v]).length =
      G.distinctVertices.length := List.length_map _
  constructor
  · rintro ⟨S, choice, hcard, hch, hdisj⟩
    let img : Finset ℕ := S.image fun i ↦ G.distinctVertices[i.val]'(by omega)
    have hinj : Set.InjOn (fun i : Fin (G.distinctVertices.map
        fun v ↦ [indepVertexLayout G v]).length ↦ G.distinctVertices[i.val]'(by omega)) S := by
      intro i _ j _ heq
      have hnd := G.nodup_distinctVertices
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 heq)
    refine ⟨img, fun v hv ↦ ?_, ?_, ?_⟩
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hv
      exact Graph.mem_distinctVertices.1 (List.getElem_mem _)
    · intro u hu v hv huv
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hv
      have hij : i ≠ j := fun h ↦ huv (by subst h; rfl)
      have hci : choice i = indepVertexLayout G (G.distinctVertices[i.val]'(by omega)) := by
        simpa only [Fin.getElem_fin, List.getElem_map, List.mem_singleton] using hch i hi
      have hcj : choice j = indepVertexLayout G (G.distinctVertices[j.val]'(by omega)) := by
        simpa only [Fin.getElem_fin, List.getElem_map, List.mem_singleton] using hch j hj
      intro hadj
      obtain ⟨q, hqi, hqj⟩ := (indepVertexLayout_overlap_iff huv).2 hadj
      exact hdisj hi hj hij q (hci ▸ hqi) (hcj ▸ hqj)
    · rw [Finset.card_image_of_injOn hinj, hcard]
  · rintro ⟨S, hSvert, hSindep, hScard⟩
    have hmem_d : ∀ v ∈ S, v ∈ G.distinctVertices := fun v hv ↦
      Graph.mem_distinctVertices.2 (hSvert v hv)
    let S' : Finset (Fin (G.distinctVertices.map fun v ↦ [indepVertexLayout G v]).length) :=
      Finset.univ.filter fun i ↦ (G.distinctVertices[i.val]'(by omega)) ∈ S
    let choice : Fin (G.distinctVertices.map fun v ↦ [indepVertexLayout G v]).length →
        List (ℕ × ℕ) :=
      fun i ↦ indepVertexLayout G (G.distinctVertices[i.val]'(by omega))
    refine ⟨S', choice, ?_, fun i _ ↦ by simp [choice], fun i hi j hj hij q hqi hqj ↦ ?_⟩
    · have hbij : S'.card = S.card := by
        refine Finset.card_bij (fun i _ ↦ G.distinctVertices[i.val]'(by omega))
          (fun i hi ↦ (Finset.mem_filter.1 hi).2)
          (fun i _ j _ heq ↦ Fin.ext ((List.Nodup.getElem_inj_iff G.nodup_distinctVertices).1 heq))
          (fun v hv ↦ ?_)
        have hvd := hmem_d v hv
        have hlt : G.distinctVertices.idxOf v < G.distinctVertices.length :=
          List.idxOf_lt_length_of_mem hvd
        refine ⟨⟨G.distinctVertices.idxOf v, by omega⟩, ?_, List.getElem_idxOf hlt⟩
        simp only [S', Finset.mem_filter, Finset.mem_univ, true_and, List.getElem_idxOf hlt, hv]
      rw [hbij, hScard]
    · have huv : G.distinctVertices[i.val]'(by omega) ≠ G.distinctVertices[j.val]'(by omega) := by
        intro heq
        exact hij (Fin.ext ((List.Nodup.getElem_inj_iff G.nodup_distinctVertices).1 heq))
      have hadj := (indepVertexLayout_overlap_iff huv).1 ⟨q, hqi, hqj⟩
      exact hSindep (Finset.mem_filter.1 hi).2 (Finset.mem_filter.1 hj).2 huv hadj

/-- `indepToHardwareSingleBatch` is computable in polynomial time. -/
theorem computableInPolyTime_indepToHardwareSingleBatch :
    ComputableInPolyTime indepToHardwareSingleBatch encIndependentSetInstance
      encHardwareSingleBatch := by
  have hmin :
      ComputableInPolyTime (fun p : ℕ × ℕ ↦ min p.1 p.2) (encPair encNat encNat) encNat := by
    have : (fun p : ℕ × ℕ ↦ min p.1 p.2) = fun p ↦ if decide (p.1 ≤ p.2) then p.1 else p.2 := by
      funext p
      by_cases h : p.1 ≤ p.2
      · simp [h]
      · simp [h, le_of_not_ge h]
    rw [this]
    fun_prop
  have hmax :
      ComputableInPolyTime (fun p : ℕ × ℕ ↦ max p.1 p.2) (encPair encNat encNat) encNat := by
    have : (fun p : ℕ × ℕ ↦ max p.1 p.2) = fun p ↦ if decide (p.1 ≤ p.2) then p.2 else p.1 := by
      funext p
      by_cases h : p.1 ≤ p.2
      · simp [h]
      · simp [h, le_of_not_ge h]
    rw [this]
    fun_prop
  have hmap : ComputableInPolyTime (fun e : ℕ × ℕ ↦ (min e.1 e.2 + 1, max e.1 e.2))
      (encPair encNat encNat) (encPair encNat encNat) := by
    have h1 : ComputableInPolyTime (fun e : ℕ × ℕ ↦ min e.1 e.2 + 1)
        (encPair encNat encNat) encNat := by fun_prop
    exact h1.prod hmax
  have hlay : ComputableInPolyTime (fun p : Graph × ℕ ↦ indepVertexLayout p.1 p.2)
      (encPair encGraph encNat) (encList (encPair encNat encNat)) := by
    unfold indepVertexLayout
    fun_prop
  have hdist : ComputableInPolyTime Graph.distinctVertices encGraph (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices
  unfold indepToHardwareSingleBatch encHardwareSingleBatch
  fun_prop

/-- `IndependentSet` reduces in polynomial time to `HardwareSingleBatch`. -/
theorem polyTimeReducible_IndependentSet_HardwareSingleBatch :
    PolyTimeReducible encIndependentSetInstance encHardwareSingleBatch
      IndependentSet HardwareSingleBatch :=
  ⟨indepToHardwareSingleBatch, computableInPolyTime_indepToHardwareSingleBatch,
    fun x ↦ (indepToHardwareSingleBatch_mem_iff x).symm⟩

/-- **Explicit Hardware-Graph Single-Batch Layout Scheduling is NP-Hard** (`main.tex:306, 373`),
proved by polynomial-time reduction from `Cslib.Complexity.IndependentSet_npHard`. -/
theorem HardwareSingleBatch_npHard :
    NPHard encHardwareSingleBatch HardwareSingleBatch :=
  IndependentSet_npHard.trans polyTimeReducible_IndependentSet_HardwareSingleBatch

end NPHardness

end Papers.arxiv_2407_08930
