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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2407_08930.Overlap
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Appendix E Lemmata, Compatibility Graph Construction (Algorithm 3), and Joint Witness

This module formalizes Section 4.1, Appendix D, and Appendix E of *Resource-aware scheduling of
multiple quantum circuits on a hardware device* (`arXiv:2407.08930`,
`main.tex`), together with an unconditional non-degenerate
intended-domain joint witness:

- **Appendix E (`app:lemma_a`, `app:lemma_b`, `main.tex:634-663`)**:
  - `sum_mul_log_le_sum_mul_log_sum` and `sum_mul_clog_le_sum_mul_clog_sum`: faithful
    formalization of Lemma `app:lemma_a` (`M log M ≥ ∑ M_g log M_g`) for both `Real.log` and
    `Nat.clog 2`.
  - `lemma_b_literal_counterexample`: counterexample to the reversed inequality sign in literal
    Lemma `app:lemma_b` (`N · M ≤ ∑ N_g · M_g`, `main.tex:653`).
  - `sum_mul_le_mul_sum_real` and `sum_mul_le_mul_sum_nat`: sharp repaired Lemma `app:lemma_b`
    (`∑ N_g · M_g ≤ N · M`) used in Appendix F.
- **Algorithm 3 and Lemma 4 (`alg:graph_construction_with_weights`, `main.tex:318-356, 613-632`)**:
  - `ladderGraph` and `alg3_boundary_product_not_linear_counterexample`: on the planar degree-`≤ 3`
    `2 × n` ladder graph, two disjoint `n`-qubit row layouts have `k₁ = k₂ = n` boundary qubits,
    so `max(n, n) + k₁ · k₂ = n + n² ≠ O(n)`.
  - `buildCompatGraphM` (`buildCompatVertsM`, `compatEdgeOuterM`, `maxEdgeWeightM`,
    `invertEdgeWeightsM`), `buildCompatGraphM_ret_mem_iff`, `buildCompatGraphM_time_le`, and
    `buildCompatGraphM_time_le_linear_of_perimeter`: full 4-pass timed Algorithm 3 in `TimeM ℕ`
    returning vertices and inverted-weight edges (`compatEdgeWeight`), with exact correctness,
    general `O((N·M)² · (n + k_max²))` complexity bound, and the paper's `O((N·M)² · n)` bound
    under a compact-layout perimeter hypothesis `k_max² ≤ c · n`.
- **Joint Non-Vacuity Witness**: concrete 6-qubit `2 × 3` ladder hardware instance
  (`grid2x3Instance`, `grid2x3_nonvacuity_witness`) jointly inhabiting all scheduling structures
  and hypotheses on non-degenerate domain objects.

All declarations live in `namespace Papers.arxiv_2407_08930` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2407_08930

open Cslib.Algorithms.Lean
open scoped Cslib.Algorithms.Lean.TimeM

section AppendixELemmata

variable {ι : Type*}

/-- **Lemma `app:lemma_a` (`main.tex:636-649`)**:
If `M = ∑_{g ∈ s} M_g` with `M_g ≥ 0` for all `g ∈ s`, then `∑_{g ∈ s} M_g log M_g ≤ M log M`
(with `0 * Real.log 0 = 0`). -/
theorem sum_mul_log_le_sum_mul_log_sum (s : Finset ι) (M : ι → ℝ)
    (hM : ∀ g ∈ s, 0 ≤ M g) :
    ∑ g ∈ s, M g * Real.log (M g) ≤ (∑ g ∈ s, M g) * Real.log (∑ g ∈ s, M g) := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun g hg ↦ ?_
  rcases eq_or_lt_of_le (hM g hg) with h0 | hpos
  · simp [← h0]
  · have hle : M g ≤ ∑ h ∈ s, M h := Finset.single_le_sum hM hg
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hpos hle) (le_of_lt hpos)

/-- Discrete `Nat.clog 2` form of Lemma `app:lemma_a` (`main.tex:636-649`), matching the
`n * Nat.clog 2 n` time bound of `Cslib.Algorithms.Lean.TimeM.mergeSort`. -/
theorem sum_mul_clog_le_sum_mul_clog_sum (s : Finset ι) (M : ι → ℕ) :
    ∑ g ∈ s, M g * Nat.clog 2 (M g) ≤ (∑ g ∈ s, M g) * Nat.clog 2 (∑ g ∈ s, M g) := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun g hg ↦ ?_
  exact Nat.mul_le_mul_left _
    (Nat.clog_monotone 2 (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hg))

/-- **Counterexample to literal Lemma `app:lemma_b` (`main.tex:651-654`)**:
The literal statement claims `N · M ≤ ∑_g N_g · M_g`, which fails for `M₁ = M₂ = N₁ = N₂ = 1`
since `N · M = 4 > 2 = ∑_g N_g · M_g`. -/
theorem lemma_b_literal_counterexample :
    let M : Fin 2 → ℝ := fun _ ↦ 1
    let N : Fin 2 → ℝ := fun _ ↦ 1
    (∀ g, 0 ≤ M g) ∧ (∀ g, 0 ≤ N g) ∧
      ¬ ((∑ g : Fin 2, N g) * (∑ g : Fin 2, M g) ≤ ∑ g : Fin 2, N g * M g) := by
  intro M N
  refine ⟨fun _ ↦ zero_le_one, fun _ ↦ zero_le_one, ?_⟩
  simp only [Fin.sum_univ_two, M, N]
  norm_num

/-- **Repaired Lemma `app:lemma_b` (`main.tex:651-663`, real form)**:
If `M = ∑_{g ∈ s} M_g` and `N = ∑_{g ∈ s} N_g` with `M_g ≥ 0` and `N_g ≥ 0` for all `g ∈ s`,
then `∑_{g ∈ s} N_g · M_g ≤ N · M` (the direction used in Appendix F, `main.tex:670`). -/
theorem sum_mul_le_mul_sum_real (s : Finset ι) (M N : ι → ℝ)
    (hM : ∀ g ∈ s, 0 ≤ M g) (hN : ∀ g ∈ s, 0 ≤ N g) :
    ∑ g ∈ s, N g * M g ≤ (∑ g ∈ s, N g) * (∑ g ∈ s, M g) := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun g hg ↦ ?_
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum hM hg) (hN g hg)

/-- **Repaired Lemma `app:lemma_b` (`main.tex:651-663`, natural-number form)**:
`∑_{g ∈ s} N_g · M_g ≤ (∑_{g ∈ s} N_g) · (∑_{g ∈ s} M_g)`. -/
theorem sum_mul_le_mul_sum_nat (s : Finset ι) (M N : ι → ℕ) :
    ∑ g ∈ s, N g * M g ≤ (∑ g ∈ s, N g) * (∑ g ∈ s, M g) := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun g hg ↦ ?_
  exact Nat.mul_le_mul_left _ (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hg)

end AppendixELemmata

section Algorithm3AndLemma4

/-- The `2 × n` ladder graph on `Fin 2 × Fin n`, a planar coupling map with maximum degree `≤ 3`
(matching the sparse planar degree-2/degree-3 architecture of IBM Quantum devices,
`main.tex:105`). -/
def ladderGraph (n : ℕ) : SimpleGraph (Fin 2 × Fin n) where
  Adj u v :=
    (u.1 ≠ v.1 ∧ u.2 = v.2) ∨
      (u.1 = v.1 ∧ (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val))
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2 | h2⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h1.symm, Or.inr h2⟩
    · exact Or.inr ⟨h1.symm, Or.inl h2⟩⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨h1, _⟩ | ⟨_, h2 | h2⟩
    · exact h1 rfl
    · omega
    · omega⟩

/-- Adjacency characterization for `ladderGraph`. -/
theorem ladderGraph_adj_iff {n : ℕ} {u v : Fin 2 × Fin n} :
    (ladderGraph n).Adj u v ↔
      (u.1 ≠ v.1 ∧ u.2 = v.2) ∨
        (u.1 = v.1 ∧ (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val)) :=
  Iff.rfl

instance (n : ℕ) : DecidableRel (ladderGraph n).Adj := fun u v ↦
  decidable_of_iff
    ((u.1 ≠ v.1 ∧ u.2 = v.2) ∨
      (u.1 = v.1 ∧ (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val)))
    ladderGraph_adj_iff.symm

/-- Every qubit in `ladderGraph n` has degree at most `3`. -/
theorem ladderGraph_degree_le_three (n : ℕ) (u : Fin 2 × Fin n) :
    (ladderGraph n).degree u ≤ 3 := by
  rw [SimpleGraph.degree]
  have hu_lt : u.2.val < n := u.2.isLt
  let oppRow : Fin 2 := if u.1 = 0 then 1 else 0
  let s1 : Finset (Fin 2 × Fin n) := {(oppRow, u.2)}
  let s2 : Finset (Fin 2 × Fin n) :=
    if h : u.2.val + 1 < n then {(u.1, ⟨u.2.val + 1, h⟩)} else ∅
  let s3 : Finset (Fin 2 × Fin n) :=
    if h : 0 < u.2.val then {(u.1, ⟨u.2.val - 1, by omega⟩)} else ∅
  have hsub : (ladderGraph n).neighborFinset u ⊆ s1 ∪ (s2 ∪ s3) := by
    intro v hv
    rw [SimpleGraph.mem_neighborFinset, ladderGraph_adj_iff] at hv
    simp only [Finset.mem_union]
    rcases hv with ⟨hrow, hcol⟩ | ⟨hrow, hinc | hdec⟩
    · left
      have hvr : v.1 = oppRow := by
        rcases u with ⟨r, c⟩
        rcases v with ⟨r', c'⟩
        fin_cases r <;> fin_cases r' <;> simp_all [oppRow]
      exact Finset.mem_singleton.2 (Prod.ext hvr hcol.symm)
    · right; left
      have hv_lt : v.2.val < n := v.2.isLt
      have hlt : u.2.val + 1 < n := by omega
      simp only [s2, hlt, ↓reduceDIte, Finset.mem_singleton]
      exact Prod.ext hrow.symm (Fin.ext hinc.symm)
    · right; right
      have hpos : 0 < u.2.val := by omega
      simp only [s3, hpos, ↓reduceDIte, Finset.mem_singleton]
      exact Prod.ext hrow.symm (Fin.ext (by dsimp only; omega))
  have hc1 : s1.card ≤ 1 := by simp [s1]
  have hc2 : s2.card ≤ 1 := by simp only [s2]; split_ifs <;> simp
  have hc3 : s3.card ≤ 1 := by simp only [s3]; split_ifs <;> simp
  calc
    ((ladderGraph n).neighborFinset u).card
      ≤ (s1 ∪ (s2 ∪ s3)).card := Finset.card_le_card hsub
    _ ≤ s1.card + (s2 ∪ s3).card := Finset.card_union_le _ _
    _ ≤ s1.card + (s2.card + s3.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
    _ ≤ 3 := by omega

/-- Top-row layout `{(0, c) | c : Fin n}` on `ladderGraph n`. -/
def ladderTopRow (n : ℕ) : Finset (Fin 2 × Fin n) :=
  Finset.univ.image fun c : Fin n ↦ ((0 : Fin 2), c)

/-- Bottom-row layout `{(1, c) | c : Fin n}` on `ladderGraph n`. -/
def ladderBottomRow (n : ℕ) : Finset (Fin 2 × Fin n) :=
  Finset.univ.image fun c : Fin n ↦ ((1 : Fin 2), c)

/-- Every qubit in `ladderTopRow n` is a boundary qubit of `ladderGraph n`, so `k₁ = n`. -/
theorem boundaryQubitsFinset_ladderTopRow (n : ℕ) :
    boundaryQubitsFinset (ladderGraph n) (ladderTopRow n) = ladderTopRow n := by
  ext u
  rw [mem_boundaryQubitsFinset_iff]
  refine ⟨fun h ↦ h.1, fun hu ↦ ⟨hu, ?_⟩⟩
  obtain ⟨c, _, rfl⟩ := Finset.mem_image.1 hu
  refine ⟨((1 : Fin 2), c), ladderGraph_adj_iff.2 (Or.inl ⟨(by decide : (0 : Fin 2) ≠ 1), rfl⟩), ?_⟩
  simp [ladderTopRow]

/-- Every qubit in `ladderBottomRow n` is a boundary qubit of `ladderGraph n`, so `k₂ = n`. -/
theorem boundaryQubitsFinset_ladderBottomRow (n : ℕ) :
    boundaryQubitsFinset (ladderGraph n) (ladderBottomRow n) = ladderBottomRow n := by
  ext u
  rw [mem_boundaryQubitsFinset_iff]
  refine ⟨fun h ↦ h.1, fun hu ↦ ⟨hu, ?_⟩⟩
  obtain ⟨c, _, rfl⟩ := Finset.mem_image.1 hu
  refine ⟨((0 : Fin 2), c), ladderGraph_adj_iff.2 (Or.inl ⟨(by decide : (1 : Fin 2) ≠ 0), rfl⟩), ?_⟩
  simp [ladderBottomRow]

/-- **Counterexample to Appendix D's claim that Algorithm 2's time is `O(n)` (`main.tex:616-622`)**:
On the sparse planar degree-`≤ 3` ladder graph `ladderGraph n`, the two disjoint `n`-qubit row
layouts have `k₁ = k₂ = n` boundary qubits, so `max(n, n) + k₁ · k₂ = n + n²` cannot be bounded
by `C * n` for any constant `C`. -/
theorem alg3_boundary_product_not_linear_counterexample :
    (∀ n u, (ladderGraph n).degree u ≤ 3) ∧
    (∀ n, Disjoint (ladderTopRow n) (ladderBottomRow n)) ∧
    (∀ n, (ladderTopRow n).card = n ∧ (ladderBottomRow n).card = n) ∧
    (∀ n, (boundaryQubitsFinset (ladderGraph n) (ladderTopRow n)).card = n ∧
      (boundaryQubitsFinset (ladderGraph n) (ladderBottomRow n)).card = n) ∧
    ¬ ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n →
      max (ladderTopRow n).card (ladderBottomRow n).card +
        (boundaryQubitsFinset (ladderGraph n) (ladderTopRow n)).card *
          (boundaryQubitsFinset (ladderGraph n) (ladderBottomRow n)).card ≤ C * n := by
  have hcard1 : ∀ n, (ladderTopRow n).card = n := fun n ↦ by
    rw [ladderTopRow, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
      Finset.card_univ, Fintype.card_fin]
  have hcard2 : ∀ n, (ladderBottomRow n).card = n := fun n ↦ by
    rw [ladderBottomRow, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
      Finset.card_univ, Fintype.card_fin]
  have hdisj : ∀ n, Disjoint (ladderTopRow n) (ladderBottomRow n) := fun n ↦ by
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    obtain ⟨c₁, _, rfl⟩ := Finset.mem_image.1 hu₁
    obtain ⟨c₂, _, heq⟩ := Finset.mem_image.1 hu₂
    exact absurd (Prod.mk.inj heq).1 (by decide)
  refine ⟨ladderGraph_degree_le_three, hdisj, fun n ↦ ⟨hcard1 n, hcard2 n⟩, fun n ↦ ?_, ?_⟩
  · rw [boundaryQubitsFinset_ladderTopRow, boundaryQubitsFinset_ladderBottomRow]
    exact ⟨hcard1 n, hcard2 n⟩
  · rintro ⟨C, hC⟩
    have h := hC (C + 1) (by omega)
    rw [boundaryQubitsFinset_ladderTopRow, boundaryQubitsFinset_ladderBottomRow,
      hcard1, hcard2, max_self] at h
    nlinarith

/-- A weighted undirected edge `(u, v)` with weight `weight : W` ordered descending by `weight`
(so `Cslib.Algorithms.Lean.TimeM.mergeSort` sorts edges in descending weight order,
`main.tex:394`). -/
@[ext]
structure WeightedEdge (V : Type*) (W : Type*) where
  /-- First endpoint of the edge. -/
  u : V
  /-- Second endpoint of the edge. -/
  v : V
  /-- Edge weight (used for descending greedy order). -/
  weight : W

/-- Descending-weight lexicographic `LinearOrder` on `WeightedEdge V W` so that
`Cslib.Algorithms.Lean.TimeM.mergeSort` orders edges in descending order of `weight`. -/
instance instLinearOrderWeightedEdge {V W : Type*} [LinearOrder V] [LinearOrder W] :
    LinearOrder (WeightedEdge V W) :=
  LinearOrder.lift'
    (fun e : WeightedEdge V W ↦ toLex (OrderDual.toDual e.weight, toLex (e.u, e.v)))
    (fun a b h ↦ by
      have h1 := ofLex_inj.2 h
      have hw : a.weight = b.weight :=
        OrderDual.ofDual_inj.1 (congrArg OrderDual.ofDual (Prod.mk.inj h1).1)
      have h2 := ofLex_inj.2 (Prod.mk.inj h1).2
      exact WeightedEdge.ext (Prod.mk.inj h2).1 (Prod.mk.inj h2).2 hw)

/-- Inner vertex-generation loop of Algorithm 3 (`main.tex:327-330`): constructs `(i, j)`
compatibility vertices for each feasible layout `j ∈ ls`. -/
def buildVertsForCircuitM {V C L : Type*} (inst : SchedulingInstance V C L)
    (i : C) : (ls : List L) → (∀ j ∈ ls, j ∈ inst.feasible i) →
    TimeM ℕ (List (CompatVertex inst))
  | [], _ => ⟨[], 0⟩
  | j :: js, h =>
      let rest := buildVertsForCircuitM inst i js (fun k hk ↦ h k (List.mem_cons_of_mem j hk))
      ⟨⟨i, j, h j List.mem_cons_self⟩ :: rest.ret, 1 + rest.time⟩

/-- Correctness of `buildVertsForCircuitM`. -/
theorem buildVertsForCircuitM_ret_mem {V C L : Type*} (inst : SchedulingInstance V C L)
    (i : C) (ls : List L) (h : ∀ j ∈ ls, j ∈ inst.feasible i) (v : CompatVertex inst) :
    v ∈ ⟪buildVertsForCircuitM inst i ls h⟫ ↔ v.circuit = i ∧ v.layout ∈ ls := by
  induction ls with
  | nil => simp [buildVertsForCircuitM]
  | cons j js ih =>
    simp only [buildVertsForCircuitM, List.mem_cons,
      ih (fun k hk ↦ h k (List.mem_cons_of_mem j hk))]
    constructor
    · rintro (rfl | ⟨rfl, hmem⟩)
      · exact ⟨rfl, Or.inl rfl⟩
      · exact ⟨rfl, Or.inr hmem⟩
    · rintro ⟨hci, rfl | hmem⟩
      · exact Or.inl (CompatVertex.ext hci rfl)
      · exact Or.inr ⟨hci, hmem⟩

/-- Exact length of the vertex list returned by `buildVertsForCircuitM`. -/
theorem buildVertsForCircuitM_ret_length {V C L : Type*} (inst : SchedulingInstance V C L)
    (i : C) (ls : List L) (h : ∀ j ∈ ls, j ∈ inst.feasible i) :
    ⟪buildVertsForCircuitM inst i ls h⟫.length = ls.length := by
  induction ls with
  | nil => simp [buildVertsForCircuitM]
  | cons j js ih =>
    have hrec : ⟪buildVertsForCircuitM inst i js
        (fun k hk ↦ h k (List.mem_cons_of_mem j hk))⟫.length = js.length :=
      ih (fun k hk ↦ h k (List.mem_cons_of_mem j hk))
    simp only [buildVertsForCircuitM, List.length_cons, hrec]

/-- Exact time cost of `buildVertsForCircuitM`: `ls.length` ticks. -/
theorem buildVertsForCircuitM_time {V C L : Type*} (inst : SchedulingInstance V C L)
    (i : C) (ls : List L) (h : ∀ j ∈ ls, j ∈ inst.feasible i) :
    (buildVertsForCircuitM inst i ls h).time = ls.length := by
  induction ls with
  | nil => simp [buildVertsForCircuitM]
  | cons j js ih =>
    have hrec : (buildVertsForCircuitM inst i js
        (fun k hk ↦ h k (List.mem_cons_of_mem j hk))).time = js.length :=
      ih (fun k hk ↦ h k (List.mem_cons_of_mem j hk))
    simp only [buildVertsForCircuitM, List.length_cons, hrec]
    omega

/-- Outer vertex-generation loop of Algorithm 3 (`main.tex:326-331`): enumerates all
`(circuit, layout)` vertices across `circuits` in `O(N · M)` time. -/
def buildCompatVertsM {V C L : Type*} (inst : SchedulingInstance V C L)
    (layouts : C → List L) :
    (cs : List C) → (∀ i ∈ cs, ∀ j ∈ layouts i, j ∈ inst.feasible i) →
    TimeM ℕ (List (CompatVertex inst))
  | [], _ => ⟨[], 0⟩
  | i :: cs, h =>
      let inner := buildVertsForCircuitM inst i (layouts i) (h i List.mem_cons_self)
      let rest := buildCompatVertsM inst layouts cs
        (fun k hk ↦ h k (List.mem_cons_of_mem i hk))
      ⟨inner.ret ++ rest.ret, 1 + inner.time + rest.time⟩

/-- Correctness of `buildCompatVertsM`. -/
theorem buildCompatVertsM_ret_mem {V C L : Type*} (inst : SchedulingInstance V C L)
    (layouts : C → List L) (cs : List C)
    (h : ∀ i ∈ cs, ∀ j ∈ layouts i, j ∈ inst.feasible i) (v : CompatVertex inst) :
    v ∈ ⟪buildCompatVertsM inst layouts cs h⟫ ↔ v.circuit ∈ cs ∧ v.layout ∈ layouts v.circuit := by
  induction cs with
  | nil => simp [buildCompatVertsM]
  | cons i cs ih =>
    simp only [buildCompatVertsM, List.mem_append, buildVertsForCircuitM_ret_mem,
      ih (fun k hk ↦ h k (List.mem_cons_of_mem i hk)), List.mem_cons]
    constructor
    · rintro (⟨rfl, hl⟩ | ⟨hc, hl⟩)
      · exact ⟨Or.inl rfl, hl⟩
      · exact ⟨Or.inr hc, hl⟩
    · rintro ⟨rfl | hc, hl⟩
      · exact Or.inl ⟨rfl, hl⟩
      · exact Or.inr ⟨hc, hl⟩

/-- Length bound for `buildCompatVertsM`: at most `cs.length * M` vertices. -/
theorem buildCompatVertsM_ret_length_le {V C L : Type*} (inst : SchedulingInstance V C L)
    (layouts : C → List L) (cs : List C)
    (h : ∀ i ∈ cs, ∀ j ∈ layouts i, j ∈ inst.feasible i) {M : ℕ}
    (hM : ∀ i ∈ cs, (layouts i).length ≤ M) :
    ⟪buildCompatVertsM inst layouts cs h⟫.length ≤ cs.length * M := by
  induction cs with
  | nil => simp [buildCompatVertsM]
  | cons i cs ih =>
    have hinner := buildVertsForCircuitM_ret_length inst i (layouts i) (h i List.mem_cons_self)
    have hrest := ih (fun k hk ↦ h k (List.mem_cons_of_mem i hk))
      (fun k hk ↦ hM k (List.mem_cons_of_mem i hk))
    have hi : (layouts i).length ≤ M := hM i List.mem_cons_self
    simp only [buildCompatVertsM, List.length_append, List.length_cons, Nat.succ_mul]
    omega

/-- Exact time cost of `buildCompatVertsM`: `cs.length + verts.length`. -/
theorem buildCompatVertsM_time_eq {V C L : Type*} (inst : SchedulingInstance V C L)
    (layouts : C → List L) (cs : List C)
    (h : ∀ i ∈ cs, ∀ j ∈ layouts i, j ∈ inst.feasible i) :
    (buildCompatVertsM inst layouts cs h).time =
      cs.length + ⟪buildCompatVertsM inst layouts cs h⟫.length := by
  induction cs with
  | nil => simp [buildCompatVertsM]
  | cons i cs ih =>
    have hinnerL := buildVertsForCircuitM_ret_length inst i (layouts i) (h i List.mem_cons_self)
    have hinnerT := buildVertsForCircuitM_time inst i (layouts i) (h i List.mem_cons_self)
    have hrest := ih (fun k hk ↦ h k (List.mem_cons_of_mem i hk))
    simp only [buildCompatVertsM, List.length_append, List.length_cons]
    omega

/-- Inner loop of Algorithm 3 (`main.tex:332-342`) scanning partner vertices `vs` against `u`,
emitting weighted edges with raw weight `q_{ij} A_i + q_{kl} A_k` (`rawEdgeWeight`). -/
def compatEdgeInnerM {V C L : Type*} [DecidableEq C] (inst : SchedulingInstance V C L)
    (checkOv : L → L → TimeM ℕ Bool) (u : CompatVertex inst) :
    List (CompatVertex inst) → TimeM ℕ (List (WeightedEdge (CompatVertex inst) ℝ))
  | [] => ⟨[], 0⟩
  | v :: vs =>
      let rest := compatEdgeInnerM inst checkOv u vs
      if u.circuit = v.circuit then
        ⟨rest.ret, 1 + rest.time⟩
      else
        let ov := checkOv u.layout v.layout
        let edges :=
          if ov.ret then rest.ret
          else ⟨u, v, rawEdgeWeight inst u v⟩ :: rest.ret
        ⟨edges, 1 + ov.time + rest.time⟩

/-- Correctness of `compatEdgeInnerM`. -/
theorem compatEdgeInnerM_ret_mem {V C L : Type*} [DecidableEq C]
    (inst : SchedulingInstance V C L) (checkOv : L → L → TimeM ℕ Bool)
    (u : CompatVertex inst) (vs : List (CompatVertex inst))
    (e : WeightedEdge (CompatVertex inst) ℝ) :
    e ∈ ⟪compatEdgeInnerM inst checkOv u vs⟫ ↔
      e.u = u ∧ e.v ∈ vs ∧ u.circuit ≠ e.v.circuit ∧
        ⟪checkOv u.layout e.v.layout⟫ = false ∧ e.weight = rawEdgeWeight inst u e.v := by
  induction vs with
  | nil => simp [compatEdgeInnerM]
  | cons v vs ih =>
    simp only [compatEdgeInnerM]
    by_cases hcirc : u.circuit = v.circuit
    · simp only [hcirc, ↓reduceIte, ih, List.mem_cons]
      constructor
      · rintro ⟨rfl, hmem, hne, hov, hw⟩
        exact ⟨rfl, Or.inr hmem, hne, hov, hw⟩
      · rintro ⟨rfl, rfl | hmem, hne, hov, hw⟩
        · exact absurd rfl hne
        · exact ⟨rfl, hmem, hne, hov, hw⟩
    · simp only [hcirc, ↓reduceIte]
      by_cases hov : ⟪checkOv u.layout v.layout⟫ = true
      · simp only [hov, ↓reduceIte, ih, List.mem_cons]
        constructor
        · rintro ⟨rfl, hmem, hne, hfalse, hw⟩
          exact ⟨rfl, Or.inr hmem, hne, hfalse, hw⟩
        · rintro ⟨rfl, rfl | hmem, hne, hfalse, hw⟩
          · rw [hov] at hfalse; exact absurd hfalse (by decide)
          · exact ⟨rfl, hmem, hne, hfalse, hw⟩
      · have hfalse : ⟪checkOv u.layout v.layout⟫ = false := Bool.eq_false_iff.2 hov
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih]
        constructor
        · rintro (rfl | ⟨rfl, hmem, hne, hf, hw⟩)
          · exact ⟨rfl, Or.inl rfl, hcirc, hfalse, rfl⟩
          · exact ⟨rfl, Or.inr hmem, hne, hf, hw⟩
        · rintro ⟨hu, rfl | hmem, hne, hf, hw⟩
          · left; exact WeightedEdge.ext hu rfl hw
          · right; exact ⟨hu, hmem, hne, hf, hw⟩

/-- Length of edges emitted by `compatEdgeInnerM` is at most `vs.length`. -/
theorem compatEdgeInnerM_ret_length_le {V C L : Type*} [DecidableEq C]
    (inst : SchedulingInstance V C L) (checkOv : L → L → TimeM ℕ Bool)
    (u : CompatVertex inst) (vs : List (CompatVertex inst)) :
    ⟪compatEdgeInnerM inst checkOv u vs⟫.length ≤ vs.length := by
  induction vs with
  | nil => simp [compatEdgeInnerM]
  | cons v vs ih =>
    have hrest : ⟪compatEdgeInnerM inst checkOv u vs⟫.length ≤ vs.length := ih
    clear ih
    simp only [compatEdgeInnerM, List.length_cons]
    split_ifs
    · dsimp only; omega
    · dsimp only; omega
    · dsimp only; simp only [List.length_cons]; omega

/-- Time bound for `compatEdgeInnerM` when each overlap check takes at most `T` ticks. -/
theorem compatEdgeInnerM_time_le {V C L : Type*} [DecidableEq C]
    (inst : SchedulingInstance V C L) (checkOv : L → L → TimeM ℕ Bool)
    (u : CompatVertex inst) (vs : List (CompatVertex inst)) {T : ℕ}
    (hT : ∀ v ∈ vs, (checkOv u.layout v.layout).time ≤ T) :
    (compatEdgeInnerM inst checkOv u vs).time ≤ vs.length * (1 + T) := by
  induction vs with
  | nil => simp [compatEdgeInnerM]
  | cons v vs ih =>
    have hrest : (compatEdgeInnerM inst checkOv u vs).time ≤ vs.length * (1 + T) :=
      ih (fun w hw ↦ hT w (List.mem_cons_of_mem v hw))
    clear ih
    have hv := hT v List.mem_cons_self
    simp only [compatEdgeInnerM, List.length_cons]
    split_ifs <;> dsimp only <;> rw [Nat.succ_mul] <;> omega

/-- Outer loop of Algorithm 3 (`main.tex:332-342`) over vertex list `us` against `allVerts`. -/
def compatEdgeOuterM {V C L : Type*} [DecidableEq C] (inst : SchedulingInstance V C L)
    (checkOv : L → L → TimeM ℕ Bool) (allVerts : List (CompatVertex inst)) :
    List (CompatVertex inst) → TimeM ℕ (List (WeightedEdge (CompatVertex inst) ℝ))
  | [] => ⟨[], 0⟩
  | u :: us =>
      let inner := compatEdgeInnerM inst checkOv u allVerts
      let rest := compatEdgeOuterM inst checkOv allVerts us
      ⟨inner.ret ++ rest.ret, inner.time + rest.time⟩

/-- Correctness of `compatEdgeOuterM`. -/
theorem compatEdgeOuterM_ret_mem {V C L : Type*} [DecidableEq C]
    (inst : SchedulingInstance V C L) (checkOv : L → L → TimeM ℕ Bool)
    (allVerts us : List (CompatVertex inst))
    (e : WeightedEdge (CompatVertex inst) ℝ) :
    e ∈ ⟪compatEdgeOuterM inst checkOv allVerts us⟫ ↔
      e.u ∈ us ∧ e.v ∈ allVerts ∧ e.u.circuit ≠ e.v.circuit ∧
        ⟪checkOv e.u.layout e.v.layout⟫ = false ∧
        e.weight = rawEdgeWeight inst e.u e.v := by
  induction us with
  | nil => simp [compatEdgeOuterM]
  | cons u us ih =>
    simp only [compatEdgeOuterM, List.mem_append, compatEdgeInnerM_ret_mem, ih, List.mem_cons]
    constructor
    · rintro (⟨rfl, h2, hne, hov, hw⟩ | ⟨h1, h2, hne, hov, hw⟩)
      · exact ⟨Or.inl rfl, h2, hne, hov, hw⟩
      · exact ⟨Or.inr h1, h2, hne, hov, hw⟩
    · rintro ⟨rfl | h1, h2, hne, hov, hw⟩
      · exact Or.inl ⟨rfl, h2, hne, hov, hw⟩
      · exact Or.inr ⟨h1, h2, hne, hov, hw⟩

/-- Length of edges emitted by `compatEdgeOuterM` is at most `us.length * allVerts.length`. -/
theorem compatEdgeOuterM_ret_length_le {V C L : Type*} [DecidableEq C]
    (inst : SchedulingInstance V C L) (checkOv : L → L → TimeM ℕ Bool)
    (allVerts us : List (CompatVertex inst)) :
    ⟪compatEdgeOuterM inst checkOv allVerts us⟫.length ≤ us.length * allVerts.length := by
  induction us with
  | nil => simp [compatEdgeOuterM]
  | cons u us ih =>
    simp only [compatEdgeOuterM, List.length_append, List.length_cons, Nat.succ_mul]
    have h1 := compatEdgeInnerM_ret_length_le inst checkOv u allVerts
    omega

/-- Time bound for `compatEdgeOuterM` when each overlap check takes at most `T` ticks. -/
theorem compatEdgeOuterM_time_le {V C L : Type*} [DecidableEq C]
    (inst : SchedulingInstance V C L) (checkOv : L → L → TimeM ℕ Bool)
    (allVerts us : List (CompatVertex inst)) {T : ℕ}
    (hT : ∀ u ∈ us, ∀ v ∈ allVerts, (checkOv u.layout v.layout).time ≤ T) :
    (compatEdgeOuterM inst checkOv allVerts us).time ≤ us.length * allVerts.length * (1 + T) := by
  induction us with
  | nil => simp [compatEdgeOuterM]
  | cons u us ih =>
    have h1 := compatEdgeInnerM_time_le inst checkOv u allVerts (hT u List.mem_cons_self)
    have h2 := ih (fun w hw ↦ hT w (List.mem_cons_of_mem u hw))
    simp only [compatEdgeOuterM, List.length_cons]
    have hmul : (us.length + 1) * allVerts.length * (1 + T) =
        allVerts.length * (1 + T) + us.length * allVerts.length * (1 + T) := by ring
    omega

/-- Running-maximum helper for finding `max_weight` over an edge list (`main.tex:343`). -/
noncomputable def maxEdgeWeightGoM {V : Type*} (curMax : ℝ) :
    List (WeightedEdge V ℝ) → TimeM ℕ ℝ
  | [] => ⟨curMax, 0⟩
  | e :: es =>
      let rest := maxEdgeWeightGoM (max curMax e.weight) es
      ⟨rest.ret, 1 + rest.time⟩

/-- Computes `max { w(e) | e ∈ es }` in `es.length` ticks (`main.tex:343`), returning `0`
when `es` is empty. -/
noncomputable def maxEdgeWeightM {V : Type*} :
    List (WeightedEdge V ℝ) → TimeM ℕ ℝ
  | [] => ⟨0, 0⟩
  | e :: es =>
      let rest := maxEdgeWeightGoM e.weight es
      ⟨rest.ret, 1 + rest.time⟩

private theorem maxEdgeWeightGoM_time {V : Type*} (curMax : ℝ) (es : List (WeightedEdge V ℝ)) :
    (maxEdgeWeightGoM curMax es).time = es.length := by
  induction es generalizing curMax with
  | nil => simp [maxEdgeWeightGoM]
  | cons e es ih =>
    simp only [maxEdgeWeightGoM, ih, List.length_cons]
    omega

/-- Exact time cost of `maxEdgeWeightM`: `es.length` ticks. -/
theorem maxEdgeWeightM_time {V : Type*} (es : List (WeightedEdge V ℝ)) :
    (maxEdgeWeightM es).time = es.length := by
  cases es with
  | nil => simp [maxEdgeWeightM]
  | cons e es =>
    simp only [maxEdgeWeightM, maxEdgeWeightGoM_time, List.length_cons]
    omega

private theorem maxEdgeWeightGoM_spec {V : Type*} (curMax : ℝ) (es : List (WeightedEdge V ℝ)) :
    curMax ≤ ⟪maxEdgeWeightGoM curMax es⟫ ∧
      (∀ e ∈ es, e.weight ≤ ⟪maxEdgeWeightGoM curMax es⟫) ∧
      (⟪maxEdgeWeightGoM curMax es⟫ = curMax ∨
        ∃ e ∈ es, ⟪maxEdgeWeightGoM curMax es⟫ = e.weight) := by
  induction es generalizing curMax with
  | nil => simp [maxEdgeWeightGoM]
  | cons e es ih =>
    have h := ih (max curMax e.weight)
    simp only [maxEdgeWeightGoM, List.mem_cons]
    refine ⟨(le_max_left curMax e.weight).trans h.1, ?_, ?_⟩
    · rintro e' (rfl | he')
      · exact (le_max_right curMax e'.weight).trans h.1
      · exact h.2.1 e' he'
    · rcases h.2.2 with heq | ⟨e', he', heq⟩
      · rcases le_total curMax e.weight with hle | hle
        · right; refine ⟨e, Or.inl rfl, ?_⟩; rw [heq, max_eq_right hle]
        · left; rw [heq, max_eq_left hle]
      · right; exact ⟨e', Or.inr he', heq⟩

/-- Correctness of `maxEdgeWeightM`: when every edge carries `rawEdgeWeight`, `maxEdgeWeightM`
computes `maxRawEdgeWeight inst E` on the induced edge finset `E`. -/
theorem maxEdgeWeightM_ret_eq {V C L : Type*} [DecidableEq C] [DecidableEq L]
    (inst : SchedulingInstance V C L)
    (es : List (WeightedEdge (CompatVertex inst) ℝ))
    (hw : ∀ e ∈ es, e.weight = rawEdgeWeight inst e.u e.v) :
    ⟪maxEdgeWeightM es⟫ =
      maxRawEdgeWeight inst (es.map fun e ↦ s(e.u, e.v)).toFinset := by
  classical
  cases es with
  | nil => simp [maxEdgeWeightM, maxRawEdgeWeight_empty]
  | cons e0 es =>
    let E : Finset (Sym2 (CompatVertex inst)) :=
      ((e0 :: es).map fun e ↦ s(e.u, e.v)).toFinset
    have hne : E.Nonempty := ⟨s(e0.u, e0.v), by simp [E]⟩
    have hgo := maxEdgeWeightGoM_spec e0.weight es
    have hmem_all : ∀ e ∈ e0 :: es, e.weight ≤ ⟪maxEdgeWeightGoM e0.weight es⟫ := by
      intro e he
      rcases List.mem_cons.1 he with rfl | he'
      · exact hgo.1
      · exact hgo.2.1 e he'
    have hex : ∃ e ∈ e0 :: es, ⟪maxEdgeWeightGoM e0.weight es⟫ = e.weight := by
      rcases hgo.2.2 with heq | ⟨e, he, heq⟩
      · exact ⟨e0, List.mem_cons_self, heq⟩
      · exact ⟨e, List.mem_cons_of_mem e0 he, heq⟩
    simp only [maxEdgeWeightM]
    change ⟪maxEdgeWeightGoM e0.weight es⟫ = maxRawEdgeWeight inst E
    apply le_antisymm
    · obtain ⟨e, he, heq⟩ := hex
      rw [heq, hw e he, ← rawSym2Weight_mk]
      exact le_maxRawEdgeWeight inst (by
        simp only [E, List.mem_toFinset, List.mem_map]
        exact ⟨e, he, rfl⟩)
    · refine maxRawEdgeWeight_le inst hne fun s hs ↦ ?_
      simp only [E, List.mem_toFinset, List.mem_map] at hs
      obtain ⟨e, he, rfl⟩ := hs
      rw [rawSym2Weight_mk, ← hw e he]
      exact hmem_all e he

/-- Weight-inversion pass of Algorithm 3 (`w(e) := max_weight - w(e)`, `main.tex:344-346`)
in `es.length` ticks. -/
noncomputable def invertEdgeWeightsM {V : Type*} (maxW : ℝ) :
    List (WeightedEdge V ℝ) → TimeM ℕ (List (WeightedEdge V ℝ))
  | [] => ⟨[], 0⟩
  | e :: es =>
      let rest := invertEdgeWeightsM maxW es
      ⟨⟨e.u, e.v, maxW - e.weight⟩ :: rest.ret, 1 + rest.time⟩

/-- Membership characterization for `invertEdgeWeightsM`. -/
theorem invertEdgeWeightsM_ret_mem {V : Type*} (maxW : ℝ)
    (es : List (WeightedEdge V ℝ)) (e' : WeightedEdge V ℝ) :
    e' ∈ ⟪invertEdgeWeightsM maxW es⟫ ↔
      ∃ e ∈ es, e' = ⟨e.u, e.v, maxW - e.weight⟩ := by
  induction es with
  | nil => simp [invertEdgeWeightsM]
  | cons e es ih =>
    simp only [invertEdgeWeightsM, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨e0, he0, rfl⟩)
      · exact ⟨e, Or.inl rfl, rfl⟩
      · exact ⟨e0, Or.inr he0, rfl⟩
    · rintro ⟨e0, rfl | he0, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨e0, he0, rfl⟩

/-- `invertEdgeWeightsM` preserves the list of undirected edge pairs `s(e.u, e.v)`. -/
theorem invertEdgeWeightsM_ret_map_sym2 {V : Type*} (maxW : ℝ)
    (es : List (WeightedEdge V ℝ)) :
    (⟪invertEdgeWeightsM maxW es⟫.map fun e ↦ s(e.u, e.v)) =
      es.map fun e ↦ s(e.u, e.v) := by
  induction es with
  | nil => simp [invertEdgeWeightsM]
  | cons e es ih => simp [invertEdgeWeightsM, ih]

/-- Exact time cost of `invertEdgeWeightsM`: `es.length` ticks. -/
theorem invertEdgeWeightsM_time {V : Type*} (maxW : ℝ) (es : List (WeightedEdge V ℝ)) :
    (invertEdgeWeightsM maxW es).time = es.length := by
  induction es with
  | nil => simp [invertEdgeWeightsM]
  | cons e es ih =>
    simp only [invertEdgeWeightsM, List.length_cons, ih]
    omega

/-- Output compatibility graph `G = (V, E)` produced by Algorithm 3 (`main.tex:324, 347`). -/
structure CompatGraphResult {V C L : Type*} (inst : SchedulingInstance V C L) where
  /-- Generated `(circuit, layout)` vertices. -/
  verts : List (CompatVertex inst)
  /-- Weighted compatibility edges with inverted weights `max_weight - w₀(e)`. -/
  edges : List (WeightedEdge (CompatVertex inst) ℝ)

/-- **Timed Algorithm 3 (`alg:graph_construction_with_weights`, `main.tex:318-349`)** in `TimeM ℕ`:
executes all four passes genuinely inside `TimeM ℕ`:
1. Vertex enumeration (`buildCompatVertsM`, `main.tex:326-331`).
2. Pairwise overlap checks and raw edge-weight assignment (`compatEdgeOuterM`, `main.tex:332-342`).
3. Maximum raw edge-weight computation (`maxEdgeWeightM`, `main.tex:343`).
4. Real-valued edge-weight inversion `w(e) = max_weight - w₀(e)` (`invertEdgeWeightsM`,
   `main.tex:344-346`). -/
noncomputable def buildCompatGraphM {V C L : Type*} [DecidableEq C]
    (inst : SchedulingInstance V C L)
    (checkOv : L → L → TimeM ℕ Bool)
    (circuits : List C) (layouts : C → List L)
    (hfeas : ∀ i ∈ circuits, ∀ j ∈ layouts i, j ∈ inst.feasible i) :
    TimeM ℕ (CompatGraphResult inst) :=
  let vertsRes := buildCompatVertsM inst layouts circuits hfeas
  let rawRes := compatEdgeOuterM inst checkOv vertsRes.ret vertsRes.ret
  let maxRes := maxEdgeWeightM rawRes.ret
  let invRes := invertEdgeWeightsM maxRes.ret rawRes.ret
  ⟨⟨vertsRes.ret, invRes.ret⟩, vertsRes.time + rawRes.time + maxRes.time + invRes.time⟩

/-- Vertex correctness of `buildCompatGraphM`. -/
theorem buildCompatGraphM_verts_mem_iff {V C L : Type*} [DecidableEq C]
    (inst : SchedulingInstance V C L) (checkOv : L → L → TimeM ℕ Bool)
    (circuits : List C) (layouts : C → List L)
    (hfeas : ∀ i ∈ circuits, ∀ j ∈ layouts i, j ∈ inst.feasible i)
    (u : CompatVertex inst) :
    u ∈ ⟪buildCompatGraphM inst checkOv circuits layouts hfeas⟫.verts ↔
      u.circuit ∈ circuits ∧ u.layout ∈ layouts u.circuit := by
  unfold buildCompatGraphM
  dsimp only
  exact buildCompatVertsM_ret_mem inst layouts circuits hfeas u

/-- **Edge & weight correctness of Algorithm 3 (`alg:graph_construction_with_weights`)**:
when `checkOv` decides `HasBOverlap`, `buildCompatGraphM` emits weighted edge `e` iff `e.u, e.v`
are generated vertices adjacent in `compatibilityGraph inst` and `e.weight` equals the exact
inverted weight `compatEdgeWeight inst E s(e.u, e.v)`. -/
theorem buildCompatGraphM_ret_mem_iff {V C L : Type*} [DecidableEq C] [DecidableEq L]
    (inst : SchedulingInstance V C L) (checkOv : L → L → TimeM ℕ Bool)
    (circuits : List C) (layouts : C → List L)
    (hfeas : ∀ i ∈ circuits, ∀ j ∈ layouts i, j ∈ inst.feasible i)
    (hcheck : ∀ l₁ l₂, ⟪checkOv l₁ l₂⟫ = true ↔
      HasBOverlap inst.hardware inst.buffer (inst.qubits l₁ : Set V) (inst.qubits l₂ : Set V))
    (e : WeightedEdge (CompatVertex inst) ℝ) :
    let res := ⟪buildCompatGraphM inst checkOv circuits layouts hfeas⟫
    let E := (res.edges.map fun e' ↦ s(e'.u, e'.v)).toFinset
    e ∈ res.edges ↔
      e.u ∈ res.verts ∧ e.v ∈ res.verts ∧ (compatibilityGraph inst).Adj e.u e.v ∧
        e.weight = compatEdgeWeight inst E s(e.u, e.v) := by
  classical
  unfold buildCompatGraphM
  dsimp only
  set verts := ⟪buildCompatVertsM inst layouts circuits hfeas⟫
  set rawEdges := ⟪compatEdgeOuterM inst checkOv verts verts⟫
  set maxW := ⟪maxEdgeWeightM rawEdges⟫
  set weightedEdges := ⟪invertEdgeWeightsM maxW rawEdges⟫
  have hraw : ∀ e₀ ∈ rawEdges, e₀.weight = rawEdgeWeight inst e₀.u e₀.v := fun e₀ he₀ ↦
    ((compatEdgeOuterM_ret_mem inst checkOv verts verts e₀).1 he₀).2.2.2.2
  have hmax : maxW = maxRawEdgeWeight inst (rawEdges.map fun e₀ ↦ s(e₀.u, e₀.v)).toFinset :=
    maxEdgeWeightM_ret_eq inst rawEdges hraw
  have hsym : (weightedEdges.map fun e' ↦ s(e'.u, e'.v)).toFinset =
      (rawEdges.map fun e₀ ↦ s(e₀.u, e₀.v)).toFinset := by
    rw [invertEdgeWeightsM_ret_map_sym2]
  have hadj_iff : ∀ u v : CompatVertex inst,
      (u ∈ verts ∧ v ∈ verts ∧ u.circuit ≠ v.circuit ∧ ⟪checkOv u.layout v.layout⟫ = false) ↔
        (u ∈ verts ∧ v ∈ verts ∧ (compatibilityGraph inst).Adj u v) := fun u v ↦ by
    rw [compatibilityGraph_adj_iff, isBNonOverlapping_iff_not_hasBOverlap]
    have hfalse : ⟪checkOv u.layout v.layout⟫ = false ↔
        ¬ HasBOverlap inst.hardware inst.buffer
          (inst.qubits u.layout : Set V) (inst.qubits v.layout : Set V) := by
      rw [Bool.eq_false_iff, not_iff_not, hcheck]
    simp only [hfalse]
  rw [invertEdgeWeightsM_ret_mem]
  constructor
  · rintro ⟨e₀, he₀, rfl⟩
    have hm := (compatEdgeOuterM_ret_mem inst checkOv verts verts e₀).1 he₀
    have hadj := (hadj_iff e₀.u e₀.v).1 ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1⟩
    refine ⟨hadj.1, hadj.2.1, hadj.2.2, ?_⟩
    dsimp only
    rw [hsym, compatEdgeWeight_eq, rawSym2Weight_mk, ← hmax, hm.2.2.2.2]
  · rintro ⟨hu, hv, hadj, hw⟩
    have hm := (hadj_iff e.u e.v).2 ⟨hu, hv, hadj⟩
    refine ⟨⟨e.u, e.v, rawEdgeWeight inst e.u e.v⟩,
      (compatEdgeOuterM_ret_mem inst checkOv verts verts _).2
        ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2, rfl⟩,
      WeightedEdge.ext rfl rfl (by
        dsimp only
        rw [hw, hsym, compatEdgeWeight_eq, rawSym2Weight_mk, ← hmax])⟩

/-- **General exact complexity of Algorithm 3 (`thm:graph_construction_with_weights`,
`main.tex:351-354, 613-632`)**:
With `circuits.length ≤ N`, at most `M` layouts per circuit, hardware max degree `≤ Δ`, every
layout of size `≤ n`, and every layout boundary of size `≤ kMax`, 4-pass Algorithm 3 runs in time
at most `N + N * M + (N * M)^2 * ((2 * Δ + 3) * n + kMax^2 + 3) = O((N · M)^2 · (n + k_max^2))`. -/
theorem buildCompatGraphM_time_le {V C L : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
    (inst : SchedulingInstance V C L) [DecidableRel inst.hardware.Adj]
    (checkOv : L → L → TimeM ℕ Bool)
    (circuits : List C) (layouts : C → List L)
    (hfeas : ∀ i ∈ circuits, ∀ j ∈ layouts i, j ∈ inst.feasible i)
    {N M n kMax Δ : ℕ}
    (hcircuits : circuits.length ≤ N)
    (hlayouts : ∀ i ∈ circuits, (layouts i).length ≤ M)
    (hcheckTime : ∀ l₁ l₂, (checkOv l₁ l₂).time ≤
      (2 * Δ + 3) * max (inst.qubits l₁).card (inst.qubits l₂).card +
        (boundaryQubitsFinset inst.hardware (inst.qubits l₁)).card *
          (boundaryQubitsFinset inst.hardware (inst.qubits l₂)).card)
    (hsize : ∀ l, (inst.qubits l).card ≤ n)
    (hbdy : ∀ l, (boundaryQubitsFinset inst.hardware (inst.qubits l)).card ≤ kMax) :
    (buildCompatGraphM inst checkOv circuits layouts hfeas).time ≤
      N + N * M + (N * M) ^ 2 * ((2 * Δ + 3) * n + kMax ^ 2 + 3) := by
  unfold buildCompatGraphM
  dsimp only
  let vertsRes := buildCompatVertsM inst layouts circuits hfeas
  let verts := vertsRes.ret
  let rawRes := compatEdgeOuterM inst checkOv verts verts
  have hverts_len : verts.length ≤ N * M :=
    (buildCompatVertsM_ret_length_le inst layouts circuits hfeas hlayouts).trans
      (Nat.mul_le_mul_right M hcircuits)
  have hverts_t : vertsRes.time ≤ N + N * M := by
    rw [buildCompatVertsM_time_eq]
    exact Nat.add_le_add hcircuits hverts_len
  let T := (2 * Δ + 3) * n + kMax ^ 2
  have hT : ∀ u ∈ verts, ∀ v ∈ verts, (checkOv u.layout v.layout).time ≤ T := fun u _ v _ ↦ by
    have h1 := hcheckTime u.layout v.layout
    have hmax : max (inst.qubits u.layout).card (inst.qubits v.layout).card ≤ n :=
      max_le (hsize u.layout) (hsize v.layout)
    have hmul : (boundaryQubitsFinset inst.hardware (inst.qubits u.layout)).card *
        (boundaryQubitsFinset inst.hardware (inst.qubits v.layout)).card ≤ kMax ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul (hbdy u.layout) (hbdy v.layout)
    have hlin : (2 * Δ + 3) * max (inst.qubits u.layout).card (inst.qubits v.layout).card ≤
        (2 * Δ + 3) * n := Nat.mul_le_mul_left _ hmax
    dsimp only [T]
    omega
  have houter : rawRes.time ≤ verts.length * verts.length * (1 + T) :=
    compatEdgeOuterM_time_le inst checkOv verts verts hT
  have hlen : rawRes.ret.length ≤ verts.length * verts.length :=
    compatEdgeOuterM_ret_length_le inst checkOv verts verts
  have hmax_t : (maxEdgeWeightM rawRes.ret).time = rawRes.ret.length :=
    maxEdgeWeightM_time rawRes.ret
  have hinv_t : (invertEdgeWeightsM (maxEdgeWeightM rawRes.ret).ret rawRes.ret).time =
      rawRes.ret.length := invertEdgeWeightsM_time _ rawRes.ret
  have hsq : verts.length * verts.length ≤ (N * M) ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul hverts_len hverts_len
  calc
    vertsRes.time + rawRes.time + (maxEdgeWeightM rawRes.ret).time +
        (invertEdgeWeightsM (maxEdgeWeightM rawRes.ret).ret rawRes.ret).time
      = vertsRes.time + rawRes.time + 2 * rawRes.ret.length := by rw [hmax_t, hinv_t]; ring
    _ ≤ (N + N * M) + verts.length * verts.length * (1 + T) +
          2 * (verts.length * verts.length) := by omega
    _ = N + N * M + verts.length * verts.length * (T + 3) := by ring
    _ ≤ N + N * M + (N * M) ^ 2 * (T + 3) :=
          Nat.add_le_add_left (Nat.mul_le_mul_right _ hsq) _

/-- **Repaired Lemma 4 (`thm:graph_construction_with_weights`, `main.tex:351-354, 613-632`)**:
Under a compact-layout perimeter bound `kMax^2 ≤ c * n` (for instance `k_i = O(√n)` on 2D planar
regions), 4-pass Algorithm 3 runs in the paper's claimed `O((N · M)^2 · n)` time: specifically at
most `(2 * Δ + c + 8) * (N * M)^2 * n` whenever `1 ≤ N * M` and `1 ≤ n`. -/
theorem buildCompatGraphM_time_le_linear_of_perimeter {V C L : Type*} [Fintype V]
    [DecidableEq V] [DecidableEq C]
    (inst : SchedulingInstance V C L) [DecidableRel inst.hardware.Adj]
    (checkOv : L → L → TimeM ℕ Bool)
    (circuits : List C) (layouts : C → List L)
    (hfeas : ∀ i ∈ circuits, ∀ j ∈ layouts i, j ∈ inst.feasible i)
    {N M n kMax Δ c : ℕ}
    (hNM : 1 ≤ N * M) (hn : 1 ≤ n)
    (hcircuits : circuits.length ≤ N)
    (hlayouts : ∀ i ∈ circuits, (layouts i).length ≤ M)
    (hcheckTime : ∀ l₁ l₂, (checkOv l₁ l₂).time ≤
      (2 * Δ + 3) * max (inst.qubits l₁).card (inst.qubits l₂).card +
        (boundaryQubitsFinset inst.hardware (inst.qubits l₁)).card *
          (boundaryQubitsFinset inst.hardware (inst.qubits l₂)).card)
    (hsize : ∀ l, (inst.qubits l).card ≤ n)
    (hbdy : ∀ l, (boundaryQubitsFinset inst.hardware (inst.qubits l)).card ≤ kMax)
    (hperim : kMax ^ 2 ≤ c * n) :
    (buildCompatGraphM inst checkOv circuits layouts hfeas).time ≤
      (2 * Δ + c + 8) * (N * M) ^ 2 * n := by
  have hgen := buildCompatGraphM_time_le inst checkOv circuits layouts hfeas
    hcircuits hlayouts hcheckTime hsize hbdy
  have hM_pos : 1 ≤ M := by
    by_contra h0
    have : M = 0 := by omega
    subst this
    simp at hNM
  have hN_le : N ≤ N * M := Nat.le_mul_of_pos_right N hM_pos
  have hNM_sq : N * M ≤ (N * M) ^ 2 := by
    rw [sq]; exact Nat.le_mul_of_pos_right (N * M) (by omega)
  have hle : N * M ≤ (N * M) ^ 2 * n := hNM_sq.trans (Nat.le_mul_of_pos_right _ (by omega))
  have hN_le2 : N ≤ (N * M) ^ 2 * n := hN_le.trans hle
  have h1 : N + N * M ≤ 2 * (N * M) ^ 2 * n := by
    have : 2 * (N * M) ^ 2 * n = (N * M) ^ 2 * n + (N * M) ^ 2 * n := by ring
    omega
  have h3 : (2 * Δ + 3) * n + kMax ^ 2 + 3 ≤ (2 * Δ + c + 6) * n := by
    have : 3 ≤ 3 * n := by omega
    calc
      (2 * Δ + 3) * n + kMax ^ 2 + 3 ≤ (2 * Δ + 3) * n + c * n + 3 * n := by omega
      _ = (2 * Δ + c + 6) * n := by ring
  calc
    (buildCompatGraphM inst checkOv circuits layouts hfeas).time
      ≤ N + N * M + (N * M) ^ 2 * ((2 * Δ + 3) * n + kMax ^ 2 + 3) := hgen
    _ ≤ 2 * (N * M) ^ 2 * n + (N * M) ^ 2 * ((2 * Δ + c + 6) * n) :=
          Nat.add_le_add h1 (Nat.mul_le_mul_left _ h3)
    _ = (2 * Δ + c + 8) * (N * M) ^ 2 * n := by ring

end Algorithm3AndLemma4

section NonDegenerateWitness

/-- A concrete non-degenerate 6-qubit (`2 × 3` ladder) scheduling instance with 3 circuits,
2 candidate 2-qubit layouts per circuit, buffer `b = 2`, distinct scores in `(0, 1)`, and
distinct normalized areas in `(0, 1]`. -/
noncomputable def grid2x3Instance : SchedulingInstance (Fin 2 × Fin 3) (Fin 3) (Fin 3) where
  hardware := ladderGraph 3
  buffer := 2
  qubits
    | ⟨0, _⟩ => {((0 : Fin 2), (0 : Fin 3)), ((1 : Fin 2), (0 : Fin 3))}
    | ⟨1, _⟩ => {((0 : Fin 2), (1 : Fin 3)), ((1 : Fin 2), (1 : Fin 3))}
    | ⟨2, _⟩ => {((0 : Fin 2), (2 : Fin 3)), ((1 : Fin 2), (2 : Fin 3))}
  feasible
    | ⟨0, _⟩ => {0, 1}
    | ⟨1, _⟩ => {1, 2}
    | ⟨2, _⟩ => {0, 2}
  score
    | ⟨0, _⟩, ⟨0, _⟩ => 1 / 10
    | ⟨0, _⟩, ⟨1, _⟩ => 2 / 10
    | ⟨0, _⟩, ⟨2, _⟩ => 3 / 10
    | ⟨1, _⟩, ⟨0, _⟩ => 15 / 100
    | ⟨1, _⟩, ⟨1, _⟩ => 25 / 100
    | ⟨1, _⟩, ⟨2, _⟩ => 35 / 100
    | ⟨2, _⟩, ⟨0, _⟩ => 12 / 100
    | ⟨2, _⟩, ⟨1, _⟩ => 22 / 100
    | ⟨2, _⟩, ⟨2, _⟩ => 32 / 100
  normArea
    | ⟨0, _⟩ => 1 / 2
    | ⟨1, _⟩ => 3 / 4
    | ⟨2, _⟩ => 1
  score_nonneg := fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num
  score_le_one := fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num
  normArea_pos := fun i ↦ by fin_cases i <;> norm_num
  normArea_le_one := fun i ↦ by fin_cases i <;> norm_num

/-- **Unconditional non-degenerate intended-domain joint witness**:
on the 6-qubit `2 × 3` planar degree-`≤ 3` coupling map `grid2x3Instance` (`b = 2`), layouts `0`
(column 0) and `2` (column 2) are disjoint with exact boundary distance `2` (`2`-non-overlapping),
layouts `0` and `1` (column 1) are disjoint yet `2`-overlapping (`d = 1 < 2`), the compatibility
graph has a genuine edge between `(circuit 0, col 0)` and `(circuit 1, col 2)` giving a strictly
negative ILP objective, and the hardware degree bound `Δ = 3` holds everywhere. -/
theorem grid2x3_nonvacuity_witness :
    let inst := grid2x3Instance
    let u0 : CompatVertex inst := ⟨0, 0, by decide⟩
    let v1 : CompatVertex inst := ⟨1, 2, by decide⟩
    (∀ q, (ladderGraph 3).degree q ≤ 3) ∧
    Disjoint (inst.qubits 0 : Set (Fin 2 × Fin 3)) (inst.qubits 2 : Set (Fin 2 × Fin 3)) ∧
    layoutDist inst.hardware
      (inst.qubits 0 : Set (Fin 2 × Fin 3)) (inst.qubits 2 : Set (Fin 2 × Fin 3)) = 2 ∧
    HasBOverlap inst.hardware 2
      (inst.qubits 0 : Set (Fin 2 × Fin 3)) (inst.qubits 1 : Set (Fin 2 × Fin 3)) ∧
    (compatibilityGraph inst).Adj u0 v1 ∧
    IsValidParallelSchedule inst {u0, v1} ∧
    ilpObjective inst (fun i j ↦ if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 2) then 1 else 0) < 0 := by
  intro inst u0 v1
  have hdeg : ∀ q, (ladderGraph 3).degree q ≤ 3 := ladderGraph_degree_le_three 3
  have hdisj02 : Disjoint (inst.qubits 0 : Set (Fin 2 × Fin 3))
      (inst.qubits 2 : Set (Fin 2 × Fin 3)) := by
    rw [Finset.disjoint_coe]
    decide
  have hwalk02 : (ladderGraph 3).Adj (0, 0) (0, 1) ∧ (ladderGraph 3).Adj (0, 1) (0, 2) :=
    ⟨ladderGraph_adj_iff.2 (Or.inr ⟨rfl, Or.inl rfl⟩),
      ladderGraph_adj_iff.2 (Or.inr ⟨rfl, Or.inl rfl⟩)⟩
  have hdist02_le : (ladderGraph 3).edist (0, 0) (0, 2) ≤ 2 := by
    let p : (ladderGraph 3).Walk (0, 0) (0, 2) :=
      SimpleGraph.Walk.cons hwalk02.1 (SimpleGraph.Walk.cons hwalk02.2 SimpleGraph.Walk.nil)
    simpa [p] using SimpleGraph.edist_le p
  have hcol_dist : ∀ a ∈ inst.qubits 0, ∀ b ∈ inst.qubits 2,
      (2 : ℕ∞) ≤ (ladderGraph 3).edist a b := by
    intro a ha b hb
    have ha0 : a.2 = 0 := by
      simp only [inst, grid2x3Instance, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> rfl
    have hb2 : b.2 = 2 := by
      simp only [inst, grid2x3Instance, Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl <;> rfl
    by_contra hlt
    rw [not_le] at hlt
    have hle1 : (ladderGraph 3).edist a b ≤ 1 := by
      exact ENat.lt_add_one_iff (ENat.natCast_ne_top 1) |>.1 hlt
    rw [SimpleGraph.edist_le_one_iff_adj_or_eq] at hle1
    rcases hle1 with hadj | rfl
    · rw [ladderGraph_adj_iff] at hadj
      rcases hadj with ⟨_, hcol⟩ | ⟨_, h1 | h1⟩
      · rw [ha0, hb2] at hcol; exact absurd hcol (by decide)
      · rw [ha0, hb2] at h1; simp at h1
      · rw [ha0, hb2] at h1; simp at h1
    · rw [ha0] at hb2; exact absurd hb2 (by decide)
  have hld02 : layoutDist inst.hardware
      (inst.qubits 0 : Set (Fin 2 × Fin 3)) (inst.qubits 2 : Set (Fin 2 × Fin 3)) = 2 := by
    apply le_antisymm
    · exact (layoutDist_le (q₁ := (0, 0)) (q₂ := (0, 2))
        (by simp [inst, grid2x3Instance]) (by simp [inst, grid2x3Instance])).trans hdist02_le
    · rw [le_layoutDist_iff]
      intro a ha b hb
      exact hcol_dist a (Finset.mem_coe.1 ha) b (Finset.mem_coe.1 hb)
  have hov01 : HasBOverlap inst.hardware 2
      (inst.qubits 0 : Set (Fin 2 × Fin 3)) (inst.qubits 1 : Set (Fin 2 × Fin 3)) := by
    rw [hasBOverlap_iff]
    refine ⟨(0, 0), by simp [inst, grid2x3Instance], (0, 1), by simp [inst, grid2x3Instance], ?_⟩
    change (ladderGraph 3).edist (0, 0) (0, 1) < (2 : ℕ∞)
    rw [SimpleGraph.edist_eq_one_iff_adj.2 hwalk02.1]
    exact_mod_cast (by omega : 1 < 2)
  have hadj_uv : (compatibilityGraph inst).Adj u0 v1 := by
    rw [compatibilityGraph_adj_iff]
    refine ⟨by decide, ?_⟩
    rw [isBNonOverlapping_iff_le_layoutDist, hld02]
    change (2 : ℕ∞) ≤ 2
    exact le_rfl
  have hsched : IsValidParallelSchedule inst {u0, v1} := by
    rw [isValidParallelSchedule_iff_isClique]
    intro a ha b hb hab
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · exact hadj_uv
    · exact hadj_uv.symm
    · exact absurd rfl hab
  have hobj : ilpObjective inst
      (fun i j ↦ if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 2) then 1 else 0) < 0 := by
    rw [ilpObjective_eq_sum_sub_one]
    simp only [Fin.sum_univ_three, inst, grid2x3Instance]
    norm_num
  exact ⟨hdeg, hdisj02, hld02, hov01, hadj_uv, hsched, hobj⟩

end NonDegenerateWitness

end Papers.arxiv_2407_08930
