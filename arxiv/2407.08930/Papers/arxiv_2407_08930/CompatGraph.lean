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
  - `buildCompatGraphM`, `buildCompatGraphM_ret_mem_iff`, `buildCompatGraphM_time_le`, and
    `buildCompatGraphM_time_le_linear_of_perimeter`: timed Algorithm 3 in `TimeM ℕ` with exact
    edge correctness, general `O((N·M)² · (n + k_max²))` complexity bound, and the paper's
    `O((N·M)² · n)` bound under a compact-layout perimeter hypothesis `k_max² ≤ c · n`.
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

/-- Inner loop of Algorithm 3 (`main.tex:332-342`) scanning partner vertices `vs` against `u`. -/
def compatEdgeInnerM {V C L : Type*} [DecidableEq C] (inst : SchedulingInstance V C L)
    (checkOv : L → L → TimeM ℕ Bool) (u : CompatVertex inst) :
    List (CompatVertex inst) → TimeM ℕ (List (CompatVertex inst × CompatVertex inst))
  | [] => ⟨[], 0⟩
  | v :: vs =>
      let rest := compatEdgeInnerM inst checkOv u vs
      if u.circuit = v.circuit then
        ⟨rest.ret, 1 + rest.time⟩
      else
        let ov := checkOv u.layout v.layout
        let edges := if ov.ret then rest.ret else (u, v) :: rest.ret
        ⟨edges, 1 + ov.time + rest.time⟩

/-- Correctness of `compatEdgeInnerM`. -/
theorem compatEdgeInnerM_ret_mem {V C L : Type*} [DecidableEq C]
    (inst : SchedulingInstance V C L) (checkOv : L → L → TimeM ℕ Bool)
    (u : CompatVertex inst) (vs : List (CompatVertex inst))
    (p : CompatVertex inst × CompatVertex inst) :
    p ∈ ⟪compatEdgeInnerM inst checkOv u vs⟫ ↔
      p.1 = u ∧ p.2 ∈ vs ∧ u.circuit ≠ p.2.circuit ∧ ⟪checkOv u.layout p.2.layout⟫ = false := by
  induction vs with
  | nil => simp [compatEdgeInnerM]
  | cons v vs ih =>
    simp only [compatEdgeInnerM]
    by_cases hcirc : u.circuit = v.circuit
    · simp only [hcirc, ↓reduceIte, ih, List.mem_cons]
      constructor
      · rintro ⟨rfl, hmem, hne, hov⟩
        exact ⟨rfl, Or.inr hmem, hne, hov⟩
      · rintro ⟨rfl, rfl | hmem, hne, hov⟩
        · exact absurd rfl hne
        · exact ⟨rfl, hmem, hne, hov⟩
    · simp only [hcirc, ↓reduceIte]
      by_cases hov : ⟪checkOv u.layout v.layout⟫ = true
      · simp only [hov, ↓reduceIte, ih, List.mem_cons]
        constructor
        · rintro ⟨rfl, hmem, hne, hfalse⟩
          exact ⟨rfl, Or.inr hmem, hne, hfalse⟩
        · rintro ⟨rfl, rfl | hmem, hne, hfalse⟩
          · rw [hov] at hfalse; exact absurd hfalse (by decide)
          · exact ⟨rfl, hmem, hne, hfalse⟩
      · have hfalse : ⟪checkOv u.layout v.layout⟫ = false := Bool.eq_false_iff.2 hov
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih]
        constructor
        · rintro (rfl | ⟨rfl, hmem, hne, hf⟩)
          · exact ⟨rfl, Or.inl rfl, hcirc, hfalse⟩
          · exact ⟨rfl, Or.inr hmem, hne, hf⟩
        · rintro ⟨rfl, rfl | hmem, hne, hf⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨rfl, hmem, hne, hf⟩

/-- Length of edges emitted by `compatEdgeInnerM` is at most `vs.length`. -/
theorem compatEdgeInnerM_ret_length_le {V C L : Type*} [DecidableEq C]
    (inst : SchedulingInstance V C L) (checkOv : L → L → TimeM ℕ Bool)
    (u : CompatVertex inst) (vs : List (CompatVertex inst)) :
    ⟪compatEdgeInnerM inst checkOv u vs⟫.length ≤ vs.length := by
  induction vs with
  | nil => simp [compatEdgeInnerM]
  | cons v vs ih =>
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
    have hrest := ih (fun w hw ↦ hT w (List.mem_cons_of_mem v hw))
    have hv := hT v List.mem_cons_self
    simp only [compatEdgeInnerM, List.length_cons]
    split_ifs <;> dsimp only <;> rw [Nat.succ_mul] <;> omega

/-- Outer loop of Algorithm 3 (`main.tex:332-342`) over vertex list `us` against `allVerts`. -/
def compatEdgeOuterM {V C L : Type*} [DecidableEq C] (inst : SchedulingInstance V C L)
    (checkOv : L → L → TimeM ℕ Bool) (allVerts : List (CompatVertex inst)) :
    List (CompatVertex inst) → TimeM ℕ (List (CompatVertex inst × CompatVertex inst))
  | [] => ⟨[], 0⟩
  | u :: us =>
      let inner := compatEdgeInnerM inst checkOv u allVerts
      let rest := compatEdgeOuterM inst checkOv allVerts us
      ⟨inner.ret ++ rest.ret, inner.time + rest.time⟩

/-- Correctness of `compatEdgeOuterM`. -/
theorem compatEdgeOuterM_ret_mem {V C L : Type*} [DecidableEq C]
    (inst : SchedulingInstance V C L) (checkOv : L → L → TimeM ℕ Bool)
    (allVerts us : List (CompatVertex inst))
    (p : CompatVertex inst × CompatVertex inst) :
    p ∈ ⟪compatEdgeOuterM inst checkOv allVerts us⟫ ↔
      p.1 ∈ us ∧ p.2 ∈ allVerts ∧ p.1.circuit ≠ p.2.circuit ∧
        ⟪checkOv p.1.layout p.2.layout⟫ = false := by
  induction us with
  | nil => simp [compatEdgeOuterM]
  | cons u us ih =>
    simp only [compatEdgeOuterM, List.mem_append, compatEdgeInnerM_ret_mem, ih, List.mem_cons]
    constructor
    · rintro (⟨rfl, h2, hne, hov⟩ | ⟨h1, h2, hne, hov⟩)
      · exact ⟨Or.inl rfl, h2, hne, hov⟩
      · exact ⟨Or.inr h1, h2, hne, hov⟩
    · rintro ⟨rfl | h1, h2, hne, hov⟩
      · exact Or.inl ⟨rfl, h2, hne, hov⟩
      · exact Or.inr ⟨h1, h2, hne, hov⟩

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

/-- **Timed Algorithm 3 (`alg:graph_construction_with_weights`, `main.tex:318-349`)** in `TimeM ℕ`:
constructs the compatibility graph edge list and charges `|verts|` for vertex enumeration,
`compatEdgeOuterM` for pairwise overlap checks via Algorithm 2, and `2 * |edges|` for finding
`max_weight` and inverting edge weights (`main.tex:343-346`). -/
def buildCompatGraphM {V C L : Type*} [DecidableEq C] (inst : SchedulingInstance V C L)
    (checkOv : L → L → TimeM ℕ Bool) (verts : List (CompatVertex inst)) :
    TimeM ℕ (List (CompatVertex inst × CompatVertex inst)) :=
  let edgeRes := compatEdgeOuterM inst checkOv verts verts
  ⟨edgeRes.ret, verts.length + edgeRes.time + 2 * edgeRes.ret.length⟩

/-- **Correctness of Algorithm 3 (`alg:graph_construction_with_weights`)**:
when `checkOv` decides `HasBOverlap`, `buildCompatGraphM` emits `(u, v)` iff `u, v ∈ verts` and
`(compatibilityGraph inst).Adj u v`. -/
theorem buildCompatGraphM_ret_mem_iff {V C L : Type*} [DecidableEq C]
    (inst : SchedulingInstance V C L) (checkOv : L → L → TimeM ℕ Bool)
    (verts : List (CompatVertex inst))
    (hcheck : ∀ l₁ l₂, ⟪checkOv l₁ l₂⟫ = true ↔
      HasBOverlap inst.hardware inst.buffer (inst.qubits l₁ : Set V) (inst.qubits l₂ : Set V))
    (u v : CompatVertex inst) :
    (u, v) ∈ ⟪buildCompatGraphM inst checkOv verts⟫ ↔
      u ∈ verts ∧ v ∈ verts ∧ (compatibilityGraph inst).Adj u v := by
  unfold buildCompatGraphM
  dsimp only
  rw [compatEdgeOuterM_ret_mem, compatibilityGraph_adj_iff, isBNonOverlapping_iff_not_hasBOverlap]
  have hfalse : ⟪checkOv u.layout v.layout⟫ = false ↔
      ¬ HasBOverlap inst.hardware inst.buffer
        (inst.qubits u.layout : Set V) (inst.qubits v.layout : Set V) := by
    rw [Bool.eq_false_iff, not_iff_not, hcheck]
  simp only [hfalse]

/-- **General exact complexity of Algorithm 3 (`thm:graph_construction_with_weights`,
`main.tex:351-354, 613-632`)**:
With `|verts| ≤ N * M`, hardware max degree `≤ Δ`, every layout of size `≤ n`, and every layout
boundary of size `≤ kMax`, Algorithm 3 runs in time at most
`N * M + (N * M)^2 * ((2 * Δ + 3) * n + kMax^2 + 3) = O((N · M)^2 · (n + k_max^2))`. -/
theorem buildCompatGraphM_time_le {V C L : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
    (inst : SchedulingInstance V C L) [DecidableRel inst.hardware.Adj]
    (checkOv : L → L → TimeM ℕ Bool) (verts : List (CompatVertex inst))
    {N M n kMax Δ : ℕ}
    (hverts : verts.length ≤ N * M)
    (hcheckTime : ∀ l₁ l₂, (checkOv l₁ l₂).time ≤
      (2 * Δ + 3) * max (inst.qubits l₁).card (inst.qubits l₂).card +
        (boundaryQubitsFinset inst.hardware (inst.qubits l₁)).card *
          (boundaryQubitsFinset inst.hardware (inst.qubits l₂)).card)
    (hsize : ∀ l, (inst.qubits l).card ≤ n)
    (hbdy : ∀ l, (boundaryQubitsFinset inst.hardware (inst.qubits l)).card ≤ kMax) :
    (buildCompatGraphM inst checkOv verts).time ≤
      N * M + (N * M) ^ 2 * ((2 * Δ + 3) * n + kMax ^ 2 + 3) := by
  unfold buildCompatGraphM
  dsimp only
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
  have houter := compatEdgeOuterM_time_le inst checkOv verts verts hT
  have hlen := compatEdgeOuterM_ret_length_le inst checkOv verts verts
  have hsq : verts.length * verts.length ≤ (N * M) ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul hverts hverts
  calc
    verts.length + (compatEdgeOuterM inst checkOv verts verts).time +
        2 * ⟪compatEdgeOuterM inst checkOv verts verts⟫.length
      ≤ N * M + verts.length * verts.length * (1 + T) + 2 * (verts.length * verts.length) := by
          omega
    _ = N * M + verts.length * verts.length * (T + 3) := by ring
    _ ≤ N * M + (N * M) ^ 2 * (T + 3) :=
          Nat.add_le_add_left (Nat.mul_le_mul_right _ hsq) _

/-- **Repaired Lemma 4 (`thm:graph_construction_with_weights`, `main.tex:351-354, 613-632`)**:
Under a compact-layout perimeter bound `kMax^2 ≤ c * n` (for instance `k_i = O(√n)` on 2D planar
regions), Algorithm 3 runs in the paper's claimed `O((N · M)^2 · n)` time: specifically at most
`(2 * Δ + c + 7) * (N * M)^2 * n` whenever `1 ≤ N * M` and `1 ≤ n`. -/
theorem buildCompatGraphM_time_le_linear_of_perimeter {V C L : Type*} [Fintype V]
    [DecidableEq V] [DecidableEq C]
    (inst : SchedulingInstance V C L) [DecidableRel inst.hardware.Adj]
    (checkOv : L → L → TimeM ℕ Bool) (verts : List (CompatVertex inst))
    {N M n kMax Δ c : ℕ}
    (hNM : 1 ≤ N * M) (hn : 1 ≤ n)
    (hverts : verts.length ≤ N * M)
    (hcheckTime : ∀ l₁ l₂, (checkOv l₁ l₂).time ≤
      (2 * Δ + 3) * max (inst.qubits l₁).card (inst.qubits l₂).card +
        (boundaryQubitsFinset inst.hardware (inst.qubits l₁)).card *
          (boundaryQubitsFinset inst.hardware (inst.qubits l₂)).card)
    (hsize : ∀ l, (inst.qubits l).card ≤ n)
    (hbdy : ∀ l, (boundaryQubitsFinset inst.hardware (inst.qubits l)).card ≤ kMax)
    (hperim : kMax ^ 2 ≤ c * n) :
    (buildCompatGraphM inst checkOv verts).time ≤ (2 * Δ + c + 7) * (N * M) ^ 2 * n := by
  have hgen := buildCompatGraphM_time_le inst checkOv verts hverts hcheckTime hsize hbdy
  have hNM_sq : N * M ≤ (N * M) ^ 2 := by
    rw [sq]; exact Nat.le_mul_of_pos_right (N * M) (by omega)
  have h1 : N * M ≤ (N * M) ^ 2 * n := hNM_sq.trans (Nat.le_mul_of_pos_right _ (by omega))
  have h3 : (2 * Δ + 3) * n + kMax ^ 2 + 3 ≤ (2 * Δ + c + 6) * n := by
    have : 3 ≤ 3 * n := by omega
    calc
      (2 * Δ + 3) * n + kMax ^ 2 + 3 ≤ (2 * Δ + 3) * n + c * n + 3 * n := by omega
      _ = (2 * Δ + c + 6) * n := by ring
  calc
    (buildCompatGraphM inst checkOv verts).time
      ≤ N * M + (N * M) ^ 2 * ((2 * Δ + 3) * n + kMax ^ 2 + 3) := hgen
    _ ≤ (N * M) ^ 2 * n + (N * M) ^ 2 * ((2 * Δ + c + 6) * n) :=
          Nat.add_le_add h1 (Nat.mul_le_mul_left _ h3)
    _ = (2 * Δ + c + 7) * (N * M) ^ 2 * n := by ring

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
