module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivien Vandaele, "Qubit-count optimization
   using ZX-calculus", arXiv:2407.10171, https://arxiv.org/abs/2407.10171. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.FeedbackVertexSet
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Foundations.Quantum.PauliTwirl
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup

/-!
# Hadamard Gates Degadgetization and NP-Hardness (Section 3)

This module formalizes Section 3 of Vivien Vandaele, *"Qubit-count optimization using
ZX-calculus"* (`arXiv:2407.10171`, `main.tex:273-365`):

- **Diagonal Pauli rotations** `R_P(α) = exp(-i α P / 2)` for `P ∈ {I, Z}^{⊗ n}` on
  `Matrix (Fin n → Bool) (Fin n → Bool) ℂ`, reusing `Cslib.Quantum.pauliZPow`, together with
  their commutativity, group law, and unitarity (`main.tex:279-290`).
- **Problem (Hadamard gates degadgetization)** (`main.tex:303-307`), the precedence directed
  graph `G`, the reduced directed graph `G'` on `V_H`, and the feedback vertex set equivalence
  between `G` and `G'` (`main.tex:318-327`), plus extraction of a valid topological schedule
  satisfying both degadgetization conditions (`main.tex:295-298, 311-313`).
- **Theorem 1** (`main.tex:352-364`): polynomial-time many-one reduction from Karp's
  `Cslib.Complexity.FeedbackVertexSet` proving `Cslib.Complexity.NPHard` unconditionally under
  standard Lean axioms.

## Main definitions

* `Papers.arxiv_2407_10171.diagPauliRotation`: diagonal Pauli rotation `exp(-i α Z^b / 2)`.
* `Papers.arxiv_2407_10171.HadamardDegadgetInstance`, `encHadamardDegadget`.
* `Papers.arxiv_2407_10171.degadgetGraph`, `degadgetReducedGraph`.
* `Papers.arxiv_2407_10171.HadamardDegadget`: decision language for Problem 1.
* `Papers.arxiv_2407_10171.toHadamardDegadget`: reduction from `FeedbackVertexSetInstance`.

## Main results

* `Papers.arxiv_2407_10171.commute_diagPauliRotation`: diagonal Pauli rotations commute.
* `Papers.arxiv_2407_10171.isDirAcyclic_degadgetGraph_iff_reduced`: equivalence of feedback
  vertex sets `X ⊆ V_H` between `G` and `G'`.
* `Papers.arxiv_2407_10171.exists_degadget_schedule`: valid topological ordering of phase
  gadgets and remaining `CZ` gates.
* `Papers.arxiv_2407_10171.hadamardDegadget_npHard`: Theorem 1 (`main.tex:352-354`).
-/

public section

namespace Papers.arxiv_2407_10171

open Cslib.Complexity Cslib.Complexity.Graph Turing.MultiTapeTM ComputableInPolyTime
open scoped Matrix

/-! ### Diagonal Pauli rotations (`main.tex:279-290`) -/

section DiagonalPauliRotation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Diagonal Pauli rotation `R_P(α) = exp(-i α P / 2)` for `P = Z^b ∈ {I, Z}^{⊗ ι}`
(`main.tex:280-284`). Because `Cslib.Quantum.pauliZPow b` is diagonal with eigenvalues
`signVal (b ⬝ᵥ z) ∈ {±1}`, its matrix exponential is the diagonal matrix with entries
`exp(-i α signVal (b ⬝ᵥ z) / 2)`. -/
noncomputable def diagPauliRotation (b : ι → Bool) (α : ℝ) :
    Matrix (ι → Bool) (ι → Bool) ℂ :=
  Matrix.diagonal fun z ↦
    Complex.exp (-Complex.I * (α : ℂ) * (Cslib.BitString.signVal (b ⬝ᵥ z) : ℂ) / 2)

omit [DecidableEq ι] in
/-- Entrywise evaluation of `diagPauliRotation`. -/
theorem diagPauliRotation_apply (b : ι → Bool) (α : ℝ) (y z : ι → Bool) :
    diagPauliRotation b α y z =
      if y = z then
        Complex.exp (-Complex.I * (α : ℂ) * (Cslib.BitString.signVal (b ⬝ᵥ z) : ℂ) / 2)
      else 0 := by
  rw [diagPauliRotation, Matrix.diagonal_apply]
  split_ifs with h <;> simp [h]

omit [DecidableEq ι] in
/-- Zero-angle diagonal Pauli rotation is the identity matrix. -/
theorem diagPauliRotation_zero (b : ι → Bool) :
    diagPauliRotation b 0 = 1 := by
  ext y z
  rw [diagPauliRotation_apply, Matrix.one_apply]
  split_ifs <;> simp

/-- Composition law `R_P(α) * R_P(β) = R_P(α + β)`. -/
theorem diagPauliRotation_mul (b : ι → Bool) (α β : ℝ) :
    diagPauliRotation b α * diagPauliRotation b β = diagPauliRotation b (α + β) := by
  rw [diagPauliRotation, diagPauliRotation, diagPauliRotation, Matrix.diagonal_mul_diagonal]
  congr 1; funext z
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Two diagonal Pauli rotations (phase gadgets) always commute (`main.tex:289-290`). -/
theorem commute_diagPauliRotation (b₁ b₂ : ι → Bool) (α₁ α₂ : ℝ) :
    Commute (diagPauliRotation b₁ α₁) (diagPauliRotation b₂ α₂) := by
  rw [Commute, SemiconjBy, diagPauliRotation, diagPauliRotation,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; funext z
  exact mul_comm _ _

/-- Every diagonal Pauli rotation is unitary (`R_P(α)ᴴ * R_P(α) = 1`). -/
theorem conjTranspose_mul_diagPauliRotation (b : ι → Bool) (α : ℝ) :
    (diagPauliRotation b α)ᴴ * diagPauliRotation b α = 1 := by
  rw [diagPauliRotation, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext y z
  rw [Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with h
  · subst h
    simp only [Pi.star_apply, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    have hconj : (starRingEnd ℂ) (-Complex.I * (α : ℂ) *
        (Cslib.BitString.signVal (b ⬝ᵥ y) : ℂ) / 2) +
        (-Complex.I * (α : ℂ) * (Cslib.BitString.signVal (b ⬝ᵥ y) : ℂ) / 2) = 0 := by
      simp [map_div₀, map_mul, map_neg, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
      ring
    rw [hconj, Complex.exp_zero]
  · rfl

end DiagonalPauliRotation

/-! ### Problem (Hadamard gates degadgetization) (`main.tex:303-327`) -/

/-- An instance of the **Hadamard gates degadgetization** problem (`main.tex:303-307`), in its
decision formulation: `numQubits` is `n`, `paulis` lists `P^{(1)}, …, P^{(m)} ∈ {I, Z}^n`
(`true` denotes `Z`, `false` denotes `I`), `hadamards` lists `(a_1, b_1), …, (a_ℓ, b_ℓ) ∈ ℤ_n^2`,
and `bound` is the maximum allowed size `k` of `X ⊆ V_H`. -/
@[ext]
structure HadamardDegadgetInstance where
  /-- Number of qubits `n`. -/
  numQubits : ℕ
  /-- Diagonal Pauli products `P^{(i)} ∈ {I, Z}^n`, with `true` for `Z` and `false` for `I`. -/
  paulis : List (List Bool)
  /-- Pairs `(a_j, b_j)` of qubit indices for the gadgetized Hadamard `CZ` gates. -/
  hadamards : List (ℕ × ℕ)
  /-- Upper bound `k` on the size of the feedback vertex set `X ⊆ V_H`. -/
  bound : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Binary/bit-string encoding of `HadamardDegadgetInstance`. -/
enc_structure encHadamardDegadget : HadamardDegadgetInstance where
  numQubits : encNat,
  paulis : (encList encBits),
  hadamards : (encList (encPair encNat encNat)),
  bound : encNat

attribute [local fun_prop] encHadamardDegadget_numQubits_polyTime
  encHadamardDegadget_paulis_polyTime encHadamardDegadget_hadamards_polyTime
  encHadamardDegadget_bound_polyTime encHadamardDegadget_mk_polyTime

/-- The `i`-th Pauli product has a `Z` (i.e. `≠ I`) on qubit `q`. -/
def pauliHasZ (inst : HadamardDegadgetInstance) (i q : ℕ) : Bool :=
  (inst.paulis.getD i []).getD q false

/-- The precedence directed graph `G = (V_H ∪ V_P, A)` defined in Problem (Hadamard gates
degadgetization) (`main.tex:305`). Vertices `0, …, ℓ - 1` represent `h_0, …, h_{ℓ-1} ∈ V_H`,
and vertices `ℓ, …, ℓ + m - 1` represent `p_0, …, p_{m-1} ∈ V_P`. -/
def degadgetGraph (inst : HadamardDegadgetInstance) : Graph :=
  let ℓ := inst.hadamards.length
  let m := inst.paulis.length
  let hhArcs :=
    (List.range ℓ).flatMap fun i ↦
      (List.range ℓ).filterMap fun j ↦
        if i ≠ j ∧ ((inst.hadamards.getD i (0, 0)).1, (inst.hadamards.getD j (0, 0)).2) ∈
            inst.hadamards
        then some (i, j) else none
  let phArcs :=
    (List.range m).flatMap fun i ↦
      (List.range ℓ).filterMap fun j ↦
        if pauliHasZ inst i (inst.hadamards.getD j (0, 0)).1 then some (ℓ + i, j) else none
  let hpArcs :=
    (List.range ℓ).flatMap fun j ↦
      (List.range m).filterMap fun i ↦
        if pauliHasZ inst i (inst.hadamards.getD j (0, 0)).2 then some (j, ℓ + i) else none
  ⟨List.range (ℓ + m), hhArcs ++ phArcs ++ hpArcs⟩

/-- The reduced directed graph `G' = (V_H, A')` on `V_H` (`main.tex:318`), where arcs are the
direct `V_H`-to-`V_H` arcs of `G` together with all 2-step paths `h_i → p_j → h_k`. -/
def degadgetReducedGraph (inst : HadamardDegadgetInstance) : Graph :=
  let ℓ := inst.hadamards.length
  let m := inst.paulis.length
  let hhArcs :=
    (List.range ℓ).flatMap fun i ↦
      (List.range ℓ).filterMap fun j ↦
        if i ≠ j ∧ ((inst.hadamards.getD i (0, 0)).1, (inst.hadamards.getD j (0, 0)).2) ∈
            inst.hadamards
        then some (i, j) else none
  let twoStepArcs :=
    (List.range ℓ).flatMap fun i ↦
      (List.range ℓ).filterMap fun k ↦
        if (List.range m).any fun j ↦
            pauliHasZ inst j (inst.hadamards.getD i (0, 0)).2 &&
            pauliHasZ inst j (inst.hadamards.getD k (0, 0)).1
        then some (i, k) else none
  ⟨List.range ℓ, hhArcs ++ twoStepArcs⟩

/-- Decision language for **Problem (Hadamard gates degadgetization)** (`main.tex:303-307`):
instances admitting a subset `X ⊆ V_H` of size at most `bound` such that `G[V \ X]` is a
directed acyclic graph. -/
def HadamardDegadget : Set HadamardDegadgetInstance :=
  {inst | ∃ X : Finset ℕ, (∀ v ∈ X, v < inst.hadamards.length) ∧ X.card ≤ inst.bound ∧
    ((degadgetGraph inst).deleteVerts X).IsDirAcyclic}

/-- Characterization of directed adjacency in `degadgetGraph inst`. -/
theorem dirAdj_degadgetGraph_iff (inst : HadamardDegadgetInstance) (u v : ℕ) :
    (degadgetGraph inst).DirAdj u v ↔
      (u < inst.hadamards.length ∧ v < inst.hadamards.length ∧ u ≠ v ∧
        ((inst.hadamards.getD u (0, 0)).1, (inst.hadamards.getD v (0, 0)).2) ∈ inst.hadamards) ∨
      (∃ i < inst.paulis.length, u = inst.hadamards.length + i ∧ v < inst.hadamards.length ∧
        pauliHasZ inst i (inst.hadamards.getD v (0, 0)).1 = true) ∨
      (∃ i < inst.paulis.length, u < inst.hadamards.length ∧ v = inst.hadamards.length + i ∧
        pauliHasZ inst i (inst.hadamards.getD u (0, 0)).2 = true) := by
  simp only [DirAdj, degadgetGraph, List.mem_range, List.mem_append, List.mem_flatMap,
    List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨hu, hv, (⟨i, hi, j, hj, ⟨hne, hmem⟩, rfl, rfl⟩ |
        ⟨i, hi, j, hj, hz, rfl, rfl⟩) | ⟨j, hj, i, hi, hz, rfl, rfl⟩⟩
    · exact Or.inl ⟨hi, hj, hne, hmem⟩
    · exact Or.inr (Or.inl ⟨i, hi, rfl, hj, hz⟩)
    · exact Or.inr (Or.inr ⟨i, hi, hj, rfl, hz⟩)
  · rintro (⟨hu, hv, hne, hmem⟩ | ⟨i, hi, rfl, hv, hz⟩ | ⟨i, hi, hu, rfl, hz⟩)
    · exact ⟨by omega, by omega, Or.inl (Or.inl ⟨u, hu, v, hv, ⟨hne, hmem⟩, rfl, rfl⟩)⟩
    · exact ⟨by omega, by omega, Or.inl (Or.inr ⟨i, hi, v, hv, hz, rfl, rfl⟩)⟩
    · exact ⟨by omega, by omega, Or.inr ⟨u, hu, i, hi, hz, rfl, rfl⟩⟩

/-- Characterization of directed adjacency in `degadgetReducedGraph inst`. -/
theorem dirAdj_degadgetReducedGraph_iff (inst : HadamardDegadgetInstance) (u v : ℕ) :
    (degadgetReducedGraph inst).DirAdj u v ↔
      u < inst.hadamards.length ∧ v < inst.hadamards.length ∧
        ((u ≠ v ∧ ((inst.hadamards.getD u (0, 0)).1, (inst.hadamards.getD v (0, 0)).2) ∈
            inst.hadamards) ∨
          ∃ j < inst.paulis.length,
            pauliHasZ inst j (inst.hadamards.getD u (0, 0)).2 = true ∧
            pauliHasZ inst j (inst.hadamards.getD v (0, 0)).1 = true) := by
  simp only [DirAdj, degadgetReducedGraph, List.mem_range, List.mem_append, List.mem_flatMap,
    List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq,
    List.any_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨hu, hv, ⟨i, hi, j, hj, hcond, rfl, rfl⟩ | ⟨i, hi, k, hk, ⟨j, hj, h1, h2⟩, rfl, rfl⟩⟩
    · exact ⟨hi, hj, Or.inl hcond⟩
    · exact ⟨hi, hk, Or.inr ⟨j, hj, h1, h2⟩⟩
  · rintro ⟨hu, hv, hcond | ⟨j, hj, h1, h2⟩⟩
    · exact ⟨hu, hv, Or.inl ⟨u, hu, v, hv, hcond, rfl, rfl⟩⟩
    · exact ⟨hu, hv, Or.inr ⟨u, hu, v, hv, ⟨j, hj, h1, h2⟩, rfl, rfl⟩⟩

/-- **Feedback vertex set equivalence between `G` and `G'`** (`main.tex:318-327`): a subset
`X ⊆ V_H` leaves `G[V \ X]` acyclic iff it leaves `G'[V_H \ X]` acyclic. -/
theorem isDirAcyclic_degadgetGraph_iff_reduced (inst : HadamardDegadgetInstance)
    {X : Finset ℕ} (hX : ∀ v ∈ X, v < inst.hadamards.length) :
    ((degadgetGraph inst).deleteVerts X).IsDirAcyclic ↔
      ((degadgetReducedGraph inst).deleteVerts X).IsDirAcyclic := by
  classical
  constructor
  · intro hacyc
    obtain ⟨f, _, hf⟩ := exists_rank_of_isDirAcyclic hacyc
    refine isDirAcyclic_of_rank (f := f) fun u v huv ↦ ?_
    rw [dirAdj_deleteVerts, dirAdj_degadgetReducedGraph_iff] at huv
    obtain ⟨⟨hu, hv, hhh | ⟨j, hj, h1, h2⟩⟩, huX, hvX⟩ := huv
    · refine hf u v (dirAdj_deleteVerts.mpr ⟨?_, huX, hvX⟩)
      rw [dirAdj_degadgetGraph_iff]
      exact Or.inl ⟨hu, hv, hhh⟩
    · have hp_notX : inst.hadamards.length + j ∉ X := fun hmem ↦ by
        have := hX _ hmem; omega
      have hstep1 : ((degadgetGraph inst).deleteVerts X).DirAdj u (inst.hadamards.length + j) := by
        rw [dirAdj_deleteVerts, dirAdj_degadgetGraph_iff]
        exact ⟨Or.inr (Or.inr ⟨j, hj, hu, rfl, h1⟩), huX, hp_notX⟩
      have hstep2 : ((degadgetGraph inst).deleteVerts X).DirAdj (inst.hadamards.length + j) v := by
        rw [dirAdj_deleteVerts, dirAdj_degadgetGraph_iff]
        exact ⟨Or.inr (Or.inl ⟨j, hj, rfl, hv, h2⟩), hp_notX, hvX⟩
      exact (hf _ _ hstep1).trans (hf _ _ hstep2)
  · intro hacyc
    obtain ⟨r, _, hr⟩ := exists_rank_of_isDirAcyclic hacyc
    let ℓ := inst.hadamards.length
    -- Rank `V_H` at odd numbers `2 * r h + 1`, and each `p_j` at `2 * max_{h → p_j} r h + 2`
    -- (or `0` if `p_j` has no surviving incoming `V_H` neighbor).
    let inPreds : ℕ → Finset ℕ := fun j ↦
      (Finset.range ℓ).filter fun h ↦
        h ∉ X ∧ pauliHasZ inst j (inst.hadamards.getD h (0, 0)).2 = true
    let rank : ℕ → ℕ := fun v ↦
      if v < ℓ then 2 * r v + 1
      else
        let j := v - ℓ
        if (inPreds j).Nonempty then 2 * (inPreds j).sup r + 2 else 0
    refine isDirAcyclic_of_rank (f := rank) fun u v huv ↦ ?_
    rw [dirAdj_deleteVerts, dirAdj_degadgetGraph_iff] at huv
    obtain ⟨hhh | ⟨j, hj, rfl, hv, h2⟩ | ⟨j, hj, hu, rfl, h1⟩, huX, hvX⟩ := huv
    · obtain ⟨hu, hv, hne, hmem⟩ := hhh
      have hred : ((degadgetReducedGraph inst).deleteVerts X).DirAdj u v := by
        rw [dirAdj_deleteVerts, dirAdj_degadgetReducedGraph_iff]
        exact ⟨⟨hu, hv, Or.inl ⟨hne, hmem⟩⟩, huX, hvX⟩
      have hlt := hr u v hred
      simp only [rank, hu, hv, ↓reduceIte, ℓ]
      omega
    · have hnotlt : ¬ (ℓ + j < ℓ) := by omega
      have hsub : ℓ + j - ℓ = j := by omega
      simp only [rank, hnotlt, hv, ↓reduceIte, hsub, ℓ]
      split_ifs with hne
      · obtain ⟨h₀, hh₀_mem, hmax⟩ := Finset.exists_mem_eq_sup (inPreds j) hne r
        simp only [inPreds, Finset.mem_filter, Finset.mem_range] at hh₀_mem
        have hred : ((degadgetReducedGraph inst).deleteVerts X).DirAdj h₀ v := by
          rw [dirAdj_deleteVerts, dirAdj_degadgetReducedGraph_iff]
          exact ⟨⟨hh₀_mem.1, hv, Or.inr ⟨j, hj, hh₀_mem.2.2, h2⟩⟩, hh₀_mem.2.1, hvX⟩
        have hlt := hr h₀ v hred
        rw [hmax]
        omega
      · omega
    · have hnotlt : ¬ (ℓ + j < ℓ) := by omega
      have hsub : ℓ + j - ℓ = j := by omega
      have hu_mem : u ∈ inPreds j := by
        simp only [inPreds, Finset.mem_filter, Finset.mem_range, ℓ]
        exact ⟨hu, huX, h1⟩
      have hne : (inPreds j).Nonempty := ⟨u, hu_mem⟩
      have hle : r u ≤ (inPreds j).sup r := Finset.le_sup hu_mem
      simp only [rank, hu, hnotlt, ↓reduceIte, hsub, hne, ℓ]
      omega

/-- **Schedule correctness** (`main.tex:295-298, 311-313, 326`): whenever `X ⊆ V_H` leaves
`G[V \ X]` acyclic, there exists a topological ordering `rank` of the phase gadgets and
non-excluded `CZ` gates satisfying both Hadamard degadgetization conditions: every phase gadget
acting non-trivially on `a_j` precedes `CZ_{a_j, b_j}`, and every phase gadget acting
non-trivially on `b_j` succeeds `CZ_{a_j, b_j}`. -/
theorem exists_degadget_schedule (inst : HadamardDegadgetInstance) {X : Finset ℕ}
    (hX : ∀ v ∈ X, v < inst.hadamards.length)
    (hacyc : ((degadgetGraph inst).deleteVerts X).IsDirAcyclic) :
    ∃ rank : ℕ → ℕ,
      (∀ i < inst.paulis.length, ∀ j < inst.hadamards.length, j ∉ X →
        pauliHasZ inst i (inst.hadamards.getD j (0, 0)).1 = true →
          rank (inst.hadamards.length + i) < rank j) ∧
      (∀ i < inst.paulis.length, ∀ j < inst.hadamards.length, j ∉ X →
        pauliHasZ inst i (inst.hadamards.getD j (0, 0)).2 = true →
          rank j < rank (inst.hadamards.length + i)) := by
  obtain ⟨rank, _, hrank⟩ := exists_rank_of_isDirAcyclic hacyc
  refine ⟨rank, fun i hi j hj hjX hz ↦ ?_, fun i hi j hj hjX hz ↦ ?_⟩
  · have hp_notX : inst.hadamards.length + i ∉ X := fun h ↦ by have := hX _ h; omega
    exact hrank _ _ (dirAdj_deleteVerts.mpr
      ⟨(dirAdj_degadgetGraph_iff inst _ _).mpr (Or.inr (Or.inl ⟨i, hi, rfl, hj, hz⟩)),
        hp_notX, hjX⟩)
  · have hp_notX : inst.hadamards.length + i ∉ X := fun h ↦ by have := hX _ h; omega
    exact hrank _ _ (dirAdj_deleteVerts.mpr
      ⟨(dirAdj_degadgetGraph_iff inst _ _).mpr (Or.inr (Or.inr ⟨i, hi, hj, rfl, hz⟩)),
        hjX, hp_notX⟩)

/-! ### Theorem 1: NP-hardness of Hadamard gates degadgetization (`main.tex:352-364`) -/

/-- Exact polynomial-time reduction from `FeedbackVertexSetInstance` to `HadamardDegadgetInstance`
following the proof of Theorem 1 (`main.tex:357-363`): for a directed graph `G` with `n` distinct
vertices `V`, set `2n` qubits, `H = {(u, u + n) | u < n}`, and one weight-2 diagonal Pauli
product `P^{(u,v)}` with `Z` at qubits `u + n` and `v` for each valid directed arc `(u, v)`. -/
def toHadamardDegadget (x : FeedbackVertexSetInstance) : HadamardDegadgetInstance :=
  let V := x.graph.distinctVertices
  let n := V.length
  let validEdges := x.graph.edges.filter fun e ↦ decide (e.1 ∈ V) && decide (e.2 ∈ V)
  let paulis := validEdges.map fun e ↦
    let u := V.idxOf e.1
    let v := V.idxOf e.2
    (List.range (2 * n)).map fun w ↦ decide (w = u + n ∨ w = v)
  let hadamards := (List.range n).map fun u ↦ (u, u + n)
  ⟨2 * n, paulis, hadamards, x.bound⟩

private theorem toHadamardDegadget_hadamards_length (x : FeedbackVertexSetInstance) :
    (toHadamardDegadget x).hadamards.length = x.graph.distinctVertices.length := by
  simp [toHadamardDegadget]

private theorem toHadamardDegadget_hadamards_getD (x : FeedbackVertexSetInstance) {i : ℕ}
    (hi : i < x.graph.distinctVertices.length) :
    (toHadamardDegadget x).hadamards.getD i (0, 0) = (i, i + x.graph.distinctVertices.length) := by
  simp [toHadamardDegadget, List.getD_eq_getElem?_getD, hi]

private theorem toHadamardDegadget_not_hh (x : FeedbackVertexSetInstance) {u v : ℕ}
    (hu : u < x.graph.distinctVertices.length) (hv : v < x.graph.distinctVertices.length)
    (hne : u ≠ v) :
    (((toHadamardDegadget x).hadamards.getD u (0, 0)).1,
      ((toHadamardDegadget x).hadamards.getD v (0, 0)).2) ∉ (toHadamardDegadget x).hadamards := by
  rw [toHadamardDegadget_hadamards_getD x hu, toHadamardDegadget_hadamards_getD x hv]
  simp only [toHadamardDegadget, List.mem_map, List.mem_range, Prod.mk.injEq, not_exists, not_and]
  intro r _ h1 h2
  omega

private lemma getD_eq_getElem {α : Type*} (l : List α) (i : ℕ) (d : α) (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

/-- The reduced directed graph `G'` of `toHadamardDegadget x` is isomorphic to `x.graph` via
indexing `x.graph.distinctVertices` (`main.tex:360-361`). -/
theorem dirAdj_reduced_toHadamardDegadget_iff (x : FeedbackVertexSetInstance) (u v : ℕ) :
    (degadgetReducedGraph (toHadamardDegadget x)).DirAdj u v ↔
      u < x.graph.distinctVertices.length ∧ v < x.graph.distinctVertices.length ∧
        x.graph.DirAdj (x.graph.distinctVertices.getD u 0)
          (x.graph.distinctVertices.getD v 0) := by
  set V := x.graph.distinctVertices
  set n := V.length
  set validEdges := x.graph.edges.filter fun e ↦ decide (e.1 ∈ V) && decide (e.2 ∈ V)
  rw [dirAdj_degadgetReducedGraph_iff, toHadamardDegadget_hadamards_length]
  refine and_congr_right fun hu ↦ and_congr_right fun hv ↦ ?_
  have hu_n : u < n := hu
  have hv_n : v < n := hv
  have hno_hh : ¬ (u ≠ v ∧ (((toHadamardDegadget x).hadamards.getD u (0, 0)).1,
      ((toHadamardDegadget x).hadamards.getD v (0, 0)).2) ∈ (toHadamardDegadget x).hadamards) :=
    fun ⟨hne, hmem⟩ ↦ toHadamardDegadget_not_hh x hu hv hne hmem
  simp only [hno_hh, false_or]
  rw [toHadamardDegadget_hadamards_getD x hu, toHadamardDegadget_hadamards_getD x hv]
  have hplen : (toHadamardDegadget x).paulis.length = validEdges.length := by
    simp [toHadamardDegadget, validEdges, V]
  have hpZ : ∀ j (hj : j < validEdges.length) (q : ℕ) (hq : q < 2 * n),
      pauliHasZ (toHadamardDegadget x) j q =
        decide (q = V.idxOf (validEdges[j].1) + n ∨ q = V.idxOf (validEdges[j].2)) := by
    intro j hj q hq
    simp only [pauliHasZ, toHadamardDegadget, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some,
      List.getElem?_range hq, V, n, validEdges]
  have hVu : V.getD u 0 ∈ x.graph.vertices := by
    rw [← mem_distinctVertices, getD_eq_getElem V u 0 hu_n]
    exact List.getElem_mem hu_n
  have hVv : V.getD v 0 ∈ x.graph.vertices := by
    rw [← mem_distinctVertices, getD_eq_getElem V v 0 hv_n]
    exact List.getElem_mem hv_n
  have hnodup : V.Nodup := nodup_distinctVertices x.graph
  constructor
  · rintro ⟨j, hj, h1, h2⟩
    rw [hplen] at hj
    rw [hpZ j hj (u + n) (by omega), decide_eq_true_eq] at h1
    rw [hpZ j hj v (by omega), decide_eq_true_eq] at h2
    have he_mem : validEdges[j] ∈ validEdges := List.getElem_mem hj
    have he_filt := List.mem_filter.mp he_mem
    have he_edge : validEdges[j] ∈ x.graph.edges := he_filt.1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at he_filt
    have hidx1_lt : V.idxOf validEdges[j].1 < n := List.idxOf_lt_length_of_mem he_filt.2.1
    have hidx2_lt : V.idxOf validEdges[j].2 < n := List.idxOf_lt_length_of_mem he_filt.2.2
    have hu_eq : u = V.idxOf validEdges[j].1 := by omega
    have hv_eq : v = V.idxOf validEdges[j].2 := by omega
    have he1 : V.getD u 0 = validEdges[j].1 := by
      rw [getD_eq_getElem V u 0 hu_n]
      have : V[u] = V[V.idxOf validEdges[j].1] := by congr 1
      rw [this]; exact List.getElem_idxOf hidx1_lt
    have he2 : V.getD v 0 = validEdges[j].2 := by
      rw [getD_eq_getElem V v 0 hv_n]
      have : V[v] = V[V.idxOf validEdges[j].2] := by congr 1
      rw [this]; exact List.getElem_idxOf hidx2_lt
    refine ⟨hVu, hVv, ?_⟩
    rw [he1, he2]
    exact he_edge
  · rintro ⟨_, _, hedge⟩
    have he_mem : (V.getD u 0, V.getD v 0) ∈ validEdges := by
      simp only [validEdges, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
        mem_distinctVertices, V]
      exact ⟨hedge, hVu, hVv⟩
    obtain ⟨j, hj, heq⟩ := List.getElem_of_mem he_mem
    refine ⟨j, hplen.symm ▸ hj, ?_, ?_⟩
    · rw [hpZ j hj (u + n) (by omega), decide_eq_true_eq]
      left
      have h1 : validEdges[j].1 = V[u] := by
        rw [heq]; exact getD_eq_getElem V u 0 hu_n
      rw [h1, hnodup.idxOf_getElem u hu_n]
    · rw [hpZ j hj v (by omega), decide_eq_true_eq]
      right
      have h2 : validEdges[j].2 = V[v] := by
        rw [heq]; exact getD_eq_getElem V v 0 hv_n
      rw [h2, hnodup.idxOf_getElem v hv_n]

/-- Correctness of the reduction `toHadamardDegadget` (`main.tex:359-363`). -/
theorem toHadamardDegadget_mem_iff (x : FeedbackVertexSetInstance) :
    toHadamardDegadget x ∈ HadamardDegadget ↔ x ∈ FeedbackVertexSet := by
  obtain ⟨G, k⟩ := x
  set V := G.distinctVertices
  set n := V.length
  have hnodup : V.Nodup := nodup_distinctVertices G
  rw [HadamardDegadget, Set.mem_ofPred_eq, mem_FeedbackVertexSet_iff]
  constructor
  · rintro ⟨X, hX, hcard, hacyc⟩
    have hred := (isDirAcyclic_degadgetGraph_iff_reduced _ hX).mp hacyc
    obtain ⟨f, _, hf⟩ := exists_rank_of_isDirAcyclic hred
    let R : Finset ℕ := X.image (fun i ↦ V.getD i 0)
    refine ⟨R, fun v hv ↦ ?_, (Finset.card_image_le).trans hcard, ?_⟩
    · obtain ⟨i, hiX, rfl⟩ := Finset.mem_image.mp hv
      have hi : i < n := by
        have := hX i hiX; rwa [toHadamardDegadget_hadamards_length] at this
      rw [← mem_distinctVertices, getD_eq_getElem V i 0 hi]
      exact List.getElem_mem hi
    · refine isDirAcyclic_of_rank (f := fun v ↦ f (V.idxOf v)) fun u v huv ↦ ?_
      rw [dirAdj_deleteVerts] at huv
      obtain ⟨hGuv, huR, hvR⟩ := huv
      have huV : u ∈ V := mem_distinctVertices.mpr hGuv.1
      have hvV : v ∈ V := mem_distinctVertices.mpr hGuv.2.1
      have hiu : V.idxOf u < n := List.idxOf_lt_length_of_mem huV
      have hiv : V.idxOf v < n := List.idxOf_lt_length_of_mem hvV
      have hgetu : V.getD (V.idxOf u) 0 = u := by
        rw [getD_eq_getElem V _ 0 hiu]; exact List.getElem_idxOf hiu
      have hgetv : V.getD (V.idxOf v) 0 = v := by
        rw [getD_eq_getElem V _ 0 hiv]; exact List.getElem_idxOf hiv
      have hiuX : V.idxOf u ∉ X := fun hmem ↦ huR (Finset.mem_image.mpr ⟨_, hmem, hgetu⟩)
      have hivX : V.idxOf v ∉ X := fun hmem ↦ hvR (Finset.mem_image.mpr ⟨_, hmem, hgetv⟩)
      refine hf _ _ (dirAdj_deleteVerts.mpr ⟨?_, hiuX, hivX⟩)
      rw [dirAdj_reduced_toHadamardDegadget_iff]
      exact ⟨hiu, hiv, hgetu.symm ▸ hgetv.symm ▸ hGuv⟩
  · rintro ⟨R, hRV, hcard, hacyc⟩
    obtain ⟨f, _, hf⟩ := exists_rank_of_isDirAcyclic hacyc
    let X : Finset ℕ := R.image (fun v ↦ V.idxOf v)
    have hX : ∀ i ∈ X, i < (toHadamardDegadget ⟨G, k⟩).hadamards.length := by
      intro i hi
      rw [toHadamardDegadget_hadamards_length]
      obtain ⟨v, hvR, rfl⟩ := Finset.mem_image.mp hi
      exact List.idxOf_lt_length_of_mem (mem_distinctVertices.mpr (hRV v hvR))
    refine ⟨X, hX, Finset.card_image_le.trans hcard,
      (isDirAcyclic_degadgetGraph_iff_reduced _ hX).mpr ?_⟩
    refine isDirAcyclic_of_rank (f := fun i ↦ f (V.getD i 0)) fun u v huv ↦ ?_
    rw [dirAdj_deleteVerts, dirAdj_reduced_toHadamardDegadget_iff] at huv
    obtain ⟨⟨hu, hv, hGuv⟩, huX, hvX⟩ := huv
    have hu_n : u < n := hu
    have hv_n : v < n := hv
    have hgetu_idx : V.idxOf (V.getD u 0) = u := by
      rw [getD_eq_getElem V u 0 hu_n, hnodup.idxOf_getElem u hu_n]
    have hgetv_idx : V.idxOf (V.getD v 0) = v := by
      rw [getD_eq_getElem V v 0 hv_n, hnodup.idxOf_getElem v hv_n]
    have huR : V.getD u 0 ∉ R := fun hmem ↦ huX (Finset.mem_image.mpr ⟨_, hmem, hgetu_idx⟩)
    have hvR : V.getD v 0 ∉ R := fun hmem ↦ hvX (Finset.mem_image.mpr ⟨_, hmem, hgetv_idx⟩)
    exact hf _ _ (dirAdj_deleteVerts.mpr ⟨hGuv, huR, hvR⟩)

/-- `toHadamardDegadget` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_toHadamardDegadget :
    ComputableInPolyTime toHadamardDegadget encFeedbackVertexSet encHadamardDegadget := by
  have hV : ComputableInPolyTime (fun x : FeedbackVertexSetInstance ↦ x.graph.distinctVertices)
      encFeedbackVertexSet (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp (by fun_prop)
  have hn : ComputableInPolyTime
      (fun x : FeedbackVertexSetInstance ↦ x.graph.distinctVertices.length)
      encFeedbackVertexSet encUnary := (length_list encNat).comp hV
  have h2n : ComputableInPolyTime
      (fun x : FeedbackVertexSetInstance ↦ 2 * x.graph.distinctVertices.length)
      encFeedbackVertexSet encUnary := by
    have : (fun x : FeedbackVertexSetInstance ↦ 2 * x.graph.distinctVertices.length) =
        fun x ↦ x.graph.distinctVertices.length + x.graph.distinctVertices.length := by
      funext x; omega
    rw [this]; exact unary_add.comp (hn.prod hn)
  have hvalid : ComputableInPolyTime
      (fun x : FeedbackVertexSetInstance ↦
        x.graph.edges.filter fun e ↦
          decide (e.1 ∈ x.graph.distinctVertices) && decide (e.2 ∈ x.graph.distinctVertices))
      encFeedbackVertexSet (encList (encPair encNat encNat)) := by
    exact filterWithInput (encGraph_edges_polyTime (by fun_prop)) (by fun_prop)
  have hpauliOne : ComputableInPolyTime
      (fun p : FeedbackVertexSetInstance × (ℕ × ℕ) ↦
        (List.range (2 * p.1.graph.distinctVertices.length)).map fun w ↦
          decide (w = p.1.graph.distinctVertices.idxOf p.2.1 + p.1.graph.distinctVertices.length ∨
            w = p.1.graph.distinctVertices.idxOf p.2.2))
      (encPair encFeedbackVertexSet (encPair encNat encNat)) encBits := by
    refine mapToBitsWithInput (range.comp (h2n.comp (fst _ _))) ?_
    have hidx1 : ComputableInPolyTime
        (fun q : (FeedbackVertexSetInstance × (ℕ × ℕ)) × ℕ ↦
          q.1.1.graph.distinctVertices.idxOf q.1.2.1)
        (encPair (encPair encFeedbackVertexSet (encPair encNat encNat)) encUnary) encUnary :=
      idxOfWithInput (hV.comp ((fst _ _).comp (fst _ _))) (by fun_prop)
    have hidx2 : ComputableInPolyTime
        (fun q : (FeedbackVertexSetInstance × (ℕ × ℕ)) × ℕ ↦
          q.1.1.graph.distinctVertices.idxOf q.1.2.2)
        (encPair (encPair encFeedbackVertexSet (encPair encNat encNat)) encUnary) encUnary :=
      idxOfWithInput (hV.comp ((fst _ _).comp (fst _ _))) (by fun_prop)
    have hlen : ComputableInPolyTime
        (fun q : (FeedbackVertexSetInstance × (ℕ × ℕ)) × ℕ ↦
          q.1.1.graph.distinctVertices.length)
        (encPair (encPair encFeedbackVertexSet (encPair encNat encNat)) encUnary) encUnary :=
      hn.comp ((fst _ _).comp (fst _ _))
    have hsum : ComputableInPolyTime
        (fun q : (FeedbackVertexSetInstance × (ℕ × ℕ)) × ℕ ↦
          q.1.1.graph.distinctVertices.idxOf q.1.2.1 + q.1.1.graph.distinctVertices.length)
        (encPair (encPair encFeedbackVertexSet (encPair encNat encNat)) encUnary) encUnary :=
      unary_add.comp (hidx1.prod hlen)
    have hbool : (fun q : (FeedbackVertexSetInstance × (ℕ × ℕ)) × ℕ ↦
        decide (q.2 = q.1.1.graph.distinctVertices.idxOf q.1.2.1 +
          q.1.1.graph.distinctVertices.length ∨
          q.2 = q.1.1.graph.distinctVertices.idxOf q.1.2.2)) =
        fun q ↦ (decide (q.2 = q.1.1.graph.distinctVertices.idxOf q.1.2.1 +
          q.1.1.graph.distinctVertices.length)) ||
          decide (q.2 = q.1.1.graph.distinctVertices.idxOf q.1.2.2) := by
      funext q; simp
    rw [hbool]
    exact bool_or.comp
      ((decide_eq' (snd _ _) hsum).prod
        (decide_eq' (snd _ _) hidx2))
  have hpaulis : ComputableInPolyTime (fun x ↦ (toHadamardDegadget x).paulis)
      encFeedbackVertexSet (encList encBits) :=
    mapWithInput hvalid hpauliOne
  have hhad : ComputableInPolyTime (fun x ↦ (toHadamardDegadget x).hadamards)
      encFeedbackVertexSet (encList (encPair encNat encNat)) := by
    refine mapWithInput (range.comp hn) ?_
    have hu : ComputableInPolyTime (fun p : FeedbackVertexSetInstance × ℕ ↦ p.2)
        (encPair encFeedbackVertexSet encUnary) encNat :=
      unary_to_binary.comp (snd _ _)
    have hsum : ComputableInPolyTime
        (fun p : FeedbackVertexSetInstance × ℕ ↦ p.2 + p.1.graph.distinctVertices.length)
        (encPair encFeedbackVertexSet encUnary) encNat :=
      unary_to_binary.comp (unary_add.comp ((snd _ _).prod (hn.comp (fst _ _))))
    exact hu.prod hsum
  have hnq : ComputableInPolyTime (fun x ↦ (toHadamardDegadget x).numQubits)
      encFeedbackVertexSet encNat := unary_to_binary.comp h2n
  have hmk : toHadamardDegadget = fun x ↦
      ⟨(toHadamardDegadget x).numQubits, (toHadamardDegadget x).paulis,
        (toHadamardDegadget x).hadamards, x.bound⟩ := by
    funext x; rfl
  rw [hmk]
  exact encHadamardDegadget_mk_polyTime hnq hpaulis hhad (by fun_prop)

/-- Polynomial-time many-one reduction from `FeedbackVertexSet` to `HadamardDegadget`. -/
theorem polyTimeReducible_FeedbackVertexSet_HadamardDegadget :
    PolyTimeReducible encFeedbackVertexSet encHadamardDegadget
      FeedbackVertexSet HadamardDegadget :=
  ⟨toHadamardDegadget, computableInPolyTime_toHadamardDegadget,
    fun x ↦ (toHadamardDegadget_mem_iff x).symm⟩

/-- **Theorem 1** (`main.tex:352-354`): The Hadamard gate degadgetization problem is NP-hard
(proved unconditionally under standard Lean axioms by polynomial-time many-one reduction from
`Cslib.Complexity.FeedbackVertexSet`). -/
theorem hadamardDegadget_npHard : NPHard encHadamardDegadget HadamardDegadget :=
  FeedbackVertexSet_npHard.trans polyTimeReducible_FeedbackVertexSet_HadamardDegadget

/-- Concrete non-vacuity and sharpness witness for `HadamardDegadget`: on the directed 2-cycle
`0 ↔ 1`, `toHadamardDegadget` with bound `1` is a YES-instance while bound `0` is a NO-instance. -/
theorem hadamardDegadget_twoCycle_witness :
    toHadamardDegadget ⟨⟨[0, 1], [(0, 1), (1, 0)]⟩, 1⟩ ∈ HadamardDegadget ∧
      toHadamardDegadget ⟨⟨[0, 1], [(0, 1), (1, 0)]⟩, 0⟩ ∉ HadamardDegadget := by
  rw [toHadamardDegadget_mem_iff, toHadamardDegadget_mem_iff, mem_FeedbackVertexSet_iff,
    mem_FeedbackVertexSet_iff]
  constructor
  · refine ⟨{0}, by simp, by simp, isDirAcyclic_of_rank (f := fun _ ↦ 0) fun u v huv ↦ ?_⟩
    rw [dirAdj_deleteVerts] at huv
    obtain ⟨⟨_, _, he⟩, hu0, hv0⟩ := huv
    simp only [Finset.mem_singleton] at hu0 hv0
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at he
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (hu0 rfl).elim
    · exact (hv0 rfl).elim
  · rintro ⟨R, _, hcard, hacyc⟩
    have hR : R = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    subst hR
    refine hacyc [0, 1] (isDirCycle_iff.mpr ⟨by simp, by simp, ?_⟩)
    rw [Cycle.chain_coe_cons]
    simp only [List.cons_append, List.nil_append, List.isChain_cons_cons,
      List.isChain_singleton, and_true]
    exact ⟨dirAdj_deleteVerts.mpr ⟨⟨by simp, by simp, by simp⟩, by simp, by simp⟩,
      dirAdj_deleteVerts.mpr ⟨⟨by simp, by simp, by simp⟩, by simp, by simp⟩⟩

end Papers.arxiv_2407_10171
