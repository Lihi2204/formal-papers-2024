module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Grier, Jackson Morris, "Quantum
   Threshold is Powerful", arXiv:2411.04953, https://arxiv.org/abs/2411.04953. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_04953.Defs
public import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parallel Composition, Routing Gadgets, and Subregister Lifting

This module develops depth-preserving parallel composition of disjointly supported
`LayeredCircuit`s, parallel independent copies, zero-ancilla `CNOT` and `SWAP` realizations across
the standard gate sets, and subregister lifting of approximate/exact gate implementations.

## Main definitions

* `LayeredCircuit.parallel`, `LayeredCircuit.parallelList`, `LayeredCircuit.parallelCopies`:
  depth-preserving parallel composition on disjoint wire subsets.
* `swapGate`, `HasCNOT`, `HasSwap`, `HasMaj9`, `swapTwoQubits`.
* `ZeroOnAncillas`: predicate stating that a register state has ancilla qubits fixed to `|0⟩`.

## Main results

* `circuit_commute_of_disjoint`: flat circuits on disjoint wire sets commute.
* `LayeredCircuit.matrix_parallelCopies`: matrix entries of parallel copies factor as products.
* `approxImplements_mapWires`, `exactImplements_mapWires`: lift gate implementations to arbitrary
  wire embeddings whenever ancillas are initialized to `|0⟩`.
* `measureProb_swapTwoQubits`, `measureProb_embedZero_bit`: measurement probability invariance
  under qubit swaps and ancilla padding.
-/

public section

namespace Papers.arxiv_2411_04953

open Cslib.Quantum Matrix Finset

/-! ### Commutativity of Disjoint Circuits -/

private theorem gate_commute_circuit {n : ℕ} (g : PlacedGate n) (C : Circuit n)
    (h : ∀ g' ∈ C, PlacedGateDisjoint g g') :
    g.matrix * Circuit.matrix C = Circuit.matrix C * g.matrix := by
  induction C with
  | nil => simp
  | cons g' C ih =>
    rw [Circuit.matrix_cons]
    have h1 : g.matrix * g'.matrix = g'.matrix * g.matrix :=
      placedGateDisjoint_commute (h g' List.mem_cons_self)
    have h2 : g.matrix * Circuit.matrix C = Circuit.matrix C * g.matrix :=
      ih fun g'' hg'' => h g'' (List.mem_cons_of_mem _ hg'')
    calc
      g.matrix * (Circuit.matrix C * g'.matrix)
          = (g.matrix * Circuit.matrix C) * g'.matrix := (mul_assoc _ _ _).symm
      _ = (Circuit.matrix C * g.matrix) * g'.matrix := by rw [h2]
      _ = Circuit.matrix C * (g.matrix * g'.matrix) := mul_assoc _ _ _
      _ = Circuit.matrix C * (g'.matrix * g.matrix) := by rw [h1]
      _ = (Circuit.matrix C * g'.matrix) * g.matrix := (mul_assoc _ _ _).symm

/-- Two flat circuits acting on disjoint sets of wires commute. -/
theorem circuit_commute_of_disjoint {n : ℕ} {C₁ C₂ : Circuit n}
    (h : ∀ g₁ ∈ C₁, ∀ g₂ ∈ C₂, PlacedGateDisjoint g₁ g₂) :
    Circuit.matrix C₁ * Circuit.matrix C₂ = Circuit.matrix C₂ * Circuit.matrix C₁ := by
  induction C₁ with
  | nil => simp
  | cons g₁ C₁ ih =>
    rw [Circuit.matrix_cons]
    have h1 : g₁.matrix * Circuit.matrix C₂ = Circuit.matrix C₂ * g₁.matrix :=
      gate_commute_circuit g₁ C₂ (h g₁ List.mem_cons_self)
    have h2 : Circuit.matrix C₁ * Circuit.matrix C₂ = Circuit.matrix C₂ * Circuit.matrix C₁ :=
      ih fun g hg => h g (List.mem_cons_of_mem _ hg)
    calc
      (Circuit.matrix C₁ * g₁.matrix) * Circuit.matrix C₂
          = Circuit.matrix C₁ * (g₁.matrix * Circuit.matrix C₂) := mul_assoc _ _ _
      _ = Circuit.matrix C₁ * (Circuit.matrix C₂ * g₁.matrix) := by rw [h1]
      _ = (Circuit.matrix C₁ * Circuit.matrix C₂) * g₁.matrix := (mul_assoc _ _ _).symm
      _ = (Circuit.matrix C₂ * Circuit.matrix C₁) * g₁.matrix := by rw [h2]
      _ = Circuit.matrix C₂ * (Circuit.matrix C₁ * g₁.matrix) := mul_assoc _ _ _

private theorem placedGateDisjoint_of_supported {n : ℕ} {S₁ S₂ : Finset (Fin n)}
    (hD : Disjoint S₁ S₂) {g₁ g₂ : PlacedGate n}
    (h₁ : ∀ i, g₁.wires i ∈ S₁) (h₂ : ∀ j, g₂.wires j ∈ S₂) :
    PlacedGateDisjoint g₁ g₂ := by
  rw [placedGateDisjoint_iff]
  intro i j hij
  exact Finset.disjoint_left.mp hD (h₁ i) (hij ▸ h₂ j)

/-! ### Parallel Composition of Layered Circuits -/

namespace LayeredCircuit

private def mergeLayer {n : ℕ} (L₁ L₂ : CircuitLayer n)
    (hdisj : ∀ g₁ ∈ L₁.multis, ∀ g₂ ∈ L₂.multis, PlacedGateDisjoint g₁ g₂) :
    CircuitLayer n where
  singles := L₁.singles ++ L₂.singles
  multis := L₁.multis ++ L₂.multis
  singles_arity := fun g hg =>
    (List.mem_append.mp hg).elim (L₁.singles_arity g) (L₂.singles_arity g)
  multis_disjoint :=
    List.pairwise_append.mpr ⟨L₁.multis_disjoint, L₂.multis_disjoint, hdisj⟩

private def mergeLayerLists {n : ℕ} :
    (Ls₁ Ls₂ : List (CircuitLayer n)) →
    (∀ L₁ ∈ Ls₁, ∀ L₂ ∈ Ls₂, ∀ g₁ ∈ L₁.multis, ∀ g₂ ∈ L₂.multis, PlacedGateDisjoint g₁ g₂) →
    List (CircuitLayer n)
  | [], Ls₂, _ => Ls₂
  | L₁ :: Ls₁, [], _ => L₁ :: Ls₁
  | L₁ :: Ls₁, L₂ :: Ls₂, h =>
    mergeLayer L₁ L₂ (h L₁ List.mem_cons_self L₂ List.mem_cons_self) ::
      mergeLayerLists Ls₁ Ls₂ (fun A hA B hB =>
        h A (List.mem_cons_of_mem _ hA) B (List.mem_cons_of_mem _ hB))

private theorem length_mergeLayerLists {n : ℕ} (Ls₁ Ls₂ : List (CircuitLayer n))
    (h : ∀ L₁ ∈ Ls₁, ∀ L₂ ∈ Ls₂, ∀ g₁ ∈ L₁.multis, ∀ g₂ ∈ L₂.multis, PlacedGateDisjoint g₁ g₂) :
    (mergeLayerLists Ls₁ Ls₂ h).length = max Ls₁.length Ls₂.length := by
  induction Ls₁ generalizing Ls₂ with
  | nil => simp [mergeLayerLists]
  | cons L₁ Ls₁ ih =>
    cases Ls₂ with
    | nil => simp [mergeLayerLists]
    | cons L₂ Ls₂ =>
      simp only [mergeLayerLists, List.length_cons, ih, Nat.succ_max_succ]

private theorem size_mergeLayerLists {n : ℕ} (Ls₁ Ls₂ : List (CircuitLayer n))
    (h : ∀ L₁ ∈ Ls₁, ∀ L₂ ∈ Ls₂, ∀ g₁ ∈ L₁.multis, ∀ g₂ ∈ L₂.multis, PlacedGateDisjoint g₁ g₂) :
    ((mergeLayerLists Ls₁ Ls₂ h).map fun L => L.multis.length).sum =
      (Ls₁.map fun L => L.multis.length).sum + (Ls₂.map fun L => L.multis.length).sum := by
  induction Ls₁ generalizing Ls₂ with
  | nil => simp [mergeLayerLists]
  | cons L₁ Ls₁ ih =>
    cases Ls₂ with
    | nil => simp [mergeLayerLists]
    | cons L₂ Ls₂ =>
      simp only [mergeLayerLists, mergeLayer, List.map_cons, List.sum_cons, List.length_append, ih]
      omega

private theorem mem_mergeLayerLists_multis {n : ℕ} (Ls₁ Ls₂ : List (CircuitLayer n))
    (h : ∀ L₁ ∈ Ls₁, ∀ L₂ ∈ Ls₂, ∀ g₁ ∈ L₁.multis, ∀ g₂ ∈ L₂.multis, PlacedGateDisjoint g₁ g₂)
    {L : CircuitLayer n} (hL : L ∈ mergeLayerLists Ls₁ Ls₂ h) {g : PlacedGate n}
    (hg : g ∈ L.multis) :
    (∃ L₁ ∈ Ls₁, g ∈ L₁.multis) ∨ (∃ L₂ ∈ Ls₂, g ∈ L₂.multis) := by
  induction Ls₁ generalizing Ls₂ with
  | nil => exact Or.inr ⟨L, hL, hg⟩
  | cons L₁ Ls₁ ih =>
    cases Ls₂ with
    | nil => exact Or.inl ⟨L, hL, hg⟩
    | cons L₂ Ls₂ =>
      simp only [mergeLayerLists, List.mem_cons] at hL
      rcases hL with rfl | htail
      · simp only [mergeLayer, List.mem_append] at hg
        rcases hg with h1 | h2
        · exact Or.inl ⟨L₁, List.mem_cons_self, h1⟩
        · exact Or.inr ⟨L₂, List.mem_cons_self, h2⟩
      · rcases ih Ls₂ _ htail with ⟨A, hA, hgA⟩ | ⟨B, hB, hgB⟩
        · exact Or.inl ⟨A, List.mem_cons_of_mem _ hA, hgA⟩
        · exact Or.inr ⟨B, List.mem_cons_of_mem _ hB, hgB⟩

private theorem mem_mergeLayerLists_singles {n : ℕ} (Ls₁ Ls₂ : List (CircuitLayer n))
    (h : ∀ L₁ ∈ Ls₁, ∀ L₂ ∈ Ls₂, ∀ g₁ ∈ L₁.multis, ∀ g₂ ∈ L₂.multis, PlacedGateDisjoint g₁ g₂)
    {L : CircuitLayer n} (hL : L ∈ mergeLayerLists Ls₁ Ls₂ h) {g : PlacedGate n}
    (hg : g ∈ L.singles) :
    (∃ L₁ ∈ Ls₁, g ∈ L₁.singles) ∨ (∃ L₂ ∈ Ls₂, g ∈ L₂.singles) := by
  induction Ls₁ generalizing Ls₂ with
  | nil => exact Or.inr ⟨L, hL, hg⟩
  | cons L₁ Ls₁ ih =>
    cases Ls₂ with
    | nil => exact Or.inl ⟨L, hL, hg⟩
    | cons L₂ Ls₂ =>
      simp only [mergeLayerLists, List.mem_cons] at hL
      rcases hL with rfl | htail
      · simp only [mergeLayer, List.mem_append] at hg
        rcases hg with h1 | h2
        · exact Or.inl ⟨L₁, List.mem_cons_self, h1⟩
        · exact Or.inr ⟨L₂, List.mem_cons_self, h2⟩
      · rcases ih Ls₂ _ htail with ⟨A, hA, hgA⟩ | ⟨B, hB, hgB⟩
        · exact Or.inl ⟨A, List.mem_cons_of_mem _ hA, hgA⟩
        · exact Or.inr ⟨B, List.mem_cons_of_mem _ hB, hgB⟩

private theorem matrix_mergeLayerLists {n : ℕ} {S₁ S₂ : Finset (Fin n)} (hD : Disjoint S₁ S₂)
    (Ls₁ Ls₂ : List (CircuitLayer n))
    (h₁ : ∀ L ∈ Ls₁, (∀ g ∈ L.singles, ∀ i, g.wires i ∈ S₁) ∧
      (∀ g ∈ L.multis, ∀ i, g.wires i ∈ S₁))
    (h₂ : ∀ L ∈ Ls₂, (∀ g ∈ L.singles, ∀ i, g.wires i ∈ S₂) ∧
      (∀ g ∈ L.multis, ∀ i, g.wires i ∈ S₂))
    (h : ∀ L₁ ∈ Ls₁, ∀ L₂ ∈ Ls₂, ∀ g₁ ∈ L₁.multis, ∀ g₂ ∈ L₂.multis, PlacedGateDisjoint g₁ g₂) :
    Circuit.matrix ((mergeLayerLists Ls₁ Ls₂ h).flatMap fun L => L.singles ++ L.multis) =
      Circuit.matrix (Ls₂.flatMap fun L => L.singles ++ L.multis) *
        Circuit.matrix (Ls₁.flatMap fun L => L.singles ++ L.multis) := by
  induction Ls₁ generalizing Ls₂ with
  | nil => simp [mergeLayerLists]
  | cons L₁ Ls₁ ih =>
    cases Ls₂ with
    | nil => simp [mergeLayerLists]
    | cons L₂ Ls₂ =>
      have h1L := h₁ L₁ List.mem_cons_self
      have h2L := h₂ L₂ List.mem_cons_self
      have h1t : ∀ L ∈ Ls₁, (∀ g ∈ L.singles, ∀ i, g.wires i ∈ S₁) ∧
          (∀ g ∈ L.multis, ∀ i, g.wires i ∈ S₁) :=
        fun L hL => h₁ L (List.mem_cons_of_mem _ hL)
      have h2t : ∀ L ∈ Ls₂, (∀ g ∈ L.singles, ∀ i, g.wires i ∈ S₂) ∧
          (∀ g ∈ L.multis, ∀ i, g.wires i ∈ S₂) :=
        fun L hL => h₂ L (List.mem_cons_of_mem _ hL)
      have ht : ∀ A ∈ Ls₁, ∀ B ∈ Ls₂, ∀ g₁ ∈ A.multis, ∀ g₂ ∈ B.multis, PlacedGateDisjoint g₁ g₂ :=
        fun A hA B hB => h A (List.mem_cons_of_mem _ hA) B (List.mem_cons_of_mem _ hB)
      have hih := ih Ls₂ h1t h2t ht
      simp only [mergeLayerLists, List.flatMap_cons, Circuit.matrix_append, hih]
      have hhead :
          Circuit.matrix
              (mergeLayer L₁ L₂ (h L₁ List.mem_cons_self L₂ List.mem_cons_self)).multis *
            Circuit.matrix
              (mergeLayer L₁ L₂ (h L₁ List.mem_cons_self L₂ List.mem_cons_self)).singles =
          (Circuit.matrix L₂.multis * Circuit.matrix L₂.singles) *
            (Circuit.matrix L₁.multis * Circuit.matrix L₁.singles) := by
        simp only [mergeLayer, Circuit.matrix_append]
        have hcomm : Circuit.matrix L₁.multis * Circuit.matrix L₂.singles =
            Circuit.matrix L₂.singles * Circuit.matrix L₁.multis :=
          circuit_commute_of_disjoint fun g₁ hg₁ g₂ hg₂ =>
            placedGateDisjoint_of_supported hD (h1L.2 g₁ hg₁) (h2L.1 g₂ hg₂)
        calc
          (Circuit.matrix L₂.multis * Circuit.matrix L₁.multis) *
              (Circuit.matrix L₂.singles * Circuit.matrix L₁.singles)
              = Circuit.matrix L₂.multis * (Circuit.matrix L₁.multis * Circuit.matrix L₂.singles) *
                  Circuit.matrix L₁.singles := by simp only [mul_assoc]
          _ = Circuit.matrix L₂.multis * (Circuit.matrix L₂.singles * Circuit.matrix L₁.multis) *
                  Circuit.matrix L₁.singles := by rw [hcomm]
          _ = (Circuit.matrix L₂.multis * Circuit.matrix L₂.singles) *
                  (Circuit.matrix L₁.multis * Circuit.matrix L₁.singles) := by simp only [mul_assoc]
      have hcomm2 : Circuit.matrix (Ls₁.flatMap fun L => L.singles ++ L.multis) *
            (Circuit.matrix L₂.multis * Circuit.matrix L₂.singles) =
          (Circuit.matrix L₂.multis * Circuit.matrix L₂.singles) *
            Circuit.matrix (Ls₁.flatMap fun L => L.singles ++ L.multis) := by
        rw [← Circuit.matrix_append]
        refine circuit_commute_of_disjoint fun g₁ hg₁ g₂ hg₂ => ?_
        rw [List.mem_flatMap] at hg₁
        obtain ⟨L, hL, hgL⟩ := hg₁
        have hw₁ : ∀ i, g₁.wires i ∈ S₁ :=
          (List.mem_append.mp hgL).elim ((h1t L hL).1 g₁) ((h1t L hL).2 g₁)
        have hw₂ : ∀ j, g₂.wires j ∈ S₂ :=
          (List.mem_append.mp hg₂).elim (h2L.1 g₂) (h2L.2 g₂)
        exact placedGateDisjoint_of_supported hD hw₁ hw₂
      rw [hhead]
      calc
        (Circuit.matrix (Ls₂.flatMap fun L => L.singles ++ L.multis) *
            Circuit.matrix (Ls₁.flatMap fun L => L.singles ++ L.multis)) *
            ((Circuit.matrix L₂.multis * Circuit.matrix L₂.singles) *
              (Circuit.matrix L₁.multis * Circuit.matrix L₁.singles))
            = Circuit.matrix (Ls₂.flatMap fun L => L.singles ++ L.multis) *
                (Circuit.matrix (Ls₁.flatMap fun L => L.singles ++ L.multis) *
                  (Circuit.matrix L₂.multis * Circuit.matrix L₂.singles)) *
                (Circuit.matrix L₁.multis * Circuit.matrix L₁.singles) := by simp only [mul_assoc]
        _ = Circuit.matrix (Ls₂.flatMap fun L => L.singles ++ L.multis) *
                ((Circuit.matrix L₂.multis * Circuit.matrix L₂.singles) *
                  Circuit.matrix (Ls₁.flatMap fun L => L.singles ++ L.multis)) *
                (Circuit.matrix L₁.multis * Circuit.matrix L₁.singles) := by rw [hcomm2]
        _ = (Circuit.matrix (Ls₂.flatMap fun L => L.singles ++ L.multis) *
                (Circuit.matrix L₂.multis * Circuit.matrix L₂.singles)) *
              (Circuit.matrix (Ls₁.flatMap fun L => L.singles ++ L.multis) *
                (Circuit.matrix L₁.multis * Circuit.matrix L₁.singles)) := by simp only [mul_assoc]

/-- Parallel composition of two layered circuits acting on disjoint wire subsets `S₁, S₂`. -/
def parallel {n : ℕ} {S₁ S₂ : Finset (Fin n)} (C₁ C₂ : LayeredCircuit n)
    (hS₁ : C₁.SupportedOn S₁) (hS₂ : C₂.SupportedOn S₂) (hD : Disjoint S₁ S₂) :
    LayeredCircuit n where
  layers := mergeLayerLists C₁.layers C₂.layers fun L₁ hL₁ L₂ hL₂ g₁ hg₁ g₂ hg₂ =>
    placedGateDisjoint_of_supported hD
      (((supportedOn_iff.mp hS₁).1 L₁ hL₁).2 g₁ hg₁)
      (((supportedOn_iff.mp hS₂).1 L₂ hL₂).2 g₂ hg₂)
  finalSingles := C₁.finalSingles ++ C₂.finalSingles
  finalSingles_arity := fun g hg =>
    (List.mem_append.mp hg).elim (C₁.finalSingles_arity g) (C₂.finalSingles_arity g)

@[simp]
theorem depth_parallel {n : ℕ} {S₁ S₂ : Finset (Fin n)} (C₁ C₂ : LayeredCircuit n)
    (hS₁ : C₁.SupportedOn S₁) (hS₂ : C₂.SupportedOn S₂) (hD : Disjoint S₁ S₂) :
    (parallel C₁ C₂ hS₁ hS₂ hD).depth = max C₁.depth C₂.depth := by
  rw [depth_eq, depth_eq, depth_eq]
  exact length_mergeLayerLists C₁.layers C₂.layers _

@[simp]
theorem size_parallel {n : ℕ} {S₁ S₂ : Finset (Fin n)} (C₁ C₂ : LayeredCircuit n)
    (hS₁ : C₁.SupportedOn S₁) (hS₂ : C₂.SupportedOn S₂) (hD : Disjoint S₁ S₂) :
    (parallel C₁ C₂ hS₁ hS₂ hD).size = C₁.size + C₂.size := by
  rw [size_eq, size_eq, size_eq]
  exact size_mergeLayerLists C₁.layers C₂.layers _

theorem isOver_parallel {n : ℕ} {B : Set (Σ k, Gate k)} {S₁ S₂ : Finset (Fin n)}
    {C₁ C₂ : LayeredCircuit n} (hS₁ : C₁.SupportedOn S₁) (hS₂ : C₂.SupportedOn S₂)
    (hD : Disjoint S₁ S₂) (h₁ : C₁.IsOver B) (h₂ : C₂.IsOver B) :
    (parallel C₁ C₂ hS₁ hS₂ hD).IsOver B := by
  rw [isOver_iff]
  intro L hL g hg
  rcases mem_mergeLayerLists_multis C₁.layers C₂.layers _ hL hg with ⟨A, hA, hgA⟩ | ⟨A, hA, hgA⟩
  · exact (isOver_iff.mp h₁) A hA g hgA
  · exact (isOver_iff.mp h₂) A hA g hgA

theorem supportedOn_parallel {n : ℕ} {S₁ S₂ : Finset (Fin n)} (C₁ C₂ : LayeredCircuit n)
    (hS₁ : C₁.SupportedOn S₁) (hS₂ : C₂.SupportedOn S₂) (hD : Disjoint S₁ S₂) :
    (parallel C₁ C₂ hS₁ hS₂ hD).SupportedOn (S₁ ∪ S₂) := by
  rw [supportedOn_iff]
  refine ⟨fun L hL => ⟨fun g hg i => ?_, fun g hg i => ?_⟩, fun g hg i => ?_⟩
  · rcases mem_mergeLayerLists_singles C₁.layers C₂.layers _ hL hg with ⟨A, hA, hgA⟩ | ⟨A, hA, hgA⟩
    · exact Finset.mem_union_left S₂ (((supportedOn_iff.mp hS₁).1 A hA).1 g hgA i)
    · exact Finset.mem_union_right S₁ (((supportedOn_iff.mp hS₂).1 A hA).1 g hgA i)
  · rcases mem_mergeLayerLists_multis C₁.layers C₂.layers _ hL hg with ⟨A, hA, hgA⟩ | ⟨A, hA, hgA⟩
    · exact Finset.mem_union_left S₂ (((supportedOn_iff.mp hS₁).1 A hA).2 g hgA i)
    · exact Finset.mem_union_right S₁ (((supportedOn_iff.mp hS₂).1 A hA).2 g hgA i)
  · rcases List.mem_append.mp hg with h1 | h2
    · exact Finset.mem_union_left S₂ ((supportedOn_iff.mp hS₁).2 g h1 i)
    · exact Finset.mem_union_right S₁ ((supportedOn_iff.mp hS₂).2 g h2 i)

theorem matrix_parallel {n : ℕ} {S₁ S₂ : Finset (Fin n)} (C₁ C₂ : LayeredCircuit n)
    (hS₁ : C₁.SupportedOn S₁) (hS₂ : C₂.SupportedOn S₂) (hD : Disjoint S₁ S₂) :
    (parallel C₁ C₂ hS₁ hS₂ hD).matrix = C₂.matrix * C₁.matrix := by
  rw [matrix_eq, matrix_eq, matrix_eq, toCircuit_eq, toCircuit_eq, toCircuit_eq]
  simp only [parallel, Circuit.matrix_append]
  rw [matrix_mergeLayerLists hD C₁.layers C₂.layers (supportedOn_iff.mp hS₁).1
    (supportedOn_iff.mp hS₂).1]
  have hcomm : Circuit.matrix C₁.finalSingles *
        Circuit.matrix (C₂.layers.flatMap fun L => L.singles ++ L.multis) =
      Circuit.matrix (C₂.layers.flatMap fun L => L.singles ++ L.multis) *
        Circuit.matrix C₁.finalSingles := by
    refine circuit_commute_of_disjoint fun g₁ hg₁ g₂ hg₂ => ?_
    rw [List.mem_flatMap] at hg₂
    obtain ⟨L, hL, hgL⟩ := hg₂
    have hw₂ : ∀ j, g₂.wires j ∈ S₂ :=
      (List.mem_append.mp hgL).elim (((supportedOn_iff.mp hS₂).1 L hL).1 g₂)
        (((supportedOn_iff.mp hS₂).1 L hL).2 g₂)
    exact placedGateDisjoint_of_supported hD ((supportedOn_iff.mp hS₁).2 g₁ hg₁) hw₂
  calc
    (Circuit.matrix C₂.finalSingles * Circuit.matrix C₁.finalSingles) *
        (Circuit.matrix (C₂.layers.flatMap fun L => L.singles ++ L.multis) *
          Circuit.matrix (C₁.layers.flatMap fun L => L.singles ++ L.multis))
        = Circuit.matrix C₂.finalSingles *
            (Circuit.matrix C₁.finalSingles *
              Circuit.matrix (C₂.layers.flatMap fun L => L.singles ++ L.multis)) *
            Circuit.matrix (C₁.layers.flatMap fun L => L.singles ++ L.multis) := by
          simp only [mul_assoc]
    _ = Circuit.matrix C₂.finalSingles *
            (Circuit.matrix (C₂.layers.flatMap fun L => L.singles ++ L.multis) *
              Circuit.matrix C₁.finalSingles) *
            Circuit.matrix (C₁.layers.flatMap fun L => L.singles ++ L.multis) := by rw [hcomm]
    _ = (Circuit.matrix C₂.finalSingles *
            Circuit.matrix (C₂.layers.flatMap fun L => L.singles ++ L.multis)) *
          (Circuit.matrix C₁.finalSingles *
            Circuit.matrix (C₁.layers.flatMap fun L => L.singles ++ L.multis)) := by
          simp only [mul_assoc]

theorem eval_parallel {n : ℕ} {S₁ S₂ : Finset (Fin n)} (C₁ C₂ : LayeredCircuit n)
    (hS₁ : C₁.SupportedOn S₁) (hS₂ : C₂.SupportedOn S₂) (hD : Disjoint S₁ S₂) (ψ : Qubits n) :
    (parallel C₁ C₂ hS₁ hS₂ hD).eval ψ = C₂.eval (C₁.eval ψ) := by
  rw [eval_eq_unitaryEquiv, eval_eq_unitaryEquiv, eval_eq_unitaryEquiv, matrix_parallel]
  exact unitaryEquiv_mul C₂.matrix C₁.matrix ψ

/-- Union of the support finsets in a list of `(circuit, support)` pairs. -/
def supportUnion {n : ℕ} (items : List (LayeredCircuit n × Finset (Fin n))) : Finset (Fin n) :=
  items.foldr (fun p acc => p.2 ∪ acc) ∅

theorem disjoint_supportUnion {n : ℕ} (S : Finset (Fin n))
    (items : List (LayeredCircuit n × Finset (Fin n)))
    (h : ∀ p ∈ items, Disjoint S p.2) :
    Disjoint S (supportUnion items) := by
  induction items with
  | nil => simp [supportUnion]
  | cons p rest ih =>
    simp only [supportUnion, List.foldr_cons]
    exact Finset.disjoint_union_right.mpr
      ⟨h p List.mem_cons_self, ih fun q hq => h q (List.mem_cons_of_mem _ hq)⟩

private def parallelListAux {n : ℕ} :
    (items : List (LayeredCircuit n × Finset (Fin n))) →
    (∀ p ∈ items, p.1.SupportedOn p.2) →
    items.Pairwise (fun p q => Disjoint p.2 q.2) →
    { C : LayeredCircuit n // C.SupportedOn (supportUnion items) }
  | [], _, _ => ⟨empty n, supportedOn_empty n ∅⟩
  | p :: rest, hsupp, hdisj =>
    let restSub := parallelListAux rest (fun q hq => hsupp q (List.mem_cons_of_mem _ hq))
      (List.pairwise_cons.mp hdisj).2
    let hD := disjoint_supportUnion p.2 rest (List.pairwise_cons.mp hdisj).1
    ⟨parallel p.1 restSub.1 (hsupp p List.mem_cons_self) restSub.2 hD,
      supportedOn_parallel p.1 restSub.1 (hsupp p List.mem_cons_self) restSub.2 hD⟩

/-- Parallel composition of a list of pairwise-disjointly supported layered circuits. -/
def parallelList {n : ℕ} (items : List (LayeredCircuit n × Finset (Fin n)))
    (hsupp : ∀ p ∈ items, p.1.SupportedOn p.2)
    (hdisj : items.Pairwise (fun p q => Disjoint p.2 q.2)) : LayeredCircuit n :=
  (parallelListAux items hsupp hdisj).1

theorem supportedOn_parallelList {n : ℕ} (items : List (LayeredCircuit n × Finset (Fin n)))
    (hsupp : ∀ p ∈ items, p.1.SupportedOn p.2)
    (hdisj : items.Pairwise (fun p q => Disjoint p.2 q.2)) :
    (parallelList items hsupp hdisj).SupportedOn (supportUnion items) :=
  (parallelListAux items hsupp hdisj).2

@[simp]
theorem parallelList_nil (n : ℕ) (hsupp : ∀ p ∈ ([] : List (LayeredCircuit n × Finset (Fin n))),
    p.1.SupportedOn p.2) (hdisj : ([] : List (LayeredCircuit n × Finset (Fin n))).Pairwise
    (fun p q => Disjoint p.2 q.2)) :
    parallelList [] hsupp hdisj = empty n := by
  simp [parallelList, parallelListAux]

theorem parallelList_cons {n : ℕ} (p : LayeredCircuit n × Finset (Fin n))
    (rest : List (LayeredCircuit n × Finset (Fin n)))
    (hsupp : ∀ q ∈ p :: rest, q.1.SupportedOn q.2)
    (hdisj : (p :: rest).Pairwise (fun a b => Disjoint a.2 b.2)) :
    parallelList (p :: rest) hsupp hdisj =
      parallel p.1 (parallelList rest (fun q hq => hsupp q (List.mem_cons_of_mem _ hq))
        (List.pairwise_cons.mp hdisj).2)
        (hsupp p List.mem_cons_self)
        (supportedOn_parallelList rest _ _)
        (disjoint_supportUnion p.2 rest (List.pairwise_cons.mp hdisj).1) := by rfl

theorem depth_parallelList_le {n : ℕ} (items : List (LayeredCircuit n × Finset (Fin n)))
    (hsupp : ∀ p ∈ items, p.1.SupportedOn p.2)
    (hdisj : items.Pairwise (fun p q => Disjoint p.2 q.2)) {d : ℕ}
    (hd : ∀ p ∈ items, p.1.depth ≤ d) :
    (parallelList items hsupp hdisj).depth ≤ d := by
  induction items with
  | nil => simp
  | cons p rest ih =>
    rw [parallelList_cons, depth_parallel]
    exact max_le (hd p List.mem_cons_self)
      (ih _ _ fun q hq => hd q (List.mem_cons_of_mem _ hq))

theorem size_parallelList {n : ℕ} (items : List (LayeredCircuit n × Finset (Fin n)))
    (hsupp : ∀ p ∈ items, p.1.SupportedOn p.2)
    (hdisj : items.Pairwise (fun p q => Disjoint p.2 q.2)) :
    (parallelList items hsupp hdisj).size = (items.map fun p => p.1.size).sum := by
  induction items with
  | nil => simp
  | cons p rest ih =>
    rw [parallelList_cons, size_parallel, List.map_cons, List.sum_cons, ih]

theorem isOver_parallelList {n : ℕ} {B : Set (Σ k, Gate k)}
    (items : List (LayeredCircuit n × Finset (Fin n)))
    (hsupp : ∀ p ∈ items, p.1.SupportedOn p.2)
    (hdisj : items.Pairwise (fun p q => Disjoint p.2 q.2))
    (hB : ∀ p ∈ items, p.1.IsOver B) :
    (parallelList items hsupp hdisj).IsOver B := by
  induction items with
  | nil => rw [parallelList_nil]; exact isOver_empty B n
  | cons p rest ih =>
    rw [parallelList_cons]
    exact isOver_parallel (hsupp p List.mem_cons_self) (supportedOn_parallelList rest _ _)
      (disjoint_supportUnion p.2 rest (List.pairwise_cons.mp hdisj).1)
      (hB p List.mem_cons_self)
      (ih _ _ fun q hq => hB q (List.mem_cons_of_mem _ hq))

theorem matrix_parallelList {n : ℕ} (items : List (LayeredCircuit n × Finset (Fin n)))
    (hsupp : ∀ p ∈ items, p.1.SupportedOn p.2)
    (hdisj : items.Pairwise (fun p q => Disjoint p.2 q.2)) :
    (parallelList items hsupp hdisj).matrix =
      Circuit.matrix (items.flatMap fun p => p.1.toCircuit) := by
  induction items with
  | nil => simp
  | cons p rest ih =>
    rw [parallelList_cons, matrix_parallel, List.flatMap_cons, Circuit.matrix_append, ih, matrix_eq]

/-- Run copies of a layered circuit `C` in parallel on pairwise disjoint embeddings `embs`. -/
def parallelCopies {m N : ℕ} (C : LayeredCircuit m) (embs : List (Fin m ↪ Fin N))
    (hembs : embs.Pairwise fun e₁ e₂ => ∀ i j, e₁ i ≠ e₂ j) : LayeredCircuit N :=
  parallelList (embs.map fun e => (C.mapWires e, Finset.univ.map e))
    (by
      intro p hp
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hp
      exact supportedOn_mapWires e C)
    (hembs.map _ fun {e₁ e₂} h => by
      refine Finset.disjoint_left.mpr fun q hq₁ hq₂ => ?_
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hq₁
      obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hq₂
      exact h i j hj.symm)

theorem depth_parallelCopies_le {m N : ℕ} (C : LayeredCircuit m) (embs : List (Fin m ↪ Fin N))
    (hembs : embs.Pairwise fun e₁ e₂ => ∀ i j, e₁ i ≠ e₂ j) :
    (parallelCopies C embs hembs).depth ≤ C.depth := by
  refine depth_parallelList_le _ _ _ fun p hp => ?_
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp hp
  simp

theorem size_parallelCopies {m N : ℕ} (C : LayeredCircuit m) (embs : List (Fin m ↪ Fin N))
    (hembs : embs.Pairwise fun e₁ e₂ => ∀ i j, e₁ i ≠ e₂ j) :
    (parallelCopies C embs hembs).size = embs.length * C.size := by
  rw [parallelCopies, size_parallelList]
  have hsz : ∀ e : Fin m ↪ Fin N, (C.mapWires e).size = C.size := fun e => size_mapWires e C
  induction embs with
  | nil => simp
  | cons e rest ih =>
    simp only [List.map_cons, List.sum_cons, hsz, List.length_cons]
    rw [ih (List.pairwise_cons.mp hembs).2]
    ring

theorem isOver_parallelCopies {m N : ℕ} {B : Set (Σ k, Gate k)} {C : LayeredCircuit m}
    (hC : C.IsOver B) (embs : List (Fin m ↪ Fin N))
    (hembs : embs.Pairwise fun e₁ e₂ => ∀ i j, e₁ i ≠ e₂ j) :
    (parallelCopies C embs hembs).IsOver B := by
  refine isOver_parallelList _ _ _ fun p hp => ?_
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp hp
  exact isOver_mapWires e hC

theorem matrix_parallelCopies {m N : ℕ} (C : LayeredCircuit m) (embs : List (Fin m ↪ Fin N))
    (hembs : embs.Pairwise fun e₁ e₂ => ∀ i j, e₁ i ≠ e₂ j) (y x : Fin N → Bool) :
    ((parallelCopies C embs hembs).matrix : Matrix _ _ ℂ) y x =
      if ∀ j, (∀ e ∈ embs, ∀ i, e i ≠ j) → y j = x j then
        (embs.map fun e : Fin m ↪ Fin N =>
          (C.matrix : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) (y ∘ ⇑e) (x ∘ ⇑e)).prod
      else 0 := by
  rw [parallelCopies, matrix_parallelList, List.flatMap_map]
  have hflat : (embs.flatMap fun e => (C.mapWires e).toCircuit) =
      embs.flatMap (Circuit.mapWires · C.toCircuit) := by
    congr 1; funext e; exact toCircuit_mapWires e C
  rw [hflat, Circuit.matrix_flatMap_mapWires C.toCircuit embs hembs y x]
  simp only [matrix_eq]

theorem eval_parallelCopies_eq_seq {m N : ℕ} (C : LayeredCircuit m)
    (embs : List (Fin m ↪ Fin N)) (hembs : embs.Pairwise fun e₁ e₂ => ∀ i j, e₁ i ≠ e₂ j)
    (ψ : Qubits N) :
    (parallelCopies C embs hembs).eval ψ =
      (seq (embs.map fun e => C.mapWires e)).eval ψ := by
  rw [eval_eq_unitaryEquiv (parallelCopies C embs hembs), eval_eq_unitaryEquiv]
  congr 1
  rw [parallelCopies, matrix_parallelList, matrix_eq, toCircuit_seq, List.flatMap_map,
    List.flatMap_map]

end LayeredCircuit

/-! ### Standard Routing Capabilities (`CNOT`, `SWAP`, `Maj9`) -/

/-- The 2-qubit `SWAP` gate `|a, b⟩ ↦ |b, a⟩`. -/
noncomputable def swapGate : Gate 2 :=
  Gate.ofInvolutive (fun x i => if i = 0 then x 1 else x 0) fun x => by
    funext i; fin_cases i <;> rfl

theorem swapGate_apply (y x : Fin 2 → Bool) :
    (swapGate : Matrix _ _ ℂ) y x = if y = (fun i => if i = 0 then x 1 else x 0) then 1 else 0 :=
  Gate.ofPerm_apply _ y x

/-- A gate set `B` supports exact zero-ancilla `CNOT`. -/
def HasCNOT (B : Set (Σ k, Gate k)) : Prop :=
  ∃ C : LayeredCircuit 2, C.IsOver B ∧ C.matrix = Gate.cnot

/-- A gate set `B` supports exact zero-ancilla `SWAP`. -/
def HasSwap (B : Set (Σ k, Gate k)) : Prop :=
  ∃ C : LayeredCircuit 2, C.IsOver B ∧ C.matrix = swapGate

/-- A gate set `B` supports exact 9-qubit majority `Th_{9, 5}` (with constant ancillas). -/
def HasMaj9 (B : Set (Σ k, Gate k)) : Prop :=
  ∃ (a : ℕ) (C : LayeredCircuit (10 + a)), C.IsOver B ∧ ExactImplements (thresholdGate 9 5) C

theorem hasCNOT_iff {B : Set (Σ k, Gate k)} :
    HasCNOT B ↔ ∃ C : LayeredCircuit 2, C.IsOver B ∧ C.matrix = Gate.cnot :=
  Iff.rfl

theorem hasSwap_iff {B : Set (Σ k, Gate k)} :
    HasSwap B ↔ ∃ C : LayeredCircuit 2, C.IsOver B ∧ C.matrix = swapGate :=
  Iff.rfl

theorem hasMaj9_iff {B : Set (Σ k, Gate k)} :
    HasMaj9 B ↔
      ∃ (a : ℕ) (C : LayeredCircuit (10 + a)),
        C.IsOver B ∧ ExactImplements (thresholdGate 9 5) C :=
  by rfl

theorem hasCNOT_of_qncGates_subset {B : Set (Σ k, Gate k)} (hB : qncGates ⊆ B) : HasCNOT B :=
  ⟨LayeredCircuit.singleGate ⟨2, Gate.cnot, Function.Embedding.refl _⟩,
    LayeredCircuit.isOver_singleGate (hB (mem_qncGates_iff.mpr (Or.inr rfl))), by
      rw [LayeredCircuit.matrix_singleGate]
      apply Subtype.ext; ext y x
      rw [PlacedGate.matrix_apply]
      have hcov : ∀ j : Fin 2, (¬∃ i : Fin 2, (Function.Embedding.refl (Fin 2)) i = j) →
          y j = x j := fun j hj => absurd ⟨j, rfl⟩ hj
      dsimp only
      rw [ite_eq_left hcov]; rfl⟩

theorem hasCNOT_qacGates : HasCNOT qacGates := by
  refine ⟨LayeredCircuit.singleGate ⟨2, genToffoli 1, Function.Embedding.refl _⟩,
    LayeredCircuit.isOver_singleGate (genToffoli_mem_qacGates 1), ?_⟩
  rw [LayeredCircuit.matrix_singleGate]
  apply Subtype.ext; ext y x
  rw [PlacedGate.matrix_apply]
  have hcov : ∀ j : Fin 2, (¬∃ i : Fin 2, (Function.Embedding.refl (Fin 2)) i = j) →
      y j = x j := fun j hj => absurd ⟨j, rfl⟩ hj
  dsimp only
  rw [ite_eq_left hcov]
  change (genToffoli 1 : Matrix _ _ ℂ) y x = (Gate.cnot : Matrix _ _ ℂ) y x
  rw [genToffoli_apply, Gate.cnot_apply]
  congr 1; congr 1
  funext i; fin_cases i
  · simp
  · simp [initBits_apply, Fin.last]

theorem hasCNOT_qtcGates : HasCNOT qtcGates := by
  let rev2 : Fin 2 ↪ Fin 2 := ⟨fun i => if i = 0 then 1 else 0, fun i j h => by
    fin_cases i <;> fin_cases j <;> simp_all⟩
  have hrev0 : rev2 0 = 1 := rfl
  have hrev1 : rev2 1 = 0 := rfl
  refine ⟨LayeredCircuit.singleGate ⟨2, thresholdGate 1 1, rev2⟩,
    LayeredCircuit.isOver_singleGate (thresholdGate_mem_qtcGates le_rfl), ?_⟩
  rw [LayeredCircuit.matrix_singleGate]
  apply Subtype.ext; ext y x
  rw [PlacedGate.matrix_apply]
  dsimp only
  have hcov : ∀ j : Fin 2, (¬∃ i : Fin 2, rev2 i = j) → y j = x j := fun j hj => by
    fin_cases j
    · exact absurd ⟨1, hrev1⟩ hj
    · exact absurd ⟨0, hrev0⟩ hj
  rw [ite_eq_left hcov, thresholdGate_apply, Gate.cnot_apply]
  refine if_congr ?_ rfl rfl
  have hw : decide (1 ≤ hammingWeight (tailBits (x ∘ rev2))) = x 0 := by
    have htail : tailBits (x ∘ rev2) = fun _ : Fin 1 => x 0 := by
      funext i; fin_cases i; simp [tailBits_apply, hrev1]
    rw [htail]
    cases hx0 : x 0
    · simp [hammingWeight_false]
    · simp [hammingWeight_true]
  rw [hw]
  constructor
  · intro h; funext i; fin_cases i
    · have := congrFun h 1; simpa [hrev1, Function.update_apply] using this
    · have := congrFun h 0; simpa [hrev0, Function.update_apply] using this
  · intro h; funext i; fin_cases i
    · have := congrFun h 1; simpa [hrev0, Function.update_apply] using this
    · have := congrFun h 0; simpa [hrev1, Function.update_apply] using this

theorem hasSwap_of_hasCNOT {B : Set (Σ k, Gate k)} (hB : HasCNOT B) : HasSwap B := by
  obtain ⟨C, hCB, hCm⟩ := hB
  let rev2 : Fin 2 ↪ Fin 2 := ⟨fun i => if i = 0 then 1 else 0, fun i j h => by
    fin_cases i <;> fin_cases j <;> simp_all⟩
  have hrev0 : rev2 0 = 1 := rfl
  have hrev1 : rev2 1 = 0 := rfl
  let S := (C.append (C.mapWires rev2)).append C
  refine ⟨S, LayeredCircuit.isOver_append
    (LayeredCircuit.isOver_append hCB (LayeredCircuit.isOver_mapWires rev2 hCB)) hCB, ?_⟩
  have hrevM (y x : Fin 2 → Bool) :
      ((C.mapWires rev2).matrix : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y x =
        if y = Function.update x 0 (x 0 ^^ x 1) then 1 else 0 := by
    rw [LayeredCircuit.matrix_mapWires, hCm]
    have hcov : AgreeOff rev2 y x := fun j hj => by
      fin_cases j
      · exact absurd (hj 1) (by decide)
      · exact absurd (hj 0) (by decide)
    rw [ite_eq_left hcov, Gate.cnot_apply]
    refine if_congr ?_ rfl rfl
    constructor
    · intro h; funext i; fin_cases i
      · have := congrFun h 1; simpa [hrev1, hrev0, Function.update_apply] using this
      · have := congrFun h 0; simpa [hrev0, Function.update_apply] using this
    · intro h; funext i; fin_cases i
      · have := congrFun h 1; simpa [hrev0, Function.update_apply] using this
      · have := congrFun h 0; simpa [hrev1, hrev0, Function.update_apply] using this
  apply Subtype.ext; ext y x
  simp only [S, LayeredCircuit.matrix_append, Submonoid.coe_mul, Matrix.mul_apply, hCm, hrevM,
    Gate.cnot_apply, swapGate_apply]
  let z₁ : Fin 2 → Bool := Function.update x 1 (x 1 ^^ x 0)
  let z₂ : Fin 2 → Bool := Function.update z₁ 0 (z₁ 0 ^^ z₁ 1)
  rw [Finset.sum_eq_single z₂]
  · rw [Finset.sum_eq_single z₁]
    · rw [ite_eq_left (rfl : z₂ = Function.update z₁ 0 (z₁ 0 ^^ z₁ 1)),
        ite_eq_left (rfl : z₁ = Function.update x 1 (x 1 ^^ x 0)), mul_one, mul_one]
      refine if_congr ?_ rfl rfl
      have hfinal : Function.update z₂ 1 (z₂ 1 ^^ z₂ 0) = fun i => if i = 0 then x 1 else x 0 := by
        funext i; fin_cases i <;> simp [z₂, z₁]; cases x 0 <;> cases x 1 <;> rfl
      rw [hfinal]
    · intro w _ hw; simp [z₁, hw]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro u _ hu
    have hzero : (∑ w : Fin 2 → Bool,
        (if u = Function.update w 0 (w 0 ^^ w 1) then (1 : ℂ) else 0) *
        (if w = z₁ then 1 else 0)) = 0 := by
      rw [Finset.sum_eq_single z₁]
      · simp [z₂, hu]
      · intro w _ hw; simp [hw]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hzero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem hasMaj9_qtcGates : HasMaj9 qtcGates := by
  refine ⟨0, LayeredCircuit.singleGate ⟨10, thresholdGate 9 5, Function.Embedding.refl _⟩,
    LayeredCircuit.isOver_singleGate (thresholdGate_mem_qtcGates (by omega)), ?_⟩
  rw [exactImplements_iff]
  intro ψ
  rw [LayeredCircuit.eval_singleGate]
  ext y
  rw [embedZero_apply, PlacedGate.eval, unitaryEquiv_apply, unitaryEquiv_apply]
  have hcov : AgreeOff (firstEmb (9 + 1) 0) y (fun _ => false) := fun j hj => by
    exfalso; exact hj j (Fin.ext (by rw [firstEmb_apply]; rfl))
  rw [ite_eq_left hcov]
  simp only [mulVec, dotProduct]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [PlacedGate.matrix_apply, embedZero_apply]
  dsimp only
  have hcovz : AgreeOff (firstEmb (9 + 1) 0) z (fun _ => false) := fun j hj => by
    exfalso; exact hj j (Fin.ext (by rw [firstEmb_apply]; rfl))
  have hcovg : ∀ j : Fin (9 + 1 + 0),
      (¬∃ i : Fin 10, (Function.Embedding.refl (Fin 10)) i = j) → y j = z j :=
    fun j hj => absurd ⟨j, rfl⟩ hj
  rw [ite_eq_left hcovg, ite_eq_left hcovz]
  have hycomp : y ∘ firstEmb (9 + 1) 0 = y :=
    funext fun i => congrArg y (Fin.ext (by rw [firstEmb_apply]; rfl))
  have hzcomp : z ∘ firstEmb (9 + 1) 0 = z :=
    funext fun i => congrArg z (Fin.ext (by rw [firstEmb_apply]; rfl))
  rw [hycomp, hzcomp]; rfl

/-! ### Subregister Lifting of Approximate and Exact Gate Implementations -/

/-- A state `φ : Qubits N` has all qubits in `A` fixed to `|0⟩`. -/
def ZeroOnAncillas {N : ℕ} (A : Finset (Fin N)) (φ : Qubits N) : Prop :=
  ∀ y : Fin N → Bool, (∃ q ∈ A, y q = true) → φ.ofLp y = 0

theorem zeroOnAncillas_iff {N : ℕ} {A : Finset (Fin N)} {φ : Qubits N} :
    ZeroOnAncillas A φ ↔ ∀ y : Fin N → Bool, (∃ q ∈ A, y q = true) → φ.ofLp y = 0 :=
  Iff.rfl

theorem zeroOnAncillas_embedZero {m a : ℕ} (ψ : Qubits m) :
    ZeroOnAncillas (Finset.univ.filter fun q : Fin (m + a) => m ≤ q.1) (embedZero (a := a) ψ) := by
  intro y ⟨q, hq, hyq⟩
  rw [embedZero_apply]
  have hnot : ¬AgreeOff (firstEmb m a) y (fun _ => false) := by
    intro hA
    have hqge : m ≤ q.1 := (Finset.mem_filter.mp hq).2
    have hqnot : ∀ i : Fin m, firstEmb m a i ≠ q := fun i hi => by
      have hv := congrArg Fin.val hi
      simp only [firstEmb_apply, Fin.val_castAdd] at hv
      omega
    have := hA q hqnot
    rw [hyq] at this
    exact Bool.noConfusion this
  rw [ite_eq_right hnot]

private theorem norm_sum_sq_of_pairwise_orthogonal {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (v : ι → E) (horth : ∀ i j, i ≠ j → inner ℂ (v i) (v j) = 0) :
    ‖∑ i : ι, v i‖ ^ 2 = ∑ i : ι, ‖v i‖ ^ 2 := by
  classical
  have hgen : ∀ s : Finset ι, ‖∑ i ∈ s, v i‖ ^ 2 = ∑ i ∈ s, ‖v i‖ ^ 2 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, norm_add_sq (𝕜 := ℂ)]
      have hi : inner ℂ (v a) (∑ i ∈ s, v i) = 0 := by
        rw [inner_sum]
        refine Finset.sum_eq_zero fun i hi => horth a i fun h => ha (h ▸ hi)
      rw [hi, map_zero, mul_zero, add_zero, ih]
  exact hgen Finset.univ

/-- If `C` `ε`-approximately implements `U : Gate k` using `a` clean ancillas, then placing `C` on
wires `e : Fin (k + a) ↪ Fin N` `ε`-approximately implements the placed gate `U` on any state
whose ancilla wires `e (k + j)` are in `|0⟩`. -/
theorem approxImplements_mapWires {k a N : ℕ} {U : Gate k} {C : LayeredCircuit (k + a)} {ε : ℝ}
    (hε : 0 ≤ ε) (hC : ApproxImplements U C ε) (e : Fin (k + a) ↪ Fin N)
    {φ : Qubits N} (hzero : ∀ y, (∃ j : Fin a, y (e (Fin.natAdd k j)) = true) → φ.ofLp y = 0) :
    ‖(C.mapWires e).eval φ -
        (⟨k, U, (firstEmb k a).trans e⟩ : PlacedGate N).eval φ‖ ≤ ε * ‖φ‖ := by
  classical
  let R := {r : Fin N → Bool // ∀ i : Fin (k + a), r (e i) = false}
  let ψ : R → Qubits k := fun r =>
    WithLp.toLp 2 fun z => φ.ofLp (glue e (inputPad k a z) r.1)
  let e_k : Fin k ↪ Fin N := (firstEmb k a).trans e
  have hglue_eq (r : R) (z : Fin k → Bool) :
      glue e (inputPad k a z) r.1 = glue e_k z r.1 := by
    funext q
    by_cases hq : ∃ i : Fin (k + a), e i = q
    · obtain ⟨i, rfl⟩ := hq
      rw [glue_apply_emb]
      by_cases hi : i.1 < k
      · have heq : e i = e_k ⟨i.1, hi⟩ :=
          congrArg e (Fin.ext (by rw [firstEmb_apply]; rfl))
        conv_rhs => rw [heq, glue_apply_emb]
        rw [inputPad_apply, dite_eq_left hi]
      · have hnot : ∀ j : Fin k, e_k j ≠ e i := fun j hj => by
          have hv := congrArg Fin.val (e.injective hj)
          simp only [firstEmb_apply, Fin.val_castAdd] at hv
          omega
        rw [glue_of_not e_k z r.1 hnot, r.2 i, inputPad_apply, dite_eq_right hi]
    · push Not at hq
      have hnotk : ∀ j : Fin k, e_k j ≠ q := fun j hj => hq (firstEmb k a j) hj
      rw [glue_of_not e _ r.1 hq, glue_of_not e_k z r.1 hnotk]
  have hembed_eq (r : R) (v : Qubits k) :
      embedState e r.1 (embedZero (a := a) v) = embedState e_k r.1 v := by
    rw [embedZero_eq_embedState, ← sum_smul_ket v]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun z _ => congrArg (v.ofLp z • ·) ?_
    rw [← embedZero_eq_embedState, embedZero_ket, embedState_ket, embedState_ket, hglue_eq]
  have hphi_eq : φ = ∑ r : R, embedState e r.1 (embedZero (a := a) (ψ r)) := by
    ext y
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    let r₀ : R := ⟨fun q => if ∃ i : Fin (k + a), e i = q then false else y q,
      fun i => ite_eq_left ⟨i, rfl⟩⟩
    have hr₀ : AgreeOff e y r₀.1 := fun q hq => by
      dsimp only [r₀]; rw [ite_eq_right (by simpa using hq)]
    rw [Finset.sum_eq_single r₀]
    · rw [embedState_apply, ite_eq_left hr₀, embedZero_apply]
      by_cases hanc : AgreeOff (firstEmb k a) (y ∘ e) (fun _ => false)
      · rw [ite_eq_left hanc]
        dsimp only [ψ]
        have heq : glue e (inputPad k a ((y ∘ e) ∘ firstEmb k a)) r₀.1 = y := by
          have hinp : inputPad k a ((y ∘ e) ∘ firstEmb k a) = y ∘ e := by
            funext i
            rw [inputPad_apply]
            by_cases hi : i.1 < k
            · rw [dite_eq_left hi]
              dsimp only [Function.comp_apply]
              congr 2; exact Fin.ext (by simp [firstEmb_apply])
            · rw [dite_eq_right hi]
              refine (hanc i fun j hj => hi ?_).symm
              have hv := congrArg Fin.val hj
              simp only [firstEmb_apply, Fin.val_castAdd] at hv
              omega
          rw [hinp]
          exact glue_comp_of_agreeOff hr₀
        rw [heq]
      · rw [ite_eq_right hanc]
        apply hzero y
        by_contra hall
        push Not at hall
        apply hanc
        intro i hi
        have hge : k ≤ i.1 := by
          by_contra hlt
          exact hi ⟨i.1, Nat.lt_of_not_ge hlt⟩ (Fin.ext (by simp [firstEmb_apply]))
        have hieq : i = Fin.natAdd k ⟨i.1 - k, by omega⟩ := Fin.ext (by simp; omega)
        rw [Function.comp_apply, hieq]
        exact Bool.eq_false_iff.mpr (hall ⟨i.1 - k, by omega⟩)
    · intro r _ hne
      rw [embedState_apply]
      refine ite_eq_right fun hA => hne (Subtype.ext (funext fun q => ?_))
      dsimp only [r₀]
      by_cases hq : ∃ i : Fin (k + a), e i = q
      · obtain ⟨i, rfl⟩ := hq
        rw [ite_eq_left ⟨i, rfl⟩, r.2 i]
      · rw [ite_eq_right hq]
        exact (hA q (forall_not_of_not_exists hq)).symm
    · intro h; exact absurd (Finset.mem_univ _) h
  have horth_embed (u : R → Qubits (k + a)) :
      ∀ r₁ r₂ : R, r₁ ≠ r₂ →
        inner ℂ (embedState e r₁.1 (u r₁)) (embedState e r₂.1 (u r₂)) = 0 := by
    intro r₁ r₂ hne
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_eq_zero fun y _ => ?_
    simp only [Pi.star_apply, embedState_apply]
    by_cases h1 : AgreeOff e y r₁.1
    · by_cases h2 : AgreeOff e y r₂.1
      · exfalso; apply hne; apply Subtype.ext; funext q
        by_cases hq : ∃ i : Fin (k + a), e i = q
        · obtain ⟨i, rfl⟩ := hq; rw [r₁.2 i, r₂.2 i]
        · have hnot := forall_not_of_not_exists hq
          exact (h1 q hnot).symm.trans (h2 q hnot)
      · simp [h1, h2]
    · simp [h1]
  have hphi_norm_sq : ‖φ‖ ^ 2 = ∑ r : R, ‖ψ r‖ ^ 2 := by
    conv_lhs => rw [hphi_eq]
    rw [norm_sum_sq_of_pairwise_orthogonal _ (horth_embed fun r => embedZero (ψ r))]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [(embedState e r.1).norm_map, norm_embedZero]
  have hgate_embed (r : R) (v : Qubits k) :
      (⟨k, U, e_k⟩ : PlacedGate N).eval (embedState e_k r.1 v) =
        embedState e_k r.1 (unitaryEquiv U v) := by
    have hpg : (⟨k, U, e_k⟩ : PlacedGate N) =
        PlacedGate.mapWires e_k ⟨k, U, Function.Embedding.refl _⟩ := by
      simp [PlacedGate.mapWires]
    have hev : (⟨k, U, e_k⟩ : PlacedGate N).eval =
        Circuit.eval (Circuit.mapWires e_k [⟨k, U, Function.Embedding.refl _⟩]) := by
      ext v' y; simp [Circuit.mapWires, Circuit.eval, hpg, PlacedGate.eval]
    rw [hev, Circuit.eval_mapWires_embedState]
    congr 1
    ext z
    simp only [Circuit.eval, Circuit.matrix_cons, Circuit.matrix_nil, one_mul, unitaryEquiv_apply,
      mulVec, dotProduct]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [PlacedGate.matrix_apply]
    dsimp only
    have hcov : ∀ j : Fin k, (¬∃ i : Fin k, (Function.Embedding.refl (Fin k)) i = j) →
        z j = w j := fun j hj => absurd ⟨j, rfl⟩ hj
    rw [ite_eq_left hcov]; rfl
  have hdiff_eq :
      (C.mapWires e).eval φ - (⟨k, U, e_k⟩ : PlacedGate N).eval φ =
        ∑ r : R, embedState e r.1
          (C.eval (embedZero (a := a) (ψ r)) - embedZero (a := a) (unitaryEquiv U (ψ r))) := by
    conv_lhs => rw [hphi_eq]
    rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [LayeredCircuit.eval_mapWires_embedState, hembed_eq r (ψ r), hgate_embed r (ψ r),
      ← hembed_eq r (unitaryEquiv U (ψ r)), map_sub]
  have hsq : ‖(C.mapWires e).eval φ - (⟨k, U, e_k⟩ : PlacedGate N).eval φ‖ ^ 2 ≤
      (ε * ‖φ‖) ^ 2 := by
    rw [hdiff_eq, norm_sum_sq_of_pairwise_orthogonal _ (horth_embed _), mul_pow, hphi_norm_sq,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    rw [(embedState e r.1).norm_map]
    have hstep := (approxImplements_iff.mp hC) (ψ r)
    have hle := pow_le_pow_left₀ (norm_nonneg _) hstep 2
    simpa [mul_pow] using hle
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hε (norm_nonneg _))).mp hsq

/-- Exact implementation lifts with zero error on ancilla-zero states. -/
theorem exactImplements_mapWires {k a N : ℕ} {U : Gate k} {C : LayeredCircuit (k + a)}
    (hC : ExactImplements U C) (e : Fin (k + a) ↪ Fin N)
    {φ : Qubits N} (hzero : ∀ y, (∃ j : Fin a, y (e (Fin.natAdd k j)) = true) → φ.ofLp y = 0) :
    (C.mapWires e).eval φ = (⟨k, U, (firstEmb k a).trans e⟩ : PlacedGate N).eval φ := by
  have h := approxImplements_mapWires le_rfl (hC.toApprox le_rfl) e hzero
  rw [zero_mul] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

/-! ### Qubit Swaps and Measurement Probability Invariance -/

/-- Swap two distinct qubits `p ≠ q` in a register of size `N` using a `SWAP` circuit `Cswap`. -/
def swapTwoQubits {N : ℕ} (Cswap : LayeredCircuit 2) (p q : Fin N) (hpq : p ≠ q) :
    LayeredCircuit N :=
  Cswap.mapWires ⟨fun i => if i = 0 then p else q, fun i j h => by
    fin_cases i <;> fin_cases j <;> simp_all⟩

@[simp]
theorem depth_swapTwoQubits {N : ℕ} (Cswap : LayeredCircuit 2) (p q : Fin N) (hpq : p ≠ q) :
    (swapTwoQubits Cswap p q hpq).depth = Cswap.depth := by
  rw [swapTwoQubits, LayeredCircuit.depth_mapWires _ Cswap]

@[simp]
theorem size_swapTwoQubits {N : ℕ} (Cswap : LayeredCircuit 2) (p q : Fin N) (hpq : p ≠ q) :
    (swapTwoQubits Cswap p q hpq).size = Cswap.size := by
  rw [swapTwoQubits, LayeredCircuit.size_mapWires _ Cswap]

theorem isOver_swapTwoQubits {N : ℕ} {B : Set (Σ k, Gate k)} {Cswap : LayeredCircuit 2}
    (hC : Cswap.IsOver B) (p q : Fin N) (hpq : p ≠ q) :
    (swapTwoQubits Cswap p q hpq).IsOver B :=
  LayeredCircuit.isOver_mapWires _ hC

theorem eval_swapTwoQubits_ket {N : ℕ} {Cswap : LayeredCircuit 2} (hC : Cswap.matrix = swapGate)
    (p q : Fin N) (hpq : p ≠ q) (x : Fin N → Bool) :
    (swapTwoQubits Cswap p q hpq).eval (ket x) =
      ket (Function.update (Function.update x p (x q)) q (x p)) := by
  let e : Fin 2 ↪ Fin N := ⟨fun i => if i = 0 then p else q, fun i j h => by
    fin_cases i <;> fin_cases j <;> simp_all⟩
  have he0 : e 0 = p := rfl
  have he1 : e 1 = q := rfl
  change (Cswap.mapWires e).eval (ket x) = _
  ext y
  rw [LayeredCircuit.eval_ket_apply, LayeredCircuit.matrix_mapWires, hC,
    swapGate_apply, ket_apply]
  by_cases hA : AgreeOff e y x
  · rw [ite_eq_left hA]
    refine if_congr ?_ rfl rfl
    constructor
    · intro h; funext j
      by_cases hjp : j = p
      · subst hjp; have := congrFun h 0
        simpa [he0, he1, Function.update_apply, hpq] using this
      · by_cases hjq : j = q
        · subst hjq; have := congrFun h 1
          simpa [he0, he1, Function.update_apply] using this
        · have hnot : ∀ i : Fin 2, e i ≠ j := fun i => by
            fin_cases i
            · exact Ne.symm hjp
            · exact Ne.symm hjq
          simp [hA j hnot, hjp, hjq]
    · intro h; funext i; fin_cases i
      · have := congrFun h p; simpa [he0, he1, Function.update_apply, hpq] using this
      · have := congrFun h q; simpa [he0, he1, Function.update_apply] using this
  · rw [ite_eq_right hA]
    refine (ite_eq_right fun hy => hA fun j hj => ?_).symm
    have hjp : j ≠ p := (hj 0).symm
    have hjq : j ≠ q := (hj 1).symm
    rw [hy]; simp [hjp, hjq]

/-- Measuring qubit `q` after swapping `p` and `q` gives the same probability as measuring `p`
before the swap. -/
theorem measureProb_swapTwoQubits {N : ℕ} {Cswap : LayeredCircuit 2} (hC : Cswap.matrix = swapGate)
    (p q : Fin N) (hpq : p ≠ q) (φ : Qubits N) :
    measureProb ((swapTwoQubits Cswap p q hpq).eval φ)
        (Finset.univ.filter fun y : Fin N → Bool => y q = true) =
      measureProb φ (Finset.univ.filter fun y : Fin N → Bool => y p = true) := by
  let sw : (Fin N → Bool) → (Fin N → Bool) :=
    fun x => Function.update (Function.update x p (x q)) q (x p)
  have hsw_inv : Function.Involutive sw := fun x => by
    funext j
    by_cases hjp : j = p
    · subst hjp; simp [sw, hpq]
    · by_cases hjq : j = q
      · subst hjq; simp [sw, hpq]
      · simp [sw, hjp, hjq]
  have heval_apply (y : Fin N → Bool) :
      ((swapTwoQubits Cswap p q hpq).eval φ).ofLp y = φ.ofLp (sw y) := by
    conv_lhs => rw [← sum_smul_ket φ]
    rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply]
    simp only [map_smul, eval_swapTwoQubits_ket hC p q hpq, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul, ket_apply]
    rw [Finset.sum_eq_single (sw y)]
    · change φ.ofLp (sw y) * (if y = sw (sw y) then 1 else 0) = φ.ofLp (sw y)
      rw [hsw_inv y, ite_eq_left rfl, mul_one]
    · intro x _ hx
      have hne : y ≠ sw x := fun h => hx (by rw [h, hsw_inv])
      rw [ite_eq_right hne, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [measureProb]
  refine Finset.sum_bij (fun y _ => sw y) ?_ ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    simpa [sw, hpq] using hy
  · intro y₁ _ y₂ _ h; exact hsw_inv.injective h
  · intro z hz
    refine ⟨sw z, ?_, hsw_inv z⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    simpa [sw, hpq] using hz
  · intro y _; rw [heval_apply]

/-- Measuring qubit `firstEmb m a ⟨m - 1, _⟩` on `embedZero φ` equals measuring `⟨m - 1, _⟩` on
`φ`. -/
theorem measureProb_embedZero_bit {m a : ℕ} (hm : 0 < m) (φ : Qubits m) :
    measureProb (embedZero (a := a) φ)
        (Finset.univ.filter fun y : Fin (m + a) → Bool =>
          y (firstEmb m a ⟨m - 1, Nat.sub_lt hm one_pos⟩) = true) =
      measureProb φ (Finset.univ.filter fun x : Fin m → Bool =>
        x ⟨m - 1, Nat.sub_lt hm one_pos⟩ = true) := by
  simp only [measureProb, embedZero_apply]
  have hzero : ∀ y ∈ Finset.univ.filter (fun y : Fin (m + a) → Bool =>
      y (firstEmb m a ⟨m - 1, Nat.sub_lt hm one_pos⟩) = true),
      ‖if AgreeOff (firstEmb m a) y (fun _ => false) then φ.ofLp (y ∘ firstEmb m a) else 0‖ ^ 2 =
        if AgreeOff (firstEmb m a) y (fun _ => false) then
          ‖φ.ofLp (y ∘ firstEmb m a)‖ ^ 2
        else 0 := by
    intro y _; split_ifs <;> simp
  rw [Finset.sum_congr rfl hzero, ← Finset.sum_filter, Finset.filter_filter]
  refine Finset.sum_bij (fun y _ => y ∘ firstEmb m a) ?_ ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact hy.1
  · intro y₁ hy₁ y₂ hy₂ hcomp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy₁ hy₂
    rw [← glue_comp_of_agreeOff hy₁.2, ← glue_comp_of_agreeOff hy₂.2, hcomp]
  · intro x hx
    refine ⟨glue (firstEmb m a) x (fun _ => false), ?_, glue_comp _ _ _⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨by rw [glue_apply_emb]; exact hx, agreeOff_glue _ _ _⟩
  · intro y _; rfl

end Papers.arxiv_2411_04953
