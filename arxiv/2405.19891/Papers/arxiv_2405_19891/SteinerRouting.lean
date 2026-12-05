module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dohun Kim, Minyoung Kim, Sarah Meng Li,
   Michele Mosca, "Improving the Fidelity of CNOT Circuits on NISQ Hardware", arXiv:2405.19891
   (v1), https://arxiv.org/abs/2405.19891. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import PaperLib.Optimization.Combinatorial.SteinerTree
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2405_19891.HardwareGraphs
public import Papers.arxiv_2405_19891.PrelimCNOT

import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Connectivity-Aware CNOT Circuit Synthesis via Steiner Trees (`PermRowCol`)

Formalization of Section 2.3.2 (`Reduction to Steiner Tree Problem: PermRowCol`) of Dohun Kim,
Minyoung Kim, Sarah Meng Li, and Michele Mosca, "Improving the Fidelity of CNOT Circuits on NISQ
Hardware" (`arXiv:2405.19891v1`), under standard Lean axioms.

## Main declarations

- **Qubit mappings & allowed gates**: `QubitMap`, `QubitMap.IsConnectedSubregion`,
  `mappedParityMatrix`, `mapCNOTGate`, `mapCNOTCircuit`, `parityMatrix_mapCNOTCircuit`,
  `IsAllowedCNOT`, `IsAllowedRowOp`, `IsAllowedCNOTCircuit`, `IsAllowedRowOps`,
  `isAllowedRowOps_iff_isAllowedCNOTCircuit`.
- **Pivots & pruned Steiner trees**: `rowHammingWeight`, `colHammingWeight`, `candidatePivotRows`,
  `minWeightPivotRows`, `candidatePivotCols`, `minWeightPivotCols`, `IsLeafPrunedSteinerTree`,
  `pruneSteinerTree`, `pruneSteinerTree_isSteinerTree`, `treeNodesAsc`, `treeNodesDesc`.
- **Column reduction walks**: `columnWalkPass1`, `columnWalkPass2`, `columnWalkOps`,
  `columnWalkOps_allowed`, `columnWalkOps_correct`.

## Source correspondence

Corresponds to `scripts/2-newprelim.tex` (`arXiv:2405.19891v1`, lines 592–828):
`\label{proc:select a pivot row}`, and `\label{proc:column walk}`. Row reduction and recursive
`PermRowCol` synthesis are formalized in `Papers.arxiv_2405_19891.PermRowCol`, and the 4-qubit
walkthrough is formalized in `Papers.arxiv_2405_19891.SteinerRoutingWalkthrough`.

## Formalization Notes

None.
-/

open scoped Matrix

namespace Papers.arxiv_2405_19891

open SimpleGraph Finset

/-! ### 1. Initial Qubit Map, Mapped Parity Matrix, and Allowed Operations -/

public section

/-- Initial qubit map $\Phi : \mathbb{Z}_n \hookrightarrow V_G$ embedding $n$ logical qubits. -/
abbrev QubitMap (n : ℕ) (V : Type*) := Fin n ↪ V

lemma qubitMap_injective {n : ℕ} {V : Type*} (Φ : QubitMap n V) : Function.Injective Φ :=
  Φ.injective

/-- Predicate asserting that $\Phi(\mathbb{Z}_n)$ induces a connected subgraph in `G`. -/
def QubitMap.IsConnectedSubregion {n : ℕ} {V : Type*} (G : SimpleGraph V) (Φ : QubitMap n V) :
    Prop := (G.induce (Set.range Φ)).Connected

@[simp, grind =] lemma QubitMap.isConnectedSubregion_iff {n : ℕ} {V : Type*}
    {G : SimpleGraph V} {Φ : QubitMap n V} :
    Φ.IsConnectedSubregion G ↔ (G.induce (Set.range Φ)).Connected := by rfl

/-- Physical parity matrix on `V` obtained by reindexing `A` via `Φ`, acting as `1` outside
`Set.range Φ`. -/
def mappedParityMatrix {n : ℕ} {V : Type*} [DecidableEq V]
    (Φ : QubitMap n V) (A : Matrix (Fin n) (Fin n) (ZMod 2)) : Matrix V V (ZMod 2) :=
  Matrix.of fun u v ↦
    if u ∈ Finset.univ.map Φ then
      ∑ i : Fin n, ∑ j : Fin n, if Φ i = u ∧ Φ j = v then A i j else 0
    else if u = v then 1 else 0

lemma mappedParityMatrix_def {n : ℕ} {V : Type*} [DecidableEq V]
    (Φ : QubitMap n V) (A : Matrix (Fin n) (Fin n) (ZMod 2)) :
    mappedParityMatrix Φ A = Matrix.of fun u v ↦
      if u ∈ Finset.univ.map Φ then
        ∑ i : Fin n, ∑ j : Fin n, if Φ i = u ∧ Φ j = v then A i j else 0
      else if u = v then 1 else 0 := by rfl

@[simp, grind =] lemma mappedParityMatrix_apply_map {n : ℕ} {V : Type*} [DecidableEq V]
    (Φ : QubitMap n V) (A : Matrix (Fin n) (Fin n) (ZMod 2)) (i j : Fin n) :
    mappedParityMatrix Φ A (Φ i) (Φ j) = A i j := by
  simp only [mappedParityMatrix, Matrix.of_apply,
    show Φ i ∈ Finset.univ.map Φ from Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩, ↓reduceIte]
  have hinner : ∀ i' : Fin n, (∑ j' : Fin n, if Φ i' = Φ i ∧ Φ j' = Φ j then A i' j' else 0) =
      if i' = i then A i j else 0 := fun i' ↦ by
    by_cases hi : i' = i
    · subst hi; simp only [true_and, ↓reduceIte]
      rw [Finset.sum_eq_single j (fun j' _ hj' ↦ by simp [Φ.injective.ne hj']) (by simp)]; simp
    · simp [Φ.injective.ne hi, hi]
  simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

lemma mappedParityMatrix_apply_notMem_left {n : ℕ} {V : Type*} [DecidableEq V]
    (Φ : QubitMap n V) (A : Matrix (Fin n) (Fin n) (ZMod 2)) {u v : V}
    (hu : u ∉ Set.range Φ) : mappedParityMatrix Φ A u v = if u = v then 1 else 0 := by
  have hmem : u ∉ Finset.univ.map Φ := fun h ↦ hu (by simpa [Finset.mem_map] using h)
  simp only [mappedParityMatrix, Matrix.of_apply, hmem, ↓reduceIte]

lemma mappedParityMatrix_apply_notMem_right {n : ℕ} {V : Type*} [DecidableEq V]
    (Φ : QubitMap n V) (A : Matrix (Fin n) (Fin n) (ZMod 2)) {u v : V}
    (hv : v ∉ Set.range Φ) : mappedParityMatrix Φ A u v = if u = v then 1 else 0 := by
  by_cases hu : u ∈ Set.range Φ
  · obtain ⟨i, rfl⟩ := hu; have hne : Φ i ≠ v := fun h ↦ hv ⟨i, h⟩
    simp only [mappedParityMatrix, Matrix.of_apply,
      show Φ i ∈ Finset.univ.map Φ from Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩,
      ↓reduceIte, hne]
    exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun j' _ ↦ by
      simp [show Φ j' ≠ v from fun h ↦ hv ⟨j', h⟩]
  · exact mappedParityMatrix_apply_notMem_left Φ A hu

private lemma sum_mappedParityMatrix_filter {n : ℕ} {V : Type*} [Fintype V]
    (Φ : QubitMap n V) (f : V → ZMod 2) (hzero : ∀ w ∉ Set.range Φ, f w = 0) :
    (∑ w : V, f w) = ∑ k : Fin n, f (Φ k) := by
  classical
  have hsplit : (∑ w : V, f w) = ∑ w : V, if w ∈ Finset.univ.map Φ then f w else 0 :=
    Finset.sum_congr rfl fun w _ ↦ by
      by_cases hw : w ∈ Finset.univ.map Φ
      · simp [hw]
      · simp [hw, hzero w (by simpa [Finset.mem_map] using hw)]
  rw [hsplit, ← Finset.sum_filter,
    show Finset.univ.filter (· ∈ Finset.univ.map Φ) = Finset.univ.map Φ by ext; simp,
    Finset.sum_map]

private lemma sum_mappedParityMatrix_left {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (Φ : QubitMap n V) (A : Matrix (Fin n) (Fin n) (ZMod 2)) (i : Fin n) (g : V → ZMod 2) :
    (∑ w : V, mappedParityMatrix Φ A (Φ i) w * g w) = ∑ k : Fin n, A i k * g (Φ k) := by
  rw [sum_mappedParityMatrix_filter Φ _ fun w hw ↦ by
    rw [mappedParityMatrix_apply_notMem_right Φ A hw,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (fun heq ↦ hw ⟨i, heq⟩)), zero_mul]]; simp

private lemma sum_mappedParityMatrix_right {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (Φ : QubitMap n V) (A : Matrix (Fin n) (Fin n) (ZMod 2)) (j : Fin n) (g : V → ZMod 2) :
    (∑ w : V, g w * mappedParityMatrix Φ A w (Φ j)) = ∑ k : Fin n, g (Φ k) * A k j := by
  rw [sum_mappedParityMatrix_filter Φ _ fun w hw ↦ by
    rw [mappedParityMatrix_apply_notMem_left Φ A hw,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (fun heq ↦ hw ⟨j, heq.symm⟩)), mul_zero]]; simp

@[simp] lemma mappedParityMatrix_one {n : ℕ} {V : Type*} [DecidableEq V]
    (Φ : QubitMap n V) : mappedParityMatrix Φ 1 = 1 := by
  ext u v; by_cases hu : u ∈ Set.range Φ <;> by_cases hv : v ∈ Set.range Φ
  · obtain ⟨i, rfl⟩ := hu; obtain ⟨j, rfl⟩ := hv; simp [Matrix.one_apply, Φ.injective.eq_iff]
  · rw [mappedParityMatrix_apply_notMem_right Φ 1 hv, Matrix.one_apply]
  · rw [mappedParityMatrix_apply_notMem_left Φ 1 hu, Matrix.one_apply]
  · rw [mappedParityMatrix_apply_notMem_left Φ 1 hu, Matrix.one_apply]

@[simp] lemma mappedParityMatrix_mul {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (Φ : QubitMap n V) (A B : Matrix (Fin n) (Fin n) (ZMod 2)) :
    mappedParityMatrix Φ (A * B) = mappedParityMatrix Φ A * mappedParityMatrix Φ B := by
  ext u v; rw [Matrix.mul_apply]
  by_cases hu : u ∈ Set.range Φ
  · obtain ⟨i, rfl⟩ := hu; by_cases hv : v ∈ Set.range Φ
    · obtain ⟨j, rfl⟩ := hv; rw [mappedParityMatrix_apply_map, Matrix.mul_apply,
        sum_mappedParityMatrix_left]; exact Finset.sum_congr rfl fun _ _ ↦ by simp
    · rw [mappedParityMatrix_apply_notMem_right Φ (A * B) hv,
        sum_mappedParityMatrix_left Φ A i (fun w ↦ mappedParityMatrix Φ B w v),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (fun heq ↦ hv ⟨i, heq⟩))]
      exact (Finset.sum_eq_zero fun k _ ↦ by
        rw [mappedParityMatrix_apply_notMem_right Φ B hv,
          ite_eq_right_iff.mpr (fun h ↦ absurd h (fun heq ↦ hv ⟨k, heq⟩)), mul_zero]).symm
  · rw [mappedParityMatrix_apply_notMem_left Φ (A * B) hu,
      Finset.sum_eq_single u (fun w _ hwu ↦ by
        rw [mappedParityMatrix_apply_notMem_left Φ A hu,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hwu.symm), zero_mul]) (by simp),
      mappedParityMatrix_apply_notMem_left Φ A hu, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      one_mul, mappedParityMatrix_apply_notMem_left Φ B hu]

/-- Invertibility of `mappedParityMatrix Φ A` is equivalent to invertibility of `A`. -/
lemma isUnit_mappedParityMatrix_iff {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (Φ : QubitMap n V) (A : Matrix (Fin n) (Fin n) (ZMod 2)) :
    IsUnit (mappedParityMatrix Φ A) ↔ IsUnit A := by
  constructor
  · rintro ⟨U, hU⟩; let Uinv : Matrix V V (ZMod 2) := (U⁻¹ : _)
    refine ⟨⟨A, Matrix.of fun i j ↦ Uinv (Φ i) (Φ j), ?_, ?_⟩, rfl⟩ <;> ext i j <;>
      rw [Matrix.mul_apply, Matrix.one_apply]
    · change (∑ k : Fin n, A i k * Uinv (Φ k) (Φ j)) = if i = j then 1 else 0
      rw [← sum_mappedParityMatrix_left Φ A i (fun w ↦ Uinv w (Φ j)), ← Matrix.mul_apply,
        show (mappedParityMatrix Φ A * Uinv) (Φ i) (Φ j) = (1 : Matrix V V (ZMod 2)) (Φ i) (Φ j) by
          rw [← hU]; simp [Uinv], Matrix.one_apply]
      by_cases hij : i = j <;> simp [hij, Φ.injective.ne]
    · change (∑ k : Fin n, Uinv (Φ i) (Φ k) * A k j) = if i = j then 1 else 0
      rw [← sum_mappedParityMatrix_right Φ A j (fun w ↦ Uinv (Φ i) w), ← Matrix.mul_apply,
        show (Uinv * mappedParityMatrix Φ A) (Φ i) (Φ j) = (1 : Matrix V V (ZMod 2)) (Φ i) (Φ j) by
          rw [← hU]; simp [Uinv], Matrix.one_apply]
      by_cases hij : i = j <;> simp [hij, Φ.injective.ne]
  · rintro ⟨U, hU⟩; let Uinv : Matrix (Fin n) (Fin n) (ZMod 2) := (U⁻¹ : _)
    refine ⟨⟨mappedParityMatrix Φ A, mappedParityMatrix Φ Uinv, ?_, ?_⟩, rfl⟩ <;>
      rw [← mappedParityMatrix_mul] <;>
      simp [show A * Uinv = 1 by rw [← hU]; simp [Uinv],
        show Uinv * A = 1 by rw [← hU]; simp [Uinv]]

/-- Map a logical CNOT gate `g : CNOTGate n` to a physical CNOT gate on `m` qubits via `Φ`. -/
def mapCNOTGate {n m : ℕ} (Φ : QubitMap n (Fin m)) (g : CNOTGate n) : CNOTGate m :=
  ⟨Φ g.ctrl, Φ g.target⟩

lemma mapCNOTGate_def {n m : ℕ} (Φ : QubitMap n (Fin m)) (g : CNOTGate n) :
    mapCNOTGate Φ g = ⟨Φ g.ctrl, Φ g.target⟩ := by rfl
@[simp, grind =] lemma mapCNOTGate_mk {n m : ℕ} (Φ : QubitMap n (Fin m)) (c t : Fin n) :
    mapCNOTGate Φ ⟨c, t⟩ = ⟨Φ c, Φ t⟩ := by rfl
@[simp, grind =] lemma mapCNOTGate_ctrl {n m : ℕ} (Φ : QubitMap n (Fin m)) (g : CNOTGate n) :
    (mapCNOTGate Φ g).ctrl = Φ g.ctrl := by rfl
@[simp, grind =] lemma mapCNOTGate_target {n m : ℕ} (Φ : QubitMap n (Fin m)) (g : CNOTGate n) :
    (mapCNOTGate Φ g).target = Φ g.target := by rfl

/-- Map a logical CNOT circuit `C : CNOTCircuit n` to a physical CNOT circuit on `m` qubits. -/
def mapCNOTCircuit {n m : ℕ} (Φ : QubitMap n (Fin m)) (C : CNOTCircuit n) : CNOTCircuit m :=
  C.map (mapCNOTGate Φ)

lemma mapCNOTCircuit_def {n m : ℕ} (Φ : QubitMap n (Fin m)) (C : CNOTCircuit n) :
    mapCNOTCircuit Φ C = C.map (mapCNOTGate Φ) := by rfl
@[simp] lemma mapCNOTCircuit_nil {n m : ℕ} (Φ : QubitMap n (Fin m)) :
    mapCNOTCircuit Φ [] = [] := by rfl
@[simp] lemma mapCNOTCircuit_cons {n m : ℕ} (Φ : QubitMap n (Fin m))
    (g : CNOTGate n) (C : CNOTCircuit n) :
    mapCNOTCircuit Φ (g :: C) = mapCNOTGate Φ g :: mapCNOTCircuit Φ C := by rfl
@[simp] lemma mapCNOTCircuit_append {n m : ℕ} (Φ : QubitMap n (Fin m)) (C₁ C₂ : CNOTCircuit n) :
    mapCNOTCircuit Φ (C₁ ++ C₂) = mapCNOTCircuit Φ C₁ ++ mapCNOTCircuit Φ C₂ := List.map_append

lemma mapCNOTCircuit_isValid {n m : ℕ} (Φ : QubitMap n (Fin m)) {C : CNOTCircuit n}
    (hC : CNOTCircuit.IsValid C) : CNOTCircuit.IsValid (mapCNOTCircuit Φ C) := by
  rw [CNOTCircuit.isValid_iff] at hC ⊢
  intro g hg; rw [mapCNOTCircuit, List.mem_map] at hg; rcases hg with ⟨g₀, hg₀, rfl⟩
  exact (CNOTGate.isValid_iff _).mpr (Φ.injective.ne ((CNOTGate.isValid_iff g₀).mp (hC g₀ hg₀)))

private lemma mappedParityMatrix_rowOpMat {n m : ℕ} (Φ : QubitMap n (Fin m))
    {c t : Fin n} (M : Matrix (Fin n) (Fin n) (ZMod 2)) :
    mappedParityMatrix Φ (rowOpMat n c t * M) =
      rowOpMat m (Φ c) (Φ t) * mappedParityMatrix Φ M := by
  ext u v; rw [rowOpMat_mul_apply]
  by_cases hu : u ∈ Set.range Φ
  · obtain ⟨i, rfl⟩ := hu; by_cases hv : v ∈ Set.range Φ
    · obtain ⟨j, rfl⟩ := hv
      simp only [mappedParityMatrix_apply_map, Φ.injective.eq_iff, rowOpMat_mul_apply]
    · simp only [mappedParityMatrix_apply_notMem_right Φ _ hv, show Φ i ≠ v from fun h ↦ hv ⟨i, h⟩,
        show Φ t ≠ v from fun h ↦ hv ⟨t, h⟩, show Φ c ≠ v from fun h ↦ hv ⟨c, h⟩, ↓reduceIte,
        add_zero]; split_ifs <;> rfl
  · simp [mappedParityMatrix_apply_notMem_left Φ _ hu, show u ≠ Φ t from fun h ↦ hu ⟨t, h.symm⟩]

/-- The parity matrix of `mapCNOTCircuit Φ C` equals `mappedParityMatrix Φ (parityMatrix n C)`. -/
theorem parityMatrix_mapCNOTCircuit {n m : ℕ} (Φ : QubitMap n (Fin m))
    {C : CNOTCircuit n} (hC : CNOTCircuit.IsValid C) :
    parityMatrix m (mapCNOTCircuit Φ C) = mappedParityMatrix Φ (parityMatrix n C) := by
  induction C with
  | nil => simp [parityMatrix_nil, mappedParityMatrix_one]
  | cons g C ih =>
    have hball : ∀ x ∈ g :: C, x.IsValid := (CNOTCircuit.isValid_iff (g :: C)).mp hC
    rw [mapCNOTCircuit_cons, parityMatrix_cons, mapCNOTGate, ih ((CNOTCircuit.isValid_iff C).mpr
      fun x hx ↦ hball x (List.mem_cons_of_mem g hx)), parityMatrix_cons]
    exact (mappedParityMatrix_rowOpMat Φ _).symm

/-- Predicate asserting that `CNOT(c, t)` is allowed on hardware graph `G` (`G.Adj c t`). -/
def IsAllowedCNOT {V : Type*} (G : SimpleGraph V) (c t : V) : Prop := G.Adj c t
@[simp, grind =] lemma isAllowedCNOT_iff {V : Type*} {G : SimpleGraph V} {c t : V} :
    IsAllowedCNOT G c t ↔ G.Adj c t := by rfl

/-- Predicate asserting that row operation `R(c, t)` is allowed on `G` (`G.Adj c t`). -/
def IsAllowedRowOp {V : Type*} (G : SimpleGraph V) (c t : V) : Prop := G.Adj c t
@[simp, grind =] lemma isAllowedRowOp_iff {V : Type*} {G : SimpleGraph V} {c t : V} :
    IsAllowedRowOp G c t ↔ G.Adj c t := by rfl

lemma isAllowedCNOT_iff_isAllowedRowOp {V : Type*} (G : SimpleGraph V) (i j : V) :
    IsAllowedCNOT G i j ↔ IsAllowedRowOp G j i := G.adj_comm i j

/-- Predicate asserting that every CNOT gate in `C` acts on adjacent qubits in `G`. -/
def IsAllowedCNOTCircuit {n : ℕ} (G : SimpleGraph (Fin n)) (C : CNOTCircuit n) : Prop :=
  ∀ g ∈ C, G.Adj g.ctrl g.target
lemma isAllowedCNOTCircuit_def {n : ℕ} (G : SimpleGraph (Fin n)) (C : CNOTCircuit n) :
    IsAllowedCNOTCircuit G C = ∀ g ∈ C, G.Adj g.ctrl g.target := by rfl
@[simp, grind =] lemma isAllowedCNOTCircuit_iff {n : ℕ} {G : SimpleGraph (Fin n)}
    {C : CNOTCircuit n} : IsAllowedCNOTCircuit G C ↔ ∀ g ∈ C, G.Adj g.ctrl g.target := by rfl

lemma IsAllowedCNOTCircuit.isValid {n : ℕ} {G : SimpleGraph (Fin n)} {C : CNOTCircuit n}
    (hC : IsAllowedCNOTCircuit G C) : CNOTCircuit.IsValid C :=
  (CNOTCircuit.isValid_iff C).mpr fun g hg ↦ (CNOTGate.isValid_iff g).mpr (G.ne_of_adj (hC g hg))

lemma isAllowedCNOTCircuit_append {n : ℕ} {G : SimpleGraph (Fin n)} {C₁ C₂ : CNOTCircuit n} :
    IsAllowedCNOTCircuit G (C₁ ++ C₂) ↔ IsAllowedCNOTCircuit G C₁ ∧ IsAllowedCNOTCircuit G C₂ := by
  simp only [isAllowedCNOTCircuit_iff, List.mem_append]; aesop

/-- Predicate asserting that every row operation `(c, t)` in `ops` is allowed on `G`. -/
def IsAllowedRowOps {V : Type*} (G : SimpleGraph V) (ops : List (V × V)) : Prop :=
  ∀ p ∈ ops, IsAllowedRowOp G p.1 p.2
@[simp, grind =] lemma isAllowedRowOps_iff {V : Type*} {G : SimpleGraph V} {ops : List (V × V)} :
    IsAllowedRowOps G ops ↔ ∀ p ∈ ops, G.Adj p.1 p.2 := by rfl
lemma isAllowedRowOps_nil {V : Type*} (G : SimpleGraph V) : IsAllowedRowOps G [] := by simp

lemma IsAllowedRowOps.ne {V : Type*} {G : SimpleGraph V} {ops : List (V × V)}
    (h : IsAllowedRowOps G ops) : ∀ p ∈ ops, p.1 ≠ p.2 := fun p hp ↦ G.ne_of_adj (h p hp)

lemma isAllowedRowOps_append {V : Type*} {G : SimpleGraph V} {ops₁ ops₂ : List (V × V)} :
    IsAllowedRowOps G (ops₁ ++ ops₂) ↔ IsAllowedRowOps G ops₁ ∧ IsAllowedRowOps G ops₂ := by
  simp only [isAllowedRowOps_iff, List.mem_append]; aesop

/-- Synthesizing a CNOT circuit from `ops` yields a hardware-allowed circuit on `G` iff `ops`
consists of hardware-allowed row operations on `G`. -/
theorem isAllowedRowOps_iff_isAllowedCNOTCircuit {n : ℕ}
    (G : SimpleGraph (Fin n)) (ops : List (Fin n × Fin n)) :
    IsAllowedRowOps G ops ↔ IsAllowedCNOTCircuit G (synthesizeFromRowOps n ops) := by
  simp only [isAllowedRowOps_iff, isAllowedCNOTCircuit_iff, synthesizeFromRowOps_def,
    List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact ⟨fun h p hp ↦ (h p hp).symm, fun h p hp ↦ (h p hp).symm⟩

/-! ### 2. General Row Operations and Traversal Algebra -/

/-- Elementary row addition matrix $I + E_{t, c}$ over $\mathbb{Z}_2$ on vertex type `V`. -/
def rowOpMatrix {V : Type*} [DecidableEq V] (c t : V) : Matrix V V (ZMod 2) :=
  Matrix.transvection t c 1

lemma rowOpMatrix_def {V : Type*} [DecidableEq V] (c t : V) :
    rowOpMatrix c t = 1 + Matrix.single t c (1 : ZMod 2) := by rw [rowOpMatrix, Matrix.transvection]
lemma rowOpMatrix_fin_eq (n : ℕ) (c t : Fin n) :
    rowOpMatrix (V := Fin n) c t = rowOpMat n c t := by rw [rowOpMatrix_def, rowOpMat_def]

lemma rowOpMatrix_mul_apply {V W : Type*} [Fintype V] [DecidableEq V]
    {c t : V} (M : Matrix V W (ZMod 2)) (i : V) (j : W) :
    (rowOpMatrix c t * M) i j = if i = t then M t j + M c j else M i j := by
  by_cases hi : i = t <;> simp [rowOpMatrix, hi]

@[simp] lemma det_rowOpMatrix_of_ne {V : Type*} [Fintype V] [DecidableEq V]
    {c t : V} (hct : c ≠ t) : (rowOpMatrix c t).det = 1 :=
  Matrix.det_transvection_of_ne t c hct.symm 1

lemma isUnit_rowOpMatrix_of_ne {V : Type*} [Fintype V] [DecidableEq V]
    {c t : V} (hct : c ≠ t) : IsUnit (rowOpMatrix c t) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [det_rowOpMatrix_of_ne hct]; exact isUnit_one)

/-- Apply a list of row operations `[(c₀, t₀), ...]` sequentially on the left to `M`. -/
def applyRowOpList {V W : Type*} [Fintype V] [DecidableEq V] :
    List (V × V) → Matrix V W (ZMod 2) → Matrix V W (ZMod 2)
  | [], M => M
  | (c, t) :: ops, M => applyRowOpList ops (rowOpMatrix c t * M)

@[simp, grind =] lemma applyRowOpList_nil {V W : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V W (ZMod 2)) : applyRowOpList [] M = M := by rfl
@[simp, grind =] lemma applyRowOpList_cons {V W : Type*} [Fintype V] [DecidableEq V]
    (c t : V) (ops : List (V × V)) (M : Matrix V W (ZMod 2)) :
    applyRowOpList ((c, t) :: ops) M = applyRowOpList ops (rowOpMatrix c t * M) := by rfl
@[simp] lemma applyRowOpList_append {V W : Type*} [Fintype V] [DecidableEq V]
    (ops₁ ops₂ : List (V × V)) (M : Matrix V W (ZMod 2)) :
    applyRowOpList (ops₁ ++ ops₂) M = applyRowOpList ops₂ (applyRowOpList ops₁ M) := by
  induction ops₁ generalizing M with
  | nil => rfl
  | cons p ops₁ ih => rcases p with ⟨c, t⟩; simp [ih]

lemma applyRowOpList_fin_eq (n : ℕ) (ops : List (Fin n × Fin n))
    (M : Matrix (Fin n) (Fin n) (ZMod 2)) : applyRowOpList ops M = applyRowOps n ops M := by
  induction ops generalizing M with
  | nil => simp
  | cons p ops ih => rw [applyRowOpList_cons, applyRowOps_cons, rowOpMatrix_fin_eq, ih]

lemma isUnit_applyRowOpList {V : Type*} [Fintype V] [DecidableEq V] (ops : List (V × V))
    (M : Matrix V V (ZMod 2)) (hne : ∀ p ∈ ops, p.1 ≠ p.2) (hM : IsUnit M) :
    IsUnit (applyRowOpList ops M) := by
  induction ops generalizing M with
  | nil => exact hM
  | cons p ops ih =>
    exact ih _ (fun q hq ↦ hne q (List.mem_cons_of_mem p hq))
      ((isUnit_rowOpMatrix_of_ne (hne p List.mem_cons_self)).mul hM)

lemma applyRowOpList_row_eq_of_forall_snd_ne {V W : Type*} [Fintype V] [DecidableEq V]
    (ops : List (V × V)) (M : Matrix V W (ZMod 2))
    {x : V} (hx : ∀ p ∈ ops, p.2 ≠ x) (j : W) : applyRowOpList ops M x j = M x j := by
  induction ops generalizing M with
  | nil => simp
  | cons p ops ih =>
    rcases p with ⟨c, t⟩
    rw [applyRowOpList_cons, ih _ (fun q hq ↦ hx q (List.mem_cons_of_mem _ hq)),
      rowOpMatrix_mul_apply,
      ite_eq_right_iff.mpr fun hxt ↦ absurd hxt.symm (hx _ List.mem_cons_self)]

lemma applyRowOpList_col_eq_of_zero_on {V W : Type*} [Fintype V] [DecidableEq V]
    (ops : List (V × V)) (M : Matrix V W (ZMod 2))
    (S : Set V) (hS : ∀ p ∈ ops, p.1 ∈ S ∧ p.2 ∈ S) {j : W} (hj : ∀ u ∈ S, M u j = 0)
    (x : V) : applyRowOpList ops M x j = M x j := by
  induction ops generalizing M with
  | nil => simp
  | cons p ops ih =>
    rcases p with ⟨c, t⟩
    have hmem := hS (c, t) List.mem_cons_self
    have hstep : ∀ y : V, (rowOpMatrix c t * M) y j = M y j := fun y ↦ by
      rw [rowOpMatrix_mul_apply]; split_ifs with hy
      · rw [hy, hj t hmem.2, hj c hmem.1, add_zero]
      · rfl
    rw [applyRowOpList_cons, ih _ (fun q hq ↦ hS q (List.mem_cons_of_mem _ hq))
      (fun u hu ↦ by rw [hstep]; exact hj u hu), hstep]

lemma applyRowOpList_col_eq_of_forall_fst_ne {V W : Type*} [Fintype V] [DecidableEq V]
    (ops : List (V × V)) (M : Matrix V W (ZMod 2))
    {r : V} {col : W} (hfst : ∀ p ∈ ops, p.1 ≠ r) (hcol : ∀ u : V, u ≠ r → M u col = 0)
    (x : V) : applyRowOpList ops M x col = M x col := by
  induction ops generalizing M with
  | nil => simp
  | cons p ops ih =>
    rcases p with ⟨c, t⟩
    have hcr := hfst (c, t) List.mem_cons_self
    have hstep : ∀ y : V, (rowOpMatrix c t * M) y col = M y col := fun y ↦ by
      rw [rowOpMatrix_mul_apply]; split_ifs with hy
      · rw [hy, hcol c hcr, add_zero]
      · rfl
    rw [applyRowOpList_cons, ih _ (fun q hq ↦ hfst q (List.mem_cons_of_mem _ hq))
      (fun u hu ↦ by rw [hstep]; exact hcol u hu), hstep]

/-! ### 3. Pivot Row and Pivot Column Selection -/

section PivotSelection

variable {V W : Type*}

/-- Hamming weight of row `r` of `M : Matrix V W (ZMod 2)`. -/
def rowHammingWeight [Fintype W] (M : Matrix V W (ZMod 2)) (r : V) : ℕ :=
  (Finset.univ.filter fun j : W ↦ M r j ≠ 0).card
lemma rowHammingWeight_def [Fintype W] (M : Matrix V W (ZMod 2)) :
    rowHammingWeight M = fun r ↦ (Finset.univ.filter fun j : W ↦ M r j ≠ 0).card := by rfl
@[simp, grind =] lemma rowHammingWeight_apply [Fintype W] (M : Matrix V W (ZMod 2)) (r : V) :
    rowHammingWeight M r = (Finset.univ.filter fun j : W ↦ M r j ≠ 0).card := by rfl

/-- Hamming weight of column `c` of `M : Matrix V W (ZMod 2)`. -/
def colHammingWeight [Fintype V] (M : Matrix V W (ZMod 2)) (c : W) : ℕ :=
  (Finset.univ.filter fun i : V ↦ M i c ≠ 0).card
lemma colHammingWeight_def [Fintype V] (M : Matrix V W (ZMod 2)) :
    colHammingWeight M = fun c ↦ (Finset.univ.filter fun i : V ↦ M i c ≠ 0).card := by rfl
@[simp, grind =] lemma colHammingWeight_apply [Fintype V] (M : Matrix V W (ZMod 2)) (c : W) :
    colHammingWeight M c = (Finset.univ.filter fun i : V ↦ M i c ≠ 0).card := by rfl

/-- Candidate pivot row set $R_0$: non-cut vertices of `G`. -/
noncomputable def candidatePivotRows [Fintype V] (G : SimpleGraph V) : Finset V := by
  classical exact Finset.univ.filter (IsNonCutVertex G)
@[simp, grind =] lemma mem_candidatePivotRows_iff [Fintype V] {G : SimpleGraph V} {r : V} :
    r ∈ candidatePivotRows G ↔ IsNonCutVertex G r := by classical simp [candidatePivotRows]

/-- On any finite connected graph with at least two vertices, $R_0$ is nonempty. -/
theorem candidatePivotRows_nonempty [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) : (candidatePivotRows G).Nonempty :=
  let ⟨v, hv⟩ := exists_isNonCutVertex_of_connected hG hcard
  ⟨v, mem_candidatePivotRows_iff.mpr hv⟩

/-- Minimum-weight pivot row set $R_1$: non-cut vertices of `G` minimizing `rowHammingWeight M`. -/
noncomputable def minWeightPivotRows [Fintype V] [Fintype W]
    (G : SimpleGraph V) (M : Matrix V W (ZMod 2)) : Finset V :=
  (candidatePivotRows G).filter fun r ↦
    ∀ r' ∈ candidatePivotRows G, rowHammingWeight M r ≤ rowHammingWeight M r'

@[simp, grind =] lemma mem_minWeightPivotRows_iff [Fintype V] [Fintype W]
    {G : SimpleGraph V} {M : Matrix V W (ZMod 2)} {r : V} :
    r ∈ minWeightPivotRows G M ↔
      IsNonCutVertex G r ∧
        ∀ r', IsNonCutVertex G r' → rowHammingWeight M r ≤ rowHammingWeight M r' := by
  simp [minWeightPivotRows]

lemma minWeightPivotRows_subset [Fintype V] [Fintype W] (G : SimpleGraph V)
    (M : Matrix V W (ZMod 2)) : minWeightPivotRows G M ⊆ candidatePivotRows G :=
  Finset.filter_subset _ _

/-- On any finite connected graph with at least two vertices, $R_1$ is nonempty. -/
theorem minWeightPivotRows_nonempty [Fintype V] [Fintype W] {G : SimpleGraph V}
    (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) (M : Matrix V W (ZMod 2)) :
    (minWeightPivotRows G M).Nonempty :=
  let ⟨r, hr, hmin⟩ := (candidatePivotRows G).exists_min_image (rowHammingWeight M)
    (candidatePivotRows_nonempty hG hcard)
  ⟨r, Finset.mem_filter.mpr ⟨hr, hmin⟩⟩

/-- Candidate pivot column set $C_0$ for pivot row `r`: columns nonzero at row `r`. -/
def candidatePivotCols [Fintype W] (M : Matrix V W (ZMod 2)) (r : V) : Finset W :=
  Finset.univ.filter fun c ↦ M r c ≠ 0
@[simp, grind =] lemma mem_candidatePivotCols_iff [Fintype W] {M : Matrix V W (ZMod 2)}
    {r : V} {c : W} : c ∈ candidatePivotCols M r ↔ M r c ≠ 0 := by simp [candidatePivotCols]

lemma candidatePivotCols_nonempty_of_exists [Fintype W] {M : Matrix V W (ZMod 2)} {r : V}
    (h : ∃ c, M r c ≠ 0) : (candidatePivotCols M r).Nonempty :=
  let ⟨c, hc⟩ := h; ⟨c, mem_candidatePivotCols_iff.mpr hc⟩

/-- Whenever `M : Matrix V V (ZMod 2)` is invertible, $C_0$ is nonempty for every row `r`. -/
theorem candidatePivotCols_nonempty_of_isUnit [Fintype V] [DecidableEq V]
    {M : Matrix V V (ZMod 2)} (hM : IsUnit M) (r : V) : (candidatePivotCols M r).Nonempty := by
  by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
  have hrow : ∀ c : V, M r c = 0 := fun c ↦ by
    by_contra hc; exact Finset.notMem_empty c (h ▸ mem_candidatePivotCols_iff.mpr hc)
  have hunit : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  rw [Matrix.det_eq_zero_of_row_eq_zero r hrow] at hunit; exact not_isUnit_zero hunit

/-- Minimum-weight pivot column set $C_1$ for row `r`: columns in $C_0$ minimizing
`colHammingWeight M`. -/
def minWeightPivotCols [Fintype V] [Fintype W] (M : Matrix V W (ZMod 2)) (r : V) : Finset W :=
  (candidatePivotCols M r).filter fun c ↦
    ∀ c' ∈ candidatePivotCols M r, colHammingWeight M c ≤ colHammingWeight M c'

@[simp, grind =] lemma mem_minWeightPivotCols_iff [Fintype V] [Fintype W]
    {M : Matrix V W (ZMod 2)} {r : V} {c : W} :
    c ∈ minWeightPivotCols M r ↔
      M r c ≠ 0 ∧ ∀ c', M r c' ≠ 0 → colHammingWeight M c ≤ colHammingWeight M c' := by
  simp [minWeightPivotCols]

lemma minWeightPivotCols_subset [Fintype V] [Fintype W] (M : Matrix V W (ZMod 2)) (r : V) :
    minWeightPivotCols M r ⊆ candidatePivotCols M r := Finset.filter_subset _ _

lemma minWeightPivotCols_nonempty_of_exists [Fintype V] [Fintype W]
    {M : Matrix V W (ZMod 2)} {r : V} (h : ∃ c, M r c ≠ 0) :
    (minWeightPivotCols M r).Nonempty :=
  let ⟨c, hc, hmin⟩ := (candidatePivotCols M r).exists_min_image (colHammingWeight M)
    (candidatePivotCols_nonempty_of_exists h)
  ⟨c, mem_minWeightPivotCols_iff.mpr ⟨mem_candidatePivotCols_iff.mp hc,
    fun c' hc' ↦ hmin c' (mem_candidatePivotCols_iff.mpr hc')⟩⟩

/-- Whenever `M : Matrix V V (ZMod 2)` is invertible, $C_1$ is nonempty for every row `r`. -/
theorem minWeightPivotCols_nonempty_of_isUnit [Fintype V] [DecidableEq V]
    {M : Matrix V V (ZMod 2)} (hM : IsUnit M) (r : V) : (minWeightPivotCols M r).Nonempty :=
  minWeightPivotCols_nonempty_of_exists (let ⟨c, hc⟩ := candidatePivotCols_nonempty_of_isUnit hM r
    ⟨c, mem_candidatePivotCols_iff.mp hc⟩)

end PivotSelection

/-! ### 4. Leaf-Pruned Steiner Trees and Rooted Tree Depth Order -/

section PrunedSteinerTrees

variable {V : Type*}

/-- Predicate asserting that `T` is a leaf-pruned Steiner tree of `G` spanning `S` and rooted at
`r`: every non-terminal, non-root vertex of `T` has at least one child in `(T.coe, r)`. -/
def IsLeafPrunedSteinerTree (G : SimpleGraph V) (S : Finset V) (r : V) (T : G.Subgraph) : Prop :=
  ∃ (hT : IsSteinerTreeSolution G (S : Set V) T) (hr : r ∈ T.verts),
    ∀ v : T.verts, (v : V) ∉ S → (v : V) ≠ r → ∃ w : T.verts, hT.isTree.IsChild ⟨r, hr⟩ v w

lemma isLeafPrunedSteinerTree_def (G : SimpleGraph V) (S : Finset V) (r : V) (T : G.Subgraph) :
    IsLeafPrunedSteinerTree G S r T =
      ∃ (hT : IsSteinerTreeSolution G (S : Set V) T) (hr : r ∈ T.verts),
        ∀ v : T.verts, (v : V) ∉ S → (v : V) ≠ r →
          ∃ w : T.verts, hT.isTree.IsChild ⟨r, hr⟩ v w := by rfl

@[simp] lemma isLeafPrunedSteinerTree_iff {G : SimpleGraph V} {S : Finset V} {r : V}
    {T : G.Subgraph} :
    IsLeafPrunedSteinerTree G S r T ↔
      ∃ (hT : IsSteinerTreeSolution G (S : Set V) T) (hr : r ∈ T.verts),
        ∀ v : T.verts, (v : V) ∉ S → (v : V) ≠ r →
          ∃ w : T.verts, hT.isTree.IsChild ⟨r, hr⟩ v w := by rfl

lemma IsLeafPrunedSteinerTree.isSteinerTree {G : SimpleGraph V} {S : Finset V} {r : V}
    {T : G.Subgraph} (hp : IsLeafPrunedSteinerTree G S r T) :
    IsSteinerTreeSolution G (S : Set V) T := hp.choose

lemma IsLeafPrunedSteinerTree.root_mem {G : SimpleGraph V} {S : Finset V} {r : V}
    {T : G.Subgraph} (hp : IsLeafPrunedSteinerTree G S r T) : r ∈ T.verts :=
  hp.choose_spec.choose

private def deleteSingleVertIso {G : SimpleGraph V} (T : G.Subgraph) (v : T.verts) :
    (T.coe.induce {u : T.verts | u ≠ v}) ≃g (T.deleteVerts {(v : V)}).coe where
  toFun u := ⟨u.1.1, u.1.2, fun h ↦ u.2 (Subtype.ext (by simpa using h))⟩
  invFun x := ⟨⟨x.1, x.2.1⟩, fun h ↦ x.2.2 (by simpa using congrArg Subtype.val h)⟩
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  map_rel_iff' {a b} := by
    change (T.deleteVerts {(v : V)}).Adj a.1.1 b.1.1 ↔ T.Adj a.1.1 b.1.1
    rw [Subgraph.deleteVerts_adj]
    exact ⟨fun h ↦ h.2.2.2.2, fun hadj ↦ ⟨a.1.2, fun h ↦ a.2 (Subtype.ext (by simpa using h)),
      b.1.2, fun h ↦ b.2 (Subtype.ext (by simpa using h)), hadj⟩⟩

private lemma deleteVert_isSteinerTree_of_no_children {G : SimpleGraph V} {Q : Set V}
    {T : G.Subgraph} (hT : IsSteinerTreeSolution G Q T) (r v : T.verts)
    (hvQ : (v : V) ∉ Q) (hvr : v ≠ r) (hleaf : ∀ w : T.verts, ¬ hT.isTree.IsChild r v w) :
    IsSteinerTreeSolution G Q (T.deleteVerts {(v : V)}) := by
  have hnt : Nontrivial T.verts := ⟨⟨v, r, hvr⟩⟩
  refine ⟨⟨(deleteSingleVertIso T v).connected_iff.mp (hT.isNonCutVertex_of_no_children r v hleaf),
    SimpleGraph.IsAcyclic.comap (deleteSingleVertIso T v).symm.toHom
      (deleteSingleVertIso T v).symm.injective
      (SimpleGraph.IsAcyclic.comap ⟨Subtype.val, id⟩ Subtype.val_injective hT.isTree.isAcyclic)⟩,
    fun x hx ↦ ?_⟩
  rw [Subgraph.deleteVerts_verts]
  exact ⟨hT.subset_verts hx, fun hxv ↦ hvQ (by simpa using hxv ▸ hx)⟩

/-- Prune redundant non-terminal, non-root Steiner leaves from `T`, returning a minimal Steiner
tree `T' ≤ T` spanning `insert r S`. -/
noncomputable def pruneSteinerTree {G : SimpleGraph V}
    (S : Finset V) (r : V) (T : G.Subgraph) : G.Subgraph := by
  classical
  exact let cand : Set G.Subgraph :=
    {T' | T' ≤ T ∧ IsSteinerTreeSolution G (insert r (S : Set V)) T'}
    if h : cand.Nonempty then (measure fun H : G.Subgraph ↦ H.verts.ncard).wf.min cand h else T

/-- Pruning a Steiner tree `T` spanning `S` with `r ∈ T.verts` produces a leaf-pruned Steiner tree
`T' ≤ T` spanning `S` and containing `r`. -/
theorem pruneSteinerTree_isSteinerTree [Finite V] {G : SimpleGraph V} {S : Finset V} {r : V}
    {T : G.Subgraph} (hT : IsSteinerTreeSolution G (S : Set V) T) (hr : r ∈ T.verts) :
    let T' := pruneSteinerTree S r T
    T' ≤ T ∧ IsLeafPrunedSteinerTree G S r T' := by
  classical
  let cand : Set G.Subgraph := {T' | T' ≤ T ∧ IsSteinerTreeSolution G (insert r (S : Set V)) T'}
  have hne : cand.Nonempty :=
    ⟨T, le_rfl, hT.isTree, fun x hx ↦ hx.elim (fun e ↦ e ▸ hr) fun h ↦ hT.subset_verts h⟩
  let wf := (measure fun H : G.Subgraph ↦ H.verts.ncard).wf
  have hpruned_eq : pruneSteinerTree S r T = wf.min cand hne := by
    unfold pruneSteinerTree; simp only [cand, hne, ↓reduceDIte]
  rcases wf.min_mem cand hne with ⟨hle, hT'_ins⟩
  have hT' : IsSteinerTreeSolution G (S : Set V) (wf.min cand hne) :=
    hT'_ins.mono_terminals (Set.subset_insert r (S : Set V))
  have hr' : r ∈ (wf.min cand hne).verts := hT'_ins.subset_verts (Set.mem_insert r _)
  dsimp only; rw [hpruned_eq]
  refine ⟨hle, hT', hr', fun v hvS hvr ↦ ?_⟩
  by_contra hno; push Not at hno
  have hdel_mem : (wf.min cand hne).deleteVerts {(v : V)} ∈ cand :=
    ⟨Subgraph.deleteVerts_le.trans hle, deleteVert_isSteinerTree_of_no_children hT'_ins ⟨r, hr'⟩ v
      (by simp [hvS, hvr]) (fun h ↦ hvr (congrArg Subtype.val h)) hno⟩
  refine wf.not_lt_min cand hdel_mem ?_
  change ((wf.min cand hne).deleteVerts {(v : V)}).verts.ncard < (wf.min cand hne).verts.ncard
  rw [Subgraph.deleteVerts_verts]; exact Set.ncard_sdiff_singleton_lt_of_mem v.2

private noncomputable def vertsFilter [Finite V] {G : SimpleGraph V} (T : G.Subgraph)
    (P : T.verts → Prop) : Finset T.verts :=
  @Finset.filter T.verts P (Classical.decPred P) (@Finset.univ T.verts (Fintype.ofFinite T.verts))

@[simp] private lemma mem_vertsFilter [Finite V] {G : SimpleGraph V} {T : G.Subgraph}
    {P : T.verts → Prop} {v : T.verts} : v ∈ vertsFilter T P ↔ P v :=
  (@Finset.mem_filter T.verts P (Classical.decPred P)
    (@Finset.univ T.verts (Fintype.ofFinite T.verts)) v).trans
    (and_iff_right (@Finset.mem_univ T.verts (Fintype.ofFinite T.verts) v))

/-- List the vertices of `U : Finset T.verts` in nondecreasing `vertexLength` from root `r`. -/
noncomputable def treeNodesAsc {G : SimpleGraph V} (T : G.Subgraph) (r : T.verts)
    (U : Finset T.verts) : List T.verts :=
  U.toList.mergeSort fun u v ↦ decide (T.coe.vertexLength r u ≤ T.coe.vertexLength r v)

/-- List the vertices of `U : Finset T.verts` in nonincreasing `vertexLength` from root `r`. -/
noncomputable def treeNodesDesc {G : SimpleGraph V} (T : G.Subgraph) (r : T.verts)
    (U : Finset T.verts) : List T.verts :=
  (treeNodesAsc T r U).reverse

lemma treeNodesDesc_def {G : SimpleGraph V} (T : G.Subgraph) (r : T.verts)
    (U : Finset T.verts) : treeNodesDesc T r U = (treeNodesAsc T r U).reverse := by rfl

lemma nodup_treeNodesAsc {G : SimpleGraph V} (T : G.Subgraph) (r : T.verts)
    (U : Finset T.verts) : (treeNodesAsc T r U).Nodup :=
  (Finset.nodup_toList U).perm (List.mergeSort_perm _ _).symm

@[simp] lemma mem_treeNodesAsc {G : SimpleGraph V} {T : G.Subgraph} {r : T.verts}
    {U : Finset T.verts} {v : T.verts} : v ∈ treeNodesAsc T r U ↔ v ∈ U := by
  rw [treeNodesAsc, (List.mergeSort_perm _ _).mem_iff, Finset.mem_toList]

lemma pairwise_treeNodesAsc {G : SimpleGraph V} (T : G.Subgraph) (r : T.verts)
    (U : Finset T.verts) :
    (treeNodesAsc T r U).Pairwise fun u v ↦ T.coe.vertexLength r u ≤ T.coe.vertexLength r v := by
  simpa only [treeNodesAsc, decide_eq_true_eq] using List.pairwise_mergeSort
    (le := fun u v : T.verts ↦ decide (T.coe.vertexLength r u ≤ T.coe.vertexLength r v))
    (fun a b c hab hbc ↦ by simp only [decide_eq_true_eq] at hab hbc ⊢; exact hab.trans hbc)
    (fun a b ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _) U.toList

lemma nodup_treeNodesDesc {G : SimpleGraph V} (T : G.Subgraph) (r : T.verts)
    (U : Finset T.verts) : (treeNodesDesc T r U).Nodup :=
  List.nodup_reverse.mpr (nodup_treeNodesAsc T r U)

@[simp] lemma mem_treeNodesDesc {G : SimpleGraph V} {T : G.Subgraph} {r : T.verts}
    {U : Finset T.verts} {v : T.verts} : v ∈ treeNodesDesc T r U ↔ v ∈ U := by simp [treeNodesDesc]

lemma pairwise_treeNodesDesc {G : SimpleGraph V} (T : G.Subgraph) (r : T.verts)
    (U : Finset T.verts) :
    (treeNodesDesc T r U).Pairwise fun u v ↦ T.coe.vertexLength r v ≤ T.coe.vertexLength r u := by
  rw [treeNodesDesc, List.pairwise_reverse]; exact pairwise_treeNodesAsc T r U

end PrunedSteinerTrees

/-! ### 5. Column Reduction Walks (`proc:column walk`) -/

section ColumnReduction

variable {V W : Type*}

/-- Second bottom-up traversal of column reduction on a rooted tree `(T, r)`: traverse all non-root
vertices `v ∈ T.verts \ {r}` in decreasing depth order from `r`, emitting `(parent(v), v)`. -/
noncomputable def columnWalkPass2 [Finite V] {G : SimpleGraph V} (T : G.Subgraph)
    (hT : T.coe.IsTree) (r : T.verts) : List (V × V) :=
  (treeNodesDesc T r (vertsFilter T (· ≠ r))).map fun v ↦ ((hT.treeParent r v).1, v.1)

/-- Every row operation emitted by `columnWalkPass2` acts along an edge of `T` (hence of `G`). -/
theorem columnWalkPass2_allowed [Finite V] {G : SimpleGraph V} (T : G.Subgraph)
    (hT : T.coe.IsTree) (r : T.verts) : IsAllowedRowOps G (columnWalkPass2 T hT r) := by
  rw [isAllowedRowOps_iff]; intro p hp; rw [columnWalkPass2, List.mem_map] at hp
  rcases hp with ⟨v, hv, rfl⟩; exact T.adj_sub (hT.adj_treeParent (by simpa using hv))

lemma columnWalkPass2_endpoints_mem [Finite V] {G : SimpleGraph V} (T : G.Subgraph)
    (hT : T.coe.IsTree) (r : T.verts) :
    ∀ p ∈ columnWalkPass2 T hT r, p.1 ∈ T.verts ∧ p.2 ∈ T.verts ∧ p.2 ≠ (r : V) := by
  intro p hp; rw [columnWalkPass2, List.mem_map] at hp; rcases hp with ⟨v, hv, rfl⟩
  have hvr : v ≠ r := by simpa using hv
  exact ⟨(hT.treeParent r v).2, v.2, fun h ↦ hvr (Subtype.ext h)⟩

private lemma applyRowOpList_parent_to_child [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (T : G.Subgraph) [DecidablePred (· ∈ T.verts)] (hT : T.coe.IsTree) (r : T.verts)
    (L : List T.verts) (hnd : L.Nodup) (hno : ∀ v ∈ L, v ≠ r)
    (hdesc : L.Pairwise fun u v ↦ T.coe.vertexLength r v ≤ T.coe.vertexLength r u)
    (M : Matrix V W (ZMod 2)) (x : V) (j : W) :
    applyRowOpList (L.map fun v ↦ ((hT.treeParent r v).1, v.1)) M x j =
      if hx : x ∈ T.verts then
        if ⟨x, hx⟩ ∈ L then M x j + M (hT.treeParent r ⟨x, hx⟩).1 j else M x j
      else M x j := by
  induction L generalizing M with
  | nil => simp
  | cons v rest ih =>
    rw [List.nodup_cons] at hnd; rw [List.pairwise_cons] at hdesc
    rw [List.map_cons, applyRowOpList_cons, ih hnd.2
      (fun w hw ↦ hno w (List.mem_cons_of_mem v hw)) hdesc.2]
    by_cases hx : x ∈ T.verts
    · simp only [hx, ↓reduceDIte, List.mem_cons]
      by_cases hxv : (⟨x, hx⟩ : T.verts) = v
      · subst hxv; simp [hnd.1, rowOpMatrix_mul_apply]
      · have hx_ne : x ≠ v.1 := fun h ↦ hxv (Subtype.ext h)
        by_cases hmem : (⟨x, hx⟩ : T.verts) ∈ rest
        · have hp_ne : (hT.treeParent r ⟨x, hx⟩).1 ≠ v.1 := fun hp ↦ by
            have h1 := hdesc.1 ⟨x, hx⟩ hmem
            have h2 := hT.vertexLength_treeParent_add_one
              (hno ⟨x, hx⟩ (List.mem_cons_of_mem v hmem))
            rw [Subtype.ext hp] at h2; omega
          simp [hxv, hmem, rowOpMatrix_mul_apply, hx_ne, hp_ne]
        · simp [hxv, hmem, rowOpMatrix_mul_apply, hx_ne]
    · simp [hx, rowOpMatrix_mul_apply, show x ≠ v.1 from fun h ↦ hx (h ▸ v.2)]

/-- Closed-form entrywise formula for `columnWalkPass2`: every non-root vertex `u ∈ T.verts \ {r}`
receives `M u j + M (treeParent r u) j`, while `r` and all vertices outside `T.verts` stay fixed. -/
theorem columnWalkPass2_apply [Fintype V] [DecidableEq V] {G : SimpleGraph V} (T : G.Subgraph)
    [DecidablePred (· ∈ T.verts)] (hT : T.coe.IsTree) (r : T.verts)
    (M : Matrix V W (ZMod 2)) (u : V) (j : W) :
    applyRowOpList (columnWalkPass2 T hT r) M u j =
      if hu : u ∈ T.verts then
        if u = r.1 then M u j else M u j + M (hT.treeParent r ⟨u, hu⟩).1 j
      else M u j := by
  unfold columnWalkPass2
  rw [applyRowOpList_parent_to_child T hT r _ (nodup_treeNodesDesc _ _ _)
    (fun v hv ↦ by simpa using hv) (pairwise_treeNodesDesc _ _ _) M u j]
  by_cases hu : u ∈ T.verts
  · by_cases hur : u = r.1 <;> simp [hu, hur, Subtype.ext_iff]
  · simp [hu]

/-- Correctness of `columnWalkPass2`: if column `col` of `M` equals the indicator of `T.verts`,
then `columnWalkPass2` reduces column `col` to the standard basis vector `e_r`. -/
theorem columnWalkPass2_correct [Fintype V] [DecidableEq V] {G : SimpleGraph V} (T : G.Subgraph)
    [DecidablePred (· ∈ T.verts)] (hT : T.coe.IsTree) (r : T.verts)
    (M : Matrix V W (ZMod 2)) (col : W)
    (hcol : ∀ u : V, M u col = if u ∈ T.verts then 1 else 0) (u : V) :
    applyRowOpList (columnWalkPass2 T hT r) M u col = if u = r.1 then 1 else 0 := by
  rw [columnWalkPass2_apply]
  by_cases hu : u ∈ T.verts
  · by_cases hur : u = r.1
    · subst hur; simp [r.2, hcol r.1]
    · simp [hu, hur, hcol u, hcol (hT.treeParent r ⟨u, hu⟩).1, (hT.treeParent r ⟨u, hu⟩).2,
        CharTwo.add_self_eq_zero]
  · simp [hu, show u ≠ r.1 from fun h ↦ hu (h ▸ r.2), hcol u]

private noncomputable def steinerChild {G : SimpleGraph V} {S₀ : Finset V} {r : V}
    {T : G.Subgraph} (hp : IsLeafPrunedSteinerTree G S₀ r T) (v : T.verts) : T.verts := by
  classical
  exact if h : v.1 ∉ S₀ ∧ v.1 ≠ r then (hp.choose_spec.choose_spec v h.1 h.2).choose else v

private lemma steinerChild_spec {G : SimpleGraph V} {S₀ : Finset V} {r : V}
    {T : G.Subgraph} (hp : IsLeafPrunedSteinerTree G S₀ r T) {v : T.verts}
    (hvS : v.1 ∉ S₀) (hvr : v.1 ≠ r) :
    hp.isSteinerTree.isTree.IsChild ⟨r, hp.root_mem⟩ v (steinerChild hp v) := by
  unfold steinerChild; split_ifs with hv
  · exact (hp.choose_spec.choose_spec v hvS hvr).choose_spec
  · exact absurd ⟨hvS, hvr⟩ hv

/-- First bottom-up traversal of column reduction on a leaf-pruned Steiner tree `(T, r)` for `S₀`:
traverse Steiner nodes `v ∈ T.verts \ S₀` (`v ≠ r`) in decreasing depth, emitting `(child(v), v)`.
-/
noncomputable def columnWalkPass1 [Finite V] {G : SimpleGraph V} (S₀ : Finset V) (r : V)
    (T : G.Subgraph) (hp : IsLeafPrunedSteinerTree G S₀ r T) : List (V × V) :=
  (treeNodesDesc T ⟨r, hp.root_mem⟩
    (vertsFilter T fun v ↦ v.1 ∉ S₀ ∧ v.1 ≠ r)).map fun v ↦ ((steinerChild hp v).1, v.1)

/-- Every row operation emitted by `columnWalkPass1` acts along an edge of `T` (hence of `G`). -/
theorem columnWalkPass1_allowed [Finite V] {G : SimpleGraph V} (S₀ : Finset V) (r : V)
    (T : G.Subgraph) (hp : IsLeafPrunedSteinerTree G S₀ r T) :
    IsAllowedRowOps G (columnWalkPass1 S₀ r T hp) := by
  rw [isAllowedRowOps_iff]; intro p hmem; rw [columnWalkPass1, List.mem_map] at hmem
  rcases hmem with ⟨v, hv, rfl⟩
  have hv' : v.1 ∉ S₀ ∧ v.1 ≠ r := by simpa using hv
  exact (T.adj_sub (steinerChild_spec hp hv'.1 hv'.2).adj).symm

lemma columnWalkPass1_endpoints_mem [Finite V] {G : SimpleGraph V} (S₀ : Finset V) (r : V)
    (T : G.Subgraph) (hp : IsLeafPrunedSteinerTree G S₀ r T) :
    ∀ p ∈ columnWalkPass1 S₀ r T hp,
      p.1 ∈ T.verts ∧ p.2 ∈ T.verts ∧ p.2 ∉ S₀ ∧ p.2 ≠ r := by
  intro p hmem; rw [columnWalkPass1, List.mem_map] at hmem; rcases hmem with ⟨v, hv, rfl⟩
  have hv' : v.1 ∉ S₀ ∧ v.1 ≠ r := by simpa using hv
  exact ⟨(steinerChild hp v).2, v.2, hv'.1, hv'.2⟩

private lemma applyRowOpList_child_to_steiner [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (T : G.Subgraph) (hT : T.coe.IsTree) (r : T.verts)
    (L : List T.verts) (c : T.verts → T.verts)
    (hnd : L.Nodup) (hchild : ∀ v ∈ L, hT.IsChild r v (c v))
    (hdesc : L.Pairwise fun u v ↦ T.coe.vertexLength r v ≤ T.coe.vertexLength r u)
    (M : Matrix V W (ZMod 2)) (col : W)
    (hones : ∀ u : T.verts, u ∉ L → M u.1 col = 1) (hzeros : ∀ v ∈ L, M v.1 col = 0) :
    ∀ u : T.verts, applyRowOpList (L.map fun v ↦ ((c v).1, v.1)) M u.1 col = 1 := by
  induction L generalizing M with
  | nil => exact fun u ↦ hones u (by simp)
  | cons v rest ih =>
    rw [List.nodup_cons] at hnd; rw [List.pairwise_cons] at hdesc
    have hcv : hT.IsChild r v (c v) := hchild v List.mem_cons_self
    have hcv_notMem : c v ∉ v :: rest := fun hmem ↦ by
      have hlen := hcv.vertexLength_eq
      rcases List.mem_cons.mp hmem with h_eq | h_rest
      · rw [h_eq] at hlen; omega
      · have := hdesc.1 (c v) h_rest; omega
    rw [List.map_cons, applyRowOpList_cons]
    refine ih hnd.2 (fun w hw ↦ hchild w (List.mem_cons_of_mem v hw)) hdesc.2 _ ?_ ?_
    · intro u hu_not_rest; rw [rowOpMatrix_mul_apply]
      by_cases huv : u.1 = v.1
      · simp [huv, hzeros v List.mem_cons_self, hones (c v) hcv_notMem]
      · simp only [huv, ↓reduceIte]
        exact hones u fun hc ↦ (List.mem_cons.mp hc).elim (fun h ↦ huv (congrArg _ h)) hu_not_rest
    · intro w hw
      simp [rowOpMatrix_mul_apply, show w.1 ≠ v.1 from fun h ↦ hnd.1 (Subtype.ext h ▸ hw),
        hzeros w (List.mem_cons_of_mem v hw)]

/-- Correctness of `columnWalkPass1`: if `r ∈ S₀` and column `col` of `M` equals the indicator of
`S₀`, then `columnWalkPass1` sets column `col` to the indicator of `T.verts`. -/
theorem columnWalkPass1_correct [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (S₀ : Finset V) (r : V) (hrS : r ∈ S₀) (T : G.Subgraph) [DecidablePred (· ∈ T.verts)]
    (hp : IsLeafPrunedSteinerTree G S₀ r T) (M : Matrix V W (ZMod 2)) (col : W)
    (hcol : ∀ u : V, M u col = if u ∈ S₀ then 1 else 0) (u : V) :
    applyRowOpList (columnWalkPass1 S₀ r T hp) M u col = if u ∈ T.verts then 1 else 0 := by
  by_cases hu : u ∈ T.verts
  · simp only [hu, ↓reduceIte]; unfold columnWalkPass1
    exact applyRowOpList_child_to_steiner T hp.isSteinerTree.isTree ⟨r, hp.root_mem⟩ _
      (steinerChild hp) (nodup_treeNodesDesc _ _ _)
      (fun v hv ↦ by
        have hv' : v.1 ∉ S₀ ∧ v.1 ≠ r := by simpa using hv
        exact steinerChild_spec hp hv'.1 hv'.2)
      (pairwise_treeNodesDesc _ _ _) M col
      (fun x hx ↦ by
        have hxS : x.1 ∈ S₀ := by
          by_contra hxS
          exact hx (mem_treeNodesDesc.mpr (by simp [hxS, show x.1 ≠ r from fun h ↦ hxS (h ▸ hrS)]))
        simp [hcol x.1, hxS])
      (fun v hv ↦ by
        have hv' : v.1 ∉ S₀ ∧ v.1 ≠ r := by simpa using hv
        simp [hcol v.1, hv'.1]) ⟨u, hu⟩
  · simp only [hu, ↓reduceIte]
    have huS : u ∉ S₀ := fun huS ↦ hu (hp.isSteinerTree.subset_verts huS)
    rw [applyRowOpList_row_eq_of_forall_snd_ne _ M
      (fun p hp_mem hpu ↦ hu (by
        rw [← hpu]; exact (columnWalkPass1_endpoints_mem S₀ r T hp p hp_mem).2.1)) col,
      hcol u]
    simp [huS]

/-- Combined column-reduction walk `ℓ₀` (`proc:column walk`): returns `[]` when `S₀.card ≤ 1` and
`columnWalkPass1 ++ columnWalkPass2` when `1 < S₀.card`. -/
noncomputable def columnWalkOps [Finite V] {G : SimpleGraph V} (S₀ : Finset V) (r : V)
    (T : G.Subgraph) (hp : IsLeafPrunedSteinerTree G S₀ r T) : List (V × V) :=
  if S₀.card ≤ 1 then []
  else columnWalkPass1 S₀ r T hp ++ columnWalkPass2 T hp.isSteinerTree.isTree ⟨r, hp.root_mem⟩

lemma columnWalkOps_def [Finite V] {G : SimpleGraph V} (S₀ : Finset V) (r : V)
    (T : G.Subgraph) (hp : IsLeafPrunedSteinerTree G S₀ r T) :
    columnWalkOps S₀ r T hp =
      if S₀.card ≤ 1 then []
      else columnWalkPass1 S₀ r T hp ++
        columnWalkPass2 T hp.isSteinerTree.isTree ⟨r, hp.root_mem⟩ := by rfl

/-- Every row operation in `columnWalkOps` is allowed on hardware graph `G`. -/
theorem columnWalkOps_allowed [Finite V] {G : SimpleGraph V} (S₀ : Finset V) (r : V)
    (T : G.Subgraph) (hp : IsLeafPrunedSteinerTree G S₀ r T) :
    IsAllowedRowOps G (columnWalkOps S₀ r T hp) := by
  unfold columnWalkOps; split_ifs
  · simp
  · exact isAllowedRowOps_append.mpr
      ⟨columnWalkPass1_allowed S₀ r T hp, columnWalkPass2_allowed _ _ _⟩

lemma columnWalkOps_endpoints_mem [Finite V] {G : SimpleGraph V} (S₀ : Finset V) (r : V)
    (T : G.Subgraph) (hp : IsLeafPrunedSteinerTree G S₀ r T) :
    ∀ p ∈ columnWalkOps S₀ r T hp, p.1 ∈ T.verts ∧ p.2 ∈ T.verts := by
  unfold columnWalkOps; split_ifs
  · simp
  · intro p hmem; rcases List.mem_append.mp hmem with h1 | h2
    · exact ⟨(columnWalkPass1_endpoints_mem S₀ r T hp p h1).1,
        (columnWalkPass1_endpoints_mem S₀ r T hp p h1).2.1⟩
    · exact ⟨(columnWalkPass2_endpoints_mem _ _ _ p h2).1,
        (columnWalkPass2_endpoints_mem _ _ _ p h2).2.1⟩

/-- Correctness of `columnWalkOps`: if `r ∈ S₀` and column `col` of `M` equals the indicator of
`S₀`, then `columnWalkOps` reduces column `col` to the standard basis vector `e_r`. -/
theorem columnWalkOps_correct [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (S₀ : Finset V) (r : V) (hrS : r ∈ S₀) (T : G.Subgraph)
    (hp : IsLeafPrunedSteinerTree G S₀ r T) (M : Matrix V W (ZMod 2)) (col : W)
    (hcol : ∀ u : V, M u col = if u ∈ S₀ then 1 else 0) (u : V) :
    applyRowOpList (columnWalkOps S₀ r T hp) M u col = if u = r then 1 else 0 := by
  classical
  unfold columnWalkOps
  by_cases hcard : S₀.card ≤ 1
  · simp only [hcard, ↓reduceIte, applyRowOpList_nil, hcol u]
    have hsub : S₀ = {r} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hrS, fun x hx ↦
      Finset.card_le_one.mp hcard x hx r hrS⟩
    simp [hsub]
  · simp only [hcard, ↓reduceIte, applyRowOpList_append]
    exact columnWalkPass2_correct T hp.isSteinerTree.isTree ⟨r, hp.root_mem⟩
      (applyRowOpList (columnWalkPass1 S₀ r T hp) M) col
      (columnWalkPass1_correct S₀ r hrS T hp M col hcol) u

end ColumnReduction

end

end Papers.arxiv_2405_19891
