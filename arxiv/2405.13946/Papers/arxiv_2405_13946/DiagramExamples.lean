module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jin Lee, Sofía González-García,
Zheng Zhang, Haewon Jeong, "Coded Computing Meets Quantum Circuit Simulation:
Coded Parallel Tensor Network Contraction Algorithm", arXiv:2405.13946 (v1),
https://arxiv.org/abs/2405.13946v1. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2405_13946/README.md.
-/

public import Papers.arxiv_2405_13946.TensorNetwork
public import Papers.arxiv_2405_13946.NetworkSlicing
public import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Diagrammatic Tensor Network Contraction and Parallel Slicing Examples

This module formalizes the concrete tensor network topologies, contractions, sequential
contraction-order invariance, and parallel hyperedge slicing decomposition from Section II
(Figures 2 and 3) of Lee, González-García, Zhang, and Jeong (`arXiv:2405.13946v1`).

## Main declarations

* `Papers.arxiv_2405_13946.singleSharedEdgeTopology` and
  `Papers.arxiv_2405_13946.singleSharedEdgeTopology_contract`: single $m$-node shared closed
  edge topology and its $m$-fold contraction sum.
* `Papers.arxiv_2405_13946.matrixMulContraction`,
  `Papers.arxiv_2405_13946.matrixMulTopology`, and
  `Papers.arxiv_2405_13946.matrixMulTopology_contract`: two-node matrix multiplication network
  and equivalence with `Matrix.of A * Matrix.of B`.
* `Papers.arxiv_2405_13946.triangleContraction`,
  `Papers.arxiv_2405_13946.triangleTopology`, and
  `Papers.arxiv_2405_13946.triangleContraction_seq_order_invariant`: three-node triangle tensor
  network and sequential contraction-order independence ($j \to k \to l$ versus $l \to k \to j$).
* `Papers.arxiv_2405_13946.hyperedge3Contraction`,
  `Papers.arxiv_2405_13946.hyperedge3Topology`, and
  `Papers.arxiv_2405_13946.hyperedge3Topology_contract`: three-node hyperedge tensor network.
* `Papers.arxiv_2405_13946.sampleTopology`,
  `Papers.arxiv_2405_13946.sampleNetworkContraction`,
  `Papers.arxiv_2405_13946.sampleNetworkSlice`,
  `Papers.arxiv_2405_13946.sampleNetworkRemainder`, and
  `Papers.arxiv_2405_13946.sampleFactoredSlicedNetwork`: 7-node sample tensor network sliced
  along the 3-node hyperedge $k$, with slice-sum equivalence and factored remainder form.

## Source correspondence

* Section II-A (`new_background.tex` lines 7–11):
  `singleSharedEdgeTopology`, `matrixMulTopology`, `matrixMulContraction`,
  `matrixMulContraction_eq_mul`, `triangleTopology`, `triangleContraction`,
  `triangleContraction_seq_order_invariant`, `hyperedge3Topology`, `hyperedge3Contraction`.
* Section II-B (`new_background.tex` lines 43–63):
  `sampleTopology`, `sampleNetworkContraction`, `sampleNetworkSlice`, `sampleNetworkRemainder`,
  `sampleNetworkContraction_eq_sum_slices`, `sampleNetworkSlice_eq_factored`,
  `sampleFactoredSlicedNetwork`, `sampleTopology_toFactored_finalContraction`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2405_13946

public section

/-! ### 1. Single shared $m$-node closed edge and basic contraction networks -/

/-- Concrete hypergraph topology of a single $m$-node closed edge of dimension `L` shared by all
`m` nodes `Fin m`, with one open edge of dimension `dOpen` per node. -/
@[expose] def singleSharedEdgeTopology (m dOpen L : ℕ) :
    TensorNetworkTopology (Fin m) (Fin m) Unit where
  openDim _ := dOpen
  closedDim _ := L
  incOpen v := {v}
  incClosed _ := {()}

/-- Definitional expansion of `singleSharedEdgeTopology`. -/
theorem singleSharedEdgeTopology_def (m dOpen L : ℕ) :
    singleSharedEdgeTopology m dOpen L =
      { openDim := fun _ ↦ dOpen
        closedDim := fun _ ↦ L
        incOpen := fun v ↦ {v}
        incClosed := fun _ ↦ {()} } :=
  rfl

/-- In `singleSharedEdgeTopology m dOpen L`, the shared closed edge `()` has multiplicity `m`. -/
@[simp]
theorem singleSharedEdgeTopology_edgeMultiplicity (m dOpen L : ℕ) :
    (singleSharedEdgeTopology m dOpen L).edgeMultiplicity () = m := by
  rw [TensorNetworkTopology.edgeMultiplicity_def]
  have hset : (singleSharedEdgeTopology m dOpen L).incidentNodes () = Finset.univ := by
    ext v
    rw [TensorNetworkTopology.mem_incidentNodes, singleSharedEdgeTopology_def]
    simp
  rw [hset, Finset.card_univ, Fintype.card_fin]

/-- When $m = 2$, the shared closed edge in `singleSharedEdgeTopology 2 dOpen L` is a
2-node edge. -/
theorem singleSharedEdgeTopology_isTwoNodeEdge (dOpen L : ℕ) :
    (singleSharedEdgeTopology 2 dOpen L).IsTwoNodeEdge () := by
  rw [TensorNetworkTopology.isTwoNodeEdge_iff, singleSharedEdgeTopology_edgeMultiplicity]

/-- When $m > 2$, the shared closed edge in `singleSharedEdgeTopology m dOpen L` is a
hyperedge. -/
theorem singleSharedEdgeTopology_isHyperedge {m : ℕ} (hm : 2 < m) (dOpen L : ℕ) :
    (singleSharedEdgeTopology m dOpen L).IsHyperedge () := by
  rw [TensorNetworkTopology.isHyperedge_iff, singleSharedEdgeTopology_edgeMultiplicity]
  exact hm

private def singleSharedClosedEquiv (m dOpen L : ℕ) :
    (singleSharedEdgeTopology m dOpen L).ClosedAssignment ≃ Fin L where
  toFun γ := γ ()
  invFun j _ := j
  left_inv γ := by ext e; cases e; rfl
  right_inv _ := rfl

/-- Full contraction of `singleSharedEdgeTopology m dOpen L` reduces to summing the $m$-fold
product of node tensors over the single shared closed-edge index $j \in \mathrm{Fin}(L)$. -/
theorem singleSharedEdgeTopology_contract {R : Type*} [CommSemiring R] (m dOpen L : ℕ)
    (A : (singleSharedEdgeTopology m dOpen L).NodeTensors R)
    (ω : (singleSharedEdgeTopology m dOpen L).OpenAssignment) :
    (singleSharedEdgeTopology m dOpen L).contract A ω =
      ∑ j : Fin L,
        ∏ v : Fin m,
          A v ((singleSharedEdgeTopology m dOpen L).restrictOpen v ω) (fun _ ↦ j) := by
  rw [TensorNetworkTopology.contract_def]
  refine Fintype.sum_equiv (singleSharedClosedEquiv m dOpen L) _ _ fun γ ↦ ?_
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rw [TensorNetworkTopology.restrictClosed_def]
  rfl

section ContractionNetworks

variable {I J K L Ia Ib Ic R : Type*} [CommSemiring R]

/-- Two-node tensor contraction $\boldsymbol{C}_{i,k} = \sum_j \boldsymbol{A}_{i,j}
\boldsymbol{B}_{j,k}$ along a shared 2-node closed edge $j$. -/
def matrixMulContraction [Fintype J] (A : I → J → R) (B : J → K → R) (i : I) (k : K) : R :=
  ∑ j : J, A i j * B j k

/-- Definitional expansion of `matrixMulContraction`. -/
theorem matrixMulContraction_def [Fintype J] (A : I → J → R) (B : J → K → R) (i : I) (k : K) :
    matrixMulContraction A B i k = ∑ j : J, A i j * B j k := by
  rw [matrixMulContraction]

/-- Contraction of two 2-dimensional tensors along a single shared index coincides with standard
matrix multiplication (`Matrix.of A * Matrix.of B`). -/
theorem matrixMulContraction_eq_mul [Fintype J] (A : I → J → R) (B : J → K → R) (i : I) (k : K) :
    matrixMulContraction A B i k = (Matrix.of A * Matrix.of B) i k := by
  rw [matrixMulContraction_def]
  rfl

/-- Three-node triangle tensor contraction
$\boldsymbol{T}_{a,b,c} = \sum_{j,k,l} \boldsymbol{A}_{a,j,k}\boldsymbol{B}_{b,k,l}
\boldsymbol{C}_{c,l,j}$ over closed edges $j, k, l$ and open edges $a, b, c$. -/
def triangleContraction [Fintype J] [Fintype K] [Fintype L]
    (A : Ia → J → K → R) (B : Ib → K → L → R) (C : Ic → L → J → R)
    (a : Ia) (b : Ib) (c : Ic) : R :=
  ∑ p : J × K × L, A a p.1 p.2.1 * B b p.2.1 p.2.2 * C c p.2.2 p.1

/-- Definitional expansion of `triangleContraction`. -/
theorem triangleContraction_def [Fintype J] [Fintype K] [Fintype L]
    (A : Ia → J → K → R) (B : Ib → K → L → R) (C : Ic → L → J → R)
    (a : Ia) (b : Ib) (c : Ic) :
    triangleContraction A B C a b c =
      ∑ p : J × K × L, A a p.1 p.2.1 * B b p.2.1 p.2.2 * C c p.2.2 p.1 := by
  rw [triangleContraction]

/-- Sequential contraction of the three-node triangle network in the order $l \to k \to j$
equals the joint contraction `triangleContraction`. -/
theorem triangleContraction_eq_seq_lkj [Fintype J] [Fintype K] [Fintype L]
    (A : Ia → J → K → R) (B : Ib → K → L → R) (C : Ic → L → J → R)
    (a : Ia) (b : Ib) (c : Ic) :
    triangleContraction A B C a b c =
      ∑ j : J, ∑ k : K, ∑ l : L, A a j k * B b k l * C c l j := by
  rw [triangleContraction_def, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fintype.sum_prod_type]

/-- Sequential contraction of the three-node triangle network in the order $j \to k \to l$
equals the joint contraction `triangleContraction`. -/
theorem triangleContraction_eq_seq_jkl [Fintype J] [Fintype K] [Fintype L]
    (A : Ia → J → K → R) (B : Ib → K → L → R) (C : Ic → L → J → R)
    (a : Ia) (b : Ib) (c : Ic) :
    triangleContraction A B C a b c =
      ∑ l : L, ∑ k : K, ∑ j : J, A a j k * B b k l * C c l j := by
  rw [triangleContraction_eq_seq_lkj]
  rw [Finset.sum_comm]
  trans ∑ k : K, ∑ l : L, ∑ j : J, A a j k * B b k l * C c l j
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
  · rw [Finset.sum_comm]

/-- Sequential contraction-order independence for the three-node triangle network:
contracting closed edges in the order $j \to k \to l$ produces the same result as
contracting in the order $l \to k \to j$. -/
theorem triangleContraction_seq_order_invariant [Fintype J] [Fintype K] [Fintype L]
    (A : Ia → J → K → R) (B : Ib → K → L → R) (C : Ic → L → J → R)
    (a : Ia) (b : Ib) (c : Ic) :
    (∑ l : L, ∑ k : K, ∑ j : J, A a j k * B b k l * C c l j) =
      ∑ j : J, ∑ k : K, ∑ l : L, A a j k * B b k l * C c l j := by
  rw [← triangleContraction_eq_seq_jkl, triangleContraction_eq_seq_lkj]

/-- Three-node hyperedge contraction
$\sum_j \boldsymbol{A}_{j,a}\boldsymbol{B}_{b,j}\boldsymbol{C}_{j,c}$ along a 3-node hyperedge
$j$. -/
def hyperedge3Contraction [Fintype J]
    (A : J → Ia → R) (B : Ib → J → R) (C : J → Ic → R)
    (a : Ia) (b : Ib) (c : Ic) : R :=
  ∑ j : J, A j a * B b j * C j c

/-- Definitional expansion of `hyperedge3Contraction`. -/
theorem hyperedge3Contraction_def [Fintype J]
    (A : J → Ia → R) (B : Ib → J → R) (C : J → Ic → R)
    (a : Ia) (b : Ib) (c : Ic) :
    hyperedge3Contraction A B C a b c = ∑ j : J, A j a * B b j * C j c := by
  rw [hyperedge3Contraction]

/-- Concrete hypergraph topology for two-node matrix multiplication
$\boldsymbol{C}_{i,k} = \sum_j \boldsymbol{A}_{i,j}\boldsymbol{B}_{j,k}$: nodes `0, 1 : Fin 2`
correspond to $\boldsymbol{A}, \boldsymbol{B}$, open edges `0, 1 : Fin 2` correspond to $i, k$
of dimensions `dI, dK`, and closed edge `() : Unit` corresponds to $j$ of dimension `dJ`. -/
@[expose] def matrixMulTopology (dI dJ dK : ℕ) :
    TensorNetworkTopology (Fin 2) (Fin 2) Unit where
  openDim | ⟨0, _⟩ => dI | ⟨1, _⟩ => dK
  closedDim _ := dJ
  incOpen | ⟨0, _⟩ => {0} | ⟨1, _⟩ => {1}
  incClosed _ := {()}

private theorem matrixMulTopology_incClosed (dI dJ dK : ℕ) (v : Fin 2) :
    (matrixMulTopology dI dJ dK).incClosed v = {()} :=
  rfl

@[simp]
theorem matrixMulTopology_edgeMultiplicity (dI dJ dK : ℕ) :
    (matrixMulTopology dI dJ dK).edgeMultiplicity () = 2 := by
  rw [TensorNetworkTopology.edgeMultiplicity_def]
  have hset : (matrixMulTopology dI dJ dK).incidentNodes () = Finset.univ := by
    ext v
    rw [TensorNetworkTopology.mem_incidentNodes, matrixMulTopology_incClosed]
    simp
  rw [hset, Finset.card_univ, Fintype.card_fin]

/-- In `matrixMulTopology dI dJ dK`, the shared closed edge `()` is a 2-node edge. -/
theorem matrixMulTopology_isTwoNodeEdge (dI dJ dK : ℕ) :
    (matrixMulTopology dI dJ dK).IsTwoNodeEdge () := by
  rw [TensorNetworkTopology.isTwoNodeEdge_iff, matrixMulTopology_edgeMultiplicity]

/-- Open-edge index assignment $(i, k)$ for `matrixMulTopology dI dJ dK`. -/
def matrixMulOpenAssignment {dI dJ dK : ℕ} (i : Fin dI) (k : Fin dK) :
    (matrixMulTopology dI dJ dK).OpenAssignment
  | ⟨0, _⟩ => i
  | ⟨1, _⟩ => k

/-- Node tensor family $(\boldsymbol{A}, \boldsymbol{B})$ for `matrixMulTopology dI dJ dK`. -/
def matrixMulNodeTensors {dI dJ dK : ℕ}
    (A : Fin dI → Fin dJ → R) (B : Fin dJ → Fin dK → R) :
    (matrixMulTopology dI dJ dK).NodeTensors R
  | ⟨0, _⟩, ω, γ =>
    A (ω ⟨0, by simp [matrixMulTopology]⟩) (γ ⟨(), by simp [matrixMulTopology]⟩)
  | ⟨1, _⟩, ω, γ =>
    B (γ ⟨(), by simp [matrixMulTopology]⟩) (ω ⟨1, by simp [matrixMulTopology]⟩)

private def matrixMulClosedEquiv (dI dJ dK : ℕ) :
    (matrixMulTopology dI dJ dK).ClosedAssignment ≃ Fin dJ where
  toFun γ := γ ()
  invFun j _ := j
  left_inv γ := by ext e; cases e; rfl
  right_inv _ := rfl

/-- Full contraction of `matrixMulTopology dI dJ dK` equals `matrixMulContraction A B i k`. -/
theorem matrixMulTopology_contract {dI dJ dK : ℕ}
    (A : Fin dI → Fin dJ → R) (B : Fin dJ → Fin dK → R) (i : Fin dI) (k : Fin dK) :
    (matrixMulTopology dI dJ dK).contract
        (matrixMulNodeTensors A B) (matrixMulOpenAssignment i k) =
      matrixMulContraction A B i k := by
  rw [TensorNetworkTopology.contract_def, matrixMulContraction_def]
  refine Fintype.sum_equiv (matrixMulClosedEquiv dI dJ dK) _ _ fun γ ↦ ?_
  rw [Fin.prod_univ_two]
  simp only [matrixMulNodeTensors, matrixMulOpenAssignment,
    TensorNetworkTopology.restrictOpen_def, TensorNetworkTopology.restrictClosed_def]
  rfl

/-- Concrete hypergraph topology for three-node triangle contraction
$\boldsymbol{T}_{a,b,c} = \sum_{j,k,l} \boldsymbol{A}_{a,j,k}\boldsymbol{B}_{b,k,l}
\boldsymbol{C}_{c,l,j}$: nodes `0, 1, 2 : Fin 3` correspond to $\boldsymbol{A}, \boldsymbol{B},
\boldsymbol{C}$, open edges `0, 1, 2 : Fin 3` correspond to $a, b, c$ of dimensions
`dA, dB, dC`, and closed edges `0, 1, 2 : Fin 3` correspond to $j, k, l$ of dimensions
`dJ, dK, dL`. -/
@[expose] def triangleTopology (dA dB dC dJ dK dL : ℕ) :
    TensorNetworkTopology (Fin 3) (Fin 3) (Fin 3) where
  openDim | ⟨0, _⟩ => dA | ⟨1, _⟩ => dB | ⟨2, _⟩ => dC
  closedDim | ⟨0, _⟩ => dJ | ⟨1, _⟩ => dK | ⟨2, _⟩ => dL
  incOpen | ⟨0, _⟩ => {0} | ⟨1, _⟩ => {1} | ⟨2, _⟩ => {2}
  incClosed | ⟨0, _⟩ => {0, 1} | ⟨1, _⟩ => {1, 2} | ⟨2, _⟩ => {2, 0}

private theorem triangleTopology_incClosed (dA dB dC dJ dK dL : ℕ) (v : Fin 3) :
    (triangleTopology dA dB dC dJ dK dL).incClosed v =
      match v with | ⟨0, _⟩ => {0, 1} | ⟨1, _⟩ => {1, 2} | ⟨2, _⟩ => {2, 0} :=
  rfl

@[simp]
theorem triangleTopology_edgeMultiplicity (dA dB dC dJ dK dL : ℕ) (e : Fin 3) :
    (triangleTopology dA dB dC dJ dK dL).edgeMultiplicity e = 2 := by
  rw [TensorNetworkTopology.edgeMultiplicity_def]
  fin_cases e
  · have hset : (triangleTopology dA dB dC dJ dK dL).incidentNodes (0 : Fin 3) = {0, 2} := by
      ext v
      rw [TensorNetworkTopology.mem_incidentNodes, triangleTopology_incClosed]
      fin_cases v <;> decide
    change ((triangleTopology dA dB dC dJ dK dL).incidentNodes (0 : Fin 3)).card = 2
    rw [hset]; decide
  · have hset : (triangleTopology dA dB dC dJ dK dL).incidentNodes (1 : Fin 3) = {0, 1} := by
      ext v
      rw [TensorNetworkTopology.mem_incidentNodes, triangleTopology_incClosed]
      fin_cases v <;> decide
    change ((triangleTopology dA dB dC dJ dK dL).incidentNodes (1 : Fin 3)).card = 2
    rw [hset]; decide
  · have hset : (triangleTopology dA dB dC dJ dK dL).incidentNodes (2 : Fin 3) = {1, 2} := by
      ext v
      rw [TensorNetworkTopology.mem_incidentNodes, triangleTopology_incClosed]
      fin_cases v <;> decide
    change ((triangleTopology dA dB dC dJ dK dL).incidentNodes (2 : Fin 3)).card = 2
    rw [hset]; decide

/-- Every closed edge `e : Fin 3` in `triangleTopology` is a 2-node edge. -/
theorem triangleTopology_isTwoNodeEdge (dA dB dC dJ dK dL : ℕ) (e : Fin 3) :
    (triangleTopology dA dB dC dJ dK dL).IsTwoNodeEdge e := by
  rw [TensorNetworkTopology.isTwoNodeEdge_iff, triangleTopology_edgeMultiplicity]

/-- Open-edge index assignment $(a, b, c)$ for `triangleTopology dA dB dC dJ dK dL`. -/
def triangleOpenAssignment {dA dB dC dJ dK dL : ℕ}
    (a : Fin dA) (b : Fin dB) (c : Fin dC) :
    (triangleTopology dA dB dC dJ dK dL).OpenAssignment
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c

/-- Node tensor family $(\boldsymbol{A}, \boldsymbol{B}, \boldsymbol{C})$ for
`triangleTopology dA dB dC dJ dK dL`. -/
def triangleNodeTensors {dA dB dC dJ dK dL : ℕ}
    (A : Fin dA → Fin dJ → Fin dK → R) (B : Fin dB → Fin dK → Fin dL → R)
    (C : Fin dC → Fin dL → Fin dJ → R) :
    (triangleTopology dA dB dC dJ dK dL).NodeTensors R
  | ⟨0, _⟩, ω, γ =>
    A (ω ⟨0, by simp [triangleTopology]⟩) (γ ⟨0, by simp [triangleTopology]⟩)
      (γ ⟨1, by simp [triangleTopology]⟩)
  | ⟨1, _⟩, ω, γ =>
    B (ω ⟨1, by simp [triangleTopology]⟩) (γ ⟨1, by simp [triangleTopology]⟩)
      (γ ⟨2, by simp [triangleTopology]⟩)
  | ⟨2, _⟩, ω, γ =>
    C (ω ⟨2, by simp [triangleTopology]⟩) (γ ⟨2, by simp [triangleTopology]⟩)
      (γ ⟨0, by simp [triangleTopology]⟩)

private def triangleClosedEquiv (dA dB dC dJ dK dL : ℕ) :
    (triangleTopology dA dB dC dJ dK dL).ClosedAssignment ≃ Fin dJ × Fin dK × Fin dL where
  toFun γ := (γ 0, γ 1, γ 2)
  invFun p | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2.1 | ⟨2, _⟩ => p.2.2
  left_inv γ := by ext e; fin_cases e <;> rfl
  right_inv | (_, _, _) => rfl

/-- Full contraction of `triangleTopology dA dB dC dJ dK dL` equals
`triangleContraction A B C a b c`. -/
theorem triangleTopology_contract {dA dB dC dJ dK dL : ℕ}
    (A : Fin dA → Fin dJ → Fin dK → R) (B : Fin dB → Fin dK → Fin dL → R)
    (C : Fin dC → Fin dL → Fin dJ → R) (a : Fin dA) (b : Fin dB) (c : Fin dC) :
    (triangleTopology dA dB dC dJ dK dL).contract
        (triangleNodeTensors A B C) (triangleOpenAssignment a b c) =
      triangleContraction A B C a b c := by
  rw [TensorNetworkTopology.contract_def, triangleContraction_def]
  refine Fintype.sum_equiv (triangleClosedEquiv dA dB dC dJ dK dL) _ _ fun γ ↦ ?_
  rw [Fin.prod_univ_three]
  simp only [triangleNodeTensors, triangleOpenAssignment,
    TensorNetworkTopology.restrictOpen_apply, TensorNetworkTopology.restrictClosed_apply]
  rfl

/-- Concrete hypergraph topology for three-node hyperedge contraction
$\sum_j \boldsymbol{A}_{j,a}\boldsymbol{B}_{b,j}\boldsymbol{C}_{j,c}$: nodes `0, 1, 2 : Fin 3`
correspond to $\boldsymbol{A}, \boldsymbol{B}, \boldsymbol{C}$, open edges `0, 1, 2 : Fin 3`
correspond to $a, b, c$ of dimensions `dA, dB, dC`, and closed edge `() : Unit` is a 3-node
hyperedge $j$ of dimension `dJ`. -/
@[expose] def hyperedge3Topology (dA dB dC dJ : ℕ) :
    TensorNetworkTopology (Fin 3) (Fin 3) Unit where
  openDim | ⟨0, _⟩ => dA | ⟨1, _⟩ => dB | ⟨2, _⟩ => dC
  closedDim _ := dJ
  incOpen | ⟨0, _⟩ => {0} | ⟨1, _⟩ => {1} | ⟨2, _⟩ => {2}
  incClosed _ := {()}

private theorem hyperedge3Topology_incClosed (dA dB dC dJ : ℕ) (v : Fin 3) :
    (hyperedge3Topology dA dB dC dJ).incClosed v = {()} :=
  rfl

@[simp]
theorem hyperedge3Topology_edgeMultiplicity (dA dB dC dJ : ℕ) :
    (hyperedge3Topology dA dB dC dJ).edgeMultiplicity () = 3 := by
  rw [TensorNetworkTopology.edgeMultiplicity_def]
  have hset : (hyperedge3Topology dA dB dC dJ).incidentNodes () = Finset.univ := by
    ext v
    rw [TensorNetworkTopology.mem_incidentNodes, hyperedge3Topology_incClosed]
    simp
  rw [hset, Finset.card_univ, Fintype.card_fin]

/-- In `hyperedge3Topology dA dB dC dJ`, the shared closed edge `()` is a hyperedge. -/
theorem hyperedge3Topology_isHyperedge (dA dB dC dJ : ℕ) :
    (hyperedge3Topology dA dB dC dJ).IsHyperedge () := by
  rw [TensorNetworkTopology.isHyperedge_iff, hyperedge3Topology_edgeMultiplicity]
  decide

/-- Open-edge index assignment $(a, b, c)$ for `hyperedge3Topology dA dB dC dJ`. -/
def hyperedge3OpenAssignment {dA dB dC dJ : ℕ}
    (a : Fin dA) (b : Fin dB) (c : Fin dC) :
    (hyperedge3Topology dA dB dC dJ).OpenAssignment
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c

/-- Node tensor family $(\boldsymbol{A}, \boldsymbol{B}, \boldsymbol{C})$ for
`hyperedge3Topology dA dB dC dJ`. -/
def hyperedge3NodeTensors {dA dB dC dJ : ℕ}
    (A : Fin dJ → Fin dA → R) (B : Fin dB → Fin dJ → R) (C : Fin dJ → Fin dC → R) :
    (hyperedge3Topology dA dB dC dJ).NodeTensors R
  | ⟨0, _⟩, ω, γ =>
    A (γ ⟨(), by simp [hyperedge3Topology]⟩) (ω ⟨0, by simp [hyperedge3Topology]⟩)
  | ⟨1, _⟩, ω, γ =>
    B (ω ⟨1, by simp [hyperedge3Topology]⟩) (γ ⟨(), by simp [hyperedge3Topology]⟩)
  | ⟨2, _⟩, ω, γ =>
    C (γ ⟨(), by simp [hyperedge3Topology]⟩) (ω ⟨2, by simp [hyperedge3Topology]⟩)

private def hyperedge3ClosedEquiv (dA dB dC dJ : ℕ) :
    (hyperedge3Topology dA dB dC dJ).ClosedAssignment ≃ Fin dJ where
  toFun γ := γ ()
  invFun j _ := j
  left_inv γ := by ext e; cases e; rfl
  right_inv _ := rfl

/-- Full contraction of `hyperedge3Topology dA dB dC dJ` equals
`hyperedge3Contraction A B C a b c`. -/
theorem hyperedge3Topology_contract {dA dB dC dJ : ℕ}
    (A : Fin dJ → Fin dA → R) (B : Fin dB → Fin dJ → R) (C : Fin dJ → Fin dC → R)
    (a : Fin dA) (b : Fin dB) (c : Fin dC) :
    (hyperedge3Topology dA dB dC dJ).contract
        (hyperedge3NodeTensors A B C) (hyperedge3OpenAssignment a b c) =
      hyperedge3Contraction A B C a b c := by
  rw [TensorNetworkTopology.contract_def, hyperedge3Contraction_def]
  refine Fintype.sum_equiv (hyperedge3ClosedEquiv dA dB dC dJ) _ _ fun _ ↦ ?_
  rw [Fin.prod_univ_three]
  simp only [hyperedge3NodeTensors, hyperedge3OpenAssignment,
    TensorNetworkTopology.restrictOpen_def, TensorNetworkTopology.restrictClosed_def]
  rfl

end ContractionNetworks

/-! ### 2. Seven-node parallelized sample tensor network -/

section SampleNetwork

variable {I J K L M N If Ig R : Type*} [CommSemiring R]

/-- Full contraction $\boldsymbol{T}_{f,g} = \sum_{i,j,k,l,m,n} \boldsymbol{A}_i
\boldsymbol{B}_{i,j,k}\boldsymbol{C}_{j,l}\boldsymbol{D}_{k,l}\boldsymbol{E}_{k,m}
\boldsymbol{F}_{l,n,f}\boldsymbol{G}_{m,n,g}$ of the 7-node sample tensor network. -/
def sampleNetworkContraction [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [Fintype M] [Fintype N]
    (A : I → R) (B : I → J → K → R) (C : J → L → R) (D : K → L → R)
    (E : K → M → R) (F : L → N → If → R) (G : M → N → Ig → R)
    (f : If) (g : Ig) : R :=
  ∑ p : I × J × K × L × M × N,
    A p.1 * B p.1 p.2.1 p.2.2.1 * C p.2.1 p.2.2.2.1 * D p.2.2.1 p.2.2.2.1 *
      E p.2.2.1 p.2.2.2.2.1 * F p.2.2.2.1 p.2.2.2.2.2 f * G p.2.2.2.2.1 p.2.2.2.2.2 g

/-- Definitional expansion of `sampleNetworkContraction`. -/
theorem sampleNetworkContraction_def [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [Fintype M] [Fintype N]
    (A : I → R) (B : I → J → K → R) (C : J → L → R) (D : K → L → R)
    (E : K → M → R) (F : L → N → If → R) (G : M → N → Ig → R)
    (f : If) (g : Ig) :
    sampleNetworkContraction A B C D E F G f g =
      ∑ p : I × J × K × L × M × N,
        A p.1 * B p.1 p.2.1 p.2.2.1 * C p.2.1 p.2.2.2.1 * D p.2.2.1 p.2.2.2.1 *
          E p.2.2.1 p.2.2.2.2.1 * F p.2.2.2.1 p.2.2.2.2.2 f * G p.2.2.2.2.1 p.2.2.2.2.2 g := by
  rw [sampleNetworkContraction]

/-- Sliced partition $\boldsymbol{\sigma}_{\tilde{k}} = \sum_{i,j,l,m,n} \boldsymbol{A}_i
\boldsymbol{B}_{i,j,\tilde{k}}\boldsymbol{C}_{j,l}\boldsymbol{D}_{\tilde{k},l}
\boldsymbol{E}_{\tilde{k},m}\boldsymbol{F}_{l,n,f}\boldsymbol{G}_{m,n,g}$ obtained by fixing the
3-node slicing index $k = \tilde{k}$ in the 7-node sample tensor network. -/
def sampleNetworkSlice [Fintype I] [Fintype J] [Fintype L] [Fintype M] [Fintype N]
    (A : I → R) (B : I → J → K → R) (C : J → L → R) (D : K → L → R)
    (E : K → M → R) (F : L → N → If → R) (G : M → N → Ig → R)
    (k : K) (f : If) (g : Ig) : R :=
  ∑ p : I × J × L × M × N,
    A p.1 * B p.1 p.2.1 k * C p.2.1 p.2.2.1 * D k p.2.2.1 *
      E k p.2.2.2.1 * F p.2.2.1 p.2.2.2.2 f * G p.2.2.2.1 p.2.2.2.2 g

/-- Definitional expansion of `sampleNetworkSlice`. -/
theorem sampleNetworkSlice_def [Fintype I] [Fintype J] [Fintype L] [Fintype M] [Fintype N]
    (A : I → R) (B : I → J → K → R) (C : J → L → R) (D : K → L → R)
    (E : K → M → R) (F : L → N → If → R) (G : M → N → Ig → R)
    (k : K) (f : If) (g : Ig) :
    sampleNetworkSlice A B C D E F G k f g =
      ∑ p : I × J × L × M × N,
        A p.1 * B p.1 p.2.1 k * C p.2.1 p.2.2.1 * D k p.2.2.1 *
          E k p.2.2.2.1 * F p.2.2.1 p.2.2.2.2 f * G p.2.2.2.1 p.2.2.2.2 g := by
  rw [sampleNetworkSlice]

/-- Remainder tensor $\boldsymbol{T}_- = \boldsymbol{A}_i \boldsymbol{C}_{j,l}
\boldsymbol{F}_{l,n,f} \boldsymbol{G}_{m,n,g}$ combining all tensors in the 7-node sample network
not incident to the sliced index $k$. -/
def sampleNetworkRemainder
    (A : I → R) (C : J → L → R) (F : L → N → If → R) (G : M → N → Ig → R)
    (i : I) (j : J) (l : L) (m : M) (n : N) (f : If) (g : Ig) : R :=
  A i * C j l * F l n f * G m n g

/-- Definitional expansion of `sampleNetworkRemainder`. -/
theorem sampleNetworkRemainder_def
    (A : I → R) (C : J → L → R) (F : L → N → If → R) (G : M → N → Ig → R)
    (i : I) (j : J) (l : L) (m : M) (n : N) (f : If) (g : Ig) :
    sampleNetworkRemainder A C F G i j l m n f g = A i * C j l * F l n f * G m n g := by
  rw [sampleNetworkRemainder]

/-- Slicing decomposition for the 7-node sample network: the full contraction
$\boldsymbol{T}_{f,g}$ equals the sum $\sum_{\tilde{k}} \boldsymbol{\sigma}_{\tilde{k}}$ of its
sliced partitions over the slicing index $k$. -/
theorem sampleNetworkContraction_eq_sum_slices
    [Fintype I] [Fintype J] [Fintype K] [Fintype L] [Fintype M] [Fintype N]
    (A : I → R) (B : I → J → K → R) (C : J → L → R) (D : K → L → R)
    (E : K → M → R) (F : L → N → If → R) (G : M → N → Ig → R)
    (f : If) (g : Ig) :
    sampleNetworkContraction A B C D E F G f g =
      ∑ k : K, sampleNetworkSlice A B C D E F G k f g := by
  rw [sampleNetworkContraction_def, Fintype.sum_prod_type]
  trans ∑ i : I, ∑ j : J, ∑ k : K, ∑ q : L × M × N,
    A i * B i j k * C j q.1 * D k q.1 * E k q.2.1 * F q.1 q.2.2 f * G q.2.1 q.2.2 g
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fintype.sum_prod_type]
  · trans ∑ i : I, ∑ k : K, ∑ j : J, ∑ q : L × M × N,
      A i * B i j k * C j q.1 * D k q.1 * E k q.2.1 * F q.1 q.2.2 f * G q.2.1 q.2.2 g
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [sampleNetworkSlice_def, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fintype.sum_prod_type]

/-- Factored representation $\boldsymbol{\sigma}_{\tilde{k}} = \sum_- (\boldsymbol{B}_{\tilde{k},-}
\boldsymbol{D}_{\tilde{k},-}\boldsymbol{E}_{\tilde{k},-})\boldsymbol{T}_-$ of each sliced partition
of the 7-node sample network into the product of the three tensors incident to $k$ and the
remainder tensor $\boldsymbol{T}_-$. -/
theorem sampleNetworkSlice_eq_factored
    [Fintype I] [Fintype J] [Fintype L] [Fintype M] [Fintype N]
    (A : I → R) (B : I → J → K → R) (C : J → L → R) (D : K → L → R)
    (E : K → M → R) (F : L → N → If → R) (G : M → N → Ig → R)
    (k : K) (f : If) (g : Ig) :
    sampleNetworkSlice A B C D E F G k f g =
      ∑ p : I × J × L × M × N,
        (B p.1 p.2.1 k * D k p.2.2.1 * E k p.2.2.2.1) *
          sampleNetworkRemainder A C F G p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 f g := by
  rw [sampleNetworkSlice_def]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [sampleNetworkRemainder_def]
  ring

/-- Concrete hypergraph topology for the 7-node sample tensor network:
nodes `0..6 : Fin 7` correspond to $\boldsymbol{A}, \boldsymbol{B}, \boldsymbol{C},
\boldsymbol{D}, \boldsymbol{E}, \boldsymbol{F}, \boldsymbol{G}$, open edges `0, 1 : Fin 2`
correspond to $f, g$ of dimensions `dIf, dIg`, and closed edges `0..5 : Fin 6` correspond to
$i, j, k, l, m, n$ of dimensions `dI, dJ, dK, dL, dM, dN`. -/
@[expose] def sampleTopology (dI dJ dK dL dM dN dIf dIg : ℕ) :
    TensorNetworkTopology (Fin 7) (Fin 2) (Fin 6) where
  openDim | ⟨0, _⟩ => dIf | ⟨1, _⟩ => dIg
  closedDim
    | ⟨0, _⟩ => dI | ⟨1, _⟩ => dJ | ⟨2, _⟩ => dK
    | ⟨3, _⟩ => dL | ⟨4, _⟩ => dM | ⟨5, _⟩ => dN
  incOpen
    | ⟨0, _⟩ => ∅ | ⟨1, _⟩ => ∅ | ⟨2, _⟩ => ∅ | ⟨3, _⟩ => ∅
    | ⟨4, _⟩ => ∅ | ⟨5, _⟩ => {0} | ⟨6, _⟩ => {1}
  incClosed
    | ⟨0, _⟩ => {0} | ⟨1, _⟩ => {0, 1, 2} | ⟨2, _⟩ => {1, 3}
    | ⟨3, _⟩ => {2, 3} | ⟨4, _⟩ => {2, 4} | ⟨5, _⟩ => {3, 5} | ⟨6, _⟩ => {4, 5}

private theorem sampleTopology_incClosed (dI dJ dK dL dM dN dIf dIg : ℕ) (v : Fin 7) :
    (sampleTopology dI dJ dK dL dM dN dIf dIg).incClosed v =
      match v with
      | ⟨0, _⟩ => {0} | ⟨1, _⟩ => {0, 1, 2} | ⟨2, _⟩ => {1, 3}
      | ⟨3, _⟩ => {2, 3} | ⟨4, _⟩ => {2, 4} | ⟨5, _⟩ => {3, 5} | ⟨6, _⟩ => {4, 5} :=
  rfl

/-- In `sampleTopology`, the closed edge $k$ (index `2 : Fin 6`) connects the three nodes
$\boldsymbol{B}, \boldsymbol{D}, \boldsymbol{E}$ and therefore has multiplicity `3`. -/
@[simp]
theorem sampleTopology_edgeMultiplicity_k (dI dJ dK dL dM dN dIf dIg : ℕ) :
    (sampleTopology dI dJ dK dL dM dN dIf dIg).edgeMultiplicity 2 = 3 := by
  have hset : (sampleTopology dI dJ dK dL dM dN dIf dIg).incidentNodes 2 = {1, 3, 4} := by
    ext v
    rw [TensorNetworkTopology.mem_incidentNodes, sampleTopology_incClosed]
    fin_cases v <;> decide
  rw [TensorNetworkTopology.edgeMultiplicity_def, hset]
  decide

/-- In `sampleTopology`, the closed edge $k$ (index `2 : Fin 6`) is a hyperedge. -/
theorem sampleTopology_isHyperedge_k (dI dJ dK dL dM dN dIf dIg : ℕ) :
    (sampleTopology dI dJ dK dL dM dN dIf dIg).IsHyperedge 2 := by
  rw [TensorNetworkTopology.isHyperedge_iff, sampleTopology_edgeMultiplicity_k]
  decide

/-- Open-edge index assignment $(f, g)$ for `sampleTopology`. -/
def sampleOpenAssignment {dI dJ dK dL dM dN dIf dIg : ℕ}
    (f : Fin dIf) (g : Fin dIg) :
    (sampleTopology dI dJ dK dL dM dN dIf dIg).OpenAssignment
  | ⟨0, _⟩ => f
  | ⟨1, _⟩ => g

/-- Node tensor family $(\boldsymbol{A}, \boldsymbol{B}, \boldsymbol{C}, \boldsymbol{D},
\boldsymbol{E}, \boldsymbol{F}, \boldsymbol{G})$ for `sampleTopology`. -/
def sampleNodeTensors {dI dJ dK dL dM dN dIf dIg : ℕ}
    (A : Fin dI → R) (B : Fin dI → Fin dJ → Fin dK → R) (C : Fin dJ → Fin dL → R)
    (D : Fin dK → Fin dL → R) (E : Fin dK → Fin dM → R)
    (F : Fin dL → Fin dN → Fin dIf → R) (G : Fin dM → Fin dN → Fin dIg → R) :
    (sampleTopology dI dJ dK dL dM dN dIf dIg).NodeTensors R
  | ⟨0, _⟩, _, γ => A (γ ⟨0, by simp [sampleTopology]⟩)
  | ⟨1, _⟩, _, γ =>
    B (γ ⟨0, by simp [sampleTopology]⟩) (γ ⟨1, by simp [sampleTopology]⟩)
      (γ ⟨2, by simp [sampleTopology]⟩)
  | ⟨2, _⟩, _, γ => C (γ ⟨1, by simp [sampleTopology]⟩) (γ ⟨3, by simp [sampleTopology]⟩)
  | ⟨3, _⟩, _, γ => D (γ ⟨2, by simp [sampleTopology]⟩) (γ ⟨3, by simp [sampleTopology]⟩)
  | ⟨4, _⟩, _, γ => E (γ ⟨2, by simp [sampleTopology]⟩) (γ ⟨4, by simp [sampleTopology]⟩)
  | ⟨5, _⟩, ω, γ =>
    F (γ ⟨3, by simp [sampleTopology]⟩) (γ ⟨5, by simp [sampleTopology]⟩)
      (ω ⟨0, by simp [sampleTopology]⟩)
  | ⟨6, _⟩, ω, γ =>
    G (γ ⟨4, by simp [sampleTopology]⟩) (γ ⟨5, by simp [sampleTopology]⟩)
      (ω ⟨1, by simp [sampleTopology]⟩)

private def sampleClosedEquiv (dI dJ dK dL dM dN dIf dIg : ℕ) :
    (sampleTopology dI dJ dK dL dM dN dIf dIg).ClosedAssignment ≃
      Fin dI × Fin dJ × Fin dK × Fin dL × Fin dM × Fin dN where
  toFun γ := (γ 0, γ 1, γ 2, γ 3, γ 4, γ 5)
  invFun p
    | ⟨0, _⟩ => p.1
    | ⟨1, _⟩ => p.2.1
    | ⟨2, _⟩ => p.2.2.1
    | ⟨3, _⟩ => p.2.2.2.1
    | ⟨4, _⟩ => p.2.2.2.2.1
    | ⟨5, _⟩ => p.2.2.2.2.2
  left_inv γ := by ext e; fin_cases e <;> rfl
  right_inv | (_, _, _, _, _, _) => rfl

/-- Full contraction of `sampleTopology` equals `sampleNetworkContraction`. -/
theorem sampleTopology_contract {dI dJ dK dL dM dN dIf dIg : ℕ}
    (A : Fin dI → R) (B : Fin dI → Fin dJ → Fin dK → R) (C : Fin dJ → Fin dL → R)
    (D : Fin dK → Fin dL → R) (E : Fin dK → Fin dM → R)
    (F : Fin dL → Fin dN → Fin dIf → R) (G : Fin dM → Fin dN → Fin dIg → R)
    (f : Fin dIf) (g : Fin dIg) :
    (sampleTopology dI dJ dK dL dM dN dIf dIg).contract
        (sampleNodeTensors A B C D E F G) (sampleOpenAssignment f g) =
      sampleNetworkContraction A B C D E F G f g := by
  rw [TensorNetworkTopology.contract_def, sampleNetworkContraction_def]
  refine Fintype.sum_equiv (sampleClosedEquiv dI dJ dK dL dM dN dIf dIg) _ _ fun γ ↦ ?_
  rw [Fin.prod_univ_seven]
  simp only [sampleNodeTensors, sampleOpenAssignment,
    TensorNetworkTopology.restrictOpen_apply, TensorNetworkTopology.restrictClosed_apply]
  rfl

/-- Slicing `sampleTopology` along the 3-node hyperedge $k$ (`2 : Fin 6`) via
`toFactoredSlicedNetwork` yields `finalContraction = sampleNetworkContraction`. -/
theorem sampleTopology_toFactored_finalContraction {dI dJ dK dL dM dN dIf dIg : ℕ}
    (A : Fin dI → R) (B : Fin dI → Fin dJ → Fin dK → R) (C : Fin dJ → Fin dL → R)
    (D : Fin dK → Fin dL → R) (E : Fin dK → Fin dM → R)
    (F : Fin dL → Fin dN → Fin dIf → R) (G : Fin dM → Fin dN → Fin dIg → R)
    (f : Fin dIf) (g : Fin dIg) :
    ((sampleTopology dI dJ dK dL dM dN dIf dIg).toFactoredSlicedNetwork
      (sampleNodeTensors A B C D E F G) (sampleOpenAssignment f g)
      (fun _ : Fin 1 ↦ (2 : Fin 6))
      (fun _ _ _ ↦ Subsingleton.elim _ _)
      (fun i j hij ↦ absurd (Subsingleton.elim i j) hij)).finalContraction =
      sampleNetworkContraction A B C D E F G f g :=
  ((sampleTopology dI dJ dK dL dM dN dIf dIg).contract_eq_toFactoredSlicedNetwork
    (sampleNodeTensors A B C D E F G) (sampleOpenAssignment f g) _ _ _).symm.trans
    (sampleTopology_contract A B C D E F G f g)

end SampleNetwork

/-- Concrete instantiation of `FactoredSlicedNetwork` for the 7-node sample network
sliced at the single 3-node edge $k$ ($n = 1$, $m_1 = 3$, $L_1 = d_k$). -/
def sampleFactoredSlicedNetwork {I J L M N If Ig R : Type*} [CommSemiring R] (dk : ℕ)
    (A : I → R) (B : I → J → Fin dk → R) (C : J → L → R) (D : Fin dk → L → R)
    (E : Fin dk → M → R) (F : L → N → If → R) (G : M → N → Ig → R)
    (f : If) (g : Ig) :
    FactoredSlicedNetwork 1 (fun _ ↦ 3) (fun _ ↦ dk) (I × J × L × M × N) R where
  slicedTensor _ u s p :=
    match u with
    | ⟨0, _⟩ => B p.1 p.2.1 s
    | ⟨1, _⟩ => D s p.2.2.1
    | ⟨2, _⟩ => E s p.2.2.2.1
  remainderTensor p :=
    sampleNetworkRemainder A C F G p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 f g

/-- The slice contraction of `sampleFactoredSlicedNetwork` at slice `s` coincides with
`sampleNetworkSlice` at `k = s 0`. -/
theorem sampleFactoredSlicedNetwork_sliceContraction
    {I J L M N If Ig R : Type*} [Fintype I] [Fintype J] [Fintype L] [Fintype M] [Fintype N]
    [CommSemiring R] (dk : ℕ)
    (A : I → R) (B : I → J → Fin dk → R) (C : J → L → R) (D : Fin dk → L → R)
    (E : Fin dk → M → R) (F : L → N → If → R) (G : M → N → Ig → R)
    (f : If) (g : Ig) (s : SliceIndex (fun _ : Fin 1 ↦ dk)) :
    (sampleFactoredSlicedNetwork dk A B C D E F G f g).sliceContraction s =
      sampleNetworkSlice A B C D E F G (s 0) f g := by
  rw [sampleNetworkSlice_eq_factored, FactoredSlicedNetwork.sliceContraction_def]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Fin.prod_univ_one, Fin.prod_univ_three]
  rfl

end

end Papers.arxiv_2405_13946
