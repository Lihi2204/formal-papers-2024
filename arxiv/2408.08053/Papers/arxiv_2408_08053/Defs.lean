module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Stephan Mertens, "Domination Polynomials of the Grid, the Cylinder, the Torus, and the King Graph",
arXiv:2408.08053 (v1), https://arxiv.org/abs/2408.08053. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.GrundyDomination.Basic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Matrix.Basic

/-!
# Foundations for Domination Polynomials of Grid, Cylinder, Torus, and King Graphs

Canonical graph families, vertex domination states, almost dominating sets, row and cyclic
signatures, signature compatibility, and transfer matrices for domination polynomials on
$m \times n$ grids, cylinders, tori, and king graphs.

## Main declarations

- **Canonical graph families**: `gridGraph`, `cylinderGraph`, `torusGraph`, `kingGraph`,
  coordinate adjacency characterizations, subgraph monotonicity (`gridGraph_le_cylinderGraph`,
  `cylinderGraph_le_torusGraph`, `gridGraph_le_kingGraph`), and transpose isomorphisms
  (`gridGraphSwapIso`, `torusGraphSwapIso`, `kingGraphSwapIso`).
- **Vertex states**: `VertexState`, `card_vertexState`, `vertexStateOf`,
  `isDominatingSet_iff_forall_vertexStateOf_ne_uncovered`,
  `not_vertexStateOf_uncovered_occupied_of_adj`.
- **Almost dominating sets**: `IsAlmostDominating`, `IsDominatingSet.isAlmostDominating`,
  `isAlmostDominating_one`, `isDominatingSet_iff_isAlmostDominating_and_lastRow`,
  `almostDominatingFinsets`.
- **Row and cyclic signatures**: `ValidPair`, `IsGridSignature`, `IsCyclicSignature`,
  `isCyclicSignature_iff_of_one_le`, `GridSignature`, `CyclicSignature`, `occCount`, `uncCount`,
  `allCovered`, `gridAllCovered`, `cyclicAllCovered`, `lastRowSignature`, `almostDomFinsetsWithSig`,
  `almostDomPoly`.
- **Almost-dominating decomposition**: `dominationPolynomial_gridGraph_eq_sum_almostDomPoly`,
  `dominationPolynomial_cylinderGraph_eq_sum_almostDomPoly`.
- **Compatibility and transfer matrices**: `IsCompatible`, `isCompatible_pathGraph_iff`,
  `isCompatible_cycleGraph_iff`, `isCompatible_allCovered_iff`, `gridCompatible`,
  `cyclicCompatible`, `gridTransferMatrix`, `cylTransferMatrix`.

## Source correspondence

Corresponds to `grid_dominance.tex` (`arXiv:2408.08053v1`),
Section `\label{sec:transfermatrix}`:
- Canonical graph families (Section 1, lines 170–181): `gridGraph`, `cylinderGraph`, `torusGraph`,
  `kingGraph`.
- Vertex states (Section 2, lines 256–260): `VertexState`, `vertexStateOf`.
- Almost dominating sets (`\label{def:almost_dominating}`): `IsAlmostDominating`.
- Row and cyclic signatures (`\label{def:signature}`): `ValidPair`, `IsGridSignature`,
  `IsCyclicSignature`, `isCyclicSignature_iff_of_one_le`, `GridSignature`, `CyclicSignature`.
- Almost-dominating decomposition (`\label{lem:P_sigma}`, `\label{eq:almost-full}`):
  `dominationPolynomial_gridGraph_eq_sum_almostDomPoly`,
  `dominationPolynomial_cylinderGraph_eq_sum_almostDomPoly`.
- Compatibility (`\label{def:compatible}`, `\label{eq:def-compatible}`):
  `IsCompatible`, `gridCompatible`, `cyclicCompatible`.
- Transfer matrices (`\label{def:transfer-matrix}`, `\label{eq:transfer-matrix}`):
  `gridTransferMatrix`, `cylTransferMatrix`.
-/

@[expose] public section

namespace Papers.arxiv_2408_08053

open SimpleGraph
open scoped SimpleGraph

/-! ### 1. Canonical Graph Families -/

section GraphFamilies

/-- The $m \times n$ grid graph $G_{m \times n} = P_m \square P_n$ on `Fin m × Fin n`. -/
def gridGraph (m n : ℕ) : SimpleGraph (Fin m × Fin n) :=
  pathGraph m □ pathGraph n

/-- The $m \times n$ cylinder graph $G_{\overline{m} \times n} = C_m \square P_n$ on
`Fin m × Fin n`. -/
def cylinderGraph (m n : ℕ) : SimpleGraph (Fin m × Fin n) :=
  cycleGraph m □ pathGraph n

/-- The $m \times n$ torus graph $G_{\overline{m} \times \overline{n}} = C_m \square C_n$ on
`Fin m × Fin n`. -/
def torusGraph (m n : ℕ) : SimpleGraph (Fin m × Fin n) :=
  cycleGraph m □ cycleGraph n

/-- The $m \times n$ king graph $K_{m \times n} = P_m \boxtimes P_n$ on `Fin m × Fin n`. -/
def kingGraph (m n : ℕ) : SimpleGraph (Fin m × Fin n) :=
  pathGraph m ⊠ pathGraph n

lemma gridGraph_def (m n : ℕ) : gridGraph m n = pathGraph m □ pathGraph n := rfl

lemma cylinderGraph_def (m n : ℕ) : cylinderGraph m n = cycleGraph m □ pathGraph n := rfl

lemma torusGraph_def (m n : ℕ) : torusGraph m n = cycleGraph m □ cycleGraph n := rfl

lemma kingGraph_def (m n : ℕ) : kingGraph m n = pathGraph m ⊠ pathGraph n := rfl

@[simp, grind =]
lemma gridGraph_adj {m n : ℕ} {x y : Fin m × Fin n} :
    (gridGraph m n).Adj x y ↔
      ((pathGraph m).Adj x.1 y.1 ∧ x.2 = y.2) ∨ ((pathGraph n).Adj x.2 y.2 ∧ x.1 = y.1) :=
  Iff.rfl

@[simp, grind =]
lemma cylinderGraph_adj {m n : ℕ} {x y : Fin m × Fin n} :
    (cylinderGraph m n).Adj x y ↔
      ((cycleGraph m).Adj x.1 y.1 ∧ x.2 = y.2) ∨ ((pathGraph n).Adj x.2 y.2 ∧ x.1 = y.1) :=
  Iff.rfl

@[simp, grind =]
lemma torusGraph_adj {m n : ℕ} {x y : Fin m × Fin n} :
    (torusGraph m n).Adj x y ↔
      ((cycleGraph m).Adj x.1 y.1 ∧ x.2 = y.2) ∨ ((cycleGraph n).Adj x.2 y.2 ∧ x.1 = y.1) :=
  Iff.rfl

@[simp, grind =]
lemma kingGraph_adj {m n : ℕ} {x y : Fin m × Fin n} :
    (kingGraph m n).Adj x y ↔
      x ≠ y ∧ (x.1 = y.1 ∨ (pathGraph m).Adj x.1 y.1) ∧
        (x.2 = y.2 ∨ (pathGraph n).Adj x.2 y.2) :=
  Iff.rfl

/-- Decidability of adjacency in `gridGraph m n`. -/
instance instDecidableRelGridGraphAdj (m n : ℕ) : DecidableRel (gridGraph m n).Adj :=
  fun _ _ ↦ decidable_of_iff' _ gridGraph_adj

/-- Decidability of adjacency in `cylinderGraph m n`. -/
instance instDecidableRelCylinderGraphAdj (m n : ℕ) : DecidableRel (cylinderGraph m n).Adj :=
  fun _ _ ↦ decidable_of_iff' _ cylinderGraph_adj

/-- Decidability of adjacency in `torusGraph m n`. -/
instance instDecidableRelTorusGraphAdj (m n : ℕ) : DecidableRel (torusGraph m n).Adj :=
  fun _ _ ↦ decidable_of_iff' _ torusGraph_adj

/-- Decidability of adjacency in `kingGraph m n`. -/
instance instDecidableRelKingGraphAdj (m n : ℕ) : DecidableRel (kingGraph m n).Adj :=
  fun _ _ ↦ decidable_of_iff' _ kingGraph_adj

/-- Coordinate adjacency characterization of the grid graph $P_m \square P_n$. -/
lemma gridGraph_adj_coords {m n : ℕ} {i₁ i₂ : Fin m} {j₁ j₂ : Fin n} :
    (gridGraph m n).Adj (i₁, j₁) (i₂, j₂) ↔
      ((i₁.1 + 1 = i₂.1 ∨ i₂.1 + 1 = i₁.1) ∧ j₁ = j₂) ∨
        ((j₁.1 + 1 = j₂.1 ∨ j₂.1 + 1 = j₁.1) ∧ i₁ = i₂) := by
  simp only [gridGraph_adj, pathGraph_adj]

/-- Coordinate adjacency characterization of the cylinder graph $C_m \square P_n$. -/
lemma cylinderGraph_adj_coords {m n : ℕ} {i₁ i₂ : Fin m} {j₁ j₂ : Fin n} :
    (cylinderGraph m n).Adj (i₁, j₁) (i₂, j₂) ↔
      (((i₁ - i₂).1 = 1 ∨ (i₂ - i₁).1 = 1) ∧ j₁ = j₂) ∨
        ((j₁.1 + 1 = j₂.1 ∨ j₂.1 + 1 = j₁.1) ∧ i₁ = i₂) := by
  simp only [cylinderGraph_adj, cycleGraph_adj', pathGraph_adj]

/-- Coordinate adjacency characterization of the torus graph $C_m \square C_n$. -/
lemma torusGraph_adj_coords {m n : ℕ} {i₁ i₂ : Fin m} {j₁ j₂ : Fin n} :
    (torusGraph m n).Adj (i₁, j₁) (i₂, j₂) ↔
      (((i₁ - i₂).1 = 1 ∨ (i₂ - i₁).1 = 1) ∧ j₁ = j₂) ∨
        (((j₁ - j₂).1 = 1 ∨ (j₂ - j₁).1 = 1) ∧ i₁ = i₂) := by
  simp only [torusGraph_adj, cycleGraph_adj']

/-- Coordinate adjacency characterization of the king graph $P_m \boxtimes P_n$. -/
lemma kingGraph_adj_coords {m n : ℕ} {i₁ i₂ : Fin m} {j₁ j₂ : Fin n} :
    (kingGraph m n).Adj (i₁, j₁) (i₂, j₂) ↔
      (i₁, j₁) ≠ (i₂, j₂) ∧
        (i₁ = i₂ ∨ i₁.1 + 1 = i₂.1 ∨ i₂.1 + 1 = i₁.1) ∧
        (j₁ = j₂ ∨ j₁.1 + 1 = j₂.1 ∨ j₂.1 + 1 = j₁.1) := by
  simp only [kingGraph_adj, pathGraph_adj]

/-- Horizontal adjacency inside a single row of `gridGraph m n`. -/
lemma gridGraph_adj_same_row {m n : ℕ} {i₁ i₂ : Fin m} {j : Fin n} :
    (gridGraph m n).Adj (i₁, j) (i₂, j) ↔ (pathGraph m).Adj i₁ i₂ := by
  rw [gridGraph_def]; exact boxProd_adj_left

/-- Vertical adjacency inside a single column of `gridGraph m n`. -/
lemma gridGraph_adj_same_col {m n : ℕ} {i : Fin m} {j₁ j₂ : Fin n} :
    (gridGraph m n).Adj (i, j₁) (i, j₂) ↔ (pathGraph n).Adj j₁ j₂ := by
  rw [gridGraph_def]; exact boxProd_adj_right

/-- Horizontal adjacency inside a single row of `cylinderGraph m n`. -/
lemma cylinderGraph_adj_same_row {m n : ℕ} {i₁ i₂ : Fin m} {j : Fin n} :
    (cylinderGraph m n).Adj (i₁, j) (i₂, j) ↔ (cycleGraph m).Adj i₁ i₂ := by
  rw [cylinderGraph_def]; exact boxProd_adj_left

/-- Vertical adjacency inside a single column of `cylinderGraph m n`. -/
lemma cylinderGraph_adj_same_col {m n : ℕ} {i : Fin m} {j₁ j₂ : Fin n} :
    (cylinderGraph m n).Adj (i, j₁) (i, j₂) ↔ (pathGraph n).Adj j₁ j₂ := by
  rw [cylinderGraph_def]; exact boxProd_adj_right

/-- Horizontal adjacency inside a single row of `torusGraph m n`. -/
lemma torusGraph_adj_same_row {m n : ℕ} {i₁ i₂ : Fin m} {j : Fin n} :
    (torusGraph m n).Adj (i₁, j) (i₂, j) ↔ (cycleGraph m).Adj i₁ i₂ := by
  rw [torusGraph_def]; exact boxProd_adj_left

/-- Vertical adjacency inside a single column of `torusGraph m n`. -/
lemma torusGraph_adj_same_col {m n : ℕ} {i : Fin m} {j₁ j₂ : Fin n} :
    (torusGraph m n).Adj (i, j₁) (i, j₂) ↔ (cycleGraph n).Adj j₁ j₂ := by
  rw [torusGraph_def]; exact boxProd_adj_right

/-- The grid graph is a spanning subgraph of the cylinder graph. -/
theorem gridGraph_le_cylinderGraph (m n : ℕ) : gridGraph m n ≤ cylinderGraph m n := by
  intro x y h
  rw [gridGraph_adj] at h
  rw [cylinderGraph_adj]
  exact h.imp (fun ⟨h1, h2⟩ ↦ ⟨SimpleGraph.pathGraph_le_cycleGraph h1, h2⟩) id

/-- The cylinder graph is a spanning subgraph of the torus graph. -/
theorem cylinderGraph_le_torusGraph (m n : ℕ) : cylinderGraph m n ≤ torusGraph m n := by
  intro x y h
  rw [cylinderGraph_adj] at h
  rw [torusGraph_adj]
  exact h.imp id (fun ⟨h1, h2⟩ ↦ ⟨SimpleGraph.pathGraph_le_cycleGraph h1, h2⟩)

/-- The grid graph is a spanning subgraph of the king graph. -/
theorem gridGraph_le_kingGraph (m n : ℕ) : gridGraph m n ≤ kingGraph m n := by
  rw [gridGraph_def, kingGraph_def, strongProd_eq_boxProd_sup_tensorProd]
  exact le_sup_left

/-- Transpose isomorphism `gridGraph m n ≃g gridGraph n m`. -/
@[simps!]
def gridGraphSwapIso (m n : ℕ) : gridGraph m n ≃g gridGraph n m :=
  boxProdComm (pathGraph m) (pathGraph n)

/-- Transpose isomorphism `torusGraph m n ≃g torusGraph n m`. -/
@[simps!]
def torusGraphSwapIso (m n : ℕ) : torusGraph m n ≃g torusGraph n m :=
  boxProdComm (cycleGraph m) (cycleGraph n)

/-- Transpose isomorphism `kingGraph m n ≃g kingGraph n m`. -/
@[simps!]
def kingGraphSwapIso (m n : ℕ) : kingGraph m n ≃g kingGraph n m :=
  Iso.strongProdComm (G := pathGraph m) (H := pathGraph n)

end GraphFamilies

/-! ### 2. Vertex States -/

section VertexStates

/-- The domination state of a vertex relative to a subset `S`: `uncovered` (not in `S` and no
neighbor in `S`), `covered` (not in `S` and adjacent to a vertex in `S`), or `occupied` (in `S`). -/
inductive VertexState : Type
  | uncovered
  | covered
  | occupied
  deriving DecidableEq, Repr

/-- Explicit `Fintype` instance on the three-element type `VertexState`. -/
instance instFintypeVertexState : Fintype VertexState where
  elems := {.uncovered, .covered, .occupied}
  complete s := by cases s <;> simp

/-- `VertexState` has exactly `3` elements. -/
@[simp]
theorem card_vertexState : Fintype.card VertexState = 3 := rfl

/-- The domination state of vertex `v` in graph `G` relative to a vertex set `S`. -/
noncomputable def vertexStateOf {V : Type*} (G : SimpleGraph V) (S : Set V) (v : V) :
    VertexState := by
  classical
  exact if v ∈ S then .occupied
    else if ∃ w ∈ S, G.Adj v w then .covered
    else .uncovered

lemma vertexStateOf_def {V : Type*} (G : SimpleGraph V) (S : Set V) (v : V) :
    vertexStateOf G S v = by
      classical
      exact if v ∈ S then .occupied
        else if ∃ w ∈ S, G.Adj v w then .covered
        else .uncovered := rfl

@[simp, grind =]
lemma vertexStateOf_eq_occupied_iff {V : Type*} (G : SimpleGraph V) (S : Set V) (v : V) :
    vertexStateOf G S v = .occupied ↔ v ∈ S := by
  classical
  rw [vertexStateOf_def]
  split_ifs <;> simp_all

@[simp, grind =]
lemma vertexStateOf_eq_covered_iff {V : Type*} (G : SimpleGraph V) (S : Set V) (v : V) :
    vertexStateOf G S v = .covered ↔ v ∉ S ∧ ∃ w ∈ S, G.Adj v w := by
  classical
  rw [vertexStateOf_def]
  split_ifs <;> simp_all

@[simp, grind =]
lemma vertexStateOf_eq_uncovered_iff {V : Type*} (G : SimpleGraph V) (S : Set V) (v : V) :
    vertexStateOf G S v = .uncovered ↔ v ∉ S ∧ ∀ w ∈ S, ¬ G.Adj v w := by
  classical
  rw [vertexStateOf_def]
  split_ifs with h1 h2
  · simp [h1]
  · obtain ⟨w, hw, hadj⟩ := h2
    exact ⟨fun h ↦ (by cases h), fun ⟨_, hall⟩ ↦ absurd hadj (hall w hw)⟩
  · push Not at h2
    exact ⟨fun _ ↦ ⟨h1, h2⟩, fun _ ↦ rfl⟩

/-- A subset `S` is a dominating set of `G` iff no vertex is uncovered. -/
theorem isDominatingSet_iff_forall_vertexStateOf_ne_uncovered {V : Type*} (G : SimpleGraph V)
    (S : Set V) : G.IsDominatingSet S ↔ ∀ v, vertexStateOf G S v ≠ .uncovered := by
  rw [isDominatingSet_iff]
  refine forall_congr' fun v ↦ ?_
  rw [ne_eq, vertexStateOf_eq_uncovered_iff]
  push Not
  rfl

/-- Adjacent vertices cannot be simultaneously `uncovered` and `occupied`. -/
theorem not_vertexStateOf_uncovered_occupied_of_adj {V : Type*} {G : SimpleGraph V} {S : Set V}
    {u v : V} (hadj : G.Adj u v) :
    ¬ (vertexStateOf G S u = .uncovered ∧ vertexStateOf G S v = .occupied) := by
  rintro ⟨hu, hv⟩
  rw [vertexStateOf_eq_uncovered_iff] at hu
  rw [vertexStateOf_eq_occupied_iff] at hv
  exact hu.2 v hv hadj

end VertexStates

/-! ### 3. Almost Dominating Sets -/

section AlmostDominating

/-- A subset `S` of `Fin m × Fin n` is **almost dominating** in `G` if every vertex in the first
`n - 1` rows (i.e., with row index `j` satisfying `j + 1 < n`) is occupied or covered. -/
def IsAlmostDominating {m n : ℕ} (G : SimpleGraph (Fin m × Fin n))
    (S : Set (Fin m × Fin n)) : Prop :=
  ∀ (i : Fin m) (j : Fin n), (j : ℕ) + 1 < n → vertexStateOf G S (i, j) ≠ .uncovered

lemma isAlmostDominating_def {m n : ℕ} (G : SimpleGraph (Fin m × Fin n))
    (S : Set (Fin m × Fin n)) :
    IsAlmostDominating G S =
      ∀ (i : Fin m) (j : Fin n), (j : ℕ) + 1 < n → vertexStateOf G S (i, j) ≠ .uncovered := rfl

@[simp, grind =]
lemma isAlmostDominating_iff {m n : ℕ} (G : SimpleGraph (Fin m × Fin n))
    (S : Set (Fin m × Fin n)) :
    IsAlmostDominating G S ↔
      ∀ (i : Fin m) (j : Fin n), (j : ℕ) + 1 < n → vertexStateOf G S (i, j) ≠ .uncovered := Iff.rfl

/-- Every dominating set is almost dominating. -/
theorem IsDominatingSet.isAlmostDominating {m n : ℕ} {G : SimpleGraph (Fin m × Fin n)}
    {S : Set (Fin m × Fin n)} (hS : G.IsDominatingSet S) : IsAlmostDominating G S := by
  rw [isDominatingSet_iff_forall_vertexStateOf_ne_uncovered] at hS
  intro i j _
  exact hS (i, j)

/-- On a single-row graph (`n = 1`), every vertex subset is almost dominating. -/
theorem isAlmostDominating_one {m : ℕ} (G : SimpleGraph (Fin m × Fin 1))
    (S : Set (Fin m × Fin 1)) : IsAlmostDominating G S :=
  fun _ j hj ↦ absurd hj (by omega)

/-- A subset of `Fin m × Fin (n + 1)` is dominating iff it is almost dominating and leaves no
vertex in the last row uncovered. -/
theorem isDominatingSet_iff_isAlmostDominating_and_lastRow {m n : ℕ}
    (G : SimpleGraph (Fin m × Fin (n + 1))) (S : Set (Fin m × Fin (n + 1))) :
    G.IsDominatingSet S ↔
      IsAlmostDominating G S ∧ ∀ i : Fin m, vertexStateOf G S (i, Fin.last n) ≠ .uncovered := by
  rw [isDominatingSet_iff_forall_vertexStateOf_ne_uncovered, isAlmostDominating_iff]
  refine ⟨fun h ↦ ⟨fun i j _ ↦ h (i, j), fun i ↦ h (i, Fin.last n)⟩, fun ⟨halm, hlast⟩ ⟨i, j⟩ ↦ ?_⟩
  by_cases hj : (j : ℕ) + 1 < n + 1
  · exact halm i j hj
  · have hjeq : j = Fin.last n := Fin.ext (by rw [Fin.val_last]; omega)
    exact hjeq ▸ hlast i

/-- The finset of all almost dominating subsets of `G` on `Fin m × Fin n`. -/
noncomputable def almostDominatingFinsets {m n : ℕ} (G : SimpleGraph (Fin m × Fin n)) :
    Finset (Finset (Fin m × Fin n)) := by
  classical
  exact Finset.univ.filter fun S : Finset (Fin m × Fin n) ↦ IsAlmostDominating G (S : Set _)

lemma almostDominatingFinsets_def {m n : ℕ} (G : SimpleGraph (Fin m × Fin n)) :
    almostDominatingFinsets G = by
      classical
      exact Finset.univ.filter fun S : Finset (Fin m × Fin n) ↦
        IsAlmostDominating G (S : Set _) := rfl

@[simp, grind =]
lemma mem_almostDominatingFinsets {m n : ℕ} (G : SimpleGraph (Fin m × Fin n))
    (S : Finset (Fin m × Fin n)) :
    S ∈ almostDominatingFinsets G ↔ IsAlmostDominating G (S : Set (Fin m × Fin n)) := by
  classical
  simp [almostDominatingFinsets_def]

end AlmostDominating

/-! ### 4. Row Signatures and Cyclic Signatures -/

section Signatures

/-- Two adjacent vertex states form a **valid pair** if neither is `(uncovered, occupied)` or
`(occupied, uncovered)`. -/
def ValidPair (a b : VertexState) : Prop :=
  ¬ (a = .uncovered ∧ b = .occupied) ∧ ¬ (a = .occupied ∧ b = .uncovered)

lemma validPair_def (a b : VertexState) :
    ValidPair a b = (¬ (a = .uncovered ∧ b = .occupied) ∧ ¬ (a = .occupied ∧ b = .uncovered)) := rfl

@[simp, grind =]
lemma validPair_iff (a b : VertexState) :
    ValidPair a b ↔ ¬ (a = .uncovered ∧ b = .occupied) ∧ ¬ (a = .occupied ∧ b = .uncovered) :=
  Iff.rfl

/-- Decidability of `ValidPair`. -/
instance instDecidableValidPair (a b : VertexState) : Decidable (ValidPair a b) :=
  decidable_of_iff' _ (validPair_iff a b)

lemma validPair_symm {a b : VertexState} (h : ValidPair a b) : ValidPair b a := by
  rw [validPair_iff] at h ⊢
  exact ⟨fun ⟨hb, ha⟩ ↦ h.2 ⟨ha, hb⟩, fun ⟨hb, ha⟩ ↦ h.1 ⟨ha, hb⟩⟩

lemma validPair_comm (a b : VertexState) : ValidPair a b ↔ ValidPair b a :=
  ⟨validPair_symm, validPair_symm⟩

lemma validPair_covered_left (b : VertexState) : ValidPair .covered b := by
  cases b <;> simp

lemma validPair_covered_right (a : VertexState) : ValidPair a .covered := by
  cases a <;> simp

lemma validPair_self (a : VertexState) : ValidPair a a := by
  cases a <;> simp

/-- Adjacent vertices in any graph always have a valid pair of vertex states. -/
lemma validPair_vertexStateOf_of_adj {V : Type*} {G : SimpleGraph V} {S : Set V} {u v : V}
    (hadj : G.Adj u v) : ValidPair (vertexStateOf G S u) (vertexStateOf G S v) :=
  ⟨not_vertexStateOf_uncovered_occupied_of_adj hadj, fun ⟨hu, hv⟩ ↦
    not_vertexStateOf_uncovered_occupied_of_adj hadj.symm ⟨hv, hu⟩⟩

/-- A **grid signature** of length `m` is a string `σ : Fin m → VertexState` containing no adjacent
`(uncovered, occupied)` or `(occupied, uncovered)` pair. -/
def IsGridSignature {m : ℕ} (σ : Fin m → VertexState) : Prop :=
  ∀ (i : Fin m) (h : (i : ℕ) + 1 < m), ValidPair (σ i) (σ ⟨i.1 + 1, h⟩)

lemma isGridSignature_def {m : ℕ} (σ : Fin m → VertexState) :
    IsGridSignature σ =
      ∀ (i : Fin m) (h : (i : ℕ) + 1 < m), ValidPair (σ i) (σ ⟨i.1 + 1, h⟩) := rfl

@[simp, grind =]
lemma isGridSignature_iff {m : ℕ} (σ : Fin m → VertexState) :
    IsGridSignature σ ↔
      ∀ (i : Fin m) (h : (i : ℕ) + 1 < m), ValidPair (σ i) (σ ⟨i.1 + 1, h⟩) := Iff.rfl

/-- Decidability of `IsGridSignature`. -/
instance instDecidablePredIsGridSignature (m : ℕ) : DecidablePred (@IsGridSignature m) :=
  fun σ ↦ decidable_of_iff' _ (isGridSignature_iff σ)

/-- A string is a grid signature iff every edge of `pathGraph m` maps to a valid pair. -/
theorem isGridSignature_iff_pathGraph {m : ℕ} (σ : Fin m → VertexState) :
    IsGridSignature σ ↔ ∀ u v : Fin m, (pathGraph m).Adj u v → ValidPair (σ u) (σ v) := by
  rw [isGridSignature_iff]
  refine ⟨fun h u v huv ↦ ?_, fun h i hi ↦ h i ⟨i.1 + 1, hi⟩ (pathGraph_adj.mpr (Or.inl rfl))⟩
  rw [pathGraph_adj] at huv
  rcases huv with huv | hvu
  · have hv : v = ⟨u.1 + 1, by omega⟩ := Fin.ext huv.symm
    exact hv ▸ h u (by omega)
  · have hu : u = ⟨v.1 + 1, by omega⟩ := Fin.ext hvu.symm
    exact validPair_symm (hu ▸ h v (by omega))

/-- A **cyclic signature** of length `m` is a string `σ : Fin m → VertexState` in which every edge
of `cycleGraph m` maps to a valid pair. -/
def IsCyclicSignature {m : ℕ} (σ : Fin m → VertexState) : Prop :=
  ∀ u v : Fin m, (cycleGraph m).Adj u v → ValidPair (σ u) (σ v)

lemma isCyclicSignature_def {m : ℕ} (σ : Fin m → VertexState) :
    IsCyclicSignature σ = ∀ u v : Fin m, (cycleGraph m).Adj u v → ValidPair (σ u) (σ v) := rfl

@[simp, grind =]
lemma isCyclicSignature_iff {m : ℕ} (σ : Fin m → VertexState) :
    IsCyclicSignature σ ↔ ∀ u v : Fin m, (cycleGraph m).Adj u v → ValidPair (σ u) (σ v) := Iff.rfl

/-- Decidability of `IsCyclicSignature`. -/
instance instDecidablePredIsCyclicSignature (m : ℕ) : DecidablePred (@IsCyclicSignature m) :=
  fun σ ↦ decidable_of_iff' _ (isCyclicSignature_iff σ)

/-- Every cyclic signature is a grid signature. -/
theorem IsCyclicSignature.isGridSignature {m : ℕ} {σ : Fin m → VertexState}
    (h : IsCyclicSignature σ) : IsGridSignature σ :=
  (isGridSignature_iff_pathGraph σ).mpr fun _ _ huv ↦
    h _ _ (SimpleGraph.pathGraph_le_cycleGraph huv)

private lemma cycleGraph_adj_iff_pathGraph_or_endpoints {m : ℕ} (hm : 2 ≤ m) {u v : Fin m} :
    (cycleGraph m).Adj u v ↔
      (pathGraph m).Adj u v ∨
        (u.1 = 0 ∧ v.1 = m - 1) ∨ (u.1 = m - 1 ∧ v.1 = 0) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have hmem : (cycleGraph (k + 2)).Adj u v ↔ v = u - 1 ∨ v = u + 1 := by
    change v ∈ (cycleGraph (k + 2)).neighborSet u ↔ _
    rw [cycleGraph_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [hmem, pathGraph_adj]
  have h1 : (1 : Fin (k + 2)).1 = 1 := Fin.val_one (k + 1)
  have hprev : v = u - 1 ↔ v.1 + 1 = u.1 ∨ (u.1 = 0 ∧ v.1 = k + 2 - 1) := by
    rw [Fin.ext_iff, Fin.sub_def]
    dsimp only
    rw [h1]
    have hu := u.2
    have hv := v.2
    by_cases hu0 : u.1 = 0
    · have hm0 : (k + 2 - 1 + u.1) % (k + 2) = k + 1 := by
        rw [hu0, Nat.add_zero]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hm0]
      omega
    · have hm1 : (k + 2 - 1 + u.1) % (k + 2) = u.1 - 1 := by
        rw [show k + 2 - 1 + u.1 = (u.1 - 1) + (k + 2) by omega, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hm1]
      omega
  have hnext : v = u + 1 ↔ u.1 + 1 = v.1 ∨ (u.1 = k + 2 - 1 ∧ v.1 = 0) := by
    rw [Fin.ext_iff, Fin.add_def]
    dsimp only
    rw [h1]
    have hu := u.2
    have hv := v.2
    by_cases huk : u.1 = k + 1
    · have hmk : (u.1 + 1) % (k + 2) = 0 := by
        rw [huk]
        exact Nat.mod_self (k + 2)
      rw [hmk]
      omega
    · have hmk : (u.1 + 1) % (k + 2) = u.1 + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hmk]
      omega
  rw [hprev, hnext]
  omega

/-- For `2 ≤ m`, a string is a cyclic signature iff it is a grid signature and its first and last
entries form a valid pair. -/
theorem isCyclicSignature_iff_of_two_le {m : ℕ} (hm : 2 ≤ m) (σ : Fin m → VertexState) :
    IsCyclicSignature σ ↔
      IsGridSignature σ ∧ ValidPair (σ ⟨0, by omega⟩) (σ ⟨m - 1, by omega⟩) := by
  rw [isCyclicSignature_iff, isGridSignature_iff_pathGraph]
  refine ⟨fun h ↦ ⟨fun u v huv ↦ h u v (SimpleGraph.pathGraph_le_cycleGraph huv),
    h ⟨0, by omega⟩ ⟨m - 1, by omega⟩
      ((cycleGraph_adj_iff_pathGraph_or_endpoints hm).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩,
    fun ⟨hpath, hend⟩ u v huv ↦ ?_⟩
  rcases (cycleGraph_adj_iff_pathGraph_or_endpoints hm).mp huv with hp | ⟨hu, hv⟩ | ⟨hu, hv⟩
  · exact hpath u v hp
  · have hu' : u = ⟨0, by omega⟩ := Fin.ext hu
    have hv' : v = ⟨m - 1, by omega⟩ := Fin.ext hv
    exact hu' ▸ hv' ▸ hend
  · have hu' : u = ⟨m - 1, by omega⟩ := Fin.ext hu
    have hv' : v = ⟨0, by omega⟩ := Fin.ext hv
    exact validPair_symm (hu' ▸ hv' ▸ hend)

/-- For `1 ≤ m`, a string is a cyclic signature iff it is a grid signature and its first and last
entries form a valid pair. -/
theorem isCyclicSignature_iff_of_one_le {m : ℕ} (hm : 1 ≤ m) (σ : Fin m → VertexState) :
    IsCyclicSignature σ ↔
      IsGridSignature σ ∧ ValidPair (σ ⟨0, hm⟩) (σ ⟨m - 1, by omega⟩) := by
  obtain rfl | hm2 : m = 1 ∨ 2 ≤ m := by omega
  · refine ⟨fun h ↦ ⟨h.isGridSignature, validPair_self _⟩, fun _ u v huv ↦ ?_⟩
    exact absurd (Subsingleton.elim u v ▸ huv) ((cycleGraph 1).loopless.irrefl v)
  · exact isCyclicSignature_iff_of_two_le hm2 σ

/-- The subtype of grid signatures of length `m`. -/
abbrev GridSignature (m : ℕ) := {σ : Fin m → VertexState // IsGridSignature σ}

/-- The subtype of cyclic signatures of length `m`. -/
abbrev CyclicSignature (m : ℕ) := {σ : Fin m → VertexState // IsCyclicSignature σ}

/-- The number of occupied entries in a row state vector `σ`. -/
def occCount {m : ℕ} (σ : Fin m → VertexState) : ℕ :=
  (Finset.univ.filter fun i ↦ σ i = .occupied).card

lemma occCount_def {m : ℕ} (σ : Fin m → VertexState) :
    occCount σ = (Finset.univ.filter fun i ↦ σ i = .occupied).card := rfl

/-- The number of uncovered entries in a row state vector `σ`. -/
def uncCount {m : ℕ} (σ : Fin m → VertexState) : ℕ :=
  (Finset.univ.filter fun i ↦ σ i = .uncovered).card

lemma uncCount_def {m : ℕ} (σ : Fin m → VertexState) :
    uncCount σ = (Finset.univ.filter fun i ↦ σ i = .uncovered).card := rfl

/-- A row state vector has zero uncovered entries iff no entry equals `.uncovered`. -/
lemma uncCount_eq_zero_iff {m : ℕ} (σ : Fin m → VertexState) :
    uncCount σ = 0 ↔ ∀ i : Fin m, σ i ≠ .uncovered := by
  rw [uncCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp

lemma occCount_le {m : ℕ} (σ : Fin m → VertexState) : occCount σ ≤ m := by
  rw [occCount_def]
  exact (Finset.card_filter_le _ _).trans_eq (by simp)

lemma uncCount_le {m : ℕ} (σ : Fin m → VertexState) : uncCount σ ≤ m := by
  rw [uncCount_def]
  exact (Finset.card_filter_le _ _).trans_eq (by simp)

/-- The all-covered signature $\sigma_{\covered} = (\covered, \dots, \covered)$ of length `m`. -/
def allCovered (m : ℕ) : Fin m → VertexState := fun _ ↦ .covered

lemma allCovered_def (m : ℕ) : allCovered m = fun _ ↦ .covered := rfl

@[simp, grind =]
lemma allCovered_apply (m : ℕ) (i : Fin m) : allCovered m i = .covered := rfl

lemma isGridSignature_allCovered (m : ℕ) : IsGridSignature (allCovered m) :=
  fun _ _ ↦ validPair_covered_left _

lemma isCyclicSignature_allCovered (m : ℕ) : IsCyclicSignature (allCovered m) :=
  fun _ _ _ ↦ validPair_covered_left _

/-- The all-covered grid signature of length `m`. -/
def gridAllCovered (m : ℕ) : GridSignature m :=
  ⟨allCovered m, isGridSignature_allCovered m⟩

lemma gridAllCovered_def (m : ℕ) :
    gridAllCovered m = ⟨allCovered m, isGridSignature_allCovered m⟩ := rfl

@[simp]
lemma coe_gridAllCovered (m : ℕ) : (gridAllCovered m : Fin m → VertexState) = allCovered m := rfl

/-- The all-covered cyclic signature of length `m`. -/
def cyclicAllCovered (m : ℕ) : CyclicSignature m :=
  ⟨allCovered m, isCyclicSignature_allCovered m⟩

lemma cyclicAllCovered_def (m : ℕ) :
    cyclicAllCovered m = ⟨allCovered m, isCyclicSignature_allCovered m⟩ := rfl

@[simp]
lemma coe_cyclicAllCovered (m : ℕ) : (cyclicAllCovered m : Fin m → VertexState) = allCovered m :=
  rfl

@[simp]
lemma occCount_allCovered (m : ℕ) : occCount (allCovered m) = 0 := by
  simp [occCount_def]

@[simp]
lemma uncCount_allCovered (m : ℕ) : uncCount (allCovered m) = 0 := by
  simp [uncCount_def]

/-- The signature read off the last row `Fin.last n` of a graph `G` on `Fin m × Fin (n + 1)`
with respect to a vertex set `S`. -/
noncomputable def lastRowSignature {m n : ℕ} (G : SimpleGraph (Fin m × Fin (n + 1)))
    (S : Set (Fin m × Fin (n + 1))) : Fin m → VertexState :=
  fun i ↦ vertexStateOf G S (i, Fin.last n)

lemma lastRowSignature_def {m n : ℕ} (G : SimpleGraph (Fin m × Fin (n + 1)))
    (S : Set (Fin m × Fin (n + 1))) :
    lastRowSignature G S = fun i ↦ vertexStateOf G S (i, Fin.last n) := rfl

@[simp, grind =]
lemma lastRowSignature_apply {m n : ℕ} (G : SimpleGraph (Fin m × Fin (n + 1)))
    (S : Set (Fin m × Fin (n + 1))) (i : Fin m) :
    lastRowSignature G S i = vertexStateOf G S (i, Fin.last n) := rfl

/-- The last-row signature of any vertex subset in `gridGraph m (n + 1)` is a grid signature. -/
theorem isGridSignature_lastRowSignature_gridGraph {m n : ℕ}
    (S : Set (Fin m × Fin (n + 1))) :
    IsGridSignature (lastRowSignature (gridGraph m (n + 1)) S) := by
  rw [isGridSignature_iff_pathGraph]
  intro u v huv
  exact validPair_vertexStateOf_of_adj (gridGraph_adj_same_row.mpr huv)

/-- The last-row signature of any vertex subset in `cylinderGraph m (n + 1)` is a cyclic
signature. -/
theorem isCyclicSignature_lastRowSignature_cylinderGraph {m n : ℕ}
    (S : Set (Fin m × Fin (n + 1))) :
    IsCyclicSignature (lastRowSignature (cylinderGraph m (n + 1)) S) := by
  intro u v huv
  exact validPair_vertexStateOf_of_adj (cylinderGraph_adj_same_row.mpr huv)

/-- The last-row signature of any vertex subset in `torusGraph m (n + 1)` is a cyclic
signature. -/
theorem isCyclicSignature_lastRowSignature_torusGraph {m n : ℕ}
    (S : Set (Fin m × Fin (n + 1))) :
    IsCyclicSignature (lastRowSignature (torusGraph m (n + 1)) S) := by
  intro u v huv
  exact validPair_vertexStateOf_of_adj (torusGraph_adj_same_row.mpr huv)

/-- The finset of almost dominating subsets of `G` on `Fin m × Fin (n + 1)` whose last-row
signature equals `σ`. -/
noncomputable def almostDomFinsetsWithSig {m n : ℕ} (G : SimpleGraph (Fin m × Fin (n + 1)))
    (σ : Fin m → VertexState) : Finset (Finset (Fin m × Fin (n + 1))) := by
  classical
  exact (almostDominatingFinsets G).filter fun S ↦ lastRowSignature G (S : Set _) = σ

lemma almostDomFinsetsWithSig_def {m n : ℕ} (G : SimpleGraph (Fin m × Fin (n + 1)))
    (σ : Fin m → VertexState) :
    almostDomFinsetsWithSig G σ = by
      classical
      exact (almostDominatingFinsets G).filter fun S ↦ lastRowSignature G (S : Set _) = σ := rfl

@[simp, grind =]
lemma mem_almostDomFinsetsWithSig {m n : ℕ} (G : SimpleGraph (Fin m × Fin (n + 1)))
    (σ : Fin m → VertexState) (S : Finset (Fin m × Fin (n + 1))) :
    S ∈ almostDomFinsetsWithSig G σ ↔
      IsAlmostDominating G (S : Set _) ∧ lastRowSignature G (S : Set _) = σ := by
  classical
  simp [almostDomFinsetsWithSig_def]

/-- The generating polynomial $G^{\sigma}(x) = \sum_S x^{|S|}$ of almost dominating sets in `G`
with last-row signature `σ`. -/
noncomputable def almostDomPoly {m n : ℕ} (G : SimpleGraph (Fin m × Fin (n + 1)))
    (σ : Fin m → VertexState) : Polynomial ℤ :=
  ∑ S ∈ almostDomFinsetsWithSig G σ, Polynomial.X ^ S.card

lemma almostDomPoly_def {m n : ℕ} (G : SimpleGraph (Fin m × Fin (n + 1)))
    (σ : Fin m → VertexState) :
    almostDomPoly G σ = ∑ S ∈ almostDomFinsetsWithSig G σ, Polynomial.X ^ S.card := rfl

end Signatures

/-! ### 5. Almost-Dominating Decomposition of the Domination Polynomial -/

section AlmostDomDecomposition

private theorem dominationPolynomial_eq_sum_almostDomPoly_of_sigPred {m n : ℕ}
    (G : SimpleGraph (Fin m × Fin (n + 1))) (P : (Fin m → VertexState) → Prop) [DecidablePred P]
    (hP : ∀ S : Set (Fin m × Fin (n + 1)), P (lastRowSignature G S)) :
    G.dominationPolynomial =
      ∑ σ ∈ Finset.univ.filter (fun σ : {σ : Fin m → VertexState // P σ} ↦ uncCount σ.1 = 0),
        almostDomPoly G σ.1 := by
  classical
  rw [dominationPolynomial_eq_sum_dominatingFinsets]
  let f : Finset (Fin m × Fin (n + 1)) → {σ : Fin m → VertexState // P σ} :=
    fun S ↦ ⟨lastRowSignature G (S : Set _), hP (S : Set _)⟩
  have hmaps : ∀ S ∈ G.dominatingFinsets,
      f S ∈ Finset.univ.filter (fun σ : {σ : Fin m → VertexState // P σ} ↦ uncCount σ.1 = 0) := by
    intro S hS
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, (uncCount_eq_zero_iff _).mpr ?_⟩
    have hdom := (G.mem_dominatingFinsets S).mp hS
    exact ((isDominatingSet_iff_isAlmostDominating_and_lastRow G (S : Set _)).mp hdom).2
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun σ hσ ↦ ?_
  rw [almostDomPoly_def]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  have hunc : ∀ i : Fin m, σ.1 i ≠ .uncovered :=
    (uncCount_eq_zero_iff σ.1).mp (Finset.mem_filter.mp hσ).2
  ext S
  simp only [Finset.mem_filter, mem_dominatingFinsets, mem_almostDomFinsetsWithSig,
    isDominatingSet_iff_isAlmostDominating_and_lastRow]
  refine ⟨fun ⟨⟨halm, _⟩, hfs⟩ ↦ ⟨halm, congrArg Subtype.val hfs⟩, fun ⟨halm, hsig⟩ ↦ ?_⟩
  refine ⟨⟨halm, fun i ↦ ?_⟩, Subtype.ext hsig⟩
  simpa [← lastRowSignature_apply, hsig] using hunc i

/-- The domination polynomial of `gridGraph m (n + 1)` equals the sum of `almostDomPoly` over all
grid signatures with zero uncovered vertices. -/
theorem dominationPolynomial_gridGraph_eq_sum_almostDomPoly (m n : ℕ) :
    (gridGraph m (n + 1)).dominationPolynomial =
      ∑ σ ∈ Finset.univ.filter (fun σ : GridSignature m ↦ uncCount σ.1 = 0),
        almostDomPoly (gridGraph m (n + 1)) σ.1 :=
  dominationPolynomial_eq_sum_almostDomPoly_of_sigPred (gridGraph m (n + 1)) IsGridSignature
    isGridSignature_lastRowSignature_gridGraph

/-- The domination polynomial of `cylinderGraph m (n + 1)` equals the sum of `almostDomPoly` over
all cyclic signatures with zero uncovered vertices. -/
theorem dominationPolynomial_cylinderGraph_eq_sum_almostDomPoly (m n : ℕ) :
    (cylinderGraph m (n + 1)).dominationPolynomial =
      ∑ σ ∈ Finset.univ.filter (fun σ : CyclicSignature m ↦ uncCount σ.1 = 0),
        almostDomPoly (cylinderGraph m (n + 1)) σ.1 :=
  dominationPolynomial_eq_sum_almostDomPoly_of_sigPred (cylinderGraph m (n + 1)) IsCyclicSignature
    isCyclicSignature_lastRowSignature_cylinderGraph

end AlmostDomDecomposition

/-! ### 6. Compatibility and Transfer Matrices -/

section TransferMatrices

/-- A new row signature `τ` is **compatible** with a previous row signature `σ` over horizontal
row graph `H` if:
1. every uncovered entry of `σ` sits above an occupied entry of `τ`;
2. every occupied entry of `σ` sits above a covered or occupied entry of `τ`;
3. every covered entry of `τ` is adjacent to an occupied entry either directly above in `σ` or
   horizontally in `τ` along `H`. -/
def IsCompatible {m : ℕ} (H : SimpleGraph (Fin m)) (τ σ : Fin m → VertexState) : Prop :=
  (∀ i, σ i = .uncovered → τ i = .occupied) ∧
    (∀ i, σ i = .occupied → τ i = .covered ∨ τ i = .occupied) ∧
    (∀ i, τ i = .covered → σ i = .occupied ∨ ∃ j, H.Adj i j ∧ τ j = .occupied)

lemma isCompatible_def {m : ℕ} (H : SimpleGraph (Fin m)) (τ σ : Fin m → VertexState) :
    IsCompatible H τ σ =
      ((∀ i, σ i = .uncovered → τ i = .occupied) ∧
        (∀ i, σ i = .occupied → τ i = .covered ∨ τ i = .occupied) ∧
        (∀ i, τ i = .covered → σ i = .occupied ∨ ∃ j, H.Adj i j ∧ τ j = .occupied)) := rfl

@[simp, grind =]
lemma isCompatible_iff {m : ℕ} (H : SimpleGraph (Fin m)) (τ σ : Fin m → VertexState) :
    IsCompatible H τ σ ↔
      (∀ i, σ i = .uncovered → τ i = .occupied) ∧
        (∀ i, σ i = .occupied → τ i = .covered ∨ τ i = .occupied) ∧
        (∀ i, τ i = .covered → σ i = .occupied ∨ ∃ j, H.Adj i j ∧ τ j = .occupied) := Iff.rfl

/-- Decidability of `IsCompatible H τ σ` when `H.Adj` is decidable. -/
instance instDecidableIsCompatible {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]
    (τ σ : Fin m → VertexState) : Decidable (IsCompatible H τ σ) :=
  decidable_of_iff' _ (isCompatible_iff H τ σ)

/-- Explicit index-wise characterization of `IsCompatible (pathGraph m) τ σ`, matching the
non-cyclic boundary condition (ignoring out-of-range neighbors). -/
theorem isCompatible_pathGraph_iff {m : ℕ} (τ σ : Fin m → VertexState) :
    IsCompatible (pathGraph m) τ σ ↔
      (∀ i, σ i = .uncovered → τ i = .occupied) ∧
        (∀ i, σ i = .occupied → τ i = .covered ∨ τ i = .occupied) ∧
        (∀ i : Fin m, τ i = .covered →
          σ i = .occupied ∨
            (∃ h : 0 < i.1, τ ⟨i.1 - 1, by omega⟩ = .occupied) ∨
            (∃ h : i.1 + 1 < m, τ ⟨i.1 + 1, h⟩ = .occupied)) := by
  rw [isCompatible_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun i ↦
    imp_congr_right fun _ ↦ or_congr_right ?_
  refine ⟨fun ⟨j, hij, hj⟩ ↦ ?_, ?_⟩
  · rw [pathGraph_adj] at hij
    rcases hij with h1 | h2
    · refine Or.inr ⟨by omega, ?_⟩
      have hjeq : (⟨i.1 + 1, by omega⟩ : Fin m) = j := Fin.ext (by dsimp; exact h1)
      rw [hjeq]
      exact hj
    · refine Or.inl ⟨by omega, ?_⟩
      have hjeq : (⟨i.1 - 1, by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
      rw [hjeq]
      exact hj
  · rintro (⟨h, hocc⟩ | ⟨h, hocc⟩)
    · exact ⟨⟨i.1 - 1, by omega⟩, pathGraph_adj.mpr (Or.inr (by dsimp; omega)), hocc⟩
    · exact ⟨⟨i.1 + 1, h⟩, pathGraph_adj.mpr (Or.inl rfl), hocc⟩

/-- Explicit index-wise characterization of `IsCompatible (cycleGraph m) τ σ` for `2 ≤ m`, with
cyclic wrap-around neighbors `i - 1` and `i + 1` in `Fin m`. -/
theorem isCompatible_cycleGraph_iff {m : ℕ} (hm : 2 ≤ m) (τ σ : Fin m → VertexState) :
    IsCompatible (cycleGraph m) τ σ ↔
      (∀ i, σ i = .uncovered → τ i = .occupied) ∧
        (∀ i, σ i = .occupied → τ i = .covered ∨ τ i = .occupied) ∧
        (∀ i : Fin m, τ i = .covered →
          σ i = .occupied ∨ τ (i - ⟨1, by omega⟩) = .occupied ∨
            τ (i + ⟨1, by omega⟩) = .occupied) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  rw [isCompatible_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun i ↦
    imp_congr_right fun _ ↦ or_congr_right ?_
  have h1 : (⟨1, by omega⟩ : Fin (k + 2)) = (1 : Fin (k + 2)) := rfl
  rw [h1]
  refine ⟨fun ⟨j, hij, hj⟩ ↦ ?_, ?_⟩
  · have hmem : j ∈ (cycleGraph (k + 2)).neighborSet i := hij
    rw [cycleGraph_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with rfl | rfl
    · exact Or.inl hj
    · exact Or.inr hj
  · rintro (hprev | hnext)
    · refine ⟨i - 1, ?_, hprev⟩
      change i - 1 ∈ (cycleGraph (k + 2)).neighborSet i
      rw [cycleGraph_neighborSet]; simp
    · refine ⟨i + 1, ?_, hnext⟩
      change i + 1 ∈ (cycleGraph (k + 2)).neighborSet i
      rw [cycleGraph_neighborSet]; simp

/-- Compatibility with the all-covered signature `allCovered m`: `σ` is compatible with
`allCovered m` iff every covered entry of `σ` has an occupied neighbor in `H`. -/
theorem isCompatible_allCovered_iff {m : ℕ} (H : SimpleGraph (Fin m)) (σ : Fin m → VertexState) :
    IsCompatible H σ (allCovered m) ↔
      ∀ i, σ i = .covered → ∃ j, H.Adj i j ∧ σ j = .occupied := by
  simp [isCompatible_iff]

/-- Positive benchmark (`m = 2`): `(occupied, covered)` is compatible with `allCovered 2` on
`pathGraph 2`, since the covered entry at index `1` has an occupied horizontal neighbor at `0`. -/
theorem isCompatible_pathGraph_two_occ_cov_allCovered :
    IsCompatible (pathGraph 2) ![.occupied, .covered] (allCovered 2) := by
  decide

/-- Negative benchmark (`m = 2`): `(uncovered, covered)` is not compatible with `allCovered 2` on
`pathGraph 2`, since the covered entry at index `1` has no occupied neighbor. -/
theorem not_isCompatible_pathGraph_two_unc_cov_allCovered :
    ¬ IsCompatible (pathGraph 2) ![.uncovered, .covered] (allCovered 2) := by
  decide

/-- Compatibility of two grid signatures `τ` (new row) and `σ` (previous row). -/
def gridCompatible {m : ℕ} (τ σ : GridSignature m) : Prop :=
  IsCompatible (pathGraph m) τ.1 σ.1

lemma gridCompatible_def {m : ℕ} (τ σ : GridSignature m) :
    gridCompatible τ σ = IsCompatible (pathGraph m) τ.1 σ.1 := rfl

@[simp, grind =]
lemma gridCompatible_iff {m : ℕ} (τ σ : GridSignature m) :
    gridCompatible τ σ ↔ IsCompatible (pathGraph m) τ.1 σ.1 := Iff.rfl

/-- Decidability of `gridCompatible`. -/
instance instDecidableGridCompatible {m : ℕ} (τ σ : GridSignature m) :
    Decidable (gridCompatible τ σ) :=
  decidable_of_iff' _ (gridCompatible_iff τ σ)

/-- Compatibility of two cyclic signatures `τ` (new row) and `σ` (previous row). -/
def cyclicCompatible {m : ℕ} (τ σ : CyclicSignature m) : Prop :=
  IsCompatible (cycleGraph m) τ.1 σ.1

lemma cyclicCompatible_def {m : ℕ} (τ σ : CyclicSignature m) :
    cyclicCompatible τ σ = IsCompatible (cycleGraph m) τ.1 σ.1 := rfl

@[simp, grind =]
lemma cyclicCompatible_iff {m : ℕ} (τ σ : CyclicSignature m) :
    cyclicCompatible τ σ ↔ IsCompatible (cycleGraph m) τ.1 σ.1 := Iff.rfl

/-- Decidability of `cyclicCompatible`. -/
instance instDecidableCyclicCompatible {m : ℕ} (τ σ : CyclicSignature m) :
    Decidable (cyclicCompatible τ σ) :=
  decidable_of_iff' _ (cyclicCompatible_iff τ σ)

/-- The transfer matrix `A` for domination polynomials of grids of width `m`, indexed by
`GridSignature m` with entry $A_{\tau, \sigma} = x^{\mathrm{occ}(\tau)}$ if `τ` is compatible
with `σ`, and `0` otherwise. -/
noncomputable def gridTransferMatrix (m : ℕ) :
    Matrix (GridSignature m) (GridSignature m) (Polynomial ℤ) :=
  Matrix.of fun τ σ ↦ if gridCompatible τ σ then Polynomial.X ^ occCount τ.1 else 0

lemma gridTransferMatrix_def (m : ℕ) :
    gridTransferMatrix m =
      Matrix.of fun τ σ ↦ if gridCompatible τ σ then Polynomial.X ^ occCount τ.1 else 0 := rfl

@[simp, grind =]
lemma gridTransferMatrix_apply (m : ℕ) (τ σ : GridSignature m) :
    gridTransferMatrix m τ σ = if gridCompatible τ σ then Polynomial.X ^ occCount τ.1 else 0 := rfl

/-- The transfer matrix $\overline{A}$ for domination polynomials of cylinders and tori of width
`m`, indexed by `CyclicSignature m` with entry
$\overline{A}_{\tau, \sigma} = x^{\mathrm{occ}(\tau)}$ if `τ` is cyclically compatible with `σ`,
and `0` otherwise. -/
noncomputable def cylTransferMatrix (m : ℕ) :
    Matrix (CyclicSignature m) (CyclicSignature m) (Polynomial ℤ) :=
  Matrix.of fun τ σ ↦ if cyclicCompatible τ σ then Polynomial.X ^ occCount τ.1 else 0

lemma cylTransferMatrix_def (m : ℕ) :
    cylTransferMatrix m =
      Matrix.of fun τ σ ↦ if cyclicCompatible τ σ then Polynomial.X ^ occCount τ.1 else 0 := rfl

@[simp, grind =]
lemma cylTransferMatrix_apply (m : ℕ) (τ σ : CyclicSignature m) :
    cylTransferMatrix m τ σ = if cyclicCompatible τ σ then Polynomial.X ^ occCount τ.1 else 0 :=
  rfl

end TransferMatrices

end Papers.arxiv_2408_08053
