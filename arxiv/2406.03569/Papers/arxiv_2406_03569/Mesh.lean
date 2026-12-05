module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oisín M. Morrison, Federico Pichi, Jan S.
   Hesthaven, "GFN: A graph feedforward network for resolution-invariant reduced operator
   learning in multifidelity applications", arXiv:2406.03569, https://arxiv.org/abs/2406.03569.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs

/-!
# Unstructured Meshes, Nearest-Neighbour Relations, and GFN Weight Transforms

This module formalizes unstructured meshes, nearest-neighbour arrow relations, expansive and
agglomerative conditions, and the general/expansive/agglomerative Graph Feedforward Network (GFN)
weight and bias transforms of Morrison, Pichi, and Hesthaven (`arXiv:2406.03569`, Section 4).

## Main declarations

- `Papers.arxiv_2406_03569.Mesh`: duplicate-free ordered collection of `N` nodes in a space `X`.
- `Papers.arxiv_2406_03569.IsNearestIn`, `LeftArrow`, `RightArrow`, `EitherArrow`, `BothArrow`,
  `HasUniqueLeftNN`, `HasUniqueRightNN`, `HasUniqueNN`, `nnLeft`, `nnRight`: nearest-neighbour
  relations and unique-argmin maps between meshes.
- `Papers.arxiv_2406_03569.IsExpansive`, `IsAgglomerative`,
  `isExpansive_iff_isAgglomerative_swap`: expansive and agglomerative transform predicates.
- `Papers.arxiv_2406_03569.gfnEncWeight`, `gfnEncLayer`, `gfnDecWeight`, `gfnDecBias`,
  `gfnDecLayer`: general GFN weight and bias transforms (`eq:gfn`) and identity-on-self lemmas.
- `Papers.arxiv_2406_03569.expansiveEncLayer`, `expansiveDecLayer`,
  `agglomerativeEncLayer`, `agglomerativeDecLayer`: simplified expansive and agglomerative
  transform formulas (`eq:gfn_exp`, `eq:gfn_agg`).

## Source correspondence

From `main.tex` (`arXiv:2406.03569`):

- Section 4 (`\label{sec:GFN}`, lines 281–348): `Mesh`, `IsNearestIn`, `LeftArrow`, `RightArrow`,
  `EitherArrow`, `BothArrow`, `gfnEncWeight`, `gfnEncLayer`, `gfnDecWeight`, `gfnDecBias`,
  `gfnDecLayer`, `gfnEncLayer_self`, `gfnDecLayer_self`.
- Section 4.2.1–4.2.2: `IsExpansive`, `IsAgglomerative`, `expansiveEncLayer`,
  `expansiveDecLayer`, `agglomerativeEncLayer`, `agglomerativeDecLayer`.

## Formalization Notes

None in this definitions module. See `README.md#formalization-notes` for paper-wide statement
discrepancies.
-/

public section

namespace Papers.arxiv_2406_03569

open NeuralNetwork

/-! ### Unstructured Meshes -/

section Mesh

/-- An ordered duplicate-free mesh of `N` nodes with coordinates in `X`. -/
@[ext]
structure Mesh (X : Type*) (N : ℕ) where
  /-- Coordinate position `ℳ[i]` of node index `i`. -/
  pos : Fin N → X
  /-- Nodes in a mesh have distinct positions (no duplicates). -/
  injective : Function.Injective pos

/-- The underlying set of node coordinates of a mesh `M`. -/
def Mesh.nodes {X : Type*} {N : ℕ} (M : Mesh X N) : Set X :=
  Set.range M.pos

lemma Mesh.nodes_def {X : Type*} {N : ℕ} (M : Mesh X N) :
    M.nodes = Set.range M.pos := by rfl

@[simp]
lemma Mesh.mem_nodes {X : Type*} {N : ℕ} (M : Mesh X N) {x : X} :
    x ∈ M.nodes ↔ ∃ i : Fin N, M.pos i = x := by rfl

lemma Mesh.pos_mem_nodes {X : Type*} {N : ℕ} (M : Mesh X N) (i : Fin N) :
    M.pos i ∈ M.nodes := ⟨i, rfl⟩

/-- The finite set of node coordinates of a mesh `M`. -/
def Mesh.nodeFinset {X : Type*} {N : ℕ} [DecidableEq X] (M : Mesh X N) : Finset X :=
  Finset.univ.image M.pos

lemma Mesh.nodeFinset_def {X : Type*} {N : ℕ} [DecidableEq X] (M : Mesh X N) :
    M.nodeFinset = Finset.univ.image M.pos := by rfl

@[simp]
lemma Mesh.mem_nodeFinset {X : Type*} {N : ℕ} [DecidableEq X] (M : Mesh X N) {x : X} :
    x ∈ M.nodeFinset ↔ ∃ i : Fin N, M.pos i = x := by
  simp [Mesh.nodeFinset]

@[simp]
lemma Mesh.card_nodeFinset {X : Type*} {N : ℕ} [DecidableEq X] (M : Mesh X N) :
    M.nodeFinset.card = N := by
  rw [Mesh.nodeFinset, Finset.card_image_of_injective _ M.injective, Finset.card_fin]

@[simp]
lemma Mesh.coe_nodeFinset {X : Type*} {N : ℕ} [DecidableEq X] (M : Mesh X N) :
    (M.nodeFinset : Set X) = M.nodes := by
  ext x
  simp

end Mesh

/-! ### Nearest-Neighbour Arrow Relations -/

section NearestNeighbour

variable {X : Type*} [MetricSpace X] {N N_o N_n : ℕ}

/-- Node index `k` in mesh `M` is a nearest neighbour of point `x` in metric space `X`. -/
def IsNearestIn (M : Mesh X N) (x : X) (k : Fin N) : Prop :=
  ∀ k' : Fin N, dist x (M.pos k) ≤ dist x (M.pos k')

lemma isNearestIn_iff (M : Mesh X N) (x : X) (k : Fin N) :
    IsNearestIn M x k ↔ ∀ k' : Fin N, dist x (M.pos k) ≤ dist x (M.pos k') := by rfl

/-- Every point in a metric space has at least one nearest neighbour in any nonempty mesh. -/
theorem exists_isNearestIn [NeZero N] (M : Mesh X N) (x : X) :
    ∃ k : Fin N, IsNearestIn M x k := by
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := Finset.univ_nonempty
  obtain ⟨k, _, hk⟩ := Finset.exists_min_image Finset.univ (fun k' ↦ dist x (M.pos k')) hne
  exact ⟨k, fun k' ↦ hk k' (Finset.mem_univ k')⟩

/-- A node `M.pos i` has itself as its unique nearest neighbour in `M`. -/
@[simp]
theorem isNearestIn_pos_iff (M : Mesh X N) (i k : Fin N) :
    IsNearestIn M (M.pos i) k ↔ k = i := by
  constructor
  · intro hk
    have hle : dist (M.pos i) (M.pos k) ≤ 0 := by
      simpa [dist_self] using hk i
    have hzero : dist (M.pos i) (M.pos k) = 0 := le_antisymm hle dist_nonneg
    exact (M.injective (dist_eq_zero.mp hzero)).symm
  · rintro rfl k'
    simp [dist_nonneg]

/-- Leftward arrow `i_o ← j_n`: node `i` in `M_o` is a nearest neighbour of node `j` in `M_n`. -/
def LeftArrow (M_o : Mesh X N_o) (M_n : Mesh X N_n) (i : Fin N_o) (j : Fin N_n) : Prop :=
  IsNearestIn M_o (M_n.pos j) i

lemma leftArrow_iff (M_o : Mesh X N_o) (M_n : Mesh X N_n) (i : Fin N_o) (j : Fin N_n) :
    LeftArrow M_o M_n i j ↔ IsNearestIn M_o (M_n.pos j) i := by rfl

/-- Rightward arrow `i_o → j_n`: node `j` in `M_n` is a nearest neighbour of node `i` in `M_o`. -/
def RightArrow (M_o : Mesh X N_o) (M_n : Mesh X N_n) (i : Fin N_o) (j : Fin N_n) : Prop :=
  IsNearestIn M_n (M_o.pos i) j

lemma rightArrow_iff (M_o : Mesh X N_o) (M_n : Mesh X N_n) (i : Fin N_o) (j : Fin N_n) :
    RightArrow M_o M_n i j ↔ IsNearestIn M_n (M_o.pos i) j := by rfl

/-- Either-direction arrow `i_o ⇿ j_n`: `i_o ← j_n` or `i_o → j_n`. -/
def EitherArrow (M_o : Mesh X N_o) (M_n : Mesh X N_n) (i : Fin N_o) (j : Fin N_n) : Prop :=
  LeftArrow M_o M_n i j ∨ RightArrow M_o M_n i j

lemma eitherArrow_iff (M_o : Mesh X N_o) (M_n : Mesh X N_n) (i : Fin N_o) (j : Fin N_n) :
    EitherArrow M_o M_n i j ↔ LeftArrow M_o M_n i j ∨ RightArrow M_o M_n i j := by rfl

/-- Mutual nearest-neighbour arrow `i_o ↔ j_n`: both `i_o ← j_n` and `i_o → j_n`. -/
def BothArrow (M_o : Mesh X N_o) (M_n : Mesh X N_n) (i : Fin N_o) (j : Fin N_n) : Prop :=
  LeftArrow M_o M_n i j ∧ RightArrow M_o M_n i j

lemma bothArrow_iff (M_o : Mesh X N_o) (M_n : Mesh X N_n) (i : Fin N_o) (j : Fin N_n) :
    BothArrow M_o M_n i j ↔ LeftArrow M_o M_n i j ∧ RightArrow M_o M_n i j := by rfl

lemma leftArrow_swap (M_o : Mesh X N_o) (M_n : Mesh X N_n) (i : Fin N_o) (j : Fin N_n) :
    LeftArrow M_n M_o j i ↔ RightArrow M_o M_n i j := by rfl

lemma rightArrow_swap (M_o : Mesh X N_o) (M_n : Mesh X N_n) (i : Fin N_o) (j : Fin N_n) :
    RightArrow M_n M_o j i ↔ LeftArrow M_o M_n i j := by rfl

lemma eitherArrow_swap (M_o : Mesh X N_o) (M_n : Mesh X N_n) (i : Fin N_o) (j : Fin N_n) :
    EitherArrow M_n M_o j i ↔ EitherArrow M_o M_n i j := by
  exact or_comm

lemma bothArrow_swap (M_o : Mesh X N_o) (M_n : Mesh X N_n) (i : Fin N_o) (j : Fin N_n) :
    BothArrow M_n M_o j i ↔ BothArrow M_o M_n i j := by
  exact and_comm

@[simp]
lemma leftArrow_self (M : Mesh X N) (i j : Fin N) :
    LeftArrow M M i j ↔ i = j := isNearestIn_pos_iff M j i

@[simp]
lemma rightArrow_self (M : Mesh X N) (i j : Fin N) :
    RightArrow M M i j ↔ j = i := isNearestIn_pos_iff M i j

@[simp]
lemma eitherArrow_self (M : Mesh X N) (i j : Fin N) :
    EitherArrow M M i j ↔ i = j := by
  simp [eitherArrow_iff, eq_comm]

@[simp]
lemma bothArrow_self (M : Mesh X N) (i j : Fin N) :
    BothArrow M M i j ↔ i = j := by
  simp [bothArrow_iff, eq_comm]

/-- Every node of `M_n` has a unique nearest neighbour in `M_o`. -/
def HasUniqueLeftNN (M_o : Mesh X N_o) (M_n : Mesh X N_n) : Prop :=
  ∀ j : Fin N_n, ∃! i : Fin N_o, LeftArrow M_o M_n i j

lemma hasUniqueLeftNN_iff (M_o : Mesh X N_o) (M_n : Mesh X N_n) :
    HasUniqueLeftNN M_o M_n ↔ ∀ j : Fin N_n, ∃! i : Fin N_o, LeftArrow M_o M_n i j := by rfl

/-- Every node of `M_o` has a unique nearest neighbour in `M_n`. -/
def HasUniqueRightNN (M_o : Mesh X N_o) (M_n : Mesh X N_n) : Prop :=
  ∀ i : Fin N_o, ∃! j : Fin N_n, RightArrow M_o M_n i j

lemma hasUniqueRightNN_iff (M_o : Mesh X N_o) (M_n : Mesh X N_n) :
    HasUniqueRightNN M_o M_n ↔ ∀ i : Fin N_o, ∃! j : Fin N_n, RightArrow M_o M_n i j := by rfl

/-- Both directions between `M_o` and `M_n` have unique nearest neighbours. -/
def HasUniqueNN (M_o : Mesh X N_o) (M_n : Mesh X N_n) : Prop :=
  HasUniqueLeftNN M_o M_n ∧ HasUniqueRightNN M_o M_n

lemma hasUniqueNN_iff (M_o : Mesh X N_o) (M_n : Mesh X N_n) :
    HasUniqueNN M_o M_n ↔ HasUniqueLeftNN M_o M_n ∧ HasUniqueRightNN M_o M_n := by rfl

lemma hasUniqueLeftNN_swap (M_o : Mesh X N_o) (M_n : Mesh X N_n) :
    HasUniqueLeftNN M_n M_o ↔ HasUniqueRightNN M_o M_n := by rfl

lemma hasUniqueRightNN_swap (M_o : Mesh X N_o) (M_n : Mesh X N_n) :
    HasUniqueRightNN M_n M_o ↔ HasUniqueLeftNN M_o M_n := by rfl

lemma hasUniqueNN_swap (M_o : Mesh X N_o) (M_n : Mesh X N_n) :
    HasUniqueNN M_n M_o ↔ HasUniqueNN M_o M_n := by
  exact and_comm

/-- A mesh always has unique nearest neighbours with respect to itself. -/
theorem hasUniqueNN_self (M : Mesh X N) : HasUniqueNN M M := by
  refine ⟨fun j ↦ ⟨j, by simp, fun i hi ↦ (leftArrow_self M i j).mp hi⟩,
    fun i ↦ ⟨i, by simp, fun j hj ↦ (rightArrow_self M i j).mp hj⟩⟩

/-- Unique nearest neighbour in `M_o` of node `j` in `M_n`. -/
noncomputable def nnLeft (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (h : HasUniqueLeftNN M_o M_n) (j : Fin N_n) : Fin N_o :=
  (h j).choose

/-- `nnLeft M_o M_n h j` satisfies `LeftArrow`. -/
theorem nnLeft_spec (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (h : HasUniqueLeftNN M_o M_n) (j : Fin N_n) :
    LeftArrow M_o M_n (nnLeft M_o M_n h j) j :=
  (h j).choose_spec.1

/-- Under `HasUniqueLeftNN`, `i ← j` holds if and only if `i = nnLeft M_o M_n h j`. -/
theorem leftArrow_iff_eq_nnLeft (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (h : HasUniqueLeftNN M_o M_n) (i : Fin N_o) (j : Fin N_n) :
    LeftArrow M_o M_n i j ↔ i = nnLeft M_o M_n h j :=
  ⟨fun hi ↦ (h j).choose_spec.2 i hi, fun hi ↦ hi ▸ nnLeft_spec M_o M_n h j⟩

/-- Unique nearest neighbour in `M_n` of node `i` in `M_o`. -/
noncomputable def nnRight (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (h : HasUniqueRightNN M_o M_n) (i : Fin N_o) : Fin N_n :=
  (h i).choose

/-- `nnRight M_o M_n h i` satisfies `RightArrow`. -/
theorem nnRight_spec (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (h : HasUniqueRightNN M_o M_n) (i : Fin N_o) :
    RightArrow M_o M_n i (nnRight M_o M_n h i) :=
  (h i).choose_spec.1

/-- Under `HasUniqueRightNN`, `i → j` holds if and only if `j = nnRight M_o M_n h i`. -/
theorem rightArrow_iff_eq_nnRight (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (h : HasUniqueRightNN M_o M_n) (i : Fin N_o) (j : Fin N_n) :
    RightArrow M_o M_n i j ↔ j = nnRight M_o M_n h i :=
  ⟨fun hj ↦ (h i).choose_spec.2 j hj, fun hj ↦ hj ▸ nnRight_spec M_o M_n h i⟩

/-! ### Arrow Neighbourhood Finsets -/

/-- Set `{ k_o ∈ M_o | k_o ← j_n }` of nearest neighbours of `j_n` in `M_o`. -/
noncomputable def leftInFinset (M_o : Mesh X N_o) (M_n : Mesh X N_n) (j : Fin N_n) :
    Finset (Fin N_o) := by
  classical exact Finset.univ.filter (fun k ↦ LeftArrow M_o M_n k j)

@[simp]
lemma mem_leftInFinset (M_o : Mesh X N_o) (M_n : Mesh X N_n) (k : Fin N_o) (j : Fin N_n) :
    k ∈ leftInFinset M_o M_n j ↔ LeftArrow M_o M_n k j := by
  classical simp [leftInFinset]

/-- Set `{ h_n ∈ M_n | k_o ← h_n }` of nodes in `M_n` whose nearest neighbour in `M_o` is `k_o`. -/
noncomputable def leftOutFinset (M_o : Mesh X N_o) (M_n : Mesh X N_n) (k : Fin N_o) :
    Finset (Fin N_n) := by
  classical exact Finset.univ.filter (fun h ↦ LeftArrow M_o M_n k h)

@[simp]
lemma mem_leftOutFinset (M_o : Mesh X N_o) (M_n : Mesh X N_n) (k : Fin N_o) (h : Fin N_n) :
    h ∈ leftOutFinset M_o M_n k ↔ LeftArrow M_o M_n k h := by
  classical simp [leftOutFinset]

/-- Set `{ k_o ∈ M_o | k_o → j_n }` of nodes in `M_o` whose nearest neighbour in `M_n` is `j_n`. -/
noncomputable def rightInFinset (M_o : Mesh X N_o) (M_n : Mesh X N_n) (j : Fin N_n) :
    Finset (Fin N_o) := by
  classical exact Finset.univ.filter (fun k ↦ RightArrow M_o M_n k j)

@[simp]
lemma mem_rightInFinset (M_o : Mesh X N_o) (M_n : Mesh X N_n) (k : Fin N_o) (j : Fin N_n) :
    k ∈ rightInFinset M_o M_n j ↔ RightArrow M_o M_n k j := by
  classical simp [rightInFinset]

/-- Set `{ h_n ∈ M_n | k_o → h_n }` of nearest neighbours of `k_o` in `M_n`. -/
noncomputable def rightOutFinset (M_o : Mesh X N_o) (M_n : Mesh X N_n) (k : Fin N_o) :
    Finset (Fin N_n) := by
  classical exact Finset.univ.filter (fun h ↦ RightArrow M_o M_n k h)

@[simp]
lemma mem_rightOutFinset (M_o : Mesh X N_o) (M_n : Mesh X N_n) (k : Fin N_o) (h : Fin N_n) :
    h ∈ rightOutFinset M_o M_n k ↔ RightArrow M_o M_n k h := by
  classical simp [rightOutFinset]

/-- Set `{ k_o ∈ M_o | k_o ⇿ j_n }` of nodes in `M_o` linked to `j_n` by either arrow. -/
noncomputable def eitherLeftFinset (M_o : Mesh X N_o) (M_n : Mesh X N_n) (j : Fin N_n) :
    Finset (Fin N_o) := by
  classical exact Finset.univ.filter (fun k ↦ EitherArrow M_o M_n k j)

@[simp]
lemma mem_eitherLeftFinset (M_o : Mesh X N_o) (M_n : Mesh X N_n) (k : Fin N_o) (j : Fin N_n) :
    k ∈ eitherLeftFinset M_o M_n j ↔ EitherArrow M_o M_n k j := by
  classical simp [eitherLeftFinset]

/-- Set `{ h_n ∈ M_n | k_o ⇿ h_n }` of nodes in `M_n` linked to `k_o` by either arrow. -/
noncomputable def eitherRightFinset (M_o : Mesh X N_o) (M_n : Mesh X N_n) (k : Fin N_o) :
    Finset (Fin N_n) := by
  classical exact Finset.univ.filter (fun h ↦ EitherArrow M_o M_n k h)

@[simp]
lemma mem_eitherRightFinset (M_o : Mesh X N_o) (M_n : Mesh X N_n) (k : Fin N_o) (h : Fin N_n) :
    h ∈ eitherRightFinset M_o M_n k ↔ EitherArrow M_o M_n k h := by
  classical simp [eitherRightFinset]

theorem leftInFinset_nonempty [NeZero N_o] (M_o : Mesh X N_o) (M_n : Mesh X N_n) (j : Fin N_n) :
    (leftInFinset M_o M_n j).Nonempty := by
  obtain ⟨k, hk⟩ := exists_isNearestIn M_o (M_n.pos j)
  exact ⟨k, (mem_leftInFinset M_o M_n k j).mpr hk⟩

theorem rightOutFinset_nonempty [NeZero N_n] (M_o : Mesh X N_o) (M_n : Mesh X N_n) (k : Fin N_o) :
    (rightOutFinset M_o M_n k).Nonempty := by
  obtain ⟨h, hh⟩ := exists_isNearestIn M_n (M_o.pos k)
  exact ⟨h, (mem_rightOutFinset M_o M_n k h).mpr hh⟩

theorem eitherLeftFinset_nonempty [NeZero N_o] (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (j : Fin N_n) : (eitherLeftFinset M_o M_n j).Nonempty := by
  obtain ⟨k, hk⟩ := leftInFinset_nonempty M_o M_n j
  exact ⟨k, (mem_eitherLeftFinset M_o M_n k j).mpr (Or.inl ((mem_leftInFinset M_o M_n k j).mp hk))⟩

theorem eitherRightFinset_nonempty [NeZero N_n] (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (k : Fin N_o) : (eitherRightFinset M_o M_n k).Nonempty := by
  obtain ⟨h, hh⟩ := rightOutFinset_nonempty M_o M_n k
  exact ⟨h, (mem_eitherRightFinset M_o M_n k h).mpr
    (Or.inr ((mem_rightOutFinset M_o M_n k h).mp hh))⟩

theorem card_eitherLeftFinset_pos [NeZero N_o] (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (j : Fin N_n) : 0 < (eitherLeftFinset M_o M_n j).card :=
  Finset.card_pos.mpr (eitherLeftFinset_nonempty M_o M_n j)

theorem card_eitherRightFinset_pos [NeZero N_n] (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (k : Fin N_o) : 0 < (eitherRightFinset M_o M_n k).card :=
  Finset.card_pos.mpr (eitherRightFinset_nonempty M_o M_n k)

@[simp]
lemma eitherLeftFinset_self (M : Mesh X N) (j : Fin N) :
    eitherLeftFinset M M j = {j} := by
  ext k; simp

@[simp]
lemma eitherRightFinset_self (M : Mesh X N) (k : Fin N) :
    eitherRightFinset M M k = {k} := by
  ext h; simp [eq_comm]

lemma leftInFinset_eq_singleton (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (h : HasUniqueLeftNN M_o M_n) (j : Fin N_n) :
    leftInFinset M_o M_n j = {nnLeft M_o M_n h j} := by
  ext k
  simp [leftArrow_iff_eq_nnLeft M_o M_n h]

lemma rightOutFinset_eq_singleton (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (h : HasUniqueRightNN M_o M_n) (k : Fin N_o) :
    rightOutFinset M_o M_n k = {nnRight M_o M_n h k} := by
  ext j
  simp [rightArrow_iff_eq_nnRight M_o M_n h]

/-! ### Expansive and Agglomerative Transform Conditions -/

/-- The transform `M_o → M_n` is expansive if every rightward arrow `i_o → j_n` also satisfies
`i_o ← j_n`. -/
def IsExpansive (M_o : Mesh X N_o) (M_n : Mesh X N_n) : Prop :=
  ∀ (i : Fin N_o) (j : Fin N_n), RightArrow M_o M_n i j → LeftArrow M_o M_n i j

lemma isExpansive_iff (M_o : Mesh X N_o) (M_n : Mesh X N_n) :
    IsExpansive M_o M_n ↔
      ∀ (i : Fin N_o) (j : Fin N_n), RightArrow M_o M_n i j → LeftArrow M_o M_n i j := by rfl

/-- The transform `M_o → M_n` is agglomerative if every leftward arrow `i_o ← j_n` also satisfies
`i_o → j_n`. -/
def IsAgglomerative (M_o : Mesh X N_o) (M_n : Mesh X N_n) : Prop :=
  ∀ (i : Fin N_o) (j : Fin N_n), LeftArrow M_o M_n i j → RightArrow M_o M_n i j

lemma isAgglomerative_iff (M_o : Mesh X N_o) (M_n : Mesh X N_n) :
    IsAgglomerative M_o M_n ↔
      ∀ (i : Fin N_o) (j : Fin N_n), LeftArrow M_o M_n i j → RightArrow M_o M_n i j := by rfl

/-- Duality between expansive and agglomerative transforms: `M_o → M_n` is expansive if and only
if the reverse transform `M_n → M_o` is agglomerative. -/
theorem isExpansive_iff_isAgglomerative_swap (M_o : Mesh X N_o) (M_n : Mesh X N_n) :
    IsExpansive M_o M_n ↔ IsAgglomerative M_n M_o := by
  constructor
  · intro hexp j i hji
    exact hexp i j hji
  · intro hagg i j hij
    exact hagg j i hij

theorem leftOutFinset_nonempty_of_expansive [NeZero N_n] {M_o : Mesh X N_o} {M_n : Mesh X N_n}
    (hexp : IsExpansive M_o M_n) (k : Fin N_o) :
    (leftOutFinset M_o M_n k).Nonempty := by
  obtain ⟨h, hh⟩ := rightOutFinset_nonempty M_o M_n k
  exact ⟨h, (mem_leftOutFinset M_o M_n k h).mpr (hexp k h ((mem_rightOutFinset M_o M_n k h).mp hh))⟩

theorem rightInFinset_nonempty_of_agglomerative [NeZero N_o] {M_o : Mesh X N_o} {M_n : Mesh X N_n}
    (hagg : IsAgglomerative M_o M_n) (j : Fin N_n) :
    (rightInFinset M_o M_n j).Nonempty := by
  obtain ⟨k, hk⟩ := leftInFinset_nonempty M_o M_n j
  exact ⟨k, (mem_rightInFinset M_o M_n k j).mpr (hagg k j ((mem_leftInFinset M_o M_n k j).mp hk))⟩

end NearestNeighbour

/-! ### GFN Weight and Bias Transforms -/

section GFNTransforms

variable {X : Type*} [MetricSpace X] {N N_o N_n L : ℕ}

/-- General GFN transform of encoder weight matrix `W^e` from `M_o` to `M_n`. -/
noncomputable def gfnEncWeight (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (W_e : Matrix (Fin L) (Fin N_o) ℝ) : Matrix (Fin L) (Fin N_n) ℝ :=
  Matrix.of fun i j ↦
    ∑ k ∈ eitherLeftFinset M_o M_n j,
      W_e i k / ((eitherRightFinset M_o M_n k).card : ℝ)

lemma gfnEncWeight_apply (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (W_e : Matrix (Fin L) (Fin N_o) ℝ) (i : Fin L) (j : Fin N_n) :
    gfnEncWeight M_o M_n W_e i j =
      ∑ k ∈ eitherLeftFinset M_o M_n j,
        W_e i k / ((eitherRightFinset M_o M_n k).card : ℝ) := by rfl

/-- General GFN transform of the first encoder `AffineLayer` from `M_o` to `M_n`
(encoder biases are unchanged). -/
noncomputable def gfnEncLayer (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (enc : AffineLayer N_o L) : AffineLayer N_n L :=
  ⟨gfnEncWeight M_o M_n enc.weight, enc.bias⟩

@[simp]
lemma gfnEncLayer_weight (M_o : Mesh X N_o) (M_n : Mesh X N_n) (enc : AffineLayer N_o L) :
    (gfnEncLayer M_o M_n enc).weight = gfnEncWeight M_o M_n enc.weight := by rfl

@[simp]
lemma gfnEncLayer_bias (M_o : Mesh X N_o) (M_n : Mesh X N_n) (enc : AffineLayer N_o L) :
    (gfnEncLayer M_o M_n enc).bias = enc.bias := by rfl

/-- General GFN transform of decoder weight matrix `W^d` from `M_o` to `M_n`. -/
noncomputable def gfnDecWeight (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (W_d : Matrix (Fin N_o) (Fin L) ℝ) : Matrix (Fin N_n) (Fin L) ℝ :=
  Matrix.of fun i j ↦
    (∑ k ∈ eitherLeftFinset M_o M_n i, W_d k j) / ((eitherLeftFinset M_o M_n i).card : ℝ)

lemma gfnDecWeight_apply (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (W_d : Matrix (Fin N_o) (Fin L) ℝ) (i : Fin N_n) (j : Fin L) :
    gfnDecWeight M_o M_n W_d i j =
      (∑ k ∈ eitherLeftFinset M_o M_n i, W_d k j) / ((eitherLeftFinset M_o M_n i).card : ℝ) := by
  rfl

/-- General GFN transform of decoder bias vector `b^d` from `M_o` to `M_n`. -/
noncomputable def gfnDecBias (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (b_d : Fin N_o → ℝ) : Fin N_n → ℝ :=
  fun i ↦
    (∑ k ∈ eitherLeftFinset M_o M_n i, b_d k) / ((eitherLeftFinset M_o M_n i).card : ℝ)

lemma gfnDecBias_apply (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (b_d : Fin N_o → ℝ) (i : Fin N_n) :
    gfnDecBias M_o M_n b_d i =
      (∑ k ∈ eitherLeftFinset M_o M_n i, b_d k) / ((eitherLeftFinset M_o M_n i).card : ℝ) := by
  rfl

/-- General GFN transform of the final decoder `AffineLayer` from `M_o` to `M_n`. -/
noncomputable def gfnDecLayer (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (dec : AffineLayer L N_o) : AffineLayer L N_n :=
  ⟨gfnDecWeight M_o M_n dec.weight, gfnDecBias M_o M_n dec.bias⟩

@[simp]
lemma gfnDecLayer_weight (M_o : Mesh X N_o) (M_n : Mesh X N_n) (dec : AffineLayer L N_o) :
    (gfnDecLayer M_o M_n dec).weight = gfnDecWeight M_o M_n dec.weight := by rfl

@[simp]
lemma gfnDecLayer_bias (M_o : Mesh X N_o) (M_n : Mesh X N_n) (dec : AffineLayer L N_o) :
    (gfnDecLayer M_o M_n dec).bias = gfnDecBias M_o M_n dec.bias := by rfl

/-- Transforming encoder weights from a mesh `M` to itself leaves them unchanged. -/
@[simp]
theorem gfnEncWeight_self (M : Mesh X N) (W_e : Matrix (Fin L) (Fin N) ℝ) :
    gfnEncWeight M M W_e = W_e := by
  ext i j
  simp [gfnEncWeight_apply]

/-- Transforming an encoder layer from a mesh `M` to itself is the identity. -/
@[simp]
theorem gfnEncLayer_self (M : Mesh X N) (enc : AffineLayer N L) :
    gfnEncLayer M M enc = enc := by
  ext i j <;> simp

/-- Transforming decoder weights from a mesh `M` to itself leaves them unchanged. -/
@[simp]
theorem gfnDecWeight_self (M : Mesh X N) (W_d : Matrix (Fin N) (Fin L) ℝ) :
    gfnDecWeight M M W_d = W_d := by
  ext i j
  simp [gfnDecWeight_apply]

/-- Transforming decoder biases from a mesh `M` to itself leaves them unchanged. -/
@[simp]
theorem gfnDecBias_self (M : Mesh X N) (b_d : Fin N → ℝ) :
    gfnDecBias M M b_d = b_d := by
  ext i
  simp [gfnDecBias_apply]

/-- Transforming a decoder layer from a mesh `M` to itself is the identity. -/
@[simp]
theorem gfnDecLayer_self (M : Mesh X N) (dec : AffineLayer L N) :
    gfnDecLayer M M dec = dec := by
  ext i j <;> simp

/-- Simplified expansive encoder weight formula (`eq:gfn_exp`). -/
noncomputable def expansiveEncWeight (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (h : HasUniqueLeftNN M_o M_n) (W_e : Matrix (Fin L) (Fin N_o) ℝ) :
    Matrix (Fin L) (Fin N_n) ℝ :=
  Matrix.of fun i j ↦
    W_e i (nnLeft M_o M_n h j) / ((leftOutFinset M_o M_n (nnLeft M_o M_n h j)).card : ℝ)

lemma expansiveEncWeight_apply (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (h : HasUniqueLeftNN M_o M_n) (W_e : Matrix (Fin L) (Fin N_o) ℝ)
    (i : Fin L) (j : Fin N_n) :
    expansiveEncWeight M_o M_n h W_e i j =
      W_e i (nnLeft M_o M_n h j) /
        ((leftOutFinset M_o M_n (nnLeft M_o M_n h j)).card : ℝ) := by rfl

/-- Simplified expansive encoder layer transform. -/
noncomputable def expansiveEncLayer (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (h : HasUniqueLeftNN M_o M_n) (enc : AffineLayer N_o L) : AffineLayer N_n L :=
  ⟨expansiveEncWeight M_o M_n h enc.weight, enc.bias⟩

@[simp]
lemma expansiveEncLayer_weight (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (h : HasUniqueLeftNN M_o M_n) (enc : AffineLayer N_o L) :
    (expansiveEncLayer M_o M_n h enc).weight = expansiveEncWeight M_o M_n h enc.weight := by rfl

@[simp]
lemma expansiveEncLayer_bias (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (h : HasUniqueLeftNN M_o M_n) (enc : AffineLayer N_o L) :
    (expansiveEncLayer M_o M_n h enc).bias = enc.bias := by rfl

/-- Simplified expansive decoder weight formula (`eq:gfn_exp`). -/
noncomputable def expansiveDecWeight (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (h : HasUniqueLeftNN M_o M_n) (W_d : Matrix (Fin N_o) (Fin L) ℝ) :
    Matrix (Fin N_n) (Fin L) ℝ :=
  Matrix.of fun i j ↦ W_d (nnLeft M_o M_n h i) j

lemma expansiveDecWeight_apply (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (h : HasUniqueLeftNN M_o M_n) (W_d : Matrix (Fin N_o) (Fin L) ℝ)
    (i : Fin N_n) (j : Fin L) :
    expansiveDecWeight M_o M_n h W_d i j = W_d (nnLeft M_o M_n h i) j := by rfl

/-- Simplified expansive decoder bias formula (`eq:gfn_exp`). -/
noncomputable def expansiveDecBias (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (h : HasUniqueLeftNN M_o M_n) (b_d : Fin N_o → ℝ) : Fin N_n → ℝ :=
  fun i ↦ b_d (nnLeft M_o M_n h i)

lemma expansiveDecBias_apply (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (h : HasUniqueLeftNN M_o M_n) (b_d : Fin N_o → ℝ) (i : Fin N_n) :
    expansiveDecBias M_o M_n h b_d i = b_d (nnLeft M_o M_n h i) := by rfl

/-- Simplified expansive decoder layer transform. -/
noncomputable def expansiveDecLayer (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (h : HasUniqueLeftNN M_o M_n) (dec : AffineLayer L N_o) : AffineLayer L N_n :=
  ⟨expansiveDecWeight M_o M_n h dec.weight, expansiveDecBias M_o M_n h dec.bias⟩

@[simp]
lemma expansiveDecLayer_weight (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (h : HasUniqueLeftNN M_o M_n) (dec : AffineLayer L N_o) :
    (expansiveDecLayer M_o M_n h dec).weight = expansiveDecWeight M_o M_n h dec.weight := by rfl

@[simp]
lemma expansiveDecLayer_bias (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (h : HasUniqueLeftNN M_o M_n) (dec : AffineLayer L N_o) :
    (expansiveDecLayer M_o M_n h dec).bias = expansiveDecBias M_o M_n h dec.bias := by rfl

/-- Simplified agglomerative encoder weight formula (`eq:gfn_agg`). -/
noncomputable def agglomerativeEncWeight (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (W_e : Matrix (Fin L) (Fin N_o) ℝ) : Matrix (Fin L) (Fin N_n) ℝ :=
  Matrix.of fun i j ↦ ∑ k ∈ rightInFinset M_o M_n j, W_e i k

lemma agglomerativeEncWeight_apply (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (W_e : Matrix (Fin L) (Fin N_o) ℝ) (i : Fin L) (j : Fin N_n) :
    agglomerativeEncWeight M_o M_n W_e i j = ∑ k ∈ rightInFinset M_o M_n j, W_e i k := by rfl

/-- Simplified agglomerative encoder layer transform. -/
noncomputable def agglomerativeEncLayer (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (enc : AffineLayer N_o L) : AffineLayer N_n L :=
  ⟨agglomerativeEncWeight M_o M_n enc.weight, enc.bias⟩

@[simp]
lemma agglomerativeEncLayer_weight (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (enc : AffineLayer N_o L) :
    (agglomerativeEncLayer M_o M_n enc).weight = agglomerativeEncWeight M_o M_n enc.weight := by
  rfl

@[simp]
lemma agglomerativeEncLayer_bias (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (enc : AffineLayer N_o L) :
    (agglomerativeEncLayer M_o M_n enc).bias = enc.bias := by rfl

/-- Simplified agglomerative decoder weight formula (`eq:gfn_agg`). -/
noncomputable def agglomerativeDecWeight (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (W_d : Matrix (Fin N_o) (Fin L) ℝ) : Matrix (Fin N_n) (Fin L) ℝ :=
  Matrix.of fun i j ↦
    (∑ k ∈ rightInFinset M_o M_n i, W_d k j) / ((rightInFinset M_o M_n i).card : ℝ)

lemma agglomerativeDecWeight_apply (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (W_d : Matrix (Fin N_o) (Fin L) ℝ) (i : Fin N_n) (j : Fin L) :
    agglomerativeDecWeight M_o M_n W_d i j =
      (∑ k ∈ rightInFinset M_o M_n i, W_d k j) / ((rightInFinset M_o M_n i).card : ℝ) := by rfl

/-- Simplified agglomerative decoder bias formula (`eq:gfn_agg`). -/
noncomputable def agglomerativeDecBias (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (b_d : Fin N_o → ℝ) : Fin N_n → ℝ :=
  fun i ↦
    (∑ k ∈ rightInFinset M_o M_n i, b_d k) / ((rightInFinset M_o M_n i).card : ℝ)

lemma agglomerativeDecBias_apply (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (b_d : Fin N_o → ℝ) (i : Fin N_n) :
    agglomerativeDecBias M_o M_n b_d i =
      (∑ k ∈ rightInFinset M_o M_n i, b_d k) / ((rightInFinset M_o M_n i).card : ℝ) := by rfl

/-- Simplified agglomerative decoder layer transform. -/
noncomputable def agglomerativeDecLayer (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (dec : AffineLayer L N_o) : AffineLayer L N_n :=
  ⟨agglomerativeDecWeight M_o M_n dec.weight, agglomerativeDecBias M_o M_n dec.bias⟩

@[simp]
lemma agglomerativeDecLayer_weight (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (dec : AffineLayer L N_o) :
    (agglomerativeDecLayer M_o M_n dec).weight = agglomerativeDecWeight M_o M_n dec.weight := by
  rfl

@[simp]
lemma agglomerativeDecLayer_bias (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (dec : AffineLayer L N_o) :
    (agglomerativeDecLayer M_o M_n dec).bias = agglomerativeDecBias M_o M_n dec.bias := by rfl

end GFNTransforms

end Papers.arxiv_2406_03569
