module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giusy Monzillo, Safet Penić, "On
   combinatorial structure and algebraic characterizations of distance-regular digraphs",
   arXiv:2404.03910, https://arxiv.org/abs/2404.03910. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.AssociationScheme.BoseMesner
public import PaperLib.Combinatorics.Digraph.Metric
public import PaperLib.Combinatorics.Digraph.WalkCounting
public import Mathlib.Algebra.Polynomial.AlgebraMap

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Combinatorial Spheres, Distance Matrices, and Distance-Regular Digraph Definitions

Foundational objects, combinatorial partitions, algebraic distance-matrix spaces, and concrete
non-symmetric witnesses formalized under standard Lean axioms for Giusy Monzillo and Safet
Penić, *On combinatorial structure and algebraic characterizations of distance-regular digraphs*
(`arXiv:2404.03910`).

## Main declarations

* **Directed spheres, distance matrices, adjacency algebra, and distance span**:
  `outSphere`, `inSphere`, `outSphereFinset`, `inSphereFinset`, `distMatrix`, `distMatrixFam`,
  `distRelFam`, `adjAlgebra`, `distSpan`, together with sphere partition laws, product
  intersection-cardinality identities, linear independence of `(distMatrixFam G)`, and
  `finrank_distSpan`.
* **Equitable partitions and distance-regularity predicates**:
  `IsDigraphEquitablePartition`, `IsDistanceFaithfulPartition`, `IsDistanceRegularAround`,
  `IsDistanceRegularDigraph`, `isDistanceRegularDigraph_iff_uniform_params`,
  `IsDistanceRegularDigraph.ecc_eq_diam`, `isRegularOfDegree_sum_of_equitable_outSphere`,
  `isRegularOfDegree_dOut_zero_one_of_equitable_outSphere`,
  `IsDistanceRegularDigraph.exists_isRegularOfDegree`, `IsDamerellDistanceRegular`,
  `IsWeaklyDistanceRegularCFG`, `twoWayDistSet`, `twoWayDistZero`, `twoWayRel`,
  `IsWeaklyDistanceRegularWS`, and `IsPPolynomialOrdering`.
* **Concrete non-symmetric distance-regular digraph on six vertices**:
  `figOneDigraph`, `figOneDigraph_isLoopless`, `figOneDigraph_isStronglyConnected`,
  `figOneDigraph_isRegularOfDegree_two`, `figOneDigraph_diam_eq_three`,
  `figOneDigraph_outSphere_zero`, `figOneDigraph_outSphere_one`, `figOneDigraph_outSphere_two`,
  `figOneDigraph_outSphere_three`, `figOneDigraph_transpose_adjMatrix`, `figOneDigraph_not_symm`,
  and `figOneDigraph_isDistanceRegularDigraph`.

## Source correspondence

* Section 1 (Introduction, lines 370–460): `outSphere`, `inSphere`, `adjAlgebra`,
  `IsDamerellDistanceRegular` (`({\sc Dam})`), `IsWeaklyDistanceRegularCFG`,
  `twoWayDistSet`, `twoWayRel`, `IsWeaklyDistanceRegularWS`.
* Figure 1 (`\label{2f}`, lines 483–552): `figOneDigraph` and its metric, spectral-transpose, and
  distance-regularity theorems.
* Section 2.1 (lines 622–644): `IsDigraphEquitablePartition`, `IsDistanceFaithfulPartition`.
* Section 2.2 & Notation 2.10 (`\label{dC}`, lines 700–710, 935–942): `distMatrix`,
  `distMatrixFam`, `distRelFam`, `distSpan`.
* Section 2.3 (lines 880–890): `IsPPolynomialOrdering`.
* Section 2.4 (`\label{zm}`, lines 952–980): `IsWeaklyDistanceRegularCFG`,
  `IsDamerellDistanceRegular`.
* Section 4, Definition 4.3 (`\label{jA}`, lines 1373–1402) and Definition 4.4 (`\label{dD}`,
  lines 1488–1514): `IsDistanceRegularAround`, `IsDistanceRegularDigraph`,
  `isDistanceRegularDigraph_iff_uniform_params`, eccentricity constancy, and regularity.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function Set
open scoped Matrix Polynomial

namespace Papers.arxiv_2404_03910

/-! ### Core Directed Spheres, Distance Matrices, Adjacency Algebra, and Distance Span -/

section SpheresAndDistanceMatrices

variable {X : Type*}

/-- The $i$-th out-sphere $\Gamma_i^{\rightarrow}(x) = \{z \in X \mid \partial(x, z) = i\}$ around
a vertex $x$ in a digraph $G$. -/
def outSphere (G : Digraph X) (i : ℕ) (x : X) : Set X :=
  {z : X | G.dist x z = i}

/-- Definitional unfolding of `outSphere`. -/
lemma outSphere_def (G : Digraph X) (i : ℕ) (x : X) :
    outSphere G i x = {z : X | G.dist x z = i} := rfl

/-- Membership characterization for `outSphere`. -/
@[simp, grind =] theorem mem_outSphere_iff {G : Digraph X} {i : ℕ} {x z : X} :
    z ∈ outSphere G i x ↔ G.dist x z = i := Iff.rfl

/-- The $i$-th in-sphere $\Gamma_i^{\leftarrow}(x) = \{z \in X \mid \partial(z, x) = i\}$ around
a vertex $x$ in a digraph $G$. -/
def inSphere (G : Digraph X) (i : ℕ) (x : X) : Set X :=
  {z : X | G.dist z x = i}

/-- Definitional unfolding of `inSphere`. -/
lemma inSphere_def (G : Digraph X) (i : ℕ) (x : X) :
    inSphere G i x = {z : X | G.dist z x = i} := rfl

/-- Membership characterization for `inSphere`. -/
@[simp, grind =] theorem mem_inSphere_iff {G : Digraph X} {i : ℕ} {x z : X} :
    z ∈ inSphere G i x ↔ G.dist z x = i := Iff.rfl

/-- Finite-set version of `outSphere` on a finite vertex type `X`. -/
noncomputable def outSphereFinset [Fintype X] (G : Digraph X) (i : ℕ) (x : X) : Finset X :=
  Finset.univ.filter fun z ↦ G.dist x z = i

/-- Definitional unfolding of `outSphereFinset`. -/
lemma outSphereFinset_def [Fintype X] (G : Digraph X) (i : ℕ) (x : X) :
    outSphereFinset G i x = Finset.univ.filter (fun z ↦ G.dist x z = i) := rfl

/-- Membership characterization for `outSphereFinset`. -/
@[simp, grind =] theorem mem_outSphereFinset_iff [Fintype X] {G : Digraph X} {i : ℕ} {x z : X} :
    z ∈ outSphereFinset G i x ↔ G.dist x z = i := by
  simp [outSphereFinset_def]

/-- Coercing `outSphereFinset G i x` to `Set X` recovers `outSphere G i x`. -/
@[simp] theorem coe_outSphereFinset [Fintype X] (G : Digraph X) (i : ℕ) (x : X) :
    (outSphereFinset G i x : Set X) = outSphere G i x := by
  ext z; simp

/-- The cardinality of `outSphereFinset G i x` equals `Nat.card ↥(outSphere G i x)`. -/
@[simp] theorem card_outSphereFinset [Fintype X] (G : Digraph X) (i : ℕ) (x : X) :
    #(outSphereFinset G i x) = Nat.card ↥(outSphere G i x) := by
  rw [← Set.ncard_coe_finset, coe_outSphereFinset, Nat.card_coe_set_eq]

/-- Finite-set version of `inSphere` on a finite vertex type `X`. -/
noncomputable def inSphereFinset [Fintype X] (G : Digraph X) (i : ℕ) (x : X) : Finset X :=
  Finset.univ.filter fun z ↦ G.dist z x = i

/-- Definitional unfolding of `inSphereFinset`. -/
lemma inSphereFinset_def [Fintype X] (G : Digraph X) (i : ℕ) (x : X) :
    inSphereFinset G i x = Finset.univ.filter (fun z ↦ G.dist z x = i) := rfl

/-- Membership characterization for `inSphereFinset`. -/
@[simp, grind =] theorem mem_inSphereFinset_iff [Fintype X] {G : Digraph X} {i : ℕ} {x z : X} :
    z ∈ inSphereFinset G i x ↔ G.dist z x = i := by
  simp [inSphereFinset_def]

/-- Coercing `inSphereFinset G i x` to `Set X` recovers `inSphere G i x`. -/
@[simp] theorem coe_inSphereFinset [Fintype X] (G : Digraph X) (i : ℕ) (x : X) :
    (inSphereFinset G i x : Set X) = inSphere G i x := by
  ext z; simp

/-- The cardinality of `inSphereFinset G i x` equals `Nat.card ↥(inSphere G i x)`. -/
@[simp] theorem card_inSphereFinset [Fintype X] (G : Digraph X) (i : ℕ) (x : X) :
    #(inSphereFinset G i x) = Nat.card ↥(inSphere G i x) := by
  rw [← Set.ncard_coe_finset, coe_inSphereFinset, Nat.card_coe_set_eq]

/-- The $i$-th in-sphere of $G$ around $x$ equals the $i$-th out-sphere of the converse digraph
`G.reverse` around $x$. -/
theorem inSphere_eq_outSphere_reverse (G : Digraph X) (i : ℕ) (x : X) :
    inSphere G i x = outSphere G.reverse i x := by
  ext z; simp [G.dist_reverse x z]

/-- The $i$-th in-sphere of `G.reverse` around $x$ equals `outSphere G i x`. -/
theorem inSphere_reverse (G : Digraph X) (i : ℕ) (x : X) :
    inSphere G.reverse i x = outSphere G i x := by
  rw [inSphere_eq_outSphere_reverse, Digraph.reverse_reverse]

/-- In a strongly connected digraph, the $0$-th out-sphere around $x$ is `{x}`. -/
theorem outSphere_zero {G : Digraph X} (hG : G.IsStronglyConnected) (x : X) :
    outSphere G 0 x = {x} := by
  ext z; simp [hG.dist_eq_zero_iff, eq_comm]

/-- In a strongly connected digraph, the $0$-th in-sphere around $x$ is `{x}`. -/
theorem inSphere_zero {G : Digraph X} (hG : G.IsStronglyConnected) (x : X) :
    inSphere G 0 x = {x} := by
  ext z; simp [hG.dist_eq_zero_iff]

/-- In a loopless strongly connected digraph, the $1$-st out-sphere around $x$ equals
`G.outNeighborSet x`. -/
theorem outSphere_one {G : Digraph X} (hloop : G.IsLoopless) (hG : G.IsStronglyConnected)
    (x : X) : outSphere G 1 x = G.outNeighborSet x := by
  ext z
  simp only [mem_outSphere_iff, hG.dist_eq_one_iff, Digraph.mem_outNeighborSet_iff]
  exact ⟨And.left, fun h ↦ ⟨h, hloop.ne_of_adj h⟩⟩

/-- In a loopless strongly connected digraph, the $1$-st in-sphere around $x$ equals
`G.inNeighborSet x`. -/
theorem inSphere_one {G : Digraph X} (hloop : G.IsLoopless) (hG : G.IsStronglyConnected)
    (x : X) : inSphere G 1 x = G.inNeighborSet x := by
  ext z
  simp only [mem_inSphere_iff, hG.dist_eq_one_iff, Digraph.mem_inNeighborSet_iff]
  exact ⟨And.left, fun h ↦ ⟨h, hloop.ne_of_adj h⟩⟩

/-- In a finite strongly connected digraph, `outSphere G i x` is empty whenever `G.diam < i`. -/
theorem outSphere_eq_empty_of_gt_diam [Finite X] {G : Digraph X} (hG : G.IsStronglyConnected)
    {i : ℕ} (hi : G.diam < i) (x : X) : outSphere G i x = ∅ := by
  ext z
  simp only [mem_outSphere_iff, Set.mem_empty_iff_false, iff_false]
  exact ((hG.dist_le_diam x z).trans_lt hi).ne

/-- In a finite strongly connected digraph, `inSphere G i x` is empty whenever `G.diam < i`. -/
theorem inSphere_eq_empty_of_gt_diam [Finite X] {G : Digraph X} (hG : G.IsStronglyConnected)
    {i : ℕ} (hi : G.diam < i) (x : X) : inSphere G i x = ∅ := by
  ext z
  simp only [mem_inSphere_iff, Set.mem_empty_iff_false, iff_false]
  exact ((hG.dist_le_diam z x).trans_lt hi).ne

/-- Out-spheres of distinct radii around the same vertex $x$ are pairwise disjoint. -/
theorem pairwise_disjoint_outSphere (G : Digraph X) (x : X) :
    Pairwise (Disjoint on fun i : ℕ ↦ outSphere G i x) :=
  fun _ _ hij ↦ Set.disjoint_left.mpr fun _ hzi hzj ↦ hij (hzi.symm.trans hzj)

/-- In-spheres of distinct radii around the same vertex $x$ are pairwise disjoint. -/
theorem pairwise_disjoint_inSphere (G : Digraph X) (x : X) :
    Pairwise (Disjoint on fun i : ℕ ↦ inSphere G i x) :=
  fun _ _ hij ↦ Set.disjoint_left.mpr fun _ hzi hzj ↦ hij (hzi.symm.trans hzj)

/-- In a finite strongly connected digraph, the out-spheres of radii $0, \dots, D$ around $x$
cover `Set.univ`. -/
theorem iUnion_outSphere_eq_univ [Finite X] {G : Digraph X} (hG : G.IsStronglyConnected)
    (x : X) : (⋃ i : Fin (G.diam + 1), outSphere G i.1 x) = Set.univ := by
  ext z
  simp only [Set.mem_iUnion, mem_outSphere_iff, Set.mem_univ, iff_true]
  exact ⟨⟨G.dist x z, Nat.lt_succ_of_le (hG.dist_le_diam x z)⟩, rfl⟩

/-- In a finite strongly connected digraph, the in-spheres of radii $0, \dots, D$ around $x$
cover `Set.univ`. -/
theorem iUnion_inSphere_eq_univ [Finite X] {G : Digraph X} (hG : G.IsStronglyConnected)
    (x : X) : (⋃ i : Fin (G.diam + 1), inSphere G i.1 x) = Set.univ := by
  ext z
  simp only [Set.mem_iUnion, mem_inSphere_iff, Set.mem_univ, iff_true]
  exact ⟨⟨G.dist z x, Nat.lt_succ_of_le (hG.dist_le_diam z x)⟩, rfl⟩

/-- The complex distance-$i$ matrix $A_i \in \mathrm{Mat}_{X \times X}(\mathbb{C})$ of $G$, with
entry $(x, y)$ equal to $1$ if $\partial(x, y) = i$ and $0$ otherwise. -/
noncomputable def distMatrix (G : Digraph X) (i : ℕ) : Matrix X X ℂ :=
  Matrix.of fun x y ↦ if G.dist x y = i then 1 else 0

/-- Definitional unfolding of `distMatrix`. -/
lemma distMatrix_def (G : Digraph X) (i : ℕ) :
    distMatrix G i = Matrix.of fun x y ↦ if G.dist x y = i then 1 else 0 := rfl

/-- Entrywise evaluation of `distMatrix`. -/
@[simp, grind =] theorem distMatrix_apply (G : Digraph X) (i : ℕ) (x y : X) :
    distMatrix G i x y = if G.dist x y = i then 1 else 0 := rfl

/-- Entry `(x, y)` of `distMatrix G i` is `1` when `G.dist x y = i`. -/
theorem distMatrix_apply_of_dist_eq {G : Digraph X} {i : ℕ} {x y : X} (h : G.dist x y = i) :
    distMatrix G i x y = 1 := by
  simp [h]

/-- Entry `(x, y)` of `distMatrix G i` is `0` when `G.dist x y ≠ i`. -/
theorem distMatrix_apply_of_dist_ne {G : Digraph X} {i : ℕ} {x y : X} (h : G.dist x y ≠ i) :
    distMatrix G i x y = 0 := by
  simp [h]

/-- The indexed family $(A_0, \dots, A_D)$ of complex distance matrices of $G$. -/
noncomputable def distMatrixFam (G : Digraph X) : Fin (G.diam + 1) → Matrix X X ℂ :=
  fun i ↦ distMatrix G i.1

/-- Definitional unfolding of `distMatrixFam`. -/
lemma distMatrixFam_def (G : Digraph X) :
    distMatrixFam G = fun i : Fin (G.diam + 1) ↦ distMatrix G i.1 := rfl

/-- Evaluation of `distMatrixFam` at index `i`. -/
@[simp, grind =] theorem distMatrixFam_apply (G : Digraph X) (i : Fin (G.diam + 1)) :
    distMatrixFam G i = distMatrix G i.1 := rfl

/-- The indexed family $(R_0, \dots, R_D)$ of binary distance relations
$R_i = \{(x, y) \in X \times X \mid \partial(x, y) = i\}$ of $G$. -/
def distRelFam (G : Digraph X) : Fin (G.diam + 1) → Set (X × X) :=
  fun i ↦ {p | G.dist p.1 p.2 = i.1}

/-- Definitional unfolding of `distRelFam`. -/
lemma distRelFam_def (G : Digraph X) :
    distRelFam G = fun i : Fin (G.diam + 1) ↦ {p | G.dist p.1 p.2 = i.1} := rfl

/-- Membership characterization for `distRelFam`. -/
@[simp, grind =] theorem mem_distRelFam_iff {G : Digraph X} {i : Fin (G.diam + 1)} {p : X × X} :
    p ∈ distRelFam G i ↔ G.dist p.1 p.2 = i.1 := Iff.rfl

/-- In a strongly connected digraph, the distance-$0$ matrix $A_0$ is the identity matrix. -/
theorem distMatrix_zero [DecidableEq X] {G : Digraph X} (hG : G.IsStronglyConnected) :
    distMatrix G 0 = 1 := by
  ext x y; simp [Matrix.one_apply, hG.dist_eq_zero_iff]

/-- In a loopless strongly connected digraph, the distance-$1$ matrix $A_1$ equals the complex
adjacency matrix `G.adjMatrix ℂ`. -/
theorem distMatrix_one {G : Digraph X} (hloop : G.IsLoopless) (hG : G.IsStronglyConnected) :
    distMatrix G 1 = G.adjMatrix ℂ := by
  classical
  ext x y
  simp only [distMatrix_apply, Digraph.adjMatrix_apply, hG.dist_eq_one_iff]
  by_cases h : G.Adj x y
  · simp [h, hloop.ne_of_adj h]
  · simp [h]

/-- Every distance matrix `distMatrix G i` is a $\{0, 1\}$-matrix. -/
theorem isZeroOneMatrix_distMatrix (G : Digraph X) (i : ℕ) :
    AssociationScheme.IsZeroOneMatrix (distMatrix G i) :=
  fun x y ↦ by
    simp only [distMatrix_apply]
    split_ifs <;> simp

/-- Transposing `distMatrix G i` yields the distance-$i$ matrix of the converse digraph
`G.reverse`. -/
theorem transpose_distMatrix (G : Digraph X) (i : ℕ) :
    (distMatrix G i)ᵀ = distMatrix G.reverse i := by
  ext x y; simp [G.dist_reverse x y]

/-- Since `distMatrix G i` has $\{0, 1\}$ entries, its conjugate transpose agrees with its
transpose. -/
theorem conjTranspose_distMatrix (G : Digraph X) (i : ℕ) :
    (distMatrix G i)ᴴ = (distMatrix G i)ᵀ :=
  (isZeroOneMatrix_distMatrix G i).conjTranspose_eq_transpose

/-- The relation adjacency matrix of `distRelFam G i` over $\mathbb{C}$ equals
`distMatrixFam G i`. -/
theorem relAdjMatrix_distRelFam (G : Digraph X) (i : Fin (G.diam + 1)) :
    AssociationScheme.relAdjMatrix ℂ (distRelFam G i) = distMatrixFam G i := by
  ext x y
  by_cases h : G.dist x y = i.1 <;> simp [h]

/-- Extracting the $1$-entry relation of `distMatrixFam G i` recovers `distRelFam G i`. -/
theorem matrixRel_distMatrixFam (G : Digraph X) (i : Fin (G.diam + 1)) :
    AssociationScheme.matrixRel (distMatrixFam G i) = distRelFam G i := by
  rw [← relAdjMatrix_distRelFam, AssociationScheme.matrixRel_relAdjMatrix]

/-- In a finite strongly connected digraph, $\sum_{i=0}^D A_i = J_X$. -/
theorem sum_distMatrixFam [Finite X] {G : Digraph X} (hG : G.IsStronglyConnected) :
    ∑ i : Fin (G.diam + 1), distMatrixFam G i = AssociationScheme.allOnes X ℂ := by
  ext x y
  rw [Matrix.sum_apply, AssociationScheme.allOnes_apply]
  let k : Fin (G.diam + 1) := ⟨G.dist x y, Nat.lt_succ_of_le (hG.dist_le_diam x y)⟩
  rw [Finset.sum_eq_single k]
  · simp [k]
  · intro j _ hjk
    have hne : G.dist x y ≠ j.1 := fun heq ↦ hjk (Fin.ext heq.symm)
    simp [hne]
  · exact fun habs ↦ False.elim (habs (Finset.mem_univ k))

/-- In a finite nonempty strongly connected digraph, every integer $0 \le i \le D$ is realized as
`G.dist x y` for some pair of vertices $x, y \in X$. -/
theorem exists_dist_eq_of_le_diam [Finite X] [Nonempty X] {G : Digraph X}
    (hG : G.IsStronglyConnected) {i : ℕ} (hi : i ≤ G.diam) :
    ∃ x y : X, G.dist x y = i := by
  obtain ⟨x₀, hx₀⟩ := hG.exists_ecc_eq_diam
  obtain ⟨y, hy⟩ := hG.distLayer_nonempty_of_le_ecc (u := x₀) (hx₀.symm ▸ hi)
  exact ⟨x₀, y, (hG.mem_distLayer_iff_dist).mp hy⟩

/-- In a finite nonempty strongly connected digraph, every distance matrix `distMatrixFam G i`
($0 \le i \le D$) is nonzero. -/
theorem distMatrixFam_ne_zero [Finite X] [Nonempty X] {G : Digraph X}
    (hG : G.IsStronglyConnected) (i : Fin (G.diam + 1)) :
    distMatrixFam G i ≠ 0 := by
  obtain ⟨x, y, hxy⟩ := exists_dist_eq_of_le_diam hG (Nat.le_of_lt_succ i.2)
  intro h0
  have h1 : distMatrixFam G i x y = 1 := by simp [hxy]
  rw [h0, Matrix.zero_apply] at h1
  exact zero_ne_one h1

/-- In a finite nonempty strongly connected digraph, the distance matrices $A_0, \dots, A_D$ are
$\mathbb{C}$-linearly independent. -/
theorem linearIndependent_distMatrixFam [Finite X] [Nonempty X] {G : Digraph X}
    (hG : G.IsStronglyConnected) : LinearIndependent ℂ (distMatrixFam G) :=
  AssociationScheme.linearIndependent_of_sum_allOnes
    (fun i ↦ isZeroOneMatrix_distMatrix G i.1)
    (distMatrixFam_ne_zero hG)
    (sum_distMatrixFam hG)

/-- A strongly connected finite digraph on at least two vertices has positive diameter
`1 ≤ G.diam`. -/
theorem one_le_diam [Finite X] [Nontrivial X] {G : Digraph X} (hG : G.IsStronglyConnected) :
    1 ≤ G.diam := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  exact Nat.succ_le_of_lt ((hG.dist_pos_of_ne hxy).trans_le (hG.dist_le_diam x y))

/-- A strongly connected digraph on at least two vertices contains a directed cycle, so its
extended digirth is finite (`G.egirth ≠ ⊤`). -/
theorem egirth_ne_top [Nontrivial X] {G : Digraph X} (hG : G.IsStronglyConnected) :
    G.egirth ≠ ⊤ := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  obtain ⟨p, _, hp⟩ := hG.exists_isPath_length_eq_dist x y
  cases p with
  | nil => exact absurd hp.symm (hG.dist_pos_of_ne hxy).ne'
  | @cons u _ _ e =>
    have hle : G.egirth ≤ ((1 + G.dist y u : ℕ) : ℕ∞) := by
      simpa [hG.natCast_dist_eq_edist] using Digraph.egirth_le_one_add_edist_of_adj e.down
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle

/-- A loopless strongly connected digraph on at least two vertices has finite directed girth at
least $2$. -/
theorem two_le_girth [Nontrivial X] {G : Digraph X} (hloop : G.IsLoopless)
    (hG : G.IsStronglyConnected) : 2 ≤ G.egirth.toNat := by
  rw [← Nat.cast_le (α := ℕ∞), ENat.natCast_toNat (egirth_ne_top hG)]
  exact hloop.two_le_egirth

/-- Entry `(x, y)` of `distMatrix G i * distMatrix G j` counts vertices in
`outSphere G i x ∩ inSphere G j y`. -/
theorem mul_distMatrix_apply_eq_card [Fintype X] (G : Digraph X) (i j : ℕ) (x y : X) :
    (distMatrix G i * distMatrix G j) x y =
      (Nat.card ↥(outSphere G i x ∩ inSphere G j y) : ℂ) := by
  classical
  rw [AssociationScheme.mul_apply_eq_card_filter (isZeroOneMatrix_distMatrix G i)
      (isZeroOneMatrix_distMatrix G j), ← Fintype.card_eq_nat_card]
  exact congr_arg Nat.cast (Fintype.card_of_subtype _ fun z ↦ by simp [distMatrix_apply]).symm

/-- Entry `(x, y)` of `distMatrix G i * (distMatrix G j)ᵀ` counts vertices in
`outSphere G i x ∩ outSphere G j y`. -/
theorem distMatrix_mul_transpose_apply_eq_card [Fintype X] (G : Digraph X) (i j : ℕ) (x y : X) :
    (distMatrix G i * (distMatrix G j)ᵀ) x y =
      (Nat.card ↥(outSphere G i x ∩ outSphere G j y) : ℂ) := by
  classical
  rw [AssociationScheme.mul_apply_eq_card_filter (isZeroOneMatrix_distMatrix G i)
      (isZeroOneMatrix_distMatrix G j).transpose, ← Fintype.card_eq_nat_card]
  exact congr_arg Nat.cast (Fintype.card_of_subtype _ fun z ↦ by
    simp [Matrix.transpose_apply, distMatrix_apply]).symm

/-- Entry `(x, y)` of `(distMatrix G i)ᵀ * distMatrix G j` counts vertices in
`inSphere G i x ∩ inSphere G j y`. -/
theorem transpose_mul_distMatrix_apply_eq_card [Fintype X] (G : Digraph X) (i j : ℕ) (x y : X) :
    ((distMatrix G i)ᵀ * distMatrix G j) x y =
      (Nat.card ↥(inSphere G i x ∩ inSphere G j y) : ℂ) := by
  classical
  rw [AssociationScheme.mul_apply_eq_card_filter (isZeroOneMatrix_distMatrix G i).transpose
      (isZeroOneMatrix_distMatrix G j), ← Fintype.card_eq_nat_card]
  exact congr_arg Nat.cast (Fintype.card_of_subtype _ fun z ↦ by
    simp [Matrix.transpose_apply, distMatrix_apply]).symm

/-- The adjacency algebra $\mathcal{A} = \mathbb{C}[A]$ generated as a unital
$\mathbb{C}$-subalgebra of $\mathrm{Mat}_{X \times X}(\mathbb{C})$ by `G.adjMatrix ℂ`. -/
noncomputable def adjAlgebra [Fintype X] [DecidableEq X] (G : Digraph X) :
    Subalgebra ℂ (Matrix X X ℂ) :=
  Algebra.adjoin ℂ {G.adjMatrix ℂ}

/-- Definitional unfolding of `adjAlgebra`. -/
lemma adjAlgebra_def [Fintype X] [DecidableEq X] (G : Digraph X) :
    adjAlgebra G = Algebra.adjoin ℂ {G.adjMatrix ℂ} := rfl

/-- The adjacency matrix `G.adjMatrix ℂ` belongs to `adjAlgebra G`. -/
theorem adjMatrix_mem_adjAlgebra [Fintype X] [DecidableEq X] (G : Digraph X) :
    G.adjMatrix ℂ ∈ adjAlgebra G :=
  Algebra.self_mem_adjoin_singleton ℂ (G.adjMatrix ℂ)

/-- Membership in `adjAlgebra G` is equivalent to being a complex polynomial in `G.adjMatrix ℂ`. -/
@[simp, grind =] theorem mem_adjAlgebra_iff [Fintype X] [DecidableEq X] {G : Digraph X}
    {M : Matrix X X ℂ} :
    M ∈ adjAlgebra G ↔ ∃ p : ℂ[X], Polynomial.aeval (G.adjMatrix ℂ) p = M := by
  rw [adjAlgebra_def, Algebra.adjoin_singleton_eq_range_aeval, AlgHom.mem_range]

/-- Every two matrices in `adjAlgebra G` commute. -/
theorem adjAlgebra_comm [Fintype X] [DecidableEq X] (G : Digraph X) {M N : Matrix X X ℂ}
    (hM : M ∈ adjAlgebra G) (hN : N ∈ adjAlgebra G) : M * N = N * M := by
  obtain ⟨p, rfl⟩ := mem_adjAlgebra_iff.mp hM
  obtain ⟨q, rfl⟩ := mem_adjAlgebra_iff.mp hN
  rw [← map_mul, mul_comm, map_mul]

/-- The $\mathbb{C}$-linear span $\mathrm{span}_{\mathbb{C}}\{A_0, \dots, A_D\}$ of the distance
matrices of $G$. -/
noncomputable def distSpan (G : Digraph X) : Submodule ℂ (Matrix X X ℂ) :=
  Submodule.span ℂ (Set.range (distMatrixFam G))

/-- Definitional unfolding of `distSpan`. -/
lemma distSpan_def (G : Digraph X) :
    distSpan G = Submodule.span ℂ (Set.range (distMatrixFam G)) := rfl

/-- Membership in `distSpan G` is a $\mathbb{C}$-linear combination of `distMatrixFam G`. -/
@[simp, grind =] theorem mem_distSpan_iff {G : Digraph X} {M : Matrix X X ℂ} :
    M ∈ distSpan G ↔ ∃ c : Fin (G.diam + 1) → ℂ, M = ∑ i, c i • distMatrixFam G i := by
  rw [distSpan_def, Submodule.mem_span_range_iff_exists_fun]
  exact exists_congr fun _ ↦ eq_comm

/-- Each indexed distance matrix `distMatrixFam G i` belongs to `distSpan G`. -/
theorem distMatrixFam_mem_distSpan (G : Digraph X) (i : Fin (G.diam + 1)) :
    distMatrixFam G i ∈ distSpan G :=
  Submodule.subset_span ⟨i, rfl⟩

/-- Every distance matrix `distMatrix G i` with `i ≤ G.diam` belongs to `distSpan G`. -/
theorem distMatrix_mem_distSpan {G : Digraph X} {i : ℕ} (hi : i ≤ G.diam) :
    distMatrix G i ∈ distSpan G :=
  distMatrixFam_mem_distSpan G ⟨i, Nat.lt_succ_of_le hi⟩

/-- In a finite nonempty strongly connected digraph, `distSpan G` has complex dimension
`G.diam + 1`. -/
@[simp] theorem finrank_distSpan [Finite X] [Nonempty X] {G : Digraph X}
    (hG : G.IsStronglyConnected) :
    Module.finrank ℂ (distSpan G) = G.diam + 1 := by
  rw [distSpan_def,
    Module.finrank_eq_card_basis (Module.Basis.span (linearIndependent_distMatrixFam hG)),
    Fintype.card_fin]

end SpheresAndDistanceMatrices

/-! ### Equitable Partitions and Distance-Regularity Predicates -/

section DistanceRegularity

variable {X : Type*}

/-- An equitable partition $\{\mathcal{P}_0, \dots, \mathcal{P}_s\}$ of the vertex set $X$ of a
digraph $G$ with out-parameters $d^{\rightarrow}_{ij}$ and in-parameters $d^{\leftarrow}_{ij}$:
nonempty pairwise disjoint cells covering $X$ such that every $y \in \mathcal{P}_i$ has exactly
$d^{\rightarrow}_{ij}$ out-neighbors and $d^{\leftarrow}_{ij}$ in-neighbors in $\mathcal{P}_j$. -/
def IsDigraphEquitablePartition (G : Digraph X) {s : ℕ} (P : Fin (s + 1) → Set X)
    (dOut dIn : Fin (s + 1) → Fin (s + 1) → ℕ) : Prop :=
  (∀ i, (P i).Nonempty) ∧ ((⋃ i, P i) = Set.univ) ∧ Pairwise (Disjoint on P) ∧
    ∀ i j : Fin (s + 1), ∀ y ∈ P i,
      Nat.card ↥(G.outNeighborSet y ∩ P j) = dOut i j ∧
        Nat.card ↥(G.inNeighborSet y ∩ P j) = dIn i j

/-- Definitional unfolding of `IsDigraphEquitablePartition`. -/
lemma isDigraphEquitablePartition_def (G : Digraph X) {s : ℕ} (P : Fin (s + 1) → Set X)
    (dOut dIn : Fin (s + 1) → Fin (s + 1) → ℕ) :
    IsDigraphEquitablePartition G P dOut dIn =
      ((∀ i, (P i).Nonempty) ∧ ((⋃ i, P i) = Set.univ) ∧ Pairwise (Disjoint on P) ∧
        ∀ i j : Fin (s + 1), ∀ y ∈ P i,
          Nat.card ↥(G.outNeighborSet y ∩ P j) = dOut i j ∧
            Nat.card ↥(G.inNeighborSet y ∩ P j) = dIn i j) := rfl

/-- Unfolding characterization of `IsDigraphEquitablePartition`. -/
@[simp, grind =] theorem isDigraphEquitablePartition_iff {G : Digraph X} {s : ℕ}
    {P : Fin (s + 1) → Set X} {dOut dIn : Fin (s + 1) → Fin (s + 1) → ℕ} :
    IsDigraphEquitablePartition G P dOut dIn ↔
      (∀ i, (P i).Nonempty) ∧ ((⋃ i, P i) = Set.univ) ∧ Pairwise (Disjoint on P) ∧
        ∀ i j : Fin (s + 1), ∀ y ∈ P i,
          Nat.card ↥(G.outNeighborSet y ∩ P j) = dOut i j ∧
            Nat.card ↥(G.inNeighborSet y ∩ P j) = dIn i j := Iff.rfl

/-- Reversing all arcs of $G$ swaps the out- and in-parameters of an equitable partition. -/
theorem IsDigraphEquitablePartition.reverse {G : Digraph X} {s : ℕ} {P : Fin (s + 1) → Set X}
    {dOut dIn : Fin (s + 1) → Fin (s + 1) → ℕ}
    (hP : IsDigraphEquitablePartition G P dOut dIn) :
    IsDigraphEquitablePartition G.reverse P dIn dOut :=
  ⟨hP.1, hP.2.1, hP.2.2.1, fun i j y hy ↦ ⟨(hP.2.2.2 i j y hy).2, (hP.2.2.2 i j y hy).1⟩⟩

/-- Every vertex $y \in \mathcal{P}_i$ of an equitable partition on a finite vertex set has
out-degree $\sum_j d^{\rightarrow}_{ij}$. -/
theorem IsDigraphEquitablePartition.outDegree_eq_sum [Fintype X] {G : Digraph X} {s : ℕ}
    {P : Fin (s + 1) → Set X} {dOut dIn : Fin (s + 1) → Fin (s + 1) → ℕ}
    (hP : IsDigraphEquitablePartition G P dOut dIn) {i : Fin (s + 1)} {y : X} (hy : y ∈ P i) :
    G.outDegree y = ∑ j : Fin (s + 1), dOut i j := by
  classical
  let u : Finset (Fin (s + 1)) := Finset.univ
  have hdisj : (u : Set (Fin (s + 1))).PairwiseDisjoint
      (fun j ↦ (G.outNeighborSet y ∩ P j).toFinset) :=
    fun j₁ _ j₂ _ hj ↦ Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦
      Set.disjoint_left.mp (hP.2.2.1 hj) (Set.mem_toFinset.mp hz₁).2 (Set.mem_toFinset.mp hz₂).2
  have hunion : (u.biUnion fun j ↦ (G.outNeighborSet y ∩ P j).toFinset) =
      (G.outNeighborSet y).toFinset := by
    ext z
    simp only [u, Finset.mem_biUnion, Finset.mem_univ, true_and, Set.mem_toFinset,
      Set.mem_inter_iff]
    refine ⟨fun ⟨_, hz, _⟩ ↦ hz, fun hz ↦ ?_⟩
    have hmem : z ∈ ⋃ j, P j := hP.2.1.symm ▸ Set.mem_univ z
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hmem
    exact ⟨j, hz, hj⟩
  rw [G.outDegree_eq_ncard, Set.ncard_eq_toFinset_card', ← hunion, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Set.ncard_eq_toFinset_card', ← Nat.card_coe_set_eq, (hP.2.2.2 i j y hy).1]

/-- Every vertex $y \in \mathcal{P}_i$ of an equitable partition on a finite vertex set has
in-degree $\sum_j d^{\leftarrow}_{ij}$. -/
theorem IsDigraphEquitablePartition.inDegree_eq_sum [Fintype X] {G : Digraph X} {s : ℕ}
    {P : Fin (s + 1) → Set X} {dOut dIn : Fin (s + 1) → Fin (s + 1) → ℕ}
    (hP : IsDigraphEquitablePartition G P dOut dIn) {i : Fin (s + 1)} {y : X} (hy : y ∈ P i) :
    G.inDegree y = ∑ j : Fin (s + 1), dIn i j := by
  rw [← G.outDegree_reverse]
  exact hP.reverse.outDegree_eq_sum hy

/-- An $x$-distance-faithful partition $\{\mathcal{P}_0, \dots, \mathcal{P}_s\}$ of $G$: a vertex
partition with $\mathcal{P}_0 = \{x\}$ refining the out-distance partition around $x$. -/
def IsDistanceFaithfulPartition (G : Digraph X) (x : X) {s : ℕ} (P : Fin (s + 1) → Set X) :
    Prop :=
  P 0 = {x} ∧ (∀ i, (P i).Nonempty) ∧ ((⋃ i, P i) = Set.univ) ∧ Pairwise (Disjoint on P) ∧
    ∀ i : Fin (s + 1), ∃ r : ℕ, P i ⊆ outSphere G r x

/-- Definitional unfolding of `IsDistanceFaithfulPartition`. -/
lemma isDistanceFaithfulPartition_def (G : Digraph X) (x : X) {s : ℕ}
    (P : Fin (s + 1) → Set X) :
    IsDistanceFaithfulPartition G x P =
      (P 0 = {x} ∧ (∀ i, (P i).Nonempty) ∧ ((⋃ i, P i) = Set.univ) ∧ Pairwise (Disjoint on P) ∧
        ∀ i : Fin (s + 1), ∃ r : ℕ, P i ⊆ outSphere G r x) := rfl

/-- Unfolding characterization of `IsDistanceFaithfulPartition`. -/
@[simp, grind =] theorem isDistanceFaithfulPartition_iff {G : Digraph X} {x : X} {s : ℕ}
    {P : Fin (s + 1) → Set X} :
    IsDistanceFaithfulPartition G x P ↔
      P 0 = {x} ∧ (∀ i, (P i).Nonempty) ∧ ((⋃ i, P i) = Set.univ) ∧ Pairwise (Disjoint on P) ∧
        ∀ i : Fin (s + 1), ∃ r : ℕ, P i ⊆ outSphere G r x := Iff.rfl

/-- A digraph $G$ is distance-regular around a vertex $x \in X$ if for all $0 \le i, j \le D$ and
all $y \in \Gamma_i^{\rightarrow}(x)$, both $|\Gamma_1^{\rightarrow}(y) \cap
\Gamma_j^{\rightarrow}(x)|$ and $|\Gamma_1^{\leftarrow}(y) \cap \Gamma_j^{\rightarrow}(x)|$ depend
only on $i, j$ (and $x$), not on the choice of $y \in \Gamma_i^{\rightarrow}(x)$. -/
def IsDistanceRegularAround (G : Digraph X) (x : X) : Prop :=
  ∃ dOut dIn : Fin (G.diam + 1) → Fin (G.diam + 1) → ℕ,
    ∀ i j : Fin (G.diam + 1), ∀ y ∈ outSphere G i.1 x,
      Nat.card ↥(G.outNeighborSet y ∩ outSphere G j.1 x) = dOut i j ∧
        Nat.card ↥(G.inNeighborSet y ∩ outSphere G j.1 x) = dIn i j

/-- Definitional unfolding of `IsDistanceRegularAround`. -/
lemma isDistanceRegularAround_def (G : Digraph X) (x : X) :
    IsDistanceRegularAround G x =
      ∃ dOut dIn : Fin (G.diam + 1) → Fin (G.diam + 1) → ℕ,
        ∀ i j : Fin (G.diam + 1), ∀ y ∈ outSphere G i.1 x,
          Nat.card ↥(G.outNeighborSet y ∩ outSphere G j.1 x) = dOut i j ∧
            Nat.card ↥(G.inNeighborSet y ∩ outSphere G j.1 x) = dIn i j := rfl

/-- Unfolding characterization of `IsDistanceRegularAround`. -/
@[simp, grind =] theorem isDistanceRegularAround_iff {G : Digraph X} {x : X} :
    IsDistanceRegularAround G x ↔
      ∃ dOut dIn : Fin (G.diam + 1) → Fin (G.diam + 1) → ℕ,
        ∀ i j : Fin (G.diam + 1), ∀ y ∈ outSphere G i.1 x,
          Nat.card ↥(G.outNeighborSet y ∩ outSphere G j.1 x) = dOut i j ∧
            Nat.card ↥(G.inNeighborSet y ∩ outSphere G j.1 x) = dIn i j := Iff.rfl

/-- At a vertex $x$ of eccentricity $D$ in a finite strongly connected digraph, distance-regularity
around $x$ is equivalent to equitability of the out-sphere partition around $x$. -/
theorem isDistanceRegularAround_iff_equitable_of_ecc_eq_diam [Finite X] {G : Digraph X}
    (hG : G.IsStronglyConnected) {x : X} (hecc : G.ecc x = G.diam) :
    IsDistanceRegularAround G x ↔
      ∃ dOut dIn : Fin (G.diam + 1) → Fin (G.diam + 1) → ℕ,
        IsDigraphEquitablePartition G (fun i : Fin (G.diam + 1) ↦ outSphere G i.1 x) dOut dIn := by
  refine ⟨fun ⟨dOut, dIn, h⟩ ↦ ⟨dOut, dIn, ?_, iUnion_outSphere_eq_univ hG x,
    fun i j hij ↦ pairwise_disjoint_outSphere G x (Fin.val_ne_of_ne hij), h⟩,
    fun ⟨dOut, dIn, h⟩ ↦ ⟨dOut, dIn, h.2.2.2⟩⟩
  intro i
  have hi : i.1 ≤ G.ecc x := by have := i.2; omega
  obtain ⟨z, hz⟩ := hG.distLayer_nonempty_of_le_ecc (u := x) hi
  exact ⟨z, (hG.mem_distLayer_iff_dist).mp hz⟩

/-- A digraph $G$ is a distance-regular digraph if there exist uniform parameters
$d^{\rightarrow}_{ij}, d^{\leftarrow}_{ij}$ ($0 \le i, j \le D$) independent of $x$ such that for
every vertex $x \in X$, the out-sphere family $\{\Gamma_0^{\rightarrow}(x), \dots,
\Gamma_D^{\rightarrow}(x)\}$ is an equitable partition of $X$ with parameters $d^{\rightarrow}$ and
$d^{\leftarrow}$. -/
def IsDistanceRegularDigraph (G : Digraph X) : Prop :=
  ∃ dOut dIn : Fin (G.diam + 1) → Fin (G.diam + 1) → ℕ,
    ∀ x : X, IsDigraphEquitablePartition G (fun i : Fin (G.diam + 1) ↦ outSphere G i.1 x)
      dOut dIn

/-- Definitional unfolding of `IsDistanceRegularDigraph`. -/
lemma isDistanceRegularDigraph_def (G : Digraph X) :
    IsDistanceRegularDigraph G =
      ∃ dOut dIn : Fin (G.diam + 1) → Fin (G.diam + 1) → ℕ,
        ∀ x : X, IsDigraphEquitablePartition G (fun i : Fin (G.diam + 1) ↦ outSphere G i.1 x)
          dOut dIn := rfl

/-- Unfolding characterization of `IsDistanceRegularDigraph`. -/
@[simp, grind =] theorem isDistanceRegularDigraph_iff {G : Digraph X} :
    IsDistanceRegularDigraph G ↔
      ∃ dOut dIn : Fin (G.diam + 1) → Fin (G.diam + 1) → ℕ,
        ∀ x : X, IsDigraphEquitablePartition G (fun i : Fin (G.diam + 1) ↦ outSphere G i.1 x)
          dOut dIn := Iff.rfl

/-- Every distance-regular digraph is distance-regular around every vertex. -/
theorem IsDistanceRegularDigraph.isDistanceRegularAround {G : Digraph X}
    (hdr : IsDistanceRegularDigraph G) (x : X) : IsDistanceRegularAround G x :=
  let ⟨dOut, dIn, h⟩ := hdr
  ⟨dOut, dIn, (h x).2.2.2⟩

/-- In a finite strongly connected digraph, `IsDistanceRegularDigraph G` is equivalent to the
existence of uniform out- and in-intersection numbers $d^{\rightarrow}_{ij}, d^{\leftarrow}_{ij}$
without assuming nonemptiness of every sphere `outSphere G i x` a priori. -/
theorem isDistanceRegularDigraph_iff_uniform_params [Finite X] {G : Digraph X}
    (hG : G.IsStronglyConnected) :
    IsDistanceRegularDigraph G ↔
      ∃ dOut dIn : Fin (G.diam + 1) → Fin (G.diam + 1) → ℕ,
        ∀ (i j : Fin (G.diam + 1)) (x : X), ∀ y ∈ outSphere G i.1 x,
          Nat.card ↥(G.outNeighborSet y ∩ outSphere G j.1 x) = dOut i j ∧
            Nat.card ↥(G.inNeighborSet y ∩ outSphere G j.1 x) = dIn i j := by
  refine ⟨fun ⟨dOut, dIn, h⟩ ↦ ⟨dOut, dIn, fun i j x y hy ↦ (h x).2.2.2 i j y hy⟩,
    fun ⟨dOut, dIn, h⟩ ↦ ⟨dOut, dIn, fun x ↦ ?_⟩⟩
  have hNE : Nonempty X := ⟨x⟩
  obtain ⟨x₀, hx₀⟩ := hG.exists_ecc_eq_diam
  have hdOut_pos : ∀ k (hk : k + 1 ≤ G.diam),
      0 < dOut ⟨k, by omega⟩ ⟨k + 1, Nat.lt_succ_of_le hk⟩ := by
    intro k hk
    obtain ⟨w, hw⟩ := hG.distLayer_nonempty_of_le_ecc (u := x₀) (i := k + 1) (by omega)
    have hdw : G.dist x₀ w = k + 1 := (hG.mem_distLayer_iff_dist).mp hw
    obtain ⟨p, _, hp⟩ := hG.exists_isPath_length_eq_dist x₀ w
    have hplen : p.length = k + 1 := hp.trans hdw
    cases p with
    | nil => cases hplen
    | @cons y _ q e =>
      have hqlen : TauCeti.ArrowWalk.length q = k := Nat.succ.inj hplen
      have hle : G.dist x₀ y ≤ k := hqlen ▸ hG.dist_le_length q
      have hge : k ≤ G.dist x₀ y := by
        have htri := (hG.dist_triangle x₀ y w).trans
          (Nat.add_le_add_left (hG.dist_le_of_adj e.down) _)
        omega
      have hdy : y ∈ outSphere G k x₀ := le_antisymm hle hge
      have hw_mem : w ∈ G.outNeighborSet y ∩ outSphere G (k + 1) x₀ := ⟨e.down, hdw⟩
      rw [← (h ⟨k, by omega⟩ ⟨k + 1, Nat.lt_succ_of_le hk⟩ x₀ y hdy).1]
      exact @Nat.card_pos _ ⟨⟨w, hw_mem⟩⟩ _
  have hnonempty : ∀ k (hk : k ≤ G.diam), (outSphere G k x).Nonempty := by
    intro k
    induction k with
    | zero => exact fun _ ↦ ⟨x, G.dist_self x⟩
    | succ k ih =>
      intro hk
      obtain ⟨y', hy'⟩ := ih (Nat.le_of_succ_le hk)
      have hcard_pos :
          0 < Nat.card ↥(G.outNeighborSet y' ∩ outSphere G (k + 1) x) := by
        rw [(h ⟨k, by omega⟩ ⟨k + 1, Nat.lt_succ_of_le hk⟩ x y' hy').1]
        exact hdOut_pos k hk
      obtain ⟨⟨w', hw'⟩⟩ := (Nat.card_pos_iff.mp hcard_pos).1
      exact ⟨w', hw'.2⟩
  exact ⟨fun i ↦ hnonempty i.1 (Nat.le_of_lt_succ i.2), iUnion_outSphere_eq_univ hG x,
    fun i j hij ↦ pairwise_disjoint_outSphere G x (Fin.val_ne_of_ne hij),
    fun i j y hy ↦ h i j x y hy⟩

/-- Every vertex of a finite strongly connected distance-regular digraph has eccentricity equal to
the diameter `G.diam`. -/
theorem IsDistanceRegularDigraph.ecc_eq_diam [Finite X] {G : Digraph X}
    (hG : G.IsStronglyConnected) (hdr : IsDistanceRegularDigraph G) (x : X) :
    G.ecc x = G.diam := by
  obtain ⟨_, _, hP⟩ := hdr
  obtain ⟨z, hz⟩ := (hP x).1 ⟨G.diam, Nat.lt_succ_self _⟩
  have hdz : G.dist x z = G.diam := hz
  have hle := hG.dist_le_ecc x z
  have hge := hG.ecc_le_diam x
  omega

/-- If all out-sphere partitions around $x \in X$ are equitable with uniform parameters `dOut` and
`dIn`, then `G` is regular of degree `∑ j, dOut 0 j`. -/
theorem isRegularOfDegree_sum_of_equitable_outSphere [Fintype X] [Nonempty X] {G : Digraph X}
    {dOut dIn : Fin (G.diam + 1) → Fin (G.diam + 1) → ℕ}
    (hP : ∀ x : X, IsDigraphEquitablePartition G
      (fun i : Fin (G.diam + 1) ↦ outSphere G i.1 x) dOut dIn) :
    G.IsRegularOfDegree (∑ j : Fin (G.diam + 1), dOut 0 j) := by
  have hout : ∀ x : X, G.outDegree x = ∑ j, dOut 0 j :=
    fun x ↦ (hP x).outDegree_eq_sum (i := 0) (G.dist_self x)
  have hin : ∀ x : X, G.inDegree x = ∑ j, dIn 0 j :=
    fun x ↦ (hP x).inDegree_eq_sum (i := 0) (G.dist_self x)
  have hsum : Fintype.card X * ∑ j, dOut 0 j = Fintype.card X * ∑ j, dIn 0 j := by
    have hbal := G.sum_outDegree_eq_sum_inDegree
    simp only [hout, hin, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hbal
    exact hbal
  have heq : (∑ j, dOut 0 j) = ∑ j, dIn 0 j :=
    Nat.eq_of_mul_eq_mul_left Fintype.card_pos hsum
  exact fun x ↦ ⟨hout x, (hin x).trans heq.symm⟩

/-- On a loopless strongly connected finite digraph with at least two vertices, uniform out-sphere
equitability implies regularity of degree $d^{\rightarrow}_{0, 1}$. -/
theorem isRegularOfDegree_dOut_zero_one_of_equitable_outSphere [Fintype X] [Nontrivial X]
    {G : Digraph X} (hloop : G.IsLoopless) (hG : G.IsStronglyConnected)
    {dOut dIn : Fin (G.diam + 1) → Fin (G.diam + 1) → ℕ}
    (hP : ∀ x : X, IsDigraphEquitablePartition G
      (fun i : Fin (G.diam + 1) ↦ outSphere G i.1 x) dOut dIn) :
    G.IsRegularOfDegree (dOut 0 ⟨1, Nat.lt_succ_of_le (one_le_diam hG)⟩) := by
  let i₁ : Fin (G.diam + 1) := ⟨1, Nat.lt_succ_of_le (one_le_diam hG)⟩
  have hreg := isRegularOfDegree_sum_of_equitable_outSphere hP
  suffices hsum : (∑ j : Fin (G.diam + 1), dOut 0 j) = dOut 0 i₁ from hsum ▸ hreg
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  rw [Finset.sum_eq_single i₁]
  · intro j _ hji
    rw [← ((hP x₀).2.2.2 0 j x₀ (G.dist_self x₀)).1, ← outSphere_one hloop hG x₀]
    have hdisj : outSphere G 1 x₀ ∩ outSphere G j.1 x₀ = ∅ :=
      Set.disjoint_iff_inter_eq_empty.mp
        (pairwise_disjoint_outSphere G x₀ (fun h ↦ hji (Fin.ext h.symm)))
    simp [hdisj]
  · exact fun habs ↦ False.elim (habs (Finset.mem_univ i₁))

/-- Every finite distance-regular digraph is regular of some constant valency $k$. -/
theorem IsDistanceRegularDigraph.exists_isRegularOfDegree [Fintype X] {G : Digraph X}
    (hdr : IsDistanceRegularDigraph G) : ∃ k : ℕ, G.IsRegularOfDegree k := by
  rcases isEmpty_or_nonempty X with hE | hNE
  · exact ⟨0, fun x ↦ hE.elim x⟩
  · obtain ⟨dOut, _, hP⟩ := hdr
    exact ⟨∑ j, dOut 0 j, isRegularOfDegree_sum_of_equitable_outSphere hP⟩

/-- A digraph $G$ is distance-regular in the sense of Damerell if there exist numbers $b_{ij}$
($0 \le i, j \le D$) such that $|\Gamma_1^{\rightarrow}(y) \cap \Gamma_j^{\rightarrow}(x)| = b_{ij}$
for all $x \in X$ and all $y \in \Gamma_i^{\rightarrow}(x)$. -/
def IsDamerellDistanceRegular (G : Digraph X) : Prop :=
  ∃ b : Fin (G.diam + 1) → Fin (G.diam + 1) → ℕ,
    ∀ (i j : Fin (G.diam + 1)) (x : X), ∀ y ∈ outSphere G i.1 x,
      Nat.card ↥(G.outNeighborSet y ∩ outSphere G j.1 x) = b i j

/-- Definitional unfolding of `IsDamerellDistanceRegular`. -/
lemma isDamerellDistanceRegular_def (G : Digraph X) :
    IsDamerellDistanceRegular G =
      ∃ b : Fin (G.diam + 1) → Fin (G.diam + 1) → ℕ,
        ∀ (i j : Fin (G.diam + 1)) (x : X), ∀ y ∈ outSphere G i.1 x,
          Nat.card ↥(G.outNeighborSet y ∩ outSphere G j.1 x) = b i j := rfl

/-- Unfolding characterization of `IsDamerellDistanceRegular`. -/
@[simp, grind =] theorem isDamerellDistanceRegular_iff {G : Digraph X} :
    IsDamerellDistanceRegular G ↔
      ∃ b : Fin (G.diam + 1) → Fin (G.diam + 1) → ℕ,
        ∀ (i j : Fin (G.diam + 1)) (x : X), ∀ y ∈ outSphere G i.1 x,
          Nat.card ↥(G.outNeighborSet y ∩ outSphere G j.1 x) = b i j := Iff.rfl

/-- Every distance-regular digraph satisfies Damerell's distance-regularity condition. -/
theorem IsDistanceRegularDigraph.isDamerellDistanceRegular {G : Digraph X}
    (hdr : IsDistanceRegularDigraph G) : IsDamerellDistanceRegular G :=
  let ⟨dOut, _, hP⟩ := hdr
  ⟨dOut, fun i j x y hy ↦ ((hP x).2.2.2 i j y hy).1⟩

/-- A finite digraph $G$ is weakly distance-regular in the sense of Comellas, Fiol, Gimbert, and
Mitjana if for each walk length $0 \le \ell \le D$, the number of directed walks of length $\ell$
from $x$ to $y$ depends only on $\ell$ and $h = \partial(x, y)$. -/
def IsWeaklyDistanceRegularCFG [Fintype X] (G : Digraph X) : Prop :=
  ∃ w : Fin (G.diam + 1) → Fin (G.diam + 1) → ℕ,
    ∀ (ℓ h : Fin (G.diam + 1)) (x y : X),
      G.dist x y = h.1 → #(G.finsetWalkLength ℓ.1 x y) = w ℓ h

/-- Definitional unfolding of `IsWeaklyDistanceRegularCFG`. -/
lemma isWeaklyDistanceRegularCFG_def [Fintype X] (G : Digraph X) :
    IsWeaklyDistanceRegularCFG G =
      ∃ w : Fin (G.diam + 1) → Fin (G.diam + 1) → ℕ,
        ∀ (ℓ h : Fin (G.diam + 1)) (x y : X),
          G.dist x y = h.1 → #(G.finsetWalkLength ℓ.1 x y) = w ℓ h := rfl

/-- Unfolding characterization of `IsWeaklyDistanceRegularCFG`. -/
@[simp, grind =] theorem isWeaklyDistanceRegularCFG_iff [Fintype X] {G : Digraph X} :
    IsWeaklyDistanceRegularCFG G ↔
      ∃ w : Fin (G.diam + 1) → Fin (G.diam + 1) → ℕ,
        ∀ (ℓ h : Fin (G.diam + 1)) (x y : X),
          G.dist x y = h.1 → #(G.finsetWalkLength ℓ.1 x y) = w ℓ h := Iff.rfl

/-- The set $\Delta = \{(\partial(x, y), \partial(y, x)) \mid x, y \in X\}$ of two-way distances
realized by pairs of vertices of $G$. -/
noncomputable def twoWayDistSet (G : Digraph X) : Set (ℕ × ℕ) :=
  Set.range fun p : X × X ↦ (G.dist p.1 p.2, G.dist p.2 p.1)

/-- Definitional unfolding of `twoWayDistSet`. -/
lemma twoWayDistSet_def (G : Digraph X) :
    twoWayDistSet G = Set.range fun p : X × X ↦ (G.dist p.1 p.2, G.dist p.2 p.1) := rfl

/-- Membership characterization for `twoWayDistSet`. -/
@[simp, grind =] theorem mem_twoWayDistSet_iff {G : Digraph X} {q : ℕ × ℕ} :
    q ∈ twoWayDistSet G ↔ ∃ x y : X, G.dist x y = q.1 ∧ G.dist y x = q.2 := by
  simp only [twoWayDistSet_def, Set.mem_range, Prod.exists, Prod.ext_iff]

/-- On a nonempty vertex set, $(0, 0)$ belongs to `twoWayDistSet G`. -/
theorem zero_mem_twoWayDistSet [Nonempty X] (G : Digraph X) : (0, 0) ∈ twoWayDistSet G :=
  let ⟨x₀⟩ := ‹Nonempty X›
  ⟨(x₀, x₀), by simp⟩

/-- The distinguished diagonal index $(0, 0) \in \Delta$ of `twoWayDistSet G` on a nonempty vertex
set. -/
noncomputable def twoWayDistZero [Nonempty X] (G : Digraph X) : twoWayDistSet G :=
  ⟨(0, 0), zero_mem_twoWayDistSet G⟩

/-- Definitional unfolding of `twoWayDistZero`. -/
lemma twoWayDistZero_def [Nonempty X] (G : Digraph X) :
    twoWayDistZero G = ⟨(0, 0), zero_mem_twoWayDistSet G⟩ := rfl

/-- Underlying pair of `twoWayDistZero G`. -/
@[simp, grind =] theorem coe_twoWayDistZero [Nonempty X] (G : Digraph X) :
    (twoWayDistZero G : ℕ × ℕ) = (0, 0) := rfl

/-- The binary relation $R_{\tilde{\imath}} = \{(x, y) \in X \times X \mid
(\partial(x, y), \partial(y, x)) = \tilde{\imath}\}$ for $\tilde{\imath} \in \Delta$. -/
def twoWayRel (G : Digraph X) (ii : twoWayDistSet G) : Set (X × X) :=
  {p : X × X | (G.dist p.1 p.2, G.dist p.2 p.1) = ii.1}

/-- Definitional unfolding of `twoWayRel`. -/
lemma twoWayRel_def (G : Digraph X) (ii : twoWayDistSet G) :
    twoWayRel G ii = {p : X × X | (G.dist p.1 p.2, G.dist p.2 p.1) = ii.1} := rfl

/-- Membership characterization for `twoWayRel`. -/
@[simp, grind =] theorem mem_twoWayRel_iff {G : Digraph X} {ii : twoWayDistSet G} {p : X × X} :
    p ∈ twoWayRel G ii ↔ (G.dist p.1 p.2, G.dist p.2 p.1) = ii.1 := Iff.rfl

/-- A finite nonempty digraph $G$ is weakly distance-regular in the sense of Wang and Suzuki if
$(X, \{R_{\tilde{\imath}}\}_{\tilde{\imath} \in \Delta})$ is a relational association scheme with
diagonal class $(0, 0) \in \Delta$. -/
def IsWeaklyDistanceRegularWS [Finite X] [Nonempty X] (G : Digraph X) : Prop :=
  IsRelAssociationScheme (twoWayDistZero G) (twoWayRel G)

/-- Definitional unfolding of `IsWeaklyDistanceRegularWS`. -/
lemma isWeaklyDistanceRegularWS_def [Finite X] [Nonempty X] (G : Digraph X) :
    IsWeaklyDistanceRegularWS G = IsRelAssociationScheme (twoWayDistZero G) (twoWayRel G) := rfl

/-- Unfolding characterization of `IsWeaklyDistanceRegularWS`. -/
@[simp, grind =] theorem isWeaklyDistanceRegularWS_iff [Finite X] [Nonempty X] {G : Digraph X} :
    IsWeaklyDistanceRegularWS G ↔ IsRelAssociationScheme (twoWayDistZero G) (twoWayRel G) :=
  Iff.rfl

/-- An ordered family $(B_0, B_1, \dots, B_d)$ of complex matrices on $X$ is a $P$-polynomial
ordering of a commutative $d$-class association scheme if $(B_0, \dots, B_d)$ is a commutative
association scheme with identity index $0$ and there exist polynomials $p_i \in \mathbb{C}[t]$ of
exact degree $i$ satisfying $B_i = p_i(B_1)$ for all $0 \le i \le d$. -/
def IsPPolynomialOrdering [Fintype X] [DecidableEq X] {d : ℕ}
    (B : Fin (d + 1) → Matrix X X ℂ) : Prop :=
  IsCommAssociationScheme 0 B ∧
    ∃ p : Fin (d + 1) → ℂ[X],
      ∀ i : Fin (d + 1), (p i).degree = (i.1 : WithBot ℕ) ∧ B i = Polynomial.aeval (B 1) (p i)

/-- Definitional unfolding of `IsPPolynomialOrdering`. -/
lemma isPPolynomialOrdering_def [Fintype X] [DecidableEq X] {d : ℕ}
    (B : Fin (d + 1) → Matrix X X ℂ) :
    IsPPolynomialOrdering B =
      (IsCommAssociationScheme 0 B ∧
        ∃ p : Fin (d + 1) → ℂ[X],
          ∀ i : Fin (d + 1),
            (p i).degree = (i.1 : WithBot ℕ) ∧ B i = Polynomial.aeval (B 1) (p i)) := rfl

/-- Unfolding characterization of `IsPPolynomialOrdering`. -/
@[simp, grind =] theorem isPPolynomialOrdering_iff [Fintype X] [DecidableEq X] {d : ℕ}
    {B : Fin (d + 1) → Matrix X X ℂ} :
    IsPPolynomialOrdering B ↔
      IsCommAssociationScheme 0 B ∧
        ∃ p : Fin (d + 1) → ℂ[X],
          ∀ i : Fin (d + 1),
            (p i).degree = (i.1 : WithBot ℕ) ∧ B i = Polynomial.aeval (B 1) (p i) := Iff.rfl

end DistanceRegularity

/-! ### Concrete 6-Vertex Non-Symmetric Distance-Regular Digraph Witness -/

section FigOneWitness

/-- Three-fibre projection on `Fin 6` into `ZMod 3` grouping $\{0, 5\} \mapsto 0$,
$\{1, 2\} \mapsto 1$, and $\{3, 4\} \mapsto 2$. -/
def figOneFibre : Fin 6 → ZMod 3
  | 0 | 5 => 0
  | 1 | 2 => 1
  | 3 | 4 => 2

/-- Section of `figOneFibre` picking a canonical vertex in each fibre. -/
private def figOneRep : ZMod 3 → Fin 6
  | 0 => 0
  | 1 => 1
  | 2 => 3

private lemma figOneFibre_rep (c : ZMod 3) : figOneFibre (figOneRep c) = c := by
  fin_cases c <;> rfl

/-- Concrete $6$-vertex non-symmetric distance-regular digraph with vertex fibres $F_0 = \{0, 5\}$,
$F_1 = \{1, 2\}$, $F_2 = \{3, 4\}$ (corresponding to $a = 0, b = 1, c = 2, d = 3, e = 4, f = 5$)
and directed arcs $F_0 \to F_1 \to F_2 \to F_0$. -/
def figOneDigraph : Digraph (Fin 6) where
  Adj u v := figOneFibre v = figOneFibre u + 1

/-- Adjacency characterization for `figOneDigraph` in terms of `figOneFibre`. -/
@[grind =] theorem figOneDigraph_adj_iff {u v : Fin 6} :
    figOneDigraph.Adj u v ↔ figOneFibre v = figOneFibre u + 1 := Iff.rfl

private instance : DecidableRel figOneDigraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (figOneFibre v = figOneFibre u + 1))

/-- The $6$-vertex digraph `figOneDigraph` has no self-loops. -/
theorem figOneDigraph_isLoopless : figOneDigraph.IsLoopless := by
  intro u h
  exact absurd (add_left_cancel ((add_zero (figOneFibre u)).trans h)) (by decide)

private lemma figOneFibre_eq_of_ne {u v : Fin 6}
    (h1 : figOneFibre v ≠ figOneFibre u + 1) (h2 : figOneFibre v ≠ figOneFibre u + 2) :
    figOneFibre v = figOneFibre u := by
  generalize figOneFibre u = a at h1 h2 ⊢
  generalize figOneFibre v = b at h1 h2 ⊢
  fin_cases a <;> fin_cases b <;>
    first | rfl | exact False.elim (h1 rfl) | exact False.elim (h2 rfl)

/-- Along any directed walk in `figOneDigraph`, the fibre index advances by the walk length in
`ZMod 3`. -/
private lemma figOneFibre_walk_end {u v : Fin 6}
    (p : TauCeti.ArrowWalk figOneDigraph.AdjHom u v) :
    figOneFibre v = figOneFibre u + (TauCeti.ArrowWalk.length p : ZMod 3) := by
  induction p with
  | nil =>
    change figOneFibre u = figOneFibre u + ((0 : ℕ) : ZMod 3)
    simp
  | @cons w y q e ih =>
    have he : figOneFibre y = figOneFibre w + 1 := e.down
    change figOneFibre y = figOneFibre u + ((TauCeti.ArrowWalk.length q + 1 : ℕ) : ZMod 3)
    rw [he, ih, Nat.cast_add, Nat.cast_one, add_assoc]

/-- Closed-form computable distance table on `figOneDigraph`. -/
private def figOneDistVal (u v : Fin 6) : ℕ :=
  if u = v then 0
  else if figOneFibre v = figOneFibre u + 1 then 1
  else if figOneFibre v = figOneFibre u + 2 then 2
  else 3

/-- Every ordered pair `(u, v)` in `figOneDigraph` admits a directed walk of length
`figOneDistVal u v`. -/
private lemma figOneDigraph_exists_walk_distVal (u v : Fin 6) :
    ∃ p : TauCeti.ArrowWalk figOneDigraph.AdjHom u v,
      TauCeti.ArrowWalk.length p = figOneDistVal u v := by
  unfold figOneDistVal
  split_ifs with h0 h1 h2
  · subst h0
    exact ⟨TauCeti.ArrowWalk.nil u, rfl⟩
  · exact ⟨(TauCeti.ArrowWalk.nil u).cons ⟨h1⟩, rfl⟩
  · let w := figOneRep (figOneFibre u + 1)
    have huw : figOneDigraph.Adj u w := figOneFibre_rep (figOneFibre u + 1)
    have hwv : figOneDigraph.Adj w v := by
      change figOneFibre v = figOneFibre w + 1
      rw [figOneFibre_rep, h2]; ring
    exact ⟨((TauCeti.ArrowWalk.nil u).cons ⟨huw⟩).cons ⟨hwv⟩, rfl⟩
  · have hsame := figOneFibre_eq_of_ne h1 h2
    let w₁ := figOneRep (figOneFibre u + 1)
    let w₂ := figOneRep (figOneFibre u + 2)
    have huw₁ : figOneDigraph.Adj u w₁ := figOneFibre_rep (figOneFibre u + 1)
    have hw₁w₂ : figOneDigraph.Adj w₁ w₂ := by
      change figOneFibre w₂ = figOneFibre w₁ + 1
      rw [figOneFibre_rep, figOneFibre_rep]; ring
    have hw₂v : figOneDigraph.Adj w₂ v := by
      change figOneFibre v = figOneFibre w₂ + 1
      rw [figOneFibre_rep, hsame, add_assoc]
      exact (add_zero (figOneFibre u)).symm
    exact ⟨(((TauCeti.ArrowWalk.nil u).cons ⟨huw₁⟩).cons ⟨hw₁w₂⟩).cons ⟨hw₂v⟩, rfl⟩

/-- The $6$-vertex digraph `figOneDigraph` is strongly connected. -/
theorem figOneDigraph_isStronglyConnected : figOneDigraph.IsStronglyConnected := by
  intro u v
  obtain ⟨p, _⟩ := figOneDigraph_exists_walk_distVal u v
  exact Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨p⟩

/-- Exact evaluation of `figOneDigraph.dist` via `figOneDistVal`. -/
private lemma figOneDigraph_dist_eq (u v : Fin 6) :
    figOneDigraph.dist u v = figOneDistVal u v := by
  have hsc := figOneDigraph_isStronglyConnected
  obtain ⟨p₀, hp₀⟩ := figOneDigraph_exists_walk_distVal u v
  have hle : figOneDigraph.dist u v ≤ figOneDistVal u v := hp₀ ▸ hsc.dist_le_length p₀
  obtain ⟨q, _, hq⟩ := hsc.exists_isPath_length_eq_dist u v
  have hfib := figOneFibre_walk_end q
  rw [hq] at hfib
  refine le_antisymm hle ?_
  unfold figOneDistVal at hle ⊢
  split_ifs at hle ⊢ with h0 h1 h2
  · exact Nat.zero_le _
  · exact hsc.dist_pos_of_ne h0
  · have hpos : 1 ≤ figOneDigraph.dist u v := hsc.dist_pos_of_ne h0
    have hne1 : figOneDigraph.dist u v ≠ 1 := by
      intro hd1
      rw [hd1, h2] at hfib
      exact absurd (add_left_cancel hfib) (by decide)
    omega
  · have hpos : 1 ≤ figOneDigraph.dist u v := hsc.dist_pos_of_ne h0
    rw [figOneFibre_eq_of_ne h1 h2] at hfib
    have hne1 : figOneDigraph.dist u v ≠ 1 := by
      intro hd1; rw [hd1] at hfib
      exact absurd (add_left_cancel ((add_zero (figOneFibre u)).trans hfib)) (by decide)
    have hne2 : figOneDigraph.dist u v ≠ 2 := by
      intro hd2; rw [hd2] at hfib
      exact absurd (add_left_cancel ((add_zero (figOneFibre u)).trans hfib)) (by decide)
    omega

/-- The $6$-vertex digraph `figOneDigraph` is $2$-regular (every vertex has out-degree $2$ and
in-degree $2$). -/
theorem figOneDigraph_isRegularOfDegree_two : figOneDigraph.IsRegularOfDegree 2 := by
  intro v
  rw [Digraph.outDegree_eq_card_filter, Digraph.inDegree_eq_card_filter]
  fin_cases v <;> decide

/-- The $6$-vertex digraph `figOneDigraph` has diameter $3$. -/
theorem figOneDigraph_diam_eq_three : figOneDigraph.diam = 3 := by
  have hsc := figOneDigraph_isStronglyConnected
  refine le_antisymm ?_ ?_
  · rw [hsc.diam_le_iff]
    intro u v
    rw [figOneDigraph_dist_eq]
    unfold figOneDistVal
    split_ifs <;> omega
  · have h05 : figOneDigraph.dist 0 5 = 3 := by
      rw [figOneDigraph_dist_eq]; decide
    exact h05 ▸ hsc.dist_le_diam 0 5

/-- Around vertex $a = 0$ in `figOneDigraph`, $\Gamma_0^{\rightarrow}(0) = \{0\}$. -/
theorem figOneDigraph_outSphere_zero : outSphere figOneDigraph 0 0 = {0} :=
  outSphere_zero figOneDigraph_isStronglyConnected 0

/-- Around vertex $a = 0$ in `figOneDigraph`, $\Gamma_1^{\rightarrow}(0) = \{1, 2\}$. -/
theorem figOneDigraph_outSphere_one : outSphere figOneDigraph 1 0 = {1, 2} := by
  ext z
  simp only [mem_outSphere_iff, figOneDigraph_dist_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  fin_cases z <;> decide

/-- Around vertex $a = 0$ in `figOneDigraph`, $\Gamma_2^{\rightarrow}(0) = \{3, 4\}$. -/
theorem figOneDigraph_outSphere_two : outSphere figOneDigraph 2 0 = {3, 4} := by
  ext z
  simp only [mem_outSphere_iff, figOneDigraph_dist_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  fin_cases z <;> decide

/-- Around vertex $a = 0$ in `figOneDigraph`, $\Gamma_3^{\rightarrow}(0) = \{5\}$. -/
theorem figOneDigraph_outSphere_three : outSphere figOneDigraph 3 0 = {5} := by
  ext z
  simp only [mem_outSphere_iff, figOneDigraph_dist_eq, Set.mem_singleton_iff]
  fin_cases z <;> decide

/-- In `figOneDigraph`, the transpose of the adjacency matrix $A$ equals the distance-$2$ matrix
$A_2$. -/
theorem figOneDigraph_transpose_adjMatrix :
    (figOneDigraph.adjMatrix ℂ)ᵀ = distMatrix figOneDigraph 2 := by
  ext u v
  simp only [Matrix.transpose_apply, Digraph.adjMatrix_apply, distMatrix_apply,
    figOneDigraph_dist_eq]
  have heq : figOneDigraph.Adj v u ↔ figOneDistVal u v = 2 := by
    fin_cases u <;> fin_cases v <;> decide
  by_cases h : figOneDigraph.Adj v u
  · simp [h, heq.mp h]
  · simp [h, mt heq.mpr h]

/-- The adjacency matrix of `figOneDigraph` is not symmetric ($A^{\mathsf{T}} \ne A$). -/
theorem figOneDigraph_not_symm :
    (figOneDigraph.adjMatrix ℂ)ᵀ ≠ figOneDigraph.adjMatrix ℂ := by
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  have hl : (figOneDigraph.adjMatrix ℂ)ᵀ 0 1 = 0 := by
    simp only [Matrix.transpose_apply, Digraph.adjMatrix_apply]
    exact ite_eq_right_iff.mpr fun hadj ↦ absurd hadj (by decide)
  have hr : figOneDigraph.adjMatrix ℂ 0 1 = 1 := by
    simp only [Digraph.adjMatrix_apply]
    exact ite_eq_left_iff.mpr fun hnot ↦ absurd (by decide : figOneDigraph.Adj 0 1) hnot
  exact zero_ne_one (hl.symm.trans (h01.trans hr))

/-- Uniform out-intersection parameter table $d^{\rightarrow}_{ij}$ for `figOneDigraph`. -/
private def figOneDOut : ℕ → ℕ → ℕ
  | 0, 1 => 2
  | 1, 2 => 2
  | 2, 0 => 1
  | 2, 3 => 1
  | 3, 1 => 2
  | _, _ => 0

/-- Uniform in-intersection parameter table $d^{\leftarrow}_{ij}$ for `figOneDigraph`. -/
private def figOneDIn : ℕ → ℕ → ℕ
  | 0, 2 => 2
  | 1, 0 => 1
  | 1, 3 => 1
  | 2, 1 => 2
  | 3, 2 => 2
  | _, _ => 0

private lemma figOne_filter_counts :
    ∀ (j : Fin 4) (x y : Fin 6),
      #(Finset.univ.filter fun z : Fin 6 ↦
          figOneDigraph.Adj y z ∧ figOneDistVal x z = j.1) =
        figOneDOut (figOneDistVal x y) j.1 ∧
      #(Finset.univ.filter fun z : Fin 6 ↦
          figOneDigraph.Adj z y ∧ figOneDistVal x z = j.1) =
        figOneDIn (figOneDistVal x y) j.1 := by
  decide

/-- The $6$-vertex digraph `figOneDigraph` is a distance-regular digraph. -/
theorem figOneDigraph_isDistanceRegularDigraph : IsDistanceRegularDigraph figOneDigraph := by
  classical
  rw [isDistanceRegularDigraph_iff_uniform_params figOneDigraph_isStronglyConnected]
  refine ⟨fun i j ↦ figOneDOut i.1 j.1, fun i j ↦ figOneDIn i.1 j.1, fun i j x y hy ↦ ?_⟩
  have hy' : figOneDistVal x y = i.1 := (figOneDigraph_dist_eq x y).symm.trans hy
  have hj4 : j.1 < 4 := by
    have hj := j.2
    have hd := figOneDigraph_diam_eq_three
    omega
  obtain ⟨hout, hin⟩ := figOne_filter_counts ⟨j.1, hj4⟩ x y
  rw [hy'] at hout hin
  have hcard_out :
      Nat.card ↥(figOneDigraph.outNeighborSet y ∩ outSphere figOneDigraph j.1 x) =
        #(Finset.univ.filter fun z : Fin 6 ↦
          figOneDigraph.Adj y z ∧ figOneDistVal x z = j.1) := by
    rw [← Fintype.card_eq_nat_card]
    exact Fintype.card_of_subtype _ fun z ↦ by
      simp [figOneDigraph_dist_eq]
  have hcard_in :
      Nat.card ↥(figOneDigraph.inNeighborSet y ∩ outSphere figOneDigraph j.1 x) =
        #(Finset.univ.filter fun z : Fin 6 ↦
          figOneDigraph.Adj z y ∧ figOneDistVal x z = j.1) := by
    rw [← Fintype.card_eq_nat_card]
    exact Fintype.card_of_subtype _ fun z ↦ by
      simp [figOneDigraph_dist_eq]
  exact ⟨hcard_out.trans hout, hcard_in.trans hin⟩

end FigOneWitness

end Papers.arxiv_2404_03910
