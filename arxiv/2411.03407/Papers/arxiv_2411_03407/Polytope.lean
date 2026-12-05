module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jannik Irmai, Lucas Fabian Naumann, Bjoern
   Andres, "Chorded cycle facets of the clique partitioning polytope", arXiv:2411.03407 (v1),
   https://arxiv.org/abs/2411.03407. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Order.Partition.Finpartition

import PaperLib.Geometry.Convex.Polytope.NormalCone
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# The Clique Partitioning Polytope

Formalization of the polyhedral preliminaries for the clique partitioning problem on the complete
undirected graph $K_n = (V_n, E_n)$ on $n$ vertices:

- **Complete graph and edges**: `CompleteGraph`, `CompleteEdge`, `edgePair`, and the edge count
  $\lvert E_n \rvert = \binom{n}{2}$ (`card_completeEdge`).
- **Node partitions and characteristic vectors**: `inSamePart`, integer and real characteristic
  vectors `partitionIntVec` and `partitionVec` of node partitions $P$ of $V_n$, and injectivity
  of $P \mapsto x^P$ (`partitionVec_injective`).
- **Box and triangle inequality characterization**: `IsBinaryVec`, `BoxInequalities`,
  `TriangleInequalities`, and the Grötschel–Wakabayashi characterization showing that a binary
  vector in $\{0,1\}^{E_n}$ is the characteristic vector of a clique partition if and only if it
  satisfies all triangle inequalities (`isBinaryVec_triangleInequalities_iff`).
- **The clique partitioning polytope $\mathrm{CP}_n$**: `cliquePartitionPolytope`, convex-hull
  representation over node partitions (`cliquePartitionPolytope_eq_convexHull_range`), polytopality
  (`isPolytope_cliquePartitionPolytope`), exact characterization of extreme points
  (`extremePoints_cliquePartitionPolytope`), and full-dimensionality
  $\dim \mathrm{CP}_n = \lvert E_n \rvert = \binom{n}{2}$
  (`affineDim_cliquePartitionPolytope`, `affineDim_cliquePartitionPolytope_eq_choose`).
- **Valid inequalities and facets**: `ValidInequality`, `InducedFace`, `InducesFacet`, face
  exposedness and vertex-hull generation (`isFace_inducedFace_of_valid`,
  `inducedFace_eq_convexHull_partitions`), affine-dimension facet criterion
  (`inducesFacet_iff_affineDim`), uniqueness of facet normals up to scaling
  (`eq_of_inducesFacet_subset`), non-facetness via extra linear equations
  (`not_inducesFacet_of_extra_equation`), and sufficiency of normal uniqueness
  (`inducesFacet_of_unique_normal`), together with a facet witness on $K_3$.

## Main declarations

- `CompleteGraph`, `CompleteEdge`, `edgePair`, `card_completeEdge`: complete graph on `Fin n` and
  its $\binom{n}{2}$ edges.
- `inSamePart`, `partitionIntVec`, `partitionVec`, `partitionVec_injective`: node partitions and
  their characteristic vectors.
- `IsBinaryVec`, `BoxInequalities`, `TriangleInequalities`,
  `isBinaryVec_triangleInequalities_iff`: binary, box, and triangle inequalities and the
  characteristic-vector characterization.
- `cliquePartitionPolytope`, `cliquePartitionPolytope_eq_convexHull_range`,
  `isPolytope_cliquePartitionPolytope`, `extremePoints_cliquePartitionPolytope`,
  `affineDim_cliquePartitionPolytope`, `affineDim_cliquePartitionPolytope_eq_choose`: the clique
  partitioning polytope, its vertices, and its full dimensionality.
- `ValidInequality`, `InducedFace`, `InducesFacet`, `validInequality_iff_forall_partition`,
  `isFace_inducedFace_of_valid`, `inducedFace_eq_convexHull_partitions`,
  `inducesFacet_iff_affineDim`, `eq_of_inducesFacet_subset`,
  `not_inducesFacet_of_extra_equation`, `inducesFacet_of_unique_normal`: valid inequalities,
  induced faces, and facet criteria.

## Source correspondence

- `sections/preliminaries.tex` (`arXiv:2411.03407v1`, Section 3):
  complete graph $K_n$, characteristic vectors $x^P$, binary/triangle characterization of clique
  partitions, clique partitioning polytope $\mathrm{CP}_n$, extreme points, full-dimensionality,
  and facet-inducing inequalities.
-/

@[expose] public section

open Finset Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2411_03407

/-! ### 1. Complete graph $K_n = (V_n, E_n)$ on `Fin n` -/

section CompleteGraph

/-- The complete undirected graph $K_n$ on vertex set $V_n = \{0, \dots, n - 1\}$. -/
abbrev CompleteGraph (n : ℕ) : SimpleGraph (Fin n) := SimpleGraph.completeGraph (Fin n)

/-- The edge type $E_n$ of the complete graph $K_n$. -/
abbrev CompleteEdge (n : ℕ) : Type := (CompleteGraph n).edgeSet

/-- The undirected edge $\{i, j\} \in E_n$ formed by two distinct vertices $i \ne j$ in $K_n$. -/
def edgePair {n : ℕ} (i j : Fin n) (hij : i ≠ j) : CompleteEdge n :=
  ⟨s(i, j), (CompleteGraph n).mem_edgeSet.mpr hij⟩

/-- Definitional unfolding of `edgePair`. -/
theorem edgePair_def {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    edgePair i j hij = ⟨s(i, j), (CompleteGraph n).mem_edgeSet.mpr hij⟩ := rfl

/-- Swapping the endpoints of `edgePair` yields the same undirected edge. -/
theorem edgePair_symm {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    edgePair j i hij.symm = edgePair i j hij :=
  Subtype.ext Sym2.eq_swap

/-- Underlying unordered pair of `edgePair i j hij`. -/
@[simp]
theorem coe_edgePair {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    ((edgePair i j hij : CompleteEdge n) : Sym2 (Fin n)) = s(i, j) := rfl

/-- Equality characterization for `edgePair`. -/
theorem edgePair_eq_iff {n : ℕ} {i j k l : Fin n} (hij : i ≠ j) (hkl : k ≠ l) :
    edgePair i j hij = edgePair k l hkl ↔ (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  simp only [Subtype.ext_iff, coe_edgePair, Sym2.eq_iff]

/-- Every edge of $K_n$ has the form `edgePair i j hij` for some distinct $i, j$. -/
theorem exists_edgePair {n : ℕ} (e : CompleteEdge n) :
    ∃ (i j : Fin n) (hij : i ≠ j), e = edgePair i j hij := by
  rcases e with ⟨⟨i, j⟩, hij⟩
  rw [(CompleteGraph n).mem_edgeSet] at hij
  exact ⟨i, j, hij, rfl⟩

/-- Induction / case principle for edges of $K_n$. -/
theorem CompleteEdge.ind {n : ℕ} {P : CompleteEdge n → Prop}
    (h : ∀ (i j : Fin n) (hij : i ≠ j), P (edgePair i j hij)) (e : CompleteEdge n) : P e := by
  obtain ⟨i, j, hij, rfl⟩ := exists_edgePair e
  exact h i j hij

/-- The number of edges of the complete graph $K_n$ is $\binom{n}{2}$. -/
theorem card_completeEdge (n : ℕ) : Fintype.card (CompleteEdge n) = n.choose 2 := by
  rw [SimpleGraph.card_edgeSet]
  change #(⊤ : SimpleGraph (Fin n)).edgeFinset = n.choose 2
  rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]

end CompleteGraph

/-! ### 2. Node partitions $P$ and characteristic vectors $x^P$ -/

section Partitions

/-- Two vertices $i, j \in V_n$ lie in the same part of a partition $P$ of $V_n$. -/
def inSamePart {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) (i j : Fin n) : Prop :=
  ∃ U ∈ P.parts, i ∈ U ∧ j ∈ U

/-- Definitional unfolding of `inSamePart`. -/
theorem inSamePart_def {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) (i j : Fin n) :
    inSamePart P i j = (∃ U ∈ P.parts, i ∈ U ∧ j ∈ U) := rfl

/-- Decidability of `inSamePart P i j` via membership in parts of `P`. -/
instance decidableInSamePart {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n)))
    (i j : Fin n) : Decidable (inSamePart P i j) :=
  inferInstanceAs (Decidable (∃ U ∈ P.parts, i ∈ U ∧ j ∈ U))

/-- Two vertices lie in the same part of $P$ if and only if their assigned parts coincide. -/
theorem inSamePart_iff_part_eq {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n)))
    (i j : Fin n) : inSamePart P i j ↔ P.part i = P.part j := by
  rw [inSamePart_def]
  have hmem : (∃ U ∈ P.parts, i ∈ U ∧ j ∈ U) ↔ i ∈ P.part j := P.mem_part_iff_exists.symm
  rw [hmem]
  exact P.mem_part_iff_part_eq_part (Finset.mem_univ i) (Finset.mem_univ j)

/-- Every vertex lies in the same part of $P$ as itself. -/
@[simp]
theorem inSamePart_self {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) (i : Fin n) :
    inSamePart P i i :=
  (inSamePart_iff_part_eq P i i).mpr rfl

/-- The relation `inSamePart P` is symmetric. -/
theorem inSamePart_comm {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) (i j : Fin n) :
    inSamePart P i j ↔ inSamePart P j i := by
  simp only [inSamePart_iff_part_eq, eq_comm]

/-- Symmetry helper for `inSamePart`. -/
theorem inSamePart.symm {n : ℕ} {P : Finpartition (Finset.univ : Finset (Fin n))}
    {i j : Fin n} (h : inSamePart P i j) : inSamePart P j i :=
  (inSamePart_comm P i j).mp h

/-- The relation `inSamePart P` is transitive. -/
theorem inSamePart_trans {n : ℕ} {P : Finpartition (Finset.univ : Finset (Fin n))}
    {i j k : Fin n} (hij : inSamePart P i j) (hjk : inSamePart P j k) :
    inSamePart P i k := by
  rw [inSamePart_iff_part_eq] at hij hjk ⊢
  exact hij.trans hjk

/-- Transitivity helper for `inSamePart`. -/
theorem inSamePart.trans {n : ℕ} {P : Finpartition (Finset.univ : Finset (Fin n))}
    {i j k : Fin n} (hij : inSamePart P i j) (hjk : inSamePart P j k) :
    inSamePart P i k :=
  inSamePart_trans hij hjk

/-- The integer characteristic vector $x^P \in \mathbb{Z}^{E_n}$ of a node partition $P$. -/
noncomputable def partitionIntVec {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) : CompleteEdge n → ℤ :=
  fun e ↦
    Sym2.lift
      ⟨fun i j ↦ if inSamePart P i j then 1 else 0,
       fun i j ↦ by simp only [inSamePart_comm]⟩
      e.1

/-- Definitional unfolding of `partitionIntVec`. -/
theorem partitionIntVec_def {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n)))
    (e : CompleteEdge n) :
    partitionIntVec P e =
      Sym2.lift
        ⟨fun i j ↦ if inSamePart P i j then 1 else 0,
         fun i j ↦ by simp only [inSamePart_comm]⟩
        e.1 := rfl

/-- Evaluation of `partitionIntVec P` on an edge `edgePair i j hij`. -/
@[simp]
theorem partitionIntVec_edgePair {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n)))
    (i j : Fin n) (hij : i ≠ j) :
    partitionIntVec P (edgePair i j hij) = if inSamePart P i j then 1 else 0 := rfl

/-- The real characteristic vector $x^P \in \mathbb{R}^{E_n}$ induced by a node partition $P$.
-/
noncomputable def partitionVec {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) : CompleteEdge n → ℝ :=
  fun e ↦
    Sym2.lift
      ⟨fun i j ↦ if inSamePart P i j then 1 else 0,
       fun i j ↦ by simp only [inSamePart_comm]⟩
      e.1

/-- Definitional unfolding of `partitionVec`. -/
theorem partitionVec_def {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n)))
    (e : CompleteEdge n) :
    partitionVec P e =
      Sym2.lift
        ⟨fun i j ↦ if inSamePart P i j then 1 else 0,
         fun i j ↦ by simp only [inSamePart_comm]⟩
        e.1 := rfl

/-- Evaluation of `partitionVec P` on an edge `edgePair i j hij`. -/
@[simp]
theorem partitionVec_edgePair {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n)))
    (i j : Fin n) (hij : i ≠ j) :
    partitionVec P (edgePair i j hij) = if inSamePart P i j then 1 else 0 := rfl

/-- Characterization of when `partitionVec P` takes value `1` on `edgePair i j hij`. -/
theorem partitionVec_edgePair_eq_one_iff {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) (i j : Fin n) (hij : i ≠ j) :
    partitionVec P (edgePair i j hij) = 1 ↔ inSamePart P i j := by
  rw [partitionVec_edgePair]
  split_ifs with h <;> simp [h]

/-- Characterization of when `partitionVec P` takes value `0` on `edgePair i j hij`. -/
theorem partitionVec_edgePair_eq_zero_iff {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) (i j : Fin n) (hij : i ≠ j) :
    partitionVec P (edgePair i j hij) = 0 ↔ ¬ inSamePart P i j := by
  rw [partitionVec_edgePair]
  split_ifs with h <;> simp [h]

/-- Characterization of when `partitionIntVec P` takes value `1` on `edgePair i j hij`. -/
theorem partitionIntVec_edgePair_eq_one_iff {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) (i j : Fin n) (hij : i ≠ j) :
    partitionIntVec P (edgePair i j hij) = 1 ↔ inSamePart P i j := by
  rw [partitionIntVec_edgePair]
  split_ifs with h <;> simp [h]

/-- Characterization of when `partitionIntVec P` takes value `0` on `edgePair i j hij`. -/
theorem partitionIntVec_edgePair_eq_zero_iff {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) (i j : Fin n) (hij : i ≠ j) :
    partitionIntVec P (edgePair i j hij) = 0 ↔ ¬ inSamePart P i j := by
  rw [partitionIntVec_edgePair]
  split_ifs with h <;> simp [h]

/-- The real characteristic vector `partitionVec P` is the integer cast of `partitionIntVec P`. -/
theorem partitionVec_eq_intCast {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n)))
    (e : CompleteEdge n) :
    partitionVec P e = (partitionIntVec P e : ℝ) := by
  induction e using CompleteEdge.ind with
  | h i j hij =>
    simp only [partitionVec_edgePair, partitionIntVec_edgePair]
    split_ifs <;> simp

private lemma finpartition_eq_of_inSamePart_iff {n : ℕ}
    {P₁ P₂ : Finpartition (Finset.univ : Finset (Fin n))}
    (h : ∀ i j : Fin n, inSamePart P₁ i j ↔ inSamePart P₂ i j) : P₁ = P₂ := by
  have hpart : ∀ i : Fin n, P₁.part i = P₂.part i := by
    intro i
    ext j
    rw [P₁.mem_part_iff_exists, P₂.mem_part_iff_exists]
    exact h j i
  ext U
  constructor
  · intro hU
    obtain ⟨i, hi⟩ := P₁.nonempty_of_mem_parts hU
    rw [← P₁.part_eq_of_mem hU hi, hpart i]
    exact P₂.part_mem.mpr (Finset.mem_univ i)
  · intro hU
    obtain ⟨i, hi⟩ := P₂.nonempty_of_mem_parts hU
    rw [← P₂.part_eq_of_mem hU hi, ← hpart i]
    exact P₁.part_mem.mpr (Finset.mem_univ i)

/-- The map $P \mapsto x^P$ from node partitions of $V_n$ to $\mathbb{R}^{E_n}$ is injective. -/
theorem partitionVec_injective {n : ℕ} : Function.Injective (@partitionVec n) := by
  intro P₁ P₂ hvec
  apply finpartition_eq_of_inSamePart_iff
  intro i j
  by_cases hij : i = j
  · subst hij; simp
  · have hval := congrFun hvec (edgePair i j hij)
    simp only [partitionVec_edgePair] at hval
    split_ifs at hval with h1 h2 <;> simp_all

end Partitions

/-! ### 3. Binary vectors, box inequalities, and triangle inequalities -/

section Inequalities

/-- A vector $x \in \mathbb{R}^{E_n}$ is binary ($x \in \{0, 1\}^{E_n}$) if each coordinate equals
$0$ or $1$. -/
def IsBinaryVec {n : ℕ} (x : CompleteEdge n → ℝ) : Prop :=
  ∀ e : CompleteEdge n, x e = 0 ∨ x e = 1

/-- Definitional unfolding of `IsBinaryVec`. -/
theorem isBinaryVec_def {n : ℕ} (x : CompleteEdge n → ℝ) :
    IsBinaryVec x = (∀ e : CompleteEdge n, x e = 0 ∨ x e = 1) := rfl

/-- Characterization of `IsBinaryVec`. -/
@[simp, grind =]
theorem isBinaryVec_iff {n : ℕ} {x : CompleteEdge n → ℝ} :
    IsBinaryVec x ↔ ∀ e : CompleteEdge n, x e = 0 ∨ x e = 1 := Iff.rfl

/-- The box inequalities $0 \le x_{\{i,j\}} \le 1$ for all edges $\{i, j\} \in E_n$. -/
def BoxInequalities {n : ℕ} (x : CompleteEdge n → ℝ) : Prop :=
  ∀ e : CompleteEdge n, 0 ≤ x e ∧ x e ≤ 1

/-- Definitional unfolding of `BoxInequalities`. -/
theorem boxInequalities_def {n : ℕ} (x : CompleteEdge n → ℝ) :
    BoxInequalities x = (∀ e : CompleteEdge n, 0 ≤ x e ∧ x e ≤ 1) := rfl

/-- Characterization of `BoxInequalities`. -/
@[simp, grind =]
theorem boxInequalities_iff {n : ℕ} {x : CompleteEdge n → ℝ} :
    BoxInequalities x ↔ ∀ e : CompleteEdge n, 0 ≤ x e ∧ x e ≤ 1 := Iff.rfl

/-- The triangle inequalities $x_{\{i,j\}} + x_{\{j,k\}} - x_{\{i,k\}} \le 1$ for all pairwise
distinct vertices $i, j, k \in V_n$. -/
def TriangleInequalities {n : ℕ} (x : CompleteEdge n → ℝ) : Prop :=
  ∀ i j k : Fin n, ∀ (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k),
    x (edgePair i j hij) + x (edgePair j k hjk) - x (edgePair i k hik) ≤ 1

/-- Definitional unfolding of `TriangleInequalities`. -/
theorem triangleInequalities_def {n : ℕ} (x : CompleteEdge n → ℝ) :
    TriangleInequalities x =
      (∀ i j k : Fin n, ∀ (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k),
        x (edgePair i j hij) + x (edgePair j k hjk) - x (edgePair i k hik) ≤ 1) := rfl

/-- Characterization of `TriangleInequalities`. -/
@[simp, grind =]
theorem triangleInequalities_iff {n : ℕ} {x : CompleteEdge n → ℝ} :
    TriangleInequalities x ↔
      ∀ i j k : Fin n, ∀ (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k),
        x (edgePair i j hij) + x (edgePair j k hjk) - x (edgePair i k hik) ≤ 1 := Iff.rfl

/-- Every binary vector satisfies the box inequalities $0 \le x_e \le 1$. -/
theorem IsBinaryVec.boxInequalities {n : ℕ} {x : CompleteEdge n → ℝ} (hx : IsBinaryVec x) :
    BoxInequalities x := by
  intro e
  rcases hx e with h0 | h1
  · rw [h0]; norm_num
  · rw [h1]; norm_num

/-- Every characteristic vector $x^P$ is a binary vector. -/
theorem partitionVec_isBinaryVec {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) :
    IsBinaryVec (partitionVec P) := by
  intro e
  induction e using CompleteEdge.ind with
  | h i j hij =>
    simp only [partitionVec_edgePair]
    split_ifs <;> simp

/-- Every characteristic vector $x^P$ satisfies the box inequalities. -/
theorem partitionVec_boxInequalities {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) :
    BoxInequalities (partitionVec P) :=
  (partitionVec_isBinaryVec P).boxInequalities

/-- Every characteristic vector $x^P$ satisfies all triangle inequalities. -/
theorem partitionVec_triangleInequalities {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    TriangleInequalities (partitionVec P) := by
  intro i j k hij hjk hik
  simp only [partitionVec_edgePair]
  split_ifs with h1 h2 h3 <;> norm_num
  exact h3 (h1.trans h2)

/-- A binary vector $x \in \{0, 1\}^{E_n}$ is the characteristic vector of a clique partition of
$K_n$ if and only if it satisfies all triangle inequalities. -/
theorem isBinaryVec_triangleInequalities_iff {n : ℕ} {x : CompleteEdge n → ℝ}
    (hx : IsBinaryVec x) :
    (∃ P : Finpartition (Finset.univ : Finset (Fin n)), x = partitionVec P) ↔
      TriangleInequalities x := by
  constructor
  · rintro ⟨P, rfl⟩
    exact partitionVec_triangleInequalities P
  · intro htri
    let S : Setoid (Fin n) :=
      { r := fun i j ↦ i = j ∨ ∃ hij : i ≠ j, x (edgePair i j hij) = 1
        iseqv :=
          { refl := fun _ ↦ Or.inl rfl
            symm := by
              rintro i j (rfl | ⟨hij, h1⟩)
              · exact Or.inl rfl
              · refine Or.inr ⟨hij.symm, ?_⟩
                rw [edgePair_symm]
                exact h1
            trans := by
              rintro i j k (rfl | ⟨hij, hij1⟩) (rfl | ⟨hjk, hjk1⟩)
              · exact Or.inl rfl
              · exact Or.inr ⟨hjk, hjk1⟩
              · exact Or.inr ⟨hij, hij1⟩
              · by_cases hik : i = k
                · exact Or.inl hik
                · refine Or.inr ⟨hik, ?_⟩
                  have hle := htri i j k hij hjk hik
                  rw [hij1, hjk1] at hle
                  rcases hx (edgePair i k hik) with h0 | h1
                  · linarith
                  · exact h1 } }
    classical
    let P : Finpartition (Finset.univ : Finset (Fin n)) := Finpartition.ofSetoid S
    refine ⟨P, ?_⟩
    ext e
    induction e using CompleteEdge.ind with
    | h i j hij =>
      rw [partitionVec_edgePair]
      have hsame : inSamePart P i j ↔ x (edgePair i j hij) = 1 := by
        rw [inSamePart_iff_part_eq, ← P.mem_part_iff_part_eq_part
          (Finset.mem_univ i) (Finset.mem_univ j)]
        dsimp [P]
        rw [Finpartition.mem_part_ofSetoid_iff_rel]
        change (j = i ∨ ∃ hji : j ≠ i, x (edgePair j i hji) = 1) ↔ x (edgePair i j hij) = 1
        refine ⟨fun h ↦ ?_, fun h1 ↦ Or.inr ⟨hij.symm, ?_⟩⟩
        · obtain ⟨hji, h1⟩ := h.resolve_left hij.symm
          have hswap : edgePair j i hji = edgePair i j hij := Subtype.ext Sym2.eq_swap
          rwa [hswap] at h1
        · rw [edgePair_symm]
          exact h1
      split_ifs with hs
      · exact hsame.mp hs
      · exact (hx (edgePair i j hij)).resolve_right fun h1 ↦ hs (hsame.mpr h1)

end Inequalities

/-! ### 4. Clique partitioning polytope $\mathrm{CP}_n$ -/

section Polytope

/-- The clique partitioning polytope $\mathrm{CP}_n \subseteq \mathbb{R}^{E_n}$: the convex hull
of all binary vectors satisfying the triangle inequalities. -/
def cliquePartitionPolytope (n : ℕ) : Set (CompleteEdge n → ℝ) :=
  convexHull ℝ {x : CompleteEdge n → ℝ | IsBinaryVec x ∧ TriangleInequalities x}

/-- Definitional unfolding of `cliquePartitionPolytope`. -/
theorem cliquePartitionPolytope_def (n : ℕ) :
    cliquePartitionPolytope n =
      convexHull ℝ {x : CompleteEdge n → ℝ | IsBinaryVec x ∧ TriangleInequalities x} := rfl

/-- The clique partitioning polytope $\mathrm{CP}_n$ equals the convex hull of the characteristic
vectors $\{x^P\}$ of all node partitions $P$ of $V_n$. -/
theorem cliquePartitionPolytope_eq_convexHull_range (n : ℕ) :
    cliquePartitionPolytope n = convexHull ℝ (Set.range (@partitionVec n)) := by
  rw [cliquePartitionPolytope_def]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_range, eq_comm]
  exact ⟨fun ⟨hbin, htri⟩ ↦ (isBinaryVec_triangleInequalities_iff hbin).mpr htri,
    fun ⟨P, hP⟩ ↦ hP ▸ ⟨partitionVec_isBinaryVec P, partitionVec_triangleInequalities P⟩⟩

/-- Every characteristic vector $x^P$ belongs to $\mathrm{CP}_n$. -/
theorem partitionVec_mem_cliquePartitionPolytope {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    partitionVec P ∈ cliquePartitionPolytope n := by
  rw [cliquePartitionPolytope_eq_convexHull_range]
  exact subset_convexHull ℝ _ (Set.mem_range_self P)

/-- The clique partitioning polytope $\mathrm{CP}_n$ is convex. -/
theorem convex_cliquePartitionPolytope (n : ℕ) : Convex ℝ (cliquePartitionPolytope n) :=
  convex_convexHull ℝ _

/-- The discrete partition $\bot$ of $V_n$ induces the zero vector in $\mathbb{R}^{E_n}$. -/
@[simp]
theorem partitionVec_bot (n : ℕ) :
    partitionVec (⊥ : Finpartition (Finset.univ : Finset (Fin n))) = 0 := by
  ext e
  induction e using CompleteEdge.ind with
  | h i j hij =>
    simp only [partitionVec_edgePair, Pi.zero_apply, ite_eq_right_iff, one_ne_zero]
    rintro ⟨U, hU, hi, hj⟩
    obtain ⟨k, -, rfl⟩ := Finpartition.mem_bot_iff.mp hU
    exact hij ((Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm)

/-- The zero vector belongs to $\mathrm{CP}_n$. -/
theorem zero_mem_cliquePartitionPolytope (n : ℕ) :
    (0 : CompleteEdge n → ℝ) ∈ cliquePartitionPolytope n :=
  partitionVec_bot n ▸ partitionVec_mem_cliquePartitionPolytope ⊥

/-- The clique partitioning polytope $\mathrm{CP}_n$ is nonempty for every $n \in \mathbb{N}$. -/
theorem cliquePartitionPolytope_nonempty (n : ℕ) : (cliquePartitionPolytope n).Nonempty :=
  ⟨0, zero_mem_cliquePartitionPolytope n⟩

/-- The clique partitioning polytope $\mathrm{CP}_n$ is a convex polytope (`Convex.IsPolytope`). -/
theorem isPolytope_cliquePartitionPolytope (n : ℕ) :
    Convex.IsPolytope (cliquePartitionPolytope n) := by
  classical
  refine ⟨(Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin n)))).image
    (@partitionVec n), ?_⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ,
    ← cliquePartitionPolytope_eq_convexHull_range]

/-- The clique partitioning polytope $\mathrm{CP}_n$ is compact. -/
theorem isCompact_cliquePartitionPolytope (n : ℕ) : IsCompact (cliquePartitionPolytope n) :=
  (isPolytope_cliquePartitionPolytope n).isCompact

/-- Every point of $\mathrm{CP}_n$ satisfies the box inequalities $0 \le x_e \le 1$. -/
theorem boxInequalities_of_mem_cliquePartitionPolytope {n : ℕ} {x : CompleteEdge n → ℝ}
    (hx : x ∈ cliquePartitionPolytope n) : BoxInequalities x := by
  have hconv : Convex ℝ {y : CompleteEdge n → ℝ | BoxInequalities y} := by
    intro y₁ hy₁ y₂ hy₂ a b ha hb hab e
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ⟨add_nonneg (mul_nonneg ha (hy₁ e).1) (mul_nonneg hb (hy₂ e).1),
      by nlinarith [(hy₁ e).2, (hy₂ e).2]⟩
  refine convexHull_min ?_ hconv hx
  rintro y ⟨hbin, _⟩
  exact hbin.boxInequalities

/-- Every point of $\mathrm{CP}_n$ satisfies the triangle inequalities. -/
theorem triangleInequalities_of_mem_cliquePartitionPolytope {n : ℕ} {x : CompleteEdge n → ℝ}
    (hx : x ∈ cliquePartitionPolytope n) : TriangleInequalities x := by
  have hconv : Convex ℝ {y : CompleteEdge n → ℝ | TriangleInequalities y} := by
    intro y₁ hy₁ y₂ hy₂ a b ha hb hab i j k hij hjk hik
    have h1 := hy₁ i j k hij hjk hik
    have h2 := hy₂ i j k hij hjk hik
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith
  refine convexHull_min ?_ hconv hx
  rintro y ⟨_, htri⟩
  exact htri

/-- The extreme points (vertices) of $\mathrm{CP}_n$ are precisely the characteristic vectors
$x^P$ of clique partitions $P$. -/
theorem extremePoints_cliquePartitionPolytope (n : ℕ) :
    (cliquePartitionPolytope n).extremePoints ℝ = Set.range (@partitionVec n) := by
  refine Subset.antisymm ?_ ?_
  · rw [cliquePartitionPolytope_eq_convexHull_range]
    exact extremePoints_convexHull_subset
  · rintro _ ⟨P, rfl⟩
    rw [mem_extremePoints_iff_left]
    refine ⟨partitionVec_mem_cliquePartitionPolytope P,
      fun y₁ hy₁ _ hy₂ ⟨a, b, ha, hb, hab, hmix⟩ ↦ ?_⟩
    have hbox₁ := boxInequalities_of_mem_cliquePartitionPolytope hy₁
    have hbox₂ := boxInequalities_of_mem_cliquePartitionPolytope hy₂
    have hbin := partitionVec_isBinaryVec P
    ext e
    have he := congrFun hmix e
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at he
    rcases hbin e with h0 | h1
    · rw [h0] at he ⊢
      nlinarith [(hbox₁ e).1, (hbox₂ e).1]
    · rw [h1] at he ⊢
      nlinarith [(hbox₁ e).2, (hbox₂ e).2]

private def singleEdgeSetoid {n : ℕ} (e : CompleteEdge n) : Setoid (Fin n) where
  r u v := u = v ∨ s(u, v) = e.1
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := by
        rintro u v (rfl | h)
        · exact Or.inl rfl
        · exact Or.inr (Sym2.eq_swap.trans h)
      trans := by
        rintro u v w (rfl | huv) (rfl | hvw)
        · exact Or.inl rfl
        · exact Or.inr hvw
        · exact Or.inr huv
        · have heq : s(u, v) = s(v, w) := huv.trans hvw.symm
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, -⟩
          · obtain ⟨i, j, hij, he⟩ := exists_edgePair e
            have hdiag : s(u, u) = s(i, j) := huv.trans (congrArg Subtype.val he)
            rw [Sym2.eq_iff] at hdiag
            rcases hdiag with ⟨rfl, h⟩ | ⟨rfl, h⟩
            · exact absurd h hij
            · exact absurd h.symm hij
          · exact Or.inl rfl }

private instance decidableSingleEdgeSetoid {n : ℕ} (e : CompleteEdge n) :
    DecidableRel (singleEdgeSetoid e).r :=
  fun u v ↦ inferInstanceAs (Decidable (u = v ∨ s(u, v) = e.1))

private def singleEdgePartition {n : ℕ} (e : CompleteEdge n) :
    Finpartition (Finset.univ : Finset (Fin n)) :=
  Finpartition.ofSetoid (singleEdgeSetoid e)

private lemma partitionVec_singleEdgePartition {n : ℕ} (e : CompleteEdge n) :
    partitionVec (singleEdgePartition e) = Pi.single e 1 := by
  ext e'
  induction e' using CompleteEdge.ind with
  | h u v huv =>
    rw [partitionVec_edgePair]
    have hsame : inSamePart (singleEdgePartition e) u v ↔ edgePair u v huv = e := by
      rw [inSamePart_iff_part_eq, ← (singleEdgePartition e).mem_part_iff_part_eq_part
        (Finset.mem_univ u) (Finset.mem_univ v)]
      dsimp [singleEdgePartition]
      rw [Finpartition.mem_part_ofSetoid_iff_rel]
      change (v = u ∨ s(v, u) = e.1) ↔ edgePair u v huv = e
      rw [Sym2.eq_swap, Subtype.ext_iff, coe_edgePair]
      exact ⟨fun h ↦ h.resolve_left huv.symm, fun h ↦ Or.inr h⟩
    by_cases he : edgePair u v huv = e
    · subst he
      simp [hsame.mpr rfl]
    · simp [hsame.not.mpr he, Pi.single_eq_of_ne he]

/-- Every standard unit vector `Pi.single e 1` belongs to $\mathrm{CP}_n$. -/
theorem single_mem_cliquePartitionPolytope {n : ℕ} (e : CompleteEdge n) :
    Pi.single e (1 : ℝ) ∈ cliquePartitionPolytope n :=
  partitionVec_singleEdgePartition e ▸
    partitionVec_mem_cliquePartitionPolytope (singleEdgePartition e)

private lemma vectorSpan_cliquePartitionPolytope_eq_top (n : ℕ) :
    vectorSpan ℝ (cliquePartitionPolytope n) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx : x = ∑ e : CompleteEdge n, x e • Pi.single e (1 : ℝ) := by
    ext e'
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hx]
  refine Submodule.sum_mem _ fun e _ ↦ Submodule.smul_mem _ (x e) ?_
  simpa using vsub_mem_vectorSpan ℝ (single_mem_cliquePartitionPolytope e)
    (zero_mem_cliquePartitionPolytope n)

/-- The clique partitioning polytope $\mathrm{CP}_n$ is full-dimensional: its affine dimension
equals $\lvert E_n \rvert$. -/
theorem affineDim_cliquePartitionPolytope (n : ℕ) :
    Convex.affineDim (cliquePartitionPolytope n) = Fintype.card (CompleteEdge n) := by
  rw [Convex.affineDim_def, vectorSpan_cliquePartitionPolytope_eq_top, finrank_top,
    Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Module.finrank_self, mul_one]

/-- The affine dimension of $\mathrm{CP}_n$ equals $\binom{n}{2}$. -/
theorem affineDim_cliquePartitionPolytope_eq_choose (n : ℕ) :
    Convex.affineDim (cliquePartitionPolytope n) = n.choose 2 := by
  rw [affineDim_cliquePartitionPolytope, card_completeEdge]

end Polytope

/-! ### 5. Valid inequalities and facet-inducing inequalities -/

section Facets

/-- A linear inequality $a^\top x \le \alpha$ is valid for $\mathrm{CP}_n$ if $a \cdot x \le \alpha$
for all $x \in \mathrm{CP}_n$. -/
def ValidInequality {n : ℕ} (a : CompleteEdge n → ℝ) (α : ℝ) : Prop :=
  ∀ x ∈ cliquePartitionPolytope n, a ⬝ᵥ x ≤ α

/-- Definitional unfolding of `ValidInequality`. -/
theorem validInequality_def {n : ℕ} (a : CompleteEdge n → ℝ) (α : ℝ) :
    ValidInequality a α = (∀ x ∈ cliquePartitionPolytope n, a ⬝ᵥ x ≤ α) := rfl

/-- Characterization of `ValidInequality`. -/
@[simp, grind =]
theorem validInequality_iff {n : ℕ} {a : CompleteEdge n → ℝ} {α : ℝ} :
    ValidInequality a α ↔ ∀ x ∈ cliquePartitionPolytope n, a ⬝ᵥ x ≤ α := Iff.rfl

/-- The face $\{x \in \mathrm{CP}_n \mid a \cdot x = \alpha\}$ of $\mathrm{CP}_n$ induced by
$a^\top x \le \alpha$. -/
def InducedFace {n : ℕ} (a : CompleteEdge n → ℝ) (α : ℝ) : Set (CompleteEdge n → ℝ) :=
  {x ∈ cliquePartitionPolytope n | a ⬝ᵥ x = α}

/-- Definitional unfolding of `InducedFace`. -/
theorem inducedFace_def {n : ℕ} (a : CompleteEdge n → ℝ) (α : ℝ) :
    InducedFace a α = {x ∈ cliquePartitionPolytope n | a ⬝ᵥ x = α} := rfl

/-- Membership characterization for `InducedFace`. -/
@[simp, grind =]
theorem mem_inducedFace_iff {n : ℕ} {a : CompleteEdge n → ℝ} {α : ℝ}
    {x : CompleteEdge n → ℝ} :
    x ∈ InducedFace a α ↔ x ∈ cliquePartitionPolytope n ∧ a ⬝ᵥ x = α := Iff.rfl

/-- An inequality $a^\top x \le \alpha$ induces a facet of $\mathrm{CP}_n$ if it is valid for
$\mathrm{CP}_n$ and its induced face is a facet of $\mathrm{CP}_n$. -/
def InducesFacet {n : ℕ} (a : CompleteEdge n → ℝ) (α : ℝ) : Prop :=
  ValidInequality a α ∧ Convex.IsFacet (cliquePartitionPolytope n) (InducedFace a α)

/-- Definitional unfolding of `InducesFacet`. -/
theorem inducesFacet_def {n : ℕ} (a : CompleteEdge n → ℝ) (α : ℝ) :
    InducesFacet a α =
      (ValidInequality a α ∧ Convex.IsFacet (cliquePartitionPolytope n) (InducedFace a α)) := rfl

/-- Characterization of `InducesFacet`. -/
@[simp, grind =]
theorem inducesFacet_iff {n : ℕ} {a : CompleteEdge n → ℝ} {α : ℝ} :
    InducesFacet a α ↔
      ValidInequality a α ∧ Convex.IsFacet (cliquePartitionPolytope n) (InducedFace a α) := Iff.rfl

private def dotLinearMap {n : ℕ} (a : CompleteEdge n → ℝ) : (CompleteEdge n → ℝ) →ₗ[ℝ] ℝ where
  toFun x := a ⬝ᵥ x
  map_add' x y := dotProduct_add a x y
  map_smul' c x := by simp [dotProduct_smul]

/-- An inequality $a^\top x \le \alpha$ is valid for $\mathrm{CP}_n$ if and only if
$a^\top x^P \le \alpha$ for every node partition $P$ of $V_n$. -/
theorem validInequality_iff_forall_partition {n : ℕ} (a : CompleteEdge n → ℝ) (α : ℝ) :
    ValidInequality a α ↔
      ∀ P : Finpartition (Finset.univ : Finset (Fin n)), a ⬝ᵥ partitionVec P ≤ α := by
  refine ⟨fun h P ↦ h (partitionVec P) (partitionVec_mem_cliquePartitionPolytope P), fun h ↦ ?_⟩
  rw [validInequality_iff, cliquePartitionPolytope_eq_convexHull_range]
  have hconv : Convex ℝ {x : CompleteEdge n → ℝ | a ⬝ᵥ x ≤ α} :=
    (convex_Iic α).linear_preimage (dotLinearMap a)
  exact convexHull_min (by rintro _ ⟨P, rfl⟩; exact h P) hconv

/-- For a valid inequality $a^\top x \le \alpha$, the induced face $\{x \in \mathrm{CP}_n \mid
a^\top x = \alpha\}$ is an exposed face of $\mathrm{CP}_n$. -/
theorem isFace_inducedFace_of_valid {n : ℕ} {a : CompleteEdge n → ℝ} {α : ℝ}
    (hvalid : ValidInequality a α) :
    Convex.IsFace (cliquePartitionPolytope n) (InducedFace a α) := by
  rintro ⟨x₀, hx₀P, hx₀eq⟩
  refine ⟨(dotLinearMap a).toContinuousLinearMap, ?_⟩
  ext x
  simp only [mem_inducedFace_iff, Set.mem_ofPred_eq]
  refine and_congr_right fun hxP ↦ ⟨fun hax y hyP ↦ ?_, fun hmax ↦ ?_⟩
  · exact (hvalid y hyP).trans_eq hax.symm
  · exact le_antisymm (hvalid x hxP) (hx₀eq ▸ hmax x₀ hx₀P)

/-- The face induced by a valid inequality $a^\top x \le \alpha$ equals the convex hull of the
characteristic vectors $x^P$ of partitions $P$ satisfying $a^\top x^P = \alpha$. -/
theorem inducedFace_eq_convexHull_partitions {n : ℕ} {a : CompleteEdge n → ℝ} {α : ℝ}
    (hvalid : ValidInequality a α) :
    InducedFace a α =
      convexHull ℝ (partitionVec ''
        {P : Finpartition (Finset.univ : Finset (Fin n)) | a ⬝ᵥ partitionVec P = α}) := by
  have hface := isFace_inducedFace_of_valid hvalid
  rw [hface.eq_convexHull_extremePoints (isPolytope_cliquePartitionPolytope n),
    extremePoints_cliquePartitionPolytope]
  congr 1
  ext x
  simp only [Set.mem_inter_iff, Set.mem_range, mem_inducedFace_iff, Set.mem_image,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨P, rfl⟩, _, hax⟩
    exact ⟨P, hax, rfl⟩
  · rintro ⟨P, hax, rfl⟩
    exact ⟨⟨P, rfl⟩, partitionVec_mem_cliquePartitionPolytope P, hax⟩

/-- A linear equation $b^\top x = \beta$ holds on the face induced by a valid inequality
$a^\top x \le \alpha$ if and only if it holds on all characteristic vectors $x^P$ in that face.
-/
theorem forall_mem_inducedFace_iff_forall_partition {n : ℕ} {a b : CompleteEdge n → ℝ} {α β : ℝ}
    (hvalid : ValidInequality a α) :
    (∀ x ∈ InducedFace a α, b ⬝ᵥ x = β) ↔
      ∀ P : Finpartition (Finset.univ : Finset (Fin n)),
        a ⬝ᵥ partitionVec P = α → b ⬝ᵥ partitionVec P = β := by
  refine ⟨fun h P hP ↦ h (partitionVec P) ⟨partitionVec_mem_cliquePartitionPolytope P, hP⟩,
    fun h ↦ ?_⟩
  rw [inducedFace_eq_convexHull_partitions hvalid]
  have hconv : Convex ℝ {x : CompleteEdge n → ℝ | b ⬝ᵥ x = β} :=
    (convex_singleton β).linear_preimage (dotLinearMap b)
  exact convexHull_min (by rintro _ ⟨P, hP, rfl⟩; exact h P hP) hconv

/-- Characterization of facet-inducing inequalities via affine dimension: $a^\top x \le \alpha$
induces a facet of $\mathrm{CP}_n$ if and only if it is valid, its induced face is nonempty, and
$\dim(\mathrm{InducedFace}(a, \alpha)) + 1 = \lvert E_n \rvert$. -/
theorem inducesFacet_iff_affineDim {n : ℕ} {a : CompleteEdge n → ℝ} {α : ℝ} :
    InducesFacet a α ↔
      ValidInequality a α ∧ (InducedFace a α).Nonempty ∧
        Convex.affineDim (InducedFace a α) + 1 = Fintype.card (CompleteEdge n) := by
  rw [inducesFacet_iff, Convex.isFacet_iff, affineDim_cliquePartitionPolytope]
  refine and_congr_right fun hvalid ↦ ?_
  refine ⟨fun ⟨_, hne, _, hdim⟩ ↦ ⟨hne, hdim⟩, fun ⟨hne, hdim⟩ ↦ ?_⟩
  exact ⟨isFace_inducedFace_of_valid hvalid, hne,
    fun hEq ↦ by rw [hEq, affineDim_cliquePartitionPolytope] at hdim; omega, hdim⟩

private noncomputable def toEuclidean (n : ℕ) :
    (CompleteEdge n → ℝ) ≃ᵃ[ℝ] EuclideanSpace ℝ (CompleteEdge n) :=
  (WithLp.linearEquiv 2 ℝ (CompleteEdge n → ℝ)).symm.toAffineEquiv

private lemma inner_toEuclidean {n : ℕ} (x y : CompleteEdge n → ℝ) :
    ⟪toEuclidean n x, toEuclidean n y⟫ = x ⬝ᵥ y := by
  simp only [toEuclidean, LinearEquiv.coe_toAffineEquiv, WithLp.coe_symm_linearEquiv,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm, dotProduct]

private lemma isPolytope_image_toEuclidean (n : ℕ) :
    Convex.IsPolytope (toEuclidean n '' cliquePartitionPolytope n) :=
  (isPolytope_cliquePartitionPolytope n).image_linearMap
    (WithLp.linearEquiv 2 ℝ (CompleteEdge n → ℝ)).symm.toLinearMap

private lemma vectorSpan_image_toEuclidean_eq_top (n : ℕ) :
    vectorSpan ℝ (toEuclidean n '' cliquePartitionPolytope n) = ⊤ := by
  rw [eq_top_iff]
  intro u _
  have hu : u = ∑ e : CompleteEdge n, u e • toEuclidean n (Pi.single e (1 : ℝ)) := by
    apply (WithLp.linearEquiv 2 ℝ (CompleteEdge n → ℝ)).injective
    ext e'
    simp only [WithLp.coe_linearEquiv, WithLp.ofLp_sum, WithLp.ofLp_smul, toEuclidean,
      LinearEquiv.coe_toAffineEquiv, WithLp.coe_symm_linearEquiv, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero]
    simp
  rw [hu]
  refine Submodule.sum_mem _ fun e _ ↦ Submodule.smul_mem _ (u e) ?_
  have h0 : (0 : EuclideanSpace ℝ (CompleteEdge n)) ∈
      toEuclidean n '' cliquePartitionPolytope n :=
    ⟨0, zero_mem_cliquePartitionPolytope n, rfl⟩
  have he : toEuclidean n (Pi.single e (1 : ℝ)) ∈
      toEuclidean n '' cliquePartitionPolytope n :=
    ⟨Pi.single e 1, single_mem_cliquePartitionPolytope e, rfl⟩
  simpa using vsub_mem_vectorSpan ℝ he h0

private lemma nonempty_interior_image_toEuclidean (n : ℕ) :
    (interior (toEuclidean n '' cliquePartitionPolytope n)).Nonempty := by
  let P' := toEuclidean n '' cliquePartitionPolytope n
  have hP'poly := isPolytope_image_toEuclidean n
  have hP'ne : P'.Nonempty := (cliquePartitionPolytope_nonempty n).image _
  obtain ⟨p₀, hp₀⟩ := hP'ne.intrinsicInterior hP'poly.convex
  have haff : affineSpan ℝ P' = ⊤ := by
    rw [← AffineSubspace.direction_eq_top_iff_of_nonempty ⟨p₀, subset_affineSpan ℝ P'
      (intrinsicInterior_subset hp₀)⟩, direction_affineSpan]
    exact vectorSpan_image_toEuclidean_eq_top n
  obtain ⟨y, hyU, rfl⟩ := mem_intrinsicInterior.mp hp₀
  obtain ⟨V, hVopen, hVU⟩ := isOpen_induced_iff.mp (isOpen_interior (s := ((↑) ⁻¹' P' :
    Set (affineSpan ℝ P'))))
  have hyV : (y : EuclideanSpace ℝ (CompleteEdge n)) ∈ V := by
    rw [← Set.mem_preimage, hVU]
    exact hyU
  have hVP' : V ⊆ P' := by
    intro z hzV
    have hzAff : z ∈ affineSpan ℝ P' := haff ▸ AffineSubspace.mem_top ℝ _ z
    have hzU : (⟨z, hzAff⟩ : affineSpan ℝ P') ∈ interior ((↑) ⁻¹' P') := by
      rw [← hVU]
      exact hzV
    exact (interior_subset hzU : (⟨z, hzAff⟩ : affineSpan ℝ P') ∈ (↑) ⁻¹' P')
  exact ⟨y, interior_maximal hVP' hVopen hyV⟩

private lemma ne_zero_of_inducesFacet {n : ℕ} {a : CompleteEdge n → ℝ} {α : ℝ}
    (ha : InducesFacet a α) : a ≠ 0 := by
  rintro rfl
  obtain ⟨x₀, _, hx₀⟩ := ha.2.nonempty
  have hα : α = 0 := by simpa using hx₀.symm
  subst hα
  apply ha.2.ne
  ext x
  simp

/-- If $a^\top x \le \alpha$ induces a facet of $\mathrm{CP}_n$ and $b^\top x \le \beta$ is a
valid inequality whose induced face contains the facet induced by $a^\top x \le \alpha$, then
$(b, \beta) = c \cdot (a, \alpha)$ for some $c \in \mathbb{R}$. -/
theorem eq_of_inducesFacet_subset {n : ℕ} {a b : CompleteEdge n → ℝ} {α β : ℝ}
    (ha : InducesFacet a α) (hb : ValidInequality b β)
    (hsub : InducedFace a α ⊆ InducedFace b β) :
    ∃ c : ℝ, b = c • a ∧ β = c * α := by
  let e := toEuclidean n
  let P' := e '' cliquePartitionPolytope n
  let F' := e '' InducedFace a α
  have hP'poly := isPolytope_image_toEuclidean n
  have hP'int := nonempty_interior_image_toEuclidean n
  have hF' : Convex.IsFacet P' F' :=
    (Convex.isFacet_image_affineEquiv e (cliquePartitionPolytope n) (InducedFace a α)).mpr ha.2
  let u := e a
  let v := e b
  have hu_mem : u ∈ Convex.normalCone P' F' := by
    rw [Convex.mem_normalCone_iff_forall hF'.isFace.subset]
    rintro _ ⟨x, hxF, rfl⟩ _ ⟨y, hyP, rfl⟩
    rw [inner_toEuclidean, inner_toEuclidean, dotProduct_comm y a, dotProduct_comm x a]
    exact (ha.1 y hyP).trans_eq hxF.2.symm
  have hv_mem : v ∈ Convex.normalCone P' F' := by
    rw [Convex.mem_normalCone_iff_forall hF'.isFace.subset]
    rintro _ ⟨x, hxF, rfl⟩ _ ⟨y, hyP, rfl⟩
    rw [inner_toEuclidean, inner_toEuclidean, dotProduct_comm y b, dotProduct_comm x b]
    exact (hb y hyP).trans_eq (hsub hxF).2.symm
  have hu_ne : u ≠ 0 := fun h0 ↦ ne_zero_of_inducesFacet ha (e.injective (h0.trans rfl))
  let u₀ : EuclideanSpace ℝ (CompleteEdge n) := ‖u‖⁻¹ • u
  have hu₀_norm : ‖u₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg u)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu_ne)]
  have hu₀_mem : u₀ ∈ Convex.normalCone P' F' :=
    Convex.smul_mem_normalCone (inv_nonneg.mpr (norm_nonneg u)) hu_mem
  have hray := (hP'poly.normalCone_eq_ray_and_supportFaceSet_of_isFacet
    hP'int hF' hu₀_norm hu₀_mem).2
  have hv_ray : v ∈ {w : EuclideanSpace ℝ (CompleteEdge n) | ∃ r : ℝ, 0 ≤ r ∧ w = r • u₀} :=
    hray ▸ hv_mem
  obtain ⟨r, -, hr_eq⟩ := hv_ray
  let c : ℝ := r * ‖u‖⁻¹
  have hbc : b = c • a := by
    apply e.injective
    have heq : v = c • u := by
      dsimp [c]
      rw [hr_eq, smul_smul]
    exact heq
  obtain ⟨x₀, hx₀⟩ := ha.2.nonempty
  have hβα : β = c * α := by
    have h1 : a ⬝ᵥ x₀ = α := hx₀.2
    have h2 : b ⬝ᵥ x₀ = β := (hsub hx₀).2
    rw [hbc, smul_dotProduct, smul_eq_mul, h1] at h2
    exact h2.symm
  exact ⟨c, hbc, hβα⟩

private lemma toEuclidean_mem_orthogonal_vectorSpan_of_eq {n : ℕ}
    {F : Set (CompleteEdge n → ℝ)} {w : CompleteEdge n → ℝ} {γ : ℝ}
    (heq : ∀ x ∈ F, w ⬝ᵥ x = γ) :
    toEuclidean n w ∈ (vectorSpan ℝ (toEuclidean n '' F))ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro z hz
  rw [vectorSpan_def] at hz
  refine Submodule.span_induction (p := fun z _ ↦ ⟪z, toEuclidean n w⟫ = 0) ?_ (by simp)
    (fun z₁ z₂ _ _ h₁ h₂ ↦ by rw [inner_add_left, h₁, h₂, add_zero])
    (fun r z _ h ↦ by rw [real_inner_smul_left, h, mul_zero]) hz
  rintro _ ⟨_, ⟨x, hxF, rfl⟩, _, ⟨y, hyF, rfl⟩, rfl⟩
  dsimp only
  rw [vsub_eq_sub, inner_sub_left, inner_toEuclidean, inner_toEuclidean,
    dotProduct_comm x w, dotProduct_comm y w, heq x hxF, heq y hyF, sub_self]

/-- If $b^\top x = \beta$ holds for all points in the face induced by a valid inequality
$a^\top x \le \alpha$ and $b$ is not a scalar multiple of $a$, then $a^\top x \le \alpha$ does
not induce a facet of $\mathrm{CP}_n$. -/
theorem not_inducesFacet_of_extra_equation {n : ℕ} {a b : CompleteEdge n → ℝ} {α β : ℝ}
    (hvalid : ValidInequality a α)
    (heq : ∀ x ∈ InducedFace a α, b ⬝ᵥ x = β)
    (hnot : ¬ ∃ c : ℝ, b = c • a) :
    ¬ InducesFacet a α := by
  intro hfacet
  let e := toEuclidean n
  let P' := e '' cliquePartitionPolytope n
  let F' := e '' InducedFace a α
  have hF' : Convex.IsFacet P' F' :=
    (Convex.isFacet_image_affineEquiv e (cliquePartitionPolytope n) (InducedFace a α)).mpr hfacet.2
  have ha_orth : e a ∈ (vectorSpan ℝ F')ᗮ :=
    toEuclidean_mem_orthogonal_vectorSpan_of_eq fun x hx ↦ le_antisymm (hvalid x hx.1) hx.2.ge
  have hb_orth : e b ∈ (vectorSpan ℝ F')ᗮ :=
    toEuclidean_mem_orthogonal_vectorSpan_of_eq heq
  have ha_ne : e a ≠ 0 := fun h0 ↦ ne_zero_of_inducesFacet hfacet (e.injective (h0.trans rfl))
  have hdim_sum := Submodule.finrank_add_finrank_orthogonal (vectorSpan ℝ F')
  have hdim_F' := hF'.finrank_vectorSpan
  have hdim_P' : Module.finrank ℝ (vectorSpan ℝ P') =
      Module.finrank ℝ (EuclideanSpace ℝ (CompleteEdge n)) := by
    rw [vectorSpan_image_toEuclidean_eq_top, finrank_top]
  have hdim_orth : Module.finrank ℝ (vectorSpan ℝ F')ᗮ = 1 := by omega
  have hspan_eq : Submodule.span ℝ {e a} = (vectorSpan ℝ F')ᗮ :=
    Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ha_orth))
      (by rw [finrank_span_singleton ha_ne, hdim_orth])
  have hb_span : e b ∈ Submodule.span ℝ {e a} := hspan_eq ▸ hb_orth
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hb_span
  exact hnot ⟨c, e.injective hc.symm⟩

/-- A valid inequality $a^\top x \le \alpha$ ($a \ne 0$) with nonempty induced face induces a facet
of $\mathrm{CP}_n$ if every valid inequality $b^\top x \le \beta$ satisfied at equality on
$\mathrm{InducedFace}(a, \alpha)$ has $b = c \cdot a$ for some $c \in \mathbb{R}$. -/
theorem inducesFacet_of_unique_normal {n : ℕ} {a : CompleteEdge n → ℝ} {α : ℝ}
    (hvalid : ValidInequality a α)
    (hne : (InducedFace a α).Nonempty)
    (ha_ne : a ≠ 0)
    (huniq : ∀ (b : CompleteEdge n → ℝ) (β : ℝ), ValidInequality b β →
      InducedFace a α ⊆ InducedFace b β → ∃ c : ℝ, b = c • a) :
    InducesFacet a α := by
  have hFneP : InducedFace a α ≠ cliquePartitionPolytope n := by
    intro hEq
    have h0F : (0 : CompleteEdge n → ℝ) ∈ InducedFace a α :=
      hEq ▸ zero_mem_cliquePartitionPolytope n
    have hα : α = 0 := by simpa using h0F.2.symm
    apply ha_ne
    ext e
    have heF : Pi.single e (1 : ℝ) ∈ InducedFace a α :=
      hEq ▸ single_mem_cliquePartitionPolytope e
    have hae := heF.2
    simp only [dotProduct_single, mul_one, hα] at hae
    exact hae
  obtain ⟨H, hH, hFH⟩ := Convex.exists_isFacet_superset (isPolytope_cliquePartitionPolytope n)
    (isFace_inducedFace_of_valid hvalid) hne hFneP
  let e := toEuclidean n
  let P' := e '' cliquePartitionPolytope n
  have hH' : Convex.IsFacet P' (e '' H) :=
    (Convex.isFacet_image_affineEquiv e (cliquePartitionPolytope n) H).mpr hH
  obtain ⟨u, hu⟩ := (Convex.isFace_iff_exists_supportFaceSet hH'.nonempty).mp hH'.isFace
  let b : CompleteEdge n → ℝ := u.ofLp
  have heb : e b = u := WithLp.toLp_ofLp 2 u
  obtain ⟨x₀, hx₀⟩ := hne
  let β : ℝ := b ⬝ᵥ x₀
  have hx₀H' : e x₀ ∈ Convex.supportFaceSet P' u := hu ▸ ⟨x₀, hFH hx₀, rfl⟩
  have hb_valid : ValidInequality b β := by
    intro y hyP
    have hle := hx₀H'.2 (e y) ⟨y, hyP, rfl⟩
    rw [← heb, inner_toEuclidean, inner_toEuclidean, dotProduct_comm y b, dotProduct_comm x₀ b]
      at hle
    exact hle
  have hH_eq : H = InducedFace b β := by
    ext y
    rw [← e.injective.mem_set_image, hu, Convex.mem_supportFaceSet_iff]
    constructor
    · rintro ⟨⟨y', hy'P, hy'eq⟩, hmax⟩
      obtain rfl : y = y' := (e.injective hy'eq).symm
      refine ⟨hy'P, le_antisymm (hb_valid y hy'P) ?_⟩
      have hle := hmax (e x₀) ⟨x₀, hx₀.1, rfl⟩
      rw [← heb, inner_toEuclidean, inner_toEuclidean, dotProduct_comm x₀ b, dotProduct_comm y b]
        at hle
      exact hle
    · rintro ⟨hyP, hyβ⟩
      refine ⟨⟨y, hyP, rfl⟩, ?_⟩
      rintro _ ⟨z, hzP, hzeq⟩
      rw [← hzeq, ← heb, inner_toEuclidean, inner_toEuclidean, dotProduct_comm z b,
        dotProduct_comm y b, hyβ]
      exact hb_valid z hzP
  obtain ⟨c, hbc⟩ := huniq b β hb_valid (hH_eq ▸ hFH)
  have hβα : β = c * α := by
    dsimp [β]
    rw [hbc, smul_dotProduct, smul_eq_mul, hx₀.2]
  have hc_pos : 0 < c := by
    rcases lt_trichotomy c 0 with hc_neg | rfl | hc_pos
    · exfalso
      apply hFneP
      ext y
      refine ⟨fun hy ↦ hy.1, fun hyP ↦ ⟨hyP, le_antisymm (hvalid y hyP) ?_⟩⟩
      have hby : b ⬝ᵥ y ≤ β := hb_valid y hyP
      rw [hbc, smul_dotProduct, smul_eq_mul, hβα] at hby
      nlinarith
    · exfalso
      apply hH.ne
      rw [hH_eq]
      ext y
      simp only [mem_inducedFace_iff, hbc, zero_smul, zero_dotProduct, hβα, zero_mul, and_true]
    · exact hc_pos
  have hFace_eq : InducedFace a α = H := by
    rw [hH_eq]
    ext y
    simp only [mem_inducedFace_iff, hbc, smul_dotProduct, smul_eq_mul, hβα]
    exact and_congr_right fun _ ↦ (mul_right_inj' hc_pos.ne').symm
  exact ⟨hvalid, hFace_eq ▸ hH⟩

/-- If $b^\top x^P = \beta$ holds for all partitions $P$ whose characteristic vector lies in the
face induced by a valid inequality $a^\top x \le \alpha$ and $b$ is not a scalar multiple of $a$,
then $a^\top x \le \alpha$ does not induce a facet of $\mathrm{CP}_n$. -/
theorem not_inducesFacet_of_partition_equation {n : ℕ} {a b : CompleteEdge n → ℝ} {α β : ℝ}
    (hvalid : ValidInequality a α)
    (heq : ∀ P : Finpartition (Finset.univ : Finset (Fin n)),
      a ⬝ᵥ partitionVec P = α → b ⬝ᵥ partitionVec P = β)
    (hnot : ¬ ∃ c : ℝ, b = c • a) :
    ¬ InducesFacet a α :=
  not_inducesFacet_of_extra_equation hvalid
    ((forall_mem_inducedFace_iff_forall_partition hvalid).mpr heq) hnot

/-- A valid inequality $a^\top x \le \alpha$ ($a \ne 0$) satisfied at equality by at least one
partition vector induces a facet of $\mathrm{CP}_n$ if every valid inequality $b^\top x \le \beta$
satisfied at equality on all partition vectors in $\mathrm{InducedFace}(a, \alpha)$ has
$b = c \cdot a$ for some $c \in \mathbb{R}$. -/
theorem inducesFacet_of_unique_partition_normal {n : ℕ} {a : CompleteEdge n → ℝ} {α : ℝ}
    (hvalid : ValidInequality a α)
    (hne : ∃ P : Finpartition (Finset.univ : Finset (Fin n)), a ⬝ᵥ partitionVec P = α)
    (ha_ne : a ≠ 0)
    (huniq : ∀ (b : CompleteEdge n → ℝ) (β : ℝ), ValidInequality b β →
      (∀ P : Finpartition (Finset.univ : Finset (Fin n)),
        a ⬝ᵥ partitionVec P = α → b ⬝ᵥ partitionVec P = β) →
      ∃ c : ℝ, b = c • a) :
    InducesFacet a α := by
  obtain ⟨P₀, hP₀⟩ := hne
  refine inducesFacet_of_unique_normal hvalid
    ⟨partitionVec P₀, partitionVec_mem_cliquePartitionPolytope P₀, hP₀⟩ ha_ne
    fun b β hb hsub ↦ huniq b β hb
      ((forall_mem_inducedFace_iff_forall_partition hvalid).mp fun x hx ↦ (hsub hx).2)

/-- Benchmark facet witness on $K_3$: for every edge $e_0 \in E_3$, the nonnegativity inequality
$-x_{e_0} \le 0$ induces a facet of $\mathrm{CP}_3$. -/
theorem inducesFacet_neg_single_three (e₀ : CompleteEdge 3) :
    InducesFacet (-Pi.single e₀ (1 : ℝ)) 0 := by
  let a : CompleteEdge 3 → ℝ := -Pi.single e₀ 1
  have hvalid : ValidInequality a 0 := by
    intro x hx
    rw [neg_dotProduct, single_dotProduct, one_mul, Left.neg_nonpos_iff]
    exact (boxInequalities_of_mem_cliquePartitionPolytope hx e₀).1
  have hne : (InducedFace a 0).Nonempty :=
    ⟨0, zero_mem_cliquePartitionPolytope 3, by simp⟩
  have ha_ne : a ≠ 0 := by
    intro h0
    have hval := congrFun h0 e₀
    simp [a] at hval
  refine inducesFacet_of_unique_normal hvalid hne ha_ne fun b β hb hsub ↦ ?_
  have h0F : (0 : CompleteEdge 3 → ℝ) ∈ InducedFace a 0 :=
    ⟨zero_mem_cliquePartitionPolytope 3, by simp⟩
  have hβ : β = 0 := by simpa using (hsub h0F).2.symm
  subst hβ
  refine ⟨-b e₀, ?_⟩
  ext e
  by_cases he : e = e₀
  · subst he
    simp
  · have heF : Pi.single e (1 : ℝ) ∈ InducedFace a 0 := by
      refine ⟨single_mem_cliquePartitionPolytope e, ?_⟩
      simp [a, Ne.symm he]
    have hbe := (hsub heF).2
    rw [dotProduct_single, mul_one] at hbe
    simp [hbe, Ne.symm he]

end Facets

end Papers.arxiv_2411_03407
