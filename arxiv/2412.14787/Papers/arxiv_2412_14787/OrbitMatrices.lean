module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dean Crnković, Andrea Švob, Tin Zrinski,
   "Construction of directed strongly regular graphs via their orbit matrices and genetic
   algorithm", arXiv:2412.14787, https://arxiv.org/abs/2412.14787. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.DirectedStronglyRegular.Basic
public import PaperLib.Combinatorics.Digraph.DirectedStronglyRegular.Duval
public import PaperLib.Combinatorics.Digraph.DirectedStronglyRegular.PiJoin
public import PaperLib.Combinatorics.Digraph.DirectedStronglyRegular.OrbitMatrix

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Orbit Matrices of Directed Strongly Regular Graphs

Formalization of the algebraic preliminaries and orbit-matrix theory of directed strongly regular
graphs (DSRGs) from Crnković, Švob, and Zrinski, *Construction of directed strongly regular graphs
via their orbit matrices and genetic algorithm* (`arXiv:2412.14787`), built on
`PaperLib.Combinatorics.DirectedStronglyRegular`.

## Main declarations

- **Preliminaries**:
  - `Papers.arxiv_2412_14787.dsrg_adjMatrix_equation`: quadratic adjacency matrix equation
    `A ^ 2 + (μ - l) • A - (t - μ) • I = μ • J` and regularity equations `A * J = k • J` and
    `J * A = k • J` over any ring `R`.
  - `Papers.arxiv_2412_14787.dsrg_t_eq_k_iff_srg`: equivalence between `(v, k, k, l, μ)`-DSRGs
    and loopless symmetric digraphs whose underlying simple graph is strongly regular.
- **Equitable partitions and group-action orbit matrices**:
  - `Papers.arxiv_2412_14787.EquitablePartition`,
    `Papers.arxiv_2412_14787.EquitablePartition.matrixEquitable`,
    `Papers.arxiv_2412_14787.EquitablePartition.charpoly_dvd`: equitable vertex partitions of
    digraphs, matrix equitability bridge, and characteristic polynomial divisibility.
  - `Papers.arxiv_2412_14787.AutAction`, `Papers.arxiv_2412_14787.AutAction.equitablePartition`,
    `Papers.arxiv_2412_14787.orbitLen`, `Papers.arxiv_2412_14787.rowOrbitMat`,
    `Papers.arxiv_2412_14787.colOrbitMat`, `Papers.arxiv_2412_14787.rowOrbitMat_apply`,
    `Papers.arxiv_2412_14787.colOrbitMat_apply`,
    `Papers.arxiv_2412_14787.row_col_orbit_reciprocity`: automorphism group actions, orbit
    lengths `n_i = |O_i|`, row and column orbit matrices `R = [r_{ij}]` and `C = [c_{ij}]`, and the
    reciprocity identity `r_{ij} n_i = c_{ij} n_j`.
  - `Papers.arxiv_2412_14787.sum_rowOrbitMat_mul_eq_sum_ncard`,
    `Papers.arxiv_2412_14787.sum_rowOrbitMat_mul_of_ne`,
    `Papers.arxiv_2412_14787.sum_rowOrbitMat_mul_self`,
    `Papers.arxiv_2412_14787.rowOrbitMat_spec`, `Papers.arxiv_2412_14787.colOrbitMat_spec`:
    off-diagonal and diagonal two-walk equations and full parameter specifications for row and
    column orbit matrices of DSRGs.
  - `Papers.arxiv_2412_14787.IsRowOrbitMatrix`, `Papers.arxiv_2412_14787.isRowOrbitMatrix_def`,
    `Papers.arxiv_2412_14787.isRowOrbitMatrix_iff`,
    `Papers.arxiv_2412_14787.isRowOrbitMatrix_iff_digraphIsRowOrbitMatrix`,
    `Papers.arxiv_2412_14787.rowOrbitMat_isRowOrbitMatrix`: abstract row orbit matrix predicate
    and instantiation on DSRG automorphism orbits.
  - `Papers.arxiv_2412_14787.IsColOrbitMatrix`, `Papers.arxiv_2412_14787.isColOrbitMatrix_def`,
    `Papers.arxiv_2412_14787.isColOrbitMatrix_iff`,
    `Papers.arxiv_2412_14787.isColOrbitMatrix_iff_digraphIsColOrbitMatrix`,
    `Papers.arxiv_2412_14787.colOrbitMat_isColOrbitMatrix`,
    `Papers.arxiv_2412_14787.row_col_orbit_matrix_reciprocity`: abstract column orbit matrix
    predicate with the repaired universal row-index quantifier, instantiation on DSRG orbits, and
    reciprocity equivalence with `IsRowOrbitMatrix`.
- **Concrete instantiations and source discrepancies**:
  - `Papers.arxiv_2412_14787.dsrgSixZModTwoAut`, `Papers.arxiv_2412_14787.dsrgSixZModThreeAut`,
    `Papers.arxiv_2412_14787.dsrgSixZModTwoOrb`, `Papers.arxiv_2412_14787.dsrgSixZModThreeOrb`,
    `Papers.arxiv_2412_14787.dsrgSixZModTwoEquitable`,
    `Papers.arxiv_2412_14787.dsrgSixZModThreeEquitable`,
    `Papers.arxiv_2412_14787.dsrgSixZModTwo_isOrbitMatrix`,
    `Papers.arxiv_2412_14787.dsrgSixZModThree_isOrbitMatrix`,
    `Papers.arxiv_2412_14787.dsrgSixZModTwo_charpoly_dvd`,
    `Papers.arxiv_2412_14787.dsrgSixZModThree_charpoly_dvd`: explicit automorphism actions,
    equitable partitions, orbit matrices, and spectral divisibility on `Digraph.dsrgSix`.
  - `Papers.arxiv_2412_14787.erratum_rowOrbitMatrix_ne_colOrbitMatrix_transpose`,
    `Papers.arxiv_2412_14787.erratum_colOrbitMatrix_unquantified_row_sum`,
    `Papers.arxiv_2412_14787.no_two_by_two_unquantified_colOrbitMatrix_counterexample`,
    `Papers.arxiv_2412_14787.exists_digraphIsRowOrbitMatrix_not_isRowOrbitMatrix`:
    machine-checked counterexamples to `R = Cᵀ` and to unquantified row indexing in the column
    orbit matrix definition.

## Source correspondence

- `main.tex`:
  - Section 2 (Preliminaries): `dsrg_adjMatrix_equation`, `dsrg_t_eq_k_iff_srg`.
  - Section 3 (Orbit matrices of directed strongly regular graphs):
    - Equitable partitions: `EquitablePartition`, `EquitablePartition.matrixEquitable`,
      `EquitablePartition.charpoly_dvd`.
    - Group actions and orbit matrices (`r_{ij} n_i = c_{ij} n_j`): `AutAction`, `orbitLen`,
      `rowOrbitMat`, `colOrbitMat`, `rowOrbitMat_apply`, `colOrbitMat_apply`,
      `row_col_orbit_reciprocity`.
    - Two-walk sums and Equations (1) and (2):
      `sum_rowOrbitMat_mul_eq_sum_ncard`, `sum_rowOrbitMat_mul_of_ne`,
      `sum_rowOrbitMat_mul_self`.
    - Theorem 3.1: `rowOrbitMat_spec`.
    - Corollary 3.2: `colOrbitMat_spec`.
    - Definition 3.3: `IsRowOrbitMatrix`, `isRowOrbitMatrix_def`, `isRowOrbitMatrix_iff`,
      `isRowOrbitMatrix_iff_digraphIsRowOrbitMatrix`, `rowOrbitMat_isRowOrbitMatrix`.
    - Definition 3.4: `IsColOrbitMatrix`, `isColOrbitMatrix_def`, `isColOrbitMatrix_iff`,
      `isColOrbitMatrix_iff_digraphIsColOrbitMatrix`, `colOrbitMat_isColOrbitMatrix`,
      `row_col_orbit_matrix_reciprocity`.

## Formalization Notes

1. Line 162 of `main.tex` claims `R = Cᵀ` for the row and column
   orbit matrices `R = [r_{ij}]` and `C = [c_{ij}]` defined by `r_{ij} n_i = c_{ij} n_j`. In
   general `(Cᵀ)_{ij} = C_{ji} = (n_j / n_i) R_{ji} ≠ R_{ij}` (even when all orbits have equal
   size, `R = C` need not be symmetric for a directed graph). For the `(6, 2, 1, 0, 1)`-DSRG
   `Digraph.dsrgSix` with `dsrgSixZModTwoAut` (three orbits of size `2`), `R ≠ Cᵀ`
   (`erratum_rowOrbitMatrix_ne_colOrbitMatrix_transpose`).
2. Line 266 of `main.tex` writes the
   weighted row-sum condition as `\sum_{j=1}^b \frac{n_j}{n_i} c_{ij} = k` for `1 ≤ j ≤ b`,
   repeating the summation index `j` instead of quantifying `1 ≤ i ≤ b` and leaving `i` unbound.
   Under existential quantification over `i`, non-column-orbit matrices satisfy all remaining
   conditions (`erratum_colOrbitMatrix_unquantified_row_sum`); `IsColOrbitMatrix` formalizes the
   intended universal quantifier `∀ i`.
-/

public section

open Finset Function PaperLib
open scoped Matrix

namespace Papers.arxiv_2412_14787

/-! ### 1. Preliminaries -/

/-- Adjacency matrix equations of a `(v, k, t, l, μ)`-DSRG `D` over any ring `R`:
`A ^ 2 + (μ - l) • A - (t - μ) • I = μ • J`, `A * J = k • J`, and `J * A = k • J`. -/
theorem dsrg_adjMatrix_equation {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {v k t l μ : ℕ} (h : D.IsDSRGWith v k t l μ)
    (R : Type*) [Ring R] :
    D.adjMatrix R ^ 2 + ((μ : R) - l) • D.adjMatrix R -
        ((t : R) - μ) • (1 : Matrix V V R) =
      (μ : R) • AssociationScheme.allOnes V R ∧
    D.adjMatrix R * AssociationScheme.allOnes V R =
      (k : R) • AssociationScheme.allOnes V R ∧
    AssociationScheme.allOnes V R * D.adjMatrix R =
      (k : R) • AssociationScheme.allOnes V R := by
  refine ⟨?_, h.adjMatrix_mul_allOnes R, h.allOnes_mul_adjMatrix R⟩
  rw [sq, h.adjMatrix_sq_eq_add_allOnes R]
  ext x y
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  noncomm_ring

/-- A finite digraph `D` is a DSRG with `t = k` if and only if `D` is loopless, symmetric, and
its underlying simple graph `D.toSimpleGraphInclusive` is strongly regular with parameters
`(v, k, l, μ)`. -/
theorem dsrg_t_eq_k_iff_srg {V : Type*} [Fintype V] {D : Digraph V}
    [DecidableRel D.toSimpleGraphInclusive.Adj] {v k l μ : ℕ} :
    D.IsDSRGWith v k k l μ ↔
      D.IsLoopless ∧ D.IsSymmetric ∧ D.toSimpleGraphInclusive.IsSRGWith v k l μ :=
  D.isDSRGWith_t_eq_k_iff_isSRGWith

/-! ### 2. Equitable Partitions and Automorphism Group Actions -/

/-- An equitable vertex partition of a digraph `digraph` into parts indexed by `ι` with quotient
matrix `quotient : Matrix ι ι ℕ`. -/
@[ext]
structure EquitablePartition (V ι : Type*) where
  /-- The underlying directed graph. -/
  digraph : Digraph V
  /-- The vertex-to-part assignment map. -/
  part : V → ι
  /-- The nonnegative integer quotient matrix. -/
  quotient : Matrix ι ι ℕ
  /-- Proof that `part` is an equitable partition of `digraph` with quotient matrix `quotient`. -/
  equitable : digraph.IsEquitablePartition part quotient

/-- An equitable partition of a finite digraph induces a `Matrix.IsEquitablePartition` of its
adjacency matrix over any semiring `R`. -/
theorem EquitablePartition.matrixEquitable {V ι : Type*} [Fintype V] [DecidableEq ι]
    (P : EquitablePartition V ι) (R : Type*) [Semiring R] :
    Matrix.IsEquitablePartition P.part (P.quotient.map (Nat.cast : ℕ → R))
      (P.digraph.adjMatrix R) :=
  P.equitable.matrixIsEquitablePartition R

/-- Over any field `K`, if the partition map `P.part` of an equitable partition `P` is surjective,
then the characteristic polynomial of `P.quotient.map Nat.cast` divides that of
`P.digraph.adjMatrix K`. -/
theorem EquitablePartition.charpoly_dvd {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] (P : EquitablePartition V ι)
    (hpart : Function.Surjective P.part) (K : Type*) [Field K] :
    (P.quotient.map (Nat.cast : ℕ → K)).charpoly ∣ (P.digraph.adjMatrix K).charpoly :=
  P.equitable.charpoly_dvd_adjMatrix hpart K

/-- An action of a group `G` by automorphisms on a digraph `digraph`. -/
@[ext]
structure AutAction (G V : Type*) [Group G] (digraph : Digraph V) where
  /-- The underlying group action on the vertex type `V`. -/
  mulAction : MulAction G V
  /-- Proof that every element of `G` preserves and reflects directed adjacency in `digraph`. -/
  isAut : @Digraph.IsAutAction G V _ mulAction digraph

/-- The cardinality `|O_i|` of the `i`-th vertex orbit under an automorphism group action `A`
and orbit numbering `orb`. -/
@[expose] noncomputable def orbitLen {G V : Type*} [Group G] {D : Digraph V}
    (A : AutAction G V D) {b : ℕ} (orb : Fin b ≃ @MulAction.orbitRel.Quotient G V _ A.mulAction)
    (i : Fin b) : ℕ :=
  (@Digraph.orbitSet G V _ A.mulAction (orb i)).ncard

/-- Definitional unfolding of `orbitLen`. -/
lemma orbitLen_def {G V : Type*} [Group G] {D : Digraph V} (A : AutAction G V D)
    {b : ℕ} (orb : Fin b ≃ @MulAction.orbitRel.Quotient G V _ A.mulAction) (i : Fin b) :
    orbitLen A orb i = (@Digraph.orbitSet G V _ A.mulAction (orb i)).ncard := rfl

/-- The `b × b` row orbit matrix `R = [r_{ij}]` of `D` with respect to an automorphism group
action `A` and orbit numbering `orb`. -/
@[expose] noncomputable def rowOrbitMat {G V : Type*} [Group G] {D : Digraph V}
    (A : AutAction G V D) {b : ℕ} (orb : Fin b ≃ @MulAction.orbitRel.Quotient G V _ A.mulAction) :
    Matrix (Fin b) (Fin b) ℕ :=
  Matrix.of fun i j ↦ @Digraph.rowOrbitMatrix G V _ A.mulAction D (orb i) (orb j)

/-- Definitional unfolding of `rowOrbitMat`. -/
lemma rowOrbitMat_def {G V : Type*} [Group G] {D : Digraph V} (A : AutAction G V D)
    {b : ℕ} (orb : Fin b ≃ @MulAction.orbitRel.Quotient G V _ A.mulAction) :
    rowOrbitMat A orb =
      Matrix.of fun i j ↦ @Digraph.rowOrbitMatrix G V _ A.mulAction D (orb i) (orb j) := rfl

/-- The `b × b` column orbit matrix `C = [c_{ij}]` of `D` with respect to an automorphism group
action `A` and orbit numbering `orb`. -/
@[expose] noncomputable def colOrbitMat {G V : Type*} [Group G] {D : Digraph V}
    (A : AutAction G V D) {b : ℕ} (orb : Fin b ≃ @MulAction.orbitRel.Quotient G V _ A.mulAction) :
    Matrix (Fin b) (Fin b) ℕ :=
  Matrix.of fun i j ↦ @Digraph.colOrbitMatrix G V _ A.mulAction D (orb i) (orb j)

/-- Definitional unfolding of `colOrbitMat`. -/
lemma colOrbitMat_def {G V : Type*} [Group G] {D : Digraph V} (A : AutAction G V D)
    {b : ℕ} (orb : Fin b ≃ @MulAction.orbitRel.Quotient G V _ A.mulAction) :
    colOrbitMat A orb =
      Matrix.of fun i j ↦ @Digraph.colOrbitMatrix G V _ A.mulAction D (orb i) (orb j) := rfl

/-- For any vertex `x` in the `i`-th orbit `O_i`, `rowOrbitMat A orb i j` equals the number of
out-neighbors of `x` in the `j`-th orbit `O_j`. -/
theorem rowOrbitMat_apply {G V : Type*} [Group G] {D : Digraph V} (A : AutAction G V D)
    {b : ℕ} (orb : Fin b ≃ @MulAction.orbitRel.Quotient G V _ A.mulAction)
    {i : Fin b} {x : V} (hx : x ∈ @Digraph.orbitSet G V _ A.mulAction (orb i))
    (j : Fin b) :
    rowOrbitMat A orb i j =
      (D.outNeighborSet x ∩ @Digraph.orbitSet G V _ A.mulAction (orb j)).ncard :=
  let _ := A.mulAction
  A.isAut.rowOrbitMatrix_apply hx (orb j)

/-- For any vertex `y` in the `j`-th orbit `O_j`, `colOrbitMat A orb i j` equals the number of
in-neighbors of `y` in the `i`-th orbit `O_i`. -/
theorem colOrbitMat_apply {G V : Type*} [Group G] {D : Digraph V} (A : AutAction G V D)
    {b : ℕ} (orb : Fin b ≃ @MulAction.orbitRel.Quotient G V _ A.mulAction)
    (i : Fin b) {j : Fin b} {y : V}
    (hy : y ∈ @Digraph.orbitSet G V _ A.mulAction (orb j)) :
    colOrbitMat A orb i j =
      (@Digraph.orbitSet G V _ A.mulAction (orb i) ∩ D.inNeighborSet y).ncard := by
  let _ := A.mulAction
  rw [colOrbitMat_def, Matrix.of_apply, A.isAut.colOrbitMatrix_apply (orb i) hy, Set.inter_comm]

/-- Equitable partition of `D` induced by the vertex orbits of an automorphism group action `A`
numbered by `orb`. -/
@[expose] noncomputable def AutAction.equitablePartition {G V : Type*} [Group G] {D : Digraph V}
    (A : AutAction G V D) {b : ℕ}
    (orb : Fin b ≃ @MulAction.orbitRel.Quotient G V _ A.mulAction) :
    EquitablePartition V (Fin b) where
  digraph := D
  part x := orb.symm (@Quotient.mk'' V (@MulAction.orbitRel G V _ A.mulAction) x)
  quotient := rowOrbitMat A orb
  equitable i j x hx := by
    let _ := A.mulAction
    have hxi : x ∈ Digraph.orbitSet G V (orb i) := by
      rw [Digraph.mem_orbitSet_iff, ← hx, orb.apply_symm_apply]
    have hset : {y : V | orb.symm (Quotient.mk'' y) = j} = Digraph.orbitSet G V (orb j) := by
      ext y; simp [orb.symm_apply_eq]
    rw [hset]
    exact (rowOrbitMat_apply A orb hxi j).symm

/-- Fundamental reciprocity identity `r_{ij} n_i = c_{ij} n_j` relating the row and column orbit
matrices of an automorphism group action on a finite digraph. -/
theorem row_col_orbit_reciprocity {G V : Type*} [Group G] [Finite V] {D : Digraph V}
    (A : AutAction G V D) {b : ℕ} (orb : Fin b ≃ @MulAction.orbitRel.Quotient G V _ A.mulAction)
    (i j : Fin b) :
    rowOrbitMat A orb i j * orbitLen A orb i = colOrbitMat A orb i j * orbitLen A orb j := by
  let _ := A.mulAction
  rw [rowOrbitMat_def, colOrbitMat_def, orbitLen_def, orbitLen_def,
    Matrix.of_apply, Matrix.of_apply, mul_comm (Digraph.rowOrbitMatrix G D (orb i) (orb j)),
    A.isAut.ncard_orbitSet_mul_rowOrbitMatrix (orb i) (orb j), mul_comm]

/-! ### 3. Orbit Matrix Equations and Parameter Specifications -/

/-- Every orbit under an automorphism group action on a finite vertex type has positive size. -/
theorem orbitLen_pos {G V : Type*} [Group G] [Finite V] {D : Digraph V} (A : AutAction G V D)
    {b : ℕ} (orb : Fin b ≃ @MulAction.orbitRel.Quotient G V _ A.mulAction) (i : Fin b) :
    0 < orbitLen A orb i :=
  let _ := A.mulAction
  Digraph.ncard_orbitSet_pos G V (orb i)

/-- Every entry `R i j` of the row orbit matrix is at most the target orbit length `n j`. -/
theorem rowOrbitMat_le {G V : Type*} [Group G] [Finite V] {D : Digraph V}
    (A : AutAction G V D) {b : ℕ} (orb : Fin b ≃ @MulAction.orbitRel.Quotient G V _ A.mulAction)
    (i j : Fin b) :
    rowOrbitMat A orb i j ≤ orbitLen A orb j := by
  let _ := A.mulAction
  have hx := (Digraph.orbitSet_nonempty G V (orb i)).some_mem
  rw [rowOrbitMat_apply A orb hx j, orbitLen_def]
  exact Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)

/-- For a loopless digraph `D`, every diagonal entry `R i i` of the row orbit matrix satisfies
`R i i ≤ n i - 1`. -/
theorem rowOrbitMat_self_le {G V : Type*} [Group G] [Finite V] {D : Digraph V}
    (hloop : D.IsLoopless) (A : AutAction G V D)
    {b : ℕ} (orb : Fin b ≃ @MulAction.orbitRel.Quotient G V _ A.mulAction) (i : Fin b) :
    rowOrbitMat A orb i i ≤ orbitLen A orb i - 1 := by
  let _ := A.mulAction
  set x := (Digraph.orbitSet_nonempty G V (orb i)).some
  have hx : x ∈ Digraph.orbitSet G V (orb i) := (Digraph.orbitSet_nonempty G V (orb i)).some_mem
  have hsub : insert x (D.outNeighborSet x ∩ Digraph.orbitSet G V (orb i)) ⊆
      Digraph.orbitSet G V (orb i) := by
    rintro y (rfl | hy)
    · exact hx
    · exact hy.2
  have hxnot : x ∉ D.outNeighborSet x ∩ Digraph.orbitSet G V (orb i) := fun h ↦
    hloop.not_adj_self x h.1
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_insert_of_notMem hxnot (Set.toFinite _),
    ← rowOrbitMat_apply A orb hx i, ← orbitLen_def] at hle
  omega

/-- Every entry `C i j` of the column orbit matrix is at most the source orbit length `n i`. -/
theorem colOrbitMat_le {G V : Type*} [Group G] [Finite V] {D : Digraph V}
    (A : AutAction G V D) {b : ℕ} (orb : Fin b ≃ @MulAction.orbitRel.Quotient G V _ A.mulAction)
    (i j : Fin b) :
    colOrbitMat A orb i j ≤ orbitLen A orb i := by
  let _ := A.mulAction
  have hy := (Digraph.orbitSet_nonempty G V (orb j)).some_mem
  rw [colOrbitMat_apply A orb i hy, orbitLen_def]
  exact Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _)

/-- For a loopless digraph `D`, every diagonal entry `C i i` of the column orbit matrix satisfies
`C i i ≤ n i - 1`. -/
theorem colOrbitMat_self_le {G V : Type*} [Group G] [Finite V] {D : Digraph V}
    (hloop : D.IsLoopless) (A : AutAction G V D)
    {b : ℕ} (orb : Fin b ≃ @MulAction.orbitRel.Quotient G V _ A.mulAction) (i : Fin b) :
    colOrbitMat A orb i i ≤ orbitLen A orb i - 1 := by
  let _ := A.mulAction
  set y := (Digraph.orbitSet_nonempty G V (orb i)).some
  have hy : y ∈ Digraph.orbitSet G V (orb i) := (Digraph.orbitSet_nonempty G V (orb i)).some_mem
  have hsub : insert y (Digraph.orbitSet G V (orb i) ∩ D.inNeighborSet y) ⊆
      Digraph.orbitSet G V (orb i) := by
    rintro x (rfl | hx)
    · exact hy
    · exact hx.1
  have hynot : y ∉ Digraph.orbitSet G V (orb i) ∩ D.inNeighborSet y := fun h ↦
    hloop.not_adj_self y h.2
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_insert_of_notMem hynot (Set.toFinite _),
    ← colOrbitMat_apply A orb i hy, ← orbitLen_def] at hle
  omega

/-- Two-walk orbit sum formula: for any vertex `x` in the `i`-th orbit `O_i`,
`∑ s, R i s * R s j = ∑ y ∈ O_j, |N⁺(x) ∩ N⁻(y)|`. -/
theorem sum_rowOrbitMat_mul_eq_sum_ncard {G V : Type*} [Group G] [Fintype V] {D : Digraph V}
    (A : AutAction G V D) {b : ℕ} (orb : Fin b ≃ @MulAction.orbitRel.Quotient G V _ A.mulAction)
    {i : Fin b} {x : V} (hx : x ∈ @Digraph.orbitSet G V _ A.mulAction (orb i))
    (j : Fin b) [DecidablePred (· ∈ @Digraph.orbitSet G V _ A.mulAction (orb j))] :
    ∑ s, rowOrbitMat A orb i s * rowOrbitMat A orb s j =
      ∑ y ∈ Finset.univ.filter (fun y : V ↦ y ∈ @Digraph.orbitSet G V _ A.mulAction (orb j)),
        (D.outNeighborSet x ∩ D.inNeighborSet y).ncard := by
  let _ := A.mulAction
  let _ : Fintype (MulAction.orbitRel.Quotient G V) := Fintype.ofEquiv (Fin b) orb
  let _ : DecidableEq (MulAction.orbitRel.Quotient G V) := orb.symm.decidableEq
  have hsum :
      ∑ s, rowOrbitMat A orb i s * rowOrbitMat A orb s j =
        ∑ ω : MulAction.orbitRel.Quotient G V,
          Digraph.rowOrbitMatrix G D (orb i) ω * Digraph.rowOrbitMatrix G D ω (orb j) := by
    simp only [rowOrbitMat_def, Matrix.of_apply]
    exact Equiv.sum_comp orb
      (fun ω ↦ Digraph.rowOrbitMatrix G D (orb i) ω * Digraph.rowOrbitMatrix G D ω (orb j))
  rw [hsum, A.isAut.sum_rowOrbitMatrix_mul_rowOrbitMatrix hx (orb j)]
  refine Finset.sum_congr (by ext y; simp) fun _ _ ↦ rfl

private lemma sum_rowOrbitMat_mul_int {G V : Type*} [Group G] [Fintype V] {D : Digraph V}
    {v k t l μ : ℕ} (hD : D.IsDSRGWith v k t l μ) (A : AutAction G V D)
    {b : ℕ} (orb : Fin b ≃ @MulAction.orbitRel.Quotient G V _ A.mulAction)
    (i j : Fin b) :
    ∑ s, (rowOrbitMat A orb i s : ℤ) * rowOrbitMat A orb s j =
      (if i = j then (t : ℤ) - μ else 0) + rowOrbitMat A orb i j * l +
        ((orbitLen A orb j : ℤ) - rowOrbitMat A orb i j) * μ := by
  let _ := A.mulAction
  let _ : Fintype (MulAction.orbitRel.Quotient G V) := Fintype.ofEquiv (Fin b) orb
  let _ : DecidableEq (MulAction.orbitRel.Quotient G V) := orb.symm.decidableEq
  have hquad := hD.sum_rowOrbitMatrix_mul_rowOrbitMatrix A.isAut (orb i) (orb j)
  have hsum :
      ∑ s, (rowOrbitMat A orb i s : ℤ) * rowOrbitMat A orb s j =
        ∑ ω : MulAction.orbitRel.Quotient G V,
          (Digraph.rowOrbitMatrix G D (orb i) ω : ℤ) *
            Digraph.rowOrbitMatrix G D ω (orb j) := by
    simp only [rowOrbitMat_def, Matrix.of_apply]
    exact Equiv.sum_comp orb
      (fun ω ↦ (Digraph.rowOrbitMatrix G D (orb i) ω : ℤ) * Digraph.rowOrbitMatrix G D ω (orb j))
  have hdiag : (if orb i = orb j then (1 : ℤ) else 0) = if i = j then 1 else 0 := by
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, ite_eq_left rfl]
    · have horb : orb i ≠ orb j := fun h ↦ hij (orb.injective h)
      rw [ite_eq_right horb, ite_eq_right hij]
  rw [hsum, hquad, hdiag, rowOrbitMat_def, Matrix.of_apply, orbitLen_def]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, ite_eq_left rfl]
    ring
  · rw [ite_eq_right hij, ite_eq_right hij]
    ring

/-- Off-diagonal two-walk sum for the row orbit matrix of a `(v, k, t, l, μ)`-DSRG:
for `i ≠ j`, `∑ s, R i s * R s j = R i j * l + (n j - R i j) * μ`. -/
theorem sum_rowOrbitMat_mul_of_ne {G V : Type*} [Group G] [Fintype V] {D : Digraph V}
    {v k t l μ : ℕ} (hD : D.IsDSRGWith v k t l μ) (A : AutAction G V D)
    {b : ℕ} (orb : Fin b ≃ @MulAction.orbitRel.Quotient G V _ A.mulAction)
    {i j : Fin b} (hij : i ≠ j) :
    ∑ s, rowOrbitMat A orb i s * rowOrbitMat A orb s j =
      rowOrbitMat A orb i j * l + (orbitLen A orb j - rowOrbitMat A orb i j) * μ := by
  have hint := sum_rowOrbitMat_mul_int hD A orb i j
  have hle : rowOrbitMat A orb i j ≤ orbitLen A orb j := rowOrbitMat_le A orb i j
  apply Nat.cast_injective (R := ℤ)
  push_cast [hle]
  rw [hint, ite_eq_right hij]
  ring

/-- Diagonal two-walk sum for the row orbit matrix of a `(v, k, t, l, μ)`-DSRG:
`∑ s, R i s * R s i = t + R i i * l + (n i - R i i - 1) * μ`. -/
theorem sum_rowOrbitMat_mul_self {G V : Type*} [Group G] [Fintype V] {D : Digraph V}
    {v k t l μ : ℕ} (hD : D.IsDSRGWith v k t l μ) (A : AutAction G V D)
    {b : ℕ} (orb : Fin b ≃ @MulAction.orbitRel.Quotient G V _ A.mulAction)
    (i : Fin b) :
    ∑ s, rowOrbitMat A orb i s * rowOrbitMat A orb s i =
      t + rowOrbitMat A orb i i * l + (orbitLen A orb i - rowOrbitMat A orb i i - 1) * μ := by
  have hint := sum_rowOrbitMat_mul_int hD A orb i i
  have hle : rowOrbitMat A orb i i ≤ orbitLen A orb i - 1 :=
    rowOrbitMat_self_le hD.isLoopless A orb i
  have hpos : 1 ≤ orbitLen A orb i := orbitLen_pos A orb i
  apply Nat.cast_injective (R := ℤ)
  have hsub1 : ((orbitLen A orb i - rowOrbitMat A orb i i - 1 : ℕ) : ℤ) =
      (orbitLen A orb i : ℤ) - rowOrbitMat A orb i i - 1 := by
    omega
  push_cast
  rw [hsub1, hint, ite_eq_left rfl]
  ring

/-- For a `(v, k, t, l, μ)`-DSRG `D` and an automorphism group action `A` with orbit numbering
`orb`, the row orbit matrix `R = rowOrbitMat A orb` and orbit lengths `n = orbitLen A orb` satisfy
the row orbit matrix equations and bounds. -/
theorem rowOrbitMat_spec {G V : Type*} [Group G] [Fintype V] {D : Digraph V}
    {v k t l μ : ℕ} (hD : D.IsDSRGWith v k t l μ) (A : AutAction G V D)
    {b : ℕ} (orb : Fin b ≃ @MulAction.orbitRel.Quotient G V _ A.mulAction) :
    let R := rowOrbitMat A orb
    let n := orbitLen A orb
    (∀ i j, R i j ≤ n j) ∧
    (∀ i, R i i ≤ n i - 1) ∧
    (∀ i, ∑ j, R i j = k) ∧
    (∀ i j, ∑ s, (R i s : ℤ) * R s j =
      (if i = j then (t : ℤ) - μ else 0) + R i j * l + ((n j : ℤ) - R i j) * μ) ∧
    ∑ i, n i = v ∧
    ∀ j, ∑ i, n i * R i j = k * n j := by
  let _ := A.mulAction
  have hdig := hD.isRowOrbitMatrix A.isAut orb
  rw [Digraph.isRowOrbitMatrix_iff] at hdig
  rcases hdig with ⟨_, hv, hrow, hcol, _⟩
  refine ⟨rowOrbitMat_le A orb, rowOrbitMat_self_le hD.isLoopless A orb, ?_,
    sum_rowOrbitMat_mul_int hD A orb, ?_, fun j ↦ ?_⟩
  · simpa [rowOrbitMat_def] using hrow
  · simpa [orbitLen_def] using hv
  · have hj := hcol j
    rw [mul_comm] at hj
    simpa [rowOrbitMat_def, orbitLen_def] using hj

/-- For a `(v, k, t, l, μ)`-DSRG `D` and an automorphism group action `A` with orbit numbering
`orb`, the column orbit matrix `C = colOrbitMat A orb` and orbit lengths `n = orbitLen A orb`
satisfy the column orbit matrix equations and bounds. -/
theorem colOrbitMat_spec {G V : Type*} [Group G] [Fintype V] {D : Digraph V}
    {v k t l μ : ℕ} (hD : D.IsDSRGWith v k t l μ) (A : AutAction G V D)
    {b : ℕ} (orb : Fin b ≃ @MulAction.orbitRel.Quotient G V _ A.mulAction) :
    let C := colOrbitMat A orb
    let n := orbitLen A orb
    (∀ i j, C i j ≤ n i) ∧
    (∀ i, C i i ≤ n i - 1) ∧
    (∀ j, ∑ i, C i j = k) ∧
    (∀ i j, ∑ s, (C i s : ℤ) * C s j =
      (if i = j then (t : ℤ) - μ else 0) + C i j * l + ((n i : ℤ) - C i j) * μ) ∧
    ∀ i, ∑ j, n j * C i j = k * n i := by
  let _ := A.mulAction
  have hdig := hD.isColOrbitMatrix A.isAut orb
  rw [Digraph.isColOrbitMatrix_iff] at hdig
  rcases hdig with ⟨_, _, hcol, hrow, hquad⟩
  refine ⟨colOrbitMat_le A orb, colOrbitMat_self_le hD.isLoopless A orb, ?_,
    fun i j ↦ ?_, fun i ↦ ?_⟩
  · simpa [colOrbitMat_def] using hcol
  · have hij := hquad i j
    simp only [Matrix.of_apply] at hij
    rw [colOrbitMat_def, orbitLen_def]
    simp only [Matrix.of_apply]
    rw [hij]
    by_cases heq : i = j
    · subst heq
      rw [ite_eq_left rfl, ite_eq_left rfl]
      ring
    · rw [ite_eq_right heq, ite_eq_right heq]
      ring
  · have hi := hrow i
    rw [mul_comm] at hi
    simpa [colOrbitMat_def, orbitLen_def] using hi

/-! ### 4. Abstract Row and Column Orbit Matrices -/

/-- A `b × b` nonnegative integer matrix `R` is a row orbit matrix for a `(v, k, t, l, μ)`-DSRG
with orbit lengths distribution `n : Fin b → ℕ` if every `n i > 0`, `∑ i, n i = v`,
`R i j ≤ n j`, `R i i ≤ n i - 1`, every row sum of `R` equals `k`, every `n`-weighted column sum
`∑ i, (n i / n j) * R i j` equals `k`, and `R` satisfies the quadratic DSRG orbit equation. -/
@[expose] def IsRowOrbitMatrix {b : ℕ} (R : Matrix (Fin b) (Fin b) ℕ) (n : Fin b → ℕ)
    (v k t l μ : ℕ) : Prop :=
  (∀ i, 0 < n i) ∧
    ∑ i, n i = v ∧
    (∀ i j, R i j ≤ n j) ∧
    (∀ i, R i i ≤ n i - 1) ∧
    (∀ i, ∑ j, R i j = k) ∧
    (∀ j, ∑ i, ((n i : ℚ) / n j) * R i j = k) ∧
    ∀ i j, ∑ s, (R i s : ℤ) * R s j =
      (if i = j then (t : ℤ) - μ else 0) + R i j * l + ((n j : ℤ) - R i j) * μ

/-- Definitional unfolding of `IsRowOrbitMatrix`. -/
lemma isRowOrbitMatrix_def {b : ℕ} (R : Matrix (Fin b) (Fin b) ℕ) (n : Fin b → ℕ)
    (v k t l μ : ℕ) :
    IsRowOrbitMatrix R n v k t l μ =
      ((∀ i, 0 < n i) ∧
        ∑ i, n i = v ∧
        (∀ i j, R i j ≤ n j) ∧
        (∀ i, R i i ≤ n i - 1) ∧
        (∀ i, ∑ j, R i j = k) ∧
        (∀ j, ∑ i, ((n i : ℚ) / n j) * R i j = k) ∧
        ∀ i j, ∑ s, (R i s : ℤ) * R s j =
          (if i = j then (t : ℤ) - μ else 0) + R i j * l + ((n j : ℤ) - R i j) * μ) :=
  rfl

/-- Characterization of `IsRowOrbitMatrix`. -/
@[simp, grind =]
theorem isRowOrbitMatrix_iff {b : ℕ} (R : Matrix (Fin b) (Fin b) ℕ) (n : Fin b → ℕ)
    (v k t l μ : ℕ) :
    IsRowOrbitMatrix R n v k t l μ ↔
      (∀ i, 0 < n i) ∧
        ∑ i, n i = v ∧
        (∀ i j, R i j ≤ n j) ∧
        (∀ i, R i i ≤ n i - 1) ∧
        (∀ i, ∑ j, R i j = k) ∧
        (∀ j, ∑ i, ((n i : ℚ) / n j) * R i j = k) ∧
        ∀ i j, ∑ s, (R i s : ℤ) * R s j =
          (if i = j then (t : ℤ) - μ else 0) + R i j * l + ((n j : ℤ) - R i j) * μ :=
  .rfl

private lemma quad_row_eq_iff {b : ℕ} (R : Matrix (Fin b) (Fin b) ℕ) (n : Fin b → ℕ)
    (t l μ : ℕ) :
    (∀ i j, ∑ s, (R i s : ℤ) * R s j =
      (if i = j then (t : ℤ) - μ else 0) + R i j * l + ((n j : ℤ) - R i j) * μ) ↔
    (∀ i m, ∑ j, (R i j : ℤ) * R j m =
      ((t : ℤ) - μ) * (if i = m then 1 else 0) + ((l : ℤ) - μ) * R i m + (μ : ℤ) * n m) := by
  refine forall₂_congr fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, ite_eq_left rfl]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> [rw [h]; rw [h]] <;> ring
  · rw [ite_eq_right hij, ite_eq_right hij]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> [rw [h]; rw [h]] <;> ring

/-- Equivalence between `IsRowOrbitMatrix` and `Digraph.IsRowOrbitMatrix` together with the
orbit-size entry bounds `R i j ≤ n j` and `R i i ≤ n i - 1`. -/
theorem isRowOrbitMatrix_iff_digraphIsRowOrbitMatrix {b : ℕ}
    (R : Matrix (Fin b) (Fin b) ℕ) (n : Fin b → ℕ) (v k t l μ : ℕ) :
    IsRowOrbitMatrix R n v k t l μ ↔
      Digraph.IsRowOrbitMatrix R n v k t l μ ∧
        (∀ i j, R i j ≤ n j) ∧ (∀ i, R i i ≤ n i - 1) := by
  rw [isRowOrbitMatrix_iff, Digraph.isRowOrbitMatrix_iff_div (K := ℚ), quad_row_eq_iff]
  tauto

/-- When the orbit-size entry bounds `R i j ≤ n j` and `R i i ≤ n i - 1` hold,
`IsRowOrbitMatrix` is equivalent to `Digraph.IsRowOrbitMatrix`. -/
theorem isRowOrbitMatrix_iff_digraphIsRowOrbitMatrix_of_le {b : ℕ}
    {R : Matrix (Fin b) (Fin b) ℕ} {n : Fin b → ℕ} {v k t l μ : ℕ}
    (hbound : ∀ i j, R i j ≤ n j) (hdiag : ∀ i, R i i ≤ n i - 1) :
    IsRowOrbitMatrix R n v k t l μ ↔ Digraph.IsRowOrbitMatrix R n v k t l μ := by
  rw [isRowOrbitMatrix_iff_digraphIsRowOrbitMatrix]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hbound, hdiag⟩⟩

/-- The row orbit matrix of a `(v, k, t, l, μ)`-DSRG `D` under an automorphism group action
`A` and orbit numbering `orb` satisfies `IsRowOrbitMatrix`. -/
theorem rowOrbitMat_isRowOrbitMatrix {G V : Type*} [Group G] [Fintype V] {D : Digraph V}
    {v k t l μ : ℕ} (hD : D.IsDSRGWith v k t l μ) (A : AutAction G V D)
    {b : ℕ} (orb : Fin b ≃ @MulAction.orbitRel.Quotient G V _ A.mulAction) :
    IsRowOrbitMatrix (rowOrbitMat A orb) (orbitLen A orb) v k t l μ := by
  let _ := A.mulAction
  rw [isRowOrbitMatrix_iff_digraphIsRowOrbitMatrix]
  refine ⟨?_, rowOrbitMat_le A orb, rowOrbitMat_self_le hD.isLoopless A orb⟩
  exact hD.isRowOrbitMatrix A.isAut orb

/-- A `b × b` nonnegative integer matrix `C` is a column orbit matrix for a `(v, k, t, l, μ)`-DSRG
with orbit lengths distribution `n : Fin b → ℕ` if every `n i > 0`, `∑ i, n i = v`,
`C i j ≤ n i`, `C i i ≤ n i - 1`, every column sum of `C` equals `k`, every `n`-weighted row sum
`∑ j, (n j / n i) * C i j` equals `k`, and `C` satisfies the quadratic DSRG orbit equation. -/
@[expose] def IsColOrbitMatrix {b : ℕ} (C : Matrix (Fin b) (Fin b) ℕ) (n : Fin b → ℕ)
    (v k t l μ : ℕ) : Prop :=
  (∀ i, 0 < n i) ∧
    ∑ i, n i = v ∧
    (∀ i j, C i j ≤ n i) ∧
    (∀ i, C i i ≤ n i - 1) ∧
    (∀ j, ∑ i, C i j = k) ∧
    (∀ i, ∑ j, ((n j : ℚ) / n i) * C i j = k) ∧
    ∀ i j, ∑ s, (C i s : ℤ) * C s j =
      (if i = j then (t : ℤ) - μ else 0) + C i j * l + ((n i : ℤ) - C i j) * μ

/-- Definitional unfolding of `IsColOrbitMatrix`. -/
lemma isColOrbitMatrix_def {b : ℕ} (C : Matrix (Fin b) (Fin b) ℕ) (n : Fin b → ℕ)
    (v k t l μ : ℕ) :
    IsColOrbitMatrix C n v k t l μ =
      ((∀ i, 0 < n i) ∧
        ∑ i, n i = v ∧
        (∀ i j, C i j ≤ n i) ∧
        (∀ i, C i i ≤ n i - 1) ∧
        (∀ j, ∑ i, C i j = k) ∧
        (∀ i, ∑ j, ((n j : ℚ) / n i) * C i j = k) ∧
        ∀ i j, ∑ s, (C i s : ℤ) * C s j =
          (if i = j then (t : ℤ) - μ else 0) + C i j * l + ((n i : ℤ) - C i j) * μ) :=
  rfl

/-- Characterization of `IsColOrbitMatrix`. -/
@[simp, grind =]
theorem isColOrbitMatrix_iff {b : ℕ} (C : Matrix (Fin b) (Fin b) ℕ) (n : Fin b → ℕ)
    (v k t l μ : ℕ) :
    IsColOrbitMatrix C n v k t l μ ↔
      (∀ i, 0 < n i) ∧
        ∑ i, n i = v ∧
        (∀ i j, C i j ≤ n i) ∧
        (∀ i, C i i ≤ n i - 1) ∧
        (∀ j, ∑ i, C i j = k) ∧
        (∀ i, ∑ j, ((n j : ℚ) / n i) * C i j = k) ∧
        ∀ i j, ∑ s, (C i s : ℤ) * C s j =
          (if i = j then (t : ℤ) - μ else 0) + C i j * l + ((n i : ℤ) - C i j) * μ :=
  .rfl

private lemma quad_col_eq_iff {b : ℕ} (C : Matrix (Fin b) (Fin b) ℕ) (n : Fin b → ℕ)
    (t l μ : ℕ) :
    (∀ i j, ∑ s, (C i s : ℤ) * C s j =
      (if i = j then (t : ℤ) - μ else 0) + C i j * l + ((n i : ℤ) - C i j) * μ) ↔
    (∀ i m, ∑ j, (C i j : ℤ) * C j m =
      ((t : ℤ) - μ) * (if i = m then 1 else 0) + ((l : ℤ) - μ) * C i m + (μ : ℤ) * n i) := by
  refine forall₂_congr fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, ite_eq_left rfl]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> [rw [h]; rw [h]] <;> ring
  · rw [ite_eq_right hij, ite_eq_right hij]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> [rw [h]; rw [h]] <;> ring

/-- Equivalence between `IsColOrbitMatrix` and `Digraph.IsColOrbitMatrix` together with the
orbit-size entry bounds `C i j ≤ n i` and `C i i ≤ n i - 1`. -/
theorem isColOrbitMatrix_iff_digraphIsColOrbitMatrix {b : ℕ}
    (C : Matrix (Fin b) (Fin b) ℕ) (n : Fin b → ℕ) (v k t l μ : ℕ) :
    IsColOrbitMatrix C n v k t l μ ↔
      Digraph.IsColOrbitMatrix C n v k t l μ ∧
        (∀ i j, C i j ≤ n i) ∧ (∀ i, C i i ≤ n i - 1) := by
  rw [isColOrbitMatrix_iff, Digraph.isColOrbitMatrix_iff_div (K := ℚ), quad_col_eq_iff]
  tauto

/-- When the orbit-size entry bounds `C i j ≤ n i` and `C i i ≤ n i - 1` hold,
`IsColOrbitMatrix` is equivalent to `Digraph.IsColOrbitMatrix`. -/
theorem isColOrbitMatrix_iff_digraphIsColOrbitMatrix_of_le {b : ℕ}
    {C : Matrix (Fin b) (Fin b) ℕ} {n : Fin b → ℕ} {v k t l μ : ℕ}
    (hbound : ∀ i j, C i j ≤ n i) (hdiag : ∀ i, C i i ≤ n i - 1) :
    IsColOrbitMatrix C n v k t l μ ↔ Digraph.IsColOrbitMatrix C n v k t l μ := by
  rw [isColOrbitMatrix_iff_digraphIsColOrbitMatrix]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hbound, hdiag⟩⟩

/-- The column orbit matrix of a `(v, k, t, l, μ)`-DSRG `D` under an automorphism group action
`A` and orbit numbering `orb` satisfies `IsColOrbitMatrix`. -/
theorem colOrbitMat_isColOrbitMatrix {G V : Type*} [Group G] [Fintype V] {D : Digraph V}
    {v k t l μ : ℕ} (hD : D.IsDSRGWith v k t l μ) (A : AutAction G V D)
    {b : ℕ} (orb : Fin b ≃ @MulAction.orbitRel.Quotient G V _ A.mulAction) :
    IsColOrbitMatrix (colOrbitMat A orb) (orbitLen A orb) v k t l μ := by
  let _ := A.mulAction
  rw [isColOrbitMatrix_iff_digraphIsColOrbitMatrix]
  refine ⟨?_, colOrbitMat_le A orb, colOrbitMat_self_le hD.isLoopless A orb⟩
  exact hD.isColOrbitMatrix A.isAut orb

/-- Reciprocity equivalence between abstract row and column orbit matrices: whenever
`n i * R i j = n j * C i j` for all `i, j`, `IsRowOrbitMatrix R n v k t l μ` holds if and only if
`IsColOrbitMatrix C n v k t l μ`. -/
theorem row_col_orbit_matrix_reciprocity {b : ℕ} {R C : Matrix (Fin b) (Fin b) ℕ}
    {n : Fin b → ℕ} {v k t l μ : ℕ} (hmul : ∀ i j, n i * R i j = n j * C i j) :
    IsRowOrbitMatrix R n v k t l μ ↔ IsColOrbitMatrix C n v k t l μ := by
  rw [isRowOrbitMatrix_iff_digraphIsRowOrbitMatrix, isColOrbitMatrix_iff_digraphIsColOrbitMatrix,
    Digraph.isRowOrbitMatrix_iff_isColOrbitMatrix_of_mul hmul]
  refine ⟨fun ⟨hC, hRle, hRdiag⟩ ↦ ?_, fun ⟨hC, hCle, hCdiag⟩ ↦ ?_⟩
  · have hn := ((Digraph.isColOrbitMatrix_iff _ _ _ _ _ _ _).mp hC).1
    refine ⟨hC, fun i j ↦ ?_, fun i ↦ ?_⟩
    · exact Nat.le_of_mul_le_mul_left
        ((hmul i j).symm.trans_le
          ((Nat.mul_le_mul_left (n i) (hRle i j)).trans_eq (mul_comm (n i) (n j)))) (hn j)
    · have hii : R i i = C i i := Nat.eq_of_mul_eq_mul_left (hn i) (hmul i i)
      exact hii ▸ hRdiag i
  · have hn := ((Digraph.isColOrbitMatrix_iff _ _ _ _ _ _ _).mp hC).1
    refine ⟨hC, fun i j ↦ ?_, fun i ↦ ?_⟩
    · exact Nat.le_of_mul_le_mul_left
        ((hmul i j).trans_le
          ((Nat.mul_le_mul_left (n j) (hCle i j)).trans_eq (mul_comm (n j) (n i)))) (hn i)
    · have hii : R i i = C i i := Nat.eq_of_mul_eq_mul_left (hn i) (hmul i i)
      exact hii.symm ▸ hCdiag i

/-! ### 5. Concrete Instantiations and Source Discrepancy Counterexamples -/

private instance : DecidableRel Digraph.dsrgSix.Adj := fun u v ↦ by
  rw [Digraph.dsrgSix_adj]; infer_instance

/-- Automorphism group action of `Multiplicative (ZMod 2)` on `Digraph.dsrgSix` swapping
`(0, 3)`, `(1, 5)`, and `(2, 4)`. -/
def dsrgSixZModTwoAut :
    AutAction (Multiplicative (ZMod 2)) (Fin 6) Digraph.dsrgSix where
  mulAction := Digraph.dsrgSixZModTwoAction
  isAut g u v := by
    change Digraph.dsrgSix.Adj (Digraph.dsrgSixZModTwoAction.smul g u)
      (Digraph.dsrgSixZModTwoAction.smul g v) ↔ Digraph.dsrgSix.Adj u v
    rw [Digraph.dsrgSixZModTwoAction_smul, Digraph.dsrgSixZModTwoAction_smul,
      Digraph.dsrgSix_adj, Digraph.dsrgSix_adj]
    revert g u v
    decide

/-- Automorphism group action of `Multiplicative (ZMod 3)` on `Digraph.dsrgSix` cycling
`0 → 1 → 2 → 0` and `3 → 4 → 5 → 3`. -/
def dsrgSixZModThreeAut :
    AutAction (Multiplicative (ZMod 3)) (Fin 6) Digraph.dsrgSix where
  mulAction := Digraph.dsrgSixZModThreeAction
  isAut g u v := by
    change Digraph.dsrgSix.Adj (Digraph.dsrgSixZModThreeAction.smul g u)
      (Digraph.dsrgSixZModThreeAction.smul g v) ↔ Digraph.dsrgSix.Adj u v
    rw [Digraph.dsrgSixZModThreeAction_smul, Digraph.dsrgSixZModThreeAction_smul,
      Digraph.dsrgSix_adj, Digraph.dsrgSix_adj]
    revert g u v
    decide

/-- Orbit numbering `Fin 3 ≃ MulAction.orbitRel.Quotient (Multiplicative (ZMod 2)) (Fin 6)` for
`dsrgSixZModTwoAut` with orbits `{0, 3}`, `{1, 5}`, and `{2, 4}`. -/
def dsrgSixZModTwoOrb :
    Fin 3 ≃
      @MulAction.orbitRel.Quotient (Multiplicative (ZMod 2)) (Fin 6) _
        dsrgSixZModTwoAut.mulAction :=
  let _ := dsrgSixZModTwoAut.mulAction
  let idx : Fin 6 → Fin 3 := fun x ↦
    match x with
    | 0 => 0
    | 1 => 1
    | 2 => 2
    | 3 => 0
    | 4 => 2
    | 5 => 1
  let rep : Fin 3 → Fin 6 := fun i ↦
    match i with
    | 0 => 0
    | 1 => 1
    | 2 => 2
  { toFun := fun i ↦ Quotient.mk'' (rep i)
    invFun := fun ω ↦ Quotient.liftOn' ω idx fun a b hab ↦ by
      rcases hab with ⟨g, rfl⟩
      change idx (Digraph.dsrgSixZModTwoAction.smul g b) = idx b
      rw [Digraph.dsrgSixZModTwoAction_smul]
      revert g b; decide
    left_inv := fun i ↦ by revert i; decide
    right_inv := fun ω ↦ Quotient.inductionOn' ω fun x ↦ Quotient.sound' (by
      change ∃ g : Multiplicative (ZMod 2),
        Digraph.dsrgSixZModTwoAction.smul g x = rep (idx x)
      simp_rw [Digraph.dsrgSixZModTwoAction_smul]
      revert x; decide) }

/-- Orbit numbering `Fin 2 ≃ MulAction.orbitRel.Quotient (Multiplicative (ZMod 3)) (Fin 6)` for
`dsrgSixZModThreeAut` with orbits `{0, 1, 2}` and `{3, 4, 5}`. -/
def dsrgSixZModThreeOrb :
    Fin 2 ≃
      @MulAction.orbitRel.Quotient (Multiplicative (ZMod 3)) (Fin 6) _
        dsrgSixZModThreeAut.mulAction :=
  let _ := dsrgSixZModThreeAut.mulAction
  let idx : Fin 6 → Fin 2 := fun x ↦ if x.val < 3 then 0 else 1
  let rep : Fin 2 → Fin 6 := fun i ↦ if i = 0 then 0 else 3
  { toFun := fun i ↦ Quotient.mk'' (rep i)
    invFun := fun ω ↦ Quotient.liftOn' ω idx fun a b hab ↦ by
      rcases hab with ⟨g, rfl⟩
      change idx (Digraph.dsrgSixZModThreeAction.smul g b) = idx b
      rw [Digraph.dsrgSixZModThreeAction_smul]
      revert g b; decide
    left_inv := fun i ↦ by revert i; decide
    right_inv := fun ω ↦ Quotient.inductionOn' ω fun x ↦ Quotient.sound' (by
      change ∃ g : Multiplicative (ZMod 3),
        Digraph.dsrgSixZModThreeAction.smul g x = rep (idx x)
      simp_rw [Digraph.dsrgSixZModThreeAction_smul]
      revert x; decide) }

/-- Equitable partition of `Digraph.dsrgSix` induced by `dsrgSixZModTwoAut`. -/
noncomputable def dsrgSixZModTwoEquitable : EquitablePartition (Fin 6) (Fin 3) :=
  dsrgSixZModTwoAut.equitablePartition dsrgSixZModTwoOrb

/-- Equitable partition of `Digraph.dsrgSix` induced by `dsrgSixZModThreeAut`. -/
noncomputable def dsrgSixZModThreeEquitable : EquitablePartition (Fin 6) (Fin 2) :=
  dsrgSixZModThreeAut.equitablePartition dsrgSixZModThreeOrb

/-- The quotient characteristic polynomial of `dsrgSixZModTwoEquitable` divides that of
`Digraph.dsrgSix.adjMatrix ℚ`. -/
theorem dsrgSixZModTwo_charpoly_dvd :
    (dsrgSixZModTwoEquitable.quotient.map (Nat.cast : ℕ → ℚ)).charpoly ∣
      (Digraph.dsrgSix.adjMatrix ℚ).charpoly := by
  let _ := dsrgSixZModTwoAut.mulAction
  exact dsrgSixZModTwoEquitable.charpoly_dvd
    (dsrgSixZModTwoOrb.symm.surjective.comp Quotient.mk''_surjective) ℚ

/-- The quotient characteristic polynomial of `dsrgSixZModThreeEquitable` divides that of
`Digraph.dsrgSix.adjMatrix ℚ`. -/
theorem dsrgSixZModThree_charpoly_dvd :
    (dsrgSixZModThreeEquitable.quotient.map (Nat.cast : ℕ → ℚ)).charpoly ∣
      (Digraph.dsrgSix.adjMatrix ℚ).charpoly := by
  let _ := dsrgSixZModThreeAut.mulAction
  exact dsrgSixZModThreeEquitable.charpoly_dvd
    (dsrgSixZModThreeOrb.symm.surjective.comp Quotient.mk''_surjective) ℚ

/-- The `3 × 3` row and column orbit matrices of `Digraph.dsrgSix` under `dsrgSixZModTwoAut`
satisfy `IsRowOrbitMatrix` and `IsColOrbitMatrix` with parameters `(6, 2, 1, 0, 1)`. -/
theorem dsrgSixZModTwo_isOrbitMatrix :
    IsRowOrbitMatrix (rowOrbitMat dsrgSixZModTwoAut dsrgSixZModTwoOrb)
      (orbitLen dsrgSixZModTwoAut dsrgSixZModTwoOrb) 6 2 1 0 1 ∧
    IsColOrbitMatrix (colOrbitMat dsrgSixZModTwoAut dsrgSixZModTwoOrb)
      (orbitLen dsrgSixZModTwoAut dsrgSixZModTwoOrb) 6 2 1 0 1 :=
  ⟨rowOrbitMat_isRowOrbitMatrix Digraph.isProperDSRGWith_dsrgSix.isDSRGWith
      dsrgSixZModTwoAut dsrgSixZModTwoOrb,
    colOrbitMat_isColOrbitMatrix Digraph.isProperDSRGWith_dsrgSix.isDSRGWith
      dsrgSixZModTwoAut dsrgSixZModTwoOrb⟩

/-- The `2 × 2` row and column orbit matrices of `Digraph.dsrgSix` under `dsrgSixZModThreeAut`
satisfy `IsRowOrbitMatrix` and `IsColOrbitMatrix` with parameters `(6, 2, 1, 0, 1)`. -/
theorem dsrgSixZModThree_isOrbitMatrix :
    IsRowOrbitMatrix (rowOrbitMat dsrgSixZModThreeAut dsrgSixZModThreeOrb)
      (orbitLen dsrgSixZModThreeAut dsrgSixZModThreeOrb) 6 2 1 0 1 ∧
    IsColOrbitMatrix (colOrbitMat dsrgSixZModThreeAut dsrgSixZModThreeOrb)
      (orbitLen dsrgSixZModThreeAut dsrgSixZModThreeOrb) 6 2 1 0 1 :=
  ⟨rowOrbitMat_isRowOrbitMatrix Digraph.isProperDSRGWith_dsrgSix.isDSRGWith
      dsrgSixZModThreeAut dsrgSixZModThreeOrb,
    colOrbitMat_isColOrbitMatrix Digraph.isProperDSRGWith_dsrgSix.isDSRGWith
      dsrgSixZModThreeAut dsrgSixZModThreeOrb⟩

/-- Counterexample refuting `R = Cᵀ`: for `dsrgSixZModTwoAut` on the `(6, 2, 1, 0, 1)`-DSRG
`Digraph.dsrgSix`, `rowOrbitMat dsrgSixZModTwoAut orb ≠ (colOrbitMat dsrgSixZModTwoAut orb)ᵀ` for
every orbit numbering `orb`. -/
theorem erratum_rowOrbitMatrix_ne_colOrbitMatrix_transpose {b : ℕ}
    (orb : Fin b ≃
      @MulAction.orbitRel.Quotient (Multiplicative (ZMod 2)) (Fin 6) _
        dsrgSixZModTwoAut.mulAction) :
    rowOrbitMat dsrgSixZModTwoAut orb ≠ (colOrbitMat dsrgSixZModTwoAut orb)ᵀ := by
  intro heq
  let _ := dsrgSixZModTwoAut.mulAction
  let ω₀ : MulAction.orbitRel.Quotient (Multiplicative (ZMod 2)) (Fin 6) := Quotient.mk'' 0
  let ω₁ : MulAction.orbitRel.Quotient (Multiplicative (ZMod 2)) (Fin 6) := Quotient.mk'' 1
  set i := orb.symm ω₀
  set j := orb.symm ω₁
  have hi : orb i = ω₀ := orb.apply_symm_apply ω₀
  have hj : orb j = ω₁ := orb.apply_symm_apply ω₁
  have hij := congr_fun (congr_fun heq i) j
  rw [Matrix.transpose_apply] at hij
  have hmem0i : (0 : Fin 6) ∈ Digraph.orbitSet (Multiplicative (ZMod 2)) (Fin 6) (orb i) := by
    rw [Digraph.mem_orbitSet_iff, hi]
  rw [rowOrbitMat_apply dsrgSixZModTwoAut orb hmem0i j,
    colOrbitMat_apply dsrgSixZModTwoAut orb j hmem0i, hj] at hij
  have hy_iff : ∀ y : Fin 6,
      y ∈ Digraph.orbitSet (Multiplicative (ZMod 2)) (Fin 6) ω₁ ↔ y = 1 ∨ y = 5 := by
    intro y
    simp only [Digraph.mem_orbitSet_iff]
    change Quotient.mk'' y = Quotient.mk'' (1 : Fin 6) ↔ y = 1 ∨ y = 5
    rw [Quotient.eq'', MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    change (∃ g : Multiplicative (ZMod 2),
      Digraph.dsrgSixZModTwoAction.smul g 1 = y) ↔ y = 1 ∨ y = 5
    simp_rw [Digraph.dsrgSixZModTwoAction_smul]
    revert y
    decide
  have hrow1 : (Digraph.dsrgSix.outNeighborSet 0 ∩
      Digraph.orbitSet (Multiplicative (ZMod 2)) (Fin 6) ω₁).ncard = 1 := by
    have hset : Digraph.dsrgSix.outNeighborSet 0 ∩
        Digraph.orbitSet (Multiplicative (ZMod 2)) (Fin 6) ω₁ = ({1} : Set (Fin 6)) := by
      ext y
      simp only [Set.mem_inter_iff, Digraph.mem_outNeighborSet_iff, hy_iff,
        Set.mem_singleton_iff, Digraph.dsrgSix_adj]
      revert y
      decide
    rw [hset, Set.ncard_singleton]
  have hcol0 : (Digraph.orbitSet (Multiplicative (ZMod 2)) (Fin 6) ω₁ ∩
      Digraph.dsrgSix.inNeighborSet 0).ncard = 0 := by
    have hset : Digraph.orbitSet (Multiplicative (ZMod 2)) (Fin 6) ω₁ ∩
        Digraph.dsrgSix.inNeighborSet 0 = ∅ := by
      ext y
      simp only [Set.mem_inter_iff, Digraph.mem_inNeighborSet_iff, hy_iff,
        Set.mem_empty_iff_false, iff_false, not_and, Digraph.dsrgSix_adj]
      revert y
      decide
    rw [hset, Set.ncard_empty]
  omega

/-- For `b = 2` and positive orbit sizes `n : Fin 2 → ℕ`, constant column sums `∑ i, C i j = k`
force the two weighted row sums to be equal to `k` simultaneously, explaining why `b = 3` is the
minimal dimension for an existential-vs-universal row-sum counterexample. -/
theorem no_two_by_two_unquantified_colOrbitMatrix_counterexample
    (n : Fin 2 → ℕ) (hn : ∀ i, 0 < n i) (C : Matrix (Fin 2) (Fin 2) ℕ) (k : ℕ)
    (hcol : ∀ j, ∑ i, C i j = k) :
    (∑ j, ((n j : ℚ) / n 0) * C 0 j = k) ↔ (∑ j, ((n j : ℚ) / n 1) * C 1 j = k) := by
  have hn0 : (n 0 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hn 0).ne'
  have hn1 : (n 1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hn 1).ne'
  have hc0 : (C 0 0 : ℚ) + C 1 0 = k := by exact_mod_cast hcol 0
  have hc1 : (C 0 1 : ℚ) + C 1 1 = k := by exact_mod_cast hcol 1
  simp only [Fin.sum_univ_two]
  constructor <;> intro h
  · have h0' : (n 0 : ℚ) * C 0 0 + (n 1 : ℚ) * C 0 1 = (n 0 : ℚ) * k := by
      field_simp [hn0] at h
      linarith
    have h1' : (n 0 : ℚ) * C 1 0 + (n 1 : ℚ) * C 1 1 = (n 1 : ℚ) * k := by
      nlinarith
    field_simp [hn1]
    linarith
  · have h1' : (n 0 : ℚ) * C 1 0 + (n 1 : ℚ) * C 1 1 = (n 1 : ℚ) * k := by
      field_simp [hn1] at h
      linarith
    have h0' : (n 0 : ℚ) * C 0 0 + (n 1 : ℚ) * C 0 1 = (n 0 : ℚ) * k := by
      nlinarith
    field_simp [hn0]
    linarith

/-- Counterexample showing that the universal quantifier `∀ i` on the weighted row-sum condition
in the column orbit matrix definition cannot be weakened to `∃ i`: for
`C = Matrix.of ![![0, 1, 1], ![1, 0, 1], ![1, 1, 0]]` and `n = ![2, 1, 3]` with
`(v, k, t, l, μ) = (6, 2, 2, 1, 0)`, all orbit-size bounds, column-sum conditions, and quadratic
equations hold, and the weighted row sum equals `2` at `i = 0`, yet fails at `i = 1` and `i = 2`,
so `¬ IsColOrbitMatrix C n 6 2 2 1 0`. -/
theorem erratum_colOrbitMatrix_unquantified_row_sum :
    let C : Matrix (Fin 3) (Fin 3) ℕ := Matrix.of ![![0, 1, 1], ![1, 0, 1], ![1, 1, 0]]
    let n : Fin 3 → ℕ := ![2, 1, 3]
    (∀ i, 0 < n i) ∧
      ∑ i, n i = 6 ∧
      (∀ i j, C i j ≤ n i) ∧
      (∀ i, C i i ≤ n i - 1) ∧
      (∀ j, ∑ i, C i j = 2) ∧
      (∀ i j, ∑ s, (C i s : ℤ) * C s j =
        (if i = j then (2 : ℤ) - 0 else 0) + C i j * 1 + ((n i : ℤ) - C i j) * 0) ∧
      (∑ j, ((n j : ℚ) / n 0) * C 0 j = 2) ∧
      (∑ j, ((n j : ℚ) / n 1) * C 1 j ≠ 2) ∧
      ¬ IsColOrbitMatrix C n 6 2 2 1 0 := by
  intro C n
  have hpos : ∀ i, 0 < n i := fun i ↦ by fin_cases i <;> decide
  have hsum_n : ∑ i, n i = 6 := by decide
  have hle : ∀ i j, C i j ≤ n i := fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  have hdiag : ∀ i, C i i ≤ n i - 1 := fun i ↦ by fin_cases i <;> decide
  have hcol : ∀ j, ∑ i, C i j = 2 := fun j ↦ by fin_cases j <;> decide
  have hquad : ∀ i j, ∑ s, (C i s : ℤ) * C s j =
      (if i = j then (2 : ℤ) - 0 else 0) + C i j * 1 + ((n i : ℤ) - C i j) * 0 :=
    fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  have h0 : ∑ j, ((n j : ℚ) / n 0) * C 0 j = 2 := by
    simp [Fin.sum_univ_three, C, n]
    norm_num
  have h1 : ∑ j, ((n j : ℚ) / n 1) * C 1 j ≠ 2 := by
    simp [Fin.sum_univ_three, C, n]
  refine ⟨hpos, hsum_n, hle, hdiag, hcol, hquad, h0, h1, fun hcolMat ↦ ?_⟩
  exact h1 (by simpa using ((isColOrbitMatrix_iff C n 6 2 2 1 0).mp hcolMat).2.2.2.2.2.1 1)

/-- Witness showing that the orbit-size entry bounds `R i j ≤ n j` and `R i i ≤ n i - 1` in
`IsRowOrbitMatrix` are independent of the algebraic conditions in `Digraph.IsRowOrbitMatrix`. -/
theorem exists_digraphIsRowOrbitMatrix_not_isRowOrbitMatrix :
    ∃ (b : ℕ) (R : Matrix (Fin b) (Fin b) ℕ) (n : Fin b → ℕ) (v k t l μ : ℕ),
      Digraph.IsRowOrbitMatrix R n v k t l μ ∧ ¬ IsRowOrbitMatrix R n v k t l μ := by
  refine ⟨3, Matrix.of ![![1, 0, 2], ![1, 0, 2], ![0, 2, 1]], ![1, 2, 3], 6, 3, 2, 1, 2, ?_, ?_⟩
  · rw [Digraph.isRowOrbitMatrix_iff]
    refine ⟨fun i ↦ by fin_cases i <;> decide, by decide,
      fun i ↦ by fin_cases i <;> decide,
      fun j ↦ by fin_cases j <;> decide,
      fun i m ↦ by fin_cases i <;> fin_cases m <;> decide⟩
  · intro hR
    have h00 := (isRowOrbitMatrix_iff _ _ _ _ _ _ _).mp hR |>.2.2.2.1 0
    revert h00
    decide

end Papers.arxiv_2412_14787
