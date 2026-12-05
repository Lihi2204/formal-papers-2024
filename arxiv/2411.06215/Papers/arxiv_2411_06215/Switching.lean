module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Peter Grindrod and Ka Man Yim, "Dynamical Systems On Generalised Klein Bottles",
   arXiv:2411.06215 (v1), https://arxiv.org/abs/2411.06215. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Binary Coupling Bipartite Graphs and Smooth Switching Functions

This module formalizes the combinatorial irreducibility theory of binary coupling matrices and the
explicit analytic construction of smooth switching functions on Euclidean Klein-coordinate spaces
for generalised Klein bottles.

Given a binary matrix `B : Matrix I J (ZMod 2)` encoding which toroidal coordinates in `I` are
reflected when Klein coordinates in `J` are incremented by `1`:

1. We construct the block adjacency matrix `bipartiteAdjMatrix B` and the associated bipartite
   simple graph `bipartiteGraph B` on `I ⊕ J`, prove that `(bipartiteGraph B).adjMatrix (ZMod 2)`
   agrees with `bipartiteAdjMatrix B`, and define irreducibility `IsIrreducibleCoupling B` as
   connectedness of `bipartiteGraph B`. We prove non-isolation of toroidal and Klein coordinates,
   uniqueness of the irreducible binary coupling matrix when `k₁ = 1` or `k₂ = 1`, and
   reducibility of non-trivial block-diagonal coupling matrices.
2. On `EuclideanSpace ℝ (Fin k₂)`, we construct the half-cosine factors `switchingFactorPos` and
   `switchingFactorNeg`, the alternating product `switchingDiff B i` (`S_i`), and the subset-sum
   switching functions `switchingEven B i` (`T_{i,1}`) and `switchingOdd B i` (`T_{i,2}`). We
   establish their non-negativity, partition-of-unity and difference identities, closed-form
   half-sum formulas, real-analyticity (`ContDiff ℝ n` for all `n : ℕ∞ω`), values at the origin,
   2-periodicity, and integer-lattice parity-swap laws, together with the abstract switching-pair
   predicate `IsSwitchingPair`.

## Main declarations

* `GeneralizedKleinBottle.bipartiteAdjMatrix`: block adjacency matrix `Matrix.fromBlocks 0 B Bᵀ 0`
  over `ZMod 2`.
* `GeneralizedKleinBottle.bipartiteGraph`: bipartite `SimpleGraph (I ⊕ J)` with edges between
  `Sum.inl i` and `Sum.inr j` whenever `B i j = 1`.
* `GeneralizedKleinBottle.bipartiteGraph_adjMatrix`: identification of the `ZMod 2` adjacency
  matrix of `bipartiteGraph B` with `bipartiteAdjMatrix B`.
* `GeneralizedKleinBottle.IsIrreducibleCoupling`: connectedness of `bipartiteGraph B`, with
  non-isolation (`IsIrreducibleCoupling.nonisolated`), uniqueness for `k₁ = 1` or `k₂ = 1`
  (`isIrreducibleCoupling_fin_one_left_iff`, `isIrreducibleCoupling_fin_one_right_iff`), and
  block-diagonal reducibility (`not_isIrreducibleCoupling_fromBlocks_left`).
* `GeneralizedKleinBottle.switchingFactorPos`, `GeneralizedKleinBottle.switchingFactorNeg`:
  half-cosine factors `(1 ± cos (π u)) / 2`.
* `GeneralizedKleinBottle.activeKleinCoords`: active Klein indices `{k | B i k = 1}` for row `i`.
* `GeneralizedKleinBottle.switchingDiff`, `GeneralizedKleinBottle.switchingEven`,
  `GeneralizedKleinBottle.switchingOdd`: smooth switching functions `S_i`, `T_{i,1}`, `T_{i,2}` on
  `EuclideanSpace ℝ (Fin k₂)`.
* `GeneralizedKleinBottle.IsSwitchingPair`: abstract smooth switching-pair specification on
  `EuclideanSpace ℝ (Fin k₂)`, instantiated by `isSwitchingPair_switchingEven_switchingOdd`.

## Source correspondence

* Bipartite adjacency matrix, irreducibility, non-isolation, block-diagonal reducibility, and
  `k₁ = 1` / `k₂ = 1` uniqueness (`\label{bip}`): `bipartiteAdjMatrix`, `bipartiteGraph`,
  `bipartiteGraph_adjMatrix`, `IsIrreducibleCoupling`, `IsIrreducibleCoupling.exists_klein_eq_one`,
  `IsIrreducibleCoupling.exists_toroidal_eq_one`, `IsIrreducibleCoupling.nonisolated`,
  `isIrreducibleCoupling_fin_one_left_iff`, `isIrreducibleCoupling_fin_one_right_iff`,
  `isIrreducibleCoupling_fin_one_one_iff`, `not_isIrreducibleCoupling_fromBlocks_left`.
* Smooth switching functions `S_i`, `T_{i,1}`, `T_{i,2}`, parity-swap transformation under integer
  shifts, and 2-periodicity (`\label{ANZ}`): `switchingFactorPos`, `switchingFactorNeg`,
  `activeKleinCoords`, `switchingDiff`, `switchingDiff_eq_prod_cos`, `switchingEven`,
  `switchingOdd`, `switchingEven_nonneg`, `switchingOdd_nonneg`,
  `switchingEven_add_switchingOdd`, `switchingEven_sub_switchingOdd`, `switchingEven_eq_half`,
  `switchingOdd_eq_half`, `contDiff_switchingDiff`, `contDiff_switchingEven`,
  `contDiff_switchingOdd`, `switchingDiff_zero`, `switchingEven_zero`, `switchingOdd_zero`,
  `switchingDiff_add_int`, `IsSwitchingPair`, `IsSwitchingPair.add_int_of_even`,
  `IsSwitchingPair.add_int_of_odd`, `isSwitchingPair_switchingEven_switchingOdd`.
-/

public section
open scoped ContDiff Matrix

namespace Papers.arxiv_2411_06215.GeneralizedKleinBottle

/-! ### Bipartite graph of a binary coupling matrix -/

section BipartiteComputable

variable {I J I' J' : Type*}

/-- Block adjacency matrix `Matrix.fromBlocks 0 B Bᵀ 0` over `ZMod 2` of the bipartite graph
associated with a binary coupling matrix `B : Matrix I J (ZMod 2)`. -/
def bipartiteAdjMatrix (B : Matrix I J (ZMod 2)) : Matrix (I ⊕ J) (I ⊕ J) (ZMod 2) :=
  Matrix.fromBlocks 0 B Bᵀ 0

theorem bipartiteAdjMatrix_def (B : Matrix I J (ZMod 2)) :
    bipartiteAdjMatrix B = Matrix.fromBlocks 0 B Bᵀ 0 := by rfl

@[simp, grind =]
theorem bipartiteAdjMatrix_inl_inl (B : Matrix I J (ZMod 2)) (i i' : I) :
    bipartiteAdjMatrix B (Sum.inl i) (Sum.inl i') = 0 := by rfl

@[simp, grind =]
theorem bipartiteAdjMatrix_inl_inr (B : Matrix I J (ZMod 2)) (i : I) (j : J) :
    bipartiteAdjMatrix B (Sum.inl i) (Sum.inr j) = B i j := by rfl

@[simp, grind =]
theorem bipartiteAdjMatrix_inr_inl (B : Matrix I J (ZMod 2)) (j : J) (i : I) :
    bipartiteAdjMatrix B (Sum.inr j) (Sum.inl i) = B i j := by rfl

@[simp, grind =]
theorem bipartiteAdjMatrix_inr_inr (B : Matrix I J (ZMod 2)) (j j' : J) :
    bipartiteAdjMatrix B (Sum.inr j) (Sum.inr j') = 0 := by rfl

@[simp]
theorem bipartiteAdjMatrix_transpose (B : Matrix I J (ZMod 2)) :
    (bipartiteAdjMatrix B)ᵀ = bipartiteAdjMatrix B := by
  ext (i | j) (i' | j') <;> rfl

/-- The block adjacency matrix `bipartiteAdjMatrix B` is symmetric. -/
theorem bipartiteAdjMatrix_isSymm (B : Matrix I J (ZMod 2)) :
    (bipartiteAdjMatrix B).IsSymm :=
  bipartiteAdjMatrix_transpose B

private lemma zmod_two_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by
  revert c
  decide

private lemma ite_eq_one_zmod_two (c : ZMod 2) :
    (if c = 1 then (1 : ZMod 2) else 0) = c := by
  revert c
  decide

/-- The block matrix `bipartiteAdjMatrix B` satisfies `Matrix.IsAdjMatrix`. -/
theorem bipartiteAdjMatrix_isAdjMatrix (B : Matrix I J (ZMod 2)) :
    (bipartiteAdjMatrix B).IsAdjMatrix where
  zero_or_one u v := zmod_two_eq_zero_or_one (bipartiteAdjMatrix B u v)
  symm := bipartiteAdjMatrix_isSymm B
  apply_diag u := by cases u <;> rfl

/-- The bipartite simple graph on `I ⊕ J` associated with a binary coupling matrix
`B : Matrix I J (ZMod 2)`, with an edge between `Sum.inl i` and `Sum.inr j` if and only if
`B i j = 1` and no edges within `I` or within `J`. -/
def bipartiteGraph (B : Matrix I J (ZMod 2)) : SimpleGraph (I ⊕ J) where
  Adj u v :=
    match u, v with
    | Sum.inl i, Sum.inr j => B i j = 1
    | Sum.inr j, Sum.inl i => B i j = 1
    | Sum.inl _, Sum.inl _ => False
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨fun u v ↦ by cases u <;> cases v <;> simp⟩
  loopless := ⟨fun u ↦ by cases u <;> simp⟩

/-- Adjacency in `bipartiteGraph B` is decidable without any decidability hypotheses on `I` or
`J`. -/
instance instDecidableRelBipartiteGraphAdj (B : Matrix I J (ZMod 2)) :
    DecidableRel (bipartiteGraph B).Adj := fun u v ↦
  match u, v with
  | Sum.inl i, Sum.inr j =>
      decidable_of_iff (B i j = 1) (by rfl)
  | Sum.inr j, Sum.inl i =>
      decidable_of_iff (B i j = 1) (by rfl)
  | Sum.inl _, Sum.inl _ => isFalse (by exact not_false)
  | Sum.inr _, Sum.inr _ => isFalse (by exact not_false)

@[simp, grind =]
theorem bipartiteGraph_adj_inl_inr (B : Matrix I J (ZMod 2)) (i : I) (j : J) :
    (bipartiteGraph B).Adj (Sum.inl i) (Sum.inr j) ↔ B i j = 1 := by
  rfl

@[simp, grind =]
theorem bipartiteGraph_adj_inr_inl (B : Matrix I J (ZMod 2)) (j : J) (i : I) :
    (bipartiteGraph B).Adj (Sum.inr j) (Sum.inl i) ↔ B i j = 1 := by
  rfl

@[simp]
theorem bipartiteGraph_not_adj_inl_inl (B : Matrix I J (ZMod 2)) (i i' : I) :
    ¬(bipartiteGraph B).Adj (Sum.inl i) (Sum.inl i') := by
  exact not_false

@[simp]
theorem bipartiteGraph_not_adj_inr_inr (B : Matrix I J (ZMod 2)) (j j' : J) :
    ¬(bipartiteGraph B).Adj (Sum.inr j) (Sum.inr j') := by
  exact not_false

/-- Characterization of adjacency in `bipartiteGraph B`. -/
theorem bipartiteGraph_adj_iff (B : Matrix I J (ZMod 2)) (u v : I ⊕ J) :
    (bipartiteGraph B).Adj u v ↔
      (∃ i j, u = Sum.inl i ∧ v = Sum.inr j ∧ B i j = 1) ∨
        (∃ i j, u = Sum.inr j ∧ v = Sum.inl i ∧ B i j = 1) := by
  cases u <;> cases v <;> simp

/-- The `ZMod 2`-valued adjacency matrix of `bipartiteGraph B` equals `bipartiteAdjMatrix B`. -/
@[simp]
theorem bipartiteGraph_adjMatrix (B : Matrix I J (ZMod 2)) :
    (bipartiteGraph B).adjMatrix (ZMod 2) = bipartiteAdjMatrix B := by
  ext (i | j) (i' | j')
  · simp
  · simpa using ite_eq_one_zmod_two (B i j')
  · simpa using ite_eq_one_zmod_two (B i' j)
  · simp

/-- Reindexing rows and columns of `B` induces an isomorphism of bipartite simple graphs. -/
def bipartiteGraphReindexIso (B : Matrix I J (ZMod 2)) (e₁ : I ≃ I') (e₂ : J ≃ J') :
    bipartiteGraph B ≃g bipartiteGraph (B.reindex e₁ e₂) where
  toEquiv := Equiv.sumCongr e₁ e₂
  map_rel_iff' {u v} := by cases u <;> cases v <;> simp

@[simp]
theorem bipartiteGraphReindexIso_apply (B : Matrix I J (ZMod 2)) (e₁ : I ≃ I') (e₂ : J ≃ J')
    (u : I ⊕ J) :
    bipartiteGraphReindexIso B e₁ e₂ u = Equiv.sumCongr e₁ e₂ u := by
  rfl

@[simp]
theorem bipartiteGraphReindexIso_symm_apply (B : Matrix I J (ZMod 2)) (e₁ : I ≃ I')
    (e₂ : J ≃ J') (u : I' ⊕ J') :
    (bipartiteGraphReindexIso B e₁ e₂).symm u = (Equiv.sumCongr e₁ e₂).symm u := by
  rfl

/-- Transposing `B` swaps the two parts of `bipartiteGraph B` via `Equiv.sumComm`. -/
def bipartiteGraphTransposeIso (B : Matrix I J (ZMod 2)) :
    bipartiteGraph B ≃g bipartiteGraph Bᵀ where
  toEquiv := Equiv.sumComm I J
  map_rel_iff' {u v} := by cases u <;> cases v <;> simp

@[simp]
theorem bipartiteGraphTransposeIso_apply (B : Matrix I J (ZMod 2)) (u : I ⊕ J) :
    bipartiteGraphTransposeIso B u = Equiv.sumComm I J u := by
  rfl

@[simp]
theorem bipartiteGraphTransposeIso_symm_apply (B : Matrix I J (ZMod 2)) (u : J ⊕ I) :
    (bipartiteGraphTransposeIso B).symm u = (Equiv.sumComm I J).symm u := by
  rfl

end BipartiteComputable

noncomputable section

section Irreducibility

variable {I J I' J' : Type*}

/-- A binary coupling matrix `B : Matrix I J (ZMod 2)` is irreducible if its associated bipartite
graph `bipartiteGraph B` on `I ⊕ J` is connected. -/
def IsIrreducibleCoupling (B : Matrix I J (ZMod 2)) : Prop :=
  (bipartiteGraph B).Connected

theorem isIrreducibleCoupling_def (B : Matrix I J (ZMod 2)) :
    IsIrreducibleCoupling B = (bipartiteGraph B).Connected := by
  rfl

@[grind =]
theorem isIrreducibleCoupling_iff (B : Matrix I J (ZMod 2)) :
    IsIrreducibleCoupling B ↔ (bipartiteGraph B).Connected := by
  rfl

/-- Reindexing rows and columns of a binary coupling matrix preserves irreducibility. -/
@[grind =]
theorem isIrreducibleCoupling_reindex_iff (B : Matrix I J (ZMod 2)) (e₁ : I ≃ I')
    (e₂ : J ≃ J') :
    IsIrreducibleCoupling (B.reindex e₁ e₂) ↔ IsIrreducibleCoupling B :=
  (bipartiteGraphReindexIso B e₁ e₂).connected_iff.symm

@[simp]
theorem isIrreducibleCoupling_submatrix_equiv_iff (B : Matrix I J (ZMod 2)) (e₁ : I ≃ I')
    (e₂ : J ≃ J') :
    IsIrreducibleCoupling (B.submatrix e₁.symm e₂.symm) ↔ IsIrreducibleCoupling B :=
  isIrreducibleCoupling_reindex_iff B e₁ e₂

@[simp]
theorem isIrreducibleCoupling_transpose_iff (B : Matrix I J (ZMod 2)) :
    IsIrreducibleCoupling Bᵀ ↔ IsIrreducibleCoupling B :=
  (bipartiteGraphTransposeIso B).connected_iff.symm

private lemma exists_right_of_reachable {B : Matrix I J (ZMod 2)} {i : I} {j₀ : J}
    (h : (bipartiteGraph B).Reachable (Sum.inl i) (Sum.inr j₀)) :
    ∃ j : J, B i j = 1 := by
  obtain ⟨u, hadj⟩ := h.nonempty_neighborSet_left (by simp)
  cases u with
  | inl _ => exact False.elim hadj
  | inr j => exact ⟨j, hadj⟩

private lemma exists_left_of_reachable {B : Matrix I J (ZMod 2)} {j : J} {i₀ : I}
    (h : (bipartiteGraph B).Reachable (Sum.inr j) (Sum.inl i₀)) :
    ∃ i : I, B i j = 1 := by
  obtain ⟨u, hadj⟩ := h.nonempty_neighborSet_left (by simp)
  cases u with
  | inl i => exact ⟨i, hadj⟩
  | inr _ => exact False.elim hadj

/-- Every toroidal coordinate `i : Fin k₁` of an irreducible coupling matrix with `1 ≤ k₂` is
flipped by at least one Klein coordinate `j : Fin k₂`. -/
theorem IsIrreducibleCoupling.exists_klein_eq_one {k₁ k₂ : ℕ}
    {B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)} (hk₂ : 1 ≤ k₂) (hB : IsIrreducibleCoupling B)
    (i : Fin k₁) : ∃ j : Fin k₂, B i j = 1 :=
  exists_right_of_reachable (hB.preconnected (Sum.inl i) (Sum.inr ⟨0, hk₂⟩))

/-- Every Klein coordinate `j : Fin k₂` of an irreducible coupling matrix with `1 ≤ k₁` flips at
least one toroidal coordinate `i : Fin k₁`. -/
theorem IsIrreducibleCoupling.exists_toroidal_eq_one {k₁ k₂ : ℕ}
    {B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)} (hk₁ : 1 ≤ k₁) (hB : IsIrreducibleCoupling B)
    (j : Fin k₂) : ∃ i : Fin k₁, B i j = 1 :=
  exists_left_of_reachable (hB.preconnected (Sum.inr j) (Sum.inl ⟨0, hk₁⟩))

/-- Non-isolation of coordinates for an irreducible `k₁ × k₂` binary coupling matrix when
`1 ≤ k₁` and `1 ≤ k₂`: every toroidal coordinate is flipped by some Klein coordinate and every
Klein coordinate flips some toroidal coordinate. -/
theorem IsIrreducibleCoupling.nonisolated {k₁ k₂ : ℕ}
    {B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (hB : IsIrreducibleCoupling B) :
    (∀ i : Fin k₁, ∃ j : Fin k₂, B i j = 1) ∧ (∀ j : Fin k₂, ∃ i : Fin k₁, B i j = 1) :=
  ⟨hB.exists_klein_eq_one hk₂, hB.exists_toroidal_eq_one hk₁⟩

/-- The all-ones `k₁ × k₂` binary coupling matrix is irreducible whenever `1 ≤ k₁` and
`1 ≤ k₂`. -/
theorem isIrreducibleCoupling_ones {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) :
    IsIrreducibleCoupling (Matrix.of fun (_ : Fin k₁) (_ : Fin k₂) ↦ (1 : ZMod 2)) := by
  let i₀ : Fin k₁ := ⟨0, hk₁⟩
  let j₀ : Fin k₂ := ⟨0, hk₂⟩
  rw [isIrreducibleCoupling_iff, SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨Sum.inl i₀, ?_⟩
  rintro (i | j)
  · have h₁ : (bipartiteGraph (Matrix.of fun (_ : Fin k₁) (_ : Fin k₂) ↦ (1 : ZMod 2))).Adj
        (Sum.inl i₀) (Sum.inr j₀) := by simp
    have h₂ : (bipartiteGraph (Matrix.of fun (_ : Fin k₁) (_ : Fin k₂) ↦ (1 : ZMod 2))).Adj
        (Sum.inr j₀) (Sum.inl i) := by simp
    exact h₁.reachable.trans h₂.reachable
  · exact SimpleGraph.Adj.reachable (by simp)

/-- For a single toroidal coordinate (`k₁ = 1`) and any `k₂ : ℕ`, a binary coupling matrix
`B : Matrix (Fin 1) (Fin k₂) (ZMod 2)` is irreducible if and only if every entry equals `1`. -/
theorem isIrreducibleCoupling_fin_one_left_iff {k₂ : ℕ}
    (B : Matrix (Fin 1) (Fin k₂) (ZMod 2)) :
    IsIrreducibleCoupling B ↔ B = Matrix.of fun _ _ ↦ 1 := by
  constructor
  · intro hB
    ext i j
    obtain ⟨i', hi'⟩ := exists_left_of_reachable (hB.preconnected (Sum.inr j) (Sum.inl i))
    simpa [Subsingleton.elim i' i] using hi'
  · rintro rfl
    rw [isIrreducibleCoupling_iff, SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨Sum.inl 0, ?_⟩
    rintro (i | j)
    · rw [Subsingleton.elim i 0]
    · exact SimpleGraph.Adj.reachable (by simp)

/-- For any `k₁ : ℕ` and a single Klein coordinate (`k₂ = 1`), a binary coupling matrix
`B : Matrix (Fin k₁) (Fin 1) (ZMod 2)` is irreducible if and only if every entry equals `1`. -/
theorem isIrreducibleCoupling_fin_one_right_iff {k₁ : ℕ}
    (B : Matrix (Fin k₁) (Fin 1) (ZMod 2)) :
    IsIrreducibleCoupling B ↔ B = Matrix.of fun _ _ ↦ 1 := by
  rw [← isIrreducibleCoupling_transpose_iff, isIrreducibleCoupling_fin_one_left_iff]
  constructor
  · intro h
    ext i j
    exact congr_fun (congr_fun h j) i
  · rintro rfl
    rfl

/-- For `k₁ = 1` and `k₂ = 1` (the standard Klein bottle), `Matrix.of fun _ _ ↦ 1` is the unique
irreducible binary coupling matrix, characterized by `B = Matrix.of fun _ _ ↦ 1`. -/
theorem isIrreducibleCoupling_fin_one_one_iff (B : Matrix (Fin 1) (Fin 1) (ZMod 2)) :
    IsIrreducibleCoupling B ↔ B = Matrix.of fun _ _ ↦ 1 :=
  isIrreducibleCoupling_fin_one_left_iff B

/-- For `k₁ = 1` and any `k₂ : ℕ`, there exists a unique irreducible binary coupling matrix
`B : Matrix (Fin 1) (Fin k₂) (ZMod 2)`. -/
theorem existsUnique_isIrreducibleCoupling_fin_one_left (k₂ : ℕ) :
    ∃! B : Matrix (Fin 1) (Fin k₂) (ZMod 2), IsIrreducibleCoupling B :=
  ⟨Matrix.of fun _ _ ↦ 1, (isIrreducibleCoupling_fin_one_left_iff _).mpr rfl,
    fun _ hB ↦ (isIrreducibleCoupling_fin_one_left_iff _).mp hB⟩

/-- For any `k₁ : ℕ` and `k₂ = 1`, there exists a unique irreducible binary coupling matrix
`B : Matrix (Fin k₁) (Fin 1) (ZMod 2)`. -/
theorem existsUnique_isIrreducibleCoupling_fin_one_right (k₁ : ℕ) :
    ∃! B : Matrix (Fin k₁) (Fin 1) (ZMod 2), IsIrreducibleCoupling B :=
  ⟨Matrix.of fun _ _ ↦ 1, (isIrreducibleCoupling_fin_one_right_iff _).mpr rfl,
    fun _ hB ↦ (isIrreducibleCoupling_fin_one_right_iff _).mp hB⟩

/-- For `k₁ = 1` and `k₂ = 1`, there exists a unique irreducible `1 × 1` binary coupling
matrix. -/
theorem existsUnique_isIrreducibleCoupling_fin_one_one :
    ∃! B : Matrix (Fin 1) (Fin 1) (ZMod 2), IsIrreducibleCoupling B :=
  existsUnique_isIrreducibleCoupling_fin_one_left 1

/-- The `0 × 0` binary matrix has an empty bipartite vertex set and is therefore not
irreducible. -/
@[simp]
theorem not_isIrreducibleCoupling_fin_zero_zero (B : Matrix (Fin 0) (Fin 0) (ZMod 2)) :
    ¬IsIrreducibleCoupling B := by
  rw [isIrreducibleCoupling_iff, SimpleGraph.connected_iff_exists_forall_reachable]
  rintro ⟨i | j, _⟩
  · exact i.elim0
  · exact j.elim0

private def isLeftComponent {I₁ I₂ J₁ J₂ : Type*} : (I₁ ⊕ I₂) ⊕ (J₁ ⊕ J₂) → Bool
  | Sum.inl (Sum.inl _) => true
  | Sum.inl (Sum.inr _) => false
  | Sum.inr (Sum.inl _) => true
  | Sum.inr (Sum.inr _) => false

private lemma isLeftComponent_eq_of_adj {I₁ I₂ J₁ J₂ : Type*}
    {B₁ : Matrix I₁ J₁ (ZMod 2)} {B₂ : Matrix I₂ J₂ (ZMod 2)}
    {u v : (I₁ ⊕ I₂) ⊕ (J₁ ⊕ J₂)}
    (hadj : (bipartiteGraph (Matrix.fromBlocks B₁ 0 0 B₂)).Adj u v) :
    isLeftComponent u = isLeftComponent v := by
  rcases u with (i₁ | i₂) | (j₁ | j₂) <;> rcases v with (i₁' | i₂') | (j₁' | j₂') <;>
    simp [isLeftComponent] at hadj ⊢

private lemma isLeftComponent_eq_of_reachable {I₁ I₂ J₁ J₂ : Type*}
    {B₁ : Matrix I₁ J₁ (ZMod 2)} {B₂ : Matrix I₂ J₂ (ZMod 2)}
    {u v : (I₁ ⊕ I₂) ⊕ (J₁ ⊕ J₂)}
    (hreach : (bipartiteGraph (Matrix.fromBlocks B₁ 0 0 B₂)).Reachable u v) :
    isLeftComponent u = isLeftComponent v := by
  obtain ⟨p⟩ := hreach
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact (isLeftComponent_eq_of_adj hadj).trans ih

/-- A block-diagonal binary coupling matrix `Matrix.fromBlocks B₁ 0 0 B₂` with two non-empty row
index types is reducible. -/
@[simp]
theorem not_isIrreducibleCoupling_fromBlocks_of_nonempty_left {I₁ I₂ J₁ J₂ : Type*}
    [Nonempty I₁] [Nonempty I₂] (B₁ : Matrix I₁ J₁ (ZMod 2)) (B₂ : Matrix I₂ J₂ (ZMod 2)) :
    ¬IsIrreducibleCoupling (Matrix.fromBlocks B₁ 0 0 B₂) := by
  obtain ⟨i₁⟩ := ‹Nonempty I₁›
  obtain ⟨i₂⟩ := ‹Nonempty I₂›
  intro hB
  have h := isLeftComponent_eq_of_reachable
    (hB.preconnected (Sum.inl (Sum.inl i₁)) (Sum.inl (Sum.inr i₂)))
  simp [isLeftComponent] at h

/-- A block-diagonal binary coupling matrix `Matrix.fromBlocks B₁ 0 0 B₂` with two non-empty
column index types is reducible. -/
@[simp]
theorem not_isIrreducibleCoupling_fromBlocks_of_nonempty_right {I₁ I₂ J₁ J₂ : Type*}
    [Nonempty J₁] [Nonempty J₂] (B₁ : Matrix I₁ J₁ (ZMod 2)) (B₂ : Matrix I₂ J₂ (ZMod 2)) :
    ¬IsIrreducibleCoupling (Matrix.fromBlocks B₁ 0 0 B₂) := by
  obtain ⟨j₁⟩ := ‹Nonempty J₁›
  obtain ⟨j₂⟩ := ‹Nonempty J₂›
  intro hB
  have h := isLeftComponent_eq_of_reachable
    (hB.preconnected (Sum.inr (Sum.inl j₁)) (Sum.inr (Sum.inr j₂)))
  simp [isLeftComponent] at h

/-- Block-diagonal reducibility: if `1 ≤ k₁`, `1 ≤ k₁'`, and `B = Matrix.fromBlocks B₁ 0 0 B₂`,
then `B` is not an irreducible coupling matrix. -/
theorem not_isIrreducibleCoupling_fromBlocks_left {k₁ k₁' k₂ k₂' : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₁' : 1 ≤ k₁')
    (B₁ : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    (B₂ : Matrix (Fin k₁') (Fin k₂') (ZMod 2))
    {B : Matrix (Fin k₁ ⊕ Fin k₁') (Fin k₂ ⊕ Fin k₂') (ZMod 2)}
    (hB : B = Matrix.fromBlocks B₁ 0 0 B₂) :
    ¬IsIrreducibleCoupling B := by
  have : Nonempty (Fin k₁) := ⟨⟨0, hk₁⟩⟩
  have : Nonempty (Fin k₁') := ⟨⟨0, hk₁'⟩⟩
  subst hB
  exact not_isIrreducibleCoupling_fromBlocks_of_nonempty_left B₁ B₂

/-- Block-diagonal reducibility on `Fin (k₁ + k₁') × Fin (k₂ + k₂')` after reindexing via
`finSumFinEquiv`. -/
theorem not_isIrreducibleCoupling_reindex_fromBlocks {k₁ k₁' k₂ k₂' : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₁' : 1 ≤ k₁')
    (B₁ : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    (B₂ : Matrix (Fin k₁') (Fin k₂') (ZMod 2)) :
    ¬IsIrreducibleCoupling
      ((Matrix.fromBlocks B₁ 0 0 B₂).reindex finSumFinEquiv finSumFinEquiv) := by
  rw [isIrreducibleCoupling_reindex_iff]
  exact not_isIrreducibleCoupling_fromBlocks_left hk₁ hk₁' B₁ B₂ rfl

end Irreducibility

/-! ### Half-cosine switching factors -/

section SwitchingFactors

/-- Positive half-cosine factor `(1 + cos (π u)) / 2` in the expansion of the generalised Klein
bottle switching functions. -/
def switchingFactorPos (u : ℝ) : ℝ :=
  (1 + Real.cos (Real.pi * u)) / 2

/-- Negative half-cosine factor `(1 - cos (π u)) / 2` in the expansion of the generalised Klein
bottle switching functions. -/
def switchingFactorNeg (u : ℝ) : ℝ :=
  (1 - Real.cos (Real.pi * u)) / 2

theorem switchingFactorPos_def (u : ℝ) :
    switchingFactorPos u = (1 + Real.cos (Real.pi * u)) / 2 := by
  rfl

theorem switchingFactorNeg_def (u : ℝ) :
    switchingFactorNeg u = (1 - Real.cos (Real.pi * u)) / 2 := by
  rfl

/-- The positive half-cosine factor `switchingFactorPos u` is non-negative for all `u : ℝ`. -/
theorem switchingFactorPos_nonneg (u : ℝ) : 0 ≤ switchingFactorPos u := by
  have h := Real.neg_one_le_cos (Real.pi * u)
  rw [switchingFactorPos_def]
  linarith

/-- The negative half-cosine factor `switchingFactorNeg u` is non-negative for all `u : ℝ`. -/
theorem switchingFactorNeg_nonneg (u : ℝ) : 0 ≤ switchingFactorNeg u := by
  have h := Real.cos_le_one (Real.pi * u)
  rw [switchingFactorNeg_def]
  linarith

/-- The positive half-cosine factor `switchingFactorPos u` is bounded above by `1`. -/
theorem switchingFactorPos_le_one (u : ℝ) : switchingFactorPos u ≤ 1 := by
  have h := Real.cos_le_one (Real.pi * u)
  rw [switchingFactorPos_def]
  linarith

/-- The negative half-cosine factor `switchingFactorNeg u` is bounded above by `1`. -/
theorem switchingFactorNeg_le_one (u : ℝ) : switchingFactorNeg u ≤ 1 := by
  have h := Real.neg_one_le_cos (Real.pi * u)
  rw [switchingFactorNeg_def]
  linarith

@[simp, grind =]
theorem switchingFactorPos_zero : switchingFactorPos 0 = 1 := by
  simp [switchingFactorPos_def]

@[simp, grind =]
theorem switchingFactorNeg_zero : switchingFactorNeg 0 = 0 := by
  simp [switchingFactorNeg_def]

@[simp, grind =]
theorem switchingFactorPos_one : switchingFactorPos 1 = 0 := by
  simp [switchingFactorPos_def]

@[simp, grind =]
theorem switchingFactorNeg_one : switchingFactorNeg 1 = 1 := by
  simp [switchingFactorNeg_def]

@[simp, grind =]
theorem switchingFactorPos_add_switchingFactorNeg (u : ℝ) :
    switchingFactorPos u + switchingFactorNeg u = 1 := by
  rw [switchingFactorPos_def, switchingFactorNeg_def]
  ring

@[simp, grind =]
theorem switchingFactorNeg_add_switchingFactorPos (u : ℝ) :
    switchingFactorNeg u + switchingFactorPos u = 1 := by
  rw [add_comm, switchingFactorPos_add_switchingFactorNeg]

@[simp, grind =]
theorem switchingFactorPos_sub_switchingFactorNeg (u : ℝ) :
    switchingFactorPos u - switchingFactorNeg u = Real.cos (Real.pi * u) := by
  rw [switchingFactorPos_def, switchingFactorNeg_def]
  ring

@[simp, grind =]
theorem neg_switchingFactorNeg_add_switchingFactorPos (u : ℝ) :
    -switchingFactorNeg u + switchingFactorPos u = Real.cos (Real.pi * u) := by
  rw [neg_add_eq_sub, switchingFactorPos_sub_switchingFactorNeg]

/-- Incrementing `u` by `1` sends `switchingFactorPos` to `switchingFactorNeg`. -/
@[simp, grind =]
theorem switchingFactorPos_add_one (u : ℝ) :
    switchingFactorPos (u + 1) = switchingFactorNeg u := by
  rw [switchingFactorPos_def, switchingFactorNeg_def,
    show Real.pi * (u + 1) = Real.pi * u + Real.pi by ring, Real.cos_add_pi]
  ring

/-- Incrementing `u` by `1` sends `switchingFactorNeg` to `switchingFactorPos`. -/
@[simp, grind =]
theorem switchingFactorNeg_add_one (u : ℝ) :
    switchingFactorNeg (u + 1) = switchingFactorPos u := by
  rw [switchingFactorNeg_def, switchingFactorPos_def,
    show Real.pi * (u + 1) = Real.pi * u + Real.pi by ring, Real.cos_add_pi]
  ring

/-- The half-cosine factor `switchingFactorPos` is `2`-periodic. -/
@[simp, grind =]
theorem switchingFactorPos_add_two (u : ℝ) :
    switchingFactorPos (u + 2) = switchingFactorPos u := by
  rw [show u + 2 = (u + 1) + 1 by ring, switchingFactorPos_add_one, switchingFactorNeg_add_one]

/-- The half-cosine factor `switchingFactorNeg` is `2`-periodic. -/
@[simp, grind =]
theorem switchingFactorNeg_add_two (u : ℝ) :
    switchingFactorNeg (u + 2) = switchingFactorNeg u := by
  rw [show u + 2 = (u + 1) + 1 by ring, switchingFactorNeg_add_one, switchingFactorPos_add_one]

/-- Periodicity of `switchingFactorPos` with period `2`. -/
theorem periodic_switchingFactorPos : Function.Periodic switchingFactorPos 2 :=
  switchingFactorPos_add_two

/-- Periodicity of `switchingFactorNeg` with period `2`. -/
theorem periodic_switchingFactorNeg : Function.Periodic switchingFactorNeg 2 :=
  switchingFactorNeg_add_two

/-- Smoothness and real-analyticity (`ContDiff ℝ n` for all `n : ℕ∞ω`) of `switchingFactorPos`. -/
@[fun_prop]
theorem contDiff_switchingFactorPos {n : ℕ∞ω} : ContDiff ℝ n switchingFactorPos := by
  unfold switchingFactorPos
  fun_prop

/-- Smoothness and real-analyticity (`ContDiff ℝ n` for all `n : ℕ∞ω`) of `switchingFactorNeg`. -/
@[fun_prop]
theorem contDiff_switchingFactorNeg {n : ℕ∞ω} : ContDiff ℝ n switchingFactorNeg := by
  unfold switchingFactorNeg
  fun_prop

end SwitchingFactors

/-! ### Smooth switching functions on Euclidean Klein-coordinate space -/

section SwitchingFunctions

variable {k₁ k₂ : ℕ}

/-- The finite set of active Klein coordinate indices `k : Fin k₂` with `B i k = 1` that reflect
the `i`-th toroidal coordinate. -/
def activeKleinCoords (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) (i : Fin k₁) : Finset (Fin k₂) :=
  Finset.univ.filter fun k ↦ B i k = 1

theorem activeKleinCoords_def (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) (i : Fin k₁) :
    activeKleinCoords B i = Finset.univ.filter fun k ↦ B i k = 1 := by
  rfl

@[simp, grind =]
theorem mem_activeKleinCoords {B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)} {i : Fin k₁}
    {k : Fin k₂} : k ∈ activeKleinCoords B i ↔ B i k = 1 := by
  simp [activeKleinCoords]

/-- The alternating difference switching function `S_i(y)` on `EuclideanSpace ℝ (Fin k₂)`,
defined as `∏ k, (-switchingFactorNeg (y k) + switchingFactorPos (y k)) ^ (B i k).val`. -/
def switchingDiff (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) (i : Fin k₁)
    (y : EuclideanSpace ℝ (Fin k₂)) : ℝ :=
  ∏ k : Fin k₂, (-switchingFactorNeg (y k) + switchingFactorPos (y k)) ^ (B i k).val

theorem switchingDiff_def (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) (i : Fin k₁)
    (y : EuclideanSpace ℝ (Fin k₂)) :
    switchingDiff B i y =
      ∏ k : Fin k₂, (-switchingFactorNeg (y k) + switchingFactorPos (y k)) ^ (B i k).val := by
  rfl

/-- Product-of-cosines formula `S_i(y) = ∏ k, (cos (π y_k)) ^ (B i k).val`. -/
theorem switchingDiff_eq_prod_cos (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) (i : Fin k₁)
    (y : EuclideanSpace ℝ (Fin k₂)) :
    switchingDiff B i y = ∏ k : Fin k₂, Real.cos (Real.pi * y k) ^ (B i k).val := by
  simp [switchingDiff_def]

private lemma zmod_two_val_eq_zero_of_ne_one {c : ZMod 2} (hc : c ≠ 1) : c.val = 0 := by
  rcases zmod_two_eq_zero_or_one c with rfl | rfl
  · rfl
  · exact absurd rfl hc

/-- Product formula for `switchingDiff B i y` restricted to `activeKleinCoords B i`. -/
theorem switchingDiff_eq_prod_activeKleinCoords (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    (i : Fin k₁) (y : EuclideanSpace ℝ (Fin k₂)) :
    switchingDiff B i y =
      ∏ k ∈ activeKleinCoords B i, (-switchingFactorNeg (y k) + switchingFactorPos (y k)) := by
  rw [switchingDiff_def, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k ↦ B i k = 1),
    ← activeKleinCoords_def]
  have hact :
      ∏ k ∈ activeKleinCoords B i,
          (-switchingFactorNeg (y k) + switchingFactorPos (y k)) ^ (B i k).val =
        ∏ k ∈ activeKleinCoords B i, (-switchingFactorNeg (y k) + switchingFactorPos (y k)) := by
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    rw [mem_activeKleinCoords] at hk
    rw [hk, show (1 : ZMod 2).val = 1 from rfl, pow_one]
  have hinact :
      ∏ k ∈ Finset.univ.filter (fun k ↦ ¬B i k = 1),
          (-switchingFactorNeg (y k) + switchingFactorPos (y k)) ^ (B i k).val = 1 := by
    refine Finset.prod_eq_one fun k hk ↦ ?_
    rw [Finset.mem_filter] at hk
    rw [zmod_two_val_eq_zero_of_ne_one hk.2, pow_zero]
  rw [hact, hinact, mul_one]

/-- The even-parity smooth switching function `T_{i,1}(y)` summing products of half-cosine factors
over even-cardinality subsets of `activeKleinCoords B i`. -/
def switchingEven (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) (i : Fin k₁)
    (y : EuclideanSpace ℝ (Fin k₂)) : ℝ :=
  ∑ E ∈ (activeKleinCoords B i).powerset with Even E.card,
    (∏ k ∈ E, switchingFactorNeg (y k)) *
      (∏ k ∈ activeKleinCoords B i \ E, switchingFactorPos (y k))

theorem switchingEven_def (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) (i : Fin k₁)
    (y : EuclideanSpace ℝ (Fin k₂)) :
    switchingEven B i y =
      ∑ E ∈ (activeKleinCoords B i).powerset with Even E.card,
        (∏ k ∈ E, switchingFactorNeg (y k)) *
          (∏ k ∈ activeKleinCoords B i \ E, switchingFactorPos (y k)) := by
  rfl

/-- The odd-parity smooth switching function `T_{i,2}(y)` summing products of half-cosine factors
over odd-cardinality subsets of `activeKleinCoords B i`. -/
def switchingOdd (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) (i : Fin k₁)
    (y : EuclideanSpace ℝ (Fin k₂)) : ℝ :=
  ∑ E ∈ (activeKleinCoords B i).powerset with Odd E.card,
    (∏ k ∈ E, switchingFactorNeg (y k)) *
      (∏ k ∈ activeKleinCoords B i \ E, switchingFactorPos (y k))

theorem switchingOdd_def (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) (i : Fin k₁)
    (y : EuclideanSpace ℝ (Fin k₂)) :
    switchingOdd B i y =
      ∑ E ∈ (activeKleinCoords B i).powerset with Odd E.card,
        (∏ k ∈ E, switchingFactorNeg (y k)) *
          (∏ k ∈ activeKleinCoords B i \ E, switchingFactorPos (y k)) := by
  rfl

private lemma switchingSubsetTerm_nonneg (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) (i : Fin k₁)
    (y : EuclideanSpace ℝ (Fin k₂)) (E : Finset (Fin k₂)) :
    0 ≤ (∏ k ∈ E, switchingFactorNeg (y k)) *
      (∏ k ∈ activeKleinCoords B i \ E, switchingFactorPos (y k)) :=
  mul_nonneg (Finset.prod_nonneg fun k _ ↦ switchingFactorNeg_nonneg (y k))
    (Finset.prod_nonneg fun k _ ↦ switchingFactorPos_nonneg (y k))

/-- Non-negativity of the even-parity switching function `switchingEven B i y`. -/
theorem switchingEven_nonneg (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) (i : Fin k₁)
    (y : EuclideanSpace ℝ (Fin k₂)) :
    0 ≤ switchingEven B i y :=
  Finset.sum_nonneg fun E _ ↦ switchingSubsetTerm_nonneg B i y E

/-- Non-negativity of the odd-parity switching function `switchingOdd B i y`. -/
theorem switchingOdd_nonneg (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) (i : Fin k₁)
    (y : EuclideanSpace ℝ (Fin k₂)) :
    0 ≤ switchingOdd B i y :=
  Finset.sum_nonneg fun E _ ↦ switchingSubsetTerm_nonneg B i y E

/-- Partition-of-unity identity `T_{i,1}(y) + T_{i,2}(y) = 1`. -/
@[simp, grind =]
theorem switchingEven_add_switchingOdd (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) (i : Fin k₁)
    (y : EuclideanSpace ℝ (Fin k₂)) :
    switchingEven B i y + switchingOdd B i y = 1 := by
  classical
  have hodd :
      (activeKleinCoords B i).powerset.filter (fun E ↦ Odd E.card) =
        (activeKleinCoords B i).powerset.filter (fun E ↦ ¬Even E.card) := by
    ext E
    simp [Nat.not_even_iff_odd]
  rw [switchingEven_def, switchingOdd_def, hodd, Finset.sum_filter_add_sum_filter_not,
    ← Finset.prod_add]
  exact Finset.prod_eq_one fun k _ ↦ switchingFactorNeg_add_switchingFactorPos (y k)

@[simp, grind =]
theorem switchingOdd_add_switchingEven (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) (i : Fin k₁)
    (y : EuclideanSpace ℝ (Fin k₂)) :
    switchingOdd B i y + switchingEven B i y = 1 := by
  rw [add_comm, switchingEven_add_switchingOdd]

/-- Upper bound `switchingEven B i y ≤ 1`. -/
theorem switchingEven_le_one (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) (i : Fin k₁)
    (y : EuclideanSpace ℝ (Fin k₂)) :
    switchingEven B i y ≤ 1 := by
  linarith [switchingOdd_nonneg B i y, switchingEven_add_switchingOdd B i y]

/-- Upper bound `switchingOdd B i y ≤ 1`. -/
theorem switchingOdd_le_one (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) (i : Fin k₁)
    (y : EuclideanSpace ℝ (Fin k₂)) :
    switchingOdd B i y ≤ 1 := by
  linarith [switchingEven_nonneg B i y, switchingEven_add_switchingOdd B i y]

/-- Difference identity `T_{i,1}(y) - T_{i,2}(y) = S_i(y)`. -/
@[simp, grind =]
theorem switchingEven_sub_switchingOdd (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) (i : Fin k₁)
    (y : EuclideanSpace ℝ (Fin k₂)) :
    switchingEven B i y - switchingOdd B i y = switchingDiff B i y := by
  classical
  rw [switchingDiff_eq_prod_activeKleinCoords, Finset.prod_add,
    ← Finset.sum_filter_add_sum_filter_not (activeKleinCoords B i).powerset (fun E ↦ Even E.card)]
  have heven :
      ∑ E ∈ (activeKleinCoords B i).powerset with Even E.card,
          (∏ k ∈ E, -switchingFactorNeg (y k)) *
            (∏ k ∈ activeKleinCoords B i \ E, switchingFactorPos (y k)) =
        switchingEven B i y := by
    rw [switchingEven_def]
    refine Finset.sum_congr rfl fun E hE ↦ ?_
    rw [Finset.mem_filter] at hE
    rw [Finset.prod_neg, hE.2.neg_one_pow, one_mul]
  have hodd :
      ∑ E ∈ (activeKleinCoords B i).powerset with ¬Even E.card,
          (∏ k ∈ E, -switchingFactorNeg (y k)) *
            (∏ k ∈ activeKleinCoords B i \ E, switchingFactorPos (y k)) =
        -switchingOdd B i y := by
    have hfilt :
        (activeKleinCoords B i).powerset.filter (fun E ↦ ¬Even E.card) =
          (activeKleinCoords B i).powerset.filter (fun E ↦ Odd E.card) := by
      ext E
      simp [Nat.not_even_iff_odd]
    rw [hfilt, switchingOdd_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun E hE ↦ ?_
    rw [Finset.mem_filter] at hE
    rw [Finset.prod_neg, hE.2.neg_one_pow]
    ring
  rw [heven, hodd, sub_eq_add_neg]

/-- Closed-form identity `T_{i,1}(y) = (1 + S_i(y)) / 2`. -/
theorem switchingEven_eq_half (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) (i : Fin k₁)
    (y : EuclideanSpace ℝ (Fin k₂)) :
    switchingEven B i y = (1 + switchingDiff B i y) / 2 := by
  linarith [switchingEven_add_switchingOdd B i y, switchingEven_sub_switchingOdd B i y]

/-- Closed-form identity `T_{i,2}(y) = (1 - S_i(y)) / 2`. -/
theorem switchingOdd_eq_half (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) (i : Fin k₁)
    (y : EuclideanSpace ℝ (Fin k₂)) :
    switchingOdd B i y = (1 - switchingDiff B i y) / 2 := by
  linarith [switchingEven_add_switchingOdd B i y, switchingEven_sub_switchingOdd B i y]

/-- Magnitude bound `|S_i(y)| ≤ 1`. -/
theorem abs_switchingDiff_le_one (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) (i : Fin k₁)
    (y : EuclideanSpace ℝ (Fin k₂)) :
    |switchingDiff B i y| ≤ 1 := by
  rw [abs_le]
  constructor
  · linarith [switchingEven_nonneg B i y, switchingEven_eq_half B i y]
  · linarith [switchingOdd_nonneg B i y, switchingOdd_eq_half B i y]

/-- Smoothness (`ContDiff ℝ n` for all `n : ℕ∞ω`, including `∞` and `ω`) of `switchingDiff B i`. -/
@[fun_prop]
theorem contDiff_switchingDiff {n : ℕ∞ω} (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) (i : Fin k₁) :
    ContDiff ℝ n (switchingDiff B i) := by
  have hfun : switchingDiff B i = fun y : EuclideanSpace ℝ (Fin k₂) ↦
      ∏ k : Fin k₂, Real.cos (Real.pi * y k) ^ (B i k).val := by
    ext y
    exact switchingDiff_eq_prod_cos B i y
  rw [hfun]
  refine contDiff_prod fun k _ ↦ ?_
  have hcoord : ContDiff ℝ n (fun y : EuclideanSpace ℝ (Fin k₂) ↦ Real.pi * y k) := by fun_prop
  exact hcoord.cos.pow (B i k).val

/-- Real-analyticity (`ContDiff ℝ ω`) of `switchingDiff B i`. -/
theorem contDiff_omega_switchingDiff (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) (i : Fin k₁) :
    ContDiff ℝ ω (switchingDiff B i) :=
  contDiff_switchingDiff B i

/-- Smoothness (`ContDiff ℝ n` for all `n : ℕ∞ω`, including `∞` and `ω`) of `switchingEven B i`. -/
@[fun_prop]
theorem contDiff_switchingEven {n : ℕ∞ω} (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) (i : Fin k₁) :
    ContDiff ℝ n (switchingEven B i) := by
  have hfun : switchingEven B i = fun y ↦ (1 + switchingDiff B i y) / 2 := by
    ext y
    exact switchingEven_eq_half B i y
  rw [hfun]
  fun_prop

/-- Real-analyticity (`ContDiff ℝ ω`) of `switchingEven B i`. -/
theorem contDiff_omega_switchingEven (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) (i : Fin k₁) :
    ContDiff ℝ ω (switchingEven B i) :=
  contDiff_switchingEven B i

/-- Smoothness (`ContDiff ℝ n` for all `n : ℕ∞ω`, including `∞` and `ω`) of `switchingOdd B i`. -/
@[fun_prop]
theorem contDiff_switchingOdd {n : ℕ∞ω} (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) (i : Fin k₁) :
    ContDiff ℝ n (switchingOdd B i) := by
  have hfun : switchingOdd B i = fun y ↦ (1 - switchingDiff B i y) / 2 := by
    ext y
    exact switchingOdd_eq_half B i y
  rw [hfun]
  fun_prop

/-- Real-analyticity (`ContDiff ℝ ω`) of `switchingOdd B i`. -/
theorem contDiff_omega_switchingOdd (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) (i : Fin k₁) :
    ContDiff ℝ ω (switchingOdd B i) :=
  contDiff_switchingOdd B i

/-- Value of `switchingDiff B i` at the origin: `S_i(0) = 1`. -/
@[simp, grind =]
theorem switchingDiff_zero (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) (i : Fin k₁) :
    switchingDiff B i 0 = 1 := by
  simp [switchingDiff_eq_prod_cos]

/-- Value of `switchingEven B i` at the origin: `T_{i,1}(0) = 1`. -/
@[simp, grind =]
theorem switchingEven_zero (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) (i : Fin k₁) :
    switchingEven B i 0 = 1 := by
  rw [switchingEven_eq_half, switchingDiff_zero]
  norm_num

/-- Value of `switchingOdd B i` at the origin: `T_{i,2}(0) = 0`. -/
@[simp, grind =]
theorem switchingOdd_zero (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) (i : Fin k₁) :
    switchingOdd B i 0 = 0 := by
  rw [switchingOdd_eq_half, switchingDiff_zero]
  norm_num

/-! ### Integer lattice shifts and abstract switching pairs -/

private lemma intCast_intMulVec (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) (b : Fin k₂ → ℤ)
    (i : Fin k₁) :
    (((B.map fun c ↦ (c.val : ℤ)).mulVec b i : ℤ) : ZMod 2) =
      B.mulVec (fun k ↦ (b k : ZMod 2)) i := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Int.cast_sum, Int.cast_mul,
    Int.cast_natCast, ZMod.natCast_zmod_val]

private lemma even_iff_intCast_zmod_two_eq_zero (z : ℤ) :
    Even z ↔ (z : ZMod 2) = 0 := by
  rcases Int.even_or_odd z with hz | hz
  · refine ⟨fun _ ↦ ?_, fun _ ↦ hz⟩
    obtain ⟨m, rfl⟩ := hz
    rw [← two_mul, Int.cast_mul, show ((2 : ℤ) : ZMod 2) = 0 by decide, zero_mul]
  · refine ⟨fun he ↦ absurd he (Int.not_even_iff_odd.mpr hz), fun h0 ↦ ?_⟩
    obtain ⟨m, rfl⟩ := hz
    rw [Int.cast_add, Int.cast_mul, Int.cast_one, show ((2 : ℤ) : ZMod 2) = 0 by decide,
      zero_mul, zero_add] at h0
    exact absurd h0 one_ne_zero

private lemma even_intMulVec_iff_mulVec_eq_zero (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    (b : Fin k₂ → ℤ) (i : Fin k₁) :
    Even ((B.map fun c ↦ (c.val : ℤ)).mulVec b i) ↔
      B.mulVec (fun k ↦ (b k : ZMod 2)) i = 0 := by
  rw [even_iff_intCast_zmod_two_eq_zero, intCast_intMulVec]

private lemma odd_intMulVec_iff_mulVec_eq_one (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    (b : Fin k₂ → ℤ) (i : Fin k₁) :
    Odd ((B.map fun c ↦ (c.val : ℤ)).mulVec b i) ↔
      B.mulVec (fun k ↦ (b k : ZMod 2)) i = 1 := by
  rw [← Int.not_even_iff_odd, even_intMulVec_iff_mulVec_eq_zero]
  rcases zmod_two_eq_zero_or_one (B.mulVec (fun k ↦ (b k : ZMod 2)) i) with h | h <;> simp [h]

private lemma neg_one_zpow_eq_zmod_val (z : ℤ) :
    (-1 : ℝ) ^ z = (-1 : ℝ) ^ (z : ZMod 2).val := by
  rcases Int.even_or_odd z with hz | hz
  · have hz0 : (z : ZMod 2) = 0 := (even_iff_intCast_zmod_two_eq_zero z).mp hz
    rw [hz.neg_one_zpow, hz0, show (0 : ZMod 2).val = 0 from rfl, pow_zero]
  · have hnot0 : (z : ZMod 2) ≠ 0 := by
      rw [Ne, ← even_iff_intCast_zmod_two_eq_zero, Int.not_even_iff_odd]
      exact hz
    rcases zmod_two_eq_zero_or_one (z : ZMod 2) with h0 | h1
    · exact absurd h0 hnot0
    · rw [hz.neg_one_zpow, h1, show (1 : ZMod 2).val = 1 from rfl, pow_one]

private lemma neg_one_zpow_sum {ι : Type*} (s : Finset ι) (g : ι → ℤ) :
    (∏ x ∈ s, (-1 : ℝ) ^ g x) = (-1 : ℝ) ^ (∑ x ∈ s, g x) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [Finset.prod_cons, Finset.sum_cons, ih, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]

/-- Integer-shift transformation of `switchingDiff`:
`S_i(y + b) = (-1) ^ ((B.b)_i) * S_i(y)` for every `b : Fin k₂ → ℤ`. -/
theorem switchingDiff_add_int (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) (i : Fin k₁)
    (y : EuclideanSpace ℝ (Fin k₂)) (b : Fin k₂ → ℤ) :
    switchingDiff B i (y + WithLp.toLp 2 fun k ↦ (b k : ℝ)) =
      (-1 : ℝ) ^ ((B.map fun c ↦ (c.val : ℤ)).mulVec b i) * switchingDiff B i y := by
  rw [switchingDiff_eq_prod_cos, switchingDiff_eq_prod_cos]
  have hterm : ∀ k : Fin k₂,
      Real.cos (Real.pi * (y + WithLp.toLp 2 fun j ↦ (b j : ℝ)) k) ^ (B i k).val =
        (-1 : ℝ) ^ (((B i k).val : ℤ) * b k) * Real.cos (Real.pi * y k) ^ (B i k).val := by
    intro k
    have harg : Real.pi * (y + WithLp.toLp 2 fun j ↦ (b j : ℝ)) k =
        Real.pi * y k + (b k : ℝ) * Real.pi := by
      simp [PiLp.add_apply]
      ring
    rw [harg, Real.cos_add_int_mul_pi, mul_pow, ← zpow_natCast ((-1 : ℝ) ^ b k),
      ← zpow_mul, mul_comm (b k)]
  simp_rw [hterm, Finset.prod_mul_distrib]
  congr 1
  rw [neg_one_zpow_sum]
  rfl

/-- `ZMod 2` form of the integer-shift transformation of `switchingDiff`:
`S_i(y + b) = (-1) ^ (B.mulVec b i).val * S_i(y)`. -/
theorem switchingDiff_add_int_zmod (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) (i : Fin k₁)
    (y : EuclideanSpace ℝ (Fin k₂)) (b : Fin k₂ → ℤ) :
    switchingDiff B i (y + WithLp.toLp 2 fun k ↦ (b k : ℝ)) =
      (-1 : ℝ) ^ (B.mulVec (fun k ↦ (b k : ZMod 2)) i).val * switchingDiff B i y := by
  rw [switchingDiff_add_int, neg_one_zpow_eq_zmod_val, intCast_intMulVec]

/-- Single-coordinate unit shift of `switchingDiff B i`:
`S_i(y + e_k) = (-1) ^ (B i k).val * S_i(y)`. -/
theorem switchingDiff_add_single (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) (i : Fin k₁)
    (k : Fin k₂) (y : EuclideanSpace ℝ (Fin k₂)) :
    switchingDiff B i (y + EuclideanSpace.single k 1) =
      (-1 : ℝ) ^ (B i k).val * switchingDiff B i y := by
  let b : Fin k₂ → ℤ := Pi.single k 1
  have hb : WithLp.toLp 2 (fun j ↦ (b j : ℝ)) = EuclideanSpace.single k 1 := by
    ext j
    simp [b, PiLp.single_apply, Pi.single_apply]
  have hmul : B.mulVec (fun j ↦ (b j : ZMod 2)) i = B i k := by
    have hcast : (fun j ↦ (b j : ZMod 2)) = Pi.single k 1 := by
      ext j
      simp [b, Pi.single_apply]
    rw [hcast, Matrix.mulVec_single_one]
    rfl
  rw [← hb, switchingDiff_add_int_zmod, hmul]

/-- Incrementing `y_k` by `1` sends `switchingEven B i` to `switchingOdd B i` when `B i k = 1`. -/
theorem switchingEven_add_single_of_eq_one (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) (i : Fin k₁)
    (k : Fin k₂) (y : EuclideanSpace ℝ (Fin k₂)) (hB : B i k = 1) :
    switchingEven B i (y + EuclideanSpace.single k 1) = switchingOdd B i y := by
  rw [switchingEven_eq_half, switchingOdd_eq_half, switchingDiff_add_single, hB,
    show (1 : ZMod 2).val = 1 from rfl, pow_one]
  ring

/-- Incrementing `y_k` by `1` sends `switchingOdd B i` to `switchingEven B i` when `B i k = 1`. -/
theorem switchingOdd_add_single_of_eq_one (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) (i : Fin k₁)
    (k : Fin k₂) (y : EuclideanSpace ℝ (Fin k₂)) (hB : B i k = 1) :
    switchingOdd B i (y + EuclideanSpace.single k 1) = switchingEven B i y := by
  rw [switchingOdd_eq_half, switchingEven_eq_half, switchingDiff_add_single, hB,
    show (1 : ZMod 2).val = 1 from rfl, pow_one]
  ring

/-- Incrementing `y_k` by `1` leaves `switchingEven B i` unchanged when `B i k = 0`. -/
theorem switchingEven_add_single_of_eq_zero (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) (i : Fin k₁)
    (k : Fin k₂) (y : EuclideanSpace ℝ (Fin k₂)) (hB : B i k = 0) :
    switchingEven B i (y + EuclideanSpace.single k 1) = switchingEven B i y := by
  rw [switchingEven_eq_half, switchingEven_eq_half, switchingDiff_add_single, hB,
    show (0 : ZMod 2).val = 0 from rfl, pow_zero, one_mul]

/-- Incrementing `y_k` by `1` leaves `switchingOdd B i` unchanged when `B i k = 0`. -/
theorem switchingOdd_add_single_of_eq_zero (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) (i : Fin k₁)
    (k : Fin k₂) (y : EuclideanSpace ℝ (Fin k₂)) (hB : B i k = 0) :
    switchingOdd B i (y + EuclideanSpace.single k 1) = switchingOdd B i y := by
  rw [switchingOdd_eq_half, switchingOdd_eq_half, switchingDiff_add_single, hB,
    show (0 : ZMod 2).val = 0 from rfl, pow_zero, one_mul]

/-- Abstract specification of a smooth switching pair `(T₁, T₂)` on `EuclideanSpace ℝ (Fin k₂)`
associated with a binary coupling matrix `B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)`. -/
@[mk_iff]
structure IsSwitchingPair (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    (T₁ T₂ : Fin k₁ → EuclideanSpace ℝ (Fin k₂) → ℝ) : Prop where
  /-- Each `T₁ i` is smooth (`C^∞`) on `EuclideanSpace ℝ (Fin k₂)`. -/
  contDiff_fst : ∀ i, ContDiff ℝ ∞ (T₁ i)
  /-- Each `T₂ i` is smooth (`C^∞`) on `EuclideanSpace ℝ (Fin k₂)`. -/
  contDiff_snd : ∀ i, ContDiff ℝ ∞ (T₂ i)
  /-- Each `T₁ i` is pointwise non-negative. -/
  nonneg_fst : ∀ i y, 0 ≤ T₁ i y
  /-- Each `T₂ i` is pointwise non-negative. -/
  nonneg_snd : ∀ i y, 0 ≤ T₂ i y
  /-- Normalization `T₁ i 0 = 1` at the origin. -/
  zero_fst : ∀ i, T₁ i 0 = 1
  /-- Normalization `T₂ i 0 = 0` at the origin. -/
  zero_snd : ∀ i, T₂ i 0 = 0
  /-- Incrementing an active Klein coordinate (`B i k = 1`) by `1` exchanges `T₁ i` and `T₂ i`. -/
  add_single_of_eq_one : ∀ i k y, B i k = 1 →
    T₁ i (y + EuclideanSpace.single k 1) = T₂ i y ∧
      T₂ i (y + EuclideanSpace.single k 1) = T₁ i y
  /-- Incrementing an inactive Klein coordinate (`B i k = 0`) by `1` leaves `T₁ i` and `T₂ i`
  unchanged. -/
  add_single_of_eq_zero : ∀ i k y, B i k = 0 →
    T₁ i (y + EuclideanSpace.single k 1) = T₁ i y ∧
      T₂ i (y + EuclideanSpace.single k 1) = T₂ i y

private def swapPairByBit (c : ZMod 2) (p : ℝ × ℝ) : ℝ × ℝ :=
  if c = 0 then p else p.swap

private lemma swapPairByBit_zero (p : ℝ × ℝ) : swapPairByBit 0 p = p :=
  rfl

private lemma swapPairByBit_one (p : ℝ × ℝ) : swapPairByBit 1 p = p.swap :=
  rfl

private lemma swapPairByBit_add (c₁ c₂ : ZMod 2) (p : ℝ × ℝ) :
    swapPairByBit (c₁ + c₂) p = swapPairByBit c₁ (swapPairByBit c₂ p) := by
  rcases zmod_two_eq_zero_or_one c₁ with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one c₂ with rfl | rfl <;>
    cases p <;> rfl

private lemma zmod_two_neg_eq_self (c : ZMod 2) : -c = c := by
  revert c
  decide

private lemma zmod_two_add_self (c : ZMod 2) : c + c = 0 := by
  revert c
  decide

private lemma IsSwitchingPair.add_single_pair {B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)}
    {T₁ T₂ : Fin k₁ → EuclideanSpace ℝ (Fin k₂) → ℝ} (h : IsSwitchingPair B T₁ T₂)
    (i : Fin k₁) (k : Fin k₂) (y : EuclideanSpace ℝ (Fin k₂)) :
    (T₁ i (y + EuclideanSpace.single k 1), T₂ i (y + EuclideanSpace.single k 1)) =
      swapPairByBit (B i k) (T₁ i y, T₂ i y) := by
  rcases zmod_two_eq_zero_or_one (B i k) with h0 | h1
  · obtain ⟨h₁, h₂⟩ := h.add_single_of_eq_zero i k y h0
    simp [h0, swapPairByBit, h₁, h₂]
  · obtain ⟨h₁, h₂⟩ := h.add_single_of_eq_one i k y h1
    simp [h1, swapPairByBit, h₁, h₂]

private lemma IsSwitchingPair.sub_single_pair {B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)}
    {T₁ T₂ : Fin k₁ → EuclideanSpace ℝ (Fin k₂) → ℝ} (h : IsSwitchingPair B T₁ T₂)
    (i : Fin k₁) (k : Fin k₂) (y : EuclideanSpace ℝ (Fin k₂)) :
    (T₁ i (y - EuclideanSpace.single k 1), T₂ i (y - EuclideanSpace.single k 1)) =
      swapPairByBit (-B i k) (T₁ i y, T₂ i y) := by
  rw [zmod_two_neg_eq_self]
  have hstep := h.add_single_pair i k (y - EuclideanSpace.single k 1)
  rw [sub_add_cancel] at hstep
  have hinv := congr_arg (swapPairByBit (B i k)) hstep
  rw [← swapPairByBit_add, zmod_two_add_self, swapPairByBit_zero] at hinv
  exact hinv.symm

private lemma IsSwitchingPair.add_single_int_pair {B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)}
    {T₁ T₂ : Fin k₁ → EuclideanSpace ℝ (Fin k₂) → ℝ} (h : IsSwitchingPair B T₁ T₂)
    (i : Fin k₁) (k : Fin k₂) (m : ℤ) (y : EuclideanSpace ℝ (Fin k₂)) :
    (T₁ i (y + EuclideanSpace.single k (m : ℝ)), T₂ i (y + EuclideanSpace.single k (m : ℝ))) =
      swapPairByBit (B i k * (m : ZMod 2)) (T₁ i y, T₂ i y) := by
  induction m using Int.induction_on generalizing y with
  | zero =>
    have h0 : EuclideanSpace.single k (0 : ℝ) = 0 := by
      ext j
      simp [PiLp.single_apply]
    rw [Int.cast_zero, h0, add_zero]
    simp [swapPairByBit]
  | succ n ih =>
    have hsplit : y + EuclideanSpace.single k (((n : ℤ) + 1 : ℤ) : ℝ) =
        (y + EuclideanSpace.single k ((n : ℤ) : ℝ)) + EuclideanSpace.single k 1 := by
      ext j
      simp [PiLp.single_apply]
      split_ifs <;> ring
    rw [hsplit, h.add_single_pair, ih, ← swapPairByBit_add]
    congr 1
    push_cast
    ring
  | pred n ih =>
    have hsplit : y + EuclideanSpace.single k ((-(n : ℤ) - 1 : ℤ) : ℝ) =
        (y + EuclideanSpace.single k ((-(n : ℤ) : ℤ) : ℝ)) - EuclideanSpace.single k 1 := by
      ext j
      simp [PiLp.single_apply]
      split_ifs <;> ring
    rw [hsplit, h.sub_single_pair, ih, ← swapPairByBit_add]
    congr 1
    push_cast
    ring

private lemma IsSwitchingPair.add_int_pair {B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)}
    {T₁ T₂ : Fin k₁ → EuclideanSpace ℝ (Fin k₂) → ℝ} (h : IsSwitchingPair B T₁ T₂)
    (i : Fin k₁) (y : EuclideanSpace ℝ (Fin k₂)) (b : Fin k₂ → ℤ) :
    (T₁ i (y + WithLp.toLp 2 fun k ↦ (b k : ℝ)),
        T₂ i (y + WithLp.toLp 2 fun k ↦ (b k : ℝ))) =
      swapPairByBit (B.mulVec (fun k ↦ (b k : ZMod 2)) i) (T₁ i y, T₂ i y) := by
  have hsum_vec : (WithLp.toLp 2 fun k ↦ (b k : ℝ)) =
      ∑ k : Fin k₂, EuclideanSpace.single k (b k : ℝ) := by
    ext j
    simp
  have hgen : ∀ (s : Finset (Fin k₂)) (y₀ : EuclideanSpace ℝ (Fin k₂)),
      (T₁ i (y₀ + ∑ k ∈ s, EuclideanSpace.single k (b k : ℝ)),
          T₂ i (y₀ + ∑ k ∈ s, EuclideanSpace.single k (b k : ℝ))) =
        swapPairByBit (∑ k ∈ s, B i k * (b k : ZMod 2)) (T₁ i y₀, T₂ i y₀) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp [swapPairByBit]
    | cons k s hks ih =>
      intro y₀
      rw [Finset.sum_cons, Finset.sum_cons, ← add_assoc, ih, h.add_single_int_pair,
        ← swapPairByBit_add, add_comm]
  rw [hsum_vec]
  exact hgen Finset.univ y

/-- Every smooth switching pair `IsSwitchingPair B T₁ T₂` has `T₁ i` `2`-periodic in every
coordinate `k : Fin k₂`. -/
theorem IsSwitchingPair.add_single_two_fst {B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)}
    {T₁ T₂ : Fin k₁ → EuclideanSpace ℝ (Fin k₂) → ℝ} (h : IsSwitchingPair B T₁ T₂)
    (i : Fin k₁) (k : Fin k₂) (y : EuclideanSpace ℝ (Fin k₂)) :
    T₁ i (y + EuclideanSpace.single k 2) = T₁ i y := by
  have hp := h.add_single_int_pair i k 2 y
  have h2 : B i k * ((2 : ℤ) : ZMod 2) = 0 := by
    rw [Int.cast_ofNat, show (2 : ZMod 2) = 0 by decide, mul_zero]
  rw [Int.cast_ofNat, h2, swapPairByBit_zero] at hp
  exact (Prod.mk.inj hp).1

/-- Every smooth switching pair `IsSwitchingPair B T₁ T₂` has `T₂ i` `2`-periodic in every
coordinate `k : Fin k₂`. -/
theorem IsSwitchingPair.add_single_two_snd {B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)}
    {T₁ T₂ : Fin k₁ → EuclideanSpace ℝ (Fin k₂) → ℝ} (h : IsSwitchingPair B T₁ T₂)
    (i : Fin k₁) (k : Fin k₂) (y : EuclideanSpace ℝ (Fin k₂)) :
    T₂ i (y + EuclideanSpace.single k 2) = T₂ i y := by
  have hp := h.add_single_int_pair i k 2 y
  have h2 : B i k * ((2 : ℤ) : ZMod 2) = 0 := by
    rw [Int.cast_ofNat, show (2 : ZMod 2) = 0 by decide, mul_zero]
  rw [Int.cast_ofNat, h2, swapPairByBit_zero] at hp
  exact (Prod.mk.inj hp).2

/-- Integer-vector invariance of any `IsSwitchingPair B T₁ T₂` when
`B.mulVec (fun k ↦ (b k : ZMod 2)) i = 0`. -/
theorem IsSwitchingPair.add_int_of_mulVec_eq_zero {B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)}
    {T₁ T₂ : Fin k₁ → EuclideanSpace ℝ (Fin k₂) → ℝ} (h : IsSwitchingPair B T₁ T₂)
    {i : Fin k₁} {b : Fin k₂ → ℤ} (y : EuclideanSpace ℝ (Fin k₂))
    (hb : B.mulVec (fun k ↦ (b k : ZMod 2)) i = 0) :
    (T₁ i (y + WithLp.toLp 2 fun k ↦ (b k : ℝ)),
        T₂ i (y + WithLp.toLp 2 fun k ↦ (b k : ℝ))) =
      (T₁ i y, T₂ i y) := by
  rw [h.add_int_pair, hb, swapPairByBit_zero]

/-- Integer-vector swap of any `IsSwitchingPair B T₁ T₂` when
`B.mulVec (fun k ↦ (b k : ZMod 2)) i = 1`. -/
theorem IsSwitchingPair.add_int_of_mulVec_eq_one {B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)}
    {T₁ T₂ : Fin k₁ → EuclideanSpace ℝ (Fin k₂) → ℝ} (h : IsSwitchingPair B T₁ T₂)
    {i : Fin k₁} {b : Fin k₂ → ℤ} (y : EuclideanSpace ℝ (Fin k₂))
    (hb : B.mulVec (fun k ↦ (b k : ZMod 2)) i = 1) :
    (T₁ i (y + WithLp.toLp 2 fun k ↦ (b k : ℝ)),
        T₂ i (y + WithLp.toLp 2 fun k ↦ (b k : ℝ))) =
      (T₂ i y, T₁ i y) := by
  rw [h.add_int_pair, hb, swapPairByBit_one, Prod.swap_prod_mk]

/-- Integer-vector invariance of any `IsSwitchingPair B T₁ T₂` when `((B.b)_i)` is even. -/
theorem IsSwitchingPair.add_int_of_even {B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)}
    {T₁ T₂ : Fin k₁ → EuclideanSpace ℝ (Fin k₂) → ℝ} (h : IsSwitchingPair B T₁ T₂)
    {i : Fin k₁} {b : Fin k₂ → ℤ} (y : EuclideanSpace ℝ (Fin k₂))
    (hb : Even ((B.map fun c ↦ (c.val : ℤ)).mulVec b i)) :
    (T₁ i (y + WithLp.toLp 2 fun k ↦ (b k : ℝ)),
        T₂ i (y + WithLp.toLp 2 fun k ↦ (b k : ℝ))) =
      (T₁ i y, T₂ i y) :=
  h.add_int_of_mulVec_eq_zero y ((even_intMulVec_iff_mulVec_eq_zero B b i).mp hb)

/-- Integer-vector swap of any `IsSwitchingPair B T₁ T₂` when `((B.b)_i)` is odd. -/
theorem IsSwitchingPair.add_int_of_odd {B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)}
    {T₁ T₂ : Fin k₁ → EuclideanSpace ℝ (Fin k₂) → ℝ} (h : IsSwitchingPair B T₁ T₂)
    {i : Fin k₁} {b : Fin k₂ → ℤ} (y : EuclideanSpace ℝ (Fin k₂))
    (hb : Odd ((B.map fun c ↦ (c.val : ℤ)).mulVec b i)) :
    (T₁ i (y + WithLp.toLp 2 fun k ↦ (b k : ℝ)),
        T₂ i (y + WithLp.toLp 2 fun k ↦ (b k : ℝ))) =
      (T₂ i y, T₁ i y) :=
  h.add_int_of_mulVec_eq_one y ((odd_intMulVec_iff_mulVec_eq_one B b i).mp hb)

/-- The explicit cosine subset-sum functions `(switchingEven B, switchingOdd B)` form a valid
smooth switching pair `IsSwitchingPair B (switchingEven B) (switchingOdd B)`. -/
theorem isSwitchingPair_switchingEven_switchingOdd (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) :
    IsSwitchingPair B (switchingEven B) (switchingOdd B) where
  contDiff_fst i := contDiff_switchingEven B i
  contDiff_snd i := contDiff_switchingOdd B i
  nonneg_fst i y := switchingEven_nonneg B i y
  nonneg_snd i y := switchingOdd_nonneg B i y
  zero_fst i := switchingEven_zero B i
  zero_snd i := switchingOdd_zero B i
  add_single_of_eq_one i k y hB :=
    ⟨switchingEven_add_single_of_eq_one B i k y hB, switchingOdd_add_single_of_eq_one B i k y hB⟩
  add_single_of_eq_zero i k y hB :=
    ⟨switchingEven_add_single_of_eq_zero B i k y hB, switchingOdd_add_single_of_eq_zero B i k y hB⟩

/-- Coordinatewise `2`-periodicity of `switchingDiff B i`. -/
@[simp, grind =]
theorem switchingDiff_add_single_two (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) (i : Fin k₁)
    (k : Fin k₂) (y : EuclideanSpace ℝ (Fin k₂)) :
    switchingDiff B i (y + EuclideanSpace.single k 2) = switchingDiff B i y := by
  have hsplit : y + EuclideanSpace.single k 2 =
      (y + EuclideanSpace.single k 1) + EuclideanSpace.single k 1 := by
    ext j
    simp [PiLp.single_apply]
    split_ifs <;> ring
  rw [hsplit, switchingDiff_add_single, switchingDiff_add_single, ← mul_assoc, ← pow_add,
    ← two_mul, pow_mul]
  simp

/-- Coordinatewise `2`-periodicity of `switchingEven B i`. -/
@[simp, grind =]
theorem switchingEven_add_single_two (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) (i : Fin k₁)
    (k : Fin k₂) (y : EuclideanSpace ℝ (Fin k₂)) :
    switchingEven B i (y + EuclideanSpace.single k 2) = switchingEven B i y :=
  (isSwitchingPair_switchingEven_switchingOdd B).add_single_two_fst i k y

/-- Coordinatewise `2`-periodicity of `switchingOdd B i`. -/
@[simp, grind =]
theorem switchingOdd_add_single_two (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) (i : Fin k₁)
    (k : Fin k₂) (y : EuclideanSpace ℝ (Fin k₂)) :
    switchingOdd B i (y + EuclideanSpace.single k 2) = switchingOdd B i y :=
  (isSwitchingPair_switchingEven_switchingOdd B).add_single_two_snd i k y

/-- Parity-swap law for `(switchingEven B, switchingOdd B)` when
`B.mulVec (fun k ↦ (b k : ZMod 2)) i = 0`. -/
theorem switchingEven_switchingOdd_add_int_of_mulVec_eq_zero
    (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) {i : Fin k₁} {b : Fin k₂ → ℤ}
    (y : EuclideanSpace ℝ (Fin k₂)) (hb : B.mulVec (fun k ↦ (b k : ZMod 2)) i = 0) :
    (switchingEven B i (y + WithLp.toLp 2 fun k ↦ (b k : ℝ)),
        switchingOdd B i (y + WithLp.toLp 2 fun k ↦ (b k : ℝ))) =
      (switchingEven B i y, switchingOdd B i y) :=
  (isSwitchingPair_switchingEven_switchingOdd B).add_int_of_mulVec_eq_zero y hb

/-- Parity-swap law for `(switchingEven B, switchingOdd B)` when
`B.mulVec (fun k ↦ (b k : ZMod 2)) i = 1`. -/
theorem switchingEven_switchingOdd_add_int_of_mulVec_eq_one
    (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) {i : Fin k₁} {b : Fin k₂ → ℤ}
    (y : EuclideanSpace ℝ (Fin k₂)) (hb : B.mulVec (fun k ↦ (b k : ZMod 2)) i = 1) :
    (switchingEven B i (y + WithLp.toLp 2 fun k ↦ (b k : ℝ)),
        switchingOdd B i (y + WithLp.toLp 2 fun k ↦ (b k : ℝ))) =
      (switchingOdd B i y, switchingEven B i y) :=
  (isSwitchingPair_switchingEven_switchingOdd B).add_int_of_mulVec_eq_one y hb

/-- Parity-swap law for `(switchingEven B, switchingOdd B)` when `((B.b)_i)` is even. -/
theorem switchingEven_switchingOdd_add_int_of_even
    (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) {i : Fin k₁} {b : Fin k₂ → ℤ}
    (y : EuclideanSpace ℝ (Fin k₂))
    (hb : Even ((B.map fun c ↦ (c.val : ℤ)).mulVec b i)) :
    (switchingEven B i (y + WithLp.toLp 2 fun k ↦ (b k : ℝ)),
        switchingOdd B i (y + WithLp.toLp 2 fun k ↦ (b k : ℝ))) =
      (switchingEven B i y, switchingOdd B i y) :=
  (isSwitchingPair_switchingEven_switchingOdd B).add_int_of_even y hb

/-- Parity-swap law for `(switchingEven B, switchingOdd B)` when `((B.b)_i)` is odd. -/
theorem switchingEven_switchingOdd_add_int_of_odd
    (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) {i : Fin k₁} {b : Fin k₂ → ℤ}
    (y : EuclideanSpace ℝ (Fin k₂))
    (hb : Odd ((B.map fun c ↦ (c.val : ℤ)).mulVec b i)) :
    (switchingEven B i (y + WithLp.toLp 2 fun k ↦ (b k : ℝ)),
        switchingOdd B i (y + WithLp.toLp 2 fun k ↦ (b k : ℝ))) =
      (switchingOdd B i y, switchingEven B i y) :=
  (isSwitchingPair_switchingEven_switchingOdd B).add_int_of_odd y hb

/-- Invariance of `switchingEven B i` under an integer shift `b` with
`B.mulVec (fun k ↦ (b k : ZMod 2)) i = 0`. -/
theorem switchingEven_add_int_of_mulVec_eq_zero (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    {i : Fin k₁} {b : Fin k₂ → ℤ} (y : EuclideanSpace ℝ (Fin k₂))
    (hb : B.mulVec (fun k ↦ (b k : ZMod 2)) i = 0) :
    switchingEven B i (y + WithLp.toLp 2 fun k ↦ (b k : ℝ)) = switchingEven B i y :=
  (Prod.mk.inj (switchingEven_switchingOdd_add_int_of_mulVec_eq_zero B y hb)).1

/-- Invariance of `switchingOdd B i` under an integer shift `b` with
`B.mulVec (fun k ↦ (b k : ZMod 2)) i = 0`. -/
theorem switchingOdd_add_int_of_mulVec_eq_zero (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    {i : Fin k₁} {b : Fin k₂ → ℤ} (y : EuclideanSpace ℝ (Fin k₂))
    (hb : B.mulVec (fun k ↦ (b k : ZMod 2)) i = 0) :
    switchingOdd B i (y + WithLp.toLp 2 fun k ↦ (b k : ℝ)) = switchingOdd B i y :=
  (Prod.mk.inj (switchingEven_switchingOdd_add_int_of_mulVec_eq_zero B y hb)).2

/-- Exchange `switchingEven B i (y + b) = switchingOdd B i y` under an integer shift `b` with
`B.mulVec (fun k ↦ (b k : ZMod 2)) i = 1`. -/
theorem switchingEven_add_int_of_mulVec_eq_one (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    {i : Fin k₁} {b : Fin k₂ → ℤ} (y : EuclideanSpace ℝ (Fin k₂))
    (hb : B.mulVec (fun k ↦ (b k : ZMod 2)) i = 1) :
    switchingEven B i (y + WithLp.toLp 2 fun k ↦ (b k : ℝ)) = switchingOdd B i y :=
  (Prod.mk.inj (switchingEven_switchingOdd_add_int_of_mulVec_eq_one B y hb)).1

/-- Exchange `switchingOdd B i (y + b) = switchingEven B i y` under an integer shift `b` with
`B.mulVec (fun k ↦ (b k : ZMod 2)) i = 1`. -/
theorem switchingOdd_add_int_of_mulVec_eq_one (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    {i : Fin k₁} {b : Fin k₂ → ℤ} (y : EuclideanSpace ℝ (Fin k₂))
    (hb : B.mulVec (fun k ↦ (b k : ZMod 2)) i = 1) :
    switchingOdd B i (y + WithLp.toLp 2 fun k ↦ (b k : ℝ)) = switchingEven B i y :=
  (Prod.mk.inj (switchingEven_switchingOdd_add_int_of_mulVec_eq_one B y hb)).2

/-- Irreducible $2 \times 2$ binary coupling matrix $\begin{pmatrix} 1 & 1 \\ 1 & 0 \end{pmatrix}$
having an inactive entry at `(1, 1)`. -/
def irredTwoByTwoCoupling : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 0 else 1

theorem irredTwoByTwoCoupling_def (i j : Fin 2) :
    irredTwoByTwoCoupling i j = if i = 1 ∧ j = 1 then 0 else 1 := by rfl

/-- `irredTwoByTwoCoupling` has connected bipartite graph, hence satisfies `IsIrreducibleCoupling`.
-/
theorem isIrreducibleCoupling_irredTwoByTwoCoupling :
    IsIrreducibleCoupling irredTwoByTwoCoupling := by
  refine ⟨fun u v ↦ ?_⟩
  have hr (w : Fin 2 ⊕ Fin 2) :
      (bipartiteGraph irredTwoByTwoCoupling).Reachable (Sum.inl 0) w := by
    rcases w with i | j
    · fin_cases i
      · exact SimpleGraph.Reachable.refl _
      · exact (SimpleGraph.Adj.reachable (v := Sum.inr 0)
          (by simp [irredTwoByTwoCoupling_def])).trans
          (SimpleGraph.Adj.reachable (by simp [irredTwoByTwoCoupling_def]))
    · fin_cases j <;> exact SimpleGraph.Adj.reachable (by simp [irredTwoByTwoCoupling_def])
  exact (hr u).symm.trans (hr v)

/-- Without invariance under unit increments of inactive Klein coordinates (`B i k = 0`), smooth
non-negative functions satisfying `T₁ i 0 = 1`, `T₂ i 0 = 0`, and active-coordinate exchange when
`B i k = 1` need not be `2`-periodic in all arguments on an irreducible coupling matrix. -/
theorem exists_not_periodic_without_inactive_invariance :
    ∃ T₁ T₂ : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ,
      (∀ i, ContDiff ℝ ∞ (T₁ i)) ∧ (∀ i, ContDiff ℝ ∞ (T₂ i)) ∧
      (∀ i y, 0 ≤ T₁ i y) ∧ (∀ i y, 0 ≤ T₂ i y) ∧
      (∀ i, T₁ i 0 = 1) ∧ (∀ i, T₂ i 0 = 0) ∧
      (∀ i k, irredTwoByTwoCoupling i k = 1 → ∀ y,
        T₁ i (y + EuclideanSpace.single k 1) = T₂ i y ∧
        T₂ i (y + EuclideanSpace.single k 1) = T₁ i y) ∧
      T₁ 1 (0 + EuclideanSpace.single 1 2) ≠ T₁ 1 0 := by
  refine ⟨fun i y ↦ switchingEven irredTwoByTwoCoupling i y +
      if i = 1 then y 1 ^ 2 else 0,
    fun i y ↦ switchingOdd irredTwoByTwoCoupling i y +
      if i = 1 then y 1 ^ 2 else 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; by_cases hi : i = 1 <;> simp only [hi, ↓reduceIte, add_zero] <;> fun_prop
  · intro i; by_cases hi : i = 1 <;> simp only [hi, ↓reduceIte, add_zero] <;> fun_prop
  · intro i y; exact add_nonneg (switchingEven_nonneg _ _ _) (by split_ifs <;> positivity)
  · intro i y; exact add_nonneg (switchingOdd_nonneg _ _ _) (by split_ifs <;> positivity)
  · intro i; simp [switchingEven_zero]
  · intro i; simp [switchingOdd_zero]
  · intro i k hik y
    have hsw := isSwitchingPair_switchingEven_switchingOdd irredTwoByTwoCoupling
    obtain ⟨h1, h2⟩ := hsw.add_single_of_eq_one i k y hik
    by_cases hi : i = 1
    · subst hi
      have hk0 : k = 0 := by
        fin_cases k
        · rfl
        · simp [irredTwoByTwoCoupling_def] at hik
      subst hk0
      have hy1 : (y + EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 = y 1 := by simp
      simp [h1, h2, hy1]
    · simp [hi, h1, h2]
  · have hper := (isSwitchingPair_switchingEven_switchingOdd
      irredTwoByTwoCoupling).add_single_two_fst 1 1 0
    rw [zero_add, switchingEven_zero] at hper
    simp only [↓reduceIte, zero_add, hper, switchingEven_zero, PiLp.single_apply, ne_eq]
    norm_num

end SwitchingFunctions

end

end Papers.arxiv_2411_06215.GeneralizedKleinBottle
