module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Stephan Mertens, "Domination Polynomials of the Grid, the Cylinder, the Torus, and the King Graph",
arXiv:2408.08053 (v1), https://arxiv.org/abs/2408.08053. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2408_08053.TransferMatrix

/-!
# Transfer Matrix and $(m + 1)$-Signature `extend` Algorithm for the King Graph

Row-to-row compatibility, transfer matrix formula, and vertex-by-vertex `extend` algorithm on
length-$(m + 1)$ frontier signatures (retaining the north-west neighbor across the kink, giving at
most $a(m + 1)$ active signatures) for domination polynomials of the $m \times n$ king graph
$K_{m \times n}$.

## Main declarations

- **King-graph row compatibility and transfer matrix**: `kingHorizOrSelf`, `KingCompatible`,
  `kingTransferMatrix`, `almostDomPoly_kingGraph_one`, `almostDomPoly_kingGraph_succ`,
  `almostDomPoly_kingGraph_eq_pow`, `dominationPolynomial_kingGraph_eq_sum_pow`.
- **King-graph $(m + 1)$-signature `extend` algorithm**: `extendKingOcc`, `extendKingUnocc`,
  `isGridSignature_extendKingOcc`, `isGridSignature_extendKingUnocc`, `stepKingCol`,
  `stepKingPrefix`, `stepKingPrefix_support`, `card_kingFrontier_gridSignature`, `stepKingRow`,
  `stepKingRow_support`, `stepKingRow_eq_mulVec`, `kingDomPolyAlgo`,
  `kingDomPolyAlgo_eq_sum_kingTransferMatrix`, `kingDomPolyAlgo_eq_dominationPolynomial`.

## Source correspondence

Corresponds to `grid_dominance.tex` (`arXiv:2408.08053v1`),
Section `\label{sec:algorithm}` (Figure `\label{fig:kink-king}`, lines 758–771).
-/

@[expose] public section

namespace Papers.arxiv_2408_08053

open SimpleGraph
open scoped SimpleGraph

/-! ### 1. Row Compatibility and Transfer Matrix for the King Graph -/

section KingTransferMatrix

/-- Horizontal adjacency inside a single row of `kingGraph m n`. -/
lemma kingGraph_adj_same_row {m n : ℕ} {i₁ i₂ : Fin m} {j : Fin n} :
    (kingGraph m n).Adj (i₁, j) (i₂, j) ↔ (pathGraph m).Adj i₁ i₂ := by
  rw [kingGraph_adj]
  refine ⟨fun ⟨hne, h1, _⟩ ↦ h1.elim (fun heq ↦ absurd (Prod.ext heq rfl) hne) id,
    fun hadj ↦ ⟨fun h ↦ (pathGraph m).ne_of_adj hadj (congrArg Prod.fst h),
      Or.inr hadj, Or.inl rfl⟩⟩

/-- The last-row signature of any vertex subset in `kingGraph m (n + 1)` is a grid signature. -/
theorem isGridSignature_lastRowSignature_kingGraph {m n : ℕ}
    (S : Set (Fin m × Fin (n + 1))) :
    IsGridSignature (lastRowSignature (kingGraph m (n + 1)) S) := by
  rw [isGridSignature_iff_pathGraph]
  intro u v huv
  exact validPair_vertexStateOf_of_adj (kingGraph_adj_same_row.mpr huv)

/-- Decomposition of the domination polynomial of `kingGraph m (n + 1)` over last-row grid
signatures with zero uncovered entries. -/
theorem dominationPolynomial_kingGraph_eq_sum_almostDomPoly (m n : ℕ) :
    (kingGraph m (n + 1)).dominationPolynomial =
      ∑ σ ∈ Finset.univ.filter (fun σ : GridSignature m ↦ uncCount σ.1 = 0),
        almostDomPoly (kingGraph m (n + 1)) σ.1 := by
  classical
  rw [dominationPolynomial_eq_sum_dominatingFinsets]
  let f : Finset (Fin m × Fin (n + 1)) → GridSignature m :=
    fun S ↦ ⟨lastRowSignature (kingGraph m (n + 1)) (S : Set (Fin m × Fin (n + 1))),
      isGridSignature_lastRowSignature_kingGraph (S : Set (Fin m × Fin (n + 1)))⟩
  have hmaps : ∀ S ∈ (kingGraph m (n + 1)).dominatingFinsets,
      f S ∈ Finset.univ.filter (fun σ : GridSignature m ↦ uncCount σ.1 = 0) := by
    intro S hS
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (uncCount_eq_zero_iff _).mpr ?_⟩
    have hdom := ((kingGraph m (n + 1)).mem_dominatingFinsets S).mp hS
    exact ((isDominatingSet_iff_isAlmostDominating_and_lastRow (kingGraph m (n + 1))
      (S : Set (Fin m × Fin (n + 1)))).mp hdom).2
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
  exact ⟨⟨halm, fun i ↦ by simpa [← lastRowSignature_apply, hsig] using hunc i⟩, Subtype.ext hsig⟩

/-- Reflexive horizontal adjacency `i = j ∨ (pathGraph m).Adj i j` on `Fin m`, characterizing
columns in adjacent rows of `kingGraph m n` that share a vertical or diagonal edge. -/
def kingHorizOrSelf (m : ℕ) (i j : Fin m) : Prop :=
  i = j ∨ (pathGraph m).Adj i j

lemma kingHorizOrSelf_def (m : ℕ) (i j : Fin m) :
    kingHorizOrSelf m i j = (i = j ∨ (pathGraph m).Adj i j) := rfl

lemma kingHorizOrSelf_iff {m : ℕ} {i j : Fin m} :
    kingHorizOrSelf m i j ↔ i = j ∨ (pathGraph m).Adj i j := Iff.rfl

instance instDecidableRelKingHorizOrSelf (m : ℕ) : DecidableRel (kingHorizOrSelf m) :=
  fun _ _ ↦ decidable_of_iff' _ kingHorizOrSelf_iff

lemma kingHorizOrSelf_symm {m : ℕ} {i j : Fin m} (h : kingHorizOrSelf m i j) :
    kingHorizOrSelf m j i :=
  h.imp Eq.symm SimpleGraph.Adj.symm

/-- Row compatibility on the king graph `K_{m × n}` between a new row signature `τ` and previous
row signature `σ`, accounting for vertical and diagonal edges between consecutive rows. -/
def KingCompatible {m : ℕ} (τ σ : Fin m → VertexState) : Prop :=
  (∀ i : Fin m, σ i = .uncovered → ∃ j : Fin m, kingHorizOrSelf m i j ∧ τ j = .occupied) ∧
    (∀ j : Fin m, σ j = .occupied →
      ∀ i : Fin m, kingHorizOrSelf m i j → τ i = .covered ∨ τ i = .occupied) ∧
    (∀ i : Fin m, τ i = .covered →
      (∃ j : Fin m, kingHorizOrSelf m i j ∧ σ j = .occupied) ∨
        (∃ j : Fin m, (pathGraph m).Adj i j ∧ τ j = .occupied))

lemma kingCompatible_def {m : ℕ} (τ σ : Fin m → VertexState) :
    KingCompatible τ σ =
      ((∀ i : Fin m, σ i = .uncovered → ∃ j : Fin m, kingHorizOrSelf m i j ∧ τ j = .occupied) ∧
        (∀ j : Fin m, σ j = .occupied →
          ∀ i : Fin m, kingHorizOrSelf m i j → τ i = .covered ∨ τ i = .occupied) ∧
        (∀ i : Fin m, τ i = .covered →
          (∃ j : Fin m, kingHorizOrSelf m i j ∧ σ j = .occupied) ∨
            (∃ j : Fin m, (pathGraph m).Adj i j ∧ τ j = .occupied))) := rfl

lemma kingCompatible_iff {m : ℕ} {τ σ : Fin m → VertexState} :
    KingCompatible τ σ ↔
      (∀ i : Fin m, σ i = .uncovered → ∃ j : Fin m, kingHorizOrSelf m i j ∧ τ j = .occupied) ∧
        (∀ j : Fin m, σ j = .occupied →
          ∀ i : Fin m, kingHorizOrSelf m i j → τ i = .covered ∨ τ i = .occupied) ∧
        (∀ i : Fin m, τ i = .covered →
          (∃ j : Fin m, kingHorizOrSelf m i j ∧ σ j = .occupied) ∨
            (∃ j : Fin m, (pathGraph m).Adj i j ∧ τ j = .occupied)) := Iff.rfl

instance instDecidableKingCompatible {m : ℕ} (τ σ : Fin m → VertexState) :
    Decidable (KingCompatible τ σ) :=
  decidable_of_iff' _ kingCompatible_iff

lemma kingCompatible_allCovered_iff {m : ℕ} (τ : Fin m → VertexState) :
    KingCompatible τ (allCovered m) ↔ IsCompatible (pathGraph m) τ (allCovered m) := by
  rw [kingCompatible_iff, isCompatible_allCovered_iff]
  simp [allCovered_apply]

/-- Transfer matrix of the width-`m` king graph indexed by `GridSignature m`, with entry
$X^{\mathrm{occ}(\tau)}$ when `KingCompatible τ.1 σ.1` and `0` otherwise. -/
noncomputable def kingTransferMatrix (m : ℕ) :
    Matrix (GridSignature m) (GridSignature m) (Polynomial ℤ) :=
  Matrix.of fun τ σ ↦ if KingCompatible τ.1 σ.1 then Polynomial.X ^ occCount τ.1 else 0

lemma kingTransferMatrix_def (m : ℕ) :
    kingTransferMatrix m =
      Matrix.of fun τ σ ↦ if KingCompatible τ.1 σ.1 then Polynomial.X ^ occCount τ.1 else 0 := rfl

@[simp, grind =] lemma kingTransferMatrix_apply {m : ℕ} (τ σ : GridSignature m) :
    kingTransferMatrix m τ σ =
      if KingCompatible τ.1 σ.1 then Polynomial.X ^ occCount τ.1 else 0 := rfl

private lemma kingGraph_one_eq_gridGraph_one (m : ℕ) : kingGraph m 1 = gridGraph m 1 := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  rw [show j₁ = 0 from Fin.ext (by omega), show j₂ = 0 from Fin.ext (by omega),
    kingGraph_adj_same_row, gridGraph_adj_same_row]

/-- Single-row formula on `kingGraph m 1`: `almostDomPoly` equals the `gridAllCovered m` column of
`kingTransferMatrix m`. -/
theorem almostDomPoly_kingGraph_one (m : ℕ) (τ : GridSignature m) :
    almostDomPoly (kingGraph m 1) τ.1 = kingTransferMatrix m τ (gridAllCovered m) := by
  rw [kingGraph_one_eq_gridGraph_one, almostDomPoly_gridGraph_eq_pow m 0 τ, pow_one,
    kingTransferMatrix_apply, gridTransferMatrix_apply]
  simp only [coe_gridAllCovered, gridCompatible_iff, isCompatible_def,
    kingCompatible_allCovered_iff]

private def kRestrictRows {m n : ℕ} (S : Finset (Fin m × Fin (n + 2))) :
    Finset (Fin m × Fin (n + 1)) :=
  Finset.univ.filter fun p ↦ (p.1, p.2.castSucc) ∈ S

private lemma mem_kRestrictRows {m n : ℕ} (S : Finset (Fin m × Fin (n + 2)))
    (p : Fin m × Fin (n + 1)) : p ∈ kRestrictRows S ↔ (p.1, p.2.castSucc) ∈ S := by
  simp [kRestrictRows]

private def kExtendRow {m n : ℕ} (τ : Fin m → VertexState)
    (S₁ : Finset (Fin m × Fin (n + 1))) : Finset (Fin m × Fin (n + 2)) :=
  Finset.univ.filter fun p ↦
    if h : p.2.1 < n + 1 then (p.1, ⟨p.2.1, h⟩) ∈ S₁ else τ p.1 = .occupied

private lemma mem_kExtendRow_castSucc {m n : ℕ} (τ : Fin m → VertexState)
    (S₁ : Finset (Fin m × Fin (n + 1))) (i : Fin m) (j : Fin (n + 1)) :
    (i, j.castSucc) ∈ kExtendRow τ S₁ ↔ (i, j) ∈ S₁ := by
  rw [kExtendRow, Finset.mem_filter]; simp only [Finset.mem_univ, true_and, Fin.val_castSucc]
  split_ifs with h
  · rfl
  · exact absurd j.isLt h

private lemma mem_kExtendRow_last {m n : ℕ} (τ : Fin m → VertexState)
    (S₁ : Finset (Fin m × Fin (n + 1))) (i : Fin m) :
    (i, Fin.last (n + 1)) ∈ kExtendRow τ S₁ ↔ τ i = .occupied := by simp [kExtendRow]

private lemma kRestrictRows_kExtendRow {m n : ℕ} (τ : Fin m → VertexState)
    (S₁ : Finset (Fin m × Fin (n + 1))) : kRestrictRows (kExtendRow τ S₁) = S₁ := by
  ext ⟨i, j⟩; rw [mem_kRestrictRows, mem_kExtendRow_castSucc]

private lemma kExtendRow_kRestrictRows_of_sig {m n : ℕ} {τ : Fin m → VertexState}
    {S : Finset (Fin m × Fin (n + 2))}
    (hsig : lastRowSignature (kingGraph m (n + 2)) (S : Set _) = τ) :
    kExtendRow τ (kRestrictRows S) = S := by
  ext ⟨i, k⟩; by_cases hk : k = Fin.last (n + 1)
  · subst hk; rw [mem_kExtendRow_last]
    have heq := congrFun hsig i; rw [lastRowSignature_apply] at heq
    rw [← Finset.mem_coe, ← heq]; exact vertexStateOf_eq_occupied_iff _ _ _
  · have hklt : (k : ℕ) < n + 1 := by
      have hne : (k : ℕ) ≠ n + 1 := fun h ↦ hk (Fin.ext (by rw [Fin.val_last]; exact h))
      omega
    rw [← (Fin.ext rfl : (⟨k.1, hklt⟩ : Fin (n + 1)).castSucc = k),
      mem_kExtendRow_castSucc, mem_kRestrictRows]

private lemma card_kExtendRow {m n : ℕ} (τ : Fin m → VertexState)
    (S₁ : Finset (Fin m × Fin (n + 1))) : (kExtendRow τ S₁).card = S₁.card + occCount τ := by
  have hprod : ∀ {r : ℕ} (T : Finset (Fin m × Fin r)),
      T.card = ∑ i : Fin m, ∑ k : Fin r, if (i, k) ∈ T then 1 else 0 := fun T ↦ by
    conv_lhs => rw [Finset.card_eq_sum_ones, ← Finset.univ_inter T, ← Finset.filter_mem_eq_inter,
      Finset.sum_filter, Fintype.sum_prod_type]
  rw [hprod (kExtendRow τ S₁), hprod S₁, occCount_def, Finset.card_filter,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_castSucc]; simp only [mem_kExtendRow_castSucc, mem_kExtendRow_last]

private lemma adj_kingGraph_castSucc_iff {m n : ℕ} (i i' : Fin m) (j : Fin (n + 1))
    (k : Fin (n + 2)) :
    (kingGraph m (n + 2)).Adj (i, j.castSucc) (i', k) ↔
      (∃ hk : (k : ℕ) < n + 1, (kingGraph m (n + 1)).Adj (i, j) (i', ⟨k.1, hk⟩)) ∨
        (j = Fin.last n ∧ k = Fin.last (n + 1) ∧ kingHorizOrSelf m i i') := by
  rw [kingGraph_adj]
  constructor
  · rintro ⟨hne, hi, hk⟩
    by_cases hklt : (k : ℕ) < n + 1
    · refine Or.inl ⟨hklt, kingGraph_adj.mpr ⟨fun h ↦ hne ?_, hi, ?_⟩⟩
      · exact Prod.ext (by simpa using congrArg Prod.fst h)
          (Fin.ext (by simpa using congrArg (fun p ↦ p.2.1) h))
      · rcases hk with hkeq | hkadj
        · exact Or.inl (Fin.ext (by simpa using congrArg Fin.val hkeq))
        · rw [pathGraph_adj, Fin.val_castSucc] at hkadj
          exact Or.inr (pathGraph_adj.mpr hkadj)
    · have hklast : k = Fin.last (n + 1) := Fin.ext (by rw [Fin.val_last]; have := k.isLt; omega)
      subst hklast
      rcases hk with hkeq | hkadj
      · exfalso; have := congrArg Fin.val hkeq; simp at this; omega
      · rw [pathGraph_adj, Fin.val_castSucc, Fin.val_last] at hkadj
        have hjlast : j = Fin.last n := Fin.ext (by rw [Fin.val_last]; have := j.isLt; omega)
        exact Or.inr ⟨hjlast, rfl, hi⟩
  · rintro (⟨hklt, hadj⟩ | ⟨rfl, rfl, hi⟩)
    · obtain ⟨hne, hi, hk⟩ := kingGraph_adj.mp hadj
      refine ⟨fun h ↦ hne (Prod.ext (by simpa using congrArg Prod.fst h)
        (Fin.ext (by simpa using congrArg (fun p ↦ p.2.1) h))), hi, ?_⟩
      rcases hk with hkeq | hkadj
      · exact Or.inl (Fin.ext (by simpa using congrArg Fin.val hkeq))
      · rw [pathGraph_adj] at hkadj
        exact Or.inr (pathGraph_adj.mpr (by rw [Fin.val_castSucc]; exact hkadj))
    · refine ⟨fun h ↦ by have := congrArg (fun p ↦ p.2.1) h; simp at this, hi, Or.inr ?_⟩
      rw [pathGraph_adj, Fin.val_castSucc, Fin.val_last, Fin.val_last]; exact Or.inl rfl

private lemma vertexStateOf_kingGraph_succ_lt {m n : ℕ} (S : Finset (Fin m × Fin (n + 2)))
    (i : Fin m) (j : Fin (n + 1)) (hj : (j : ℕ) + 1 < n + 1) :
    vertexStateOf (kingGraph m (n + 2)) (S : Set _) (i, j.castSucc) =
      vertexStateOf (kingGraph m (n + 1)) (kRestrictRows S : Set _) (i, j) := by
  classical
  rw [vertexStateOf_def, vertexStateOf_def]
  have hmem : (i, j.castSucc) ∈ (S : Set _) ↔ (i, j) ∈ (kRestrictRows S : Set _) := by
    simp [mem_kRestrictRows]
  have hex : (∃ w ∈ (S : Set _), (kingGraph m (n + 2)).Adj (i, j.castSucc) w) ↔
      (∃ w ∈ (kRestrictRows S : Set _), (kingGraph m (n + 1)).Adj (i, j) w) := by
    constructor
    · rintro ⟨⟨i', k⟩, hk, hadj⟩
      rcases (adj_kingGraph_castSucc_iff i i' j k).mp hadj with ⟨hklt, hkj⟩ | ⟨rfl, _, _⟩
      · exact ⟨(i', ⟨k.1, hklt⟩), by simpa [mem_kRestrictRows] using hk, hkj⟩
      · simp at hj
    · rintro ⟨⟨i', k'⟩, hk', hadj⟩
      rw [SetLike.mem_coe, mem_kRestrictRows] at hk'
      exact ⟨(i', k'.castSucc), hk',
        (adj_kingGraph_castSucc_iff i i' j _).mpr (Or.inl ⟨k'.isLt, hadj⟩)⟩
  simp only [hmem, hex]; split_ifs <;> rfl

private lemma vertexStateOf_kingGraph_succ_penultimate_ne_uncovered {m n : ℕ}
    (S : Finset (Fin m × Fin (n + 2))) (i : Fin m) :
    vertexStateOf (kingGraph m (n + 2)) (S : Set _) (i, (Fin.last n).castSucc) ≠ .uncovered ↔
      lastRowSignature (kingGraph m (n + 1)) (kRestrictRows S : Set _) i ≠ .uncovered ∨
        ∃ j : Fin m, kingHorizOrSelf m i j ∧ (j, Fin.last (n + 1)) ∈ S := by
  rw [ne_eq, ne_eq, vertexStateOf_eq_uncovered_iff, lastRowSignature_apply,
    vertexStateOf_eq_uncovered_iff, not_and_or, not_not, not_and_or, not_not, not_forall,
    not_forall]
  simp only [not_imp, not_not]
  have hmem : (i, (Fin.last n).castSucc) ∈ (S : Set _) ↔
      (i, Fin.last n) ∈ (kRestrictRows S : Set _) := by simp [mem_kRestrictRows]
  constructor
  · rintro (h | ⟨⟨i', k⟩, hk, hadj⟩)
    · exact Or.inl (Or.inl (hmem.mp h))
    · rcases (adj_kingGraph_castSucc_iff i i' (Fin.last n) k).mp hadj with
        ⟨hklt, hkj⟩ | ⟨_, rfl, hhor⟩
      · exact Or.inl (Or.inr ⟨(i', ⟨k.1, hklt⟩), by simpa [mem_kRestrictRows] using hk, hkj⟩)
      · exact Or.inr ⟨i', hhor, Finset.mem_coe.mp hk⟩
  · rintro ((h | ⟨⟨i', k'⟩, hk', hadj⟩) | ⟨j, hhor, hj⟩)
    · exact Or.inl (hmem.mpr h)
    · rw [SetLike.mem_coe, mem_kRestrictRows] at hk'
      exact Or.inr ⟨(i', k'.castSucc), hk',
        (adj_kingGraph_castSucc_iff i i' (Fin.last n) _).mpr (Or.inl ⟨k'.isLt, hadj⟩)⟩
    · exact Or.inr ⟨(j, Fin.last (n + 1)), hj,
        (adj_kingGraph_castSucc_iff i j (Fin.last n) _).mpr (Or.inr ⟨rfl, rfl, hhor⟩)⟩

private lemma exists_adj_kingGraph_lastRow_succ_iff {m n : ℕ}
    (S : Finset (Fin m × Fin (n + 2))) (i : Fin m) :
    (∃ w ∈ (S : Set _), (kingGraph m (n + 2)).Adj (i, Fin.last (n + 1)) w) ↔
      (∃ j : Fin m, kingHorizOrSelf m i j ∧
          lastRowSignature (kingGraph m (n + 1)) (kRestrictRows S : Set _) j = .occupied) ∨
        ∃ j : Fin m, (pathGraph m).Adj i j ∧ (j, Fin.last (n + 1)) ∈ S := by
  simp only [lastRowSignature_apply, vertexStateOf_eq_occupied_iff, SetLike.mem_coe,
    mem_kRestrictRows]
  constructor
  · rintro ⟨⟨j, k⟩, hk, hadj⟩
    by_cases hklast : k = Fin.last (n + 1)
    · subst hklast
      exact Or.inr ⟨j, kingGraph_adj_same_row.mp hadj, hk⟩
    · have hklt : (k : ℕ) < n + 1 := by
        have hne : (k : ℕ) ≠ n + 1 := fun h ↦ hklast (Fin.ext (by rw [Fin.val_last]; exact h))
        have := k.isLt; omega
      obtain ⟨_, hhor, hrow⟩ := kingGraph_adj.mp hadj
      rcases hrow with hkeq | hkadj
      · exact absurd hkeq.symm hklast
      · dsimp only at hkadj
        rw [pathGraph_adj, Fin.val_last] at hkadj
        have hkeq : k = (Fin.last n).castSucc :=
          Fin.ext (by rw [Fin.val_castSucc, Fin.val_last]; omega)
        exact Or.inl ⟨j, hhor, hkeq ▸ hk⟩
  · rintro (⟨j, hhor, hj⟩ | ⟨j, hij, hj⟩)
    · refine ⟨(j, (Fin.last n).castSucc), hj, kingGraph_adj.mpr ⟨fun h ↦ ?_, hhor, Or.inr ?_⟩⟩
      · have := congrArg (fun p ↦ p.2.1) h; simp at this
      · rw [pathGraph_adj, Fin.val_last, Fin.val_castSucc, Fin.val_last]; exact Or.inr rfl
    · exact ⟨(j, Fin.last (n + 1)), hj, kingGraph_adj_same_row.mpr hij⟩

/-- Row recurrence for `almostDomPoly` on `kingGraph m (n + 2)`. -/
theorem almostDomPoly_kingGraph_succ (m n : ℕ) (τ : GridSignature m) :
    almostDomPoly (kingGraph m (n + 2)) τ.1 =
      ∑ σ : GridSignature m,
        kingTransferMatrix m τ σ * almostDomPoly (kingGraph m (n + 1)) σ.1 := by
  classical
  let ℱ : Finset (Finset (Fin m × Fin (n + 1))) :=
    (almostDominatingFinsets (kingGraph m (n + 1))).filter fun S₁ ↦
      KingCompatible τ.1 (lastRowSignature (kingGraph m (n + 1)) (S₁ : Set _))
  have hrhs : (∑ σ : GridSignature m,
      kingTransferMatrix m τ σ * almostDomPoly (kingGraph m (n + 1)) σ.1) =
      ∑ S₁ ∈ ℱ, Polynomial.X ^ (S₁.card + occCount τ.1) := by
    have hsplit : (∑ σ : GridSignature m,
        kingTransferMatrix m τ σ * almostDomPoly (kingGraph m (n + 1)) σ.1) =
        ∑ σ ∈ Finset.univ.filter (fun σ : GridSignature m ↦ KingCompatible τ.1 σ.1),
          ∑ S₁ ∈ almostDomFinsetsWithSig (kingGraph m (n + 1)) σ.1,
            Polynomial.X ^ (S₁.card + occCount τ.1) := by
      trans ∑ σ : GridSignature m, if KingCompatible τ.1 σ.1 then
          ∑ S₁ ∈ almostDomFinsetsWithSig (kingGraph m (n + 1)) σ.1,
            Polynomial.X ^ (S₁.card + occCount τ.1) else 0
      · refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [kingTransferMatrix_apply]; split_ifs with hc
        · rw [almostDomPoly_def, Finset.mul_sum]
          exact Finset.sum_congr rfl fun S₁ _ ↦ by rw [← pow_add, add_comm]
        · rw [zero_mul]
      · rw [Finset.sum_filter]
    rw [hsplit]
    let f : Finset (Fin m × Fin (n + 1)) → GridSignature m := fun S₁ ↦
      ⟨lastRowSignature (kingGraph m (n + 1)) (S₁ : Set (Fin m × Fin (n + 1))),
        isGridSignature_lastRowSignature_kingGraph (S₁ : Set (Fin m × Fin (n + 1)))⟩
    have hmaps : ∀ S₁ ∈ ℱ,
        f S₁ ∈ Finset.univ.filter (fun σ : GridSignature m ↦ KingCompatible τ.1 σ.1) :=
      fun S₁ hS₁ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hS₁).2⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun σ hσ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
    have hcompat : KingCompatible τ.1 σ.1 := (Finset.mem_filter.mp hσ).2
    ext S₁
    simp only [ℱ, Finset.mem_filter, mem_almostDominatingFinsets, mem_almostDomFinsetsWithSig]
    exact ⟨fun ⟨halm, hsig⟩ ↦ ⟨⟨halm, hsig ▸ hcompat⟩, Subtype.ext hsig⟩,
      fun ⟨⟨halm, _⟩, hfs⟩ ↦ ⟨halm, congrArg Subtype.val hfs⟩⟩
  rw [hrhs, almostDomPoly_def]
  refine Finset.sum_nbij' kRestrictRows (kExtendRow τ.1) ?_ ?_ ?_ ?_ ?_
  · intro S hS; rw [mem_almostDomFinsetsWithSig] at hS
    refine Finset.mem_filter.mpr ⟨(mem_almostDominatingFinsets _ _).mpr ?_, ?_⟩
    · rw [isAlmostDominating_iff]; intro i j hj
      rw [← vertexStateOf_kingGraph_succ_lt S i j hj]
      exact hS.1 i j.castSucc (by rw [Fin.val_castSucc]; omega)
    · rw [kingCompatible_iff]; refine ⟨fun i hi ↦ ?_, fun j hj i hhor ↦ ?_, fun i hi ↦ ?_⟩
      · have hne := hS.1 i (Fin.last n).castSucc (by rw [Fin.val_castSucc, Fin.val_last]; omega)
        rcases (vertexStateOf_kingGraph_succ_penultimate_ne_uncovered S i).mp hne with
          hbad | ⟨j, hhor, hj⟩
        · exact absurd hi hbad
        · have heq := congrFun hS.2 j; rw [lastRowSignature_apply] at heq
          exact ⟨j, hhor, by rw [← heq]; exact (vertexStateOf_eq_occupied_iff _ _ _).mpr hj⟩
      · rw [lastRowSignature_apply, vertexStateOf_eq_occupied_iff, SetLike.mem_coe,
          mem_kRestrictRows] at hj
        have hadj : (kingGraph m (n + 2)).Adj (i, Fin.last (n + 1)) (j, (Fin.last n).castSucc) :=
          ((adj_kingGraph_castSucc_iff j i (Fin.last n) (Fin.last (n + 1))).mpr
            (Or.inr ⟨rfl, rfl, kingHorizOrSelf_symm hhor⟩)).symm
        have hnot := not_vertexStateOf_uncovered_occupied_of_adj (S := (S : Set _)) hadj
        have hocc : vertexStateOf (kingGraph m (n + 2)) (S : Set _)
            (j, (Fin.last n).castSucc) = .occupied :=
          (vertexStateOf_eq_occupied_iff _ _ _).mpr hj
        have hne : τ.1 i ≠ .uncovered := fun htu ↦ by
          have heq := congrFun hS.2 i; rw [lastRowSignature_apply] at heq
          exact hnot ⟨heq.trans htu, hocc⟩
        cases hτ : τ.1 i <;> simp_all
      · have hst : vertexStateOf (kingGraph m (n + 2)) (S : Set _) (i, Fin.last (n + 1)) =
            .covered := by
          have heq := congrFun hS.2 i; rw [lastRowSignature_apply] at heq; exact heq.trans hi
        obtain ⟨_, hex⟩ := (vertexStateOf_eq_covered_iff _ _ _).mp hst
        rcases (exists_adj_kingGraph_lastRow_succ_iff S i).mp hex with hocc | ⟨j, hij, hj⟩
        · exact Or.inl hocc
        · have heq := congrFun hS.2 j; rw [lastRowSignature_apply] at heq
          exact Or.inr ⟨j, hij, by
            rw [← heq]; exact (vertexStateOf_eq_occupied_iff _ _ _).mpr hj⟩
  · intro S₁ hS₁
    rcases Finset.mem_filter.mp hS₁ with ⟨halm₁, hcompat⟩
    rw [mem_almostDominatingFinsets, isAlmostDominating_iff] at halm₁
    rw [mem_almostDomFinsetsWithSig, isAlmostDominating_iff]
    let S := kExtendRow τ.1 S₁
    have hrest : kRestrictRows S = S₁ := kRestrictRows_kExtendRow τ.1 S₁
    refine ⟨fun i k hk ↦ ?_, funext fun i ↦ ?_⟩
    · let j : Fin (n + 1) := ⟨k.1, by omega⟩
      rw [← (Fin.ext rfl : j.castSucc = k)]
      by_cases hj : (j : ℕ) + 1 < n + 1
      · rw [vertexStateOf_kingGraph_succ_lt S i j hj, hrest]; exact halm₁ i j hj
      · have hjlast : j = Fin.last n := Fin.ext (by rw [Fin.val_last]; omega)
        rw [hjlast, vertexStateOf_kingGraph_succ_penultimate_ne_uncovered, hrest]
        by_cases hunc : lastRowSignature (kingGraph m (n + 1)) (S₁ : Set _) i = .uncovered
        · obtain ⟨j', hhor, hj'⟩ := (kingCompatible_iff.mp hcompat).1 i hunc
          exact Or.inr ⟨j', hhor, (mem_kExtendRow_last τ.1 S₁ j').mpr hj'⟩
        · exact Or.inl hunc
    · rw [lastRowSignature_apply]
      rcases kingCompatible_iff.mp hcompat with ⟨_, h2, h3⟩
      cases hτ : τ.1 i
      · rw [vertexStateOf_eq_uncovered_iff]
        refine ⟨by simp [mem_kExtendRow_last, hτ], fun w hw hadj ↦ ?_⟩
        have hex : ∃ w ∈ (S : Set _), (kingGraph m (n + 2)).Adj (i, Fin.last (n + 1)) w :=
          ⟨w, hw, hadj⟩
        rw [exists_adj_kingGraph_lastRow_succ_iff, hrest] at hex
        rcases hex with ⟨j, hhor, hocc⟩ | ⟨j, hij, hj⟩
        · rcases h2 j hocc i hhor with h' | h' <;> simp [hτ] at h'
        · rw [mem_kExtendRow_last] at hj
          exact (((isGridSignature_iff_pathGraph τ.1).mp τ.2) i j hij).1 ⟨hτ, hj⟩
      · rw [vertexStateOf_eq_covered_iff]
        refine ⟨by simp [mem_kExtendRow_last, hτ], ?_⟩
        rw [exists_adj_kingGraph_lastRow_succ_iff, hrest]
        rcases h3 i hτ with hocc | ⟨j, hij, hj⟩
        · exact Or.inl hocc
        · exact Or.inr ⟨j, hij, (mem_kExtendRow_last τ.1 S₁ j).mpr hj⟩
      · exact (vertexStateOf_eq_occupied_iff _ _ _).mpr ((mem_kExtendRow_last τ.1 S₁ i).mpr hτ)
  · intro S hS; exact kExtendRow_kRestrictRows_of_sig ((mem_almostDomFinsetsWithSig _ _ _).mp hS).2
  · intro S₁ _; exact kRestrictRows_kExtendRow τ.1 S₁
  · intro S hS
    have hsig := ((mem_almostDomFinsetsWithSig _ _ _).mp hS).2
    conv_lhs => rw [← kExtendRow_kRestrictRows_of_sig hsig, card_kExtendRow]

/-- Matrix power formula for `almostDomPoly` on `kingGraph m (n + 1)`. -/
theorem almostDomPoly_kingGraph_eq_pow (m n : ℕ) (τ : GridSignature m) :
    almostDomPoly (kingGraph m (n + 1)) τ.1 =
      ((kingTransferMatrix m) ^ (n + 1)) τ (gridAllCovered m) := by
  induction n generalizing τ with
  | zero => rw [pow_one]; exact almostDomPoly_kingGraph_one m τ
  | succ k ih =>
    rw [almostDomPoly_kingGraph_succ, pow_succ', Matrix.mul_apply]
    exact Finset.sum_congr rfl fun σ _ ↦ by rw [ih σ]

/-- **Transfer matrix formula for the king graph**: the domination polynomial of `kingGraph m n`
equals the sum over all grid signatures with no uncovered entries of
`((kingTransferMatrix m) ^ n) σ (gridAllCovered m)`. -/
theorem dominationPolynomial_kingGraph_eq_sum_pow (m n : ℕ) :
    (kingGraph m n).dominationPolynomial =
      ∑ σ ∈ Finset.univ.filter (fun σ : GridSignature m ↦ uncCount σ.1 = 0),
        ((kingTransferMatrix m) ^ n) σ (gridAllCovered m) := by
  cases n with
  | zero =>
    rw [dominationPolynomial_of_isEmpty, pow_zero]
    trans ∑ σ ∈ Finset.univ.filter (fun σ : GridSignature m ↦ uncCount σ.1 = 0),
      if σ = gridAllCovered m then (1 : Polynomial ℤ) else 0
    · symm; simp [Finset.sum_ite_eq']
    · exact Finset.sum_congr rfl fun σ _ ↦ by simp [Matrix.one_apply]
  | succ k =>
    rw [dominationPolynomial_kingGraph_eq_sum_almostDomPoly]
    exact Finset.sum_congr rfl fun σ _ ↦ almostDomPoly_kingGraph_eq_pow m k σ

end KingTransferMatrix

/-! ### 2. Vertex-by-Vertex `extend` Algorithm on $(m + 1)$-Entry Frontier Signatures -/

section KingExtendAlgorithm

/-- Occupied branch of the king-graph `extend(φ, c)` subroutine on a frontier signature
`φ : Fin (m + 1) → VertexState`, placing `.occupied` at column `c` and covering uncovered West
(`c - 1`), North (`c + 1`), and North-East (`c + 2`) frontier entries while overwriting the
North-West slot `c`. -/
def extendKingOcc {m : ℕ} (c : Fin m) (φ : Fin (m + 1) → VertexState) :
    Fin (m + 1) → VertexState := fun p ↦
  if p.1 = c.1 then .occupied
  else if (p.1 + 1 = c.1 ∨ p.1 = c.1 + 1 ∨ p.1 = c.1 + 2) ∧ φ p = .uncovered then .covered
  else φ p

lemma extendKingOcc_def {m : ℕ} (c : Fin m) (φ : Fin (m + 1) → VertexState) :
    extendKingOcc c φ = fun p ↦
      if p.1 = c.1 then .occupied
      else if (p.1 + 1 = c.1 ∨ p.1 = c.1 + 1 ∨ p.1 = c.1 + 2) ∧ φ p = .uncovered then .covered
      else φ p := rfl

/-- Unoccupied branch of the king-graph `extend(φ, c)` subroutine on a frontier signature
`φ : Fin (m + 1) → VertexState`. Returns `none` if the retiring North-West slot `φ c` is
`.uncovered` (or at the final column `c + 1 = m` if the North slot `φ (c + 1)` is `.uncovered`),
and otherwise sets index `c` to `.covered` iff at least one of its four frontier neighbors
(West `c - 1`, North-West `c`, North `c + 1`, North-East `c + 2`) is `.occupied`. -/
def extendKingUnocc {m : ℕ} (c : Fin m) (φ : Fin (m + 1) → VertexState) :
    Option (Fin (m + 1) → VertexState) :=
  if φ ⟨c.1, Nat.lt_succ_of_lt c.2⟩ = .uncovered ∨
      (c.1 + 1 = m ∧ φ ⟨c.1 + 1, Nat.succ_lt_succ c.2⟩ = .uncovered) then none
  else some fun p ↦
    if p.1 = c.1 then
      if (∃ _ : 0 < c.1, φ ⟨c.1 - 1, by omega⟩ = .occupied) ∨
          φ ⟨c.1, Nat.lt_succ_of_lt c.2⟩ = .occupied ∨
          φ ⟨c.1 + 1, Nat.succ_lt_succ c.2⟩ = .occupied ∨
          (∃ hne : c.1 + 1 < m, φ ⟨c.1 + 2, Nat.succ_lt_succ hne⟩ = .occupied)
      then .covered else .uncovered
    else φ p

lemma extendKingUnocc_def {m : ℕ} (c : Fin m) (φ : Fin (m + 1) → VertexState) :
    extendKingUnocc c φ =
      if φ ⟨c.1, Nat.lt_succ_of_lt c.2⟩ = .uncovered ∨
          (c.1 + 1 = m ∧ φ ⟨c.1 + 1, Nat.succ_lt_succ c.2⟩ = .uncovered) then none
      else some fun p ↦
        if p.1 = c.1 then
          if (∃ _ : 0 < c.1, φ ⟨c.1 - 1, by omega⟩ = .occupied) ∨
              φ ⟨c.1, Nat.lt_succ_of_lt c.2⟩ = .occupied ∨
              φ ⟨c.1 + 1, Nat.succ_lt_succ c.2⟩ = .occupied ∨
              (∃ hne : c.1 + 1 < m, φ ⟨c.1 + 2, Nat.succ_lt_succ hne⟩ = .occupied)
          then .covered else .uncovered
        else φ p := rfl

private lemma validPair_upgrade_covered {a a' b b' : VertexState} (hab : ValidPair a b)
    (ha : a' = a ∨ (a = .uncovered ∧ a' = .covered))
    (hb : b' = b ∨ (b = .uncovered ∧ b' = .covered)) : ValidPair a' b' := by
  rcases ha with rfl | ⟨rfl, rfl⟩ <;> rcases hb with rfl | ⟨rfl, rfl⟩
  · exact hab
  · exact validPair_covered_right _
  · exact validPair_covered_left _
  · exact validPair_covered_left _

/-- `extendKingOcc` preserves `IsGridSignature` on length-$(m + 1)$ frontier signatures. -/
theorem isGridSignature_extendKingOcc {m : ℕ} (c : Fin m) {φ : Fin (m + 1) → VertexState}
    (hφ : IsGridSignature φ) : IsGridSignature (extendKingOcc c φ) := by
  rw [isGridSignature_iff] at hφ ⊢
  intro i hi
  by_cases hic1 : i.1 + 1 = c.1
  · have hleft : extendKingOcc c φ i ≠ .uncovered := by
      simp only [extendKingOcc_def, show i.1 ≠ c.1 by omega, hic1, true_or, true_and, ↓reduceIte]
      by_cases hu : φ i = .uncovered <;> simp [hu]
    have hright : extendKingOcc c φ ⟨i.1 + 1, hi⟩ = .occupied := by simp [extendKingOcc, hic1]
    rw [hright]; cases hval : extendKingOcc c φ i <;> simp_all
  · by_cases hic : i.1 = c.1
    · have hleft : extendKingOcc c φ i = .occupied := by simp [extendKingOcc, hic]
      have hright : extendKingOcc c φ ⟨i.1 + 1, hi⟩ ≠ .uncovered := by
        rw [extendKingOcc_def]; dsimp only
        split_ifs with h1
        · nofun
        · intro hu; exact h1 ⟨Or.inr (Or.inl (congrArg (· + 1) hic)), hu⟩
      rw [hleft]; cases hval : extendKingOcc c φ ⟨i.1 + 1, hi⟩ <;> simp_all
    · refine validPair_upgrade_covered (hφ i hi) ?_ ?_
      · simp only [extendKingOcc, hic, ↓reduceIte]
        split_ifs with h
        · exact Or.inr ⟨h.2, rfl⟩
        · exact Or.inl rfl
      · simp only [extendKingOcc, hic1, ↓reduceIte]
        split_ifs with h
        · exact Or.inr ⟨h.2, rfl⟩
        · exact Or.inl rfl

/-- `extendKingUnocc` preserves `IsGridSignature` on length-$(m + 1)$ frontier signatures. -/
theorem isGridSignature_extendKingUnocc {m : ℕ} (c : Fin m) {φ φ' : Fin (m + 1) → VertexState}
    (hφ : IsGridSignature φ) (hext : extendKingUnocc c φ = some φ') : IsGridSignature φ' := by
  rw [extendKingUnocc_def] at hext
  by_cases hbad : φ ⟨c.1, Nat.lt_succ_of_lt c.2⟩ = .uncovered ∨
      (c.1 + 1 = m ∧ φ ⟨c.1 + 1, Nat.succ_lt_succ c.2⟩ = .uncovered)
  · simp [hbad] at hext
  · simp only [hbad, ↓reduceIte, Option.some.injEq] at hext
    subst hext
    rw [isGridSignature_iff] at hφ ⊢
    intro i hi; dsimp only
    by_cases hic1 : i.1 + 1 = c.1
    · simp only [show i.1 ≠ c.1 by omega, hic1, ↓reduceIte]
      split_ifs with hcov
      · exact validPair_covered_right _
      · have hno : φ i ≠ .occupied := fun hocc ↦ by
          have hcpos : 0 < c.1 := by omega
          have hieq : (⟨c.1 - 1, by omega⟩ : Fin (m + 1)) = i := Fin.ext (by dsimp only; omega)
          exact hcov (Or.inl ⟨hcpos, by rw [hieq]; exact hocc⟩)
        cases hval : φ i <;> simp_all
    · by_cases hic : i.1 = c.1
      · simp only [hic, show c.1 + 1 ≠ c.1 by omega, ↓reduceIte]
        split_ifs with hcov
        · exact validPair_covered_left _
        · have hno : φ ⟨i.1 + 1, hi⟩ ≠ .occupied := fun hocc ↦ by
            have hieq : (⟨c.1 + 1, Nat.succ_lt_succ c.2⟩ : Fin (m + 1)) = ⟨i.1 + 1, hi⟩ :=
              Fin.ext (by dsimp only; omega)
            exact hcov (Or.inr (Or.inr (Or.inl (by rw [hieq]; exact hocc))))
          cases hval : φ ⟨i.1 + 1, hi⟩ <;> simp_all
      · simp only [hic, hic1, ↓reduceIte]; exact hφ i hi

/-- The active frontier signature subtype `GridSignature (m + 1)` has cardinality $a(m + 1)$. -/
theorem card_kingFrontier_gridSignature (m : ℕ) :
    (Finset.univ.filter (@IsGridSignature (m + 1))).card = Fintype.card (GridSignature (m + 1)) :=
  (Fintype.card_subtype IsGridSignature).symm

/-- Single-column transfer step on length-$(m + 1)$ king frontier signatures at column `c`. -/
noncomputable def stepKingCol {m : ℕ} (c : Fin m)
    (state : (Fin (m + 1) → VertexState) → Polynomial ℤ) :
    (Fin (m + 1) → VertexState) → Polynomial ℤ := fun ψ ↦
  (∑ φ ∈ Finset.univ.filter (fun φ ↦ extendKingUnocc c φ = some ψ), state φ) +
    Polynomial.X * ∑ φ ∈ Finset.univ.filter (fun φ ↦ extendKingOcc c φ = ψ), state φ

/-- Iterating `stepKingCol` across columns `0, ..., k - 1`. -/
noncomputable def stepKingPrefix (m : ℕ) :
    ℕ → ((Fin (m + 1) → VertexState) → Polynomial ℤ) → (Fin (m + 1) → VertexState) → Polynomial ℤ
  | 0, state => state
  | k + 1, state =>
      if hk : k < m then stepKingCol ⟨k, hk⟩ (stepKingPrefix m k state)
      else stepKingPrefix m k state

/-- Every intermediate column `0 ≤ k` of `stepKingPrefix m k` keeps its support inside
`IsGridSignature` on `Fin (m + 1) → VertexState` (at most $a(m + 1)$ signatures). -/
theorem stepKingPrefix_support {m : ℕ} (k : ℕ)
    (state : (Fin (m + 1) → VertexState) → Polynomial ℤ)
    (hsupp : ∀ φ, ¬ IsGridSignature φ → state φ = 0)
    (ψ : Fin (m + 1) → VertexState) (hψ : ¬ IsGridSignature ψ) :
    stepKingPrefix m k state ψ = 0 := by
  induction k generalizing ψ with
  | zero => exact hsupp ψ hψ
  | succ k ih =>
    rw [stepKingPrefix]; split_ifs with hk
    · rw [stepKingCol]
      have h1 : (∑ φ ∈ Finset.univ.filter (fun φ ↦ extendKingUnocc ⟨k, hk⟩ φ = some ψ),
          stepKingPrefix m k state φ) = 0 :=
        Finset.sum_eq_zero fun φ hφ ↦ ih φ fun hg ↦
          hψ (isGridSignature_extendKingUnocc ⟨k, hk⟩ hg (Finset.mem_filter.mp hφ).2)
      have h2 : (∑ φ ∈ Finset.univ.filter (fun φ ↦ extendKingOcc ⟨k, hk⟩ φ = ψ),
          stepKingPrefix m k state φ) = 0 :=
        Finset.sum_eq_zero fun φ hφ ↦ ih φ fun hg ↦
          hψ ((Finset.mem_filter.mp hφ).2 ▸ isGridSignature_extendKingOcc ⟨k, hk⟩ hg)
      rw [h1, h2, mul_zero, add_zero]
    · exact ih ψ hψ

private noncomputable def kingLiftRow {m : ℕ} (state : (Fin m → VertexState) → Polynomial ℤ) :
    (Fin (m + 1) → VertexState) → Polynomial ℤ := fun φ ↦
  if φ 0 = .covered then state (fun i : Fin m ↦ φ i.succ) else 0

private noncomputable def kingProjectRow {m : ℕ}
    (f : (Fin (m + 1) → VertexState) → Polynomial ℤ) :
    (Fin m → VertexState) → Polynomial ℤ := fun τ ↦
  ∑ s : VertexState, f (Fin.snoc τ s)

/-- Full row-completion operator for the king graph `K_{m × n}`, lifting a length-`m` row state to
a length-`(m + 1)` frontier with initial dummy NW slot `.covered`, running `m` column `extend`
steps, and projecting back onto the `m` entries of the completed row. -/
noncomputable def stepKingRow (m : ℕ) (state : (Fin m → VertexState) → Polynomial ℤ) :
    (Fin m → VertexState) → Polynomial ℤ := fun τ ↦
  ∑ s : VertexState,
    stepKingPrefix m m
      (fun φ ↦ if φ 0 = .covered then state (fun i : Fin m ↦ φ i.succ) else 0)
      (Fin.snoc τ s)

private lemma stepKingRow_def (m : ℕ) (state : (Fin m → VertexState) → Polynomial ℤ) :
    stepKingRow m state = kingProjectRow (stepKingPrefix m m (kingLiftRow state)) := rfl

private lemma stepKingCol_linear {m : ℕ} {ι : Type*} [Fintype ι] (c : Fin m)
    (f : ι → (Fin (m + 1) → VertexState) → Polynomial ℤ) (a : ι → Polynomial ℤ)
    (ψ : Fin (m + 1) → VertexState) :
    stepKingCol c (fun φ ↦ ∑ i : ι, f i φ * a i) ψ = ∑ i : ι, stepKingCol c (f i) ψ * a i := by
  simp only [stepKingCol, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ.filter _), Finset.sum_comm (s := Finset.univ.filter _),
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [add_mul, Finset.sum_mul, mul_assoc]

private lemma stepKingPrefix_linear {m : ℕ} {ι : Type*} [Fintype ι] (k : ℕ)
    (f : ι → (Fin (m + 1) → VertexState) → Polynomial ℤ) (a : ι → Polynomial ℤ)
    (ψ : Fin (m + 1) → VertexState) :
    stepKingPrefix m k (fun φ ↦ ∑ i : ι, f i φ * a i) ψ =
      ∑ i : ι, stepKingPrefix m k (f i) ψ * a i := by
  induction k generalizing ψ with
  | zero => rfl
  | succ k ih =>
    dsimp only [stepKingPrefix]; split_ifs
    · rw [show stepKingPrefix m k (fun φ ↦ ∑ i, f i φ * a i) =
          fun φ ↦ ∑ i, stepKingPrefix m k (f i) φ * a i from funext ih, stepKingCol_linear]
    · exact ih ψ

private def kFrontState {m : ℕ} (k : ℕ) (hk : k ≤ m) (σ : Fin m → VertexState)
    (R : Finset (Fin m)) : Fin (m + 1) → VertexState := fun p ↦
  if hp : p.1 < k then
    let i : Fin m := ⟨p.1, lt_of_lt_of_le hp hk⟩
    if i ∈ R then .occupied
    else if (∃ j : Fin m, kingHorizOrSelf m i j ∧ σ j = .occupied) ∨
        (∃ j ∈ R, (pathGraph m).Adj i j) then .covered
    else .uncovered
  else if hp0 : p.1 = 0 then .covered
  else
    let i : Fin m := ⟨p.1 - 1, by have := p.2; omega⟩
    if σ i = .uncovered ∧ ∃ j ∈ R, kingHorizOrSelf m i j then .covered else σ i

private def kValidR (m k : ℕ) (σ : Fin m → VertexState) : Finset (Finset (Fin m)) :=
  Finset.univ.filter fun R : Finset (Fin m) ↦
    (∀ i ∈ R, i.1 < k) ∧
      (∀ i : Fin m, (i.1 + 1 < k ∨ (k = m ∧ i.1 < m)) → σ i = .uncovered →
        ∃ j ∈ R, kingHorizOrSelf m i j)

private lemma kFrontState_zero {m : ℕ} (σ : Fin m → VertexState) :
    kFrontState 0 (Nat.zero_le m) σ ∅ = Fin.cons .covered σ := by
  ext p; cases p using Fin.cases with
  | zero => simp [kFrontState]
  | succ i => simp [kFrontState]

private lemma extendKingOcc_kFrontState {m : ℕ} {k : ℕ} (hk : k < m) (σ : Fin m → VertexState)
    (R : Finset (Fin m)) :
    extendKingOcc ⟨k, hk⟩ (kFrontState k (le_of_lt hk) σ R) =
      kFrontState (k + 1) hk σ (insert ⟨k, hk⟩ R) := by
  ext p
  by_cases hpc : p.1 = k
  · simp [extendKingOcc, kFrontState, hpc]
  · by_cases hplt : p.1 < k
    · have hp1 : p.1 < k + 1 := by omega
      simp only [extendKingOcc, hpc, ↓reduceIte, kFrontState, hplt, hp1, ↓reduceDIte,
        show p.1 ≠ k + 1 by omega, show p.1 ≠ k + 2 by omega, or_false]
      by_cases hiR : (⟨p.1, lt_of_lt_of_le hplt (le_of_lt hk)⟩ : Fin m) ∈ R
      · have hins : (⟨p.1, lt_of_lt_of_le hp1 hk⟩ : Fin m) ∈ insert ⟨k, hk⟩ R :=
          Finset.mem_insert_of_mem hiR
        simp only [hiR, hins, ↓reduceIte, reduceCtorEq, and_false]
      · have hnins : (⟨p.1, lt_of_lt_of_le hp1 hk⟩ : Fin m) ∉ insert ⟨k, hk⟩ R := by
          simp [Fin.ext_iff, hpc, hiR]
        simp only [hiR, hnins, ↓reduceIte]
        have hadj_c : (pathGraph m).Adj ⟨p.1, lt_of_lt_of_le hp1 hk⟩ ⟨k, hk⟩ ↔ p.1 + 1 = k := by
          rw [pathGraph_adj]; dsimp only; omega
        by_cases hP :
            (∃ j : Fin m, kingHorizOrSelf m ⟨p.1, lt_of_lt_of_le hp1 hk⟩ j ∧ σ j = .occupied) ∨
            ∃ j ∈ R, (pathGraph m).Adj ⟨p.1, lt_of_lt_of_le hp1 hk⟩ j
        · have hQ :
              (∃ j : Fin m, kingHorizOrSelf m ⟨p.1, lt_of_lt_of_le hp1 hk⟩ j ∧ σ j = .occupied) ∨
              ∃ j ∈ insert ⟨k, hk⟩ R, (pathGraph m).Adj ⟨p.1, lt_of_lt_of_le hp1 hk⟩ j :=
            hP.imp id fun ⟨j, hj, ha⟩ ↦ ⟨j, Finset.mem_insert_of_mem hj, ha⟩
          simp only [hP, hQ, ↓reduceIte, reduceCtorEq, and_false]
        · have hQ_iff :
              ((∃ j : Fin m, kingHorizOrSelf m ⟨p.1, lt_of_lt_of_le hp1 hk⟩ j ∧ σ j = .occupied) ∨
                ∃ j ∈ insert ⟨k, hk⟩ R, (pathGraph m).Adj ⟨p.1, lt_of_lt_of_le hp1 hk⟩ j) ↔
              p.1 + 1 = k := by
            refine ⟨fun h ↦ ?_,
              fun hp1k ↦ Or.inr ⟨⟨k, hk⟩, Finset.mem_insert_self _ _, hadj_c.mpr hp1k⟩⟩
            rcases h with h1 | ⟨j, hj, ha⟩
            · exact absurd (Or.inl h1) hP
            · rcases Finset.mem_insert.mp hj with rfl | hjR
              · exact hadj_c.mp ha
              · exact absurd (Or.inr ⟨j, hjR, ha⟩) hP
          simp only [hP, hQ_iff, ↓reduceIte, and_true]
    · have hp0 : p.1 ≠ 0 := by omega
      have hhor_c : kingHorizOrSelf m ⟨p.1 - 1, by have := p.2; omega⟩ ⟨k, hk⟩ ↔
          (p.1 = k + 1 ∨ p.1 = k + 2) := by
        rw [kingHorizOrSelf_iff, Fin.ext_iff, pathGraph_adj]; dsimp only; omega
      simp only [extendKingOcc, hpc, ↓reduceIte, kFrontState, hplt,
        show ¬ p.1 < k + 1 by omega, hp0, ↓reduceDIte, show p.1 + 1 ≠ k by omega, false_or]
      by_cases hσu : σ ⟨p.1 - 1, by have := p.2; omega⟩ = .uncovered
      · by_cases hex : ∃ j ∈ R, kingHorizOrSelf m ⟨p.1 - 1, by have := p.2; omega⟩ j
        · have hex' :
              ∃ j ∈ insert ⟨k, hk⟩ R, kingHorizOrSelf m ⟨p.1 - 1, by have := p.2; omega⟩ j :=
            let ⟨j, hj, hh⟩ := hex; ⟨j, Finset.mem_insert_of_mem hj, hh⟩
          simp only [hσu, hex, hex', and_self, ↓reduceIte, reduceCtorEq, and_false]
        · have hins :
              (∃ j ∈ insert ⟨k, hk⟩ R, kingHorizOrSelf m ⟨p.1 - 1, by have := p.2; omega⟩ j) ↔
              (p.1 = k + 1 ∨ p.1 = k + 2) :=
            ⟨fun ⟨j, hj, hh⟩ ↦ (Finset.mem_insert.mp hj).elim (fun hjc ↦ hhor_c.mp (hjc ▸ hh))
              (fun hjR ↦ absurd ⟨j, hjR, hh⟩ hex),
             fun h12 ↦ ⟨⟨k, hk⟩, Finset.mem_insert_self _ _, hhor_c.mpr h12⟩⟩
          simp only [hσu, hex, hins, true_and, and_false, ↓reduceIte, and_true]
      · simp only [hσu, false_and, and_false, ↓reduceIte]

private lemma extendKingUnocc_kFrontState {m : ℕ} {k : ℕ} (hk : k < m) (σ : Fin m → VertexState)
    {R : Finset (Fin m)} (hR : ∀ i ∈ R, i.1 < k) :
    (extendKingUnocc ⟨k, hk⟩ (kFrontState k (le_of_lt hk) σ R) = none ↔
      (∃ hk0 : 0 < k, σ ⟨k - 1, by omega⟩ = .uncovered ∧
        ¬ ∃ j ∈ R, kingHorizOrSelf m ⟨k - 1, by omega⟩ j) ∨
      (k + 1 = m ∧ σ ⟨k, hk⟩ = .uncovered ∧
        ¬ ∃ j ∈ R, kingHorizOrSelf m ⟨k, hk⟩ j)) ∧
    (∀ _ : ¬ ((∃ hk0 : 0 < k, σ ⟨k - 1, by omega⟩ = .uncovered ∧
        ¬ ∃ j ∈ R, kingHorizOrSelf m ⟨k - 1, by omega⟩ j) ∨
        (k + 1 = m ∧ σ ⟨k, hk⟩ = .uncovered ∧
          ¬ ∃ j ∈ R, kingHorizOrSelf m ⟨k, hk⟩ j)),
      extendKingUnocc ⟨k, hk⟩ (kFrontState k (le_of_lt hk) σ R) =
        some (kFrontState (k + 1) hk σ R)) := by
  set φ := kFrontState k (le_of_lt hk) σ R with hφ_def
  clear_value φ
  have hφk_unc : φ ⟨k, Nat.lt_succ_of_lt hk⟩ = .uncovered ↔
      ∃ hk0 : 0 < k, σ ⟨k - 1, by omega⟩ = .uncovered ∧
        ¬ ∃ j ∈ R, kingHorizOrSelf m ⟨k - 1, by omega⟩ j := by
    rw [hφ_def]
    by_cases hk0 : k = 0
    · subst hk0; simp [kFrontState]
    · have hkpos : 0 < k := by omega
      simp only [kFrontState, lt_irrefl, hk0, ↓reduceDIte, hkpos, exists_true_left]
      split_ifs with h
      · exact ⟨nofun, fun ⟨_, hno⟩ ↦ absurd h.2 hno⟩
      · exact ⟨fun hu ↦ ⟨hu, fun hex ↦ h ⟨hu, hex⟩⟩, And.left⟩
  have hφk1_unc : φ ⟨k + 1, Nat.succ_lt_succ hk⟩ = .uncovered ↔
      σ ⟨k, hk⟩ = .uncovered ∧ ¬ ∃ j ∈ R, kingHorizOrSelf m ⟨k, hk⟩ j := by
    rw [hφ_def]
    simp only [kFrontState, show ¬ k + 1 < k by omega, show k + 1 ≠ 0 by omega, ↓reduceDIte,
      Nat.add_sub_cancel]
    split_ifs with h
    · exact ⟨nofun, fun ⟨_, hno⟩ ↦ absurd h.2 hno⟩
    · exact ⟨fun hu ↦ ⟨hu, fun hex ↦ h ⟨hu, hex⟩⟩, And.left⟩
  have hcond_iff : (φ ⟨k, Nat.lt_succ_of_lt hk⟩ = .uncovered ∨
      (k + 1 = m ∧ φ ⟨k + 1, Nat.succ_lt_succ hk⟩ = .uncovered)) ↔
      ((∃ hk0 : 0 < k, σ ⟨k - 1, by omega⟩ = .uncovered ∧
        ¬ ∃ j ∈ R, kingHorizOrSelf m ⟨k - 1, by omega⟩ j) ∨
      (k + 1 = m ∧ σ ⟨k, hk⟩ = .uncovered ∧
        ¬ ∃ j ∈ R, kingHorizOrSelf m ⟨k, hk⟩ j)) := by
    rw [hφk_unc, hφk1_unc]
  refine ⟨by rw [extendKingUnocc_def, ← hcond_iff]; split_ifs with h <;> simp [h], fun hbad ↦ ?_⟩
  have hnc := mt hcond_iff.mp hbad
  rw [extendKingUnocc_def]; simp only [hnc, ↓reduceIte, Option.some.injEq]
  ext p
  by_cases hpc : p.1 = k
  · have hp_eq : p = ⟨k, Nat.lt_succ_of_lt hk⟩ := Fin.ext hpc
    subst hp_eq
    have hcR : (⟨k, hk⟩ : Fin m) ∉ R := fun hm ↦ Nat.lt_irrefl k (hR _ hm)
    have hW : (∃ _ : 0 < k, φ ⟨k - 1, by omega⟩ = .occupied) ↔
        ∃ j ∈ R, (pathGraph m).Adj ⟨k, hk⟩ j := by
      constructor
      · rintro ⟨hk0, hocc⟩
        rw [hφ_def] at hocc
        simp only [kFrontState, show k - 1 < k by omega, ↓reduceDIte] at hocc
        split_ifs at hocc with hmR
        exact ⟨⟨k - 1, by omega⟩, hmR, pathGraph_adj.mpr (Or.inr (by dsimp only; omega))⟩
      · rintro ⟨j, hjR, hadj⟩
        have hjl := hR j hjR
        rw [pathGraph_adj] at hadj; dsimp only at hadj
        have hkpos : 0 < k := by omega
        have hjeq : j = ⟨k - 1, Nat.sub_lt_of_lt hk⟩ := Fin.ext (by dsimp only; omega)
        rw [hjeq] at hjR
        exact ⟨hkpos, by rw [hφ_def]; simp [kFrontState, show k - 1 < k by omega, hjR]⟩
    have hNW : φ ⟨k, Nat.lt_succ_of_lt hk⟩ = .occupied ↔
        ∃ hk0 : 0 < k, σ ⟨k - 1, by omega⟩ = .occupied := by
      rw [hφ_def]
      by_cases hk0 : k = 0
      · subst hk0; simp [kFrontState]
      · have hkpos : 0 < k := by omega
        simp only [kFrontState, lt_irrefl, hk0, ↓reduceDIte, hkpos, exists_true_left]
        split_ifs with h
        · simp [h.1]
        · rfl
    have hN : φ ⟨k + 1, Nat.succ_lt_succ hk⟩ = .occupied ↔ σ ⟨k, hk⟩ = .occupied := by
      rw [hφ_def]
      simp only [kFrontState, show ¬ k + 1 < k by omega, show k + 1 ≠ 0 by omega, ↓reduceDIte,
        Nat.add_sub_cancel]
      split_ifs with h
      · simp [h.1]
      · rfl
    have hNE : (∃ hne : k + 1 < m, φ ⟨k + 2, Nat.succ_lt_succ hne⟩ = .occupied) ↔
        ∃ hne : k + 1 < m, σ ⟨k + 1, hne⟩ = .occupied := by
      refine exists_congr fun hne ↦ ?_
      rw [hφ_def]
      simp only [kFrontState, show ¬ k + 2 < k by omega, show k + 2 ≠ 0 by omega, ↓reduceDIte,
        show k + 2 - 1 = k + 1 by omega]
      split_ifs with h
      · simp [h.1]
      · rfl
    have hhor_σ : ((∃ hk0 : 0 < k, σ ⟨k - 1, by omega⟩ = .occupied) ∨ σ ⟨k, hk⟩ = .occupied ∨
        (∃ hne : k + 1 < m, σ ⟨k + 1, hne⟩ = .occupied)) ↔
        ∃ j : Fin m, kingHorizOrSelf m ⟨k, hk⟩ j ∧ σ j = .occupied := by
      constructor
      · rintro (⟨hk0, h⟩ | h | ⟨hne, h⟩)
        · exact ⟨⟨k - 1, by omega⟩, Or.inr (pathGraph_adj.mpr (Or.inr (by dsimp only; omega))), h⟩
        · exact ⟨⟨k, hk⟩, Or.inl rfl, h⟩
        · exact ⟨⟨k + 1, hne⟩, Or.inr (pathGraph_adj.mpr (Or.inl rfl)), h⟩
      · rintro ⟨j, hhor, hj⟩
        rcases hhor with rfl | hadj
        · exact Or.inr (Or.inl hj)
        · rw [pathGraph_adj] at hadj; dsimp only at hadj
          rcases hadj with h1 | h2
          · have hne : k + 1 < m := h1.symm ▸ j.2
            have hjeq : (⟨k + 1, hne⟩ : Fin m) = j := Fin.ext h1
            exact Or.inr (Or.inr ⟨hne, by rw [hjeq]; exact hj⟩)
          · have hk0 : 0 < k := by omega
            have hjeq : (⟨k - 1, Nat.sub_lt_of_lt hk⟩ : Fin m) = j :=
              Fin.ext (by dsimp only; omega)
            exact Or.inl ⟨hk0, by rw [hjeq]; exact hj⟩
    have h4_iff : ((∃ _ : 0 < k, φ ⟨k - 1, by omega⟩ = .occupied) ∨
        φ ⟨k, Nat.lt_succ_of_lt hk⟩ = .occupied ∨
        φ ⟨k + 1, Nat.succ_lt_succ hk⟩ = .occupied ∨
        (∃ hne : k + 1 < m, φ ⟨k + 2, Nat.succ_lt_succ hne⟩ = .occupied)) ↔
        ((∃ j : Fin m, kingHorizOrSelf m ⟨k, hk⟩ j ∧ σ j = .occupied) ∨
          ∃ j ∈ R, (pathGraph m).Adj ⟨k, hk⟩ j) := by
      constructor
      · rintro (h | h | h | h)
        · exact Or.inr (hW.mp h)
        · exact Or.inl (hhor_σ.mp (Or.inl (hNW.mp h)))
        · exact Or.inl (hhor_σ.mp (Or.inr (Or.inl (hN.mp h))))
        · exact Or.inl (hhor_σ.mp (Or.inr (Or.inr (hNE.mp h))))
      · rintro (h | h)
        · rcases hhor_σ.mpr h with h1 | h2 | h3
          · exact Or.inr (Or.inl (hNW.mpr h1))
          · exact Or.inr (Or.inr (Or.inl (hN.mpr h2)))
          · exact Or.inr (Or.inr (Or.inr (hNE.mpr h3)))
        · exact Or.inl (hW.mpr h)
    simp only [↓reduceIte, kFrontState, Nat.lt_succ_self, ↓reduceDIte, hcR, h4_iff]
  · rw [hφ_def]
    simp only [hpc, ↓reduceIte, kFrontState]
    by_cases hplt : p.1 < k
    · have hp1 : p.1 < k + 1 := by omega
      simp [hplt, hp1]
    · have hp1 : ¬ p.1 < k + 1 := by omega
      simp [hplt, hp1]

private lemma kSum_filter_comm {α β : Type*} [Fintype α] [DecidableEq α]
    (V : Finset β) (f : α → Prop) [DecidablePred f] (g : β → α) (w : β → Polynomial ℤ) :
    (∑ s ∈ Finset.univ.filter f, ∑ R ∈ V, if g R = s then w R else 0) =
      ∑ R ∈ V, if f (g R) then w R else 0 := by
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun R _ ↦ ?_
  rw [Finset.sum_filter, Finset.sum_eq_single (g R)]
  · simp
  · intro s _ hne; simp [Ne.symm hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma stepKingPrefix_basis_eq {m : ℕ} (σ : Fin m → VertexState) (k : ℕ) (hk : k ≤ m)
    (ψ : Fin (m + 1) → VertexState) :
    stepKingPrefix m k (fun φ ↦ if φ = Fin.cons .covered σ then 1 else 0) ψ =
      ∑ R ∈ kValidR m k σ, if kFrontState k hk σ R = ψ then Polynomial.X ^ R.card else 0 := by
  classical
  induction k generalizing ψ with
  | zero =>
    have hv0 : kValidR m 0 σ = {∅} := by
      ext R; simp only [kValidR, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun ⟨h1, _⟩ ↦ Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦ by
        have := h1 i hi; omega, fun h ↦ h ▸ ⟨fun _ hi ↦ by simp at hi, fun i hi _ ↦ by omega⟩⟩
    rw [stepKingPrefix, hv0, Finset.sum_singleton, kFrontState_zero, Finset.card_empty, pow_zero]
    simp [eq_comm]
  | succ k ih =>
    have hk' : k < m := hk; let c : Fin m := ⟨k, hk'⟩
    have hstep : stepKingPrefix m (k + 1) (fun φ ↦ if φ = Fin.cons .covered σ then 1 else 0) ψ =
        (∑ R ∈ kValidR m k σ,
          if extendKingUnocc c (kFrontState k (le_of_lt hk') σ R) = some ψ then
            (Polynomial.X : Polynomial ℤ) ^ R.card else 0) +
        (∑ R ∈ kValidR m k σ,
          if extendKingOcc c (kFrontState k (le_of_lt hk') σ R) = ψ then
            (Polynomial.X : Polynomial ℤ) ^ (R.card + 1) else 0) := by
      dsimp only [stepKingPrefix]; split_ifs
      rw [stepKingCol]
      have ih' := ih (le_of_lt hk')
      simp_rw [ih']; congr 1
      · exact kSum_filter_comm (kValidR m k σ) (fun φ ↦ extendKingUnocc c φ = some ψ)
          (kFrontState k (le_of_lt hk') σ) (fun R ↦ Polynomial.X ^ R.card)
      · simp_rw [Finset.mul_sum]
        have heq : (∑ φ ∈ Finset.univ.filter (fun φ ↦ extendKingOcc c φ = ψ),
            ∑ R ∈ kValidR m k σ, (Polynomial.X : Polynomial ℤ) *
              if kFrontState k (le_of_lt hk') σ R = φ then Polynomial.X ^ R.card else 0) =
            ∑ φ ∈ Finset.univ.filter (fun φ ↦ extendKingOcc c φ = ψ),
            ∑ R ∈ kValidR m k σ,
              if kFrontState k (le_of_lt hk') σ R = φ then
                (Polynomial.X : Polynomial ℤ) ^ (R.card + 1) else 0 :=
          Finset.sum_congr rfl fun φ _ ↦ Finset.sum_congr rfl fun R _ ↦ by
            split_ifs <;> simp [pow_succ']
        rw [heq]; exact kSum_filter_comm (kValidR m k σ) (fun φ ↦ extendKingOcc c φ = ψ)
          (kFrontState k (le_of_lt hk') σ) (fun R ↦ Polynomial.X ^ (R.card + 1))
    rw [hstep]
    have hocc_bij : (∑ R ∈ kValidR m k σ,
        if extendKingOcc c (kFrontState k (le_of_lt hk') σ R) = ψ then
          (Polynomial.X : Polynomial ℤ) ^ (R.card + 1) else 0) =
        ∑ R' ∈ (kValidR m (k + 1) σ).filter (c ∈ ·),
          if kFrontState (k + 1) hk' σ R' = ψ then Polynomial.X ^ R'.card else 0 := by
      refine Finset.sum_bij (fun R _ ↦ insert c R) ?_ ?_ ?_ ?_
      · intro R hR; obtain ⟨hR1, hR2⟩ := (Finset.mem_filter.mp hR).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨fun i hi ↦ (Finset.mem_insert.mp hi).elim
              (fun heq ↦ by subst heq; exact Nat.lt_succ_self k)
              (fun hm ↦ Nat.lt_succ_of_lt (hR1 i hm)),
           fun i hi hu ↦ ?_⟩⟩, Finset.mem_insert_self _ _⟩
        by_cases hilt : i.1 + 1 < k
        · obtain ⟨j, hj, hh⟩ := hR2 i (Or.inl hilt) hu
          exact ⟨j, Finset.mem_insert_of_mem hj, hh⟩
        · refine ⟨c, Finset.mem_insert_self _ _, ?_⟩
          by_cases hic : i = c
          · exact Or.inl hic
          · refine Or.inr (pathGraph_adj.mpr ?_)
            have hne : i.1 ≠ k := fun h ↦ hic (Fin.ext h)
            dsimp only [c]; omega
      · intro R₁ hR₁ R₂ hR₂ heq
        exact Finset.erase_insert (fun hm ↦ Nat.lt_irrefl k ((Finset.mem_filter.mp hR₁).2.1 c hm)) ▸
          Finset.erase_insert (fun hm ↦ Nat.lt_irrefl k ((Finset.mem_filter.mp hR₂).2.1 c hm)) ▸
          congrArg (·.erase c) heq
      · intro R' hR'; rcases Finset.mem_filter.mp hR' with ⟨hR'v, hcR'⟩
        obtain ⟨hR'1, hR'2⟩ := (Finset.mem_filter.mp hR'v).2
        refine ⟨R'.erase c, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (fun i hi ↦ by
            have hm := Finset.mem_erase.mp hi
            have hne : i.1 ≠ k := fun h ↦ hm.1 (Fin.ext h)
            exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (hR'1 i hm.2)) hne),
          fun i hi hu ↦ ?_⟩, Finset.insert_erase hcR'⟩
        have hi' : i.1 + 1 < k := hi.elim id (by omega)
        obtain ⟨j, hj, hh⟩ := hR'2 i (Or.inl (Nat.lt_succ_of_lt hi')) hu
        refine ⟨j, Finset.mem_erase.mpr ⟨fun hjc ↦ ?_, hj⟩, hh⟩
        subst hjc; rcases hh with rfl | hadj
        · dsimp only [c] at hi'; omega
        · rw [pathGraph_adj] at hadj; dsimp only [c] at hadj; omega
      · intro R hR; have hR1 := (Finset.mem_filter.mp hR).2.1
        rw [extendKingOcc_kFrontState hk' σ R,
          Finset.card_insert_of_notMem fun hm ↦ Nat.lt_irrefl k (hR1 c hm)]
    have hunocc_eq : (∑ R ∈ kValidR m k σ,
        if extendKingUnocc c (kFrontState k (le_of_lt hk') σ R) = some ψ then
          (Polynomial.X : Polynomial ℤ) ^ R.card else 0) =
        ∑ R' ∈ (kValidR m (k + 1) σ).filter (c ∉ ·),
          if kFrontState (k + 1) hk' σ R' = ψ then Polynomial.X ^ R'.card else 0 := by
      have hsub : (kValidR m (k + 1) σ).filter (c ∉ ·) ⊆ kValidR m k σ := fun R hR ↦ by
        rcases Finset.mem_filter.mp hR with ⟨hRv, hcR⟩
        obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hRv).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi ↦ ?_, fun i hi hu ↦ ?_⟩
        · have hne : i.1 ≠ k := fun h ↦ hcR ((Fin.ext h : i = c) ▸ hi)
          have := h1 i hi; omega
        · exact h2 i (Or.inl (Nat.lt_succ_of_lt (hi.elim id (by omega)))) hu
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun R hR ↦ ?_
        rcases Finset.mem_filter.mp hR with ⟨hRv, hcR⟩
        obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hRv).2
        have hR_lt : ∀ i ∈ R, i.1 < k := fun i hi ↦ by
          have hne : i.1 ≠ k := fun h ↦ hcR ((Fin.ext h : i = c) ▸ hi)
          have := h1 i hi; omega
        have hok : ¬ ((∃ hk0 : 0 < k, σ ⟨k - 1, by omega⟩ = .uncovered ∧
            ¬ ∃ j ∈ R, kingHorizOrSelf m ⟨k - 1, by omega⟩ j) ∨
            (k + 1 = m ∧ σ ⟨k, hk'⟩ = .uncovered ∧
              ¬ ∃ j ∈ R, kingHorizOrSelf m ⟨k, hk'⟩ j)) := by
          rintro (⟨hk0, hu, hno⟩ | ⟨hkm, hu, hno⟩)
          · exact hno (h2 ⟨k - 1, by omega⟩ (Or.inl (by dsimp only; omega)) hu)
          · exact hno (h2 ⟨k, hk'⟩ (Or.inr ⟨hkm, hk'⟩) hu)
        rw [(extendKingUnocc_kFrontState hk' σ hR_lt).2 hok]
        simp only [Option.some.injEq]
      · intro R hRk hnot
        have hR_lt := (Finset.mem_filter.mp hRk).2.1
        have hR_cov := (Finset.mem_filter.mp hRk).2.2
        have hcR : c ∉ R := fun hm ↦ Nat.lt_irrefl k (hR_lt c hm)
        have hbad : (∃ hk0 : 0 < k, σ ⟨k - 1, by omega⟩ = .uncovered ∧
            ¬ ∃ j ∈ R, kingHorizOrSelf m ⟨k - 1, by omega⟩ j) ∨
            (k + 1 = m ∧ σ ⟨k, hk'⟩ = .uncovered ∧
              ¬ ∃ j ∈ R, kingHorizOrSelf m ⟨k, hk'⟩ j) := by
          by_contra hok; push Not at hok
          refine hnot (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun i hi ↦ Nat.lt_succ_of_lt (hR_lt i hi), fun i hi hu ↦ ?_⟩, hcR⟩)
          rcases hi with hi1 | ⟨hkm, him⟩
          · by_cases hilt : i.1 + 1 < k
            · exact hR_cov i (Or.inl hilt) hu
            · have hk0 : 0 < k := by omega
              have hik1 : i = ⟨k - 1, Nat.sub_lt_of_lt hk'⟩ := Fin.ext (by dsimp only; omega)
              rw [hik1] at hu ⊢; exact hok.1 hk0 hu
          · by_cases hilt : i.1 + 1 < k
            · exact hR_cov i (Or.inl hilt) hu
            · by_cases hik : i.1 = k
              · have hieq : i = ⟨k, hk'⟩ := Fin.ext hik
                rw [hieq] at hu ⊢; exact hok.2 hkm hu
              · have hk0 : 0 < k := by omega
                have hik1 : i = ⟨k - 1, Nat.sub_lt_of_lt hk'⟩ := Fin.ext (by dsimp only; omega)
                rw [hik1] at hu ⊢; exact hok.1 hk0 hu
        rw [(extendKingUnocc_kFrontState hk' σ hR_lt).1.mpr hbad]; simp
    rw [hunocc_eq, hocc_bij, add_comm, Finset.sum_filter_add_sum_filter_not]

private lemma stepKingRow_basis_eq {m : ℕ} (σ τ : Fin m → VertexState) :
    kingProjectRow
        (stepKingPrefix m m (fun φ ↦ if φ = Fin.cons .covered σ then 1 else 0)) τ =
      if IsGridSignature τ ∧ KingCompatible τ σ then Polynomial.X ^ occCount τ else 0 := by
  classical
  rw [kingProjectRow]
  simp_rw [stepKingPrefix_basis_eq σ m le_rfl]
  rw [Finset.sum_comm]
  have hsnoc : ∀ R : Finset (Fin m),
      (∑ s : VertexState,
        if kFrontState m le_rfl σ R = Fin.snoc τ s then
          (Polynomial.X : Polynomial ℤ) ^ R.card else 0) =
      if Fin.init (kFrontState m le_rfl σ R) = τ then Polynomial.X ^ R.card else 0 := fun R ↦ by
    let s₀ := kFrontState m le_rfl σ R (Fin.last m)
    rw [Finset.sum_eq_single s₀]
    · have hiff : (kFrontState m le_rfl σ R = Fin.snoc τ s₀) ↔
          Fin.init (kFrontState m le_rfl σ R) = τ := by
        refine ⟨fun h ↦ by rw [h, Fin.init_snoc], fun h ↦ ?_⟩
        rw [← h]; symm; ext p
        exact Fin.lastCases (Fin.snoc_last _ _) (fun i ↦ Fin.snoc_castSucc _ _ i) p
      simp only [hiff]
    · intro s _ hne; rw [ite_eq_right]; intro h
      exact hne (by simpa [s₀, Fin.snoc_last] using congrFun h.symm (Fin.last m))
    · intro h; exact absurd (Finset.mem_univ s₀) h
  simp_rw [hsnoc]
  let R₀ : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ τ i = .occupied
  have hinit_apply : ∀ (R : Finset (Fin m)) (i : Fin m),
      Fin.init (kFrontState m le_rfl σ R) i =
        if i ∈ R then .occupied
        else if (∃ j : Fin m, kingHorizOrSelf m i j ∧ σ j = .occupied) ∨
            (∃ j ∈ R, (pathGraph m).Adj i j) then .covered
        else .uncovered := fun R i ↦ by
    simp [Fin.init, kFrontState, i.2]
  have hvp_row : ∀ R u v, (pathGraph m).Adj u v →
      ValidPair (Fin.init (kFrontState m le_rfl σ R) u)
        (Fin.init (kFrontState m le_rfl σ R) v) := by
    have hside : ∀ R a b, (pathGraph m).Adj a b →
        Fin.init (kFrontState m le_rfl σ R) a = .uncovered →
        Fin.init (kFrontState m le_rfl σ R) b ≠ .occupied := by
      intro R a b hab ha; rw [hinit_apply] at ha ⊢
      by_cases haR : a ∈ R
      · simp [haR] at ha
      · simp only [haR, ↓reduceIte] at ha
        split_ifs at ha with hcov
        have hbR : b ∉ R := fun hb ↦ hcov (Or.inr ⟨b, hb, hab⟩)
        simp [hbR]; split_ifs <;> simp
    intro R u v huv; rw [validPair_iff]
    exact ⟨fun ⟨hu, hv⟩ ↦ hside R u v huv hu hv, fun ⟨hu, hv⟩ ↦ hside R v u huv.symm hv hu⟩
  have hiff : ∀ R : Finset (Fin m),
      (R ∈ kValidR m m σ ∧ Fin.init (kFrontState m le_rfl σ R) = τ) ↔
        (IsGridSignature τ ∧ KingCompatible τ σ ∧ R = R₀) := fun R ↦ by
    simp only [kValidR, Finset.mem_filter, Finset.mem_univ, true_and, kingCompatible_iff,
      isGridSignature_iff_pathGraph]
    constructor
    · rintro ⟨⟨_, hunc⟩, rfl⟩
      refine ⟨fun u v huv ↦ hvp_row R u v huv,
        ⟨fun i hi ↦ ?_, fun j hj i hhor ↦ ?_, fun i hi ↦ ?_⟩, ?_⟩
      · obtain ⟨j, hjR, hh⟩ := hunc i (Or.inr i.2) hi
        exact ⟨j, hh, by rw [hinit_apply]; simp [hjR]⟩
      · rw [hinit_apply]; by_cases hiR : i ∈ R
        · simp [hiR]
        · have hcov : (∃ j' : Fin m, kingHorizOrSelf m i j' ∧ σ j' = .occupied) ∨
              ∃ j' ∈ R, (pathGraph m).Adj i j' := Or.inl ⟨j, hhor, hj⟩
          simp [hiR, hcov]
      · rw [hinit_apply] at hi; split_ifs at hi with hiR hcov
        rcases hcov with h1 | ⟨j, hjR, hij⟩
        · exact Or.inl h1
        · exact Or.inr ⟨j, hij, by rw [hinit_apply]; simp [hjR]⟩
      · ext i; simp only [R₀, Finset.mem_filter, Finset.mem_univ, true_and, hinit_apply]
        by_cases hiR : i ∈ R <;> simp [hiR]; split_ifs <;> simp
    · rintro ⟨hτ, ⟨h1, h2, h3⟩, rfl⟩
      refine ⟨⟨fun i _ ↦ i.2, fun i _ hu ↦ ?_⟩, funext fun i ↦ ?_⟩
      · obtain ⟨j, hh, hj⟩ := h1 i hu
        exact ⟨j, by simp [R₀, hj], hh⟩
      · rw [hinit_apply]
        simp only [R₀, Finset.mem_filter, Finset.mem_univ, true_and]
        cases hτi : τ i with
        | occupied => simp
        | covered =>
          simp only [reduceCtorEq, ↓reduceIte]
          rcases h3 i hτi with h | ⟨j, hij, hj⟩
          · simp [h]
          · have hex : (∃ j', kingHorizOrSelf m i j' ∧ σ j' = .occupied) ∨
                ∃ j', τ j' = .occupied ∧ (pathGraph m).Adj i j' := Or.inr ⟨j, hj, hij⟩
            simp [hex]
        | uncovered =>
          have hno1 : ¬ ∃ j : Fin m, kingHorizOrSelf m i j ∧ σ j = .occupied := by
            rintro ⟨j, hh, hj⟩
            rcases h2 j hj i hh with hc | hc <;> simp [hτi] at hc
          have hno2 : ¬ ∃ j : Fin m, τ j = .occupied ∧ (pathGraph m).Adj i j := by
            rintro ⟨j, hj, hij⟩; exact ((validPair_iff _ _).mp (hτ i j hij)).1 ⟨hτi, hj⟩
          simp [hno1, hno2]
  split_ifs with hcond
  · rw [Finset.sum_eq_single R₀]
    · dsimp only [R₀]; rw [occCount_def]; split_ifs with hm
      · rfl
      · exact absurd ((hiff R₀).mpr ⟨hcond.1, hcond.2, rfl⟩).2 hm
    · intro R hR hne; rw [ite_eq_right]; intro hrow; exact absurd ((hiff R).mp ⟨hR, hrow⟩).2.2 hne
    · intro hnmem; rw [ite_eq_right]; intro hrow
      exact absurd ((hiff R₀).mpr ⟨hcond.1, hcond.2, rfl⟩).1 hnmem
  · refine Finset.sum_eq_zero fun R hR ↦ ?_
    rw [ite_eq_right]; intro hrow
    exact hcond ⟨((hiff R).mp ⟨hR, hrow⟩).1, ((hiff R).mp ⟨hR, hrow⟩).2.1⟩

private lemma stepKingRow_eq_mulVec_all {m : ℕ}
    (state : (Fin m → VertexState) → Polynomial ℤ)
    (hsupp : ∀ σ, ¬ IsGridSignature σ → state σ = 0) :
    (∀ τ, ¬ IsGridSignature τ → stepKingRow m state τ = 0) ∧
      (∀ τ : GridSignature m,
        stepKingRow m state τ.1 = ∑ σ : GridSignature m, kingTransferMatrix m τ σ * state σ.1) := by
  classical
  have hlift : kingLiftRow state = fun φ ↦ ∑ σ : GridSignature m,
      (if φ = Fin.cons .covered σ.1 then (1 : Polynomial ℤ) else 0) * state σ.1 := by
    funext φ
    by_cases h0 : φ 0 = .covered
    · let s : Fin m → VertexState := fun i ↦ φ i.succ
      have hcons : ∀ x : Fin m → VertexState, (φ = Fin.cons .covered x) ↔ s = x := fun x ↦
        ⟨fun h ↦ funext fun i ↦ by simpa [s] using congrFun h i.succ,
         fun h ↦ funext fun p ↦ Fin.cases h0 (fun i ↦ congrFun h i) p⟩
      by_cases hs : IsGridSignature s
      · simp only [kingLiftRow, h0, ↓reduceIte]
        rw [Finset.sum_eq_single (⟨s, hs⟩ : GridSignature m)]
        · simp [s, hcons s]
        · intro b _ hne
          simp [hcons b.1, show s ≠ b.1 from fun h ↦ hne (Subtype.ext h.symm)]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [kingLiftRow, h0, ↓reduceIte, show state (fun i ↦ φ i.succ) = 0 from hsupp s hs]
        symm
        exact Finset.sum_eq_zero fun (b : GridSignature m) _ ↦ by
          simp [hcons b.1, show s ≠ b.1 from fun h ↦ hs (h ▸ b.2)]
    · simp only [kingLiftRow, h0, ↓reduceIte]; symm
      exact Finset.sum_eq_zero fun (b : GridSignature m) _ ↦ by
        simp [show φ ≠ Fin.cons .covered b.1 from fun h ↦ h0 (by simpa using congrFun h 0)]
  have hlin : ∀ τ, stepKingRow m state τ = ∑ σ : GridSignature m,
      (if IsGridSignature τ ∧ KingCompatible τ σ.1 then Polynomial.X ^ occCount τ else 0) *
        state σ.1 := by
    intro τ
    rw [stepKingRow_def, hlift, kingProjectRow]
    trans ∑ s : VertexState, ∑ σ : GridSignature m,
      stepKingPrefix m m (fun φ ↦ if φ = Fin.cons .covered σ.1 then 1 else 0) (Fin.snoc τ s) *
        state σ.1
    · exact Finset.sum_congr rfl fun s _ ↦ stepKingPrefix_linear m _ _ _
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [← Finset.sum_mul, ← kingProjectRow, stepKingRow_basis_eq]
  refine ⟨fun τ hτ ↦ by
      rw [hlin τ]
      exact Finset.sum_eq_zero fun _ _ ↦ by
        simp only [hτ, false_and, ↓reduceIte, zero_mul],
    fun τ ↦ ?_⟩
  rw [hlin τ.1]
  exact Finset.sum_congr rfl fun σ _ ↦ by
    simp only [kingTransferMatrix_apply, τ.2, true_and]

/-- `stepKingRow m` preserves support within `IsGridSignature`. -/
theorem stepKingRow_support {m : ℕ} (state : (Fin m → VertexState) → Polynomial ℤ)
    (hsupp : ∀ σ, ¬ IsGridSignature σ → state σ = 0)
    (τ : Fin m → VertexState) (hτ : ¬ IsGridSignature τ) : stepKingRow m state τ = 0 :=
  (stepKingRow_eq_mulVec_all state hsupp).1 τ hτ

/-- **Row-completion theorem for the king graph**: `stepKingRow m` multiplies by
`kingTransferMatrix m`. -/
theorem stepKingRow_eq_mulVec {m : ℕ} (state : (Fin m → VertexState) → Polynomial ℤ)
    (hsupp : ∀ σ, ¬ IsGridSignature σ → state σ = 0) (τ : GridSignature m) :
    stepKingRow m state τ.1 = ∑ σ : GridSignature m, kingTransferMatrix m τ σ * state σ.1 :=
  (stepKingRow_eq_mulVec_all state hsupp).2 τ

/-- Vertex-by-vertex algorithm computing the domination polynomial of `kingGraph m n`. -/
noncomputable def kingDomPolyAlgo (m n : ℕ) : Polynomial ℤ :=
  ∑ σ ∈ Finset.univ.filter (fun σ : Fin m → VertexState ↦ IsGridSignature σ ∧ uncCount σ = 0),
    Nat.iterate (stepKingRow m) n (fun σ ↦ if σ = allCovered m then 1 else 0) σ

lemma kingDomPolyAlgo_def (m n : ℕ) : kingDomPolyAlgo m n =
    ∑ σ ∈ Finset.univ.filter (fun σ : Fin m → VertexState ↦ IsGridSignature σ ∧ uncCount σ = 0),
      Nat.iterate (stepKingRow m) n (fun σ ↦ if σ = allCovered m then 1 else 0) σ := rfl

/-- `kingDomPolyAlgo m n` equals the sum of `(kingTransferMatrix m) ^ n` entries at column
`gridAllCovered m`. -/
theorem kingDomPolyAlgo_eq_sum_kingTransferMatrix (m n : ℕ) :
    kingDomPolyAlgo m n =
      ∑ σ ∈ Finset.univ.filter (fun σ : GridSignature m ↦ uncCount σ.1 = 0),
        ((kingTransferMatrix m) ^ n) σ (gridAllCovered m) := by
  have hit : ∀ k, (∀ σ, ¬ IsGridSignature σ →
        Nat.iterate (stepKingRow m) k (fun σ ↦ if σ = allCovered m then 1 else 0) σ = 0) ∧
      (∀ τ : GridSignature m,
        Nat.iterate (stepKingRow m) k (fun σ ↦ if σ = allCovered m then 1 else 0) τ.1 =
          ((kingTransferMatrix m) ^ k) τ (gridAllCovered m)) := by
    intro k; induction k with
    | zero =>
      refine ⟨fun σ hσ ↦ ?_, fun τ ↦ ?_⟩
      · simp only [Function.iterate_zero_apply]; rw [ite_eq_right]; rintro rfl
        exact absurd (isGridSignature_allCovered m) hσ
      · simp [Function.iterate_zero_apply, pow_zero, Matrix.one_apply, Subtype.ext_iff]
    | succ r ihr =>
      refine ⟨fun σ hσ ↦ ?_, fun τ ↦ ?_⟩
      · rw [Function.iterate_succ_apply']; exact stepKingRow_support _ ihr.1 σ hσ
      · rw [Function.iterate_succ_apply', stepKingRow_eq_mulVec _ ihr.1 τ, pow_succ',
          Matrix.mul_apply]
        exact Finset.sum_congr rfl fun σ _ ↦ by rw [ihr.2 σ]
  rw [kingDomPolyAlgo_def]
  exact Finset.sum_bij (fun σ hσ ↦ ⟨σ, ((Finset.mem_filter.mp hσ).2).1⟩)
    (fun _ hσ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hσ).2).2⟩)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun σ hσ ↦ ⟨σ.1,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.2, (Finset.mem_filter.mp hσ).2⟩, rfl⟩)
    (fun σ hσ ↦ (hit n).2 ⟨σ, ((Finset.mem_filter.mp hσ).2).1⟩)

/-- **Correctness of the king-graph `extend` algorithm**: `kingDomPolyAlgo m n` computes the
domination polynomial of `kingGraph m n`. -/
theorem kingDomPolyAlgo_eq_dominationPolynomial (m n : ℕ) :
    kingDomPolyAlgo m n = (kingGraph m n).dominationPolynomial :=
  (kingDomPolyAlgo_eq_sum_kingTransferMatrix m n).trans
    (dominationPolynomial_kingGraph_eq_sum_pow m n).symm

end KingExtendAlgorithm

end Papers.arxiv_2408_08053
