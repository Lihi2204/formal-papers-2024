module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Souvik Ray, "Component Spectrum of Large
   Sparse Uniformly Random Magical Squares", arXiv:2410.10334, https://arxiv.org/abs/2410.10334v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_10334.Components

/-!
# Component Spectrum Statistics, `r = 1` Triviality, and Section 1 Witnesses

This module formalizes the component-spectrum statistics and Section 1 basic properties of
Souvik Ray, *Component Spectrum of Large Sparse Uniformly Random Magical Squares*
(`arXiv:2410.10334v1`):

1. **Component spectrum statistics**: `MagicSquare.componentCount` ($\chi_k(A)$),
   `MagicSquare.irreducibleCount` ($f(n, r)$), `MagicSquare.totalComponents` ($C(A)$),
   `MagicSquare.smallestComponentSize` ($S_n(A)$), `MagicSquare.largestComponentSize` ($L_n(A)$),
   size-sum identity `∑ k ∈ Finset.Icc 1 n, k * componentCount A k = n`, and irreducibility
   equivalences `S_n(A) = n ↔ IsIrreducible A ↔ C(A) = 1`.
2. **`r = 1` triviality**: exact characterization of irreducible components of permutation matrices,
   `componentCount A 1 = n`, `totalComponents A = n`, and `S_n(A) = L_n(A) = 1`.
3. **Concrete `Fin 2` witnesses**: positive and negative witnesses on `MagicSquare 2 1` and
   `MagicSquare 2 2`.

## Main declarations

* `Papers.arxiv_2410_10334.MagicSquare.componentCount`, `MagicSquare.irreducibleCount`,
  `MagicSquare.totalComponents`, `MagicSquare.smallestComponentSize`,
  `MagicSquare.largestComponentSize`, `MagicSquare.sum_mul_componentCount_eq`,
  `MagicSquare.smallestComponentSize_eq_n_iff_isIrreducible`,
  `MagicSquare.isIrreducible_iff_totalComponents_eq_one`.
* `Papers.arxiv_2410_10334.MagicSquare.isIrreducibleComponent_one_iff`,
  `MagicSquare.componentCount_one_eq`, `MagicSquare.totalComponents_one_eq`,
  `MagicSquare.smallestComponentSize_one_eq`, `MagicSquare.largestComponentSize_one_eq`.
* `Papers.arxiv_2410_10334.MagicSquare.fin_two_one_witness`,
  `MagicSquare.fin_two_allOnes_witness`, `MagicSquare.fin_two_diagTwo_witness`.

## Source correspondence

Source file: `main.tex` (`arXiv:2410.10334v1`, Section 1):

* Component spectrum statistics & `r = 1` triviality: `MagicSquare.componentCount`,
  `MagicSquare.irreducibleCount`, `MagicSquare.totalComponents`,
  `MagicSquare.smallestComponentSize`, `MagicSquare.largestComponentSize`,
  `MagicSquare.sum_mul_componentCount_eq`,
  `MagicSquare.smallestComponentSize_eq_n_iff_isIrreducible`,
  `MagicSquare.isIrreducible_iff_totalComponents_eq_one`,
  `MagicSquare.componentCount_one_eq`, `MagicSquare.totalComponents_one_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Graph Matrix

namespace Papers.arxiv_2410_10334

namespace MagicSquare

/-! ### 1. Component Spectrum Statistics -/

section Spectrum

/-- The number $\chi_k(A)$ of irreducible `k`-components `(S, T)` of `A : MagicSquare n r`. -/
def componentCount {n r : ℕ} (A : MagicSquare n r) (k : ℕ) : ℕ :=
  ((irreducibleComponentFinset A).filter fun p ↦ p.1.card = k).card

theorem componentCount_def {n r : ℕ} (A : MagicSquare n r) (k : ℕ) :
    componentCount A k =
      ((irreducibleComponentFinset A).filter fun p ↦ p.1.card = k).card :=
  rfl

/-- `componentCount A k` equals the cardinality of the subtype of irreducible components of size
`k`. -/
theorem componentCount_eq_natCard {n r : ℕ} (A : MagicSquare n r) (k : ℕ) :
    componentCount A k =
      Nat.card { p : Finset (Fin n) × Finset (Fin n) //
        IsIrreducibleComponent A p.1 p.2 ∧ p.1.card = k } := by
  rw [componentCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    mem_irreducibleComponentFinset_iff]

/-- For `1 ≤ r`, `componentCount A k` equals the number of connected components of `A.toGraph`
with `2 * k` vertices. -/
theorem componentCount_eq_natCard_connectedComponent {n r : ℕ} (hr : 1 ≤ r)
    (A : MagicSquare n r) (k : ℕ) :
    componentCount A k =
      Nat.card { C : A.toGraph.ConnectedComponent // V(C.1).ncard = 2 * k } := by
  rw [componentCount_eq_natCard]
  let e : { p : Finset (Fin n) × Finset (Fin n) //
        IsIrreducibleComponent A p.1 p.2 ∧ p.1.card = k } ≃
      { C : A.toGraph.ConnectedComponent // V(C.1).ncard = 2 * k } :=
    { toFun := fun p ↦
        ⟨irreducibleComponentEquivConnectedComponent hr A ⟨p.1, p.2.1⟩, by
          have hfst : leftVertexFinset
              (irreducibleComponentEquivConnectedComponent hr A ⟨p.1, p.2.1⟩).1 = p.1.1 := by
            ext i; simp
          rw [ncard_vertexSet_connectedComponent_eq hr _, hfst, p.2.2]⟩
      invFun := fun C ↦
        ⟨((irreducibleComponentEquivConnectedComponent hr A).symm C.1).1,
          ((irreducibleComponentEquivConnectedComponent hr A).symm C.1).2, by
          have hnc := ncard_vertexSet_connectedComponent_eq hr C.1
          rw [C.2] at hnc
          simp only [irreducibleComponentEquivConnectedComponent_symm_apply]
          omega⟩
      left_inv := fun p ↦ by
        apply Subtype.ext
        dsimp only
        exact congrArg Subtype.val
          ((irreducibleComponentEquivConnectedComponent hr A).symm_apply_apply ⟨p.1, p.2.1⟩)
      right_inv := fun C ↦ by
        apply Subtype.ext
        dsimp only
        exact (irreducibleComponentEquivConnectedComponent hr A).apply_symm_apply C.1 }
  exact Nat.card_congr e

/-- Any `A` has no irreducible components of size `0`: `componentCount A 0 = 0`. -/
@[simp]
theorem componentCount_zero {n r : ℕ} (A : MagicSquare n r) : componentCount A 0 = 0 := by
  rw [componentCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp
  exact Nat.ne_of_gt ((mem_irreducibleComponentFinset_iff A p).mp hp).1.one_le_card

/-- Any `A : MagicSquare n r` has no irreducible components of size strictly greater than `n`. -/
theorem componentCount_eq_zero_of_gt {n r : ℕ} (A : MagicSquare n r) {k : ℕ} (hk : n < k) :
    componentCount A k = 0 := by
  rw [componentCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp hcard
  have hle := ((mem_irreducibleComponentFinset_iff A p).mp hp).1.card_le
  omega

/-- The number $f(n, r)$ of irreducible `n × n` magical squares with line sum `r`. -/
def irreducibleCount (n r : ℕ) : ℕ :=
  Fintype.card { A : MagicSquare n r // IsIrreducible A }

theorem irreducibleCount_def (n r : ℕ) :
    irreducibleCount n r = Fintype.card { A : MagicSquare n r // IsIrreducible A } :=
  rfl

/-- There are no irreducible `0 × 0` magical squares: $f(0, r) = 0$. -/
@[simp]
theorem irreducibleCount_zero (r : ℕ) : irreducibleCount 0 r = 0 := by
  rw [irreducibleCount_def, Fintype.card_eq_zero_iff]
  exact ⟨fun ⟨_, h⟩ ↦ Nat.lt_irrefl 0 h.1⟩

/-- Every `1 × 1` magical square with line sum `r` is irreducible and unique: $f(1, r) = 1$. -/
@[simp]
theorem irreducibleCount_one (r : ℕ) : irreducibleCount 1 r = 1 := by
  rw [irreducibleCount_def, Fintype.card_eq_one_iff]
  have h1 : IsIrreducible (scalarOne 1 r) := by
    refine ⟨Nat.one_pos, isComponent_univ Nat.one_pos (scalarOne 1 r), ?_⟩
    intro S' T' hcomp _ _
    obtain ⟨x, hx⟩ := hcomp.1
    obtain ⟨y, hy⟩ := hcomp.nonempty_right
    exact ⟨Finset.eq_univ_of_forall fun i ↦ Subsingleton.elim i x ▸ hx,
      Finset.eq_univ_of_forall fun j ↦ Subsingleton.elim j y ▸ hy⟩
  refine ⟨⟨scalarOne 1 r, h1⟩, fun ⟨A, _⟩ ↦ Subtype.ext ?_⟩
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0, scalarOne_apply, ite_eq_left_iff.mpr (by simp)]
  simpa using A.2.rowSum 0

/-- The total number $C(A) = \sum_{k=1}^n \chi_k(A)$ of irreducible components of `A`. -/
def totalComponents {n r : ℕ} (A : MagicSquare n r) : ℕ :=
  ∑ k ∈ Finset.Icc 1 n, componentCount A k

theorem totalComponents_def {n r : ℕ} (A : MagicSquare n r) :
    totalComponents A = ∑ k ∈ Finset.Icc 1 n, componentCount A k :=
  rfl

private theorem biUnion_filter_card_eq {n r : ℕ} (A : MagicSquare n r) :
    (Finset.Icc 1 n).biUnion (fun k ↦ (irreducibleComponentFinset A).filter (·.1.card = k)) =
      irreducibleComponentFinset A := by
  ext p
  simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter]
  refine ⟨fun ⟨_, _, hp, _⟩ ↦ hp, fun hp ↦ ?_⟩
  have hirred := (mem_irreducibleComponentFinset_iff A p).mp hp
  exact ⟨p.1.card, ⟨hirred.1.one_le_card, hirred.1.card_le⟩, hp, rfl⟩

private theorem pairwiseDisjoint_filter_card {n r : ℕ} (A : MagicSquare n r) :
    (Finset.Icc 1 n : Set ℕ).PairwiseDisjoint
      fun k ↦ (irreducibleComponentFinset A).filter (·.1.card = k) := by
  intro k₁ _ k₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro p hp₁ hp₂
  exact hne ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2)

/-- `totalComponents A` equals the total cardinality of `irreducibleComponentFinset A`. -/
theorem totalComponents_eq_card_irreducibleComponentFinset {n r : ℕ} (A : MagicSquare n r) :
    totalComponents A = (irreducibleComponentFinset A).card := by
  rw [totalComponents_def, ← biUnion_filter_card_eq A,
    Finset.card_biUnion (pairwiseDisjoint_filter_card A)]
  rfl

/-- For `1 ≤ r`, `totalComponents A` equals the graph connected-component count
`A.toGraph.componentCount`. -/
theorem totalComponents_eq_componentCount_toGraph {n r : ℕ} (hr : 1 ≤ r)
    (A : MagicSquare n r) :
    totalComponents A = A.toGraph.componentCount := by
  rw [totalComponents_eq_card_irreducibleComponentFinset, Graph.componentCount_def,
    ← Nat.card_congr (irreducibleComponentEquivConnectedComponent hr A),
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

/-- For `1 ≤ r`, the component sizes weighted by multiplicities sum to `n`:
$\sum_{k=1}^n k \chi_k(A) = n$. -/
theorem sum_mul_componentCount_eq {n r : ℕ} (hr : 1 ≤ r) (A : MagicSquare n r) :
    ∑ k ∈ Finset.Icc 1 n, k * componentCount A k = n := by
  have huniv : ∑ p ∈ irreducibleComponentFinset A, p.1.card = n := by
    have hcard := congrArg Finset.card (biUnion_irreducibleComponent_fst_eq_univ hr A)
    rw [Finset.card_biUnion (pairwiseDisjoint_irreducibleComponentFinset_fst hr A),
      Finset.card_univ, Fintype.card_fin] at hcard
    exact hcard
  have hmul : ∀ k ∈ Finset.Icc 1 n, k * componentCount A k =
      ∑ p ∈ (irreducibleComponentFinset A).filter (·.1.card = k), p.1.card := fun k _ ↦ by
    rw [Finset.sum_congr rfl (fun p hp ↦ (Finset.mem_filter.mp hp).2),
      Finset.sum_const, smul_eq_mul, mul_comm, componentCount_def]
  rw [Finset.sum_congr rfl hmul, ← Finset.sum_biUnion (pairwiseDisjoint_filter_card A),
    biUnion_filter_card_eq A, huniv]

/-- The size $S_n(A) = \inf \{ k \ge 1 \mid \chi_k(A) > 0 \}$ of the smallest irreducible
component of `A`. Defaults to `0` on `n = 0` where no components exist. -/
noncomputable def smallestComponentSize {n r : ℕ} (A : MagicSquare n r) : ℕ :=
  sInf { k : ℕ | 1 ≤ k ∧ 0 < componentCount A k }

theorem smallestComponentSize_def {n r : ℕ} (A : MagicSquare n r) :
    smallestComponentSize A = sInf { k : ℕ | 1 ≤ k ∧ 0 < componentCount A k } :=
  rfl

/-- The size $L_n(A) = \sup \{ k \ge 1 \mid \chi_k(A) > 0 \}$ of the largest irreducible
component of `A`. Defaults to `0` on `n = 0` where no components exist. -/
noncomputable def largestComponentSize {n r : ℕ} (A : MagicSquare n r) : ℕ :=
  sSup { k : ℕ | 1 ≤ k ∧ 0 < componentCount A k }

theorem largestComponentSize_def {n r : ℕ} (A : MagicSquare n r) :
    largestComponentSize A = sSup { k : ℕ | 1 ≤ k ∧ 0 < componentCount A k } :=
  rfl

private theorem le_of_mem_componentSizeSet {n r k : ℕ} {A : MagicSquare n r}
    (hk : k ∈ { k : ℕ | 1 ≤ k ∧ 0 < componentCount A k }) : k ≤ n := by
  by_contra hgt
  have hzero := componentCount_eq_zero_of_gt A (Nat.lt_of_not_le hgt)
  have hkpos := hk.2
  omega

private theorem bddAbove_componentSizeSet {n r : ℕ} (A : MagicSquare n r) :
    BddAbove { k : ℕ | 1 ≤ k ∧ 0 < componentCount A k } :=
  ⟨n, fun _ hk ↦ le_of_mem_componentSizeSet hk⟩

private theorem nonempty_componentSizeSet {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    (A : MagicSquare n r) :
    { k : ℕ | 1 ≤ k ∧ 0 < componentCount A k }.Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  have hzero : ∀ k ∈ Finset.Icc 1 n, componentCount A k = 0 := by
    intro k hk; by_contra hpos
    have hmem : k ∈ ({ k : ℕ | 1 ≤ k ∧ 0 < componentCount A k } : Set ℕ) :=
      ⟨(Finset.mem_Icc.mp hk).1, Nat.pos_of_ne_zero hpos⟩
    rw [hempty] at hmem; exact hmem
  have hsum := sum_mul_componentCount_eq hr A
  have hsum0 : ∑ k ∈ Finset.Icc 1 n, k * componentCount A k = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by rw [hzero k hk, mul_zero]
  omega

/-- For `1 ≤ n` and `1 ≤ r`, `1 ≤ smallestComponentSize A`. -/
theorem one_le_smallestComponentSize {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    (A : MagicSquare n r) : 1 ≤ smallestComponentSize A :=
  (Nat.sInf_mem (nonempty_componentSizeSet hn hr A)).1

/-- For `1 ≤ n` and `1 ≤ r`, `smallestComponentSize A ≤ n`. -/
theorem smallestComponentSize_le {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    (A : MagicSquare n r) : smallestComponentSize A ≤ n := by
  obtain ⟨_, hk⟩ := nonempty_componentSizeSet hn hr A
  exact (Nat.sInf_le hk).trans (le_of_mem_componentSizeSet hk)

/-- For `1 ≤ n` and `1 ≤ r`, `1 ≤ largestComponentSize A`. -/
theorem one_le_largestComponentSize {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    (A : MagicSquare n r) : 1 ≤ largestComponentSize A := by
  obtain ⟨_, hk⟩ := nonempty_componentSizeSet hn hr A
  exact hk.1.trans (le_csSup (bddAbove_componentSizeSet A) hk)

/-- For `1 ≤ n` and `1 ≤ r`, `largestComponentSize A ≤ n`. -/
theorem largestComponentSize_le {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    (A : MagicSquare n r) : largestComponentSize A ≤ n :=
  csSup_le (nonempty_componentSizeSet hn hr A) fun _ hk ↦ le_of_mem_componentSizeSet hk

/-- For `1 ≤ n` and `1 ≤ r`, `smallestComponentSize A ≤ largestComponentSize A`. -/
theorem smallestComponentSize_le_largestComponentSize {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    (A : MagicSquare n r) : smallestComponentSize A ≤ largestComponentSize A :=
  le_csSup (bddAbove_componentSizeSet A) (Nat.sInf_mem (nonempty_componentSizeSet hn hr A))

/-- For `1 ≤ n` and `1 ≤ r`, the smallest component size equals `n` if and only if `A` is
irreducible: $S_n(A) = n \iff A$ is irreducible. -/
theorem smallestComponentSize_eq_n_iff_isIrreducible {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    (A : MagicSquare n r) : smallestComponentSize A = n ↔ IsIrreducible A := by
  constructor
  · intro hS
    have hmem := Nat.sInf_mem (nonempty_componentSizeSet hn hr A)
    rw [← smallestComponentSize_def, hS] at hmem
    have hpos : 0 < componentCount A n := hmem.2
    rw [componentCount_def, Finset.card_pos] at hpos
    obtain ⟨⟨S, T⟩, hfilt⟩ := hpos
    simp only [Finset.mem_filter, mem_irreducibleComponentFinset_iff] at hfilt
    have hSne : S = Finset.univ := Finset.eq_univ_of_card S (by simp [hfilt.2])
    have hTeq : T = Finset.univ := Finset.eq_univ_of_card T (by simp [← hfilt.1.1.2.1, hfilt.2])
    rw [hSne, hTeq] at hfilt
    exact ⟨hn, hfilt.1⟩
  · intro ⟨_, hirred⟩
    apply le_antisymm (smallestComponentSize_le hn hr A)
    refine le_csInf (nonempty_componentSizeSet hn hr A) fun k hk ↦ ?_
    have hpos : 0 < componentCount A k := hk.2
    rw [componentCount_def, Finset.card_pos] at hpos
    obtain ⟨⟨S, T⟩, hfilt⟩ := hpos
    simp only [Finset.mem_filter, mem_irreducibleComponentFinset_iff] at hfilt
    have hST := hirred.2 S T hfilt.1.1 (Finset.subset_univ S) (Finset.subset_univ T)
    have hk_eq : k = n := by rw [← hfilt.2, hST.1, Finset.card_univ, Fintype.card_fin]
    omega

/-- For `1 ≤ r`, `A : MagicSquare n r` is irreducible if and only if its total number of
irreducible components is `1`: $A$ irreducible $\iff C(A) = 1$. -/
theorem isIrreducible_iff_totalComponents_eq_one {n r : ℕ} (hr : 1 ≤ r)
    (A : MagicSquare n r) : IsIrreducible A ↔ totalComponents A = 1 := by
  rw [isIrreducible_iff_connected_toGraph hr A, totalComponents_eq_componentCount_toGraph hr A,
    Graph.componentCount_eq_one_iff]

end Spectrum

/-! ### 2. Triviality of the `r = 1` Case -/

section ROne

private theorem isComponent_one_singleton {n : ℕ} (A : MagicSquare n 1) (i : Fin n) :
    IsComponent A {i} {magicSquareOneEquivPerm n A i} := by
  refine ⟨Finset.singleton_nonempty i, by simp, ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩⟩
  · obtain rfl : x = i := Finset.mem_singleton.mp hx; simp
  · obtain rfl : y = magicSquareOneEquivPerm n A i := Finset.mem_singleton.mp hy; simp

/-- In `MagicSquare n 1`, the irreducible components are precisely the singletons
`({i}, {magicSquareOneEquivPerm n A i})` for `i : Fin n`. -/
theorem isIrreducibleComponent_one_iff {n : ℕ} (A : MagicSquare n 1) (S T : Finset (Fin n)) :
    IsIrreducibleComponent A S T ↔
      ∃ i : Fin n, S = {i} ∧ T = {magicSquareOneEquivPerm n A i} := by
  constructor
  · intro hST
    obtain ⟨i, hiS⟩ := hST.1.1
    have hrow : ∑ j ∈ T, A.1 i j = 1 := by
      have hr := hST.1.2.2.rowSum ⟨i, hiS⟩
      simp_rw [Matrix.submatrix_apply] at hr
      rwa [Finset.sum_coe_sort T (fun j ↦ A.1 i j)] at hr
    have hmemT : magicSquareOneEquivPerm n A i ∈ T := by
      by_contra hnot
      have hzero : ∑ j ∈ T, A.1 i j = 0 := Finset.sum_eq_zero fun j hj ↦ by
        rw [apply_magicSquareOneEquivPerm_eq_ite]
        simp [show magicSquareOneEquivPerm n A i ≠ j from fun heq ↦ hnot (heq ▸ hj)]
      omega
    obtain ⟨hSeq, hTeq⟩ := hST.2 _ _ (isComponent_one_singleton A i)
      (Finset.singleton_subset_iff.mpr hiS) (Finset.singleton_subset_iff.mpr hmemT)
    exact ⟨i, hSeq.symm, hTeq.symm⟩
  · rintro ⟨i, rfl, rfl⟩
    refine ⟨isComponent_one_singleton A i, fun S' T' hcomp hS' hT' ↦ ?_⟩
    obtain ⟨x, hxS'⟩ := hcomp.1
    have hxi : x = i := Finset.mem_singleton.mp (hS' hxS')
    obtain ⟨y, hyT'⟩ := hcomp.nonempty_right
    have hy_eq : y = magicSquareOneEquivPerm n A i := Finset.mem_singleton.mp (hT' hyT')
    exact ⟨Finset.Subset.antisymm hS' (Finset.singleton_subset_iff.mpr (hxi ▸ hxS')),
      Finset.Subset.antisymm hT' (Finset.singleton_subset_iff.mpr (hy_eq ▸ hyT'))⟩

/-- Every `A : MagicSquare n 1` has `n` irreducible `1`-components: `componentCount A 1 = n`. -/
@[simp]
theorem componentCount_one_eq {n : ℕ} (A : MagicSquare n 1) : componentCount A 1 = n := by
  rw [componentCount_eq_natCard]
  let e : Fin n ≃ { p : Finset (Fin n) × Finset (Fin n) //
      IsIrreducibleComponent A p.1 p.2 ∧ p.1.card = 1 } :=
    { toFun := fun i ↦ ⟨({i}, {magicSquareOneEquivPerm n A i}),
        (isIrreducibleComponent_one_iff A _ _).mpr ⟨i, rfl, rfl⟩, Finset.card_singleton i⟩
      invFun := fun p ↦ ((isIrreducibleComponent_one_iff A p.1.1 p.1.2).mp p.2.1).choose
      left_inv := fun i ↦ Finset.singleton_injective
        (((isIrreducibleComponent_one_iff A {i} {magicSquareOneEquivPerm n A i}).mp
          ((isIrreducibleComponent_one_iff A _ _).mpr ⟨i, rfl, rfl⟩)).choose_spec.1).symm
      right_inv := fun p ↦ Subtype.ext <| by
        have hs := ((isIrreducibleComponent_one_iff A p.1.1 p.1.2).mp p.2.1).choose_spec
        exact Prod.ext hs.1.symm hs.2.symm }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Any `A : MagicSquare n 1` has no irreducible components of size `k ≠ 1`. -/
theorem componentCount_one_ne {n : ℕ} (A : MagicSquare n 1) {k : ℕ} (hk : k ≠ 1) :
    componentCount A k = 0 := by
  rw [componentCount_eq_natCard, Nat.card_eq_zero]
  left
  refine ⟨fun p ↦ ?_⟩
  obtain ⟨i, hSeq, _⟩ := (isIrreducibleComponent_one_iff A p.1.1 p.1.2).mp p.2.1
  have hcard := p.2.2
  rw [hSeq, Finset.card_singleton] at hcard
  exact hk hcard.symm

/-- Every `A : MagicSquare n 1` has `totalComponents A = n`. -/
@[simp]
theorem totalComponents_one_eq {n : ℕ} (A : MagicSquare n 1) : totalComponents A = n := by
  rw [totalComponents_def]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [Finset.sum_eq_single 1]
    · exact componentCount_one_eq A
    · intro k _ hk1; exact componentCount_one_ne A hk1
    · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩) hnot

/-- For `1 ≤ n` and `A : MagicSquare n 1`, `smallestComponentSize A = 1`. -/
@[simp]
theorem smallestComponentSize_one_eq {n : ℕ} (hn : 1 ≤ n) (A : MagicSquare n 1) :
    smallestComponentSize A = 1 :=
  le_antisymm (Nat.sInf_le ⟨le_rfl, by rw [componentCount_one_eq]; exact hn⟩)
    (one_le_smallestComponentSize hn le_rfl A)

/-- For `1 ≤ n` and `A : MagicSquare n 1`, `largestComponentSize A = 1`. -/
@[simp]
theorem largestComponentSize_one_eq {n : ℕ} (hn : 1 ≤ n) (A : MagicSquare n 1) :
    largestComponentSize A = 1 := by
  refine le_antisymm ?_ (one_le_largestComponentSize hn le_rfl A)
  refine csSup_le (nonempty_componentSizeSet hn le_rfl A) fun k hk ↦ ?_
  by_contra hgt
  have hzero := componentCount_one_ne A (by omega : k ≠ 1)
  have hkpos := hk.2
  omega

end ROne

/-! ### 3. Concrete Non-Vacuity Witnesses on `Fin 2` -/

section Witnesses

private theorem isIrreducibleComponent_diagTwo (i : Fin 2) :
    IsIrreducibleComponent (scalarOne 2 2) {i} {i} := by
  have hcomp : IsComponent (scalarOne 2 2) {i} {i} := by
    refine ⟨Finset.singleton_nonempty i, rfl, ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩⟩
    · obtain rfl : x = i := Finset.mem_singleton.mp hx; simp
    · obtain rfl : y = i := Finset.mem_singleton.mp hy; simp
  refine ⟨hcomp, fun S' T' hc hS' hT' ↦ ?_⟩
  obtain ⟨x, hx⟩ := hc.1
  have hxi : x = i := Finset.mem_singleton.mp (hS' hx)
  obtain ⟨y, hy⟩ := hc.nonempty_right
  have hyi : y = i := Finset.mem_singleton.mp (hT' hy)
  exact ⟨Finset.Subset.antisymm hS' (Finset.singleton_subset_iff.mpr (hxi ▸ hx)),
    Finset.Subset.antisymm hT' (Finset.singleton_subset_iff.mpr (hyi ▸ hy))⟩

/-- Positive and negative `Fin 2` sanity check for `r = 1`: `scalarOne 2 1 : MagicSquare 2 1` is
reducible with two `1`-components, `totalComponents = 2`, `smallestComponentSize = 1`,
`largestComponentSize = 1`, `toGraph.componentCount = 2`, and `magicSquareCount 2 1 = 2`. -/
theorem fin_two_one_witness :
    let A : MagicSquare 2 1 := scalarOne 2 1
    ¬ IsIrreducible A ∧ componentCount A 1 = 2 ∧ componentCount A 2 = 0 ∧
      totalComponents A = 2 ∧ smallestComponentSize A = 1 ∧ largestComponentSize A = 1 ∧
      A.toGraph.componentCount = 2 ∧ magicSquareCount 2 1 = 2 := by
  intro A
  have hnot_irred : ¬ IsIrreducible A := by
    rw [isIrreducible_iff_totalComponents_eq_one le_rfl A, totalComponents_one_eq]; decide
  refine ⟨hnot_irred, componentCount_one_eq A, componentCount_one_ne A (by decide),
    totalComponents_one_eq A, smallestComponentSize_one_eq (by decide) A,
    largestComponentSize_one_eq (by decide) A, ?_, ?_⟩
  · rw [← totalComponents_eq_componentCount_toGraph le_rfl A, totalComponents_one_eq]
  · simp [magicSquareCount_one]

/-- Positive `Fin 2` irreducibility witness for `r = 2`: the all-ones `2 × 2` matrix in
`MagicSquare 2 2` is irreducible, with `totalComponents = 1`, `smallestComponentSize = 2`,
`largestComponentSize = 2`, and connected bipartite multigraph `A.toGraph`. -/
theorem fin_two_allOnes_witness :
    ∃ A : MagicSquare 2 2,
      IsIrreducible A ∧ componentCount A 1 = 0 ∧ componentCount A 2 = 1 ∧
        totalComponents A = 1 ∧ smallestComponentSize A = 2 ∧ largestComponentSize A = 2 ∧
        A.toGraph.Connected := by
  let M : Matrix (Fin 2) (Fin 2) ℕ := Matrix.of fun _ _ ↦ 1
  have hM : IsMagicSquare 2 M := by
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩ <;> [fin_cases i; fin_cases j] <;> simp [M]
  let A : MagicSquare 2 2 := ⟨M, hM⟩
  have hno1 : ∀ S T : Finset (Fin 2), IsComponent A S T → S.card = 1 → False := by
    intro S T hc h1
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
    obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hc.2.1.symm
    have hs := hc.2.2.rowSum ⟨i, Finset.mem_singleton_self i⟩
    simp [A, M] at hs
  have hirred : IsIrreducible A := by
    refine ⟨by decide, isComponent_univ (by decide) A, fun S' T' hcomp _ _ ↦ ?_⟩
    have hle := hcomp.card_le; have hge := hcomp.one_le_card
    have hne1 : S'.card ≠ 1 := fun h1 ↦ hno1 S' T' hcomp h1
    have hc2 : S'.card = 2 := by omega
    exact ⟨Finset.eq_univ_of_card S' (by simpa using hc2),
      Finset.eq_univ_of_card T' (by simpa [← hcomp.2.1] using hc2)⟩
  have htotal : totalComponents A = 1 :=
    (isIrreducible_iff_totalComponents_eq_one (by decide) A).mp hirred
  have hcomp1 : componentCount A 1 = 0 := by
    rw [componentCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p hp h1; exact hno1 p.1 p.2 ((mem_irreducibleComponentFinset_iff A p).mp hp).1 h1
  have hcomp2 : componentCount A 2 = 1 := by
    have hsum := htotal
    rw [totalComponents_def, Finset.sum_Icc_succ_top (by decide), Finset.Icc_self,
      Finset.sum_singleton, hcomp1, zero_add] at hsum
    exact hsum
  have hS : smallestComponentSize A = 2 :=
    (smallestComponentSize_eq_n_iff_isIrreducible (by decide) (by decide) A).mpr hirred
  have hL : largestComponentSize A = 2 :=
    le_antisymm (largestComponentSize_le (by decide) (by decide) A)
      (calc 2 = A.smallestComponentSize := hS.symm
        _ ≤ A.largestComponentSize := smallestComponentSize_le_largestComponentSize
          (by decide) (by decide) A)
  exact ⟨A, hirred, hcomp1, hcomp2, htotal, hS, hL,
    (isIrreducible_iff_connected_toGraph (by decide) A).mp hirred⟩

/-- Negative separation witness in `MagicSquare 2 2`: the diagonal square `scalarOne 2 2` is not
irreducible, decomposes into two `1`-components, and has disconnected `toGraph`. -/
theorem fin_two_diagTwo_witness :
    let A : MagicSquare 2 2 := scalarOne 2 2
    ¬ IsIrreducible A ∧ componentCount A 1 = 2 ∧ componentCount A 2 = 0 ∧
      totalComponents A = 2 ∧ smallestComponentSize A = 1 ∧ largestComponentSize A = 1 ∧
      ¬ A.toGraph.Connected := by
  intro A
  have hirred0 := isIrreducibleComponent_diagTwo 0
  have hirred1 := isIrreducibleComponent_diagTwo 1
  have hnot_irred : ¬ IsIrreducible A := by
    intro ⟨_, hirred⟩
    have h0 := (hirred.2 {0} {0} hirred0.1 (Finset.subset_univ _) (Finset.subset_univ _)).1
    have h1mem : (1 : Fin 2) ∈ ({0} : Finset (Fin 2)) := h0 ▸ Finset.mem_univ 1
    simp at h1mem
  have hc1_ge : 2 ≤ componentCount A 1 := by
    rw [componentCount_def]
    have hsub : ({({0}, {0}), ({1}, {1})} : Finset (Finset (Fin 2) × Finset (Fin 2))) ⊆
        (irreducibleComponentFinset A).filter (·.1.card = 1) := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      simp only [Finset.mem_filter, mem_irreducibleComponentFinset_iff]
      rcases hp with rfl | rfl
      · exact ⟨hirred0, Finset.card_singleton 0⟩
      · exact ⟨hirred1, Finset.card_singleton 1⟩
    have hcard :
        ({({0}, {0}), ({1}, {1})} : Finset (Finset (Fin 2) × Finset (Fin 2))).card = 2 :=
      Finset.card_pair (by decide)
    exact le_of_eq_of_le hcard.symm (Finset.card_le_card hsub)
  have hsum : componentCount A 1 + 2 * componentCount A 2 = 2 := by
    simpa [Finset.sum_Icc_succ_top] using sum_mul_componentCount_eq (by decide) A
  have hc1 : componentCount A 1 = 2 := by omega
  have hc2 : componentCount A 2 = 0 := by omega
  have htotal : totalComponents A = 2 := by
    rw [totalComponents_def, Finset.sum_Icc_succ_top (by decide), Finset.Icc_self,
      Finset.sum_singleton, hc1, hc2]
  have hS : smallestComponentSize A = 1 :=
    le_antisymm (Nat.sInf_le ⟨le_rfl, by omega⟩)
      (one_le_smallestComponentSize (by decide) (by decide) A)
  have hL : largestComponentSize A = 1 := by
    refine le_antisymm ?_ (one_le_largestComponentSize (by decide) (by decide) A)
    refine csSup_le (nonempty_componentSizeSet (by decide) (by decide) A) fun k hk ↦ ?_
    have hk_le := le_of_mem_componentSizeSet hk
    have hk_ne2 : k ≠ 2 := fun h2 ↦ by
      have hkpos := hk.2; rw [h2, hc2] at hkpos; exact Nat.lt_irrefl 0 hkpos
    omega
  exact ⟨hnot_irred, hc1, hc2, htotal, hS, hL,
    mt (isIrreducible_iff_connected_toGraph (by decide) A).mpr hnot_irred⟩

end Witnesses

end MagicSquare

end Papers.arxiv_2410_10334
