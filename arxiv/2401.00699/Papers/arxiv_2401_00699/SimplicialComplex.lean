module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Euijun Song, "Quantum walk on simplicial
   complexes for simplicial community detection", arXiv:2401.00699 (v3),
   https://arxiv.org/abs/2401.00699v3, DOI: https://doi.org/10.1007/s11128-024-04415-9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.Hodge
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Tactic

/-!
# Simplicial Complexes, Higher-Order Adjacency, and Incidence Matrices

This module formalizes Section 2.1 and the adjacency/degree foundations of Section 2.2 of
Euijun Song (arXiv:2401.00699v3), building directly on `AbstractSimplicialComplex`,
`AbstractSimplicialComplex.RealizationCell`, and `TauCeti.OrderedSimplicialChain`.

## Main declarations

* `Papers.arxiv_2401_00699.UpperAdj`, `Papers.arxiv_2401_00699.LowerAdj`:
  upper and lower adjacency of `n`-simplices (`\frown` and `\smile`).
* `Papers.arxiv_2401_00699.upperAdjGraph`, `Papers.arxiv_2401_00699.lowerAdjGraph`:
  the corresponding `SimpleGraph` structures on `K.RealizationCell n`.
* `Papers.arxiv_2401_00699.upperAdj_imp_lowerAdj`:
  for `n > 0`, upper adjacency implies lower adjacency.
* `Papers.arxiv_2401_00699.lowerDegree`, `Papers.arxiv_2401_00699.lowerDegree_succ`,
  `Papers.arxiv_2401_00699.lowerNeighborhood`,
  `Papers.arxiv_2401_00699.totalLowerDegree`:
  lower degree of an `n`-simplex (equaling `n + 1` for `n > 0`), lower neighborhood
  `N^l(σ)`, and total lower volume `m_n`.
* `Papers.arxiv_2401_00699.upperAdjMatrix`, `Papers.arxiv_2401_00699.lowerAdjMatrix`:
  higher-order adjacency matrices `A_n^u` and `A_n^l`.
* `Papers.arxiv_2401_00699.boundaryMatrix`,
  `Papers.arxiv_2401_00699.boundaryMatrix_mul_boundaryMatrix`:
  the signed incidence matrix `B_{n+1}` and `B_n B_{n+1} = 0`.

## Source correspondence

* `Manuscript_QW.tex` (arXiv:2401.00699v3), Section 2 (`secbackground`, lines 48-88) and
  Section 3.3 (`secsimsomm`, lines 158-169).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_00699

open AbstractSimplicialComplex Finset

section Adjacency

variable {ι : Type*}

/-- Two `n`-simplices `σ` and `σ'` of `K` are upper adjacent (`σ \frown σ'`) if they are
distinct and are both faces of a common `(n + 1)`-simplex `γ`. -/
@[expose] def UpperAdj (K : AbstractSimplicialComplex ι) (n : ℕ)
    (σ σ' : K.RealizationCell n) : Prop :=
  σ ≠ σ' ∧ ∃ γ : K.RealizationCell (n + 1), σ.1.1 ⊆ γ.1.1 ∧ σ'.1.1 ⊆ γ.1.1

theorem upperAdj_def (K : AbstractSimplicialComplex ι) (n : ℕ)
    (σ σ' : K.RealizationCell n) :
    UpperAdj K n σ σ' ↔
      σ ≠ σ' ∧ ∃ γ : K.RealizationCell (n + 1), σ.1.1 ⊆ γ.1.1 ∧ σ'.1.1 ⊆ γ.1.1 :=
  Iff.rfl

@[simp]
theorem upperAdj_iff {K : AbstractSimplicialComplex ι} {n : ℕ}
    {σ σ' : K.RealizationCell n} :
    UpperAdj K n σ σ' ↔
      σ ≠ σ' ∧ ∃ γ : K.RealizationCell (n + 1), σ.1.1 ⊆ γ.1.1 ∧ σ'.1.1 ⊆ γ.1.1 :=
  Iff.rfl

theorem upperAdj_irrefl (K : AbstractSimplicialComplex ι) (n : ℕ)
    (σ : K.RealizationCell n) : ¬ UpperAdj K n σ σ :=
  fun h ↦ h.1 rfl

theorem upperAdj_symm {K : AbstractSimplicialComplex ι} {n : ℕ}
    {σ σ' : K.RealizationCell n} (h : UpperAdj K n σ σ') : UpperAdj K n σ' σ :=
  ⟨h.1.symm, let ⟨γ, h1, h2⟩ := h.2; ⟨γ, h2, h1⟩⟩

/-- Two `n`-simplices `σ` and `σ'` of `K` are lower adjacent (`σ \smile σ'`) when `n > 0`,
they are distinct, and they share a common `(n - 1)`-face `γ`. For `n = 0`, lower adjacency
is false. -/
@[expose] def LowerAdj (K : AbstractSimplicialComplex ι) :
    ∀ {n : ℕ}, K.RealizationCell n → K.RealizationCell n → Prop
  | 0, _, _ => False
  | m + 1, σ, σ' => σ ≠ σ' ∧ ∃ γ : K.RealizationCell m, γ.1.1 ⊆ σ.1.1 ∧ γ.1.1 ⊆ σ'.1.1

@[simp]
theorem lowerAdj_zero (K : AbstractSimplicialComplex ι)
    (σ σ' : K.RealizationCell 0) : LowerAdj K σ σ' ↔ False :=
  Iff.rfl

@[simp]
theorem lowerAdj_succ {K : AbstractSimplicialComplex ι} {m : ℕ}
    {σ σ' : K.RealizationCell (m + 1)} :
    LowerAdj K σ σ' ↔
      σ ≠ σ' ∧ ∃ γ : K.RealizationCell m, γ.1.1 ⊆ σ.1.1 ∧ γ.1.1 ⊆ σ'.1.1 :=
  Iff.rfl

@[simp]
theorem lowerAdj_irrefl (K : AbstractSimplicialComplex ι) (n : ℕ)
    (σ : K.RealizationCell n) : ¬ LowerAdj K σ σ := by
  cases n with
  | zero => simp
  | succ m => simp

theorem lowerAdj_symm {K : AbstractSimplicialComplex ι} {n : ℕ}
    {σ σ' : K.RealizationCell n} (h : LowerAdj K σ σ') : LowerAdj K σ' σ := by
  cases n with
  | zero => exact h
  | succ m =>
    rcases h with ⟨hne, γ, h1, h2⟩
    exact ⟨hne.symm, γ, h2, h1⟩

/-- Upper-adjacency graph on the `n`-simplices of `K`. -/
@[expose] def upperAdjGraph (K : AbstractSimplicialComplex ι) (n : ℕ) :
    SimpleGraph (K.RealizationCell n) where
  Adj := UpperAdj K n
  symm := ⟨fun _ _ h ↦ upperAdj_symm h⟩
  loopless := ⟨fun _ h ↦ upperAdj_irrefl K n _ h⟩

@[simp]
theorem upperAdjGraph_adj (K : AbstractSimplicialComplex ι) (n : ℕ)
    (σ σ' : K.RealizationCell n) :
    (upperAdjGraph K n).Adj σ σ' ↔ UpperAdj K n σ σ' :=
  Iff.rfl

/-- Lower-adjacency graph on the `n`-simplices of `K`. -/
@[expose] def lowerAdjGraph (K : AbstractSimplicialComplex ι) (n : ℕ) :
    SimpleGraph (K.RealizationCell n) where
  Adj := LowerAdj K
  symm := ⟨fun _ _ h ↦ lowerAdj_symm h⟩
  loopless := ⟨fun _ h ↦ lowerAdj_irrefl K n _ h⟩

@[simp]
theorem lowerAdjGraph_adj (K : AbstractSimplicialComplex ι) (n : ℕ)
    (σ σ' : K.RealizationCell n) :
    (lowerAdjGraph K n).Adj σ σ' ↔ LowerAdj K σ σ' :=
  Iff.rfl

/-- If two `n`-simplices with `n > 0` are upper adjacent, then they are also lower adjacent. -/
theorem upperAdj_imp_lowerAdj {K : AbstractSimplicialComplex ι} {m : ℕ}
    {σ σ' : K.RealizationCell (m + 1)} (h : UpperAdj K (m + 1) σ σ') :
    LowerAdj K σ σ' := by
  classical
  rcases h with ⟨hne, γ, h1, h2⟩
  refine ⟨hne, ?_⟩
  have hcard1 : σ.1.1.card = m + 2 := σ.2
  have hcard2 : σ'.1.1.card = m + 2 := σ'.2
  have hcardg : γ.1.1.card = m + 3 := γ.2
  have hunion_sub : σ.1.1 ∪ σ'.1.1 ⊆ γ.1.1 := Finset.union_subset h1 h2
  have hunion_gt : m + 2 < (σ.1.1 ∪ σ'.1.1).card := by
    by_contra hle
    have hle' : (σ.1.1 ∪ σ'.1.1).card ≤ σ.1.1.card := by omega
    have heq1 : σ.1.1 = σ.1.1 ∪ σ'.1.1 :=
      Finset.eq_of_subset_of_card_le Finset.subset_union_left hle'
    have hsub : σ'.1.1 ⊆ σ.1.1 := heq1 ▸ Finset.subset_union_right
    have heq2 : σ'.1.1 = σ.1.1 :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    exact hne (RealizationCell.ext heq2.symm)
  have hinter_card : m + 1 ≤ (σ.1.1 ∩ σ'.1.1).card := by
    have hsum := Finset.card_union_add_card_inter σ.1.1 σ'.1.1
    have hunion_le : (σ.1.1 ∪ σ'.1.1).card ≤ m + 3 :=
      (Finset.card_le_card hunion_sub).trans_eq hcardg
    omega
  obtain ⟨τ, hτ_sub, hτ_card⟩ := Finset.exists_subset_card_eq hinter_card
  have hτ_ne : τ.Nonempty := Finset.card_pos.mp (by omega)
  have hτ_mem : τ ∈ K :=
    K.isRelLowerSet_faces.mem_of_le σ.1.2 (hτ_sub.trans Finset.inter_subset_left) hτ_ne
  exact ⟨⟨⟨τ, hτ_mem⟩, hτ_card⟩, hτ_sub.trans Finset.inter_subset_left,
    hτ_sub.trans Finset.inter_subset_right⟩

/-- Lower degree `d_n^l(σ)` of an `n`-simplex `σ`: the number of `(n - 1)`-faces of `σ`
for `n > 0` (and `0` for `n = 0`). -/
@[expose] def lowerDegree (K : AbstractSimplicialComplex ι) :
    ∀ {n : ℕ}, K.RealizationCell n → ℕ
  | 0, _ => 0
  | m + 1, σ => Set.ncard {γ : K.RealizationCell m | γ.1.1 ⊆ σ.1.1}

@[simp]
theorem lowerDegree_zero (K : AbstractSimplicialComplex ι) (σ : K.RealizationCell 0) :
    lowerDegree K σ = 0 :=
  rfl

/-- For every `n > 0`, the lower degree of an `n`-simplex equals `n + 1`. -/
theorem lowerDegree_succ (K : AbstractSimplicialComplex ι) (m : ℕ)
    (σ : K.RealizationCell (m + 1)) :
    lowerDegree K σ = m + 2 := by
  classical
  change Set.ncard {γ : K.RealizationCell m | γ.1.1 ⊆ σ.1.1} = m + 2
  let e : {γ : K.RealizationCell m | γ.1.1 ⊆ σ.1.1} ≃
      (σ.1.1.powersetCard (m + 1)) :=
    { toFun := fun ⟨γ, hγ⟩ ↦ ⟨γ.1.1, Finset.mem_powersetCard.mpr ⟨hγ, γ.2⟩⟩
      invFun := fun ⟨s, hs⟩ ↦
        let hsub := (Finset.mem_powersetCard.mp hs).1
        let hcard := (Finset.mem_powersetCard.mp hs).2
        let hne : s.Nonempty := Finset.card_pos.mp (by omega)
        ⟨⟨⟨s, K.isRelLowerSet_faces.mem_of_le σ.1.2 hsub hne⟩, hcard⟩, hsub⟩
      left_inv := fun ⟨γ, _⟩ ↦ Subtype.ext (RealizationCell.ext rfl)
      right_inv := fun ⟨s, _⟩ ↦ Subtype.ext rfl }
  have hncard : Set.ncard {γ : K.RealizationCell m | γ.1.1 ⊆ σ.1.1} =
      Fintype.card (σ.1.1.powersetCard (m + 1)) := by
    rw [Set.ncard_def, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr e
  rw [hncard, Fintype.card_coe, Finset.card_powersetCard, σ.2, Nat.choose_succ_self_right]

/-- Higher-order upper adjacency matrix `A_n^u`. -/
@[expose] def upperAdjMatrix (K : AbstractSimplicialComplex ι) (n : ℕ)
    [DecidableRel (UpperAdj K n)] :
    Matrix (K.RealizationCell n) (K.RealizationCell n) ℝ :=
  Matrix.of fun σ σ' ↦ if UpperAdj K n σ σ' then 1 else 0

@[simp]
theorem upperAdjMatrix_apply (K : AbstractSimplicialComplex ι) (n : ℕ)
    [DecidableRel (UpperAdj K n)] (σ σ' : K.RealizationCell n) :
    upperAdjMatrix K n σ σ' = if UpperAdj K n σ σ' then 1 else 0 :=
  rfl

/-- Higher-order lower adjacency matrix `A_n^l`. -/
@[expose] def lowerAdjMatrix (K : AbstractSimplicialComplex ι) (n : ℕ)
    [DecidableRel (LowerAdj K (n := n))] :
    Matrix (K.RealizationCell n) (K.RealizationCell n) ℝ :=
  Matrix.of fun σ σ' ↦ if LowerAdj K σ σ' then 1 else 0

@[simp]
theorem lowerAdjMatrix_apply (K : AbstractSimplicialComplex ι) (n : ℕ)
    [DecidableRel (LowerAdj K (n := n))] (σ σ' : K.RealizationCell n) :
    lowerAdjMatrix K n σ σ' = if LowerAdj K σ σ' then 1 else 0 :=
  rfl

/-- The lower neighborhood `\mathcal{N}^l(\sigma) = \{\sigma' \mid \sigma \smile \sigma'\}`
of an `n`-simplex `σ`. -/
@[expose] def lowerNeighborhood (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
    (n : ℕ) (σ : K.RealizationCell n) : Finset (K.RealizationCell n) :=
  let _ := Fintype.ofFinite (K.RealizationCell n)
  let _ := Classical.propDecidable
  Finset.univ.filter fun σ' ↦ LowerAdj K σ σ'

theorem lowerNeighborhood_def (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (n : ℕ) (σ : K.RealizationCell n) :
    lowerNeighborhood K n σ =
      let _ := Fintype.ofFinite (K.RealizationCell n)
      let _ := Classical.propDecidable
      Finset.univ.filter fun σ' ↦ LowerAdj K σ σ' :=
  rfl

@[simp]
theorem mem_lowerNeighborhood_iff (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (n : ℕ) (σ σ' : K.RealizationCell n) :
    σ' ∈ lowerNeighborhood K n σ ↔ LowerAdj K σ σ' := by
  classical
  rw [lowerNeighborhood_def]
  simp

theorem not_mem_lowerNeighborhood_self (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (n : ℕ) (σ : K.RealizationCell n) :
    σ ∉ lowerNeighborhood K n σ := by
  rw [mem_lowerNeighborhood_iff]
  exact lowerAdj_irrefl K n σ

@[simp]
theorem lowerNeighborhood_zero (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (σ : K.RealizationCell 0) :
    lowerNeighborhood K 0 σ = ∅ := by
  ext σ'
  simp

/-- Total lower-neighborhood volume `m_n = \sum_{\sigma} |\mathcal{N}^l(\sigma)|`. -/
@[expose] def totalLowerDegree (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
    (n : ℕ) : ℕ :=
  let _ := Fintype.ofFinite (K.RealizationCell n)
  ∑ σ : K.RealizationCell n, (lowerNeighborhood K n σ).card

theorem totalLowerDegree_def (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (n : ℕ) [h : Fintype (K.RealizationCell n)] :
    totalLowerDegree K n = ∑ σ : K.RealizationCell n, (lowerNeighborhood K n σ).card := by
  unfold totalLowerDegree
  rw [Subsingleton.elim (Fintype.ofFinite (K.RealizationCell n)) h]

@[simp]
theorem totalLowerDegree_zero (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] :
    totalLowerDegree K 0 = 0 := by
  classical
  let _ := Fintype.ofFinite (K.RealizationCell 0)
  rw [totalLowerDegree_def]
  simp

end Adjacency

section BoundaryMatrix

variable {ι : Type*} [LinearOrder ι]

/-- Signed incidence matrix `B_{n+1}` representing the ordered boundary operator `∂_{n+1}`
with rows indexed by `n`-simplices and columns by `(n+1)`-simplices. -/
@[expose] def boundaryMatrix (K : AbstractSimplicialComplex ι) (R : Type*) [Ring R] (n : ℕ) :
    Matrix (K.RealizationCell n) (K.RealizationCell (n + 1)) R :=
  Matrix.of fun d c ↦ TauCeti.OrderedSimplicialChain.boundaryCell R c d

@[simp]
theorem boundaryMatrix_apply (K : AbstractSimplicialComplex ι) (R : Type*) [Ring R]
    (n : ℕ) (d : K.RealizationCell n) (c : K.RealizationCell (n + 1)) :
    boundaryMatrix K R n d c = TauCeti.OrderedSimplicialChain.boundaryCell R c d :=
  rfl

theorem boundaryMatrix_apply_face (K : AbstractSimplicialComplex ι) (R : Type*) [Ring R]
    (n : ℕ) (c : K.RealizationCell (n + 1)) (k : Fin (n + 2)) :
    boundaryMatrix K R n (c.face k) c = (-1 : R) ^ (k : ℕ) :=
  TauCeti.OrderedSimplicialChain.boundaryCell_apply_face R c k

theorem boundaryMatrix_apply_of_not_subset (K : AbstractSimplicialComplex ι)
    (R : Type*) [Ring R] (n : ℕ) (c : K.RealizationCell (n + 1))
    (d : K.RealizationCell n) (h : ¬ d.1.1 ⊆ c.1.1) :
    boundaryMatrix K R n d c = 0 :=
  TauCeti.OrderedSimplicialChain.boundaryCell_apply_eq_zero_of_not_subset R c d h

/-- Matrix identity `B_n B_{n+1} = 0` from `∂_n ∘ ∂_{n+1} = 0`. -/
theorem boundaryMatrix_mul_boundaryMatrix (K : AbstractSimplicialComplex ι)
    (R : Type*) [CommRing R] (n : ℕ) [Fintype (K.RealizationCell (n + 1))] :
    boundaryMatrix K R n * boundaryMatrix K R (n + 1) = 0 := by
  classical
  ext τ γ
  rw [Matrix.mul_apply, Matrix.zero_apply]
  have hcomp := TauCeti.OrderedSimplicialChain.boundary_boundary (K := K) R n
  have happly := congrArg (fun f ↦ f (Finsupp.single γ (1 : R)) τ) hcomp
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.zero_apply,
    Finsupp.coe_zero, Pi.zero_apply] at happly
  rw [TauCeti.OrderedSimplicialChain.boundary_single_one] at happly
  have hsum :
      TauCeti.OrderedSimplicialChain.boundary R n
        (TauCeti.OrderedSimplicialChain.boundaryCell R γ) τ =
      ∑ σ : K.RealizationCell (n + 1),
        TauCeti.OrderedSimplicialChain.boundaryCell R σ τ *
          TauCeti.OrderedSimplicialChain.boundaryCell R γ σ := by
    have hexpand :
        TauCeti.OrderedSimplicialChain.boundaryCell (K := K) R γ =
          ∑ σ : K.RealizationCell (n + 1),
            TauCeti.OrderedSimplicialChain.boundaryCell R γ σ • Finsupp.single σ (1 : R) := by
      ext σ
      rw [Finsupp.finsetSum_apply]
      simp [Finsupp.single_apply]
    conv_lhs => rw [hexpand, map_sum]
    simp only [map_smul, TauCeti.OrderedSimplicialChain.boundary_single_one,
      Finsupp.finsetSum_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun σ _ ↦ mul_comm _ _
  rw [← happly, hsum]
  rfl

end BoundaryMatrix

end Papers.arxiv_2401_00699
