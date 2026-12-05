

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gonzalo Contreras-Aso, Regino Criado,
   Miguel Romance, "Beyond directed hypergraphs: heterogeneous hypergraphs and spectral
   centralities", arXiv:2403.11825, https://arxiv.org/abs/2403.11825, DOI:
   https://doi.org/10.1093/comnet/cnae037. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Directed
public import Papers.arxiv_2403_11825.Preliminaries

/-!
# Directed Hypergraphs, Block Adjacency Tensors, and Directed H-Eigenvector Centrality

Formalization of Section 4.2
(`Sections/directed_hypergraphs.tex`, `\label{subsec:acyclic-BF}`)
of Gonzalo Contreras-Aso, Regino Criado, and Miguel Romance,
*Beyond directed hypergraphs: heterogeneous hypergraphs and spectral centralities*
(`arXiv:2403.11825`), building on `PaperLib.Combinatorics.Hypergraph.Directed` and
`Papers.arxiv_2403_11825.Preliminaries`.

## Main declarations

- `Papers.arxiv_2403_11825.blockTranspose_append_apply`,
  `Papers.arxiv_2403_11825.transposed_directed_hypergraph_duality`,
  `Papers.arxiv_2403_11825.blockTranspose_blockAdjTensor_eq_one_iff`,
  `Papers.arxiv_2403_11825.transposed_directed_hypergraph_unique`,
  `Papers.arxiv_2403_11825.bHypergraph_blockTranspose_eq`,
  `Papers.arxiv_2403_11825.fHypergraph_blockTranspose_eq`:
  block-transposition duality, uniqueness of the reversed hypergraph, and B- and F-specializations.
- `Papers.arxiv_2403_11825.bHypergraphTransposeAdj`,
  `Papers.arxiv_2403_11825.bHypergraphTransposeAdj_eq_blockTranspose`,
  `Papers.arxiv_2403_11825.bHypergraphTransposeAdj_cons`,
  `Papers.arxiv_2403_11825.isNonneg_bHypergraphTransposeAdj`,
  `Papers.arxiv_2403_11825.bHypergraphTransposeAdj_eq_reduction`,
  `Papers.arxiv_2403_11825.contract_bHypergraphTransposeAdj_apply`,
  `Papers.arxiv_2403_11825.contract_bHypergraphTransposeAdj_apply_of_isBHypergraph_of_isUniform`,
  `Papers.arxiv_2403_11825.existsUnique_bHypergraph_hec`:
  transposed B-hypergraph adjacency tensor, reduction identity, contraction, and HEC uniqueness.
- `Papers.arxiv_2403_11825.fHypergraphMatrix`,
  `Papers.arxiv_2403_11825.fHypergraphMatrix_apply`,
  `Papers.arxiv_2403_11825.fHypergraphMatrix_nonneg`,
  `Papers.arxiv_2403_11825.bensonDigraph_bUniformReductionTensor_one_adj_iff`,
  `Papers.arxiv_2403_11825.contract_bUniformReductionTensor_one_eq_mulVec`,
  `Papers.arxiv_2403_11825.fHypergraphMatrix_mulVec_apply`,
  `Papers.arxiv_2403_11825.fHypergraphMatrix_apply_of_isFHypergraph_of_isUniform`,
  `Papers.arxiv_2403_11825.existsUnique_fHypergraph_centrality`,
  `Papers.arxiv_2403_11825.fHyperedge_factorial_erratum`:
  F-hypergraph projection matrix, linear reduction without uniformity, repaired uniform-F formula,
  centrality uniqueness, and eq. (IV.7) erratum disproof.
- `Papers.arxiv_2403_11825.IsDirectedHEC`,
  `Papers.arxiv_2403_11825.isDirectedHEC_iff_sum_edges`,
  `Papers.arxiv_2403_11825.isDirectedHEC_one_iff_bHypergraph`,
  `Papers.arxiv_2403_11825.isDirectedHEC_one_tail_iff_fHypergraph`,
  `Papers.arxiv_2403_11825.isDirectedHEC_smul`,
  `Papers.arxiv_2403_11825.existsUnique_isDirectedHEC_unitSphereNonneg`,
  `Papers.arxiv_2403_11825.exists_pos_smul_eq_of_isDirectedHEC`,
  `Papers.arxiv_2403_11825.spectralRadius_bUniformReductionTensor_pos`,
  `Papers.arxiv_2403_11825.eq_IV_8_head_tail_swap_not_uniform`,
  `Papers.arxiv_2403_11825.eq_IV_8_factorial_and_exponent_erratum`:
  directed HEC, edge-sum characterization, B- and F-specializations, rescalability, Perron–Frobenius
  existence/uniqueness/positivity, and eq. (IV.8) errata disproofs.
- `Papers.arxiv_2403_11825.tailUniformFinFour_directedHEC`,
  `Papers.arxiv_2403_11825.bHypergraphFinThree`,
  `Papers.arxiv_2403_11825.bHypergraphFinThree_properties`,
  `Papers.arxiv_2403_11825.fHypergraphFinThree`,
  `Papers.arxiv_2403_11825.fHypergraphFinThree_properties`:
  non-degenerate intended-domain joint witnesses.

## Source correspondence

- `Sections/directed_hypergraphs.tex`, `\label{subsec:acyclic-BF}`:
  - Definition 4.2 (lines 7–9): `DirectedHyperedge.{IsBHyperedge, IsFHyperedge}`,
    `DirectedHypergraph.{IsBHypergraph, IsFHypergraph}`
    (from `PaperLib.Combinatorics.Hypergraph.Directed`).
  - Eqs. (IV.1)–(IV.4) (lines 18–39): `DirectedHypergraph.blockAdjTensor`,
    `Hypermatrix.blockTranspose`, `blockTranspose_append_apply`.
  - Proposition 4.3 (`\label{prop:transposed-hypergraph}`, lines 44–46):
    `transposed_directed_hypergraph_duality`, `blockTranspose_blockAdjTensor_eq_one_iff`,
    `transposed_directed_hypergraph_unique`, `bHypergraph_blockTranspose_eq`,
    `fHypergraph_blockTranspose_eq`.
  - Section 4.2.1 (B-hypergraphs, eqs. (IV.5)–(IV.5b), Definition 4.4, lines 54–72):
    `bHypergraphTransposeAdj`, `bHypergraphTransposeAdj_eq_reduction`,
    `contract_bHypergraphTransposeAdj_apply`,
    `contract_bHypergraphTransposeAdj_apply_of_isBHypergraph_of_isUniform`,
    `existsUnique_bHypergraph_hec`.
  - Section 4.2.2 (F-hypergraphs, eqs. (IV.6)–(IV.7), lines 81–118):
    `fHypergraphMatrix`, `fHypergraphMatrix_apply`,
    `bensonDigraph_bUniformReductionTensor_one_adj_iff`,
    `contract_bUniformReductionTensor_one_eq_mulVec`, `fHypergraphMatrix_mulVec_apply`,
    `fHypergraphMatrix_apply_of_isFHypergraph_of_isUniform`,
    `existsUnique_fHypergraph_centrality`, `fHyperedge_factorial_erratum`.
  - Section 4.2.3 (General directed hypergraphs, Definition 4.5, eq. (IV.8), lines 126–143):
    `IsDirectedHEC`, `isDirectedHEC_iff_sum_edges`, `isDirectedHEC_one_iff_bHypergraph`,
    `isDirectedHEC_one_tail_iff_fHypergraph`, `isDirectedHEC_smul`,
    `existsUnique_isDirectedHEC_unitSphereNonneg`, `exists_pos_smul_eq_of_isDirectedHEC`,
    `spectralRadius_bUniformReductionTensor_pos`, `eq_IV_8_head_tail_swap_not_uniform`,
    `eq_IV_8_factorial_and_exponent_erratum`, `tailUniformFinFour_directedHEC`.
-/

@[expose] public section

namespace Papers.arxiv_2403_11825

open scoped Finset

private lemma finite_directedHyperedge {V : Type*} [Finite V] : Finite (DirectedHyperedge V) :=
  Finite.of_injective (fun e : DirectedHyperedge V ↦ (e.tail, e.head))
    fun _ _ h ↦ let ⟨h₁, h₂⟩ := Prod.mk.inj h; DirectedHyperedge.ext h₁ h₂

private lemma blockTranspose_blockAdjTensor_append_eq_ite {V : Type*} [DecidableEq V]
    (H : DirectedHypergraph V) (a b : ℕ) (u : Fin b → V) (v : Fin a → V) :
    Hypermatrix.blockTranspose a b (H.blockAdjTensor a b) (Fin.append u v) = by
      classical
      exact if ∃ e ∈ H.edges, Function.Injective u ∧ Finset.univ.image u = e.head ∧
          Function.Injective v ∧ Finset.univ.image v = e.tail then (1 : ℝ) else 0 := by
  classical
  rw [DirectedHypergraph.blockTranspose_blockAdjTensor, DirectedHypergraph.blockAdjTensor_apply]
  simp only [Fin.append_left, Fin.append_right]
  split_ifs with h1 h2 h3
  · rfl
  · exfalso; apply h2; obtain ⟨e, he, hu1, hu2, hv1, hv2⟩ := h1
    exact ⟨e.reverse, he, hu1, by rw [DirectedHyperedge.reverse_head]; convert hu2,
      hv1, by rw [DirectedHyperedge.reverse_tail]; convert hv2⟩
  · exfalso; apply h1; obtain ⟨e, he, hu1, hu2, hv1, hv2⟩ := h3
    exact ⟨e.reverse, by simpa using he, hu1, by rw [DirectedHyperedge.reverse_tail]; convert hu2,
      hv1, by rw [DirectedHyperedge.reverse_head]; convert hv2⟩
  · rfl

private lemma bUniformReductionTensor_cons_of_injective_dec {V : Type*} [Fintype V]
    [DecidableEq V] (H : DirectedHypergraph V) (mB mF : ℕ) (j : V) {i : Fin mB → V}
    (hi : Function.Injective i) :
    H.bUniformReductionTensor mB mF (Fin.cons j i) =
      (Set.ncard { e ∈ H.edges |
        e.tail = Finset.univ.image i ∧ j ∈ e.head ∧ e.head.card ≤ mF } : ℝ) := by
  rw [DirectedHypergraph.bUniformReductionTensor_cons_of_injective H mB mF j hi]
  congr 2; ext e; simp only [Set.mem_ofPred_eq]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  have himg : (@Finset.image (Fin mB) V (fun a b ↦ Classical.propDecidable (a = b)) i Finset.univ) =
      Finset.univ.image i := by ext v; simp only [Finset.mem_image]
  exact Eq.to_iff (congrArg (e.tail = ·) himg)

private lemma set_filter_eq_singleton_of_four {α : Type*} {P : α → Prop} {e0 e1 e2 e3 e₀ : α}
    {S : Set α} (hS : ∀ e, e ∈ S ↔ e = e0 ∨ e = e1 ∨ e = e2 ∨ e = e3) (he₀ : e₀ ∈ S) (hP₀ : P e₀)
    (h0 : P e0 → e0 = e₀) (h1 : P e1 → e1 = e₀) (h2 : P e2 → e2 = e₀) (h3 : P e3 → e3 = e₀) :
    { e ∈ S | P e } = {e₀} := by
  ext e; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun ⟨he, hPe⟩ ↦ ?_, fun h ↦ h ▸ ⟨he₀, hP₀⟩⟩
  rcases (hS e).mp he with rfl | rfl | rfl | rfl; exacts [h0 hPe, h1 hPe, h2 hPe, h3 hPe]

private lemma set_filter_eq_singleton_of_three {α : Type*} {P : α → Prop} {e0 e1 e2 e₀ : α}
    {S : Set α} (hS : ∀ e, e ∈ S ↔ e = e0 ∨ e = e1 ∨ e = e2) (he₀ : e₀ ∈ S) (hP₀ : P e₀)
    (h0 : P e0 → e0 = e₀) (h1 : P e1 → e1 = e₀) (h2 : P e2 → e2 = e₀) : { e ∈ S | P e } = {e₀} := by
  ext e; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun ⟨he, hPe⟩ ↦ ?_, fun h ↦ h ▸ ⟨he₀, hP₀⟩⟩
  rcases (hS e).mp he with rfl | rfl | rfl; exacts [h0 hPe, h1 hPe, h2 hPe]

private lemma isStronglyConnected_fin3_of_cycle {G : Digraph (Fin 3)}
    (h02 : G.Adj 0 2) (h21 : G.Adj 2 1) (h10 : G.Adj 1 0) : G.IsStronglyConnected := fun u v ↦ by
  fin_cases u <;> fin_cases v
  exacts [.refl, (Relation.ReflTransGen.single h02).tail h21, Relation.ReflTransGen.single h02,
    Relation.ReflTransGen.single h10, .refl, (Relation.ReflTransGen.single h10).tail h02,
    (Relation.ReflTransGen.single h21).tail h10, Relation.ReflTransGen.single h21, .refl]

/-! ### Section 1: Transposed directed hypergraph and block-transposition duality -/

section TransposedDirectedHypergraph

/-- Evaluating `(a, b)`-block transpose on `Fin.append u v` swaps the blocks to `Fin.append v u`. -/
theorem blockTranspose_append_apply {V R : Type*} (a b : ℕ) (T : Hypermatrix (a + b) V R)
    (u : Fin b → V) (v : Fin a → V) :
    Hypermatrix.blockTranspose a b T (Fin.append u v) = T (Fin.append v u) := by
  rw [Hypermatrix.blockTranspose_apply]; congr 1; funext k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp [Fin.append_left, Fin.append_right]

/-- **Transposed directed hypergraph duality**: the `(a, b)`-block transpose of
`H.blockAdjTensor a b` equals the `(b, a)`-block adjacency tensor of `H.reverse`. -/
theorem transposed_directed_hypergraph_duality {V : Type*} (H : DirectedHypergraph V) (a b : ℕ) :
    Hypermatrix.blockTranspose a b (H.blockAdjTensor a b) = H.reverse.blockAdjTensor b a :=
  H.blockTranspose_blockAdjTensor a b

/-- Entrywise characterization of the `(a, b)`-block transpose of `H.blockAdjTensor a b`. -/
theorem blockTranspose_blockAdjTensor_eq_one_iff {V : Type*} (H : DirectedHypergraph V) (a b : ℕ)
    (m : Fin (b + a) → V) :
    Hypermatrix.blockTranspose a b (H.blockAdjTensor a b) m = 1 ↔
      ∃ e ∈ H.edges,
        Function.Injective (fun j : Fin b ↦ m (Fin.castAdd a j)) ∧
        (by classical exact Finset.univ.image (fun j : Fin b ↦ m (Fin.castAdd a j))) = e.head ∧
        Function.Injective (fun i : Fin a ↦ m (Fin.natAdd b i)) ∧
        (by classical exact Finset.univ.image (fun i : Fin a ↦ m (Fin.natAdd b i))) = e.tail := by
  rw [transposed_directed_hypergraph_duality, DirectedHypergraph.blockAdjTensor_eq_one_iff]
  exact ⟨fun ⟨e, he, hj1, hj2, hi1, hi2⟩ ↦ ⟨e.reverse, he, hj1, hj2, hi1, hi2⟩,
    fun ⟨e, he, hj1, hj2, hi1, hi2⟩ ↦ ⟨e.reverse, by simpa using he, hj1, hj2, hi1, hi2⟩⟩

/-- **Uniqueness of the transposed directed hypergraph**: `H'.blockAdjTensor b a` matches the
`(a, b)`-block transpose of `H.blockAdjTensor a b` for all `a, b : ℕ` iff `H' = H.reverse`. -/
theorem transposed_directed_hypergraph_unique {V : Type*} (H H' : DirectedHypergraph V) :
    (∀ a b : ℕ, H'.blockAdjTensor b a = Hypermatrix.blockTranspose a b (H.blockAdjTensor a b)) ↔
      H' = H.reverse := by
  classical
  refine ⟨fun h ↦ ?_, fun h a b ↦ by rw [h, transposed_directed_hypergraph_duality]⟩
  ext e; let b := e.tail.card; let a := e.head.card
  let fT : Fin b → V := fun j ↦ (e.tail.equivFin.symm j : V)
  let fH : Fin a → V := fun i ↦ (e.head.equivFin.symm i : V)
  have hfT_inj : Function.Injective fT := fun _ _ h ↦ e.tail.equivFin.symm.injective (Subtype.ext h)
  have hfH_inj : Function.Injective fH := fun _ _ h ↦ e.head.equivFin.symm.injective (Subtype.ext h)
  have hImg : ∀ (s : Finset V), Finset.univ.image (fun j : Fin s.card ↦ (s.equivFin.symm j : V)) =
      s := fun s ↦ by
    ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (s.equivFin.symm j).2, fun hv ↦ ⟨s.equivFin ⟨v, hv⟩, by simp⟩⟩
  have hmem_iff : ∀ K : DirectedHypergraph V,
      K.blockAdjTensor b a (Fin.append fT fH) = 1 ↔ e ∈ K.edges := fun K ↦ by
    rw [DirectedHypergraph.blockAdjTensor_eq_one_iff]; simp only [Fin.append_left, Fin.append_right]
    refine ⟨fun ⟨e', he', _, ht, _, hh⟩ ↦ ?_, fun he ↦
      ⟨e, he, hfT_inj, by convert hImg e.tail, hfH_inj, by convert hImg e.head⟩⟩
    exact (DirectedHyperedge.ext (ht.symm.trans (by convert hImg e.tail))
      (hh.symm.trans (by convert hImg e.head))) ▸ he'
  rw [← hmem_iff H', ← hmem_iff H.reverse, h a b, transposed_directed_hypergraph_duality]

/-- Specialization of block-transposition duality to `m`-uniform B-hypergraphs (`a = m - 1`,
`b = 1`), moving the singleton head index to mode `0` and exchanging B- with F-hypergraphs. -/
theorem bHypergraph_blockTranspose_eq {V : Type*} (H : DirectedHypergraph V) (m : ℕ) :
    Hypermatrix.blockTranspose (m - 1) 1 (H.blockAdjTensor (m - 1) 1) =
      H.reverse.blockAdjTensor 1 (m - 1) ∧
    (∀ (j : V) (i : Fin (m - 1) → V),
      Hypermatrix.blockTranspose (m - 1) 1 (H.blockAdjTensor (m - 1) 1) (Fin.append ![j] i) =
        H.blockAdjTensor (m - 1) 1 (Fin.append i ![j])) ∧
    (H.reverse.IsFHypergraph ↔ H.IsBHypergraph) :=
  ⟨transposed_directed_hypergraph_duality H (m - 1) 1,
    fun j i ↦ blockTranspose_append_apply (m - 1) 1 (H.blockAdjTensor (m - 1) 1) ![j] i,
    H.isFHypergraph_reverse_iff⟩

/-- Specialization of block-transposition duality to `m`-uniform F-hypergraphs (`a = 1`,
`b = m - 1`), moving the singleton tail index to the last mode and exchanging F- with
B-hypergraphs. -/
theorem fHypergraph_blockTranspose_eq {V : Type*} (H : DirectedHypergraph V) (m : ℕ) :
    Hypermatrix.blockTranspose 1 (m - 1) (H.blockAdjTensor 1 (m - 1)) =
      H.reverse.blockAdjTensor (m - 1) 1 ∧
    (∀ (i : V) (j : Fin (m - 1) → V),
      Hypermatrix.blockTranspose 1 (m - 1) (H.blockAdjTensor 1 (m - 1)) (Fin.append j ![i]) =
        H.blockAdjTensor 1 (m - 1) (Fin.append ![i] j)) ∧
    (H.reverse.IsBHypergraph ↔ H.IsFHypergraph) :=
  ⟨transposed_directed_hypergraph_duality H 1 (m - 1),
    fun i j ↦ blockTranspose_append_apply 1 (m - 1) (H.blockAdjTensor 1 (m - 1)) j ![i],
    H.isBHypergraph_reverse_iff⟩

end TransposedDirectedHypergraph

/-! ### Section 2: B-hypergraphs, transposed adjacency tensor, contraction, and HEC -/
section BHypergraphs

/-- The transposed `(mB, 1)`-block adjacency tensor of order `mB + 1` of `H`, placing the
singleton head index in mode `0` and the `mB` tail indices in modes `1, …, mB`. -/
noncomputable def bHypergraphTransposeAdj {V : Type*} (H : DirectedHypergraph V) (mB : ℕ) :
    Hypermatrix (mB + 1) V ℝ :=
  (H.blockAdjTensor mB 1).transposeTensor (Hypermatrix.blockSwapPerm mB 1)
theorem bHypergraphTransposeAdj_def {V : Type*} (H : DirectedHypergraph V) (mB : ℕ) :
    bHypergraphTransposeAdj H mB =
      (H.blockAdjTensor mB 1).transposeTensor (Hypermatrix.blockSwapPerm mB 1) := rfl
@[simp, grind =] theorem bHypergraphTransposeAdj_apply {V : Type*} (H : DirectedHypergraph V)
    (mB : ℕ) (x : Fin (mB + 1) → V) :
    bHypergraphTransposeAdj H mB x = H.blockAdjTensor mB 1 (x ∘ Hypermatrix.blockSwapPerm mB 1) :=
  rfl

/-- Compatibility between `bHypergraphTransposeAdj H mB` (order `mB + 1`) and
`Hypermatrix.blockTranspose mB 1 (H.blockAdjTensor mB 1)` (order `1 + mB`). -/
theorem bHypergraphTransposeAdj_eq_blockTranspose {V : Type*} (H : DirectedHypergraph V) (mB : ℕ)
    (x : Fin (mB + 1) → V) :
    bHypergraphTransposeAdj H mB x =
      Hypermatrix.blockTranspose mB 1 (H.blockAdjTensor mB 1)
        (x ∘ finCongr (Nat.add_comm 1 mB)) := rfl

/-- On `Fin.cons j i`, `bHypergraphTransposeAdj H mB` evaluates `H.blockAdjTensor mB 1` on
`Fin.append i ![j]`. -/
theorem bHypergraphTransposeAdj_cons {V : Type*} (H : DirectedHypergraph V) (mB : ℕ) (j : V)
    (i : Fin mB → V) :
    bHypergraphTransposeAdj H mB (Fin.cons j i) = H.blockAdjTensor mB 1 (Fin.append i ![j]) := by
  rw [bHypergraphTransposeAdj_apply]; congr 1; funext k
  refine Fin.addCases (fun r ↦ ?_) (fun r ↦ ?_) k
  · have hsucc : finCongr (Nat.add_comm 1 mB) (Fin.natAdd 1 r) = r.succ := by ext; simp
    simp [hsucc]
  · fin_cases r
    have hzero : finCongr (Nat.add_comm 1 mB) (Fin.castAdd mB (0 : Fin 1)) = 0 := by ext; simp
    simp [hzero]

/-- `bHypergraphTransposeAdj H mB` is entrywise nonnegative. -/
theorem isNonneg_bHypergraphTransposeAdj {V : Type*} (H : DirectedHypergraph V) (mB : ℕ) :
    (bHypergraphTransposeAdj H mB).IsNonneg :=
  (H.isNonneg_blockAdjTensor mB 1).transposeTensor (Hypermatrix.blockSwapPerm mB 1)

/-- The `mF = 1` specialization `H.bUniformReductionTensor mB 1` coincides identically with
`bHypergraphTransposeAdj H mB`. -/
theorem bHypergraphTransposeAdj_eq_reduction {V : Type*} [Fintype V] (H : DirectedHypergraph V)
    (mB : ℕ) : bHypergraphTransposeAdj H mB = H.bUniformReductionTensor mB 1 := by
  funext x
  rw [bHypergraphTransposeAdj_eq_blockTranspose, DirectedHypergraph.bUniformReductionTensor_apply,
    Finset.sum_range_one]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, Fintype.sum_unique]
  congr 1; funext k
  refine Fin.addCases (fun r ↦ ?_) (fun r ↦ ?_) k
  · fin_cases r
    have hzero : finCongr (Nat.add_comm 1 mB) (Fin.castAdd mB (0 : Fin 1)) = 0 := by ext; simp
    simp [hzero]
  · have hsucc : finCongr (Nat.add_comm 1 mB) (Fin.natAdd 1 r) = r.succ := by ext; simp
    simp [hsucc, Fin.tail]

/-- **Exact contraction formula for B-hypergraphs**: contracting `bHypergraphTransposeAdj H mB` with
`c` at `j` equals `mB!` times the sum of `∏ v ∈ e.tail, c v` over edges with `|e.tail| = mB` and
`e.head = {j}`. -/
theorem contract_bHypergraphTransposeAdj_apply {V : Type*} [Fintype V] (H : DirectedHypergraph V)
    (mB : ℕ) (c : V → ℝ) (j : V) :
    Hypermatrix.contract (bHypergraphTransposeAdj H mB) c j =
      (mB.factorial : ℝ) *
        ∑ᶠ e ∈ { e ∈ H.edges | e.tail.card = mB ∧ e.head = {j} }, ∏ v ∈ e.tail, c v := by
  rw [bHypergraphTransposeAdj_eq_reduction,
    DirectedHypergraph.contract_bUniformReductionTensor_apply]
  have hset : { e ∈ H.edges | e.tail.card = mB ∧ e.head.card ≤ 1 ∧ j ∈ e.head } =
      { e ∈ H.edges | e.tail.card = mB ∧ e.head = {j} } := by
    ext e; simp only [Set.mem_ofPred_eq]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
      ⟨fun ⟨hle, hj⟩ ↦ Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hj, fun v hv ↦ Finset.card_le_one.mp hle v hv j hj⟩, fun h ↦ h ▸ ⟨by simp, by simp⟩⟩
  rw [hset]

/-- Specialization of `contract_bHypergraphTransposeAdj_apply` to an `(mB + 1)`-uniform
B-hypergraph, summing over all `e ∈ H.edges` with `j ∈ e.head`. -/
theorem contract_bHypergraphTransposeAdj_apply_of_isBHypergraph_of_isUniform {V : Type*}
    [Fintype V] {H : DirectedHypergraph V} {mB : ℕ} (hB : H.IsBHypergraph)
    (hU : H.IsUniform (mB + 1)) (c : V → ℝ) (j : V) :
    Hypermatrix.contract (bHypergraphTransposeAdj H mB) c j =
      (mB.factorial : ℝ) * ∑ᶠ e ∈ { e ∈ H.edges | j ∈ e.head }, ∏ v ∈ e.tail, c v := by
  rw [contract_bHypergraphTransposeAdj_apply]
  have hset : { e ∈ H.edges | e.tail.card = mB ∧ e.head = {j} } =
      { e ∈ H.edges | j ∈ e.head } := by
    ext e; simp only [Set.mem_ofPred_eq]; refine and_congr_right fun he ↦ ?_
    have hhead : e.head.card = 1 := hB e he; have hsize : e.tail.card + e.head.card = mB + 1 :=
      hU e he
    exact ⟨fun ⟨_, hEq⟩ ↦ hEq ▸ Finset.mem_singleton_self j,
      fun hj ↦ ⟨by omega, Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hj, fun v hv ↦ Finset.card_le_one.mp hhead.le v hv j hj⟩⟩⟩
  rw [hset]

/-- **Existence and uniqueness of B-hypergraph HEC**: for `1 ≤ mB` on nonempty finite `V`, strong
connectivity of `(bHypergraphTransposeAdj H mB).bensonDigraph` yields a unique unit-sphere HEC
vector of `(H.blockAdjTensor mB 1, blockSwapPerm mB 1)`. -/
theorem existsUnique_bHypergraph_hec {V : Type*} [Fintype V] [Nonempty V]
    (H : DirectedHypergraph V) {mB : ℕ} (hmB : 1 ≤ mB)
    (hConn : (bHypergraphTransposeAdj H mB).bensonDigraph.IsStronglyConnected) :
    ∃! c : V → ℝ, c ∈ Hypermatrix.unitSphereNonneg (mB + 1) V ∧
      IsHEigenvectorCentrality (H.blockAdjTensor mB 1) (Hypermatrix.blockSwapPerm mB 1) c :=
  existsUnique_isHEigenvectorCentrality_unitSphereNonneg (Nat.succ_le_succ hmB)
    (H.isNonneg_blockAdjTensor mB 1) hConn

end BHypergraphs

/-! ### Section 3: F-hypergraphs, pairwise projection matrix, and eq. (IV.7) erratum -/
section FHypergraphs

/-- The pairwise projection matrix `M : Matrix V V ℝ` of `H` for F-hyperedges of head size `≤ mF`,
defined as the `mB = 1` specialization of `H.bUniformReductionTensor`. -/
noncomputable def fHypergraphMatrix {V : Type*} [Fintype V] (H : DirectedHypergraph V) (mF : ℕ) :
    Matrix V V ℝ := Matrix.of fun j i ↦ H.bUniformReductionTensor 1 mF ![j, i]
theorem fHypergraphMatrix_def {V : Type*} [Fintype V] (H : DirectedHypergraph V) (mF : ℕ) :
    fHypergraphMatrix H mF = Matrix.of fun j i ↦ H.bUniformReductionTensor 1 mF ![j, i] := rfl
theorem fHypergraphMatrix_apply_eq_reduction {V : Type*} [Fintype V] (H : DirectedHypergraph V)
    (mF : ℕ) (j i : V) : fHypergraphMatrix H mF j i = H.bUniformReductionTensor 1 mF ![j, i] := rfl

/-- Exact unweighted edge-count formula for `fHypergraphMatrix H mF j i`: the number of edges
`e ∈ H.edges` with `e.tail = {i}`, `j ∈ e.head`, and `e.head.card ≤ mF`. -/
@[simp, grind =] theorem fHypergraphMatrix_apply {V : Type*} [Fintype V] (H : DirectedHypergraph V)
    (mF : ℕ) (j i : V) :
    fHypergraphMatrix H mF j i =
      (Set.ncard { e ∈ H.edges | e.tail = {i} ∧ j ∈ e.head ∧ e.head.card ≤ mF } : ℝ) := by
  classical
  have hcons : (![j, i] : Fin 2 → V) = Fin.cons j (![i] : Fin 1 → V) := by
    funext k; fin_cases k <;> rfl
  have hinj : Function.Injective (![i] : Fin 1 → V) := fun a b _ ↦ Subsingleton.elim a b
  rw [fHypergraphMatrix_apply_eq_reduction, hcons,
    DirectedHypergraph.bUniformReductionTensor_cons_of_injective H 1 mF j hinj]
  have himg : (by classical exact Finset.univ.image (![i] : Fin 1 → V)) = ({i} : Finset V) := by
    classical ext v; simp [eq_comm]
  simp_rw [himg]

/-- Every entry of `fHypergraphMatrix H mF` is nonnegative. -/
theorem fHypergraphMatrix_nonneg {V : Type*} [Fintype V] (H : DirectedHypergraph V) (mF : ℕ)
    (j i : V) : 0 ≤ fHypergraphMatrix H mF j i := by
  rw [fHypergraphMatrix_apply]; exact Nat.cast_nonneg _

/-- Adjacency in `(H.bUniformReductionTensor 1 mF).bensonDigraph` coincides with strict positivity
of `fHypergraphMatrix H mF`. -/
theorem bensonDigraph_bUniformReductionTensor_one_adj_iff {V : Type*} [Fintype V]
    (H : DirectedHypergraph V) (mF : ℕ) (j i : V) :
    (H.bUniformReductionTensor 1 mF).bensonDigraph.Adj j i ↔ 0 < fHypergraphMatrix H mF j i := by
  rw [Hypermatrix.bensonDigraph_adj_iff_bensonMatrix_pos (by omega)
    (H.isNonneg_bUniformReductionTensor 1 mF), Hypermatrix.bensonMatrix_apply_two,
    fHypergraphMatrix_apply_eq_reduction]

/-- **Reduction of F-hypergraph centrality to linear matrix multiplication**: for arbitrary head
sizes `≤ mF` (with no uniformity restriction), contracting `H.bUniformReductionTensor 1 mF` with
`c` equals `(fHypergraphMatrix H mF).mulVec c`. -/
theorem contract_bUniformReductionTensor_one_eq_mulVec {V : Type*} [Fintype V]
    (H : DirectedHypergraph V) (mF : ℕ) (c : V → ℝ) :
    Hypermatrix.contract (H.bUniformReductionTensor 1 mF) c =
      (fHypergraphMatrix H mF).mulVec c := by
  funext j; rw [Hypermatrix.contract_apply_succ, Matrix.mulVec, dotProduct]
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) V) _
    (fun i ↦ fHypergraphMatrix H mF j i * c i) fun t ↦ ?_
  have ht : Fin.cons j t = ![j, t 0] := by funext k; fin_cases k <;> rfl
  rw [ht, ← fHypergraphMatrix_apply_eq_reduction, Fin.prod_univ_one]; rfl

/-- Componentwise hyperedge-sum expansion of `(fHypergraphMatrix H mF).mulVec c`. -/
theorem fHypergraphMatrix_mulVec_apply {V : Type*} [Fintype V] (H : DirectedHypergraph V) (mF : ℕ)
    (c : V → ℝ) (j : V) :
    (fHypergraphMatrix H mF).mulVec c j =
      ∑ᶠ e ∈ { e ∈ H.edges | e.tail.card = 1 ∧ e.head.card ≤ mF ∧ j ∈ e.head },
        ∏ v ∈ e.tail, c v := by
  rw [← contract_bUniformReductionTensor_one_eq_mulVec,
    DirectedHypergraph.contract_bUniformReductionTensor_apply]; simp

/-- **Repaired factorial formula for `(m' + 2)`-uniform F-hypergraphs**: for an `(m' + 2)`-uniform
F-hypergraph (`m = m' + 2`), `fHypergraphMatrix H (m' + 1) j i` equals `(m'!)⁻¹` (i.e.
`1 / (m - 2)!`, not `1 / (m - 1)!`) times the sum over the `m'` auxiliary head coordinates. -/
theorem fHypergraphMatrix_apply_of_isFHypergraph_of_isUniform {V : Type*} [Fintype V]
    {H : DirectedHypergraph V} {m' : ℕ} (hF : H.IsFHypergraph) (hU : H.IsUniform (m' + 2))
    (j i : V) : fHypergraphMatrix H (m' + 1) j i = ((m'.factorial : ℝ)⁻¹) * ∑ y : Fin m' → V,
      Hypermatrix.blockTranspose 1 (m' + 1) (H.blockAdjTensor 1 (m' + 1))
        (DirectedHypergraph.headTailIndex m' 1 j y ![i]) := by
  rw [fHypergraphMatrix_apply_eq_reduction, DirectedHypergraph.bUniformReductionTensor_apply,
    Finset.sum_eq_single m']
  · have ht : Fin.tail (![j, i] : Fin 2 → V) = ![i] := by funext k; fin_cases k; rfl
    rw [ht]; rfl
  · intro k hk hne
    have hlt : k < m' := by have := Finset.mem_range.mp hk; omega
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun y _ ↦ ?_)
    rw [DirectedHypergraph.blockTranspose_blockAdjTensor,
      DirectedHypergraph.blockAdjTensor_eq_zero_iff]
    rintro ⟨e, he, hinj_h, himg_h, _, _⟩
    have hcard_h : e.reverse.head.card = k + 1 := by
      classical
      have h1 := congrArg Finset.card himg_h
      rw [Finset.card_image_of_injective _ hinj_h, Finset.card_univ, Fintype.card_fin] at h1
      exact h1.symm
    have h1 : e.reverse.tail.card = 1 := hF e.reverse he
    have h2 : e.reverse.tail.card + e.reverse.head.card = m' + 2 := hU e.reverse he; omega
  · exact fun hnot ↦ (hnot (Finset.mem_range.mpr (Nat.lt_succ_self m'))).elim

/-- **Existence and uniqueness of F-hypergraph centrality**: if
`(H.bUniformReductionTensor 1 mF).bensonDigraph` is strongly connected on nonempty finite `V`,
then `fHypergraphMatrix H mF` has a unique positive `ℓ_2`-unit-norm eigenvector with eigenvalue
`(H.bUniformReductionTensor 1 mF).spectralRadius`. -/
theorem existsUnique_fHypergraph_centrality {V : Type*} [Fintype V] [Nonempty V]
    (H : DirectedHypergraph V) (mF : ℕ)
    (hConn : (H.bUniformReductionTensor 1 mF).bensonDigraph.IsStronglyConnected) :
    ∃! c : V → ℝ, c ∈ Hypermatrix.unitSphereNonneg 2 V ∧ c ∈ Hypermatrix.posOrthant V ∧
      (fHypergraphMatrix H mF).mulVec c = (H.bUniformReductionTensor 1 mF).spectralRadius • c := by
  have hNonneg := H.isNonneg_bUniformReductionTensor 1 mF
  have hIrr := Hypermatrix.isWeaklyIrreducible_of_isStronglyConnected_bensonDigraph (by omega) hConn
  obtain ⟨c, hc_sph, hc_pos, hc_eig⟩ :=
    Hypermatrix.exists_isEigenvector_spectralRadius_posOrthant_of_isWeaklyIrreducible
      (by omega) hNonneg hIrr
  have hmul_c : (fHypergraphMatrix H mF).mulVec c =
      (H.bUniformReductionTensor 1 mF).spectralRadius • c := by
    rw [← contract_bUniformReductionTensor_one_eq_mulVec, hc_eig.2]; simp
  refine ⟨c, ⟨hc_sph, hc_pos, hmul_c⟩, fun d ⟨hd_sph, hd_pos, hmul_d⟩ ↦ ?_⟩
  obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
  have hd_eig : (H.bUniformReductionTensor 1 mF).IsEigenvector
      (H.bUniformReductionTensor 1 mF).spectralRadius d :=
    ⟨fun h0 ↦ (hd_pos v₀).ne' (congrFun h0 v₀), by
      rw [contract_bUniformReductionTensor_one_eq_mulVec, hmul_d]; simp⟩
  exact Hypermatrix.eq_of_isEigenvector_of_mem_unitSphereNonneg_of_mem_posOrthant
    (by omega) hNonneg hIrr hd_sph hc_sph hd_pos hc_pos hd_eig hc_eig

/-- **Erratum counterexample for the `1 / (m - 1)!` denominator in F-hypergraph centrality**:
for `e = ({0}, {1, 2})` on `Fin 3` (`3`-uniform F-hypergraph) and `c = ![1, 1, 1]`, the exact
combinatorial sum and repaired `(3 - 2)!` formula both yield `1`, whereas dividing by `(3 - 1)!`
yields `1 / 2 ≠ 1`. -/
theorem fHyperedge_factorial_erratum :
    let e : DirectedHyperedge (Fin 3) := ⟨{0}, {1, 2}, by decide, by decide, by decide⟩
    let H : DirectedHypergraph (Fin 3) := ⟨{e}⟩
    let c : Fin 3 → ℝ := ![1, 1, 1]
    let S : ℝ := ∑ j₃ : Fin 3, ∑ i : Fin 3,
      Hypermatrix.blockTranspose 1 2 (H.blockAdjTensor 1 2)
        (DirectedHypergraph.headTailIndex 1 1 1 ![j₃] ![i]) * c i
    H.IsFHypergraph ∧ H.IsUniform 3 ∧ (fHypergraphMatrix H 2).mulVec c 1 = 1 ∧
      (∑ᶠ e' ∈ { e' ∈ H.edges | e'.tail.card = 1 ∧ (1 : Fin 3) ∈ e'.head },
        ∏ v ∈ e'.tail, c v) = 1 ∧
      ((3 - 2).factorial : ℝ)⁻¹ * S = 1 ∧ ((3 - 1).factorial : ℝ)⁻¹ * S = 1 / 2 ∧
      ((3 - 1).factorial : ℝ)⁻¹ * S ≠ 1 := by
  intro e H c S
  have hF : H.IsFHypergraph := fun e' he' ↦ by
    have hEq : e' = e := he'; subst hEq; rw [DirectedHyperedge.isFHyperedge_iff]; decide
  have hU : H.IsUniform 3 := fun e' he' ↦ by
    have hEq : e' = e := he'; subst hEq; decide
  have hterm : ∀ j₃ i : Fin 3, Hypermatrix.blockTranspose 1 2 (H.blockAdjTensor 1 2)
      (DirectedHypergraph.headTailIndex 1 1 1 ![j₃] ![i]) = if j₃ = 2 ∧ i = 0 then 1 else 0 :=
    fun j₃ i ↦ by
      rw [DirectedHypergraph.headTailIndex_def, blockTranspose_blockAdjTensor_append_eq_ite]
      have hcons_eq : Fin.cons (1 : Fin 3) ![j₃] = ![1, j₃] := by funext k; fin_cases k <;> rfl
      rw [hcons_eq]
      have hiff : (∃ e' ∈ H.edges, Function.Injective (![1, j₃] : Fin 2 → Fin 3) ∧
          Finset.univ.image (![1, j₃] : Fin 2 → Fin 3) = e'.head ∧
          Function.Injective (![i] : Fin 1 → Fin 3) ∧
          Finset.univ.image (![i] : Fin 1 → Fin 3) = e'.tail) ↔ (j₃ = 2 ∧ i = 0) := by
        have hmem1 : ∀ e', e' ∈ H.edges ↔ e' = e := fun _ ↦ .rfl
        simp only [hmem1, exists_eq_left]; fin_cases j₃ <;> fin_cases i <;> decide
      simp only [hiff]
  have hS : S = 1 := by simp only [S, hterm, Fin.sum_univ_three]; norm_num [c]
  have hmul : (fHypergraphMatrix H 2).mulVec c 1 = 1 := by
    rw [Matrix.mulVec, dotProduct]
    have hrow : ∀ i : Fin 3, fHypergraphMatrix H 2 1 i = if i = 0 then 1 else 0 := fun i ↦ by
      rw [fHypergraphMatrix_apply_of_isFHypergraph_of_isUniform hF hU]
      have hfun : (∑ y : Fin 1 → Fin 3, Hypermatrix.blockTranspose 1 2 (H.blockAdjTensor 1 2)
          (DirectedHypergraph.headTailIndex 1 1 1 y ![i])) =
          ∑ j₃ : Fin 3, Hypermatrix.blockTranspose 1 2 (H.blockAdjTensor 1 2)
            (DirectedHypergraph.headTailIndex 1 1 1 ![j₃] ![i]) :=
        Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 3)) _ _ fun y ↦ by
          congr 1; funext k; fin_cases k <;> rfl
      rw [hfun]; simp_rw [hterm]; fin_cases i <;> simp
    simp_rw [hrow]; simp [c]
  have hcomb : (∑ᶠ e' ∈ { e' ∈ H.edges | e'.tail.card = 1 ∧ (1 : Fin 3) ∈ e'.head },
      ∏ v ∈ e'.tail, c v) = 1 := by
    have hset : { e' ∈ H.edges | e'.tail.card = 1 ∧ (1 : Fin 3) ∈ e'.head } =
        { e' ∈ H.edges | e'.tail.card = 1 ∧ e'.head.card ≤ 2 ∧ (1 : Fin 3) ∈ e'.head } := by
      ext e'; simp only [Set.mem_ofPred_eq]; refine and_congr_right fun he' ↦ ?_
      have hEq : e' = e := he'; subst hEq; have hcard : e.head.card ≤ 2 := by decide
      simp [hcard]
    rw [hset, ← fHypergraphMatrix_mulVec_apply H 2 c 1, hmul]
  refine ⟨hF, hU, hmul, hcomb, ?_, ?_, ?_⟩ <;> (rw [hS]; norm_num [Nat.factorial])

end FHypergraphs

/-! ### Section 4: Directed H-eigenvector centrality and eq. (IV.8) errata -/
section DirectedHEC

/-- A vector `c : V → ℝ` is a directed H-eigenvector centrality (HEC) vector of `(H, mB, mF)` if
`c` is entrywise strictly positive and is an H-eigenvector of `H.bUniformReductionTensor mB mF`
with eigenvalue `(H.bUniformReductionTensor mB mF).spectralRadius`. -/
def IsDirectedHEC {V : Type*} [Fintype V] (H : DirectedHypergraph V) (mB mF : ℕ) (c : V → ℝ) :
    Prop :=
  c ∈ Hypermatrix.posOrthant V ∧ (H.bUniformReductionTensor mB mF).IsEigenvector
    (H.bUniformReductionTensor mB mF).spectralRadius c
theorem isDirectedHEC_def {V : Type*} [Fintype V] (H : DirectedHypergraph V) (mB mF : ℕ)
    (c : V → ℝ) : IsDirectedHEC H mB mF c = (c ∈ Hypermatrix.posOrthant V ∧
      (H.bUniformReductionTensor mB mF).IsEigenvector
        (H.bUniformReductionTensor mB mF).spectralRadius c) := rfl
@[simp, grind =] theorem isDirectedHEC_iff {V : Type*} [Fintype V] (H : DirectedHypergraph V)
    (mB mF : ℕ) (c : V → ℝ) : IsDirectedHEC H mB mF c ↔ c ∈ Hypermatrix.posOrthant V ∧
      (H.bUniformReductionTensor mB mF).IsEigenvector
        (H.bUniformReductionTensor mB mF).spectralRadius c := .rfl

/-- **Operational hyperedge-sum characterization of directed HEC**: on nonempty finite `V`, `c` is
a directed HEC vector of `(H, mB, mF)` iff `c ∈ posOrthant V` and for all `j : V`,
`ρ * c j ^ mB = mB! * ∑ᶠ e ∈ {e ∈ H.edges | e.tail.card = mB ∧ e.head.card ≤ mF ∧ j ∈ e.head},
  ∏ v ∈ e.tail, c v`. -/
theorem isDirectedHEC_iff_sum_edges {V : Type*} [Fintype V] [Nonempty V]
    (H : DirectedHypergraph V) (mB mF : ℕ) (c : V → ℝ) :
    IsDirectedHEC H mB mF c ↔ c ∈ Hypermatrix.posOrthant V ∧ ∀ j : V,
      (H.bUniformReductionTensor mB mF).spectralRadius * c j ^ mB = (mB.factorial : ℝ) *
        ∑ᶠ e ∈ { e ∈ H.edges | e.tail.card = mB ∧ e.head.card ≤ mF ∧ j ∈ e.head },
          ∏ v ∈ e.tail, c v := by
  rw [isDirectedHEC_iff]; refine and_congr_right fun hpos ↦ ?_
  rw [Hypermatrix.isEigenvector_iff]
  obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
  have hc_ne : c ≠ 0 := fun h0 ↦ (hpos v₀).ne' (congrFun h0 v₀)
  simp only [hc_ne, ne_eq, not_false_eq_true, true_and, funext_iff, Pi.smul_apply, smul_eq_mul,
    Nat.add_sub_cancel, Hypermatrix.powVec_apply]
  exact forall_congr' fun j ↦ by
    rw [DirectedHypergraph.contract_bUniformReductionTensor_apply, eq_comm]

/-- For `mF = 1`, directed HEC coincides identically with B-hypergraph HEC. -/
theorem isDirectedHEC_one_iff_bHypergraph {V : Type*} [Fintype V] (H : DirectedHypergraph V)
    (mB : ℕ) (c : V → ℝ) :
    IsDirectedHEC H mB 1 c ↔
      IsHEigenvectorCentrality (H.blockAdjTensor mB 1) (Hypermatrix.blockSwapPerm mB 1) c := by
  rw [isDirectedHEC_iff, isHEigenvectorCentrality_iff, ← bHypergraphTransposeAdj_def,
    bHypergraphTransposeAdj_eq_reduction]

/-- For `mB = 1` on nonempty finite `V`, directed HEC coincides with strictly positive linear
matrix eigenvector centrality for `fHypergraphMatrix H mF`. -/
theorem isDirectedHEC_one_tail_iff_fHypergraph {V : Type*} [Fintype V] [Nonempty V]
    (H : DirectedHypergraph V) (mF : ℕ) (c : V → ℝ) :
    IsDirectedHEC H 1 mF c ↔ c ∈ Hypermatrix.posOrthant V ∧
      (fHypergraphMatrix H mF).mulVec c = (H.bUniformReductionTensor 1 mF).spectralRadius • c := by
  rw [isDirectedHEC_iff]; refine and_congr_right fun hpos ↦ ?_
  obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
  have hc_ne : c ≠ 0 := fun h0 ↦ (hpos v₀).ne' (congrFun h0 v₀)
  rw [Hypermatrix.isEigenvector_iff, contract_bUniformReductionTensor_one_eq_mulVec]; simp [hc_ne]

/-- **Positive rescalability of directed HEC**: for `0 < α`, `α • c` is a directed HEC vector of
`(H, mB, mF)` iff `c` is. -/
theorem isDirectedHEC_smul {V : Type*} [Fintype V] (H : DirectedHypergraph V) (mB mF : ℕ)
    {α : ℝ} (hα : 0 < α) {c : V → ℝ} : IsDirectedHEC H mB mF (α • c) ↔ IsDirectedHEC H mB mF c :=
  ⟨fun ⟨hpos, heig⟩ ↦ ⟨fun i ↦ pos_of_mul_pos_right (hpos i) hα.le,
    inv_smul_smul₀ hα.ne' c ▸ heig.smul (Nat.succ_pos mB) (inv_ne_zero hα.ne')⟩,
   fun ⟨hpos, heig⟩ ↦ ⟨fun i ↦ mul_pos hα (hpos i), heig.smul (Nat.succ_pos mB) hα.ne'⟩⟩

/-- **Existence and uniqueness of directed HEC on the nonnegative unit sphere**: for `1 ≤ mB` on
nonempty finite `V`, strong connectivity of `(H.bUniformReductionTensor mB mF).bensonDigraph`
yields a unique directed HEC vector on `Hypermatrix.unitSphereNonneg (mB + 1) V`. -/
theorem existsUnique_isDirectedHEC_unitSphereNonneg {V : Type*} [Fintype V] [Nonempty V]
    (H : DirectedHypergraph V) {mB mF : ℕ} (hmB : 1 ≤ mB)
    (hConn : (H.bUniformReductionTensor mB mF).bensonDigraph.IsStronglyConnected) :
    ∃! c : V → ℝ, c ∈ Hypermatrix.unitSphereNonneg (mB + 1) V ∧ IsDirectedHEC H mB mF c := by
  have hNonneg := H.isNonneg_bUniformReductionTensor mB mF
  have hIrr := Hypermatrix.isWeaklyIrreducible_of_isStronglyConnected_bensonDigraph
    (Nat.succ_le_succ hmB) hConn
  obtain ⟨c, hc_sph, hc_pos, hc_eig⟩ :=
    Hypermatrix.exists_isEigenvector_spectralRadius_posOrthant_of_isWeaklyIrreducible
      (Nat.succ_le_succ hmB) hNonneg hIrr
  exact ⟨c, ⟨hc_sph, hc_pos, hc_eig⟩, fun d ⟨hd_sph, hd_pos, hd_eig⟩ ↦
    Hypermatrix.eq_of_isEigenvector_of_mem_unitSphereNonneg_of_mem_posOrthant
      (Nat.succ_le_succ hmB) hNonneg hIrr hd_sph hc_sph hd_pos hc_pos hd_eig hc_eig⟩

/-- **Projective uniqueness of directed HEC**: any two directed HEC vectors are positive scalar
multiples of one another under `1 ≤ mB` and strong connectivity of the reduction Benson digraph. -/
theorem exists_pos_smul_eq_of_isDirectedHEC {V : Type*} [Fintype V] (H : DirectedHypergraph V)
    {mB mF : ℕ} (hmB : 1 ≤ mB)
    (hConn : (H.bUniformReductionTensor mB mF).bensonDigraph.IsStronglyConnected)
    {c₁ c₂ : V → ℝ} (hc₁ : IsDirectedHEC H mB mF c₁) (hc₂ : IsDirectedHEC H mB mF c₂) :
    ∃ α : ℝ, 0 < α ∧ c₂ = α • c₁ :=
  Hypermatrix.exists_pos_smul_eq_of_isEigenvector_of_mem_posOrthant (Nat.succ_le_succ hmB)
    (H.isNonneg_bUniformReductionTensor mB mF)
    (Hypermatrix.isWeaklyIrreducible_of_isStronglyConnected_bensonDigraph (Nat.succ_le_succ hmB)
      hConn) hc₂.1 hc₁.1 hc₂.2 hc₁.2

/-- Strict positivity of `(H.bUniformReductionTensor mB mF).spectralRadius` on nontrivial finite `V`
when `1 ≤ mB` and the reduction Benson digraph is strongly connected. -/
theorem spectralRadius_bUniformReductionTensor_pos {V : Type*} [Fintype V] [Nontrivial V]
    (H : DirectedHypergraph V) {mB mF : ℕ} (hmB : 1 ≤ mB)
    (hConn : (H.bUniformReductionTensor mB mF).bensonDigraph.IsStronglyConnected) :
    0 < (H.bUniformReductionTensor mB mF).spectralRadius :=
  Hypermatrix.spectralRadius_pos_of_isWeaklyIrreducible_of_isNonneg (Nat.succ_le_succ hmB)
    (H.isNonneg_bUniformReductionTensor mB mF)
    (Hypermatrix.isWeaklyIrreducible_of_isStronglyConnected_bensonDigraph (Nat.succ_le_succ hmB)
      hConn)

/-- **Erratum counterexample for the head/tail swap in B-uniformity**: the directed hypergraph on
`Fin 4` with edges `({0}, {1})` and `({1, 2}, {3})` is `1`-head-uniform (and a B-hypergraph), yet
has tail sizes `1` and `2`, so `¬ ∃ mB, H.IsTailUniform mB`. -/
theorem eq_IV_8_head_tail_swap_not_uniform :
    let e₁ : DirectedHyperedge (Fin 4) := ⟨{0}, {1}, by decide, by decide, by decide⟩
    let e₂ : DirectedHyperedge (Fin 4) := ⟨{1, 2}, {3}, by decide, by decide, by decide⟩
    let H : DirectedHypergraph (Fin 4) := ⟨{e₁, e₂}⟩
    H.IsHeadUniform 1 ∧ H.IsBHypergraph ∧
      (∃ e ∈ H.edges, e.tail.card = 1) ∧ (∃ e ∈ H.edges, e.tail.card = 2) ∧
      ¬ ∃ mB : ℕ, H.IsTailUniform mB := by
  intro e₁ e₂ H
  have hmem : ∀ e, e ∈ H.edges ↔ e = e₁ ∨ e = e₂ := fun _ ↦ .rfl
  have hHU : H.IsHeadUniform 1 := fun e he ↦ by rcases (hmem e).mp he with rfl | rfl <;> decide
  refine ⟨hHU, fun e he ↦ hHU e he, ⟨e₁, .inl rfl, by decide⟩, ⟨e₂, .inr rfl, by decide⟩, ?_⟩
  rintro ⟨mB, hmB⟩
  have h1 : e₁.tail.card = mB := hmB e₁ (.inl rfl)
  have h2 : e₂.tail.card = mB := hmB e₂ (.inr rfl)
  have hc1 : e₁.tail.card = 1 := by decide
  have hc2 : e₂.tail.card = 2 := by decide
  omega

private lemma tailUniformFinFour_contract_explicit (c : Fin 4 → ℝ) :
    let T := DirectedHypergraph.tailUniformFinFour.bUniformReductionTensor 2 2
    Hypermatrix.contract T c 0 = 2 * (c 1 * c 2) ∧ Hypermatrix.contract T c 1 = 2 * (c 2 * c 3) ∧
    Hypermatrix.contract T c 2 = 2 * (c 0 * c 1 + c 3 * c 0) ∧
    Hypermatrix.contract T c 3 = 2 * (c 0 * c 1) := by
  intro T
  let H := DirectedHypergraph.tailUniformFinFour
  let e0 : DirectedHyperedge (Fin 4) := ⟨{0, 1}, {2, 3}, by decide, by decide, by decide⟩
  let e1 : DirectedHyperedge (Fin 4) := ⟨{1, 2}, {0}, by decide, by decide, by decide⟩
  let e2 : DirectedHyperedge (Fin 4) := ⟨{2, 3}, {1}, by decide, by decide, by decide⟩
  let e3 : DirectedHyperedge (Fin 4) := ⟨{3, 0}, {2}, by decide, by decide, by decide⟩
  have hmem : ∀ e, e ∈ H.edges ↔ e = e0 ∨ e = e1 ∨ e = e2 ∨ e = e3 := fun _ ↦ .rfl
  have hne03 : e0 ≠ e3 := fun h ↦ absurd (congrArg DirectedHyperedge.tail h) (by decide)
  have hset0 : { e ∈ H.edges | e.tail.card = 2 ∧ e.head.card ≤ 2 ∧ (0 : Fin 4) ∈ e.head } = {e1} :=
    set_filter_eq_singleton_of_four hmem (.inr (.inl rfl)) (by decide)
      (fun h ↦ absurd h.2.2 (by decide)) (fun _ ↦ rfl)
      (fun h ↦ absurd h.2.2 (by decide)) (fun h ↦ absurd h.2.2 (by decide))
  have hset1 : { e ∈ H.edges | e.tail.card = 2 ∧ e.head.card ≤ 2 ∧ (1 : Fin 4) ∈ e.head } = {e2} :=
    set_filter_eq_singleton_of_four hmem (.inr (.inr (.inl rfl))) (by decide)
      (fun h ↦ absurd h.2.2 (by decide)) (fun h ↦ absurd h.2.2 (by decide))
      (fun _ ↦ rfl) (fun h ↦ absurd h.2.2 (by decide))
  have hset3 : { e ∈ H.edges | e.tail.card = 2 ∧ e.head.card ≤ 2 ∧ (3 : Fin 4) ∈ e.head } = {e0} :=
    set_filter_eq_singleton_of_four hmem (.inl rfl) (by decide) (fun _ ↦ rfl)
      (fun h ↦ absurd h.2.2 (by decide)) (fun h ↦ absurd h.2.2 (by decide))
      (fun h ↦ absurd h.2.2 (by decide))
  have hset2 : { e ∈ H.edges | e.tail.card = 2 ∧ e.head.card ≤ 2 ∧ (2 : Fin 4) ∈ e.head } =
      ({e0, e3} : Set (DirectedHyperedge (Fin 4))) := by
    ext e; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, hmem]
    refine ⟨fun ⟨h, _, _, hj⟩ ↦ by rcases h with rfl | rfl | rfl | rfl <;>
        first | exact .inl rfl | exact .inr rfl | exact absurd hj (by decide), ?_⟩
    rintro (rfl | rfl)
    exacts [⟨.inl rfl, by decide, by decide, by decide⟩,
      ⟨.inr (.inr (.inr rfl)), by decide, by decide, by decide⟩]
  have hp0 : (∏ v ∈ e0.tail, c v) = c 0 * c 1 := Finset.prod_pair (by decide)
  have hp1 : (∏ v ∈ e1.tail, c v) = c 1 * c 2 := Finset.prod_pair (by decide)
  have hp2 : (∏ v ∈ e2.tail, c v) = c 2 * c 3 := Finset.prod_pair (by decide)
  have hp3 : (∏ v ∈ e3.tail, c v) = c 3 * c 0 := Finset.prod_pair (by decide)
  exact ⟨by rw [DirectedHypergraph.contract_bUniformReductionTensor_apply, hset0,
      finsum_mem_singleton, hp1]; norm_num [Nat.factorial],
    by rw [DirectedHypergraph.contract_bUniformReductionTensor_apply, hset1,
      finsum_mem_singleton, hp2]; norm_num [Nat.factorial],
    by rw [DirectedHypergraph.contract_bUniformReductionTensor_apply, hset2,
      finsum_mem_pair hne03, hp0, hp3]; norm_num [Nat.factorial],
    by rw [DirectedHypergraph.contract_bUniformReductionTensor_apply, hset3,
      finsum_mem_singleton, hp0]; norm_num [Nat.factorial]⟩

/-- **Erratum counterexample for the `1 / m!` factor and missing exponent in directed HEC**:
on `DirectedHypergraph.tailUniformFinFour` (`mB = 2`, `mF = 2`), at `(2, ![0, 1])` the repaired
`1 / (m - 1)!` entry equals `1` whereas literal `1 / m!` yields `1 / 2 ≠ 1`, and the literal
degree-`1` equation has a positive solution yet fails rescaling `c ↦ 2 • c`, unlike degree `2`. -/
theorem eq_IV_8_factorial_and_exponent_erratum :
    let H := DirectedHypergraph.tailUniformFinFour
    let T := H.bUniformReductionTensor 2 2
    let literalEntry : ℝ := ∑ m' ∈ Finset.range 2, (((m' + 1).factorial : ℝ)⁻¹) *
      ∑ y : Fin m' → Fin 4, Hypermatrix.blockTranspose 2 (m' + 1) (H.blockAdjTensor 2 (m' + 1))
        (DirectedHypergraph.headTailIndex m' 2 2 y ![0, 1])
    T (Fin.cons 2 ![0, 1]) = 1 ∧ literalEntry = 1 / 2 ∧ literalEntry ≠ 1 ∧
      (∃ c₀ ∈ Hypermatrix.posOrthant (Fin 4),
        ∀ j : Fin 4, (2 : ℝ) * c₀ j = Hypermatrix.contract T c₀ j) ∧
      (∀ (lam : ℝ) (c : Fin 4 → ℝ), c ∈ Hypermatrix.posOrthant (Fin 4) →
        (∀ j : Fin 4, lam * c j = Hypermatrix.contract T c j) →
        ¬ (∀ j : Fin 4, lam * ((2 : ℝ) • c) j = Hypermatrix.contract T ((2 : ℝ) • c) j)) ∧
      (∀ (lam : ℝ) (c : Fin 4 → ℝ),
        (∀ j : Fin 4, lam * c j ^ 2 = Hypermatrix.contract T c j) ↔
        (∀ j : Fin 4, lam * ((2 : ℝ) • c) j ^ 2 = Hypermatrix.contract T ((2 : ℝ) • c) j)) := by
  intro H T literalEntry
  let e0 : DirectedHyperedge (Fin 4) := ⟨{0, 1}, {2, 3}, by decide, by decide, by decide⟩
  let e1 : DirectedHyperedge (Fin 4) := ⟨{1, 2}, {0}, by decide, by decide, by decide⟩
  let e2 : DirectedHyperedge (Fin 4) := ⟨{2, 3}, {1}, by decide, by decide, by decide⟩
  let e3 : DirectedHyperedge (Fin 4) := ⟨{3, 0}, {2}, by decide, by decide, by decide⟩
  have hmem : ∀ e, e ∈ H.edges ↔ e = e0 ∨ e = e1 ∨ e = e2 ∨ e = e3 := fun _ ↦ .rfl
  have hsum0 : (∑ y : Fin 0 → Fin 4, Hypermatrix.blockTranspose 2 1 (H.blockAdjTensor 2 1)
      (DirectedHypergraph.headTailIndex 0 2 2 y ![0, 1])) = 0 := by
    refine Finset.sum_eq_zero fun y _ ↦ ?_; classical
    rw [DirectedHypergraph.headTailIndex_def, blockTranspose_blockAdjTensor_append_eq_ite]
    have hcons : Fin.cons (2 : Fin 4) y = ![2] := by funext k; fin_cases k; rfl
    rw [hcons, ite_eq_right_iff]; rintro ⟨e, he, _, hh, _, ht⟩
    rcases (hmem e).mp he with rfl | rfl | rfl | rfl
    exacts [absurd hh (by decide), absurd hh (by decide), absurd hh (by decide),
      absurd ht (by decide)]
  have hsum1 : (∑ y : Fin 1 → Fin 4, Hypermatrix.blockTranspose 2 2 (H.blockAdjTensor 2 2)
      (DirectedHypergraph.headTailIndex 1 2 2 y ![0, 1])) = 1 := by
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 4)) _
      (fun v : Fin 4 ↦ if v = 3 then (1 : ℝ) else 0) fun y ↦ ?_]
    · simp
    · rw [DirectedHypergraph.headTailIndex_def, blockTranspose_blockAdjTensor_append_eq_ite]
      have hcons : Fin.cons (2 : Fin 4) y = ![2, y 0] := by funext k; fin_cases k <;> rfl
      rw [hcons]
      have hy0 : ∀ v : Fin 4, (∃ e ∈ H.edges, Function.Injective (![2, v] : Fin 2 → Fin 4) ∧
          Finset.univ.image (![2, v] : Fin 2 → Fin 4) = e.head ∧
          Function.Injective (![0, 1] : Fin 2 → Fin 4) ∧
          Finset.univ.image (![0, 1] : Fin 2 → Fin 4) = e.tail) ↔ v = 3 := fun v ↦ by
        simp only [hmem, exists_eq_or_imp, exists_eq_left]; fin_cases v <;> decide
      have h0d : (default : Fin 1) = 0 := rfl
      simp only [hy0 (y 0), Equiv.funUnique_apply, h0d]
  have hT_entry : T (Fin.cons 2 ![0, 1]) = 1 := by
    change H.bUniformReductionTensor 2 2 (Fin.cons 2 ![0, 1]) = 1
    rw [DirectedHypergraph.bUniformReductionTensor_apply, Finset.sum_range_succ,
      Finset.sum_range_one]
    have h0 : (Fin.cons 2 ![0, 1] : Fin 3 → Fin 4) 0 = 2 := rfl
    have ht : Fin.tail (Fin.cons 2 ![0, 1] : Fin 3 → Fin 4) = ![0, 1] := by
      funext k; fin_cases k <;> rfl
    rw [h0, ht, hsum0, hsum1]; norm_num [Nat.factorial]
  have hlit : literalEntry = 1 / 2 := by
    simp only [literalEntry, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hsum0, hsum1]
    norm_num [Nat.factorial]
  have hex_sol : ∃ c₀ ∈ Hypermatrix.posOrthant (Fin 4),
      ∀ j : Fin 4, (2 : ℝ) * c₀ j = Hypermatrix.contract T c₀ j := by
    let f : ℝ → ℝ := fun d ↦ d ^ 5 - d - 1
    obtain ⟨d, ⟨hd1, _⟩, hd0⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2)
      (by fun_prop : ContinuousOn f (Set.Icc 1 2))
      (⟨by norm_num [f], by norm_num [f]⟩ : (0 : ℝ) ∈ Set.Icc (f 1) (f 2))
    have hd_pos : 0 < d := by linarith
    have hd5 : d ^ 5 = d + 1 := by linarith [show d ^ 5 - d - 1 = 0 from hd0]
    let c₀ : Fin 4 → ℝ := ![d⁻¹, (d⁻¹) ^ 2, d, (d⁻¹) ^ 3]
    have hc0 : c₀ 0 = d⁻¹ := rfl; have hc1 : c₀ 1 = (d⁻¹) ^ 2 := rfl
    have hc2 : c₀ 2 = d := rfl; have hc3 : c₀ 3 = (d⁻¹) ^ 3 := rfl
    refine ⟨c₀, fun j ↦ by
      fin_cases j <;> (first | (change 0 < c₀ 0; rw [hc0]) | (change 0 < c₀ 1; rw [hc1]) |
        (change 0 < c₀ 2; rw [hc2]) | (change 0 < c₀ 3; rw [hc3])) <;> positivity, fun j ↦ ?_⟩
    obtain ⟨h0, h1, h2, h3⟩ := tailUniformFinFour_contract_explicit c₀
    fin_cases j
    · change 2 * c₀ 0 = Hypermatrix.contract _ c₀ 0; rw [h0, hc0, hc1, hc2]; field_simp [hd_pos.ne']
    · change 2 * c₀ 1 = Hypermatrix.contract _ c₀ 1; rw [h1, hc1, hc2, hc3]; field_simp [hd_pos.ne']
    · change 2 * c₀ 2 = Hypermatrix.contract _ c₀ 2; rw [h2, hc0, hc1, hc2, hc3]
      field_simp [hd_pos.ne']; linarith [hd5]
    · change 2 * c₀ 3 = Hypermatrix.contract _ c₀ 3; rw [h3, hc0, hc1, hc3]; field_simp [hd_pos.ne']
  have hno_rescale : ∀ (lam : ℝ) (c : Fin 4 → ℝ), c ∈ Hypermatrix.posOrthant (Fin 4) →
      (∀ j : Fin 4, lam * c j = Hypermatrix.contract T c j) →
      ¬ (∀ j : Fin 4, lam * ((2 : ℝ) • c) j = Hypermatrix.contract T ((2 : ℝ) • c) j) :=
    fun lam c hc_pos hsol hsol2 ↦ by
      have hlam_c0 : lam * c 0 = 2 * (c 1 * c 2) :=
        (hsol 0).trans (tailUniformFinFour_contract_explicit c).1
      have hlam_2c0 : lam * (2 * c 0) = 2 * ((2 * c 1) * (2 * c 2)) := by
        simpa [Pi.smul_apply, smul_eq_mul] using
          (hsol2 0).trans (tailUniformFinFour_contract_explicit ((2 : ℝ) • c)).1
      have hpos_prod : 0 < c 1 * c 2 := mul_pos (hc_pos 1) (hc_pos 2); nlinarith
  have hrescale_deg2 : ∀ (lam : ℝ) (c : Fin 4 → ℝ),
      (∀ j : Fin 4, lam * c j ^ 2 = Hypermatrix.contract T c j) ↔
      (∀ j : Fin 4, lam * ((2 : ℝ) • c) j ^ 2 = Hypermatrix.contract T ((2 : ℝ) • c) j) :=
    fun lam c ↦ by
      have hcon2 : Hypermatrix.contract T ((2 : ℝ) • c) =
          ((2 : ℝ) ^ 2) • Hypermatrix.contract T c := by
        simpa using Hypermatrix.contract_smul_right (r := 3) (by omega) T (2 : ℝ) c
      refine ⟨fun h j ↦ ?_, fun h j ↦ ?_⟩
      · rw [hcon2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← h j]; ring
      · have hj := h j
        rw [hcon2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at hj; linarith
  exact ⟨hT_entry, hlit, by rw [hlit]; norm_num, hex_sol, hno_rescale, hrescale_deg2⟩

end DirectedHEC

/-! ### Section 5: Concrete non-degenerate intended-domain joint witnesses -/
section Witnesses

/-- **Intended-domain joint witness for directed HEC**: `DirectedHypergraph.tailUniformFinFour`
(`Fin 4`, `mB = 2`, `mF = 2`) has mixed head sizes `1` and `2`, non-symmetric order-`3` reduction
tensor, strongly connected Benson digraph, positive spectral radius, and a unique positive directed
HEC vector on `unitSphereNonneg 3 (Fin 4)`. -/
theorem tailUniformFinFour_directedHEC :
    let H := DirectedHypergraph.tailUniformFinFour
    H.IsTailUniform 2 ∧ (∃ e ∈ H.edges, e.head.card = 1) ∧ (∃ e ∈ H.edges, e.head.card = 2) ∧
      ¬ (H.bUniformReductionTensor 2 2).IsSymmetric ∧
      (H.bUniformReductionTensor 2 2).bensonDigraph.IsStronglyConnected ∧
      0 < (H.bUniformReductionTensor 2 2).spectralRadius ∧
      (∃! c : Fin 4 → ℝ,
        c ∈ Hypermatrix.unitSphereNonneg 3 (Fin 4) ∧ IsDirectedHEC H 2 2 c) := by
  intro H
  obtain ⟨hTU, h1, h2, hConn, _⟩ := DirectedHypergraph.tailUniformFinFour_properties
  have hNotSym : ¬ (H.bUniformReductionTensor 2 2).IsSymmetric := fun hSym ↦ by
    have heq := (Hypermatrix.isSymmetric_iff _).mp hSym (Equiv.swap 0 1) ![0, 1, 2]
    have hcomp : (![0, 1, 2] : Fin 3 → Fin 4) ∘ Equiv.swap 0 1 = Fin.cons 1 ![0, 2] := by
      funext k; fin_cases k <;> rfl
    have hid : (![0, 1, 2] : Fin 3 → Fin 4) = Fin.cons 0 ![1, 2] := by
      funext k; fin_cases k <;> rfl
    rw [hcomp, hid, bUniformReductionTensor_cons_of_injective_dec _ 2 2 1 (by decide),
      bUniformReductionTensor_cons_of_injective_dec _ 2 2 0 (by decide)] at heq
    let _ : Finite (DirectedHyperedge (Fin 4)) := finite_directedHyperedge
    have hL : { e ∈ H.edges | e.tail = Finset.univ.image (![0, 2] : Fin 2 → Fin 4) ∧
        (1 : Fin 4) ∈ e.head ∧ e.head.card ≤ 2 } = ∅ := by
      ext e; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro he htail; rcases he with rfl | rfl | rfl | rfl <;> exact absurd htail (by decide)
    rw [hL, Set.ncard_empty, Nat.cast_zero] at heq
    have hpos : (0 : ℝ) < (Set.ncard { e ∈ H.edges |
        e.tail = Finset.univ.image (![1, 2] : Fin 2 → Fin 4) ∧
        (0 : Fin 4) ∈ e.head ∧ e.head.card ≤ 2 } : ℝ) :=
      Nat.cast_pos.mpr ((Set.ncard_pos (Set.toFinite _)).mpr
        ⟨⟨{1, 2}, {0}, by decide, by decide, by decide⟩, .inr (.inl rfl),
          by decide, by decide, by decide⟩)
    linarith
  exact ⟨hTU, h1, h2, hNotSym, hConn,
    spectralRadius_bUniformReductionTensor_pos H (by omega) hConn,
    existsUnique_isDirectedHEC_unitSphereNonneg H (by omega) hConn⟩

/-- A strongly connected `3`-uniform B-hypergraph on `Fin 3` with edges `({0, 1}, {2})`,
`({1, 2}, {0})`, and `({2, 0}, {1})`. -/
def bHypergraphFinThree : DirectedHypergraph (Fin 3) :=
  ⟨{⟨{0, 1}, {2}, by decide, by decide, by decide⟩, ⟨{1, 2}, {0}, by decide, by decide, by decide⟩,
    ⟨{2, 0}, {1}, by decide, by decide, by decide⟩}⟩
theorem bHypergraphFinThree_def : bHypergraphFinThree =
    ⟨{⟨{0, 1}, {2}, by decide, by decide, by decide⟩,
      ⟨{1, 2}, {0}, by decide, by decide, by decide⟩,
      ⟨{2, 0}, {1}, by decide, by decide, by decide⟩}⟩ := rfl

/-- Joint non-vacuity verification for `bHypergraphFinThree`: `3`-uniform B-hypergraph with
strongly connected transposed adjacency tensor, exact spectral radius `2`, explicit positive HEC
vector `![1, 1, 1]`, and unique unit-sphere HEC vector. -/
theorem bHypergraphFinThree_properties :
    bHypergraphFinThree.IsBHypergraph ∧ bHypergraphFinThree.IsUniform 3 ∧
      (bHypergraphTransposeAdj bHypergraphFinThree 2).bensonDigraph.IsStronglyConnected ∧
      (bHypergraphTransposeAdj bHypergraphFinThree 2).spectralRadius = 2 ∧
      IsHEigenvectorCentrality (bHypergraphFinThree.blockAdjTensor 2 1)
        (Hypermatrix.blockSwapPerm 2 1) ![1, 1, 1] ∧
      (∃! c : Fin 3 → ℝ, c ∈ Hypermatrix.unitSphereNonneg 3 (Fin 3) ∧
        IsHEigenvectorCentrality (bHypergraphFinThree.blockAdjTensor 2 1)
          (Hypermatrix.blockSwapPerm 2 1) c) := by
  let e0 : DirectedHyperedge (Fin 3) := ⟨{0, 1}, {2}, by decide, by decide, by decide⟩
  let e1 : DirectedHyperedge (Fin 3) := ⟨{1, 2}, {0}, by decide, by decide, by decide⟩
  let e2 : DirectedHyperedge (Fin 3) := ⟨{2, 0}, {1}, by decide, by decide, by decide⟩
  have hmem : ∀ e, e ∈ bHypergraphFinThree.edges ↔ e = e0 ∨ e = e1 ∨ e = e2 := fun _ ↦ .rfl
  have hB : bHypergraphFinThree.IsBHypergraph := fun e he ↦ by
    rcases (hmem e).mp he with rfl | rfl | rfl <;> (rw [DirectedHyperedge.isBHyperedge_iff]; decide)
  have hU : bHypergraphFinThree.IsUniform 3 := fun e he ↦ by
    rcases (hmem e).mp he with rfl | rfl | rfl <;> decide
  have hAdj : ∀ (u v w : Fin 3) (e : DirectedHyperedge (Fin 3)), e ∈ bHypergraphFinThree.edges →
      Finset.univ.image (![u] : Fin 1 → Fin 3) = e.head →
      Function.Injective (![v, w] : Fin 2 → Fin 3) →
      Finset.univ.image (![v, w] : Fin 2 → Fin 3) = e.tail →
      (bHypergraphTransposeAdj bHypergraphFinThree 2).bensonDigraph.Adj u v :=
    fun u v w e he hh hinj ht ↦ ⟨Fin.cons u ![v, w], by
      rw [bHypergraphTransposeAdj_cons,
        ← blockTranspose_append_apply 2 1 (bHypergraphFinThree.blockAdjTensor 2 1) ![u] ![v, w],
        blockTranspose_blockAdjTensor_append_eq_ite]
      classical rw [ite_eq_left_iff.mpr fun h ↦
        (h ⟨e, he, fun x y _ ↦ Subsingleton.elim x y, hh, hinj, ht⟩).elim]; norm_num,
      by omega, rfl, rfl⟩
  have hConn := isStronglyConnected_fin3_of_cycle
    (hAdj 0 2 1 e1 (.inr (.inl rfl)) (by decide) (by decide) (by decide))
    (hAdj 2 1 0 e0 (.inl rfl) (by decide) (by decide) (by decide))
    (hAdj 1 0 2 e2 (.inr (.inr rfl)) (by decide) (by decide) (by decide))
  have hpos1 : (![1, 1, 1] : Fin 3 → ℝ) ∈ Hypermatrix.posOrthant (Fin 3) := fun j ↦ by
    fin_cases j <;> norm_num
  have heig1 : (bHypergraphTransposeAdj bHypergraphFinThree 2).IsEigenvector 2 ![1, 1, 1] := by
    refine ⟨fun h0 ↦ by simpa using congrFun h0 0, funext fun j ↦ ?_⟩
    rw [contract_bHypergraphTransposeAdj_apply_of_isBHypergraph_of_isUniform hB hU]
    obtain ⟨e₀, hse⟩ : ∃ e₀, { e ∈ bHypergraphFinThree.edges | j ∈ e.head } = {e₀} := by
      fin_cases j
      · exact ⟨e1, set_filter_eq_singleton_of_three hmem (.inr (.inl rfl)) (by decide)
          (fun h ↦ absurd h (by decide)) (fun _ ↦ rfl) (fun h ↦ absurd h (by decide))⟩
      · exact ⟨e2, set_filter_eq_singleton_of_three hmem (.inr (.inr rfl)) (by decide)
          (fun h ↦ absurd h (by decide)) (fun h ↦ absurd h (by decide)) (fun _ ↦ rfl)⟩
      · exact ⟨e0, set_filter_eq_singleton_of_three hmem (.inl rfl) (by decide)
          (fun _ ↦ rfl) (fun h ↦ absurd h (by decide)) (fun h ↦ absurd h (by decide))⟩
    rw [hse, finsum_mem_singleton, Finset.prod_eq_one (fun v _ ↦ by fin_cases v <;> rfl)]
    fin_cases j <;> simp [Hypermatrix.powVec_apply, Nat.factorial]
  have hρ : (bHypergraphTransposeAdj bHypergraphFinThree 2).spectralRadius = 2 :=
    (Hypermatrix.eq_spectralRadius_of_isEigenvector_of_mem_posOrthant_of_isNonneg (by omega)
      (isNonneg_bHypergraphTransposeAdj bHypergraphFinThree 2) hpos1 heig1).symm
  exact ⟨hB, hU, hConn, hρ,
    (by rw [isHEigenvectorCentrality_iff, ← bHypergraphTransposeAdj_def, hρ]; exact ⟨hpos1, heig1⟩),
    existsUnique_bHypergraph_hec bHypergraphFinThree (by omega) hConn⟩

/-- A non-uniform, non-symmetric, strongly connected F-hypergraph on `Fin 3` with edges
`({0}, {1, 2})`, `({1}, {2})`, and `({2}, {0})`. -/
def fHypergraphFinThree : DirectedHypergraph (Fin 3) :=
  ⟨{⟨{0}, {1, 2}, by decide, by decide, by decide⟩, ⟨{1}, {2}, by decide, by decide, by decide⟩,
    ⟨{2}, {0}, by decide, by decide, by decide⟩}⟩
theorem fHypergraphFinThree_def : fHypergraphFinThree =
    ⟨{⟨{0}, {1, 2}, by decide, by decide, by decide⟩, ⟨{1}, {2}, by decide, by decide, by decide⟩,
      ⟨{2}, {0}, by decide, by decide, by decide⟩}⟩ := rfl

/-- Joint non-vacuity verification for `fHypergraphFinThree`: non-uniform F-hypergraph with head
sizes `1` and `2`, non-symmetric projected matrix, strongly connected Benson digraph, positive
spectral radius, and unique positive unit-norm eigenvector of `fHypergraphMatrix`. -/
theorem fHypergraphFinThree_properties :
    fHypergraphFinThree.IsFHypergraph ∧ (∃ e ∈ fHypergraphFinThree.edges, e.head.card = 1) ∧
      (∃ e ∈ fHypergraphFinThree.edges, e.head.card = 2) ∧
      fHypergraphMatrix fHypergraphFinThree 2 1 0 = 1 ∧
      fHypergraphMatrix fHypergraphFinThree 2 0 1 = 0 ∧
      (fHypergraphFinThree.bUniformReductionTensor 1 2).bensonDigraph.IsStronglyConnected ∧
      0 < (fHypergraphFinThree.bUniformReductionTensor 1 2).spectralRadius ∧
      (∃! c : Fin 3 → ℝ, c ∈ Hypermatrix.unitSphereNonneg 2 (Fin 3) ∧
        c ∈ Hypermatrix.posOrthant (Fin 3) ∧
        (fHypergraphMatrix fHypergraphFinThree 2).mulVec c =
          (fHypergraphFinThree.bUniformReductionTensor 1 2).spectralRadius • c) := by
  let _ : Finite (DirectedHyperedge (Fin 3)) := finite_directedHyperedge
  let e0 : DirectedHyperedge (Fin 3) := ⟨{0}, {1, 2}, by decide, by decide, by decide⟩
  let e1 : DirectedHyperedge (Fin 3) := ⟨{1}, {2}, by decide, by decide, by decide⟩
  let e2 : DirectedHyperedge (Fin 3) := ⟨{2}, {0}, by decide, by decide, by decide⟩
  have hmem : ∀ e, e ∈ fHypergraphFinThree.edges ↔ e = e0 ∨ e = e1 ∨ e = e2 := fun _ ↦ .rfl
  have hF : fHypergraphFinThree.IsFHypergraph := fun e he ↦ by
    rcases (hmem e).mp he with rfl | rfl | rfl <;> (rw [DirectedHyperedge.isFHyperedge_iff]; decide)
  have hM10 : fHypergraphMatrix fHypergraphFinThree 2 1 0 = 1 := by
    rw [fHypergraphMatrix_apply, set_filter_eq_singleton_of_three hmem (.inl rfl) (by decide)
      (fun _ ↦ rfl) (fun h ↦ absurd h.1 (by decide)) (fun h ↦ absurd h.1 (by decide)),
      Set.ncard_singleton]; norm_num
  have hM01 : fHypergraphMatrix fHypergraphFinThree 2 0 1 = 0 := by
    rw [fHypergraphMatrix_apply, show { e ∈ fHypergraphFinThree.edges |
        e.tail = {1} ∧ (0 : Fin 3) ∈ e.head ∧ e.head.card ≤ 2 } = ∅ by
      ext e; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, hmem]
      rintro (rfl | rfl | rfl) ht hj
      exacts [absurd ht (by decide), absurd hj (by decide), absurd ht (by decide)],
      Set.ncard_empty]; norm_num
  have hConn :
      (fHypergraphFinThree.bUniformReductionTensor 1 2).bensonDigraph.IsStronglyConnected :=
    isStronglyConnected_fin3_of_cycle
      ((bensonDigraph_bUniformReductionTensor_one_adj_iff fHypergraphFinThree 2 0 2).mpr <| by
        rw [fHypergraphMatrix_apply, Nat.cast_pos, Set.ncard_pos (Set.toFinite _)]
        exact ⟨e2, .inr (.inr rfl), by decide, by decide, by decide⟩)
      ((bensonDigraph_bUniformReductionTensor_one_adj_iff fHypergraphFinThree 2 2 1).mpr <| by
        rw [fHypergraphMatrix_apply, Nat.cast_pos, Set.ncard_pos (Set.toFinite _)]
        exact ⟨e1, .inr (.inl rfl), by decide, by decide, by decide⟩)
      ((bensonDigraph_bUniformReductionTensor_one_adj_iff fHypergraphFinThree 2 1 0).mpr
        (by linarith [hM10]))
  exact ⟨hF, ⟨e1, .inr (.inl rfl), by decide⟩, ⟨e0, .inl rfl, by decide⟩, hM10, hM01, hConn,
    spectralRadius_bUniformReductionTensor_pos fHypergraphFinThree (by omega) hConn,
    existsUnique_fHypergraph_centrality fHypergraphFinThree 2 hConn⟩

end Witnesses
end Papers.arxiv_2403_11825
