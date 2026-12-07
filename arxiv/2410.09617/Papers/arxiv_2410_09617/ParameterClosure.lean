module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dániel Gerbner, Hilal Hama Karim, Gaurav
   Kucheriya, "On Turán-Type Problems and the Abstract Chromatic Number", arXiv:2410.09617v1,
   https://arxiv.org/abs/2410.09617v1, DOI: https://doi.org/10.37236/13541. Original paper
   copyright (c) 2024 Dániel Gerbner, Hilal Hama Karim, Gaurav Kucheriya, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_09617.AbstractChromatic
public import Papers.arxiv_2410_09617.RainbowColoring

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Graph Edit Distance, Turán Stability Bridge, Parameter Closure, and Rainbow Partition

This module provides the graph edit-distance metric and quantitative Turán stability bridge on
`Fin n`, the Section 3 algebraic and asymptotic perturbation closure properties for `k`-ESS graph
parameters, and the rainbow Turán `GraphPartition` associated with a forbidden graph `F`, from
Dániel Gerbner, Hilal Hama Karim, and Gaurav Kucheriya, *On Turán-type problems and the abstract
chromatic number* (`main.tex`, lines 166, 252, and 285–287).

## Main declarations

- **Graph edit distance & Turán stability bridge (`Papers.«arxiv-2410.09617»`)**: `editDist`,
  `editDist_def`, `editDist_self`, `editDist_comm`, `editDist_triangle`,
  `editDist_eq_card_sdiff_of_le`, `editDist_congr`, `editDist_le_sq`,
  `exists_editDist_turanGraph_le_of_colorable_sub`.
- **Section 3 parameter closure**: `instAddGraphParameter`, `GraphParameter.add_apply`,
  `instMulGraphParameter`, `GraphParameter.mul_apply`,
  `GraphParameter.IsStronglyESS.add_of_nonneg`, `GraphParameter.IsStronglyESS.mul_of_nonneg`,
  `GraphParameter.IsWeaklyESS.add_of_littleO_bound`,
  `GraphParameter.IsStronglyESS.add_of_littleO_bound`.
- **Rainbow Turán partition**: `rainbowPartition`, `rainbowPartition_allowed`,
  `isMonotone_rainbowPartition`.

## Source correspondence

Corresponds to `main.tex` (in `Papers.«arxiv-2410.09617»`):
- Section 2, line 166 (adding/deleting edges): `editDist`,
  `exists_editDist_turanGraph_le_of_colorable_sub`.
- Section 3, line 252 (combinations and small perturbations of `k`-ESS functions):
  `GraphParameter.IsStronglyESS.add_of_nonneg`, `GraphParameter.IsStronglyESS.mul_of_nonneg`,
  `GraphParameter.IsWeaklyESS.add_of_littleO_bound`,
  `GraphParameter.IsStronglyESS.add_of_littleO_bound`.
- Section 3, lines 285–287 (rainbow Turán partition): `rainbowPartition`,
  `isMonotone_rainbowPartition`.
-/

public section

namespace Papers.arxiv_2410_09617

open Filter Asymptotics Finset SimpleGraph

/-! ### 1. Graph Edit Distance and Turán Stability Bridge -/

section EditDistance

/-- The **graph edit distance** between two simple graphs on the same finite vertex type `V`,
defined as the cardinality of the symmetric difference of their edge finsets. -/
@[expose]
noncomputable def editDist {V : Type*} [Fintype V] (G H : SimpleGraph V) : ℕ := by
  classical exact #(symmDiff G.edgeFinset H.edgeFinset)

lemma editDist_def {V : Type*} [Fintype V] [DecidableEq V] (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    editDist G H = #(symmDiff G.edgeFinset H.edgeFinset) := by
  dsimp [editDist]
  congr 1
  ext e
  simp only [Finset.mem_symmDiff, mem_edgeFinset]

/-- The edit distance from a graph to itself is `0`. -/
@[simp]
theorem editDist_self {V : Type*} [Fintype V] (G : SimpleGraph V) : editDist G G = 0 := by
  classical
  rw [editDist_def]
  simp

/-- Symmetry of graph edit distance. -/
theorem editDist_comm {V : Type*} [Fintype V] (G H : SimpleGraph V) :
    editDist G H = editDist H G := by
  classical
  rw [editDist_def, editDist_def, symmDiff_comm]

/-- Triangle inequality for graph edit distance. -/
theorem editDist_triangle {V : Type*} [Fintype V] (G₁ G₂ G₃ : SimpleGraph V) :
    editDist G₁ G₃ ≤ editDist G₁ G₂ + editDist G₂ G₃ := by
  classical
  rw [editDist_def, editDist_def, editDist_def]
  have hsub : symmDiff G₁.edgeFinset G₃.edgeFinset ⊆
      symmDiff G₁.edgeFinset G₂.edgeFinset ∪ symmDiff G₂.edgeFinset G₃.edgeFinset := by
    intro e he
    simp only [Finset.mem_symmDiff, Finset.mem_union] at he ⊢
    by_cases h2 : e ∈ G₂.edgeFinset <;> tauto
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- For a spanning subgraph `H ≤ G`, `editDist G H` equals `#(G.edgeFinset \ H.edgeFinset)`. -/
theorem editDist_eq_card_sdiff_of_le {V : Type*} [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj] (h : H ≤ G) :
    editDist G H = #(G.edgeFinset \ H.edgeFinset) := by
  rw [editDist_def]
  have hsub : H.edgeFinset ⊆ G.edgeFinset := edgeFinset_mono h
  rw [Finset.symmDiff_def, Finset.sdiff_eq_empty_iff_subset.mpr hsub, Finset.union_empty]

/-- Invariance of graph edit distance under simultaneous vertex transport along a bijection. -/
theorem editDist_congr {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ H₁ : SimpleGraph V₁} {G₂ H₂ : SimpleGraph V₂} (e : V₁ ≃ V₂)
    (hG : ∀ u v : V₁, G₁.Adj u v ↔ G₂.Adj (e u) (e v))
    (hH : ∀ u v : V₁, H₁.Adj u v ↔ H₂.Adj (e u) (e v)) :
    editDist G₁ H₁ = editDist G₂ H₂ := by
  classical
  rw [editDist_def, editDist_def]
  refine Finset.card_bij (fun s _ ↦ Sym2.map e s) (fun s hs ↦ ?_)
    (fun _ _ _ _ h ↦ Sym2.map.injective e.injective h) (fun s' hs' ↦ ?_)
  · induction s using Sym2.ind with | _ u v =>
    simp only [Finset.mem_symmDiff, mem_edgeFinset, mem_edgeSet] at hs ⊢
    rcases hs with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact Or.inl ⟨(hG u v).mp hu, fun h ↦ hv ((hH u v).mpr h)⟩
    · exact Or.inr ⟨(hH u v).mp hu, fun h ↦ hv ((hG u v).mpr h)⟩
  · induction s' using Sym2.ind with | _ u' v' =>
    refine ⟨s(e.symm u', e.symm v'), ?_, by simp⟩
    simp only [Finset.mem_symmDiff, mem_edgeFinset, mem_edgeSet] at hs' ⊢
    rcases hs' with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · refine Or.inl ⟨(hG _ _).mpr (by simpa using hu), fun h ↦ hv ?_⟩
      simpa using (hH _ _).mp h
    · refine Or.inr ⟨(hH _ _).mpr (by simpa using hu), fun h ↦ hv ?_⟩
      simpa using (hG _ _).mp h

/-- Upper bound `editDist G H ≤ (Fintype.card V) ^ 2`. -/
theorem editDist_le_sq {V : Type*} [Fintype V] (G H : SimpleGraph V) :
    editDist G H ≤ Fintype.card V ^ 2 := by
  classical
  rw [editDist_def]
  have hsub : symmDiff G.edgeFinset H.edgeFinset ⊆ G.edgeFinset ∪ H.edgeFinset :=
    Finset.symmDiff_subset_union
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hG : G.edgeFinset.card ≤ (Fintype.card V).choose 2 := G.card_edgeFinset_le_card_choose_two
  have hH : H.edgeFinset.card ≤ (Fintype.card V).choose 2 := H.card_edgeFinset_le_card_choose_two
  have hch : 2 * (Fintype.card V).choose 2 ≤ Fintype.card V ^ 2 := by
    rw [Nat.choose_two_right]
    have hdiv := Nat.div_mul_le_self (Fintype.card V * (Fintype.card V - 1)) 2
    have hmul := Nat.mul_le_mul_left (Fintype.card V) (Nat.sub_le (Fintype.card V) 1)
    nlinarith
  omega

private lemma two_mul_card_edges_add_sum_sq_eq {n ℓ : ℕ} (f : Fin n → Fin ℓ)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (hH : ∀ u v, H.Adj u v ↔ f u ≠ f v) :
    2 * H.edgeFinset.card + ∑ i : Fin ℓ, (univ.filter (fun v : Fin n ↦ f v = i)).card ^ 2 =
      n ^ 2 := by
  have hdeg : ∀ u : Fin n, H.degree u = ∑ v : Fin n, if f u ≠ f v then 1 else 0 := fun u ↦ by
    rw [← card_neighborFinset_eq_degree]
    have hnf : H.neighborFinset u = univ.filter (fun v ↦ f u ≠ f v) := by
      ext v; simp [mem_neighborFinset, hH]
    rw [hnf, Finset.card_filter]
  have h2e : 2 * H.edgeFinset.card = ∑ u : Fin n, ∑ v : Fin n, if f u ≠ f v then 1 else 0 := by
    rw [← H.sum_degrees_eq_twice_card_edges]; simp_rw [hdeg]
  have hsq : ∑ i : Fin ℓ, (univ.filter (fun v : Fin n ↦ f v = i)).card ^ 2 =
      ∑ u : Fin n, ∑ v : Fin n, if f u = f v then 1 else 0 := by
    have hpt : ∀ i : Fin ℓ, (univ.filter (fun v : Fin n ↦ f v = i)).card ^ 2 =
        ∑ u : Fin n, ∑ v : Fin n, if f u = i ∧ f v = i then 1 else 0 := fun i ↦ by
      rw [sq, Finset.card_filter, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      split_ifs <;> simp_all
    simp_rw [hpt]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases huv : f u = f v
    · simp [huv]
    · have h0 : ∀ i ∈ (univ : Finset (Fin ℓ)), ¬ (f u = i ∧ f v = i) := fun i _ ⟨h1, h2⟩ ↦
        huv (h1.trans h2.symm)
      simp [huv, h0]
  rw [h2e, hsq, ← Finset.sum_add_distrib]
  have hinner : ∀ u : Fin n,
      (∑ v : Fin n, if f u ≠ f v then 1 else 0) + (∑ v : Fin n, if f u = f v then 1 else 0) = n :=
    fun u ↦ by
      rw [← Finset.sum_add_distrib]
      trans ∑ _v : Fin n, 1
      · refine Finset.sum_congr rfl fun v _ ↦ ?_
        by_cases huv : f u = f v <;> simp [huv]
      · simp
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, sq]

private lemma sum_sq_sub_div_eq {ℓ : ℕ} (hℓ : 0 < ℓ) (x : Fin ℓ → ℝ) (S : ℝ)
    (hx : ∑ i : Fin ℓ, x i = S) :
    ∑ i : Fin ℓ, (x i - S / (ℓ : ℝ)) ^ 2 = ∑ i : Fin ℓ, x i ^ 2 - S ^ 2 / (ℓ : ℝ) := by
  have hℓ_ne : (ℓ : ℝ) ≠ 0 := by exact_mod_cast hℓ.ne'
  have hexp : ∀ i : Fin ℓ,
      (x i - S / (ℓ : ℝ)) ^ 2 = x i ^ 2 - 2 * (S / (ℓ : ℝ)) * x i + (S / (ℓ : ℝ)) ^ 2 :=
    fun i ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hx,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp; ring

private lemma exists_perm_maps_partition {n ℓ : ℕ} (S P : Fin ℓ → Finset (Fin n))
    (hS_disj : Pairwise fun i j ↦ Disjoint (S i) (S j))
    (hP_disj : Pairwise fun i j ↦ Disjoint (P i) (P j)) :
    ∃ (σ : Equiv.Perm (Fin n)) (U : Finset (Fin n)),
      U.card = ∑ i : Fin ℓ, min (S i).card (P i).card ∧
      ∀ i : Fin ℓ, ∀ u ∈ U, u ∈ S i → σ u ∈ P i := by
  classical
  have hA_ex : ∀ i : Fin ℓ, ∃ A ⊆ S i, A.card = min (S i).card (P i).card := fun i ↦
    Finset.exists_subset_card_eq (Nat.min_le_left _ _)
  have hB_ex : ∀ i : Fin ℓ, ∃ B ⊆ P i, B.card = min (S i).card (P i).card := fun i ↦
    Finset.exists_subset_card_eq (Nat.min_le_right _ _)
  choose A hA_sub hA_card using hA_ex
  choose B hB_sub hB_card using hB_ex
  have hA_disj : Set.PairwiseDisjoint ↑(univ : Finset (Fin ℓ)) A := fun i _ j _ hij ↦
    (hS_disj hij).mono (hA_sub i) (hA_sub j)
  have hB_disj : Set.PairwiseDisjoint ↑(univ : Finset (Fin ℓ)) B := fun i _ j _ hij ↦
    (hP_disj hij).mono (hB_sub i) (hB_sub j)
  let U : Finset (Fin n) := univ.biUnion A
  let V : Finset (Fin n) := univ.biUnion B
  have hU_card : U.card = ∑ i : Fin ℓ, min (S i).card (P i).card := by
    rw [Finset.card_biUnion hA_disj]; simp_rw [hA_card]
  have hV_card : V.card = ∑ i : Fin ℓ, min (S i).card (P i).card := by
    rw [Finset.card_biUnion hB_disj]; simp_rw [hB_card]
  let φ (i : Fin ℓ) : A i ≃ B i := Fintype.equivOfCardEq (by simp [hA_card i, hB_card i])
  have h_idx_A : ∀ u (hu : u ∈ U), ∃! i : Fin ℓ, u ∈ A i := fun u hu ↦ by
    rcases Finset.mem_biUnion.mp hu with ⟨i, _, hui⟩
    exact ⟨i, hui, fun j huj ↦ by_contra fun hji ↦ Finset.disjoint_left.mp (hS_disj hji)
      (hA_sub j huj) (hA_sub i hui)⟩
  have h_idx_B : ∀ v (hv : v ∈ V), ∃! i : Fin ℓ, v ∈ B i := fun v hv ↦ by
    rcases Finset.mem_biUnion.mp hv with ⟨i, _, hvi⟩
    exact ⟨i, hvi, fun j hvj ↦ by_contra fun hji ↦ Finset.disjoint_left.mp (hP_disj hji)
      (hB_sub j hvj) (hB_sub i hvi)⟩
  let fU : U → V := fun u ↦
    let i := (h_idx_A u.1 u.2).choose
    have hui : u.1 ∈ A i := (h_idx_A u.1 u.2).choose_spec.1
    ⟨(φ i ⟨u.1, hui⟩).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, (φ i ⟨u.1, hui⟩).2⟩⟩
  let gV : V → U := fun v ↦
    let i := (h_idx_B v.1 v.2).choose
    have hvi : v.1 ∈ B i := (h_idx_B v.1 v.2).choose_spec.1
    ⟨((φ i).symm ⟨v.1, hvi⟩).1,
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ((φ i).symm ⟨v.1, hvi⟩).2⟩⟩
  have hfg : ∀ u : U, gV (fU u) = u := fun u ↦ by
    let i := (h_idx_A u.1 u.2).choose
    have hui : u.1 ∈ A i := (h_idx_A u.1 u.2).choose_spec.1
    have hfi : (fU u).1 ∈ B i := (φ i ⟨u.1, hui⟩).2
    have hj : (h_idx_B (fU u).1 (fU u).2).choose = i :=
      ((h_idx_B (fU u).1 (fU u).2).choose_spec.2 i hfi).symm
    apply Subtype.ext; dsimp [gV]
    generalize_proofs h1 h2
    have hj' : h1.choose = i := hj
    revert h2; rw [hj']; intro h2
    exact congrArg Subtype.val ((φ i).symm_apply_apply ⟨u.1, hui⟩)
  have hgf : ∀ v : V, fU (gV v) = v := fun v ↦ by
    let i := (h_idx_B v.1 v.2).choose
    have hvi : v.1 ∈ B i := (h_idx_B v.1 v.2).choose_spec.1
    have hgi : (gV v).1 ∈ A i := ((φ i).symm ⟨v.1, hvi⟩).2
    have hj : (h_idx_A (gV v).1 (gV v).2).choose = i :=
      ((h_idx_A (gV v).1 (gV v).2).choose_spec.2 i hgi).symm
    apply Subtype.ext; dsimp [fU]
    generalize_proofs h1 h2
    have hj' : h1.choose = i := hj
    revert h2; rw [hj']; intro h2
    exact congrArg Subtype.val ((φ i).apply_symm_apply ⟨v.1, hvi⟩)
  let eqvUV : U ≃ V := ⟨fU, gV, hfg, hgf⟩
  let eqvCompl : {x : Fin n // x ∉ U} ≃ {y : Fin n // y ∉ V} :=
    Fintype.equivOfCardEq (by
      simp only [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
      have := hU_card; have := hV_card; omega)
  let σ : Equiv.Perm (Fin n) :=
    (Equiv.sumCompl (· ∈ U)).symm.trans ((Equiv.sumCongr eqvUV eqvCompl).trans
      (Equiv.sumCompl (· ∈ V)))
  refine ⟨σ, U, hU_card, fun i u hu huSi ↦ ?_⟩
  have hσu : σ u = (fU ⟨u, hu⟩).1 := by
    have h1 : (Equiv.sumCompl (· ∈ U)).symm u = Sum.inl ⟨u, hu⟩ :=
      (Equiv.sumCompl (· ∈ U)).symm_apply_eq.mpr rfl
    dsimp [σ]; rw [h1]; rfl
  rw [hσu]
  let j := (h_idx_A u hu).choose
  have huj : u ∈ A j := (h_idx_A u hu).choose_spec.1
  have hji : j = i := by
    by_contra hne
    exact Finset.disjoint_left.mp (hS_disj hne) (hA_sub j huj) huSi
  exact hB_sub i (hji ▸ (φ j ⟨u, huj⟩).2)

private lemma sq_sum_le_card_mul_sum_sq_fin {ℓ : ℕ} (f : Fin ℓ → ℝ) :
    (∑ i : Fin ℓ, f i) ^ 2 ≤ (ℓ : ℝ) * ∑ i : Fin ℓ, f i ^ 2 := by
  by_cases hℓ : ℓ = 0
  · subst hℓ; simp
  · have hℓ_pos : 0 < ℓ := Nat.pos_of_ne_zero hℓ
    have hid := sum_sq_sub_div_eq hℓ_pos f (∑ i : Fin ℓ, f i) rfl
    have hnn : 0 ≤ ∑ i : Fin ℓ, (f i - (∑ j : Fin ℓ, f j) / (ℓ : ℝ)) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hℓ_r : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ_pos
    have hsub : 0 ≤ ∑ i : Fin ℓ, f i ^ 2 - (∑ i : Fin ℓ, f i) ^ 2 / (ℓ : ℝ) := hid ▸ hnn
    have hmul := mul_le_mul_of_nonneg_left hsub hℓ_r.le
    have hne : (ℓ : ℝ) ≠ 0 := hℓ_r.ne'
    have hring : (ℓ : ℝ) * (∑ i : Fin ℓ, f i ^ 2 - (∑ i : Fin ℓ, f i) ^ 2 / (ℓ : ℝ)) =
        (ℓ : ℝ) * ∑ i : Fin ℓ, f i ^ 2 - (∑ i : Fin ℓ, f i) ^ 2 := by field_simp
    linarith

/-- **Quantitative Turán stability bridge**: if `G` on `Fin n` has an `ℓ`-colorable spanning
subgraph `G'` obtained by deleting at most `ε₁ * n ^ 2` edges, and `G` has at least
`#E(T(n, ℓ)) - ε₂ * n ^ 2` edges, then `G` is within `O((ε₁ + ε₂ + δ) * n ^ 2)` edits of a graph
isomorphic to `turanGraph n ℓ`. -/
theorem exists_editDist_turanGraph_le_of_colorable_sub {n ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {G G' : SimpleGraph (Fin n)} [DecidableRel G.Adj] [DecidableRel G'.Adj]
    (hG'_le : G' ≤ G) (hcol : G'.Colorable ℓ)
    {ε₁ ε₂ δ : ℝ} (hδ : 0 < δ)
    (hdel : (#(G.edgeFinset \ G'.edgeFinset) : ℝ) ≤ ε₁ * (n : ℝ) ^ 2)
    (hedges : ((turanGraph n ℓ).edgeFinset.card : ℝ) - ε₂ * (n : ℝ) ^ 2 ≤ (G.edgeFinset.card : ℝ))
    (hε_small : 2 * (ℓ : ℝ) * (ε₁ + ε₂) ≤ δ ^ 2 / 2)
    (hn_large : 2 * (ℓ : ℝ) ≤ δ * (n : ℝ)) :
    ∃ T : SimpleGraph (Fin n), Nonempty (T ≃g turanGraph n ℓ) ∧
      (editDist G T : ℝ) ≤ (2 * ε₁ + ε₂ + 2 * δ) * (n : ℝ) ^ 2 := by
  classical
  obtain ⟨C⟩ := hcol
  let T₀ : SimpleGraph (Fin n) :=
    { Adj := fun u v ↦ C u ≠ C v, symm := ⟨fun _ _ h ↦ h.symm⟩, loopless := ⟨fun _ h ↦ h rfl⟩ }
  have hG'_T₀ : G' ≤ T₀ := fun _ _ h ↦ C.valid h
  have hT₀_col : T₀.Colorable ℓ := ⟨Coloring.mk C fun h ↦ h⟩
  have hT₀_turan : T₀.edgeFinset.card ≤ (turanGraph n ℓ).edgeFinset.card := by
    simpa using (hT₀_col.cliqueFree (Nat.lt_succ_self ℓ)).card_edgeFinset_le
  have hG'_edges : (G'.edgeFinset.card : ℝ) =
      (G.edgeFinset.card : ℝ) - (#(G.edgeFinset \ G'.edgeFinset) : ℝ) := by
    have hsub := edgeFinset_mono hG'_le
    rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]; ring
  have hT₀_sdiff : (#(T₀.edgeFinset \ G'.edgeFinset) : ℝ) =
      (T₀.edgeFinset.card : ℝ) - (G'.edgeFinset.card : ℝ) := by
    have hsub := edgeFinset_mono hG'_T₀
    rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]
  have hdist_GT₀ : (editDist G T₀ : ℝ) ≤ (2 * ε₁ + ε₂) * (n : ℝ) ^ 2 := by
    have htr : (editDist G T₀ : ℝ) ≤ (editDist G G' : ℝ) + (editDist G' T₀ : ℝ) := by
      exact_mod_cast editDist_triangle G G' T₀
    have hd1 : (editDist G G' : ℝ) = (#(G.edgeFinset \ G'.edgeFinset) : ℝ) := by
      rw [editDist_eq_card_sdiff_of_le hG'_le]
    have hd2 : (editDist G' T₀ : ℝ) = (#(T₀.edgeFinset \ G'.edgeFinset) : ℝ) := by
      rw [editDist_comm, editDist_eq_card_sdiff_of_le hG'_T₀]
    have hT₀_le_r : (T₀.edgeFinset.card : ℝ) ≤ ((turanGraph n ℓ).edgeFinset.card : ℝ) := by
      exact_mod_cast hT₀_turan
    linarith
  let g : Fin n → Fin ℓ := fun v ↦ ⟨v.1 % ℓ, Nat.mod_lt v.1 (by omega)⟩
  let S (i : Fin ℓ) : Finset (Fin n) := univ.filter (fun v ↦ C v = i)
  let P (i : Fin ℓ) : Finset (Fin n) := univ.filter (fun v ↦ g v = i)
  have hS_sum : ∑ i : Fin ℓ, ((S i).card : ℝ) = (n : ℝ) := by
    have hnat : ∑ i : Fin ℓ, (S i).card = n := by
      rw [← Finset.card_biUnion (fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun v h1 h2 ↦
        hij ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
      have huniv : univ.biUnion S = univ := by ext v; simp [S]
      rw [huniv, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast hnat
  have hP_sum : ∑ i : Fin ℓ, ((P i).card : ℝ) = (n : ℝ) := by
    have hnat : ∑ i : Fin ℓ, (P i).card = n := by
      rw [← Finset.card_biUnion (fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun v h1 h2 ↦
        hij ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
      have huniv : univ.biUnion P = univ := by ext v; simp [P]
      rw [huniv, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast hnat
  have hid_S := two_mul_card_edges_add_sum_sq_eq C T₀ (fun _ _ ↦ Iff.rfl)
  have hid_P := two_mul_card_edges_add_sum_sq_eq g (turanGraph n ℓ)
    (fun u v ↦ by simp [g, turanGraph_adj, Fin.ext_iff])
  have hP_part_eq : ∀ i : Fin ℓ, (P i).card = if i.1 < n % ℓ then n / ℓ + 1 else n / ℓ := fun i ↦ by
    have hfilt : P i = univ.filter (fun v : Fin n ↦ v.1 % ℓ = i.1) := by
      ext v; simp [P, g, Fin.ext_iff]
    rw [hfilt]; exact card_turanGraph_part_eq hℓ i.2
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
  have hP_dev : ∀ i : Fin ℓ, |((P i).card : ℝ) - (n : ℝ) / (ℓ : ℝ)| ≤ 1 := fun i ↦ by
    have hdiv_add : (n : ℝ) = (ℓ : ℝ) * ((n / ℓ : ℕ) : ℝ) + ((n % ℓ : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod n ℓ).symm
    have hmod_nonneg : (0 : ℝ) ≤ ((n % ℓ : ℕ) : ℝ) := Nat.cast_nonneg _
    have hmod_le : ((n % ℓ : ℕ) : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (Nat.mod_lt n (by omega)).le
    have hdiv_lo : ((n / ℓ : ℕ) : ℝ) ≤ (n : ℝ) / (ℓ : ℝ) := by
      rw [le_div_iff₀ hℓ_pos]; nlinarith
    have hdiv_hi : (n : ℝ) / (ℓ : ℝ) ≤ ((n / ℓ : ℕ) : ℝ) + 1 := by
      rw [div_le_iff₀ hℓ_pos]; nlinarith
    rw [abs_le, hP_part_eq i]
    split_ifs <;> push_cast <;> constructor <;> linarith
  have hP_sq_dev : ∑ i : Fin ℓ, (((P i).card : ℝ) - (n : ℝ) / (ℓ : ℝ)) ^ 2 ≤ (ℓ : ℝ) := by
    calc ∑ i : Fin ℓ, (((P i).card : ℝ) - (n : ℝ) / (ℓ : ℝ)) ^ 2
        ≤ ∑ _i : Fin ℓ, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
          have ⟨hlo, hhi⟩ := abs_le.mp (hP_dev i); nlinarith
      _ = (ℓ : ℝ) := by simp
  have hT₀_lb : ((turanGraph n ℓ).edgeFinset.card : ℝ) - (ε₁ + ε₂) * (n : ℝ) ^ 2 ≤
      (T₀.edgeFinset.card : ℝ) := by
    have hsub_r : (G'.edgeFinset.card : ℝ) ≤ (T₀.edgeFinset.card : ℝ) := by
      exact_mod_cast Finset.card_le_card (edgeFinset_mono hG'_T₀)
    linarith
  have hS_sq_dev : ∑ i : Fin ℓ, (((S i).card : ℝ) - (n : ℝ) / (ℓ : ℝ)) ^ 2 ≤
      (ℓ : ℝ) + 2 * (ε₁ + ε₂) * (n : ℝ) ^ 2 := by
    rw [sum_sq_sub_div_eq (by omega) _ (n : ℝ) hS_sum]
    have hP_rewrite := sum_sq_sub_div_eq (by omega)
      (fun i : Fin ℓ ↦ ((P i).card : ℝ)) (n : ℝ) hP_sum
    have hid_S_r : 2 * (T₀.edgeFinset.card : ℝ) +
        ∑ i : Fin ℓ, ((S i).card : ℝ) ^ 2 = (n : ℝ) ^ 2 := by
      exact_mod_cast hid_S
    have hid_P_r : 2 * ((turanGraph n ℓ).edgeFinset.card : ℝ) +
        ∑ i : Fin ℓ, ((P i).card : ℝ) ^ 2 = (n : ℝ) ^ 2 := by
      exact_mod_cast hid_P
    linarith
  let X : ℝ := ∑ i : Fin ℓ, |((S i).card : ℝ) - (n : ℝ) / (ℓ : ℝ)|
  have hX_nonneg : 0 ≤ X := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hX_sq : X ^ 2 ≤ (δ * (n : ℝ)) ^ 2 := by
    have hcs := sq_sum_le_card_mul_sum_sq_fin
      (fun i : Fin ℓ ↦ |((S i).card : ℝ) - (n : ℝ) / (ℓ : ℝ)|)
    simp only [sq_abs] at hcs
    have h1 : (ℓ : ℝ) * ∑ i : Fin ℓ, (((S i).card : ℝ) - (n : ℝ) / (ℓ : ℝ)) ^ 2 ≤
        (ℓ : ℝ) ^ 2 + (2 * (ℓ : ℝ) * (ε₁ + ε₂)) * (n : ℝ) ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hS_sq_dev hℓ_pos.le
      linarith [show (ℓ : ℝ) * ((ℓ : ℝ) + 2 * (ε₁ + ε₂) * (n : ℝ) ^ 2) =
        (ℓ : ℝ) ^ 2 + (2 * (ℓ : ℝ) * (ε₁ + ε₂)) * (n : ℝ) ^ 2 by ring]
    have h2 : (ℓ : ℝ) ^ 2 ≤ (δ ^ 2 / 4) * (n : ℝ) ^ 2 := by
      have hmul : (2 * (ℓ : ℝ)) * (2 * (ℓ : ℝ)) ≤ (δ * (n : ℝ)) * (δ * (n : ℝ)) :=
        mul_le_mul hn_large hn_large (by positivity) (by linarith)
      linarith [show (2 * (ℓ : ℝ)) * (2 * (ℓ : ℝ)) = 4 * (ℓ : ℝ) ^ 2 by ring,
        show (δ * (n : ℝ)) * (δ * (n : ℝ)) = δ ^ 2 * (n : ℝ) ^ 2 by ring]
    have h3 : (2 * (ℓ : ℝ) * (ε₁ + ε₂)) * (n : ℝ) ^ 2 ≤ (δ ^ 2 / 2) * (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hε_small (sq_nonneg _)
    have h4 : (δ ^ 2 / 4) * (n : ℝ) ^ 2 + (δ ^ 2 / 2) * (n : ℝ) ^ 2 ≤ (δ * (n : ℝ)) ^ 2 := by
      have hdn : 0 ≤ δ ^ 2 * (n : ℝ) ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
      linarith [show (δ * (n : ℝ)) ^ 2 = δ ^ 2 * (n : ℝ) ^ 2 by ring]
    linarith
  have hX_le : X ≤ δ * (n : ℝ) := by
    have habs := sq_le_sq.mp hX_sq
    rwa [abs_of_nonneg hX_nonneg,
      abs_of_nonneg (mul_nonneg hδ.le (Nat.cast_nonneg n))] at habs
  obtain ⟨σ, U, hU_card, hσ_maps⟩ := exists_perm_maps_partition S P
    (fun i j hij ↦ Finset.disjoint_left.mpr fun v h1 h2 ↦
      hij ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
    (fun i j hij ↦ Finset.disjoint_left.mpr fun v h1 h2 ↦
      hij ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
  let T : SimpleGraph (Fin n) := (turanGraph n ℓ).comap σ
  refine ⟨T, ⟨{ toEquiv := σ, map_rel_iff' := Iff.rfl }⟩, ?_⟩
  have hsymm_sub : symmDiff T₀.edgeFinset T.edgeFinset ⊆
      (univ \ U).biUnion (fun w ↦ univ.image (fun z ↦ s(w, z))) := by
    intro e he
    induction e using Sym2.ind with | _ u v =>
    simp only [Finset.mem_symmDiff, mem_edgeFinset, mem_edgeSet] at he
    by_cases hu : u ∈ U
    · by_cases hv : v ∈ U
      · exfalso
        have hσu : g (σ u) = C u :=
          (Finset.mem_filter.mp (hσ_maps (C u) u hu
            (Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩))).2
        have hσv : g (σ v) = C v :=
          (Finset.mem_filter.mp (hσ_maps (C v) v hv
            (Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩))).2
        have hiff : T₀.Adj u v ↔ T.Adj u v := by
          change C u ≠ C v ↔ (turanGraph n ℓ).Adj (σ u) (σ v)
          rw [turanGraph_adj]
          have h1 := congrArg Fin.val hσu
          have h2 := congrArg Fin.val hσv
          dsimp [g] at h1 h2
          rw [h1, h2, ne_eq, Fin.ext_iff]
        rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact h2 (hiff.mp h1)
        · exact h2 (hiff.mpr h1)
      · exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩,
          Finset.mem_image.mpr ⟨u, Finset.mem_univ u, Sym2.eq_swap⟩⟩
    · exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩,
        Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩⟩
  have hT₀T_card : editDist T₀ T ≤ (univ \ U).card * n := by
    rw [editDist_def]
    refine (Finset.card_le_card hsymm_sub).trans (Finset.card_biUnion_le.trans ?_)
    calc ∑ w ∈ univ \ U, (univ.image (fun z : Fin n ↦ s(w, z))).card
        ≤ ∑ _w ∈ univ \ U, n := Finset.sum_le_sum fun _ _ ↦
          (Finset.card_image_le).trans_eq (by simp)
      _ = (univ \ U).card * n := by simp
  have hcompl_card : ((univ \ U).card : ℝ) ≤ 2 * δ * (n : ℝ) := by
    have h1 : (univ \ U).card = n - ∑ i : Fin ℓ, min (S i).card (P i).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, Fintype.card_fin,
        hU_card]
    have hsum_S_nat : ∑ i : Fin ℓ, (S i).card = n := by exact_mod_cast hS_sum
    have h2 : n - ∑ i : Fin ℓ, min (S i).card (P i).card =
        ∑ i : Fin ℓ, ((S i).card - min (S i).card (P i).card) := by
      rw [Finset.sum_tsub_distrib _ fun i _ ↦ Nat.min_le_left _ _, hsum_S_nat]
    have hpt_le : ∀ i : Fin ℓ, (((S i).card - min (S i).card (P i).card : ℕ) : ℝ) ≤
        |((S i).card : ℝ) - (n : ℝ) / (ℓ : ℝ)| + |((P i).card : ℝ) - (n : ℝ) / (ℓ : ℝ)| :=
      fun i ↦ by
      rw [Nat.cast_sub (Nat.min_le_left _ _), Nat.cast_min]
      rcases le_total ((S i).card : ℝ) ((P i).card : ℝ) with hle | hle
      · rw [min_eq_left hle, sub_self]; positivity
      · rw [min_eq_right hle]
        have htri := abs_sub_le (((S i).card : ℝ)) ((n : ℝ) / (ℓ : ℝ)) (((P i).card : ℝ))
        rw [abs_sub_comm ((n : ℝ) / (ℓ : ℝ)) (((P i).card : ℝ)),
          abs_of_nonneg (sub_nonneg.mpr hle)] at htri
        exact htri
    rw [h1, h2, Nat.cast_sum]
    calc ∑ i : Fin ℓ, (((S i).card - min (S i).card (P i).card : ℕ) : ℝ)
        ≤ ∑ i : Fin ℓ, (|((S i).card : ℝ) - (n : ℝ) / (ℓ : ℝ)| +
            |((P i).card : ℝ) - (n : ℝ) / (ℓ : ℝ)|) := Finset.sum_le_sum fun i _ ↦ hpt_le i
      _ = X + ∑ i : Fin ℓ, |((P i).card : ℝ) - (n : ℝ) / (ℓ : ℝ)| := Finset.sum_add_distrib
      _ ≤ δ * (n : ℝ) + (ℓ : ℝ) := by
          have hP_sum_dev : ∑ i : Fin ℓ, |((P i).card : ℝ) - (n : ℝ) / (ℓ : ℝ)| ≤ (ℓ : ℝ) :=
            (Finset.sum_le_sum fun i _ ↦ hP_dev i).trans_eq (by simp)
          linarith
      _ ≤ 2 * δ * (n : ℝ) := by linarith
  have hT₀T_real : (editDist T₀ T : ℝ) ≤ 2 * δ * (n : ℝ) ^ 2 := by
    have h1 : (editDist T₀ T : ℝ) ≤ ((univ \ U).card : ℝ) * (n : ℝ) := by exact_mod_cast hT₀T_card
    have h2 : ((univ \ U).card : ℝ) * (n : ℝ) ≤ (2 * δ * (n : ℝ)) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right hcompl_card (Nat.cast_nonneg n)
    linarith [show (2 * δ * (n : ℝ)) * (n : ℝ) = 2 * δ * (n : ℝ) ^ 2 by ring]
  have htr_final : (editDist G T : ℝ) ≤ (editDist G T₀ : ℝ) + (editDist T₀ T : ℝ) := by
    exact_mod_cast editDist_triangle G T₀ T
  linarith

end EditDistance

/-! ### 2. Section 3 Parameter Closure Properties -/

section ParameterClosure

/-- Pointwise addition of isomorphism-invariant graph parameters. -/
instance instAddGraphParameter : Add GraphParameter where
  add h₁ h₂ :=
    { toFun := fun {_} _ G ↦ h₁ G + h₂ G
      congr_iso := fun {_ _} _ _ _ _ e ↦ by rw [h₁.apply_congr e, h₂.apply_congr e] }

@[simp]
lemma GraphParameter.add_apply (h₁ h₂ : GraphParameter) {V : Type} [Fintype V]
    (G : SimpleGraph V) : (h₁ + h₂) G = h₁ G + h₂ G := rfl

/-- Pointwise multiplication of isomorphism-invariant graph parameters. -/
instance instMulGraphParameter : Mul GraphParameter where
  mul h₁ h₂ :=
    { toFun := fun {_} _ G ↦ h₁ G * h₂ G
      congr_iso := fun {_ _} _ _ _ _ e ↦ by rw [h₁.apply_congr e, h₂.apply_congr e] }

@[simp]
lemma GraphParameter.mul_apply (h₁ h₂ : GraphParameter) {V : Type} [Fintype V]
    (G : SimpleGraph V) : (h₁ * h₂) G = h₁ G * h₂ G := rfl

private lemma turanGraph_free_of_chromaticNumber_eq {W : Type} {F : SimpleGraph W} {k : ℕ}
    (hk : 2 ≤ k) (hF : F.chromaticNumber = (k : ℕ∞)) (n : ℕ) :
    F.Free (turanGraph n (k - 1)) := by
  have hnz : NeZero (k - 1) := ⟨by omega⟩
  have hnot : ¬ F.Colorable (k - 1) := by
    rw [← chromaticNumber_le_iff_colorable, hF]
    intro hle; exact absurd (Nat.cast_le.mp hle) (by omega)
  exact free_of_colorable hnot (Colorable.turanGraph n (k - 1))

private lemma turanTypeFun_nonneg_of_nonneg {h : GraphParameter}
    (hh : ∀ ⦃V : Type⦄ [Fintype V] (G : SimpleGraph V), 0 ≤ h G) (n : ℕ)
    {W : Type} {F : SimpleGraph W} (hF : F ≠ ⊥) : 0 ≤ turanTypeFun h n F :=
  (hh (⊥ : SimpleGraph (Fin n))).trans (le_turanTypeFun h (free_bot hF))

private lemma ne_bot_of_chromaticNumber_eq {W : Type} {F : SimpleGraph W} {k : ℕ}
    (hk : 2 ≤ k) (hF : F.chromaticNumber = (k : ℕ∞)) : F ≠ ⊥ := by
  intro hbot
  subst hbot
  by_cases hW : Nonempty W
  · rw [chromaticNumber_bot] at hF
    exact absurd (Nat.cast_injective hF.symm) (by omega)
  · have : IsEmpty W := not_nonempty_iff.mp hW
    rw [chromaticNumber_eq_zero_of_isEmpty] at hF
    exact absurd (Nat.cast_eq_zero.mp hF.symm) (by omega)

/-- **Section 3 closure under addition**: the sum of two nonnegative strongly `k`-ESS graph
parameters is strongly `k`-ESS. -/
theorem GraphParameter.IsStronglyESS.add_of_nonneg {h₁ h₂ : GraphParameter} {k : ℕ}
    (h1 : h₁.IsStronglyESS k) (h2 : h₂.IsStronglyESS k)
    (h1_nn : ∀ ⦃V : Type⦄ [Fintype V] (G : SimpleGraph V), 0 ≤ h₁ G)
    (h2_nn : ∀ ⦃V : Type⦄ [Fintype V] (G : SimpleGraph V), 0 ≤ h₂ G) :
    (h₁ + h₂).IsStronglyESS k := by
  refine ⟨h1.1, fun {W} _ F hF ↦ ?_⟩
  have hk2 : 2 ≤ k := h1.two_le
  have hfree : ∀ n, F.Free (turanGraph n (k - 1)) := turanGraph_free_of_chromaticNumber_eq hk2 hF
  have ho1 : (fun n ↦ turanTypeFun h₁ n F - h₁ (turanGraph n (k - 1))) =o[atTop]
      (fun n ↦ (h₁ + h₂) (turanGraph n (k - 1))) := by
    refine (h1.2 F hF).trans_isBigO (isBigO_of_le atTop fun n ↦ ?_)
    have ha := h1_nn (turanGraph n (k - 1)); have hb := h2_nn (turanGraph n (k - 1))
    rw [Real.norm_of_nonneg ha, Real.norm_of_nonneg (by rw [GraphParameter.add_apply]; linarith)]
    rw [GraphParameter.add_apply]; linarith
  have ho2 : (fun n ↦ turanTypeFun h₂ n F - h₂ (turanGraph n (k - 1))) =o[atTop]
      (fun n ↦ (h₁ + h₂) (turanGraph n (k - 1))) := by
    refine (h2.2 F hF).trans_isBigO (isBigO_of_le atTop fun n ↦ ?_)
    have ha := h1_nn (turanGraph n (k - 1)); have hb := h2_nn (turanGraph n (k - 1))
    rw [Real.norm_of_nonneg hb, Real.norm_of_nonneg (by rw [GraphParameter.add_apply]; linarith)]
    rw [GraphParameter.add_apply]; linarith
  refine (isBigO_of_le atTop fun n ↦ ?_).trans_isLittleO (ho1.add ho2)
  have hlow : (h₁ + h₂) (turanGraph n (k - 1)) ≤ turanTypeFun (h₁ + h₂) n F :=
    le_turanTypeFun (h₁ + h₂) (hfree n)
  have hupp : turanTypeFun (h₁ + h₂) n F ≤ turanTypeFun h₁ n F + turanTypeFun h₂ n F := by
    rw [turanTypeFun_def]
    refine csSup_le ⟨(h₁ + h₂) (turanGraph n (k - 1)), turanGraph n (k - 1), hfree n, rfl⟩ ?_
    rintro _ ⟨G, hG, rfl⟩
    exact add_le_add (le_turanTypeFun h₁ hG) (le_turanTypeFun h₂ hG)
  rw [Real.norm_of_nonneg (sub_nonneg.mpr hlow),
    Real.norm_of_nonneg (add_nonneg (sub_nonneg.mpr (le_turanTypeFun h₁ (hfree n)))
      (sub_nonneg.mpr (le_turanTypeFun h₂ (hfree n))))]
  rw [GraphParameter.add_apply] at hlow ⊢; linarith

/-- **Section 3 closure under multiplication**: the product of two nonnegative strongly `k`-ESS
graph parameters is strongly `k`-ESS. -/
theorem GraphParameter.IsStronglyESS.mul_of_nonneg {h₁ h₂ : GraphParameter} {k : ℕ}
    (h1 : h₁.IsStronglyESS k) (h2 : h₂.IsStronglyESS k)
    (h1_nn : ∀ ⦃V : Type⦄ [Fintype V] (G : SimpleGraph V), 0 ≤ h₁ G)
    (h2_nn : ∀ ⦃V : Type⦄ [Fintype V] (G : SimpleGraph V), 0 ≤ h₂ G) :
    (h₁ * h₂).IsStronglyESS k := by
  refine ⟨h1.1, fun {W} _ F hF ↦ ?_⟩
  have hk2 : 2 ≤ k := h1.two_le
  have hF_ne : F ≠ ⊥ := ne_bot_of_chromaticNumber_eq hk2 hF
  have hfree : ∀ n, F.Free (turanGraph n (k - 1)) := turanGraph_free_of_chromaticNumber_eq hk2 hF
  let d₁ : ℕ → ℝ := fun n ↦ turanTypeFun h₁ n F - h₁ (turanGraph n (k - 1))
  let d₂ : ℕ → ℝ := fun n ↦ turanTypeFun h₂ n F - h₂ (turanGraph n (k - 1))
  let a₁ : ℕ → ℝ := fun n ↦ h₁ (turanGraph n (k - 1))
  let a₂ : ℕ → ℝ := fun n ↦ h₂ (turanGraph n (k - 1))
  have hprod_o : (fun n ↦ d₁ n * d₂ n + d₁ n * a₂ n + a₁ n * d₂ n) =o[atTop]
      (fun n ↦ a₁ n * a₂ n) :=
    (((h1.2 F hF).mul_isBigO (h2.2 F hF).isBigO).add
      ((h1.2 F hF).mul_isBigO (isBigO_refl a₂ atTop))).add
      ((isBigO_refl a₁ atTop).mul_isLittleO (h2.2 F hF))
  refine (isBigO_of_le atTop fun n ↦ ?_).trans_isLittleO hprod_o
  have hlow : (h₁ * h₂) (turanGraph n (k - 1)) ≤ turanTypeFun (h₁ * h₂) n F :=
    le_turanTypeFun (h₁ * h₂) (hfree n)
  have hupp : turanTypeFun (h₁ * h₂) n F ≤ turanTypeFun h₁ n F * turanTypeFun h₂ n F := by
    rw [turanTypeFun_def]
    refine csSup_le ⟨(h₁ * h₂) (turanGraph n (k - 1)), turanGraph n (k - 1), hfree n, rfl⟩ ?_
    rintro _ ⟨G, hG, rfl⟩
    exact mul_le_mul (le_turanTypeFun h₁ hG) (le_turanTypeFun h₂ hG) (h2_nn G)
      (turanTypeFun_nonneg_of_nonneg h1_nn n hF_ne)
  have hd₁_nn : 0 ≤ d₁ n := sub_nonneg.mpr (le_turanTypeFun h₁ (hfree n))
  have hd₂_nn : 0 ≤ d₂ n := sub_nonneg.mpr (le_turanTypeFun h₂ (hfree n))
  have ha₁_nn : 0 ≤ a₁ n := h1_nn (turanGraph n (k - 1))
  have ha₂_nn : 0 ≤ a₂ n := h2_nn (turanGraph n (k - 1))
  have hid_alg : turanTypeFun h₁ n F * turanTypeFun h₂ n F - a₁ n * a₂ n =
      d₁ n * d₂ n + d₁ n * a₂ n + a₁ n * d₂ n := by dsimp [d₁, d₂, a₁, a₂]; ring
  rw [Real.norm_of_nonneg (sub_nonneg.mpr hlow),
    Real.norm_of_nonneg (by positivity : 0 ≤ d₁ n * d₂ n + d₁ n * a₂ n + a₁ n * d₂ n)]
  rw [GraphParameter.mul_apply]; dsimp [a₁, a₂] at hid_alg ⊢
  linarith

private lemma littleO_perturbation_core {h p : GraphParameter} {W : Type}
    {F : SimpleGraph W} (hF_ne : F ≠ ⊥)
    (hh_nn : ∀ ⦃V : Type⦄ [Fintype V] (G : SimpleGraph V), 0 ≤ h G)
    (T : ∀ n, SimpleGraph (Fin n)) (hT_free : ∀ᶠ n in atTop, F.Free (T n))
    (hT_o : (fun n ↦ turanTypeFun h n F - h (T n)) =o[atTop] (fun n ↦ h (T n)))
    {ε : ℕ → ℝ} (hε_o : ε =o[atTop] (fun _ : ℕ ↦ (1 : ℝ)))
    (hp_le : ∀ᶠ n in atTop, ∀ G : SimpleGraph (Fin n), |p G| ≤ ε n * h G) :
    (fun n ↦ turanTypeFun (h + p) n F - (h + p) (T n)) =o[atTop]
      (fun n ↦ (h + p) (T n)) := by
  have hdiff_o : (fun n ↦ turanTypeFun (h + p) n F - (h + p) (T n)) =o[atTop]
      (fun n ↦ h (T n)) := by
    rw [isLittleO_iff]
    intro c hc
    let m : ℝ := min (c / 8) (1 / 2)
    have hc8 : (0 : ℝ) < m := by positivity
    filter_upwards [hT_free, hT_o.bound hc8, hε_o.bound hc8, hp_le] with n hfree hbT hbε hpn
    have hTn_nn : 0 ≤ h (T n) := hh_nn (T n)
    have hε_le : |ε n| ≤ m := by simpa using hbε
    have hε_val : ε n ≤ m := (le_abs_self _).trans hε_le
    let μ : ℝ := max (ε n) (0 : ℝ)
    have hμ_nn : 0 ≤ μ := le_max_right _ _
    have hμ_le : μ ≤ m := max_le hε_val hc8.le
    have hp_abs_T : |p (T n)| ≤ μ * h (T n) :=
      (hpn (T n)).trans (mul_le_mul_of_nonneg_right (le_max_left (ε n) (0 : ℝ)) hTn_nn)
    have hp_ub : ∀ G : SimpleGraph (Fin n), p G ≤ μ * h G := fun G ↦
      (le_abs_self (p G)).trans ((hpn G).trans
        (mul_le_mul_of_nonneg_right (le_max_left (ε n) (0 : ℝ)) (hh_nn G)))
    have hp_T_lb : -(μ * h (T n)) ≤ p (T n) := (abs_le.mp hp_abs_T).1
    have hlow : (h + p) (T n) ≤ turanTypeFun (h + p) n F := le_turanTypeFun (h + p) hfree
    have hupp : turanTypeFun (h + p) n F ≤ (1 + μ) * turanTypeFun h n F := by
      rw [turanTypeFun_def]
      refine csSup_le ⟨(h + p) (⊥ : SimpleGraph (Fin n)), ⊥, free_bot hF_ne, rfl⟩ ?_
      rintro _ ⟨G, hG, rfl⟩
      have h1 := le_turanTypeFun h hG
      have h2 := hp_ub G
      have hsum : (fun G ↦ (h + p).toFun G) G = h G + p G := rfl
      rw [hsum]
      nlinarith [hh_nn G]
    have htur_ub : turanTypeFun h n F ≤ (1 + m) * h (T n) := by
      have h1 := le_abs_self (turanTypeFun h n F - h (T n))
      rw [Real.norm_of_nonneg hTn_nn] at hbT
      linarith [h1.trans hbT]
    have htur_nn : 0 ≤ turanTypeFun h n F := turanTypeFun_nonneg_of_nonneg hh_nn n hF_ne
    have hprod_ub : turanTypeFun (h + p) n F ≤ (1 + m) * ((1 + m) * h (T n)) :=
      hupp.trans (mul_le_mul (by linarith) htur_ub htur_nn (by linarith))
    have hc1 : m ≤ c / 8 := min_le_left _ _
    have hc2 : m ≤ 1 / 2 := min_le_right _ _
    have hm_sq : m ^ 2 ≤ m := by nlinarith
    have hexp : (1 + m) * ((1 + m) * h (T n)) =
        h (T n) + 2 * (m * h (T n)) + m ^ 2 * h (T n) := by ring
    have hm_mul : m ^ 2 * h (T n) ≤ m * h (T n) := mul_le_mul_of_nonneg_right hm_sq hTn_nn
    have hm_c : m * h (T n) ≤ (1 / 8) * (c * h (T n)) := by
      have := mul_le_mul_of_nonneg_right hc1 hTn_nn
      linarith [show (c / 8) * h (T n) = (1 / 8) * (c * h (T n)) by ring]
    have hμ_m : μ * h (T n) ≤ m * h (T n) := mul_le_mul_of_nonneg_right hμ_le hTn_nn
    have hct_nn : 0 ≤ c * h (T n) := mul_nonneg hc.le hTn_nn
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hlow), Real.norm_of_nonneg hTn_nn,
      GraphParameter.add_apply]
    linarith
  have hT_bigO : (fun n ↦ h (T n)) =O[atTop] (fun n ↦ (h + p) (T n)) := by
    rw [isBigO_iff]
    refine ⟨2, ?_⟩
    filter_upwards [hε_o.bound (by norm_num : (0 : ℝ) < 1 / 2), hp_le] with n hbε hpn
    have hTn_nn : 0 ≤ h (T n) := hh_nn (T n)
    have hε_le : ε n ≤ 1 / 2 := (le_abs_self _).trans (by simpa using hbε)
    have hp_lb : -(1 / 2 * h (T n)) ≤ p (T n) := by
      have h1 := (abs_le.mp (hpn (T n))).1
      nlinarith
    have hsum_nn : 0 ≤ (h + p) (T n) := by rw [GraphParameter.add_apply]; linarith
    rw [Real.norm_of_nonneg hTn_nn, Real.norm_of_nonneg hsum_nn, GraphParameter.add_apply]
    linarith
  exact hdiff_o.trans_isBigO hT_bigO

/-- **Section 3 closure under `o(h)` perturbation (weak case)**: adding a perturbation `p` with
`|p G| ≤ ε n * h G` (`ε = o(1)`) to a nonnegative weakly `k`-ESS parameter `h` yields a weakly
`k`-ESS parameter. -/
theorem GraphParameter.IsWeaklyESS.add_of_littleO_bound {h p : GraphParameter} {k : ℕ}
    (hh : h.IsWeaklyESS k)
    (hh_nn : ∀ ⦃V : Type⦄ [Fintype V] (G : SimpleGraph V), 0 ≤ h G)
    (hp : ∃ ε : ℕ → ℝ, ε =o[atTop] (fun _ : ℕ ↦ (1 : ℝ)) ∧
      ∀ᶠ n in atTop, ∀ G : SimpleGraph (Fin n), |p G| ≤ ε n * h G) :
    (h + p).IsWeaklyESS k := by
  obtain ⟨ε, hε_o, hp_le⟩ := hp
  have hk2 : 2 ≤ k := hh.two_le
  intro W _ F hF
  obtain ⟨T, hT_parts, hT_o⟩ := hh F hF
  have hnot_col : ¬ F.Colorable (k - 1) := by
    rw [← chromaticNumber_le_iff_colorable, hF]
    intro hle; exact absurd (Nat.cast_le.mp hle) (by omega)
  have hT_free : ∀ᶠ n in atTop, F.Free (T n) := hT_parts.mono fun n ⟨V, _, ⟨e⟩⟩ ↦ by
    rw [free_congr .refl e]
    exact free_of_colorable hnot_col (by simpa using completeMultipartiteGraph.colorable V)
  exact ⟨T, hT_parts, littleO_perturbation_core (ne_bot_of_chromaticNumber_eq hk2 hF)
    hh_nn T hT_free hT_o hε_o hp_le⟩

/-- **Section 3 closure under `o(h)` perturbation (strong case)**: adding a perturbation `p` with
`|p G| ≤ ε n * h G` (`ε = o(1)`) to a nonnegative strongly `k`-ESS parameter `h` yields a strongly
`k`-ESS parameter. -/
theorem GraphParameter.IsStronglyESS.add_of_littleO_bound {h p : GraphParameter} {k : ℕ}
    (hh : h.IsStronglyESS k)
    (hh_nn : ∀ ⦃V : Type⦄ [Fintype V] (G : SimpleGraph V), 0 ≤ h G)
    (hp : ∃ ε : ℕ → ℝ, ε =o[atTop] (fun _ : ℕ ↦ (1 : ℝ)) ∧
      ∀ᶠ n in atTop, ∀ G : SimpleGraph (Fin n), |p G| ≤ ε n * h G) :
    (h + p).IsStronglyESS k := by
  obtain ⟨ε, hε_o, hp_le⟩ := hp
  have hk2 : 2 ≤ k := hh.two_le
  refine ⟨hh.1, fun {W} _ F hF ↦ littleO_perturbation_core (ne_bot_of_chromaticNumber_eq hk2 hF)
    hh_nn (fun n ↦ turanGraph n (k - 1))
    (Eventually.of_forall (turanGraph_free_of_chromaticNumber_eq hk2 hF))
    (hh.2 F hF) hε_o hp_le⟩

end ParameterClosure

/-! ### 3. Rainbow Turán Graph Partition -/

section RainbowPartition

/-- The **rainbow Turán `GraphPartition`** associated with a forbidden graph `F`, whose allowed
graphs are those admitting a proper edge-coloring without a rainbow copy of `F`. -/
@[expose]
def rainbowPartition {W : Type*} (F : SimpleGraph W) : GraphPartition :=
  GraphPartition.ofAllowed (fun ⦃_⦄ G ↦ AdmitsRainbowFreeProperEdgeColoring F G)
    (fun _ _ _ _ e ↦ (admitsRainbowFreeProperEdgeColoring_congr .refl e).mp)

@[simp]
lemma rainbowPartition_allowed {W : Type*} (F : SimpleGraph W) {V : Type} (G : SimpleGraph V) :
    (rainbowPartition F).allowed G ↔ AdmitsRainbowFreeProperEdgeColoring F G := Iff.rfl

/-- `rainbowPartition F` is a monotone `GraphPartition`. -/
theorem isMonotone_rainbowPartition {W : Type*} (F : SimpleGraph W) :
    (rainbowPartition F).IsMonotone :=
  fun _ _ _ _ _ _ hsub hG ↦ hG.of_isContained hsub

end RainbowPartition

end Papers.arxiv_2410_09617
