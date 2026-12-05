module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajeet Kumar, Subhamoy Maitra, Somjit Roy,
   "Almost Perfect Mutually Unbiased Bases that are Sparse", arXiv:2402.03964 (v1),
   https://arxiv.org/abs/2402.03964v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.Asymptotics.Theta
public import Papers.arxiv_2402_03964.BasisConstruction
public import Papers.arxiv_2402_03964.BiangularWeighing
public import Papers.arxiv_2402_03964.LatinDesigns
public import Papers.arxiv_2402_03964.TruncatedMOLS

/-!
# Reshaped Prime-Power Block Designs and APMUBs in Dimension $(q - e)(q + f)$

Formalizes Section 5.2 of `arXiv:2402.03964v1` under standard Lean axioms: puncturing a prime-power
$(q^2, q, 1)$-ARBIBD to $(q - e)(q + f)$ points (Construction 4, Lemma 8), iterative mark-balancing
and parallel-class reshaping into $\lfloor (q - e) / f \rfloor + 1$ uniform classes of size $q + f$
and block size $q - e$ with $\mu = 1$ (Construction 5, Lemma 9), the worked $6$-class $d = 32$
example ($r = 6 > \lfloor (7 - 3) / 1 \rfloor + 1 = 5$), and the resulting sparse complex APMUB and
real APRMUB families, asymptotics, and Paley specializations (Theorem 3, Remark 2, Corollary 4).

## Main declarations
- `puncturedRemovedFull`, `puncturedRemovedPart`, `puncturedGround`, `card_puncturedGround_eq`,
  `puncturedArbibd`, `isGeneralRBD_puncturedArbibd`, `exists_generalRBD_punctured_arbibd`.
- `div_sub_sub_eq_div_add_one`, `sum_excess_eq_mul`, `exists_balanced_marking`, `reshapedArbibd`,
  `isUniformRBD_reshapedArbibd`, `exists_uniformRBD_reshaped_arbibd`, `reshapedExample32RBD`,
  `isUniformRBD_reshapedExample32RBD`, `exists_six_aprmub_dim_thirtyTwo`.
- `add_le_three_halves_sqrt_iff_four_mul_add_le`, `sqrt_add_div_sub_sub_one_isBigO`,
  `exists_apmub_primePow_sub_mul_add`, `exists_aprmub_primePow_sub_mul_add`,
  `sub_div_isTheta_sqrt_dim`, `reshapedClassCount_isTheta_sqrt_dim`,
  `exists_apmub_primePow_sq_sub_one`, `exists_aprmub_primePow_sq_sub_one`,
  `exists_aprmub_fermat_primePow_sq_sub_one`, `exists_five_aprmub_dim_twentyFour`,
  `exists_aprmub_primePow_sq_sub_one_of_paley`, `exists_aprmub_sq_sub_one_paley_examples`.

## Source correspondence & errata
- `main.tex` (`arXiv:2402.03964v1`), Section 5.2 (lines 776–1155)
  and Section 5.3 (line 1158): Constructions 4–5, Lemmas 8–9, worked $d = 32$ example ($P_2..P_7$),
  Theorem 3, Remark 2, and Corollary 4 (including Sylvester and Paley specializations).
  Source discrepancies: None.
-/

public section
namespace Papers.arxiv_2402_03964
open Finset Matrix BlockDesign
open scoped Matrix Asymptotics

/-! ### 1. Construction 4 and Lemma 8: Punctured Prime-Power ARBIBD -/

private lemma card_fin_filter_Ico {n a b : ℕ} (hab : a ≤ b) (hbn : b ≤ n) :
    #(univ.filter fun i : Fin n ↦ a ≤ i.1 ∧ i.1 < b) = b - a := by
  rw [← Fintype.card_fin (b - a), ← card_univ]; exact card_bij
    (fun (i : Fin n) hi ↦ (⟨i.1 - a, by simp at hi; omega⟩ : Fin (b - a))) (fun _ _ ↦ mem_univ _)
    (fun _ hi₁ _ hi₂ h ↦ Fin.ext (by have := congrArg Fin.val h; simp at hi₁ hi₂ this; omega))
    (fun u _ ↦ ⟨⟨a + u.1, by omega⟩, by simp; omega, Fin.ext (by dsimp; omega)⟩)
private lemma card_fin_filter_lt {n b : ℕ} (hbn : b ≤ n) :
    #(univ.filter fun i : Fin n ↦ i.1 < b) = b := by
  simpa using card_fin_filter_Ico (Nat.zero_le b) hbn
private lemma card_fin_filter_ge {n a : ℕ} (han : a ≤ n) :
    #(univ.filter fun i : Fin n ↦ a ≤ i.1) = n - a := by
  rw [show (univ.filter fun i : Fin n ↦ a ≤ i.1) = univ.filter fun i : Fin n ↦ a ≤ i.1 ∧ i.1 < n by
    ext i; simp, card_fin_filter_Ico han le_rfl]
/-- Full-row puncture set $S_1$: union of the last $e - f$ row blocks of `Fin q × Fin q`. -/
def puncturedRemovedFull (q e f : ℕ) : Finset (Fin q × Fin q) :=
  univ.filter fun p ↦ q - (e - f) ≤ p.1.1
lemma puncturedRemovedFull_def (q e f : ℕ) :
    puncturedRemovedFull q e f = univ.filter fun p ↦ q - (e - f) ≤ p.1.1 := by rfl
/-- Partial-row puncture set $S_2$: last $e$ points in each of the $f$ middle rows of
`Fin q × Fin q`. -/
def puncturedRemovedPart (q e f : ℕ) : Finset (Fin q × Fin q) :=
  univ.filter fun p ↦ q - e ≤ p.1.1 ∧ p.1.1 < q - (e - f) ∧ q - e ≤ p.2.1
lemma puncturedRemovedPart_def (q e f : ℕ) : puncturedRemovedPart q e f =
    univ.filter fun p ↦ q - e ≤ p.1.1 ∧ p.1.1 < q - (e - f) ∧ q - e ≤ p.2.1 := by rfl
/-- Punctured ground set
`(Fin q × Fin q) \ (puncturedRemovedFull q e f ∪ puncturedRemovedPart q e f)`. -/
def puncturedGround (q e f : ℕ) : Finset (Fin q × Fin q) :=
  univ \ (puncturedRemovedFull q e f ∪ puncturedRemovedPart q e f)
lemma puncturedGround_def (q e f : ℕ) : puncturedGround q e f =
    univ \ (puncturedRemovedFull q e f ∪ puncturedRemovedPart q e f) := by rfl
private lemma mem_puncturedGround_iff {q e f : ℕ} (hfe : f ≤ e) (heq : e ≤ q) (p : Fin q × Fin q) :
    p ∈ puncturedGround q e f ↔
      p.1.1 < q - e ∨ (q - e ≤ p.1.1 ∧ p.1.1 < q - e + f ∧ p.2.1 < q - e) := by
  simp only [puncturedGround_def, puncturedRemovedFull_def, puncturedRemovedPart_def, mem_sdiff,
    mem_univ, true_and, mem_union, mem_filter]; omega
/-- Disjointness and cardinality identities for `puncturedRemovedFull`, `puncturedRemovedPart`, and
`puncturedGround` (`#(puncturedGround q e f) = (q - e) * (q + f)`). -/
theorem card_puncturedGround_eq {q e f : ℕ} (hfe : f ≤ e) (heq : e ≤ q) :
    Disjoint (puncturedRemovedFull q e f) (puncturedRemovedPart q e f) ∧
      #(puncturedRemovedFull q e f) = (e - f) * q ∧ #(puncturedRemovedPart q e f) = e * f ∧
      #(puncturedRemovedFull q e f ∪ puncturedRemovedPart q e f) = (e - f) * q + e * f ∧
      #(puncturedGround q e f) = (q - e) * (q + f) := by
  have hdisj : Disjoint (puncturedRemovedFull q e f) (puncturedRemovedPart q e f) :=
    disjoint_left.mpr fun p hp₁ hp₂ ↦ by
      simp only [puncturedRemovedFull_def, puncturedRemovedPart_def, mem_filter] at hp₁ hp₂; omega
  have hS₁ : #(puncturedRemovedFull q e f) = (e - f) * q := by
    rw [show puncturedRemovedFull q e f = (univ.filter fun i : Fin q ↦ q - (e - f) ≤ i.1) ×ˢ univ by
      ext ⟨i, j⟩; simp [puncturedRemovedFull_def], card_product,
      card_fin_filter_ge (Nat.sub_le _ _), card_univ, Fintype.card_fin]; congr 1; omega
  have hS₂ : #(puncturedRemovedPart q e f) = e * f := by
    rw [show puncturedRemovedPart q e f = (univ.filter fun i : Fin q ↦ q - e ≤ i.1 ∧
      i.1 < q - (e - f)) ×ˢ (univ.filter fun j : Fin q ↦ q - e ≤ j.1) by
      ext ⟨i, j⟩; simp [puncturedRemovedPart_def, and_assoc], card_product,
      card_fin_filter_Ico (by omega) (Nat.sub_le _ _), card_fin_filter_ge (Nat.sub_le _ _),
      show q - (e - f) - (q - e) = f by omega, show q - (q - e) = e by omega, Nat.mul_comm]
  have hunion := (card_union_of_disjoint hdisj).trans (by rw [hS₁, hS₂])
  have hid : (e - f) * q + e * f + (q - e) * (q + f) = q * q := by zify [hfe, heq]; ring
  refine ⟨hdisj, hS₁, hS₂, hunion, ?_⟩; rw [puncturedGround_def, card_sdiff_of_subset
    (subset_univ _), card_univ, Fintype.card_prod, Fintype.card_fin, hunion]; omega
private def restrictSub {α : Type*} [DecidableEq α] (U b : Finset α) : Finset {x : α // x ∈ U} :=
  univ.filter fun x ↦ x.1 ∈ b
private lemma mem_restrictSub_iff {α : Type*} [DecidableEq α] {U b : Finset α}
    {x : {x : α // x ∈ U}} : x ∈ restrictSub U b ↔ x.1 ∈ b := by simp [restrictSub]
private lemma card_restrictSub {α : Type*} [DecidableEq α] (U b : Finset α) :
    #(restrictSub U b) = #(b ∩ U) := by
  rw [← card_map (Function.Embedding.subtype _)]; congr 1; ext; simp [mem_restrictSub_iff, and_comm]
private lemma restrictSub_inter {α : Type*} [DecidableEq α] (U b₁ b₂ : Finset α) :
    restrictSub U (b₁ ∩ b₂) = restrictSub U b₁ ∩ restrictSub U b₂ := by
  ext; simp [mem_restrictSub_iff]
private def restrictParallelClass {α : Type*} [DecidableEq α] (U : Finset α)
    (C : Finset (Finset α)) : Finset (Finset {x : α // x ∈ U}) :=
  (C.image (restrictSub U)).filter Finset.Nonempty
private lemma isParallelClass_restrictParallelClass {α : Type*} [DecidableEq α] (U : Finset α)
    {C : Finset (Finset α)} (hC : IsParallelClass C) :
    IsParallelClass (restrictParallelClass U C) := by
  refine isParallelClass_iff_forall.mpr ⟨fun _ hB ↦ (mem_filter.mp hB).2,
    fun B₁ hB₁ B₂ hB₂ hne ↦ ?_, fun x ↦ ?_⟩
  · rcases mem_image.mp (mem_filter.mp hB₁).1 with ⟨b₁, hb₁, rfl⟩
    rcases mem_image.mp (mem_filter.mp hB₂).1 with ⟨b₂, hb₂, rfl⟩
    exact disjoint_left.mpr fun x hx₁ hx₂ ↦ hne (congrArg (restrictSub U)
      (hC.eq_of_mem hb₁ hb₂ (mem_restrictSub_iff.mp hx₁) (mem_restrictSub_iff.mp hx₂)))
  · obtain ⟨b, hb, hxb⟩ := (isParallelClass_iff.mp hC).2.2 x.1
    exact ⟨restrictSub U b, mem_filter.mpr ⟨mem_image_of_mem _ hb,
      ⟨x, mem_restrictSub_iff.mpr hxb⟩⟩, mem_restrictSub_iff.mpr hxb⟩
private def gridRow (q : ℕ) (i : Fin q) : Finset (Fin q × Fin q) :=
  univ.image fun j : Fin q ↦ (i, j)
private lemma mem_gridRow_iff {q : ℕ} {i : Fin q} {p : Fin q × Fin q} :
    p ∈ gridRow q i ↔ p.1 = i := by rcases p with ⟨x, y⟩; simp [gridRow, eq_comm]
private lemma molsRowClass_eq_image_gridRow (q : ℕ) : molsRowClass q = univ.image (gridRow q) := by
  rw [molsRowClass_def]; rfl
private lemma card_restrictSub_gridRow {q e f : ℕ} (hfe : f ≤ e) (heq : e ≤ q) (i : Fin q) :
    #(restrictSub (puncturedGround q e f) (gridRow q i)) =
      if i.1 < q - e then q else if i.1 < q - e + f then q - e else 0 := by
  rw [card_restrictSub]; split_ifs with h1 h2
  · rw [inter_eq_left.mpr fun p hp ↦ (mem_puncturedGround_iff hfe heq p).mpr
      (by rw [mem_gridRow_iff.mp hp]; exact Or.inl h1), gridRow,
      card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2), card_univ, Fintype.card_fin]
  · rw [show gridRow q i ∩ puncturedGround q e f =
        (univ.filter fun j : Fin q ↦ j.1 < q - e).image fun j ↦ (i, j) by
      ext ⟨x, y⟩; simp only [mem_inter, mem_gridRow_iff, mem_puncturedGround_iff hfe heq, mem_image,
        mem_filter, mem_univ, true_and, Prod.mk.injEq]
      exact ⟨fun ⟨hx, hp⟩ ↦ ⟨y, by subst hx; rcases hp with _ | ⟨_, _, _⟩ <;> omega, hx.symm, rfl⟩,
        fun ⟨j, hj, hx, hy⟩ ↦ by subst hx hy; exact ⟨rfl, Or.inr ⟨by omega, h2, hj⟩⟩⟩,
      card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2, card_fin_filter_lt (Nat.sub_le q e)]
  · refine card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_)
    rcases mem_inter.mp hp with ⟨hpi, hpU⟩; rw [mem_gridRow_iff] at hpi; subst hpi
    rcases (mem_puncturedGround_iff hfe heq p).mp hpU with _ | ⟨_, _, _⟩ <;> omega
private noncomputable def basePrimePowARBIBD {q : ℕ} (hq : IsPrimePow q) :
    Fin (q + 1) → Finset (Finset (Fin q × Fin q)) :=
  rbdOfMOLS (exists_complete_mols_of_isPrimePow hq).choose ∘ finCongr (by have := hq.two_le; omega)
private lemma isExactInterRBD_basePrimePowARBIBD {q : ℕ} (hq : IsPrimePow q) :
    IsExactInterRBD q q (basePrimePowARBIBD hq) ∧ basePrimePowARBIBD hq 0 = molsRowClass q :=
  ⟨(isExactInterRBD_rbdOfMOLS (by have := hq.two_le; omega)
    (exists_complete_mols_of_isPrimePow hq).choose_spec).comp_equiv _, rbdOfMOLS_zero _⟩
private noncomputable def puncturedSubRBD {q : ℕ} (hq : IsPrimePow q) (e f : ℕ) :
    Fin (q + 1) → Finset (Finset {p : Fin q × Fin q // p ∈ puncturedGround q e f}) :=
  fun l ↦ restrictParallelClass (puncturedGround q e f) (basePrimePowARBIBD hq l)
private noncomputable def puncturedGroundEquiv {q e f : ℕ} (hfe : f ≤ e) (heq : e ≤ q) :
    {p : Fin q × Fin q // p ∈ puncturedGround q e f} ≃ Fin ((q - e) * (q + f)) :=
  Fintype.equivFinOfCardEq
    ((Fintype.card_coe (puncturedGround q e f)).trans (card_puncturedGround_eq hfe heq).2.2.2.2)
/-- Punctures the prime-power `(q^2, q, 1)`-ARBIBD to `Fin ((q - e) * (q + f))`. -/
noncomputable def puncturedArbibd {q e f : ℕ} (hq : IsPrimePow q) (hfe : f ≤ e) (heq : e ≤ q) :
    Fin (q + 1) → Finset (Finset (Fin ((q - e) * (q + f)))) :=
  fun l ↦ (puncturedSubRBD hq e f l).map (puncturedGroundEquiv hfe heq).finsetCongr.toEmbedding
private lemma card_inter_row_of_ne_zero {q : ℕ} (hq : IsPrimePow q) {l : Fin (q + 1)} (hl : l ≠ 0)
    {b : Finset (Fin q × Fin q)} (hb : b ∈ basePrimePowARBIBD hq l) (i : Fin q) :
    #(b ∩ gridRow q i) = 1 := by
  obtain ⟨hEx, h0⟩ := isExactInterRBD_basePrimePowARBIBD hq
  exact hEx.card_inter_eq_one hl hb
    (by rw [h0, molsRowClass_eq_image_gridRow]; exact mem_image_of_mem _ (mem_univ i))
private lemma card_filter_lt_of_ne_zero {q : ℕ} (hq : IsPrimePow q) {l : Fin (q + 1)} (hl : l ≠ 0)
    {b : Finset (Fin q × Fin q)} (hb : b ∈ basePrimePowARBIBD hq l) {m : ℕ} (hm : m ≤ q) :
    #(b.filter fun p ↦ p.1.1 < m) = m := by
  rw [show b.filter (fun p ↦ p.1.1 < m) = (univ.filter fun i : Fin q ↦ i.1 < m).biUnion
      (fun i ↦ b ∩ gridRow q i) by ext p; simp [mem_gridRow_iff, and_comm],
    card_biUnion fun _ _ _ _ hne ↦ disjoint_left.mpr fun p h₁ h₂ ↦ hne
      ((mem_gridRow_iff.mp (mem_inter.mp h₁).2).symm.trans
        (mem_gridRow_iff.mp (mem_inter.mp h₂).2)),
    sum_congr rfl fun i _ ↦ card_inter_row_of_ne_zero hq hl hb i, sum_const, smul_eq_mul, mul_one,
    card_fin_filter_lt hm]
private lemma card_restrictSub_of_ne_zero {q e f : ℕ} (hq : IsPrimePow q) (hfe : f ≤ e)
    (heq : e < q) {l : Fin (q + 1)} (hl : l ≠ 0) {b : Finset (Fin q × Fin q)}
    (hb : b ∈ basePrimePowARBIBD hq l) : q - e ≤ #(restrictSub (puncturedGround q e f) b) ∧
      #(restrictSub (puncturedGround q e f) b) ≤ q - e + f := by
  rw [card_restrictSub]; refine ⟨?_, ?_⟩
  · rw [← card_filter_lt_of_ne_zero hq hl hb (Nat.sub_le q e)]
    exact card_le_card fun p hp ↦ mem_inter.mpr ⟨(mem_filter.mp hp).1,
      (mem_puncturedGround_iff hfe heq.le p).mpr (Or.inl (mem_filter.mp hp).2)⟩
  · rw [← card_filter_lt_of_ne_zero hq hl hb (by omega : q - e + f ≤ q)]
    refine card_le_card fun p hp ↦ mem_filter.mpr ⟨(mem_inter.mp hp).1, ?_⟩
    rcases (mem_puncturedGround_iff hfe heq.le p).mp (mem_inter.mp hp).2 with _ | ⟨_, _, _⟩ <;>
      omega
private lemma isGeneralRBD_puncturedSubRBD {q e f : ℕ} (hq : IsPrimePow q) (hfe : f ≤ e)
    (heq : e < q) : IsGeneralRBD 1 (puncturedSubRBD hq e f) ∧
      puncturedSubRBD hq e f 0 = (univ.filter fun i : Fin q ↦ i.1 < q - e + f).image
        (fun i ↦ restrictSub (puncturedGround q e f) (gridRow q i)) ∧
      #(puncturedSubRBD hq e f 0) = q - (e - f) ∧
      (∀ B ∈ puncturedSubRBD hq e f 0, #B = q - e ∨ #B = q) ∧
      ∀ l : Fin (q + 1), l ≠ 0 → #(puncturedSubRBD hq e f l) = q := by
  obtain ⟨hEx, h0⟩ := isExactInterRBD_basePrimePowARBIBD hq
  let U := puncturedGround q e f; have hqe_pos : 0 < q - e := Nat.sub_pos_of_lt heq
  let R (i : Fin q) : Finset {p // p ∈ U} := restrictSub U (gridRow q i)
  let I := univ.filter fun i : Fin q ↦ i.1 < q - e + f
  have hRne {i} (hi : i ∈ I) : (R i).Nonempty := by
    have := (mem_filter.mp hi).2; rw [← card_pos, card_restrictSub_gridRow hfe heq.le]
    split_ifs <;> omega
  have hEq0 : puncturedSubRBD hq e f 0 = I.image R := by
    change restrictParallelClass U (basePrimePowARBIBD hq 0) = I.image R
    rw [h0, molsRowClass_eq_image_gridRow, restrictParallelClass, image_image]
    ext B; simp only [mem_filter, mem_image, mem_univ, true_and, I, Function.comp_apply, R]
    refine ⟨fun ⟨⟨i, hiB⟩, hne⟩ ↦ ⟨i, ?_, hiB⟩,
      fun ⟨i, hi, hiB⟩ ↦ ⟨⟨i, hiB⟩, hiB ▸ hRne (mem_filter.mpr ⟨mem_univ _, hi⟩)⟩⟩
    subst hiB; rw [← card_pos, card_restrictSub_gridRow hfe heq.le] at hne
    split_ifs at hne <;> omega
  have hinj0 : Set.InjOn R I := fun i₁ hi₁ i₂ _ hR ↦ by
    obtain ⟨x, hx₁⟩ := hRne hi₁; have hx₂ : x ∈ R i₂ := hR ▸ hx₁
    exact (mem_gridRow_iff.mp (mem_restrictSub_iff.mp hx₁)).symm.trans
      (mem_gridRow_iff.mp (mem_restrictSub_iff.mp hx₂))
  refine ⟨isGeneralRBD_iff.mpr ⟨fun l ↦
    isParallelClass_restrictParallelClass U (hEx.isUniformRBD.isParallelClass l),
    fun l m hlm B₁ hB₁ B₂ hB₂ ↦ by
      rcases mem_image.mp (mem_filter.mp hB₁).1 with ⟨b₁, hb₁, rfl⟩
      rcases mem_image.mp (mem_filter.mp hB₂).1 with ⟨b₂, hb₂, rfl⟩
      rw [← restrictSub_inter, card_restrictSub]
      exact (card_le_card inter_subset_left).trans (hEx.card_inter_eq_one hlm hb₁ hb₂).le⟩, hEq0,
    by rw [hEq0, card_image_of_injOn hinj0, card_fin_filter_lt (by omega)]; omega,
    fun B hB ↦ ?_, fun l hl ↦ ?_⟩
  · rw [hEq0] at hB; rcases mem_image.mp hB with ⟨i, hi, rfl⟩; dsimp only [R]
    rw [card_restrictSub_gridRow hfe heq.le i]; have := (mem_filter.mp hi).2
    split_ifs <;> first | exact Or.inr rfl | exact Or.inl rfl
  · have hposB {b} (hb : b ∈ basePrimePowARBIBD hq l) : (restrictSub U b).Nonempty :=
      card_pos.mp (lt_of_lt_of_le hqe_pos (card_restrictSub_of_ne_zero hq hfe heq hl hb).1)
    rw [show puncturedSubRBD hq e f l = (basePrimePowARBIBD hq l).image (restrictSub U) from
      filter_eq_self.mpr fun _ hB ↦ by rcases mem_image.mp hB with ⟨b, hb, rfl⟩; exact hposB hb,
      card_image_of_injOn fun b₁ hb₁ b₂ hb₂ hEqB ↦ by
        obtain ⟨x, hx₁⟩ := hposB hb₁
        exact (hEx.isUniformRBD.isParallelClass l).eq_of_mem hb₁ hb₂
          (mem_restrictSub_iff.mp hx₁) (mem_restrictSub_iff.mp (hEqB ▸ hx₁)),
      hEx.isUniformRBD.card_class l]
/-- `puncturedArbibd hq hfe heq.le` is a `(q + 1)`-class general RBD with `μ = 1` on
`Fin ((q - e) * (q + f))` and block sizes in `Icc (q - e) (q - e + f) ∪ {q}`. -/
theorem isGeneralRBD_puncturedArbibd {q e f : ℕ} (hq : IsPrimePow q) (hf : 0 < f) (hfe : f ≤ e)
    (heq : e < q) : let P := puncturedArbibd hq hfe heq.le
    IsGeneralRBD 1 P ∧ #(P 0) = q - (e - f) ∧ (∃ b ∈ P 0, #b = q - e) ∧
      (∀ b ∈ P 0, #b = q - e ∨ #b = q) ∧ (∀ l : Fin (q + 1), l ≠ 0 → #(P l) = q) ∧
      (∀ l : Fin (q + 1), l ≠ 0 → ∀ b ∈ P l, #b ∈ Icc (q - e) (q - e + f)) ∧
      ∀ l : Fin (q + 1), ∀ b ∈ P l, #b ∈ Icc (q - e) (q - e + f) ∪ {q} := by
  intro P; obtain ⟨hGen, hEq0, hc0, hb0, hrest⟩ := isGeneralRBD_puncturedSubRBD hq hfe heq
  let eqv := puncturedGroundEquiv (q := q) hfe heq.le
  have hPGen : IsGeneralRBD 1 P := isGeneralRBD_iff.mpr
    ⟨fun l ↦ (hGen.isParallelClass l).map eqv, fun l m hlm b₁' hb₁' b₂' hb₂' ↦ by
      rcases mem_map.mp hb₁' with ⟨b₁, hb₁, rfl⟩; rcases mem_map.mp hb₂' with ⟨b₂, hb₂, rfl⟩
      rw [Equiv.coe_toEmbedding, Equiv.finsetCongr_apply, Equiv.finsetCongr_apply, ← map_inter,
        card_map]; exact hGen.card_inter_le hlm hb₁ hb₂⟩
  have hbl (l : Fin (q + 1)) (hl : l ≠ 0) (b' : Finset _) (hb' : b' ∈ P l) :
      #b' ∈ Icc (q - e) (q - e + f) := by
    rcases mem_map.mp hb' with ⟨B, hB, rfl⟩
    rcases mem_image.mp (mem_filter.mp hB).1 with ⟨b, hb, rfl⟩
    simpa [Equiv.finsetCongr_apply] using card_restrictSub_of_ne_zero hq hfe heq hl hb
  have hb0' (b' : Finset _) (hb' : b' ∈ P 0) : #b' = q - e ∨ #b' = q := by
    rcases mem_map.mp hb' with ⟨B, hB, rfl⟩; simpa [Equiv.finsetCongr_apply] using hb0 B hB
  refine ⟨hPGen, (card_map _).trans hc0,
    ⟨eqv.finsetCongr (restrictSub (puncturedGround q e f) (gridRow q ⟨q - e, by omega⟩)),
      mem_map_of_mem _ (hEq0 ▸ mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩)),
      by rw [Equiv.finsetCongr_apply, card_map, card_restrictSub_gridRow hfe heq.le]
         simp [show q - e < q - e + f by omega]⟩,
    hb0', fun l hl ↦ (card_map _).trans (hrest l hl), hbl, fun l b' hb' ↦ ?_⟩
  rcases eq_or_ne l 0 with rfl | hl
  · exact (hb0' b' hb').elim (fun h ↦ mem_union_left _ (mem_Icc.mpr ⟨by omega, by omega⟩))
      (fun h ↦ mem_union_right _ (mem_singleton.mpr h))
  · exact mem_union_left _ (hbl l hl b' hb')
/-- Existence of a `(q + 1)`-class general RBD on `Fin ((q - e) * (q + f))` with `μ = 1` and block
sizes in `Icc (q - e) (q - e + f) ∪ {q}`. -/
theorem exists_generalRBD_punctured_arbibd {q e f : ℕ} (hq : IsPrimePow q) (hf : 0 < f)
    (hfe : f ≤ e) (heq : e < q) :
    ∃ P : Fin (q + 1) → Finset (Finset (Fin ((q - e) * (q + f)))), IsGeneralRBD 1 P ∧
      #(P 0) = q - (e - f) ∧ (∃ b ∈ P 0, #b = q - e) ∧ (∀ b ∈ P 0, #b = q - e ∨ #b = q) ∧
      (∀ l : Fin (q + 1), l ≠ 0 → #(P l) = q) ∧
      (∀ l : Fin (q + 1), l ≠ 0 → ∀ b ∈ P l, #b ∈ Icc (q - e) (q - e + f)) ∧
      ∀ l : Fin (q + 1), ∀ b ∈ P l, #b ∈ Icc (q - e) (q - e + f) ∪ {q} :=
  ⟨puncturedArbibd hq hfe heq.le, isGeneralRBD_puncturedArbibd hq hf hfe heq⟩

/-! ### 2. Iterative Mark-Balancing Algorithm (Steps 2–3 of Construction 5) -/

/-- Class-count identity `(q - (e - f)) / f = (q - e) / f + 1` for `0 < f ≤ e ≤ q`. -/
theorem div_sub_sub_eq_div_add_one {q e f : ℕ} (hf : 0 < f) (hfe : f ≤ e) (heq : e ≤ q) :
    (q - (e - f)) / f = (q - e) / f + 1 := by
  rw [show q - (e - f) = (q - e) + f by omega, Nat.add_div_right _ hf]
/-- Total excess `∑ (#b - (q - e)) = (q - e) * f` across a `q`-block parallel class on
`(q - e) * (q + f)` points when every block has size at least `q - e`. -/
theorem sum_excess_eq_mul {X : Type*} [Fintype X] {q e f : ℕ} {C : Finset (Finset X)}
    (hC : IsParallelClass C) (hc : #C = q) (hcardX : Fintype.card X = (q - e) * (q + f))
    (hge : ∀ b ∈ C, q - e ≤ #b) : ∑ b ∈ C, (#b - (q - e)) = (q - e) * f := by
  have hadd : (∑ b ∈ C, (#b - (q - e))) + ∑ _b ∈ C, (q - e) = ∑ b ∈ C, #b := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun b hb ↦ Nat.sub_add_cancel (hge b hb)
  rw [sum_const, smul_eq_mul, hc, hC.sum_card_eq, hcardX] at hadd; zify at hadd ⊢; linarith
private def rowMarks {f q} (m : Fin f → Fin q → Bool) (j) := #(univ.filter fun u ↦ m u j)
private def colMarks {f q} (m : Fin f → Fin q → Bool) (u) := #(univ.filter fun j ↦ m u j)
private def markExcess {f q} (k : ℕ) (m : Fin f → Fin q → Bool) := ∑ u, (colMarks m u - k)
private def swapMark {f q : ℕ} (mark : Fin f → Fin q → Bool) (u v : Fin f) (j₀ : Fin q)
    (w : Fin f) (j : Fin q) : Bool :=
  if j = j₀ then (if w = u then false else if w = v then true else mark w j) else mark w j
/-- Existence of an `f × q` Boolean marking matrix with prescribed column sums `m j ≤ f` and uniform
row sums `q - e` whenever `∑ j, m j = (q - e) * f`. -/
theorem exists_balanced_marking {q e f : ℕ} {m : Fin q → ℕ} (hm_le : ∀ j : Fin q, m j ≤ f)
    (hm_sum : ∑ j : Fin q, m j = (q - e) * f) :
    ∃ mark : Fin f → Fin q → Bool, (∀ j : Fin q, #(univ.filter fun u : Fin f ↦ mark u j) = m j) ∧
      ∀ u : Fin f, #(univ.filter fun j : Fin q ↦ mark u j) = q - e := by
  let initMark : Fin f → Fin q → Bool := fun u j ↦ decide (u.1 < m j)
  suffices ∀ (k : ℕ) (mark : Fin f → Fin q → Bool), markExcess (q - e) mark = k →
      (∀ j, rowMarks mark j = m j) → ∃ mark' : Fin f → Fin q → Bool,
        (∀ j, rowMarks mark' j = m j) ∧ ∀ u, colMarks mark' u = q - e from
    this _ initMark rfl fun j ↦ by simpa [rowMarks, initMark] using card_fin_filter_lt (hm_le j)
  intro k; induction k using Nat.strong_induction_on with | ind k ih =>
  intro mark hk hrow
  have hsum_eq : ∑ u : Fin f, colMarks mark u = ∑ _u : Fin f, (q - e) := by
    have hcomm : ∑ u : Fin f, colMarks mark u = ∑ j : Fin q, rowMarks mark j := by
      simp only [colMarks, rowMarks, card_filter]; exact sum_comm
    rw [hcomm, sum_congr rfl fun j _ ↦ hrow j, hm_sum, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul, Nat.mul_comm]
  by_cases hk0 : k = 0
  · subst hk0; have hle (u : Fin f) : colMarks mark u ≤ q - e := by
      have := sum_eq_zero_iff.mp hk u (mem_univ u); omega
    refine ⟨mark, hrow, fun u ↦ ?_⟩; by_contra hne
    exact absurd hsum_eq
      (sum_lt_sum (s := univ) (fun w _ ↦ hle w) ⟨u, mem_univ u, lt_of_le_of_ne (hle u) hne⟩).ne
  · obtain ⟨u, -, hu_ne⟩ := exists_ne_zero_of_sum_ne_zero (by omega : markExcess (q - e) mark ≠ 0)
    obtain ⟨v, hv⟩ : ∃ v : Fin f, colMarks mark v < q - e := by
      by_contra! hge; have := sum_lt_sum (s := univ) (fun w _ ↦ hge w) ⟨u, mem_univ u, by omega⟩
      omega
    have huv : u ≠ v := fun hEq ↦ by subst hEq; omega
    let A := univ.filter fun j : Fin q ↦ mark u j = true
    let B := univ.filter fun j : Fin q ↦ ¬ mark v j = true
    have hA : #A = colMarks mark u := rfl
    have hB : colMarks mark v + #B = q := by
      simpa [B, colMarks] using card_filter_add_card_filter_not (s := (univ : Finset (Fin q)))
        (p := fun j : Fin q ↦ mark v j = true)
    have hpos : 0 < #(A ∩ B) := by
      have := card_union_add_card_inter A B
      have : #(A ∪ B) ≤ q := (card_le_card (subset_univ _)).trans (by simp); omega
    obtain ⟨j₀, hj₀⟩ := card_pos.mp hpos; rcases mem_inter.mp hj₀ with ⟨hjA, hjB⟩
    have hmu := (mem_filter.mp hjA).2; have hmv := Bool.eq_false_iff.mpr (mem_filter.mp hjB).2
    let mark' := swapMark mark u v j₀
    have hcu' : colMarks mark' u = colMarks mark u - 1 := by
      rw [colMarks, show (univ.filter fun j : Fin q ↦ mark' u j) = A.erase j₀ by
        ext j; by_cases hjj : j = j₀ <;> simp [mark', swapMark, A, hjj],
        card_erase_of_mem hjA, hA]
    have hlt : markExcess (q - e) mark' < markExcess (q - e) mark := sum_lt_sum (fun w _ ↦ by
      by_cases hwu : w = u; · subst hwu; rw [hcu']; omega
      · by_cases hwv : w = v
        · subst hwv; let Cv := univ.filter fun j : Fin q ↦ mark w j
          have hcv' : colMarks mark' w = colMarks mark w + 1 := by
            rw [colMarks, show (univ.filter fun j : Fin q ↦ mark' w j) = insert j₀ Cv by
              ext j; by_cases hjj : j = j₀ <;> simp [mark', swapMark, Cv, hjj, huv.symm],
              card_insert_of_notMem (by simp [Cv, hmv])]; rfl
          rw [hcv']; omega
        · rw [show colMarks mark' w = colMarks mark w from congrArg card
            (by ext j; by_cases hjj : j = j₀ <;> simp [mark', swapMark, hjj, hwu, hwv])])
      ⟨u, mem_univ u, by rw [hcu']; omega⟩
    refine ih _ (hk ▸ hlt) mark' rfl fun j ↦ ?_; by_cases hjj : j = j₀
    · subst hjj; let S := univ.filter fun w : Fin f ↦ mark w j
      have huS : u ∈ S := mem_filter.mpr ⟨mem_univ u, hmu⟩
      rw [rowMarks, show (univ.filter fun w : Fin f ↦ mark' w j) = insert v (S.erase u) by
        ext w; by_cases hwu : w = u <;> by_cases hwv : w = v <;>
          simp [mark', swapMark, S, hwu, hwv, huv, huv.symm],
        card_insert_of_notMem (by simp [S, hmv]), card_erase_of_mem huS,
        Nat.sub_add_cancel (card_pos.mpr ⟨u, huS⟩), ← rowMarks, hrow j]
    · rw [rowMarks, show (univ.filter fun w : Fin f ↦ mark' w j) =
        univ.filter fun w : Fin f ↦ mark w j by ext w; simp [mark', swapMark, hjj],
        ← rowMarks, hrow j]

/-! ### 3. Construction 5 and Lemma 9: Reshaped Uniform RBD on `(q - e) * (q + f)` Points -/

private lemma reshape_by_blocks {X : Type*} [DecidableEq X] {q e f : ℕ} (heq : e < q)
    {C : Finset (Finset X)} (hC : IsParallelClass C) (hc_card : #C = q)
    {d' : Fin f → Finset X} (hd'_card : ∀ u : Fin f, #(d' u) = q - e)
    (hd'_disj : ∀ u₁ u₂ : Fin f, u₁ ≠ u₂ → Disjoint (d' u₁) (d' u₂))
    (hsdiff : ∀ b ∈ C, #(b \ univ.biUnion d') = q - e) :
    ∃ P' : Finset (Finset X), IsParallelClass P' ∧ #P' = q + f ∧ (∀ B ∈ P', #B = q - e) ∧
      ∀ B ∈ P', (∃ b ∈ C, B ⊆ b) ∨ ∃ u : Fin f, B = d' u := by
  let eC : Fin q ≃ C := (Fintype.equivFinOfCardEq ((Fintype.card_coe C).trans hc_card)).symm
  let T : Finset X := univ.biUnion d'
  let blk : Fin q ⊕ Fin f → Finset X := Sum.elim (fun j ↦ (eC j).1 \ T) d'
  have hblk_card : ∀ s : Fin q ⊕ Fin f, #(blk s) = q - e :=
    fun | Sum.inl j => hsdiff (eC j).1 (eC j).2 | Sum.inr u => hd'_card u
  have hcd (j : Fin q) (u : Fin f) : Disjoint ((eC j).1 \ T) (d' u) :=
    sdiff_disjoint.mono_right (subset_biUnion_of_mem d' (mem_univ u))
  have hblk_disj : ∀ s₁ s₂ : Fin q ⊕ Fin f, s₁ ≠ s₂ → Disjoint (blk s₁) (blk s₂) := by
    rintro (j₁ | u₁) (j₂ | u₂) hne
    · exact ((isParallelClass_iff_forall.mp hC).2.1 _ (eC j₁).2 _ (eC j₂).2
        fun h ↦ hne (congrArg Sum.inl (eC.injective (Subtype.ext h)))).mono
        sdiff_subset sdiff_subset
    · exact hcd j₁ u₂
    · exact (hcd j₂ u₁).symm
    · exact hd'_disj u₁ u₂ fun h ↦ hne (congrArg Sum.inr h)
  have hblk_inj : Function.Injective blk := fun s₁ s₂ hEq ↦ by
    by_contra hne; have hd := hblk_disj s₁ s₂ hne; rw [hEq, disjoint_self, bot_eq_empty] at hd
    have hc := hblk_card s₂; rw [hd, card_empty] at hc; omega
  refine ⟨univ.image blk, isParallelClass_iff_forall.mpr ⟨fun B hB ↦ by
      rcases mem_image.mp hB with ⟨s, -, rfl⟩; exact card_pos.mp (by rw [hblk_card s]; omega),
    fun B₁ hB₁ B₂ hB₂ hne ↦ by
      rcases mem_image.mp hB₁ with ⟨s₁, -, rfl⟩; rcases mem_image.mp hB₂ with ⟨s₂, -, rfl⟩
      exact hblk_disj s₁ s₂ fun h ↦ hne (congrArg blk h), fun x ↦ ?_⟩,
    by rw [card_image_of_injective _ hblk_inj, card_univ, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_fin],
    fun B hB ↦ by rcases mem_image.mp hB with ⟨s, -, rfl⟩; exact hblk_card s, fun B hB ↦ ?_⟩
  · by_cases hxT : x ∈ T
    · rcases mem_biUnion.mp hxT with ⟨u, -, hxu⟩
      exact ⟨d' u, mem_image_of_mem blk (mem_univ (Sum.inr u)), hxu⟩
    · obtain ⟨b, hb, hxb⟩ := (isParallelClass_iff.mp hC).2.2 x; let j := eC.symm ⟨b, hb⟩
      exact ⟨(eC j).1 \ T, mem_image_of_mem blk (mem_univ (Sum.inl j)),
        mem_sdiff.mpr ⟨by dsimp [j]; simpa using hxb, hxT⟩⟩
  · rcases mem_image.mp hB with ⟨j | u, -, rfl⟩
    · exact Or.inl ⟨(eC j).1, (eC j).2, sdiff_subset⟩
    · exact Or.inr ⟨u, rfl⟩
private def groupRowNat (q e f k u : ℕ) : ℕ := if k = 0 then q - e + u else (k - 1) * f + u
private lemma groupRowNat_lt_sub {q e f k u : ℕ} (hk0 : k ≠ 0) (hk : k < (q - e) / f + 1)
    (hu : u < f) : (k - 1) * f + u < q - e := by
  have hm : k * f ≤ ((q - e) / f) * f := Nat.mul_le_mul_right f (by omega)
  have hle := Nat.div_mul_le_self (q - e) f
  have hkf : (k - 1) * f + f = k * f := by
    rw [show (k - 1) * f + f = (k - 1 + 1) * f by ring, show k - 1 + 1 = k by omega]
  omega
private lemma groupRowNat_lt {q e f k u : ℕ} (hk : k < (q - e) / f + 1) (hu : u < f) :
    groupRowNat q e f k u < q - e + f := by
  unfold groupRowNat; split_ifs with hk0; · omega
  · exact (groupRowNat_lt_sub hk0 hk hu).trans_le (by omega)
private def groupRowIdx {q e f : ℕ} (hfe : f ≤ e) (heq : e < q)
    (k : Fin ((q - e) / f + 1)) (u : Fin f) : Fin q :=
  ⟨groupRowNat q e f k.1 u.1, (groupRowNat_lt k.2 u.2).trans_le (by omega)⟩
private lemma groupRowIdx_injective {q e f : ℕ} (hf : 0 < f) (hfe : f ≤ e) (heq : e < q) :
    Function.Injective (fun p : Fin ((q - e) / f + 1) × Fin f ↦ groupRowIdx hfe heq p.1 p.2) := by
  rintro ⟨k₁, u₁⟩ ⟨k₂, u₂⟩ hEq
  have hv : groupRowNat q e f k₁.1 u₁.1 = groupRowNat q e f k₂.1 u₂.1 := congrArg Fin.val hEq
  unfold groupRowNat at hv; split_ifs at hv with hk₁ hk₂
  · exact Prod.ext (Fin.ext (hk₁.trans hk₂.symm)) (Fin.ext (by dsimp; omega))
  · exact absurd hv (by have := groupRowNat_lt_sub hk₂ k₂.2 u₂.2; omega)
  · exact absurd hv (by have := groupRowNat_lt_sub hk₁ k₁.2 u₁.2; omega)
  · have hdiv : ((k₁.1 - 1) * f + u₁.1) / f = ((k₂.1 - 1) * f + u₂.1) / f := congrArg (· / f) hv
    rw [Nat.mul_comm (k₁.1 - 1), Nat.mul_add_div hf, Nat.div_eq_zero_iff.mpr (Or.inr u₁.2),
      add_zero, Nat.mul_comm (k₂.1 - 1), Nat.mul_add_div hf,
      Nat.div_eq_zero_iff.mpr (Or.inr u₂.2), add_zero] at hdiv
    have hk_eq : k₁ = k₂ := Fin.ext (by omega); subst hk_eq
    exact Prod.ext rfl (Fin.ext (by dsimp; omega))
private lemma disjoint_restrictSub_groupRowIdx {q e f : ℕ} (hf : 0 < f) (hfe : f ≤ e)
    (heq : e < q) {k₁ k₂ : Fin ((q - e) / f + 1)} {u₁ u₂ : Fin f} (hne : (k₁, u₁) ≠ (k₂, u₂)) :
    Disjoint (restrictSub (puncturedGround q e f) (gridRow q (groupRowIdx hfe heq k₁ u₁)))
      (restrictSub (puncturedGround q e f) (gridRow q (groupRowIdx hfe heq k₂ u₂))) :=
  disjoint_left.mpr fun _ hx₁ hx₂ ↦ hne (groupRowIdx_injective hf hfe heq
    ((mem_gridRow_iff.mp (mem_restrictSub_iff.mp hx₁)).symm.trans
      (mem_gridRow_iff.mp (mem_restrictSub_iff.mp hx₂))))
private def targetClassIdx {q e f : ℕ} (hf : 0 < f) (hfe : f ≤ e) (heq : e < q)
    (k : Fin ((q - e) / f + 1)) : Fin (q + 1) :=
  ⟨k.1 + 1, by have := Nat.div_le_self (q - e) f; omega⟩
private lemma exists_reshaped_class_at {q e f : ℕ} (hq : IsPrimePow q) (hf : 0 < f) (hfe : f ≤ e)
    (heq : e < q) (k : Fin ((q - e) / f + 1)) :
    ∃ Pk : Finset (Finset {p // p ∈ puncturedGround q e f}),
      IsParallelClass Pk ∧ #Pk = q + f ∧ (∀ B ∈ Pk, #B = q - e) ∧
      ∀ B ∈ Pk, (∃ c ∈ puncturedSubRBD hq e f (targetClassIdx hf hfe heq k), B ⊆ c) ∨
        ∃ u : Fin f,
          B ⊆ restrictSub (puncturedGround q e f) (gridRow q (groupRowIdx hfe heq k u)) := by
  let U := puncturedGround q e f; let tgt := targetClassIdx hf hfe heq k
  have htgt_ne : tgt ≠ 0 := fun h ↦ absurd (congrArg Fin.val h) (by simp [tgt, targetClassIdx])
  obtain ⟨hGen, -, -, -, hrest⟩ := isGeneralRBD_puncturedSubRBD hq hfe heq
  let C := puncturedSubRBD hq e f tgt; have hC : IsParallelClass C := hGen.isParallelClass tgt
  have hc_card : #C = q := hrest tgt htgt_ne
  let Bsrc (u : Fin f) : Finset {p // p ∈ U} := restrictSub U (gridRow q (groupRowIdx hfe heq k u))
  have hBsrc_disj (u₁ u₂ : Fin f) (huv : u₁ ≠ u₂) : Disjoint (Bsrc u₁) (Bsrc u₂) :=
    disjoint_restrictSub_groupRowIdx hf hfe heq fun h ↦ huv (Prod.mk.inj h).2
  by_cases hk0 : k.1 = 0
  · have hidx0 (u : Fin f) : (groupRowIdx hfe heq k u).1 = q - e + u.1 := by
      change groupRowNat q e f k.1 u.1 = _; simp [groupRowNat, hk0]
    have hBsrc_card (u : Fin f) : #(Bsrc u) = q - e := by
      dsimp [Bsrc]; rw [card_restrictSub_gridRow hfe heq.le, hidx0 u]
      simp [show ¬ q - e + u.1 < q - e by omega, show q - e + u.1 < q - e + f by omega]
    have hmemT (x : {p // p ∈ U}) : x ∈ univ.biUnion Bsrc ↔ q - e ≤ x.1.1 := by
      simp only [Bsrc, mem_biUnion, mem_univ, true_and, mem_restrictSub_iff, mem_gridRow_iff]
      refine ⟨fun ⟨u, hx⟩ ↦ by have := congrArg Fin.val hx; rw [hidx0 u] at this; omega, ?_⟩
      intro hg; rcases (mem_puncturedGround_iff hfe heq.le x.1).mp x.2 with _ | ⟨_, _, _⟩
      · omega
      · exact ⟨⟨x.1.1 - (q - e), by omega⟩, Fin.ext (by rw [hidx0]; dsimp; omega)⟩
    have hsdiff (c : Finset _) (hc : c ∈ C) : #(c \ univ.biUnion Bsrc) = q - e := by
      rcases mem_image.mp (mem_filter.mp hc).1 with ⟨b, hb, rfl⟩
      rw [show restrictSub U b \ univ.biUnion Bsrc = restrictSub U (b.filter fun p ↦ p.1.1 < q - e)
        by ext x; simp only [mem_sdiff, mem_restrictSub_iff, hmemT, not_le, mem_filter],
        card_restrictSub, inter_eq_left.mpr fun p hp ↦ (mem_puncturedGround_iff hfe heq.le p).mpr
          (Or.inl (mem_filter.mp hp).2), card_filter_lt_of_ne_zero hq htgt_ne hb (Nat.sub_le q e)]
    obtain ⟨P', h₁, h₂, h₃, h₄⟩ := reshape_by_blocks heq hC hc_card hBsrc_card hBsrc_disj hsdiff
    exact ⟨P', h₁, h₂, h₃, fun B hB ↦ (h₄ B hB).imp_right fun ⟨u, hu⟩ ↦ ⟨u, hu.le⟩⟩
  · have hcb (c : Finset _) (hc : c ∈ C) : q - e ≤ #c ∧ #c ≤ q - e + f := by
      rcases mem_image.mp (mem_filter.mp hc).1 with ⟨b, hb, rfl⟩
      exact card_restrictSub_of_ne_zero hq hfe heq htgt_ne hb
    have hrow_lt (u : Fin f) : (groupRowIdx hfe heq k u).1 < q - e := by
      simpa [groupRowIdx, groupRowNat, hk0] using groupRowNat_lt_sub hk0 k.2 u.2
    let eC : Fin q ≃ C := (Fintype.equivFinOfCardEq ((Fintype.card_coe C).trans hc_card)).symm
    let c (j : Fin q) : Finset {p // p ∈ U} := (eC j).1
    have hc_disj (j₁ j₂ : Fin q) (hj : j₁ ≠ j₂) : Disjoint (c j₁) (c j₂) :=
      (isParallelClass_iff_forall.mp hC).2.1 _ (eC j₁).2 _ (eC j₂).2
        fun hEq ↦ hj (eC.injective (Subtype.ext hEq))
    have hm_sum : (∑ j : Fin q, (#(c j) - (q - e))) = (q - e) * f := by
      rw [← sum_excess_eq_mul hC hc_card ((Fintype.card_coe U).trans
        (card_puncturedGround_eq hfe heq.le).2.2.2.2) fun b hb ↦ (hcb b hb).1]
      exact (Equiv.sum_comp eC fun b : C ↦ #b.1 - (q - e)).trans
        (sum_coe_sort C fun b ↦ #b - (q - e))
    obtain ⟨mark, hrow, hcol⟩ := exists_balanced_marking
      (fun j ↦ by have := (hcb (c j) (eC j).2).2; omega) hm_sum
    have hex_x (u : Fin f) (j : Fin q) : ∃ x, Bsrc u ∩ c j = {x} := by
      refine card_eq_one.mp ?_; rcases mem_image.mp (mem_filter.mp (eC j).2).1 with ⟨b, hb, hbc⟩
      dsimp [Bsrc, c]; rw [← hbc, ← restrictSub_inter, card_restrictSub,
        inter_eq_left.mpr fun p hp ↦ (mem_puncturedGround_iff hfe heq.le p).mpr
          (Or.inl ((mem_gridRow_iff.mp (mem_inter.mp hp).1).symm ▸ hrow_lt u)),
        inter_comm, card_inter_row_of_ne_zero hq htgt_ne hb]
    let xOf (u : Fin f) (j : Fin q) := (hex_x u j).choose
    have hx (u : Fin f) (j : Fin q) : xOf u j ∈ Bsrc u ∧ xOf u j ∈ c j :=
      mem_inter.mp ((hex_x u j).choose_spec ▸ mem_singleton_self _)
    let d' (u : Fin f) := (univ.filter fun j : Fin q ↦ mark u j).image (xOf u)
    have hd'_sub (u : Fin f) : d' u ⊆ Bsrc u := fun _ hy ↦ by
      rcases mem_image.mp hy with ⟨j, -, rfl⟩; exact (hx u j).1
    have hd'_card (u : Fin f) : #(d' u) = q - e := by
      rw [card_image_of_injective _ fun j₁ j₂ hEq ↦ by
        by_contra hjj; exact disjoint_left.mp (hc_disj j₁ j₂ hjj) (hx u j₁).2
          (hEq ▸ (hx u j₂).2), hcol u]
    have hsdiff (b : Finset _) (hb : b ∈ C) : #(b \ univ.biUnion d') = q - e := by
      let j := eC.symm ⟨b, hb⟩; have hbj : b = c j := by dsimp [c, j]; simp
      rw [hbj, card_sdiff, show univ.biUnion d' ∩ c j =
          (univ.filter fun u : Fin f ↦ mark u j).image fun u ↦ xOf u j by
        ext y; simp only [mem_inter, mem_biUnion, mem_univ, true_and, d', mem_image, mem_filter]
        refine ⟨fun ⟨⟨u, j', hmj', hy⟩, hyc⟩ ↦ ?_,
          fun ⟨u, hmu, hy⟩ ↦ ⟨⟨u, j, hmu, hy⟩, hy ▸ (hx u j).2⟩⟩
        subst hy; obtain rfl : j' = j := by
          by_contra hne; exact disjoint_left.mp (hc_disj j' j hne) (hx u j').2 hyc
        exact ⟨u, hmj', rfl⟩,
        card_image_of_injective _ fun u₁ u₂ hEq ↦ by
          by_contra huv; exact disjoint_left.mp (hBsrc_disj u₁ u₂ huv) (hx u₁ j).1
            (hEq ▸ (hx u₂ j).1), hrow j]; have := (hcb (c j) (eC j).2).1; omega
    obtain ⟨P', h₁, h₂, h₃, h₄⟩ := reshape_by_blocks heq hC hc_card hd'_card
      (fun u₁ u₂ h ↦ (hBsrc_disj u₁ u₂ h).mono (hd'_sub u₁) (hd'_sub u₂)) hsdiff
    exact ⟨P', h₁, h₂, h₃, fun B hB ↦ (h₄ B hB).imp_right fun ⟨u, hu⟩ ↦ ⟨u, hu ▸ hd'_sub u⟩⟩
private noncomputable def reshapedSubRBD {q e f : ℕ} (hq : IsPrimePow q) (hf : 0 < f) (hfe : f ≤ e)
    (heq : e < q) (k : Fin ((q - e) / f + 1)) := (exists_reshaped_class_at hq hf hfe heq k).choose
/-- Reshapes `(q - e) / f + 1` parallel classes of `puncturedArbibd` into uniform classes of size
`q + f` and block size `q - e` on `Fin ((q - e) * (q + f))`. -/
noncomputable def reshapedArbibd {q e f : ℕ} (hq : IsPrimePow q) (hf : 0 < f) (hfe : f ≤ e)
    (heq : e < q) : Fin ((q - e) / f + 1) → Finset (Finset (Fin ((q - e) * (q + f)))) :=
  fun k ↦ (reshapedSubRBD hq hf hfe heq k).map
    (puncturedGroundEquiv hfe heq.le).finsetCongr.toEmbedding
/-- `reshapedArbibd hq hf hfe heq` is a uniform RBD with block size `q - e`, class size `q + f`,
and cross-class intersection bound `μ = 1`. -/
theorem isUniformRBD_reshapedArbibd {q e f : ℕ} (hq : IsPrimePow q) (hf : 0 < f) (hfe : f ≤ e)
    (heq : e < q) : IsUniformRBD (q - e) (q + f) 1 (reshapedArbibd hq hf hfe heq) := by
  have hspec := fun k ↦ (exists_reshaped_class_at hq hf hfe heq k).choose_spec
  obtain ⟨hGen, hEq0, -, -, -⟩ := isGeneralRBD_puncturedSubRBD hq hfe heq
  have hrm (k : Fin ((q - e) / f + 1)) (u : Fin f) :
      restrictSub (puncturedGround q e f) (gridRow q (groupRowIdx hfe heq k u)) ∈
        puncturedSubRBD hq e f 0 :=
    hEq0 ▸ mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, groupRowNat_lt k.2 u.2⟩)
  refine (isUniformRBD_iff.mpr ⟨isGeneralRBD_iff.mpr ⟨fun k ↦ (hspec k).1,
    fun k₁ k₂ hk B₁ hB₁ B₂ hB₂ ↦ ?_⟩, fun k ↦ (hspec k).2.1,
    fun k B hB ↦ (hspec k).2.2.1 B hB⟩).map (puncturedGroundEquiv hfe heq.le)
  have htgt_ne : targetClassIdx hf hfe heq k₁ ≠ targetClassIdx hf hfe heq k₂ :=
    fun h ↦ hk (Fin.ext (by have hv := congrArg Fin.val h; dsimp [targetClassIdx] at hv; omega))
  have htgt0 (k) : targetClassIdx hf hfe heq k ≠ 0 :=
    fun h ↦ absurd (congrArg Fin.val h) (by simp [targetClassIdx])
  rcases (hspec k₁).2.2.2 B₁ hB₁ with ⟨c₁, hc₁, hsub₁⟩ | ⟨u₁, hsub₁⟩ <;>
    rcases (hspec k₂).2.2.2 B₂ hB₂ with ⟨c₂, hc₂, hsub₂⟩ | ⟨u₂, hsub₂⟩
  · exact (card_le_card (inter_subset_inter hsub₁ hsub₂)).trans (hGen.card_inter_le htgt_ne hc₁ hc₂)
  · exact (card_le_card (inter_subset_inter hsub₁ hsub₂)).trans
      (hGen.card_inter_le (htgt0 k₁) hc₁ (hrm k₂ u₂))
  · exact (card_le_card (inter_subset_inter hsub₁ hsub₂)).trans
      (hGen.card_inter_le (htgt0 k₂).symm (hrm k₁ u₁) hc₂)
  · have hdisj := disjoint_restrictSub_groupRowIdx hf hfe heq (u₁ := u₁) (u₂ := u₂)
      fun h ↦ hk (Prod.mk.inj h).1
    rw [disjoint_iff_inter_eq_empty.mp (hdisj.mono hsub₁ hsub₂), card_empty]; omega
/-- Existence of a `((q - e) / f + 1)`-class uniform RBD on `Fin ((q - e) * (q + f))` with block
size `q - e`, class size `q + f`, and `μ = 1`. -/
theorem exists_uniformRBD_reshaped_arbibd {q e f : ℕ} (hq : IsPrimePow q) (hf : 0 < f)
    (hfe : f ≤ e) (heq : e < q) :
    ∃ P : Fin ((q - e) / f + 1) → Finset (Finset (Fin ((q - e) * (q + f)))),
      IsUniformRBD (q - e) (q + f) 1 P ∧ (1 < q - e → IsResolution (univ.biUnion P) (univ.image P) ∧
        #(univ.image P) = (q - e) / f + 1) :=
  let hP := isUniformRBD_reshapedArbibd hq hf hfe heq
  ⟨reshapedArbibd hq hf hfe heq, hP, fun h1 ↦ by simpa using hP.isResolution_biUnion h1 (by omega)⟩

/-! ### 4. Theorem 3, Remark 2, and Corollary 4: APMUBs & APRMUBs in Dimension `(q - e)(q + f)` -/

/-- Linear `q`-bound characterization `e + f ≤ (3 / 2) * √((q - e)(q + f)) ↔ 4 * e + f ≤ 3 * q`
for `0 < f`. -/
theorem add_le_three_halves_sqrt_iff_four_mul_add_le {q e f : ℕ} (hf : 0 < f) :
    ((e + f : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * Real.sqrt (((q - e) * (q + f) : ℕ) : ℝ) ↔
      4 * e + f ≤ 3 * q := by
  by_cases heq : e < q
  · have h1 := amubBeta_le_iff_add_le_sqrt Nat.one_pos two_pos heq (rfl : ((q - e) * (q + f)) = _)
    rw [show ((2 : ℝ) ^ 2 - ((1 : ℕ) : ℝ) ^ 2) / (((1 : ℕ) : ℝ) * 2) = 3 / 2 by norm_num] at h1
    have h2 := amubBeta_le_iff_linear_q (μ := 1) (q := q) (e := e) (f := f) (c := 2)
      (by norm_num) heq
    norm_num at h2; rw [← h1, h2]; constructor <;> intro h
    · exact_mod_cast (by linarith : (4 * e + f : ℝ) ≤ (3 * q : ℝ))
    · have hR : ((4 * e + f : ℕ) : ℝ) ≤ ((3 * q : ℕ) : ℝ) := by exact_mod_cast h
      push_cast at hR; linarith
  · rw [show q - e = 0 by omega, zero_mul, Nat.cast_zero, Real.sqrt_zero, mul_zero]
    exact ⟨fun h ↦ absurd h (not_le.mpr (Nat.cast_pos.mpr (by omega))), fun h ↦ by omega⟩
/-- Asymptotic expansion `√((q + f) / (q - e)) - 1 = O(1 / √((q - e)(q + f)))` as `q → ∞`. -/
theorem sqrt_add_div_sub_sub_one_isBigO (e f : ℕ) :
    (fun q : ℕ ↦ Real.sqrt (((q + f : ℕ) : ℝ) / ((q - e : ℕ) : ℝ)) - 1) =O[Filter.atTop]
      (fun q : ℕ ↦ 1 / Real.sqrt (((q - e) * (q + f) : ℕ) : ℝ)) := by
  simpa [amubBeta_def] using amubBeta_sub_isBigO_inv_sqrt_d 1 e f
private lemma theorem3_param_aux {q e f : ℕ} (hf : 0 < f)
    (hef_le : ((e + f : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * Real.sqrt (((q - e) * (q + f) : ℕ) : ℝ)) :
    4 * e + f ≤ 3 * q ∧ e < q ∧ 1 < Real.sqrt (((q + f : ℕ) : ℝ) / ((q - e : ℕ) : ℝ)) ∧
      (((q - e) * (q + f) : ℕ) : ℝ) /
        Real.sqrt (((q + f : ℕ) : ℝ) / ((q - e : ℕ) : ℝ)) ^ 2 = ((q - e : ℕ) : ℝ) ^ 2 ∧
      (f ≤ q - e → 1 < Fintype.card (Fin ((q - e) / f + 1))) ∧
      0 < Fintype.card (Fin ((q - e) * (q + f))) := by
  have hlin := (add_le_three_halves_sqrt_iff_four_mul_add_le hf).mp hef_le
  have heq : e < q := by omega
  have hqe : (0 : ℝ) < ((q - e : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hqf : (0 : ℝ) < ((q + f : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨hlin, heq, Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one
    ((one_lt_div hqe).mpr (by exact_mod_cast (by omega))), ?_, fun hfqe ↦ by
    rw [Fintype.card_fin]; have := (Nat.le_div_iff_mul_le hf).mpr (by omega : 1 * f ≤ q - e); omega,
    by rw [Fintype.card_fin]; exact Nat.mul_pos (by omega) (by omega)⟩
  rw [Real.sq_sqrt (div_nonneg hqf.le hqe.le), Nat.cast_mul]; field_simp [hqe.ne', hqf.ne']
/-- Existence of `(q - e) / f + 1` sparse complex APMUBs in dimension `d = (q - e) * (q + f)` for a
prime power `q` with `0 < f ≤ e` and `e + f ≤ (3 / 2) * √d`. -/
theorem exists_apmub_primePow_sub_mul_add {q e f : ℕ} (hq : IsPrimePow q) (hf : 0 < f) (hfe : f ≤ e)
    (hef_le : ((e + f : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * Real.sqrt (((q - e) * (q + f) : ℕ) : ℝ)) :
    let β := Real.sqrt (((q + f : ℕ) : ℝ) / ((q - e : ℕ) : ℝ))
    e < q ∧ 4 * e + f ≤ 3 * q ∧ 1 < β ∧ β ≤ 2 ∧
      ∃ M : Fin ((q - e) / f + 1) → Matrix (Fin ((q - e) * (q + f))) (Fin ((q - e) * (q + f))) ℂ,
        IsAPMUBFamily β M ∧ HasBasisSparsity (1 - 1 / ((q + f : ℕ) : ℝ)) M ∧
        crossInnerMagnitudes M ⊆ {0, 1 / ((q - e : ℕ) : ℝ)} ∧
        (f ≤ q - e → crossInnerMagnitudes M = {0, 1 / ((q - e : ℕ) : ℝ)}) ∧
        (∀ l, IsComplexWeighingMatrix ((q - e : ℕ) : ℝ) (M l)) ∧
        IsMUWMFamily (((q - e : ℕ) : ℝ) ^ 2) (apmubToMUWM M) := by
  intro β; obtain ⟨hlin, heq, hβ₁, hw, hcard, hd⟩ := theorem3_param_aux hf hef_le
  obtain ⟨M, hM, hsp, hsub, hexact, -, hW⟩ := exists_apmubFamily_of_rbd
    (isUniformRBD_reshapedArbibd hq hf hfe heq) (Fintype.card_fin _) rfl heq hef_le
  rw [amubBeta_def, Nat.cast_one, one_mul] at hM hexact
  have hmuwm := hM.isMUWMFamily_apmubToMUWM hd; rw [Fintype.card_fin, hw] at hmuwm
  exact ⟨heq, hlin, hβ₁, (isAPMUBFamily_iff.mp hM).2.1, M, hM, hsp, hsub,
    fun hfqe ↦ (hexact (hcard hfqe) (by omega)).2, hW, hmuwm⟩
/-- Existence of `(q - e) / f + 1` sparse real APRMUBs in dimension `d = (q - e) * (q + f)` for a
prime power `q` under `Matrix.ExistsHadamard (q - e)`. -/
theorem exists_aprmub_primePow_sub_mul_add {q e f : ℕ} (hq : IsPrimePow q) (hf : 0 < f)
    (hfe : f ≤ e)
    (hef_le : ((e + f : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * Real.sqrt (((q - e) * (q + f) : ℕ) : ℝ))
    (hHad : Matrix.ExistsHadamard (q - e)) :
    let β := Real.sqrt (((q + f : ℕ) : ℝ) / ((q - e : ℕ) : ℝ))
    e < q ∧ 4 * e + f ≤ 3 * q ∧ 1 < β ∧ β ≤ 2 ∧
      ∃ M : Fin ((q - e) / f + 1) → Matrix (Fin ((q - e) * (q + f))) (Fin ((q - e) * (q + f))) ℝ,
        IsAPRMUBFamily β M ∧ HasBasisSparsity (1 - 1 / ((q + f : ℕ) : ℝ)) M ∧
        realCrossInnerMagnitudes M ⊆ {0, 1 / ((q - e : ℕ) : ℝ)} ∧
        (f ≤ q - e → realCrossInnerMagnitudes M = {0, 1 / ((q - e : ℕ) : ℝ)}) ∧
        (∀ l, IsRealWeighingMatrix ((q - e : ℕ) : ℝ) (M l)) ∧
        IsMURWMFamily (((q - e : ℕ) : ℝ) ^ 2) (aprmubToMURWM M) := by
  intro β; obtain ⟨hlin, heq, hβ₁, hw, hcard, hd⟩ := theorem3_param_aux hf hef_le
  obtain ⟨M, hM, hsp, hsub, hexact, -, hW⟩ := exists_aprmubFamily_of_rbd
    (isUniformRBD_reshapedArbibd hq hf hfe heq) (Fintype.card_fin _) rfl heq hef_le hHad
  rw [amubBeta_def, Nat.cast_one, one_mul] at hM hexact
  have hmurwm := hM.isMURWMFamily_aprmubToMURWM hd; rw [Fintype.card_fin, hw] at hmurwm
  exact ⟨heq, hlin, hβ₁, (isAPRMUBFamily_iff.mp hM).2.1, M, hM, hsp, hsub,
    fun hfqe ↦ (hexact (hcard hfqe) (by omega)).2, hW, hmurwm⟩
/-- For fixed `e, f` with `0 < f`, the real quotient `(q - e) / f` grows as `Θ(√((q - e)(q + f)))`
as `q → ∞`. -/
theorem sub_div_isTheta_sqrt_dim {e f : ℕ} (hf : 0 < f) :
    (fun q : ℕ ↦ ((q - e : ℕ) : ℝ) / (f : ℝ)) =Θ[Filter.atTop]
      (fun q : ℕ ↦ Real.sqrt (((q - e) * (q + f) : ℕ) : ℝ)) := by
  have hf_pos : (0 : ℝ) < (f : ℝ) := Nat.cast_pos.mpr hf
  refine ⟨Asymptotics.IsBigO.of_bound 1 (Filter.eventually_atTop.mpr ⟨e + 1, fun q hq ↦ ?_⟩),
    Asymptotics.IsBigO.of_bound (2 * f)
      (Filter.eventually_atTop.mpr ⟨2 * e + f + 1, fun q hq ↦ ?_⟩)⟩
  · rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
    refine (div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hf : (1 : ℝ) ≤ (f : ℝ))).trans ?_
    rw [← Real.sqrt_sq (Nat.cast_nonneg (q - e))]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (by rw [sq]; exact Nat.mul_le_mul_left _ (by omega) :
      (q - e) ^ 2 ≤ (q - e) * (q + f)))
  · rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
      show 2 * (f : ℝ) * (((q - e : ℕ) : ℝ) / (f : ℝ)) = 2 * ((q - e : ℕ) : ℝ) by
        field_simp [hf_pos.ne'], ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * ((q - e : ℕ) : ℝ))]
    exact Real.sqrt_le_sqrt (by exact_mod_cast ((Nat.mul_le_mul_left (q - e)
      (by omega : q + f ≤ 4 * (q - e))).trans_eq (by ring) : (q - e) * (q + f) ≤ (2 * (q - e)) ^ 2))
/-- For fixed `e, f` with `0 < f`, the parallel-class count `(q - e) / f + 1` grows as
`Θ(√((q - e)(q + f)))` as `q → ∞`. -/
theorem reshapedClassCount_isTheta_sqrt_dim {e f : ℕ} (hf : 0 < f) :
    (fun q : ℕ ↦ (((q - e) / f + 1 : ℕ) : ℝ)) =Θ[Filter.atTop]
      (fun q : ℕ ↦ Real.sqrt (((q - e) * (q + f) : ℕ) : ℝ)) := by
  have hf_pos : (0 : ℝ) < (f : ℝ) := Nat.cast_pos.mpr hf
  refine Asymptotics.IsTheta.trans ⟨Asymptotics.IsBigO.of_bound 2
    (Filter.eventually_atTop.mpr ⟨e + f, fun q hq ↦ ?_⟩),
    Asymptotics.IsBigO.of_bound 1 (Filter.eventually_atTop.mpr ⟨e, fun q _ ↦ ?_⟩)⟩
    (sub_div_isTheta_sqrt_dim hf)
  · rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), Nat.cast_add,
      Nat.cast_one]
    have hdiv : (((q - e) / f : ℕ) : ℝ) ≤ ((q - e : ℕ) : ℝ) / (f : ℝ) :=
      (le_div_iff₀ hf_pos).mpr (by exact_mod_cast Nat.div_mul_le_self (q - e) f)
    have h1 : (1 : ℝ) ≤ ((q - e : ℕ) : ℝ) / (f : ℝ) :=
      (one_le_div hf_pos).mpr (by exact_mod_cast (by omega : f ≤ q - e))
    linarith
  · rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
    exact (div_le_iff₀ hf_pos).mpr (by exact_mod_cast (by
      have := Nat.div_add_mod (q - e) f; have := Nat.mod_lt (q - e) hf
      have : ((q - e) / f + 1) * f = f * ((q - e) / f) + f := by ring
      omega : q - e ≤ ((q - e) / f + 1) * f))
private lemma primePow_sq_sub_one_identities {q : ℕ} (hq : IsPrimePow q) :
    (q - 1) * (q + 1) = q ^ 2 - 1 ∧ (q - 1) / 1 + 1 = q ∧
      ((1 + 1 : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * Real.sqrt (((q - 1) * (q + 1) : ℕ) : ℝ) := by
  have hq2 := hq.two_le; refine ⟨by zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]; ring,
    by omega, by rw [add_le_three_halves_sqrt_iff_four_mul_add_le Nat.one_pos]; omega⟩
/-- For any prime power `q`, there exist `q` sparse complex APMUBs in dimension
`q ^ 2 - 1 = (q - 1) * (q + 1)` with `β = √((q + 1) / (q - 1))` and sparsity `1 - 1 / (q + 1)`. -/
theorem exists_apmub_primePow_sq_sub_one {q : ℕ} (hq : IsPrimePow q) :
    let β := Real.sqrt (((q + 1 : ℕ) : ℝ) / ((q - 1 : ℕ) : ℝ))
    1 < β ∧ β ≤ 2 ∧ ∃ M : Fin q → Matrix (Fin (q ^ 2 - 1)) (Fin (q ^ 2 - 1)) ℂ,
      IsAPMUBFamily β M ∧ crossInnerMagnitudes M = {0, 1 / ((q - 1 : ℕ) : ℝ)} ∧
      HasBasisSparsity (1 - 1 / ((q + 1 : ℕ) : ℝ)) M ∧
      (∀ l : Fin q, IsComplexWeighingMatrix ((q - 1 : ℕ) : ℝ) (M l)) ∧
      ∃ W : Fin (q - 1) → Matrix (Fin (q ^ 2 - 1)) (Fin (q ^ 2 - 1)) ℂ,
        IsMUWMFamily (((q - 1 : ℕ) : ℝ) ^ 2) W := by
  intro β; have hq2 := hq.two_le; obtain ⟨hprod, hr, hef⟩ := primePow_sq_sub_one_identities hq
  obtain ⟨-, -, hβ₁, hβ₂, M₀, hM₀, hsp₀, -, hex₀, hW₀, hmuwm₀⟩ :=
    exists_apmub_primePow_sub_mul_add hq Nat.one_pos le_rfl hef
  have hex₁ := hex₀ (by omega); obtain ⟨W₀, hW₁⟩ : ∃ W, IsMUWMFamily _ W := ⟨_, hmuwm₀⟩
  clear hex₀ hmuwm₀; revert M₀ hM₀ hsp₀ hW₀ hex₁ W₀ hW₁; rw [hr, hprod, Nat.div_one]
  intro M₀ hM₀ hsp₀ hW₀ hex₁ W₀ hW₁; exact ⟨hβ₁, hβ₂, M₀, hM₀, hex₁, hsp₀, hW₀, W₀, hW₁⟩
/-- For any prime power `q` satisfying `Matrix.ExistsHadamard (q - 1)`, there exist `q` sparse real
APRMUBs in dimension `q ^ 2 - 1 = (q - 1) * (q + 1)`. -/
theorem exists_aprmub_primePow_sq_sub_one {q : ℕ} (hq : IsPrimePow q)
    (hHad : Matrix.ExistsHadamard (q - 1)) :
    let β := Real.sqrt (((q + 1 : ℕ) : ℝ) / ((q - 1 : ℕ) : ℝ))
    1 < β ∧ β ≤ 2 ∧ ∃ M : Fin q → Matrix (Fin (q ^ 2 - 1)) (Fin (q ^ 2 - 1)) ℝ,
      IsAPRMUBFamily β M ∧ realCrossInnerMagnitudes M = {0, 1 / ((q - 1 : ℕ) : ℝ)} ∧
      HasBasisSparsity (1 - 1 / ((q + 1 : ℕ) : ℝ)) M ∧
      (∀ l : Fin q, IsRealWeighingMatrix ((q - 1 : ℕ) : ℝ) (M l)) ∧
      ∃ W : Fin (q - 1) → Matrix (Fin (q ^ 2 - 1)) (Fin (q ^ 2 - 1)) ℝ,
        IsMURWMFamily (((q - 1 : ℕ) : ℝ) ^ 2) W := by
  intro β; have hq2 := hq.two_le; obtain ⟨hprod, hr, hef⟩ := primePow_sq_sub_one_identities hq
  obtain ⟨-, -, hβ₁, hβ₂, M₀, hM₀, hsp₀, -, hex₀, hW₀, hmurwm₀⟩ :=
    exists_aprmub_primePow_sub_mul_add hq Nat.one_pos le_rfl hef hHad
  have hex₁ := hex₀ (by omega); obtain ⟨W₀, hW₁⟩ : ∃ W, IsMURWMFamily _ W := ⟨_, hmurwm₀⟩
  clear hex₀ hmurwm₀; revert M₀ hM₀ hsp₀ hW₀ hex₁ W₀ hW₁; rw [hr, hprod, Nat.div_one]
  intro M₀ hM₀ hsp₀ hW₀ hex₁ W₀ hW₁; exact ⟨hβ₁, hβ₂, M₀, hM₀, hex₁, hsp₀, hW₀, W₀, hW₁⟩
/-- Unconditional Sylvester-Hadamard APRMUBs in dimension `q ^ 2 - 1` when `q - 1 = 2 ^ j`. -/
theorem exists_aprmub_fermat_primePow_sq_sub_one {q j : ℕ} (hq : IsPrimePow q)
    (hj : q - 1 = 2 ^ j) :
    ∃ M : Fin q → Matrix (Fin (q ^ 2 - 1)) (Fin (q ^ 2 - 1)) ℝ,
      IsAPRMUBFamily (Real.sqrt (((q + 1 : ℕ) : ℝ) / ((q - 1 : ℕ) : ℝ))) M ∧
      realCrossInnerMagnitudes M = {0, 1 / ((q - 1 : ℕ) : ℝ)} ∧
      HasBasisSparsity (1 - 1 / ((q + 1 : ℕ) : ℝ)) M := by
  obtain ⟨-, -, M, hM, hex, hsp, -, -⟩ :=
    exists_aprmub_primePow_sq_sub_one hq (hj ▸ Matrix.existsHadamard_two_pow j)
  exact ⟨M, hM, hex, hsp⟩
/-- Concrete unconditional specialization in dimension `d = 24 = (5 - 1) * (5 + 1)`. -/
theorem exists_five_aprmub_dim_twentyFour :
    ∃ M : Fin 5 → Matrix (Fin 24) (Fin 24) ℝ, IsAPRMUBFamily (Real.sqrt (3 / 2)) M ∧
      realCrossInnerMagnitudes M = {0, 1 / 4} ∧ HasBasisSparsity (5 / 6) M := by
  obtain ⟨M, hM, hex, hsp⟩ := exists_aprmub_fermat_primePow_sq_sub_one
    (Nat.Prime.isPrimePow (by decide : Nat.Prime 5)) (j := 2) rfl
  rw [show ((5 + 1 : ℕ) : ℝ) / ((5 - 1 : ℕ) : ℝ) = 3 / 2 by norm_num] at hM
  rw [show (1 : ℝ) / ((5 - 1 : ℕ) : ℝ) = 1 / 4 by norm_num] at hex
  rw [show (1 : ℝ) - 1 / ((5 + 1 : ℕ) : ℝ) = 5 / 6 by norm_num] at hsp; exact ⟨M, hM, hex, hsp⟩

/-- Unconditional Paley Type II APRMUBs in dimension `q ^ 2 - 1`: when `q` and `(q - 3) / 2` are
prime powers congruent to `1` modulo `4`, `q` sparse APRMUBs exist in `ℝ^(q ^ 2 - 1)`. -/
theorem exists_aprmub_primePow_sq_sub_one_of_paley {q : ℕ} (hq : IsPrimePow q) (hq_mod : q % 4 = 1)
    (hm : IsPrimePow ((q - 3) / 2)) (hm_mod : ((q - 3) / 2) % 4 = 1) :
    let β := Real.sqrt (((q + 1 : ℕ) : ℝ) / ((q - 1 : ℕ) : ℝ))
    1 < β ∧ β ≤ 2 ∧ ∃ M : Fin q → Matrix (Fin (q ^ 2 - 1)) (Fin (q ^ 2 - 1)) ℝ,
      IsAPRMUBFamily β M ∧ realCrossInnerMagnitudes M = {0, 1 / ((q - 1 : ℕ) : ℝ)} ∧
      HasBasisSparsity (1 - 1 / ((q + 1 : ℕ) : ℝ)) M := by
  obtain ⟨hβ₁, hβ₂, M, hM, hex, hsp, -, -⟩ := exists_aprmub_primePow_sq_sub_one hq
    (existsHadamard_sub_one_of_paley_primePow hq hq_mod hm hm_mod)
  exact ⟨hβ₁, hβ₂, M, hM, hex, hsp⟩

private lemma sq_sub_one_paley_spec {q d : ℕ} (hq : IsPrimePow q) (hq_mod : q % 4 = 1)
    (hm : IsPrimePow ((q - 3) / 2)) (hm_mod : ((q - 3) / 2) % 4 = 1) (hd : q ^ 2 - 1 = d)
    {β δ ε : ℝ} (hβ : Real.sqrt (((q + 1 : ℕ) : ℝ) / ((q - 1 : ℕ) : ℝ)) = β)
    (hδ : 1 / ((q - 1 : ℕ) : ℝ) = δ) (hε : 1 - 1 / ((q + 1 : ℕ) : ℝ) = ε) :
    ∃ M : Fin q → Matrix (Fin d) (Fin d) ℝ,
      IsAPRMUBFamily β M ∧ realCrossInnerMagnitudes M = {0, δ} ∧ HasBasisSparsity ε M := by
  obtain ⟨-, -, M, hM, hex, hsp⟩ := exists_aprmub_primePow_sq_sub_one_of_paley hq hq_mod hm hm_mod
  revert M hM hex hsp; rw [hd]; intro M hM hex hsp
  exact ⟨M, hβ ▸ hM, hδ ▸ hex, hε ▸ hsp⟩

/-- Concrete unconditional APRMUB specializations in dimension `q ^ 2 - 1` via Paley Type II
Hadamard matrices at `q = 13, 29, 125` (`d = 168, 840, 15624`). -/
theorem exists_aprmub_sq_sub_one_paley_examples :
    (∃ M : Fin 13 → Matrix (Fin 168) (Fin 168) ℝ, IsAPRMUBFamily (Real.sqrt (7 / 6)) M ∧
      realCrossInnerMagnitudes M = {0, 1 / 12} ∧ HasBasisSparsity (13 / 14) M) ∧
    (∃ M : Fin 29 → Matrix (Fin 840) (Fin 840) ℝ, IsAPRMUBFamily (Real.sqrt (15 / 14)) M ∧
      realCrossInnerMagnitudes M = {0, 1 / 28} ∧ HasBasisSparsity (29 / 30) M) ∧
    ∃ M : Fin 125 → Matrix (Fin 15624) (Fin 15624) ℝ, IsAPRMUBFamily (Real.sqrt (63 / 62)) M ∧
      realCrossInnerMagnitudes M = {0, 1 / 124} ∧ HasBasisSparsity (125 / 126) M := by
  have h125 : IsPrimePow 125 :=
    (show (125 : ℕ) = 5 ^ 3 by norm_num) ▸ (by decide : Nat.Prime 5).isPrimePow.pow (by decide)
  exact ⟨sq_sub_one_paley_spec (by decide : Nat.Prime 13).isPrimePow rfl
      (by decide : Nat.Prime 5).isPrimePow rfl rfl (by norm_num) (by norm_num) (by norm_num),
    sq_sub_one_paley_spec (by decide : Nat.Prime 29).isPrimePow rfl
      (by decide : Nat.Prime 13).isPrimePow rfl rfl (by norm_num) (by norm_num) (by norm_num),
    sq_sub_one_paley_spec h125 rfl (by decide : Nat.Prime 61).isPrimePow rfl rfl
      (by norm_num) (by norm_num) (by norm_num)⟩

/-! ### 5. Worked `6`-Class Example in Dimension `32 = (7 - 3)(7 + 1)` -/

/-- Explicit `6`-class uniform RBD `P_2, P_3, P_4, P_5, P_6, P_7` (`0`-indexed on `Fin 32`) at
parameters `q = 7, e = 3, f = 1`, achieving `r = 6 > ⌊(7 - 3) / 1⌋ + 1 = 5` classes. -/
def reshapedExample32RBD : Fin 6 → Finset (Finset (Fin 32))
  | 0 => {{28, 29, 30, 31}, {0, 8, 16, 24}, {1, 9, 17, 25}, {2, 10, 18, 26},
          {3, 11, 19, 27}, {4, 12, 20, 21}, {5, 13, 14, 22}, {6, 7, 15, 23}}
  | 1 => {{21, 22, 26, 27}, {0, 9, 18, 29}, {1, 10, 19, 30}, {2, 11, 20, 31},
          {3, 12, 14, 23}, {4, 13, 15, 24}, {5, 7, 16, 25}, {6, 8, 17, 28}}
  | 2 => {{15, 16, 17, 18}, {0, 10, 20, 23}, {1, 11, 14, 24}, {2, 12, 25, 28},
          {3, 13, 26, 29}, {4, 7, 27, 30}, {5, 8, 21, 31}, {6, 9, 19, 22}}
  | 3 => {{9, 10, 11, 12}, {0, 15, 26, 30}, {1, 16, 27, 31}, {2, 13, 17, 21},
          {3, 7, 18, 22}, {4, 8, 19, 23}, {5, 20, 24, 28}, {6, 14, 25, 29}}
  | 4 => {{1, 2, 3, 4}, {0, 12, 17, 22}, {13, 18, 23, 28}, {7, 19, 24, 29},
          {8, 20, 25, 30}, {9, 14, 26, 31}, {5, 10, 15, 27}, {6, 11, 16, 21}}
  | 5 => {{4, 11, 18, 25}, {0, 13, 19, 31}, {1, 7, 20, 26}, {2, 8, 14, 27},
          {3, 9, 15, 21}, {10, 16, 22, 28}, {5, 17, 23, 29}, {6, 12, 24, 30}}

private def reshapedExample32Table : Fin 6 → List (Fin 8)
  | 0 => [1, 2, 3, 4, 5, 6, 7, 7, 1, 2, 3, 4, 5, 6, 6, 7,
          1, 2, 3, 4, 5, 5, 6, 7, 1, 2, 3, 4, 0, 0, 0, 0]
  | 1 => [1, 2, 3, 4, 5, 6, 7, 6, 7, 1, 2, 3, 4, 5, 4, 5,
          6, 7, 1, 2, 3, 0, 0, 4, 5, 6, 0, 0, 7, 1, 2, 3]
  | 2 => [1, 2, 3, 4, 5, 6, 7, 5, 6, 7, 1, 2, 3, 4, 2, 0,
          0, 0, 0, 7, 1, 6, 7, 1, 2, 3, 4, 5, 3, 4, 5, 6]
  | 3 => [1, 2, 3, 4, 5, 6, 7, 4, 5, 0, 0, 0, 0, 3, 7, 1,
          2, 3, 4, 5, 6, 3, 4, 5, 6, 7, 1, 2, 6, 7, 1, 2]
  | 4 => [1, 0, 0, 0, 0, 6, 7, 3, 4, 5, 6, 7, 1, 2, 5, 6,
          7, 1, 2, 3, 4, 7, 1, 2, 3, 4, 5, 6, 2, 3, 4, 5]
  | 5 => [1, 2, 3, 4, 0, 6, 7, 2, 3, 4, 5, 0, 7, 1, 3, 4,
          5, 6, 0, 1, 2, 4, 5, 6, 7, 0, 2, 3, 5, 6, 7, 1]

private def reshapedExample32Idx (l : Fin 6) (x : Fin 32) : Fin 8 :=
  (reshapedExample32Table l).getD x.1 0

private lemma reshapedExample32RBD_eq_image (l : Fin 6) :
    reshapedExample32RBD l = univ.image fun j : Fin 8 ↦
      univ.filter fun x : Fin 32 ↦ reshapedExample32Idx l x = j := by
  fin_cases l <;> decide

/-- `reshapedExample32RBD` is a `6`-class uniform RBD on `Fin 32` with block size `4`, `8` blocks
per class, and `μ = 1`, strictly exceeding the general `(7 - 3) / 1 + 1 = 5` lower bound. -/
theorem isUniformRBD_reshapedExample32RBD :
    IsUniformRBD 4 8 1 reshapedExample32RBD ∧ (7 - 3) / 1 + 1 < 6 := by
  have hcard : ∀ l : Fin 6, ∀ j : Fin 8,
      #(univ.filter fun x : Fin 32 ↦ reshapedExample32Idx l x = j) = 4 := by decide
  have hinj_pair : ∀ l m : Fin 6, l ≠ m →
      Function.Injective fun x : Fin 32 ↦ (reshapedExample32Idx l x, reshapedExample32Idx m x) := by
    decide
  let fib (l : Fin 6) (j : Fin 8) : Finset (Fin 32) :=
    univ.filter fun x ↦ reshapedExample32Idx l x = j
  have hfib_inj (l : Fin 6) : Function.Injective (fib l) := fun j₁ j₂ hEq ↦ by
    obtain ⟨x, hx⟩ := card_pos.mp (by rw [hcard l j₁]; decide)
    have hx₂ : x ∈ fib l j₂ := hEq ▸ hx
    exact (mem_filter.mp hx).2.symm.trans (mem_filter.mp hx₂).2
  refine ⟨isUniformRBD_iff.mpr ⟨isGeneralRBD_iff.mpr ⟨fun l ↦ ?_, fun l m hlm b₁ hb₁ b₂ hb₂ ↦ ?_⟩,
    fun l ↦ ?_, fun l b hb ↦ ?_⟩, by omega⟩
  · rw [reshapedExample32RBD_eq_image l]
    refine isParallelClass_iff_forall.mpr ⟨fun b hb ↦ ?_, fun b₁ hb₁ b₂ hb₂ hne ↦ ?_, fun x ↦ ?_⟩
    · rcases mem_image.mp hb with ⟨j, -, rfl⟩; exact card_pos.mp (by rw [hcard l j]; decide)
    · rcases mem_image.mp hb₁ with ⟨j₁, -, rfl⟩; rcases mem_image.mp hb₂ with ⟨j₂, -, rfl⟩
      exact disjoint_left.mpr fun x hx₁ hx₂ ↦
        hne (congrArg (fib l) ((mem_filter.mp hx₁).2.symm.trans (mem_filter.mp hx₂).2))
    · exact ⟨fib l (reshapedExample32Idx l x), mem_image_of_mem _ (mem_univ _), by simp [fib]⟩
  · rw [reshapedExample32RBD_eq_image l] at hb₁; rw [reshapedExample32RBD_eq_image m] at hb₂
    rcases mem_image.mp hb₁ with ⟨j₁, -, rfl⟩; rcases mem_image.mp hb₂ with ⟨j₂, -, rfl⟩
    refine card_le_one.mpr fun x hx y hy ↦ hinj_pair l m hlm (Prod.ext ?_ ?_)
    · exact ((mem_filter.mp (mem_inter.mp hx).1).2).trans
        ((mem_filter.mp (mem_inter.mp hy).1).2).symm
    · exact ((mem_filter.mp (mem_inter.mp hx).2).2).trans
        ((mem_filter.mp (mem_inter.mp hy).2).2).symm
  · rw [reshapedExample32RBD_eq_image l, card_image_of_injective _ (hfib_inj l), card_univ,
      Fintype.card_fin]
  · rw [reshapedExample32RBD_eq_image l] at hb; rcases mem_image.mp hb with ⟨j, -, rfl⟩
    exact hcard l j

/-- The `6`-class `d = 32` example yields `6` sparse APRMUBs in `ℝ^32` with `β = √2`, sparsity
`7 / 8`, and cross-basis inner-product magnitudes `{0, 1 / 4}`. -/
theorem exists_six_aprmub_dim_thirtyTwo :
    ∃ M : Fin 6 → Matrix (Fin 32) (Fin 32) ℝ, IsAPRMUBFamily (Real.sqrt 2) M ∧
      realCrossInnerMagnitudes M = {0, 1 / 4} ∧ HasBasisSparsity (7 / 8) M := by
  have hef : ((3 + 1 : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * Real.sqrt (32 : ℕ) := by
    rw [show ((32 : ℕ) : ℝ) = ((7 - 3) * (7 + 1) : ℕ) by norm_num,
      add_le_three_halves_sqrt_iff_four_mul_add_le Nat.one_pos]; omega
  obtain ⟨M, hM, hsp, -, hex, -, -⟩ := exists_aprmubFamily_of_rbd (q := 7) (e := 3) (f := 1)
    isUniformRBD_reshapedExample32RBD.1 (Fintype.card_fin 32) (by decide) (by omega) hef
    Matrix.existsHadamard_four
  have hβ : amubBeta 1 7 3 1 = Real.sqrt 2 := by rw [amubBeta_def]; norm_num
  have hex₁ := (hex (by decide) (by omega)).2
  rw [hβ] at hM; rw [show (1 : ℝ) - 1 / ((7 + 1 : ℕ) : ℝ) = 7 / 8 by norm_num] at hsp
  rw [show (1 : ℝ) / ((7 - 3 : ℕ) : ℝ) = 1 / 4 by norm_num] at hex₁
  exact ⟨M, hM, hex₁, hsp⟩

end Papers.arxiv_2402_03964
