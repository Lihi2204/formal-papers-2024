module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Lazar, Svante Linusson,
   "Set-Valued Catalan Combinatorics", arXiv:2410.04860, https://arxiv.org/abs/2410.04860, DOI:
   https://doi.org/10.1137/24m1700533. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04860.Defs

import Mathlib.Data.Fin.Tuple.Sort

/-!
# Bijection Between Set-Valued Linear Extensions and Compatible Triples

This module proves the canonical bijection (`SetValuedLinearExtension.tripleEquiv` and its
natural-labeling variant `tripleEquivOfNaturalLabeling`) between set-valued linear extensions
$\mathcal{L}^{+k}(P)$ of a finite poset $P$ of size $n$ and compatible triples
$(T, \overline{t}, \overline{p})$ (`SetValuedLinTriple P n k`), together with explicit structural
characterizations of `extraEntries`, `minEntry`, and `cellOf` under the bijection.

## Main declarations

- `Papers.arxiv_2410_04860.SetValuedLinearExtension.tripleEquiv`,
  `Papers.arxiv_2410_04860.SetValuedLinearExtension.tripleEquivOfNaturalLabeling`,
  `Papers.arxiv_2410_04860.SetValuedLinearExtension.tripleEquivOfNaturalLabeling_eq_tripleEquiv`.
- `Papers.arxiv_2410_04860.SetValuedLinearExtension.extraEntries_tripleEquiv_symm`,
  `Papers.arxiv_2410_04860.SetValuedLinearExtension.orderEmbOfFin_extraEntries_tripleEquiv_symm`,
  `Papers.arxiv_2410_04860.SetValuedLinearExtension.minEntry_tripleEquiv_symm`,
  `Papers.arxiv_2410_04860.SetValuedLinearExtension.cellOf_extra_tripleEquiv_symm`,
  `Papers.arxiv_2410_04860.SetValuedLinearExtension.linExt_symm_lt_thresholds_tripleEquiv_iff`.

## Source correspondence

Anchored to `Paper__Clean_for_ArXiv_.tex` (`arXiv:2410.04860`, lines 783–801).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_04860

open Order

private lemma max'_lt_min'_of_forall {α : Type*} [LinearOrder α] {s t : Finset α}
    (hs : s.Nonempty) (ht : t.Nonempty) (h : ∀ x ∈ s, ∀ y ∈ t, x < y) :
    s.max' hs < t.min' ht :=
  (Finset.max'_lt_iff s hs).mpr fun x hx ↦ (Finset.lt_min'_iff t ht).mpr (h x hx)

namespace SetValuedLinearExtension

section TripleBijection

/-- In `Fin m`, strictly fewer than `b.val` elements lie below `b`. -/
lemma card_univ_filter_lt_fin {m : ℕ} (b : Fin m) :
    (Finset.univ.filter (· < b)).card = b.val := by
  have hr : (Finset.univ.filter (· < b)).image Fin.val = Finset.range b.val := by
    ext a
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range,
      Fin.lt_def]
    exact ⟨by rintro ⟨s, hs, rfl⟩; exact hs, fun ha ↦ ⟨⟨a, ha.trans b.isLt⟩, ha, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, hr, Finset.card_range]

private lemma card_univ_filter_le_fin {m : ℕ} (b : Fin m) :
    (Finset.univ.filter (· ≤ b)).card = b.val + 1 := by
  have hr : (Finset.univ.filter (· ≤ b)).image Fin.val = Finset.range (b.val + 1) := by
    ext a
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range,
      Fin.le_def]
    refine ⟨by rintro ⟨s, hs, rfl⟩; omega, fun ha ↦ ?_⟩
    have hab : a ≤ b.val := Nat.le_of_lt_succ ha
    exact ⟨⟨a, lt_of_le_of_lt hab b.isLt⟩, hab, rfl⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, hr, Finset.card_range]

/-- Exactly `r.val` elements of `M` lie strictly below `M.orderEmbOfFin hM r`. -/
lemma card_filter_lt_orderEmbOfFin {m n : ℕ} (M : Finset (Fin m)) (hM : M.card = n)
    (r : Fin n) :
    (M.filter (· < M.orderEmbOfFin hM r)).card = r.val := by
  let emb := M.orderEmbOfFin hM
  have hset : M.filter (· < emb r) = (Finset.univ.filter (· < r)).map emb.toEmbedding := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
      RelEmbedding.coe_toEmbedding]
    refine ⟨fun ⟨hyM, hylt⟩ ↦ ?_, ?_⟩
    · let s : Fin n := (M.orderIsoOfFin hM).symm ⟨y, hyM⟩
      have hys : emb s = y :=
        congrArg Subtype.val ((M.orderIsoOfFin hM).apply_symm_apply ⟨y, hyM⟩)
      exact ⟨s, emb.lt_iff_lt.mp (hys.symm ▸ hylt), hys⟩
    · rintro ⟨s, hsr, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem M hM s, emb.strictMono hsr⟩
  rw [hset, Finset.card_map, card_univ_filter_lt_fin]

/-- `M.orderEmbOfFin hM r < b` holds if and only if `r.val` is strictly less than the number of
elements of `M` strictly below `b`. -/
lemma orderEmbOfFin_lt_iff_lt_card_filter {m n : ℕ} (M : Finset (Fin m)) (hM : M.card = n)
    (r : Fin n) (b : Fin m) :
    M.orderEmbOfFin hM r < b ↔ r.val < (M.filter (· < b)).card := by
  let emb := M.orderEmbOfFin hM
  have hmap : M.filter (· < b) = (Finset.univ.filter fun s : Fin n ↦ emb s < b).map
      emb.toEmbedding := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
      RelEmbedding.coe_toEmbedding]
    refine ⟨fun ⟨hyM, hylt⟩ ↦ ?_, ?_⟩
    · let s : Fin n := (M.orderIsoOfFin hM).symm ⟨y, hyM⟩
      have hys : emb s = y :=
        congrArg Subtype.val ((M.orderIsoOfFin hM).apply_symm_apply ⟨y, hyM⟩)
      exact ⟨s, hys.symm ▸ hylt, hys⟩
    · rintro ⟨s, hsb, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem M hM s, hsb⟩
  rw [hmap, Finset.card_map]
  refine ⟨fun hrb ↦ ?_, fun hlt ↦ ?_⟩
  · have hsub : Finset.univ.filter (· ≤ r) ⊆ Finset.univ.filter fun s : Fin n ↦ emb s < b :=
      fun s hs ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ s,
        (emb.monotone (Finset.mem_filter.mp hs).2).trans_lt hrb⟩
    have hle := (card_univ_filter_le_fin r) ▸ Finset.card_le_card hsub
    omega
  · by_contra hge
    have hbr : b ≤ emb r := le_of_not_gt hge
    have hsub : (Finset.univ.filter fun s : Fin n ↦ emb s < b) ⊆ Finset.univ.filter (· < r) :=
      fun s hs ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ s,
        emb.lt_iff_lt.mp ((Finset.mem_filter.mp hs).2.trans_le hbr)⟩
    have hle := (Finset.card_le_card hsub).trans_eq (card_univ_filter_lt_fin r)
    omega

private def tripleMinEmb {P : Type*} [PartialOrder P] [Fintype P] {n k : ℕ}
    (hcard : Fintype.card P = n) (X : SetValuedLinTriple P n k) :
    Fin n ↪o Fin (Fintype.card P + k) :=
  OrderEmbedding.ofStrictMono
    (fun r ↦ ⟨r.val + (Finset.univ.filter fun i : Fin k ↦ X.thresholds i ≤ r.val).card, by
      have h1 : r.val < n := r.isLt
      have h2 : (Finset.univ.filter fun i : Fin k ↦ X.thresholds i ≤ r.val).card ≤ k :=
        (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
      omega⟩)
    (fun r₁ r₂ hlt ↦ by
      simp only [Fin.lt_def] at hlt ⊢
      have hsub : (Finset.univ.filter fun i : Fin k ↦ X.thresholds i ≤ r₁.val) ⊆
          Finset.univ.filter fun i : Fin k ↦ X.thresholds i ≤ r₂.val :=
        fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i,
          (Finset.mem_filter.mp hi).2.trans hlt.le⟩
      have hle := Finset.card_le_card hsub
      omega)

@[simp]
private lemma tripleMinEmb_val {P : Type*} [PartialOrder P] [Fintype P] {n k : ℕ}
    (hcard : Fintype.card P = n) (X : SetValuedLinTriple P n k) (r : Fin n) :
    (tripleMinEmb hcard X r).val =
      r.val + (Finset.univ.filter fun i : Fin k ↦ X.thresholds i ≤ r.val).card :=
  rfl

private def tripleExtraEmb {P : Type*} [PartialOrder P] [Fintype P] {n k : ℕ}
    (hcard : Fintype.card P = n) (X : SetValuedLinTriple P n k) :
    Fin k ↪o Fin (Fintype.card P + k) :=
  OrderEmbedding.ofStrictMono
    (fun i ↦ ⟨X.thresholds i + i.val, by
      have h1 := X.thresholds_le i
      have h2 := i.isLt
      omega⟩)
    (fun i₁ i₂ hlt ↦ by
      simp only [Fin.lt_def] at hlt ⊢
      have hm := X.thresholds_mono hlt.le
      omega)

@[simp]
private lemma tripleExtraEmb_val {P : Type*} [PartialOrder P] [Fintype P] {n k : ℕ}
    (hcard : Fintype.card P = n) (X : SetValuedLinTriple P n k) (i : Fin k) :
    (tripleExtraEmb hcard X i).val = X.thresholds i + i.val :=
  rfl

private lemma tripleMinEmb_lt_tripleExtraEmb_of_lt {P : Type*} [PartialOrder P] [Fintype P]
    {n k : ℕ} (hcard : Fintype.card P = n) (X : SetValuedLinTriple P n k)
    {r : Fin n} {i : Fin k} (hlt : r.val < X.thresholds i) :
    tripleMinEmb hcard X r < tripleExtraEmb hcard X i := by
  have hsub : (Finset.univ.filter fun j : Fin k ↦ X.thresholds j ≤ r.val) ⊆
      Finset.univ.filter (· < i) := by
    intro j hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
    by_contra hge
    have htj := (Finset.mem_filter.mp hj).2
    exact absurd (X.thresholds_mono (le_of_not_gt hge)) (by omega)
  have hcard_lt := (Finset.card_le_card hsub).trans_eq (card_univ_filter_lt_fin i)
  rw [Fin.lt_def, tripleMinEmb_val, tripleExtraEmb_val]
  omega

private lemma tripleExtraEmb_lt_tripleMinEmb_of_le {P : Type*} [PartialOrder P] [Fintype P]
    {n k : ℕ} (hcard : Fintype.card P = n) (X : SetValuedLinTriple P n k)
    {r : Fin n} {i : Fin k} (hle : X.thresholds i ≤ r.val) :
    tripleExtraEmb hcard X i < tripleMinEmb hcard X r := by
  have hsub : Finset.univ.filter (· ≤ i) ⊆
      Finset.univ.filter fun j : Fin k ↦ X.thresholds j ≤ r.val :=
    fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j,
      (X.thresholds_mono (Finset.mem_filter.mp hj).2).trans hle⟩
  have hcard_ge := (card_univ_filter_le_fin i) ▸ Finset.card_le_card hsub
  rw [Fin.lt_def, tripleMinEmb_val, tripleExtraEmb_val]
  omega

private lemma tripleMinEmb_lt_tripleExtraEmb_iff {P : Type*} [PartialOrder P] [Fintype P]
    {n k : ℕ} (hcard : Fintype.card P = n) (X : SetValuedLinTriple P n k)
    (r : Fin n) (i : Fin k) :
    tripleMinEmb hcard X r < tripleExtraEmb hcard X i ↔ r.val < X.thresholds i := by
  refine ⟨fun h ↦ ?_, tripleMinEmb_lt_tripleExtraEmb_of_lt hcard X⟩
  by_contra hge
  exact not_lt_of_gt (tripleExtraEmb_lt_tripleMinEmb_of_le hcard X (le_of_not_gt hge)) h

private lemma disjoint_tripleMinEmb_tripleExtraEmb {P : Type*} [PartialOrder P] [Fintype P]
    {n k : ℕ} (hcard : Fintype.card P = n) (X : SetValuedLinTriple P n k) :
    Disjoint (Finset.univ.map (tripleMinEmb hcard X).toEmbedding)
      (Finset.univ.map (tripleExtraEmb hcard X).toEmbedding) := by
  refine Finset.disjoint_left.mpr ?_
  rintro x hx₁ hx₂
  rcases Finset.mem_map.mp hx₁ with ⟨r, -, rfl⟩
  rcases Finset.mem_map.mp hx₂ with ⟨i, -, heq⟩
  change tripleExtraEmb hcard X i = tripleMinEmb hcard X r at heq
  by_cases hlt : r.val < X.thresholds i
  · exact (tripleMinEmb_lt_tripleExtraEmb_of_lt hcard X hlt).ne heq.symm
  · exact (tripleExtraEmb_lt_tripleMinEmb_of_le hcard X (le_of_not_gt hlt)).ne heq

private lemma union_tripleMinEmb_tripleExtraEmb {P : Type*} [PartialOrder P] [Fintype P]
    {n k : ℕ} (hcard : Fintype.card P = n) (X : SetValuedLinTriple P n k) :
    Finset.univ.map (tripleMinEmb hcard X).toEmbedding ∪
        Finset.univ.map (tripleExtraEmb hcard X).toEmbedding =
      Finset.univ := by
  refine Finset.eq_univ_of_card _ ?_
  rw [Finset.card_union_of_disjoint (disjoint_tripleMinEmb_tripleExtraEmb hcard X),
    Finset.card_map, Finset.card_map, Finset.card_univ, Finset.card_univ, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_fin, hcard]

private noncomputable def ofTriple {P : Type*} [PartialOrder P] [Fintype P] {n k : ℕ}
    (hcard : Fintype.card P = n) (X : SetValuedLinTriple P n k) :
    SetValuedLinearExtension P k := by
  classical
  let M := Finset.univ.map (tripleMinEmb hcard X).toEmbedding
  let E := Finset.univ.map (tripleExtraEmb hcard X).toEmbedding
  refine
    { toFun := fun u ↦
        insert (tripleMinEmb hcard X (X.linExt.symm u))
          ((Finset.univ.filter fun i : Fin k ↦ X.cells i = u).image (tripleExtraEmb hcard X))
      nonempty_apply := fun u ↦ Finset.insert_nonempty _ _
      pairwise_disjoint := fun u v huv ↦ ?_
      mem_exists := fun x ↦ ?_
      max_lt_min := fun u v huv ↦ ?_ }
  · refine Finset.disjoint_left.mpr fun x hxu hxv ↦ huv ?_
    have hdisj := disjoint_tripleMinEmb_tripleExtraEmb hcard X
    rcases Finset.mem_insert.mp hxu with rfl | hxu'
    · rcases Finset.mem_insert.mp hxv with hEq | hxv'
      · exact X.linExt.symm.injective ((tripleMinEmb hcard X).injective hEq)
      · rcases Finset.mem_image.mp hxv' with ⟨i, -, hiEq⟩
        exact False.elim (Finset.disjoint_left.mp hdisj
          (Finset.mem_map_of_mem _ (Finset.mem_univ _))
          (hiEq ▸ Finset.mem_map_of_mem _ (Finset.mem_univ i)))
    · rcases Finset.mem_image.mp hxu' with ⟨i, hi, rfl⟩
      rcases Finset.mem_insert.mp hxv with hEq | hxv'
      · exact False.elim (Finset.disjoint_left.mp hdisj
          (hEq ▸ Finset.mem_map_of_mem _ (Finset.mem_univ _))
          (Finset.mem_map_of_mem _ (Finset.mem_univ i)))
      · rcases Finset.mem_image.mp hxv' with ⟨j, hj, hjEq⟩
        have hij : i = j := (tripleExtraEmb hcard X).injective hjEq.symm
        rw [← (Finset.mem_filter.mp hi).2, ← (Finset.mem_filter.mp hj).2, hij]
  · have hx : x ∈ M ∪ E := by
      rw [union_tripleMinEmb_tripleExtraEmb hcard X]
      exact Finset.mem_univ x
    rcases Finset.mem_union.mp hx with hxM | hxE
    · rcases Finset.mem_map.mp hxM with ⟨r, -, rfl⟩
      exact ⟨X.linExt r, by simp⟩
    · rcases Finset.mem_map.mp hxE with ⟨i, -, rfl⟩
      exact ⟨X.cells i, Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩))⟩
  · refine max'_lt_min'_of_forall _ _ fun x hx y hy ↦ ?_
    have hmin_v : tripleMinEmb hcard X (X.linExt.symm v) ≤ y := by
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact le_rfl
      · rcases Finset.mem_image.mp hy' with ⟨j, hj, rfl⟩
        have hv_eq : X.cells j = v := (Finset.mem_filter.mp hj).2
        have hv_lt : (X.linExt.symm v).val < X.thresholds j := hv_eq ▸ (X.cells_maximal j).prop
        exact (tripleMinEmb_lt_tripleExtraEmb_of_lt hcard X hv_lt).le
    refine lt_of_lt_of_le ?_ hmin_v
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact (tripleMinEmb hcard X).strictMono (X.isLinearExtension.symm_lt_of_lt huv)
    · rcases Finset.mem_image.mp hx' with ⟨i, hi, rfl⟩
      have hu_eq : X.cells i = u := (Finset.mem_filter.mp hi).2
      have hv_ge : X.thresholds i ≤ (X.linExt.symm v).val := by
        by_contra hlt
        have hv_in : (X.linExt.symm v).val < X.thresholds i := Nat.lt_of_not_ge hlt
        have hvu : v ≤ u := by
          have h := (X.cells_maximal i).2 hv_in (hu_eq ▸ huv.le)
          exact hu_eq ▸ h
        exact not_le_of_gt huv hvu
      exact tripleExtraEmb_lt_tripleMinEmb_of_le hcard X hv_ge

private lemma minEntry_ofTriple {P : Type*} [PartialOrder P] [Fintype P] {n k : ℕ}
    (hcard : Fintype.card P = n) (X : SetValuedLinTriple P n k) (u : P) :
    (ofTriple hcard X).minEntry u = tripleMinEmb hcard X (X.linExt.symm u) := by
  classical
  refine le_antisymm ((ofTriple hcard X).minEntry_le_of_mem ?_) ?_
  · change _ ∈ insert _ _
    exact Finset.mem_insert_self _ _
  · rw [minEntry_def]
    refine (Finset.le_min'_iff ((ofTriple hcard X) u) ((ofTriple hcard X).nonempty_apply u)).mpr
      fun y hy ↦ ?_
    change y ∈ insert _ _ at hy
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact le_rfl
    · rcases Finset.mem_image.mp hy' with ⟨i, hi, rfl⟩
      have hu_eq : X.cells i = u := (Finset.mem_filter.mp hi).2
      have hu_lt : (X.linExt.symm u).val < X.thresholds i := hu_eq ▸ (X.cells_maximal i).prop
      exact (tripleMinEmb_lt_tripleExtraEmb_of_lt hcard X hu_lt).le

private lemma extraEntries_ofTriple {P : Type*} [PartialOrder P] [Fintype P] {n k : ℕ}
    (hcard : Fintype.card P = n) (X : SetValuedLinTriple P n k) :
    (ofTriple hcard X).extraEntries =
      Finset.univ.map (tripleExtraEmb hcard X).toEmbedding := by
  have himg : Finset.univ.image (ofTriple hcard X).minEntry =
      Finset.univ.map (tripleMinEmb hcard X).toEmbedding := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, minEntry_ofTriple, Finset.mem_map,
      RelEmbedding.coe_toEmbedding]
    exact ⟨by rintro ⟨u, rfl⟩; exact ⟨X.linExt.symm u, rfl⟩,
      by rintro ⟨r, rfl⟩; exact ⟨X.linExt r, by simp⟩⟩
  rw [extraEntries_def, himg, ← union_tripleMinEmb_tripleExtraEmb hcard X,
    Finset.union_sdiff_cancel_left (disjoint_tripleMinEmb_tripleExtraEmb hcard X)]

private lemma cellOf_tripleExtraEmb_ofTriple {P : Type*} [PartialOrder P] [Fintype P] {n k : ℕ}
    (hcard : Fintype.card P = n) (X : SetValuedLinTriple P n k) (i : Fin k) :
    (ofTriple hcard X).cellOf (tripleExtraEmb hcard X i) = X.cells i := by
  classical
  rw [← mem_iff_cellOf_eq]
  change tripleExtraEmb hcard X i ∈ insert _ _
  exact Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩))

private noncomputable def toTriple {P : Type*} [PartialOrder P] [Fintype P] {n k : ℕ}
    (hcard : Fintype.card P = n) (S : SetValuedLinearExtension P k) :
    SetValuedLinTriple P n k :=
  let M : Finset (Fin (Fintype.card P + k)) := Finset.univ.image S.minEntry
  have hM : M.card = n :=
    (Finset.card_image_of_injective _ S.minEntry_injective).trans
      (Finset.card_univ.trans hcard)
  let mEmb : Fin n ↪o Fin (Fintype.card P + k) := M.orderEmbOfFin hM
  let dEmb : Fin k ↪o Fin (Fintype.card P + k) := S.extraEntries.orderEmbOfFin S.card_extraEntries
  let T : Fin n ≃ P :=
    { toFun := fun r ↦ S.cellOf (mEmb r)
      invFun := fun u ↦ (M.orderIsoOfFin hM).symm ⟨S.minEntry u, Finset.mem_image_of_mem _
        (Finset.mem_univ u)⟩
      left_inv := fun r ↦ by
        have hmem : mEmb r ∈ M := Finset.orderEmbOfFin_mem M hM r
        rcases Finset.mem_image.mp hmem with ⟨u, -, hu⟩
        have hcell : S.cellOf (mEmb r) = u := hu ▸ S.cellOf_minEntry u
        simp only [hcell]
        apply mEmb.injective
        exact (congrArg Subtype.val ((M.orderIsoOfFin hM).apply_symm_apply _)).trans hu
      right_inv := fun u ↦ by
        have hm : mEmb ((M.orderIsoOfFin hM).symm ⟨S.minEntry u,
            Finset.mem_image_of_mem _ (Finset.mem_univ u)⟩) = S.minEntry u :=
          congrArg Subtype.val ((M.orderIsoOfFin hM).apply_symm_apply _)
        simp only [hm, cellOf_minEntry] }
  have hTsymm_emb : ∀ u : P, mEmb (T.symm u) = S.minEntry u := fun u ↦
    congrArg Subtype.val ((M.orderIsoOfFin hM).apply_symm_apply _)
  have hTlin : T.IsLinearExtension :=
    Equiv.isLinearExtension_iff_strictMono_symm.mpr fun u v huv ↦
      mEmb.lt_iff_lt.mp (by rw [hTsymm_emb, hTsymm_emb]; exact S.minEntry_strictMono huv)
  have hfilter_eq : ∀ i : Fin k,
      (M.filter (· < dEmb i)).card + i.val = (dEmb i).val := fun i ↦ by
    have huniv : Finset.univ.filter (· < dEmb i) =
        M.filter (· < dEmb i) ∪ S.extraEntries.filter (· < dEmb i) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, extraEntries_def,
        Finset.mem_sdiff, M]
      tauto
    have hdisj : Disjoint (M.filter (· < dEmb i)) (S.extraEntries.filter (· < dEmb i)) := by
      refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
      exact (Finset.mem_sdiff.mp (S.extraEntries_def ▸ (Finset.mem_filter.mp hx₂).1)).2
        (Finset.mem_filter.mp hx₁).1
    have h1 := congrArg Finset.card huniv
    rw [card_univ_filter_lt_fin, Finset.card_union_of_disjoint hdisj,
      card_filter_lt_orderEmbOfFin S.extraEntries S.card_extraEntries i] at h1
    exact h1.symm
  have hlt_iff : ∀ (u : P) (i : Fin k),
      (T.symm u).val < (dEmb i).val - i.val ↔ S.minEntry u < dEmb i := fun u i ↦ by
    have hf := hfilter_eq i
    have heq : (dEmb i).val - i.val = (M.filter (· < dEmb i)).card := by omega
    rw [heq, ← orderEmbOfFin_lt_iff_lt_card_filter M hM (T.symm u) (dEmb i), hTsymm_emb]
  { linExt := T
    isLinearExtension := hTlin
    thresholds := fun i ↦ (dEmb i).val - i.val
    thresholds_pos := fun i ↦ by
      have hd_mem : dEmb i ∈ S.extraEntries :=
        Finset.orderEmbOfFin_mem S.extraEntries S.card_extraEntries i
      have hmin_lt : S.minEntry (S.cellOf (dEmb i)) < dEmb i :=
        mem_extraEntries_iff_minEntry_lt.mp hd_mem
      have hlt := (hlt_iff (S.cellOf (dEmb i)) i).mpr hmin_lt
      omega
    thresholds_le := fun i ↦ by
      have hf := hfilter_eq i
      have hle : (M.filter (· < dEmb i)).card ≤ n :=
        (Finset.card_filter_le M _).trans_eq hM
      omega
    thresholds_mono := fun i j hij ↦ by
      dsimp only
      have hf_i := hfilter_eq i
      have hf_j := hfilter_eq j
      have hsub : M.filter (· < dEmb i) ⊆ M.filter (· < dEmb j) :=
        fun x hx ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,
          (Finset.mem_filter.mp hx).2.trans_le (dEmb.monotone hij)⟩
      have hle := Finset.card_le_card hsub
      omega
    cells := fun i ↦ S.cellOf (dEmb i)
    cells_maximal := fun i ↦ by
      have hd_mem : dEmb i ∈ S.extraEntries :=
        Finset.orderEmbOfFin_mem S.extraEntries S.card_extraEntries i
      refine ⟨(hlt_iff (S.cellOf (dEmb i)) i).mpr (mem_extraEntries_iff_minEntry_lt.mp hd_mem),
        fun q hq hle ↦ ?_⟩
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact le_rfl
      · have hmax_lt : dEmb i < S.minEntry q :=
          (S.le_maxEntry_of_mem (S.mem_cellOf (dEmb i))).trans_lt (S.maxEntry_lt_minEntry hlt)
        exact absurd ((hlt_iff q i).mp hq) (not_lt_of_gt hmax_lt) }

/-- Canonical bijection between set-valued linear extensions of a finite poset $P$ of cardinality
$n$ with $k$ extra entries and compatible triples `SetValuedLinTriple P n k`. -/
noncomputable def tripleEquiv {P : Type*} [PartialOrder P] [Fintype P] {n : ℕ}
    (hcard : Fintype.card P = n) (k : ℕ) :
    SetValuedLinearExtension P k ≃ SetValuedLinTriple P n k where
  toFun := toTriple hcard
  invFun := ofTriple hcard
  left_inv S := by
    let X := toTriple hcard S
    let M : Finset (Fin (Fintype.card P + k)) := Finset.univ.image S.minEntry
    have hM : M.card = n :=
      (Finset.card_image_of_injective _ S.minEntry_injective).trans
        (Finset.card_univ.trans hcard)
    let dEmb : Fin k ↪o Fin (Fintype.card P + k) :=
      S.extraEntries.orderEmbOfFin S.card_extraEntries
    have hd_eq : tripleExtraEmb hcard X = dEmb := by
      ext i
      rw [tripleExtraEmb_val]
      have huniv : Finset.univ.filter (· < dEmb i) =
          M.filter (· < dEmb i) ∪ S.extraEntries.filter (· < dEmb i) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          extraEntries_def, Finset.mem_sdiff, M]
        tauto
      have hdisj : Disjoint (M.filter (· < dEmb i)) (S.extraEntries.filter (· < dEmb i)) :=
        Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
          (Finset.mem_sdiff.mp (S.extraEntries_def ▸ (Finset.mem_filter.mp hx₂).1)).2
            (Finset.mem_filter.mp hx₁).1
      have h1 := congrArg Finset.card huniv
      rw [card_univ_filter_lt_fin, Finset.card_union_of_disjoint hdisj,
        card_filter_lt_orderEmbOfFin S.extraEntries S.card_extraEntries i] at h1
      change (dEmb i).val - i.val + i.val = (dEmb i).val
      omega
    have hE_eq : Finset.univ.map (tripleExtraEmb hcard X).toEmbedding = S.extraEntries := by
      rw [hd_eq]
      ext x
      simp only [Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding, dEmb]
      exact ⟨by rintro ⟨i, rfl⟩; exact Finset.orderEmbOfFin_mem _ _ i, fun hx ↦
        ⟨(S.extraEntries.orderIsoOfFin S.card_extraEntries).symm ⟨x, hx⟩,
          congrArg Subtype.val
            ((S.extraEntries.orderIsoOfFin S.card_extraEntries).apply_symm_apply ⟨x, hx⟩)⟩⟩
    have hM_eq : Finset.univ.map (tripleMinEmb hcard X).toEmbedding = M := by
      have hunion := union_tripleMinEmb_tripleExtraEmb hcard X
      have hdisj := disjoint_tripleMinEmb_tripleExtraEmb hcard X
      have hsdiff : M = Finset.univ \ S.extraEntries := by
        ext x
        simp only [extraEntries_def, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not, M]
      rw [hsdiff, ← hE_eq, ← hunion, Finset.union_sdiff_cancel_right hdisj]
    have hm_eq : tripleMinEmb hcard X = M.orderEmbOfFin hM := by
      refine Finset.orderEmbOfFin_unique' hM fun r ↦ ?_
      rw [← hM_eq]
      exact Finset.mem_map_of_mem _ (Finset.mem_univ r)
    rw [← (ofTriple hcard X).ofCellOf_cellOf, ← S.ofCellOf_cellOf]
    refine ext fun p ↦ Finset.ext fun x ↦ ?_
    rw [mem_ofCellOf, mem_ofCellOf]
    have hx_union : x ∈ Finset.univ.map (tripleMinEmb hcard X).toEmbedding ∪
        Finset.univ.map (tripleExtraEmb hcard X).toEmbedding := by
      rw [union_tripleMinEmb_tripleExtraEmb hcard X]
      exact Finset.mem_univ x
    rcases Finset.mem_union.mp hx_union with hxM | hxE
    · rcases Finset.mem_map.mp hxM with ⟨r, -, rfl⟩
      have hcell : (ofTriple hcard X).cellOf (tripleMinEmb hcard X r) = X.linExt r := by
        have hm := minEntry_ofTriple hcard X (X.linExt r)
        rw [Equiv.symm_apply_apply] at hm
        rw [← hm, cellOf_minEntry]
      change (ofTriple hcard X).cellOf (tripleMinEmb hcard X r) = p ↔
        S.cellOf (tripleMinEmb hcard X r) = p
      rw [hcell]
      change S.cellOf (M.orderEmbOfFin hM r) = p ↔ S.cellOf (tripleMinEmb hcard X r) = p
      rw [hm_eq]
    · rcases Finset.mem_map.mp hxE with ⟨i, -, rfl⟩
      change (ofTriple hcard X).cellOf (tripleExtraEmb hcard X i) = p ↔
        S.cellOf (tripleExtraEmb hcard X i) = p
      rw [cellOf_tripleExtraEmb_ofTriple, hd_eq]
      rfl
  right_inv X := by
    let S := ofTriple hcard X
    have hd_eq : tripleExtraEmb hcard X = S.extraEntries.orderEmbOfFin S.card_extraEntries := by
      refine Finset.orderEmbOfFin_unique' S.card_extraEntries fun i ↦ ?_
      rw [extraEntries_ofTriple]
      exact Finset.mem_map_of_mem _ (Finset.mem_univ i)
    let M : Finset (Fin (Fintype.card P + k)) := Finset.univ.image S.minEntry
    have hM : M.card = n :=
      (Finset.card_image_of_injective _ S.minEntry_injective).trans
        (Finset.card_univ.trans hcard)
    have hm_eq : tripleMinEmb hcard X = M.orderEmbOfFin hM := by
      refine Finset.orderEmbOfFin_unique' hM fun r ↦ ?_
      refine Finset.mem_image.mpr ⟨X.linExt r, Finset.mem_univ _, ?_⟩
      rw [minEntry_ofTriple, Equiv.symm_apply_apply]
    ext1
    · ext r
      change S.cellOf (M.orderEmbOfFin hM r) = X.linExt r
      rw [← hm_eq]
      have hm := minEntry_ofTriple hcard X (X.linExt r)
      rw [Equiv.symm_apply_apply] at hm
      rw [← hm, cellOf_minEntry]
    · funext i
      change (S.extraEntries.orderEmbOfFin S.card_extraEntries i).val - i.val = X.thresholds i
      rw [← hd_eq, tripleExtraEmb_val]
      omega
    · funext i
      change S.cellOf (S.extraEntries.orderEmbOfFin S.card_extraEntries i) = X.cells i
      rw [← hd_eq]
      exact cellOf_tripleExtraEmb_ofTriple hcard X i

private lemma sort_minEntry_mem_jordanHolderSet {P : Type*} [PartialOrder P] [Fintype P]
    {n k : ℕ} {ω : P ≃ Fin n} (hω : IsNaturalLabeling ω) (S : SetValuedLinearExtension P k) :
    Tuple.sort (S.minEntry ∘ ω.symm) ∈ jordanHolderSet P ω := by
  rw [mem_jordanHolderSet]
  intro u v huv
  set g : Fin n → Fin (Fintype.card P + k) := S.minEntry ∘ ω.symm
  set σ : Equiv.Perm (Fin n) := Tuple.sort g
  have hωuv : ω u < ω v := hω huv
  have hguv : g (ω u) ≤ g (ω v) := by
    simpa only [g, Function.comp_apply, Equiv.symm_apply_apply] using
      (S.minEntry_strictMono huv).le
  rcases eq_or_lt_of_le hguv with heq | hlt
  · have hle : σ.symm (ω u) ≤ σ.symm (ω v) :=
      ((Tuple.isStable_iff g σ).mp (Tuple.isStable_sort g) heq).mp hωuv.le
    exact lt_of_le_of_ne hle fun h ↦ hωuv.ne (σ.symm.injective h)
  · by_contra hge
    have hmono : (g ∘ σ) (σ.symm (ω v)) ≤ (g ∘ σ) (σ.symm (ω u)) :=
      Tuple.monotone_sort g (le_of_not_gt hge)
    have hge' : g (ω v) ≤ g (ω u) := by
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hmono
    exact not_lt_of_ge hge' hlt

private lemma sort_minEntry_trans_eq_linExt {P : Type*} [PartialOrder P] [Fintype P]
    {n k : ℕ} (ω : P ≃ Fin n) (S : SetValuedLinearExtension P k) :
    let hcard : Fintype.card P = n := (Fintype.card_congr ω).trans (Fintype.card_fin n)
    (Tuple.sort (S.minEntry ∘ ω.symm)).trans ω.symm = (tripleEquiv hcard k S).linExt := by
  intro hcard
  let M : Finset (Fin (Fintype.card P + k)) := Finset.univ.image S.minEntry
  have hM : M.card = n :=
    (Finset.card_image_of_injective _ S.minEntry_injective).trans
      (Finset.card_univ.trans hcard)
  set g : Fin n → Fin (Fintype.card P + k) := S.minEntry ∘ ω.symm
  set σ : Equiv.Perm (Fin n) := Tuple.sort g
  have hg_inj : Function.Injective (g ∘ σ) :=
    S.minEntry_injective.comp (ω.symm.injective.comp σ.injective)
  have hg_strict : StrictMono (g ∘ σ) :=
    (Tuple.monotone_sort g).strictMono_of_injective hg_inj
  let sortEmb : Fin n ↪o Fin (Fintype.card P + k) := OrderEmbedding.ofStrictMono (g ∘ σ) hg_strict
  have hsort_eq : sortEmb = M.orderEmbOfFin hM := by
    refine Finset.orderEmbOfFin_unique' hM fun r ↦ ?_
    exact Finset.mem_image_of_mem _ (Finset.mem_univ (ω.symm (σ r)))
  ext r
  change ω.symm (σ r) = S.cellOf (M.orderEmbOfFin hM r)
  have hr : M.orderEmbOfFin hM r = S.minEntry (ω.symm (σ r)) := by
    rw [← hsort_eq]
    rfl
  rw [hr, cellOf_minEntry]

/-- Natural-labeling formulation of the compatible-triple bijection: for any natural labeling
$\omega : P \simeq \mathrm{Fin}\,n$, set-valued linear extensions of $P$ with $k$ extra entries
are in canonical bijection with `SetValuedLinTriple P n k`, extracting the linear extension via
stable sorting in the Jordan–Hölder set $\mathcal{L}(P, \omega)$. -/
noncomputable def tripleEquivOfNaturalLabeling {P : Type*} [PartialOrder P] [Fintype P]
    {n : ℕ} (ω : P ≃ Fin n) (hω : IsNaturalLabeling ω) (k : ℕ) :
    SetValuedLinearExtension P k ≃ SetValuedLinTriple P n k :=
  let hcard : Fintype.card P = n := (Fintype.card_congr ω).trans (Fintype.card_fin n)
  let toFun : SetValuedLinearExtension P k → SetValuedLinTriple P n k := fun S ↦
    let X := tripleEquiv hcard k S
    let σ := Tuple.sort (S.minEntry ∘ ω.symm)
    have hT : σ.trans ω.symm = X.linExt := sort_minEntry_trans_eq_linExt ω S
    { linExt := σ.trans ω.symm
      isLinearExtension := Equiv.isLinearExtension_iff_lt.mpr
        (mem_jordanHolderSet_iff_oneLine.mp (sort_minEntry_mem_jordanHolderSet hω S))
      thresholds := X.thresholds
      thresholds_pos := X.thresholds_pos
      thresholds_le := X.thresholds_le
      thresholds_mono := X.thresholds_mono
      cells := X.cells
      cells_maximal := fun i ↦ by
        rw [hT]
        exact X.cells_maximal i }
  { toFun := toFun
    invFun := (tripleEquiv hcard k).symm
    left_inv := fun S ↦ by
      have hEq : toFun S = tripleEquiv hcard k S := by
        ext1
        · exact sort_minEntry_trans_eq_linExt ω S
        · rfl
        · rfl
      rw [hEq]
      exact (tripleEquiv hcard k).left_inv S
    right_inv := fun X ↦ by
      let S := (tripleEquiv hcard k).symm X
      have hEq : toFun S = tripleEquiv hcard k S := by
        ext1
        · exact sort_minEntry_trans_eq_linExt ω S
        · rfl
        · rfl
      rw [hEq]
      exact (tripleEquiv hcard k).right_inv X }

/-- `tripleEquivOfNaturalLabeling` coincides with `tripleEquiv`. -/
theorem tripleEquivOfNaturalLabeling_eq_tripleEquiv {P : Type*} [PartialOrder P] [Fintype P]
    {n : ℕ} (ω : P ≃ Fin n) (hω : IsNaturalLabeling ω) (k : ℕ) :
    tripleEquivOfNaturalLabeling ω hω k =
      tripleEquiv ((Fintype.card_congr ω).trans (Fintype.card_fin n)) k := by
  ext S : 1
  ext1
  · exact sort_minEntry_trans_eq_linExt ω S
  · rfl
  · rfl

/-- Under `(tripleEquiv hcard k).symm`, the $k$ extra entries are precisely
`⟨X.thresholds i + i.val, _⟩` for $i \in \mathrm{Fin}\,k$. -/
theorem extraEntries_tripleEquiv_symm {P : Type*} [PartialOrder P] [Fintype P] {n k : ℕ}
    (hcard : Fintype.card P = n) (X : SetValuedLinTriple P n k) :
    ((tripleEquiv hcard k).symm X).extraEntries =
      Finset.univ.image fun i : Fin k ↦
        (⟨X.thresholds i + i.val, by
          have h1 := X.thresholds_le i
          have h2 := i.isLt
          omega⟩ : Fin (Fintype.card P + k)) := by
  change (ofTriple hcard X).extraEntries = _
  rw [extraEntries_ofTriple]
  ext x
  simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_image,
    RelEmbedding.coe_toEmbedding]
  rfl

/-- Under `(tripleEquiv hcard k).symm`, sorting `extraEntries` in increasing order yields
`i ↦ ⟨X.thresholds i + i.val, _⟩`. -/
theorem orderEmbOfFin_extraEntries_tripleEquiv_symm {P : Type*} [PartialOrder P] [Fintype P]
    {n k : ℕ} (hcard : Fintype.card P = n) (X : SetValuedLinTriple P n k) (i : Fin k) :
    (((tripleEquiv hcard k).symm X).extraEntries.orderEmbOfFin
      ((tripleEquiv hcard k).symm X).card_extraEntries i).val =
      X.thresholds i + i.val := by
  let S := (tripleEquiv hcard k).symm X
  have hd_eq : tripleExtraEmb hcard X = S.extraEntries.orderEmbOfFin S.card_extraEntries := by
    refine Finset.orderEmbOfFin_unique' S.card_extraEntries fun j ↦ ?_
    change tripleExtraEmb hcard X j ∈ (ofTriple hcard X).extraEntries
    rw [extraEntries_ofTriple]
    exact Finset.mem_map_of_mem _ (Finset.mem_univ j)
  rw [← hd_eq, tripleExtraEmb_val]

/-- Under `(tripleEquiv hcard k).symm`, the minimum entry of any $u \in P$ equals its rank in
`X.linExt` shifted by the number of thresholds at most that rank. -/
theorem minEntry_tripleEquiv_symm {P : Type*} [PartialOrder P] [Fintype P] {n k : ℕ}
    (hcard : Fintype.card P = n) (X : SetValuedLinTriple P n k) (u : P) :
    (((tripleEquiv hcard k).symm X).minEntry u).val =
      (X.linExt.symm u).val +
        (Finset.univ.filter fun i : Fin k ↦ X.thresholds i ≤ (X.linExt.symm u).val).card := by
  change ((ofTriple hcard X).minEntry u).val = _
  rw [minEntry_ofTriple, tripleMinEmb_val]

/-- Under `(tripleEquiv hcard k).symm`, the $i$-th extra entry `⟨X.thresholds i + i.val, _⟩`
belongs to cell `X.cells i`. -/
theorem cellOf_extra_tripleEquiv_symm {P : Type*} [PartialOrder P] [Fintype P] {n k : ℕ}
    (hcard : Fintype.card P = n) (X : SetValuedLinTriple P n k) (i : Fin k) :
    ((tripleEquiv hcard k).symm X).cellOf
      ⟨X.thresholds i + i.val, by
        have h1 := X.thresholds_le i
        have h2 := i.isLt
        omega⟩ = X.cells i :=
  cellOf_tripleExtraEmb_ofTriple hcard X i

/-- Under `tripleEquiv`, an element $u \in P$ lies in the $i$-th initial order ideal
$\{p \in P \mid (T^{-1}(p)).\mathrm{val} < t_i\}$ if and only if `S.minEntry u` is strictly below
the $i$-th extra entry of $S$. -/
theorem linExt_symm_lt_thresholds_tripleEquiv_iff {P : Type*} [PartialOrder P] [Fintype P]
    {n k : ℕ} (hcard : Fintype.card P = n) (S : SetValuedLinearExtension P k)
    (u : P) (i : Fin k) :
    ((tripleEquiv hcard k S).linExt.symm u).val < (tripleEquiv hcard k S).thresholds i ↔
      S.minEntry u < S.extraEntries.orderEmbOfFin S.card_extraEntries i := by
  obtain ⟨X, rfl⟩ := (tripleEquiv hcard k).symm.surjective S
  rw [Equiv.apply_symm_apply]
  let S' := (tripleEquiv hcard k).symm X
  have hd_eq : tripleExtraEmb hcard X i =
      S'.extraEntries.orderEmbOfFin S'.card_extraEntries i := by
    have h := Finset.orderEmbOfFin_unique' S'.card_extraEntries fun j ↦ by
      change tripleExtraEmb hcard X j ∈ (ofTriple hcard X).extraEntries
      rw [extraEntries_ofTriple]
      exact Finset.mem_map_of_mem _ (Finset.mem_univ j)
    exact congrFun (congrArg DFunLike.coe h) i
  have hm_eq : S'.minEntry u = tripleMinEmb hcard X (X.linExt.symm u) :=
    minEntry_ofTriple hcard X u
  rw [← hd_eq, hm_eq, tripleMinEmb_lt_tripleExtraEmb_iff]

/-- Under `tripleEquiv`, the $i$-th threshold of $S$ equals `(d_i).val - i.val`, where $d_i$ is
the $i$-th extra entry of $S$ in increasing order. -/
@[simp]
theorem thresholds_tripleEquiv {P : Type*} [PartialOrder P] [Fintype P]
    {n k : ℕ} (hcard : Fintype.card P = n) (S : SetValuedLinearExtension P k) (i : Fin k) :
    (tripleEquiv hcard k S).thresholds i =
      (S.extraEntries.orderEmbOfFin S.card_extraEntries i).val - i.val :=
  (rfl)

/-- Under `tripleEquiv`, the $i$-th selected maximal element of $S$ is the cell containing the
$i$-th extra entry of $S$. -/
@[simp]
theorem cells_tripleEquiv {P : Type*} [PartialOrder P] [Fintype P]
    {n k : ℕ} (hcard : Fintype.card P = n) (S : SetValuedLinearExtension P k) (i : Fin k) :
    (tripleEquiv hcard k S).cells i =
      S.cellOf (S.extraEntries.orderEmbOfFin S.card_extraEntries i) :=
  (rfl)

/-- Membership characterization for `(tripleEquiv hcard k).symm X u` without `DecidableEq`
assumptions. -/
theorem mem_tripleEquiv_symm_iff {P : Type*} [PartialOrder P] [Fintype P]
    {n k : ℕ} (hcard : Fintype.card P = n) (X : SetValuedLinTriple P n k)
    (u : P) (x : Fin (Fintype.card P + k)) :
    x ∈ (tripleEquiv hcard k).symm X u ↔
      x.val = (X.linExt.symm u).val +
        (Finset.univ.filter fun i : Fin k ↦ X.thresholds i ≤ (X.linExt.symm u).val).card ∨
        ∃ i : Fin k, X.cells i = u ∧ x.val = X.thresholds i + i.val := by
  classical
  change x ∈ insert (tripleMinEmb hcard X (X.linExt.symm u))
      ((Finset.univ.filter fun i : Fin k ↦ X.cells i = u).image (tripleExtraEmb hcard X)) ↔ _
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Fin.ext_iff, tripleMinEmb_val, tripleExtraEmb_val]
  exact ⟨fun h ↦ h.imp id fun ⟨i, hi, hx⟩ ↦ ⟨i, hi, hx.symm⟩,
    fun h ↦ h.imp id fun ⟨i, hi, hx⟩ ↦ ⟨i, hi, hx.symm⟩⟩

end TripleBijection

end SetValuedLinearExtension

end Papers.arxiv_2410_04860
