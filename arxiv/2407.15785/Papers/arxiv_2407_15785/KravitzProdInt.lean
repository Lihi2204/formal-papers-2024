module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simone Costa, Stefano Della Fiore, "Weak
   Freiman isomorphisms and sequencings of small sets", arXiv:2407.15785v2,
   https://arxiv.org/abs/2407.15785v2, DOI: https://doi.org/10.1016/j.disc.2026.115077. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Sequenceable.ProductInt

import Papers.arxiv_2407_15785.KravitzProdIntStrict
import Papers.arxiv_2407_15785.KravitzProdIntTwoPointer
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Additive Subset Sequenceability in `ℤ × H`

This module proves Kravitz's product-by-`ℤ` subset-sequenceability theorem (`arXiv:2407.01835`)
unconditionally under standard Lean axioms: for any abelian group `H : Type u` satisfying
`GrahamSubsetConjectureFor H`, every finite subset `S ⊆ (ℤ × H) \ {(0, 0)}` is additively
subset-sequenceable (`kravitzProdIntSequencingHypothesis`).

## Main declarations

- `isAddSubsetSequenceable_int_prod_of_grahamSubsetConjectureFor`: every `0`-free finite subset
  of `ℤ × H` is additively subset-sequenceable whenever `GrahamSubsetConjectureFor H` holds.
- `kravitzProdIntSequencingHypothesis`: unconditional proof of
  `AddCommGroup.KravitzProdIntSequencingHypothesis.{u}` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2407_15785

universe u

section MainProof

private lemma isAddSubsetSequenceable_int_prod_of_eq_sum_fst {H : Type u} [AddCommGroup H]
    (hH : GrahamSubsetConjectureFor H) (S : Finset (ℤ × H))
    (h0 : (0 : ℤ × H) ∉ S)
    (P Q : Finset (ℤ × H)) (hPne : P.Nonempty) (hQne : Q.Nonempty)
    (hPpos : ∀ a ∈ P, (0 : ℤ) < a.1) (hQpos : ∀ b ∈ Q, (0 : ℤ) < b.1)
    (hPQ_eq : (∑ b ∈ Q, b).1 = (∑ a ∈ P, a).1)
    (hS_part : ∀ x, x ∈ S ↔ x.1 = 0 ∧ x ∈ S ∨ x ∈ P ∨ -x ∈ Q)
    (hPZ_disj : ∀ x, x ∈ P → x.1 ≠ 0)
    (hQZ_disj : ∀ x, -x ∈ Q → x.1 ≠ 0)
    (hPQ_disj : ∀ x, x ∈ P → -x ∉ Q) :
    IsAddSubsetSequenceable (S : Set (ℤ × H)) := by
  classical
  let Z := S.filter (fun x : ℤ × H ↦ x.1 = 0)
  have hZ0 : ∀ z ∈ Z, z.1 = 0 ∧ z ≠ 0 := fun z hz ↦
    ⟨(Finset.mem_filter.mp hz).2, fun h ↦ h0 (h ▸ (Finset.mem_filter.mp hz).1)⟩
  have hS_part' : ∀ x, x ∈ S ↔ x ∈ Z ∨ x ∈ P ∨ -x ∈ Q := fun x ↦ by
    simpa [Z, Finset.mem_filter, and_comm] using hS_part x
  obtain ⟨b₀, hb₀Q⟩ := hQne
  let Q' := Q.erase b₀
  have hb₀_pos : 0 < b₀.1 := hQpos b₀ hb₀Q
  have hQ'_lt : (∑ b ∈ Q', b).1 < (∑ a ∈ P, a).1 := by
    have hsum := Finset.add_sum_erase Q id hb₀Q
    simp only [id_eq] at hsum
    have hfst := congrArg Prod.fst hsum
    rw [Prod.fst_add] at hfst
    dsimp only [Q']
    omega
  have has_mid : ∀ c : ℤ × H, c.1 = 0 →
      ∃ lp lq' : List (ℤ × H), lp.Perm P.toList ∧ lq'.Perm Q'.toList ∧
        ∀ i < lp.length, ∀ j < lq'.length, (lp.drop i).sum ≠ (lq'.take (j + 1)).sum + c := by
    intro c hc
    by_cases hQ'e : Q' = ∅
    · refine ⟨P.toList, [], List.Perm.refl _, by simp [hQ'e], fun _ _ _ hj ↦ by simp at hj⟩
    · have hQ'ne : Q'.Nonempty := Finset.nonempty_iff_ne_empty.mpr hQ'e
      exact exists_perm_disjoint_sums_shifted c hc P.card P Q' rfl hPne hQ'ne hPpos
        (fun b hb ↦ hQpos b (Finset.mem_of_mem_erase hb)) hQ'_lt
  have hS_sum_fst : (∑ x ∈ S, x).1 = 0 := by
    have hZ_sum : (∑ x ∈ Z, x).1 = 0 := by
      rw [← Finset.sum_toList, list_sum_fst]
      apply List.sum_eq_zero
      intro z hz
      rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
      exact (hZ0 x (Finset.mem_toList.mp hx)).1
    have hN_sum : ∑ x ∈ S.filter (fun x : ℤ × H ↦ x.1 < 0), x = - ∑ b ∈ Q, b := by
      have hQ_eq : Q = (S.filter (fun x : ℤ × H ↦ x.1 < 0)).image (-·) := by
        ext x
        simp only [Finset.mem_image, Finset.mem_filter]
        constructor
        · intro hxQ
          refine ⟨-x, ⟨(hS_part' (-x)).mpr (Or.inr (Or.inr (by simpa using hxQ))), ?_⟩,
            neg_neg x⟩
          have := hQpos x hxQ
          simp only [Prod.fst_neg]
          omega
        · rintro ⟨y, ⟨hyS, hy_neg⟩, rfl⟩
          rcases (hS_part' y).mp hyS with hyZ | hyP | hyQ
          · exfalso; have := (hZ0 y hyZ).1; omega
          · exfalso; have := hPpos y hyP; omega
          · exact hyQ
      rw [hQ_eq, Finset.sum_image (fun x _ y _ hxy ↦ neg_inj.mp hxy), Finset.sum_neg_distrib,
        neg_neg]
    have hS_union : S = Z ∪ (P ∪ S.filter (fun x : ℤ × H ↦ x.1 < 0)) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hxS
        rcases (hS_part' x).mp hxS with hxZ | hxP | hxQ
        · exact Or.inl hxZ
        · exact Or.inr (Or.inl hxP)
        · refine Or.inr (Or.inr ⟨hxS, ?_⟩)
          have := hQpos (-x) hxQ
          simp only [Prod.fst_neg] at this
          omega
      · rintro (hxZ | hxP | ⟨hxS, _⟩)
        · exact (hS_part' x).mpr (Or.inl hxZ)
        · exact (hS_part' x).mpr (Or.inr (Or.inl hxP))
        · exact hxS
    have hdisj1 : Disjoint Z (P ∪ S.filter (fun x : ℤ × H ↦ x.1 < 0)) := by
      rw [Finset.disjoint_left]
      intro x hxZ hxPN
      rcases Finset.mem_union.mp hxPN with hxP | hxN
      · exact hPZ_disj x hxP (hZ0 x hxZ).1
      · have := (Finset.mem_filter.mp hxN).2
        have := (hZ0 x hxZ).1
        omega
    have hdisj2 : Disjoint P (S.filter (fun x : ℤ × H ↦ x.1 < 0)) := by
      rw [Finset.disjoint_left]
      intro x hxP hxN
      have := hPpos x hxP
      have := (Finset.mem_filter.mp hxN).2
      omega
    rw [hS_union, Finset.sum_union hdisj1, Finset.sum_union hdisj2, hN_sum,
      Prod.fst_add, Prod.fst_add, Prod.fst_neg, hZ_sum]
    omega
  by_cases hZe : Z = ∅
  · obtain ⟨lp, lq', hlp_perm, hlq'_perm, hdisj⟩ := has_mid 0 rfl
    let wn' := lq'.map (-·)
    let wn := wn' ++ [-b₀]
    let w := lp ++ wn
    have hlp_nd : lp.Nodup := hlp_perm.nodup_iff.mpr P.nodup_toList
    have hwn'_nd : wn'.Nodup :=
      (hlq'_perm.nodup_iff.mpr Q'.nodup_toList).map (fun _ _ h ↦ neg_inj.mp h)
    have hwn_nd : wn.Nodup := by
      refine List.nodup_append.mpr ⟨hwn'_nd, List.nodup_singleton _, fun x hx y hy hxy ↦ ?_⟩
      rw [List.mem_singleton] at hy
      subst hxy hy
      rcases List.mem_map.mp hx with ⟨q, hq, hqb⟩
      have hq' := Finset.mem_toList.mp (hlq'_perm.mem_iff.mp hq)
      exact (Finset.mem_erase.mp hq').1 (neg_inj.mp hqb)
    have hw_nd : w.Nodup := by
      refine List.nodup_append.mpr ⟨hlp_nd, hwn_nd, fun x hx y hy hxy ↦ ?_⟩
      subst hxy
      have hxP : x ∈ P := Finset.mem_toList.mp (hlp_perm.mem_iff.mp hx)
      rcases List.mem_append.mp hy with hy1 | hy2
      · rcases List.mem_map.mp hy1 with ⟨q, hq, rfl⟩
        have hqQ : q ∈ Q := Finset.mem_of_mem_erase (Finset.mem_toList.mp (hlq'_perm.mem_iff.mp hq))
        exact hPQ_disj (-q) hxP (by simpa using hqQ)
      · rw [List.mem_singleton] at hy2
        subst hy2
        exact hPQ_disj (-b₀) hxP (by simpa using hb₀Q)
    have hw_mem : ∀ x, x ∈ w ↔ x ∈ S := fun x ↦ by
      rw [hS_part' x]
      have hxZ : x ∉ Z := by simp [hZe]
      simp only [hxZ, false_or, w, wn, wn', List.mem_append, List.mem_map, List.mem_singleton,
        hlp_perm.mem_iff, hlq'_perm.mem_iff, Finset.mem_toList, Finset.mem_erase, Q']
      constructor
      · rintro (h | ⟨q, ⟨_, hq⟩, rfl⟩ | rfl)
        · exact Or.inl h
        · exact Or.inr (by simpa using hq)
        · exact Or.inr (by simpa using hb₀Q)
      · rintro (h | h)
        · exact Or.inl h
        · by_cases hxb : -x = b₀
          · exact Or.inr (Or.inr (neg_eq_iff_eq_neg.mp hxb))
          · exact Or.inr (Or.inl ⟨-x, ⟨hxb, h⟩, neg_neg x⟩)
    have hlp_pos : ∀ a ∈ lp, (0 : ℤ) < a.1 := fun a ha ↦
      hPpos a (Finset.mem_toList.mp (hlp_perm.mem_iff.mp ha))
    have hwn'_neg : ∀ b ∈ wn', b.1 < (0 : ℤ) := fun b hb ↦ by
      rcases List.mem_map.mp hb with ⟨q, hq, rfl⟩
      have hq_pos := hQpos q (Finset.mem_of_mem_erase
        (Finset.mem_toList.mp (hlq'_perm.mem_iff.mp hq)))
      simp only [Prod.fst_neg]
      omega
    have hw_sum_fst : w.sum.1 = 0 := by
      have hw_perm : w.Perm S.toList :=
        (List.perm_ext_iff_of_nodup hw_nd S.nodup_toList).mpr fun x ↦ by
          simp [hw_mem]
      rw [hw_perm.sum_eq, Finset.sum_toList]
      exact hS_sum_fst
    have hlp_sum_fst : lp.sum.1 = (∑ a ∈ P, a).1 := by rw [hlp_perm.sum_eq, Finset.sum_toList]
    have hw_init_fst_pos : ∀ k, k + 1 < w.length → 0 < (w.take (k + 1)).sum.1 := by
      intro k hk
      have hlen_w : w.length = lp.length + wn'.length + 1 := by
        simp [w, wn, List.length_append, Nat.add_assoc]
      by_cases hk_lp : k < lp.length
      · have htake : w.take (k + 1) = lp.take (k + 1) := by
          dsimp only [w]
          rw [List.take_append_of_le_length (by omega)]
        rw [htake]
        exact list_take_succ_sum_fst_pos hlp_pos hk_lp
      · have htake : w.take (k + 1) = lp ++ wn'.take (k + 1 - lp.length) := by
          have hk_le : k + 1 ≤ (lp ++ wn').length := by rw [List.length_append]; omega
          simp only [w, wn, ← List.append_assoc]
          rw [List.take_append_of_le_length hk_le, List.take_append,
            List.take_of_length_le (by omega)]
        rw [htake, List.sum_append, Prod.fst_add, hlp_sum_fst]
        have h1 : (wn'.take (k + 1 - lp.length)).sum = -(lq'.take (k + 1 - lp.length)).sum := by
          dsimp only [wn']
          rw [← List.map_take, list_map_neg_sum]
        rw [h1, Prod.fst_neg]
        have hle := list_take_sum_fst_le
          (fun b hb ↦ hQpos b (Finset.mem_of_mem_erase
            (Finset.mem_toList.mp (hlq'_perm.mem_iff.mp hb)))) (k + 1 - lp.length)
        rw [hlq'_perm.sum_eq, Finset.sum_toList] at hle
        omega
    refine isAddSubsetSequenceable_of_list S w hw_nd hw_mem fun i j hij hj _ ↦ ?_
    by_cases hi0 : i = 0
    · subst hi0
      rw [List.drop_zero]
      have hj_lt : j + 1 < w.length := by omega
      have hfst := hw_init_fst_pos j hj_lt
      intro hzero
      have := congrArg Prod.fst hzero
      rw [Prod.fst_zero] at this
      omega
    by_cases hj_last : j + 1 = w.length
    · have hsum_split : (w.take i).sum + ((w.take (j + 1)).drop i).sum = w.sum := by
        rw [hj_last, List.take_length, ← List.sum_append, List.take_append_drop]
      have hfst_split := congrArg Prod.fst hsum_split
      rw [Prod.fst_add, hw_sum_fst] at hfst_split
      have hpref_pos : 0 < (w.take i).sum.1 := by
        have h := hw_init_fst_pos (i - 1) (by omega)
        have heq_take : w.take (i - 1 + 1) = w.take i := by congr 1; omega
        rwa [heq_take] at h
      intro hzero
      have hfst := congrArg Prod.fst hzero
      rw [hfst, Prod.fst_zero, add_zero] at hfst_split
      omega
    · have hw_init_eq : (w.take (j + 1)).drop i = ((lp ++ wn').take (j + 1)).drop i := by
        simp only [w, wn, ← List.append_assoc]
        rw [List.take_append_of_le_length]
        simp only [w, wn, List.length_append, List.length_singleton] at hj hj_last ⊢
        omega
      rw [hw_init_eq, take_drop_append lp wn' hij (by
        simp only [w, wn, List.length_append, List.length_singleton] at hj hj_last ⊢
        omega)]
      split_ifs with hj_lt' hi_ge
      · have hne : (lp.take (j + 1)).drop i ≠ [] := List.ne_nil_of_length_pos (by
          rw [List.length_drop, List.length_take_of_le (by omega)]; omega)
        have hfst : 0 < ((lp.take (j + 1)).drop i).sum.1 :=
          list_sum_fst_pos hne fun a ha ↦ hlp_pos a (List.mem_of_mem_take (List.mem_of_mem_drop ha))
        intro hzero
        have := congrArg Prod.fst hzero
        rw [Prod.fst_zero] at this
        omega
      · have hne : (wn'.take (j + 1 - lp.length)).drop (i - lp.length) ≠ [] :=
          List.ne_nil_of_length_pos (by
            simp only [w, wn, List.length_append, List.length_singleton] at hj hj_last
            rw [List.length_drop, List.length_take_of_le (by omega)]; omega)
        have hfst : ((wn'.take (j + 1 - lp.length)).drop (i - lp.length)).sum.1 < 0 :=
          list_sum_fst_neg hne fun b hb ↦
            hwn'_neg b (List.mem_of_mem_take (List.mem_of_mem_drop hb))
        intro hzero
        have := congrArg Prod.fst hzero
        rw [Prod.fst_zero] at this
        omega
      · have hwn_sum_eq : (wn'.take (j + 1 - lp.length)).sum =
            -(lq'.take (j + 1 - lp.length)).sum := by
          dsimp only [wn']
          rw [← List.map_take, list_map_neg_sum]
        rw [List.sum_append, hwn_sum_eq]
        have hlen_eq : j + 1 - lp.length = (j - lp.length) + 1 := by omega
        rw [hlen_eq]
        have h := hdisj i (by omega) (j - lp.length) (by
          simp only [w, wn, List.length_append, List.length_singleton, wn',
            List.length_map] at hj hj_last
          omega)
        rw [add_zero] at h
        intro hzero
        apply h
        rw [← sub_eq_zero]
        calc (lp.drop i).sum - (lq'.take (j - lp.length + 1)).sum
            = (lp.drop i).sum + -(lq'.take (j - lp.length + 1)).sum := sub_eq_add_neg _ _
          _ = 0 := hzero
  have hZne : Z.Nonempty := Finset.nonempty_iff_ne_empty.mpr hZe
  obtain ⟨lz, hlz_nd, hlz_mem, hlz_sub⟩ := exists_sequencing_list_of_graham hH Z hZne hZ0
  by_cases hlz_sum : lz.sum = 0
  · have hlz_len2 : 2 ≤ lz.length := by
      by_contra hlt
      have hne : lz ≠ [] := fun h ↦ by
        obtain ⟨z, hz⟩ := hZne
        have := (hlz_mem z).mpr hz
        simp [h] at this
      have hlen1 : lz.length = 1 := by
        have := List.length_pos_of_ne_nil hne
        omega
      obtain ⟨z, hz_eq⟩ := List.length_eq_one_iff.mp hlen1
      exact (hZ0 z ((hlz_mem z).mp (by simp [hz_eq]))).2 (by simpa [hz_eq] using hlz_sum)
    let h_tot : ℤ × H := ∑ x ∈ S, x
    have h_last_ne : ∃ lz' : List (ℤ × H), lz'.Nodup ∧ (∀ x, x ∈ lz' ↔ x ∈ Z) ∧
        lz'.sum = 0 ∧ 2 ≤ lz'.length ∧
        (∀ i j : ℕ, i ≤ j → j < lz'.length → ¬(i = 0 ∧ j + 1 = lz'.length) →
          ((lz'.take (j + 1)).drop i).sum ≠ 0) ∧
        ∀ (hne : lz' ≠ []), lz'.getLast hne ≠ h_tot := by
      by_cases hl_eq : lz.getLast (by intro h; simp [h] at hlz_len2) = h_tot
      · refine ⟨lz.reverse, List.nodup_reverse.mpr hlz_nd, fun x ↦ by simp [hlz_mem], ?_,
          by simpa using hlz_len2, list_reverse_subinterval_avoiding lz hlz_sub, fun hne ↦ ?_⟩
        · simpa using (List.reverse_perm lz).sum_eq.trans hlz_sum
        · rw [List.getLast_reverse]
          have h0_ne_last : lz[0]'(by omega) ≠ lz.getLast (by intro h; simp [h] at hlz_len2) := by
            rw [List.getLast_eq_getElem]
            intro hEq
            have hidx := (List.Nodup.getElem_inj_iff hlz_nd).mp hEq
            omega
          rw [← hl_eq, List.head_eq_getElem]
          exact h0_ne_last
      · exact ⟨lz, hlz_nd, hlz_mem, hlz_sum, hlz_len2, hlz_sub, fun _ ↦ hl_eq⟩
    obtain ⟨lz', hlz'_nd, hlz'_mem, hlz'_sum, hlz'_len2, hlz'_sub, hlz'_last_ne⟩ := h_last_ne
    let lz_init := lz'.dropLast
    let z_last := lz'.getLast (by intro h; simp [h] at hlz'_len2)
    have hlz'_eq : lz' = lz_init ++ [z_last] := (List.dropLast_append_getLast _).symm
    have hzlast_Z : z_last ∈ Z := (hlz'_mem z_last).mp (hlz'_eq ▸ by simp)
    have hzlast0 : z_last.1 = 0 := (hZ0 z_last hzlast_Z).1
    have hzlast_ne : z_last ≠ 0 := (hZ0 z_last hzlast_Z).2
    have hzlast_ne_tot : z_last ≠ h_tot := hlz'_last_ne _
    obtain ⟨lp, lq', hlp_perm, hlq'_perm, hdisj⟩ := has_mid z_last hzlast0
    let wn' := lq'.map (-·)
    let w := lp ++ lz_init ++ wn' ++ [-b₀, z_last]
    have hlp_nd : lp.Nodup := hlp_perm.nodup_iff.mpr P.nodup_toList
    have hwn'_nd : wn'.Nodup :=
      (hlq'_perm.nodup_iff.mpr Q'.nodup_toList).map (fun _ _ h ↦ neg_inj.mp h)
    have hinit_nd : lz_init.Nodup := (hlz'_eq ▸ hlz'_nd).of_append_left
    have hz_not_init : z_last ∉ lz_init := by
      have hnd := hlz'_eq ▸ hlz'_nd
      rw [List.nodup_append] at hnd
      exact fun h ↦ hnd.2.2 z_last h z_last (by simp) rfl
    have hw_nd : w.Nodup := by
      have h1 : (lp ++ lz_init).Nodup := by
        refine List.nodup_append.mpr ⟨hlp_nd, hinit_nd, fun x hx y hy hxy ↦ ?_⟩
        subst hxy
        exact hPZ_disj x (Finset.mem_toList.mp (hlp_perm.mem_iff.mp hx))
          (hZ0 x ((hlz'_mem x).mp (hlz'_eq ▸ List.mem_append_left _ hy))).1
      have h2 : (lp ++ lz_init ++ wn').Nodup := by
        refine List.nodup_append.mpr ⟨h1, hwn'_nd, fun x hx y hy hxy ↦ ?_⟩
        subst hxy
        rcases List.mem_map.mp hy with ⟨q, hq, rfl⟩
        have hqQ : q ∈ Q :=
          Finset.mem_of_mem_erase (Finset.mem_toList.mp (hlq'_perm.mem_iff.mp hq))
        rcases List.mem_append.mp hx with hx1 | hx2
        · exact hPQ_disj (-q) (Finset.mem_toList.mp (hlp_perm.mem_iff.mp hx1)) (by simpa using hqQ)
        · exact hQZ_disj (-q) (by simpa using hqQ)
            (hZ0 (-q) ((hlz'_mem (-q)).mp (hlz'_eq ▸ List.mem_append_left _ hx2))).1
      have h3 : ([-b₀, z_last] : List (ℤ × H)).Nodup :=
        List.nodup_cons.mpr ⟨fun h ↦ hQZ_disj (-b₀) (by simpa using hb₀Q)
          ((List.mem_singleton.mp h) ▸ hzlast0), List.nodup_singleton _⟩
      refine List.nodup_append.mpr ⟨h2, h3, fun x hx y hy hxy ↦ ?_⟩
      subst hxy
      rcases List.mem_cons.mp hy with rfl | hy2
      · rcases List.mem_append.mp hx with hx1 | hx2
        · rcases List.mem_append.mp hx1 with hx11 | hx12
          · exact hPQ_disj (-b₀) (Finset.mem_toList.mp (hlp_perm.mem_iff.mp hx11))
              (by simpa using hb₀Q)
          · exact hQZ_disj (-b₀) (by simpa using hb₀Q)
              (hZ0 (-b₀) ((hlz'_mem (-b₀)).mp (hlz'_eq ▸ List.mem_append_left _ hx12))).1
        · rcases List.mem_map.mp hx2 with ⟨q, hq, hqb⟩
          exact (Finset.mem_erase.mp (Finset.mem_toList.mp (hlq'_perm.mem_iff.mp hq))).1
            (neg_inj.mp hqb)
      · rw [List.mem_singleton] at hy2
        subst hy2
        rcases List.mem_append.mp hx with hx1 | hx2
        · rcases List.mem_append.mp hx1 with hx11 | hx12
          · exact hPZ_disj z_last (Finset.mem_toList.mp (hlp_perm.mem_iff.mp hx11)) hzlast0
          · exact hz_not_init hx12
        · rcases List.mem_map.mp hx2 with ⟨q, hq, hqb⟩
          have hqQ := Finset.mem_of_mem_erase (Finset.mem_toList.mp (hlq'_perm.mem_iff.mp hq))
          exact hQZ_disj z_last (by simpa [← hqb] using hqQ) hzlast0
    have hw_mem : ∀ x, x ∈ w ↔ x ∈ S := fun x ↦ by
      rw [hS_part' x]
      simp only [w, wn', List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false,
        hlp_perm.mem_iff, hlq'_perm.mem_iff, Finset.mem_toList, Finset.mem_erase, Q']
      constructor
      · rintro (((h | h) | ⟨q, ⟨_, hq⟩, rfl⟩) | (rfl | rfl))
        · exact Or.inr (Or.inl h)
        · exact Or.inl ((hlz'_mem x).mp (hlz'_eq ▸ List.mem_append_left _ h))
        · exact Or.inr (Or.inr (by simpa using hq))
        · exact Or.inr (Or.inr (by simpa using hb₀Q))
        · exact Or.inl hzlast_Z
      · rintro (hx | hx | hx)
        · have hxlz := (hlz'_mem x).mpr hx
          rw [hlz'_eq, List.mem_append, List.mem_singleton] at hxlz
          rcases hxlz with h1 | rfl
          · exact Or.inl (Or.inl (Or.inr h1))
          · exact Or.inr (Or.inr rfl)
        · exact Or.inl (Or.inl (Or.inl hx))
        · by_cases hxb : -x = b₀
          · exact Or.inr (Or.inl (neg_eq_iff_eq_neg.mp hxb))
          · exact Or.inl (Or.inr ⟨-x, ⟨hxb, hx⟩, neg_neg x⟩)
    have hlp_pos : ∀ a ∈ lp, (0 : ℤ) < a.1 := fun a ha ↦
      hPpos a (Finset.mem_toList.mp (hlp_perm.mem_iff.mp ha))
    have hinit0 : ∀ x ∈ lz_init, x.1 = 0 := fun x hx ↦
      (hZ0 x ((hlz'_mem x).mp (hlz'_eq ▸ List.mem_append_left _ hx))).1
    have hwn'_neg : ∀ b ∈ wn', b.1 < (0 : ℤ) := fun b hb ↦ by
      rcases List.mem_map.mp hb with ⟨q, hq, rfl⟩
      have hq_pos := hQpos q (Finset.mem_of_mem_erase
        (Finset.mem_toList.mp (hlq'_perm.mem_iff.mp hq)))
      simp only [Prod.fst_neg]
      omega
    have hw_sum_eq : w.sum = h_tot := by
      have hw_perm : w.Perm S.toList :=
        (List.perm_ext_iff_of_nodup hw_nd S.nodup_toList).mpr fun x ↦ by
          simp [hw_mem]
      rw [hw_perm.sum_eq, Finset.sum_toList]
    have hlp_sum_fst : lp.sum.1 = (∑ a ∈ P, a).1 := by rw [hlp_perm.sum_eq, Finset.sum_toList]
    have hinit_sum_eq : lz_init.sum = -z_last := by
      have h := congrArg List.sum hlz'_eq
      rw [hlz'_sum, List.sum_append, List.sum_singleton] at h
      exact eq_neg_of_add_eq_zero_left h.symm
    have hinit_sum_fst : lz_init.sum.1 = 0 := by rw [hinit_sum_eq, Prod.fst_neg, hzlast0, neg_zero]
    have hmid_len : (lp ++ lz_init ++ wn').length = lp.length + lz_init.length + wn'.length := by
      simp [List.length_append, Nat.add_assoc]
    have hw_len : w.length = lp.length + lz_init.length + wn'.length + 2 := by
      simp [w, List.length_append, Nat.add_assoc]
    have hw_init_fst_pos : ∀ k, k + 2 < w.length → 0 < (w.take (k + 1)).sum.1 := by
      intro k hk
      have hk_le : k + 1 ≤ (lp ++ lz_init ++ wn').length := by
        simp only [List.length_append] at hw_len ⊢; omega
      have htake_eq : w.take (k + 1) = (lp ++ lz_init ++ wn').take (k + 1) := by
        simp only [w]
        exact List.take_append_of_le_length hk_le
      rw [htake_eq]
      by_cases hk1 : k < lp.length
      · rw [List.append_assoc, List.take_append_of_le_length (by omega)]
        exact list_take_succ_sum_fst_pos hlp_pos hk1
      · by_cases hk2 : k < lp.length + lz_init.length
        · rw [List.take_append_of_le_length (by simp [List.length_append]; omega),
            List.take_append, List.take_of_length_le (by omega), List.sum_append, Prod.fst_add,
            hlp_sum_fst]
          have h0 : (lz_init.take (k + 1 - lp.length)).sum.1 = 0 := by
            rw [list_sum_fst]
            apply List.sum_eq_zero
            intro z hz
            rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
            exact hinit0 x (List.mem_of_mem_take hx)
          rw [h0, ← hlp_sum_fst, add_zero]
          exact list_sum_fst_pos (by
            intro h
            have := Finset.toList_eq_nil.mp (List.perm_nil.mp (h ▸ hlp_perm.symm))
            exact hPne.ne_empty this) hlp_pos
        · rw [List.take_append, List.take_of_length_le (by simp [List.length_append]; omega),
            List.sum_append, List.sum_append, Prod.fst_add, Prod.fst_add, hlp_sum_fst,
            hinit_sum_fst, add_zero, List.length_append]
          have h1 : (wn'.take (k + 1 - (lp.length + lz_init.length))).sum =
              -(lq'.take (k + 1 - (lp.length + lz_init.length))).sum := by
            dsimp only [wn']
            rw [← List.map_take, list_map_neg_sum]
          rw [h1, Prod.fst_neg]
          have hle := list_take_sum_fst_le
            (fun b hb ↦ hQpos b (Finset.mem_of_mem_erase
              (Finset.mem_toList.mp (hlq'_perm.mem_iff.mp hb))))
            (k + 1 - (lp.length + lz_init.length))
          rw [hlq'_perm.sum_eq, Finset.sum_toList] at hle
          omega
    refine isAddSubsetSequenceable_of_list S w hw_nd hw_mem fun i j hij hj hnot ↦ ?_
    by_cases hi0 : i = 0
    · subst hi0
      rw [List.drop_zero]
      rcases lt_trichotomy (j + 2) w.length with hj_lt | hj_eq | hj_gt
      · have hfst := hw_init_fst_pos j hj_lt
        intro hzero
        have := congrArg Prod.fst hzero
        rw [Prod.fst_zero] at this
        omega
      · have hj_val : j + 1 = w.length - 1 := by omega
        have hw_drop : w.take (j + 1) ++ [z_last] = w := by
          simp only [w, List.append_assoc]
          have hlen1 : (lp ++ (lz_init ++ (wn' ++ [-b₀]))).length = j + 1 := by
            simp only [List.length_append, List.length_singleton] at hw_len ⊢
            omega
          have ht : (lp ++ (lz_init ++ (wn' ++ [-b₀, z_last]))).take (j + 1) =
              lp ++ (lz_init ++ (wn' ++ [-b₀])) := by
            have h : lp ++ (lz_init ++ (wn' ++ [-b₀, z_last])) =
                (lp ++ (lz_init ++ (wn' ++ [-b₀]))) ++ [z_last] := by
              simp [List.append_assoc]
            rw [h, List.take_append_of_le_length hlen1.symm.le,
              List.take_of_length_le hlen1.le]
          rw [ht]
          simp [List.append_assoc]
        have hsum_eq := congrArg List.sum hw_drop
        rw [List.sum_append, List.sum_singleton, hw_sum_eq] at hsum_eq
        intro hzero
        rw [hzero, zero_add] at hsum_eq
        exact hzlast_ne_tot hsum_eq
      · exfalso
        exact hnot ⟨rfl, by omega⟩
    · by_cases hj_tail : w.length - 2 ≤ j
      · by_cases hi_last : i = w.length - 1
        · have hj_eq : j = w.length - 1 := by omega
          subst hi_last hj_eq
          have hw_last : (w.take w.length).drop (w.length - 1) = [z_last] := by
            rw [List.take_length]
            have h : w = (lp ++ lz_init ++ wn' ++ [-b₀]) ++ [z_last] := by
              simp only [w, List.append_assoc]
              rfl
            have hlen1 : (lp ++ lz_init ++ wn' ++ [-b₀]).length = w.length - 1 := by
              simp only [List.length_append, List.length_singleton] at hw_len ⊢
              omega
            rw [← hlen1]
            conv_lhs => rw [h]
            rw [List.drop_append_of_le_length le_rfl, List.drop_length, List.nil_append]
          have hw_last' : (w.take ((w.length - 1) + 1)).drop (w.length - 1) = [z_last] := by
            rw [show w.length - 1 + 1 = w.length by omega]
            exact hw_last
          rw [hw_last', List.sum_singleton]
          exact hzlast_ne
        · have hi_lt_tail : i ≤ w.length - 2 := by omega
          have hpref_pos : 0 < (w.take i).sum.1 := by
            have h := hw_init_fst_pos (i - 1) (by omega)
            have htake_eq : w.take (i - 1 + 1) = w.take i := by congr 1; omega
            rwa [htake_eq] at h
          have hsum_take_fst : (w.take (j + 1)).sum.1 = 0 := by
            rcases eq_or_lt_of_le hj_tail with hj_eq | hj_gt
            · have hj1 : j + 1 = w.length - 1 := by omega
              have h : w = (lp ++ lz_init ++ wn' ++ [-b₀]) ++ [z_last] := by
                simp only [w, List.append_assoc]
                rfl
              have hlen1 : (lp ++ lz_init ++ wn' ++ [-b₀]).length = j + 1 := by
                simp only [List.length_append, List.length_singleton] at hw_len ⊢
                omega
              have htake_w : w.take (j + 1) = lp ++ lz_init ++ wn' ++ [-b₀] := by
                rw [h, List.take_append_of_le_length hlen1.symm.le,
                  List.take_of_length_le hlen1.le]
              have hw_split : (lp ++ lz_init ++ wn' ++ [-b₀]).sum + [z_last].sum = w.sum := by
                rw [← List.sum_append, ← h]
              rw [List.sum_singleton, hw_sum_eq, ← htake_w] at hw_split
              have hfst := congrArg Prod.fst hw_split
              rw [Prod.fst_add, hzlast0, add_zero] at hfst
              exact hfst.trans hS_sum_fst
            · have hj1 : j + 1 = w.length := by omega
              rw [hj1, List.take_length, hw_sum_eq]
              exact hS_sum_fst
          have hsum_split :
              (w.take i).sum + ((w.take (j + 1)).drop i).sum = (w.take (j + 1)).sum := by
            rw [← List.sum_append, show w.take i = (w.take (j + 1)).take i by
              rw [List.take_take, min_eq_left (by omega)], List.take_append_drop]
          have hfst_split := congrArg Prod.fst hsum_split
          rw [Prod.fst_add, hsum_take_fst] at hfst_split
          intro hzero
          rw [hzero, Prod.fst_zero, add_zero] at hfst_split
          omega
      · have hj_lt_mid : j < (lp ++ lz_init ++ wn').length := by
          simp only [List.length_append] at hw_len hj ⊢; omega
        have htake_eq : (w.take (j + 1)).drop i = ((lp ++ lz_init ++ wn').take (j + 1)).drop i := by
          simp only [w]
          rw [List.take_append_of_le_length (by
            simp only [List.length_append] at hj_lt_mid ⊢; omega)]
        rw [htake_eq]
        rw [List.append_assoc] at hj_lt_mid ⊢
        rw [take_drop_append lp (lz_init ++ wn') hij hj_lt_mid]
        split_ifs with hj_lt1 hi_ge1
        · have hne : (lp.take (j + 1)).drop i ≠ [] := List.ne_nil_of_length_pos (by
            rw [List.length_drop, List.length_take_of_le (by omega)]; omega)
          have hfst : 0 < ((lp.take (j + 1)).drop i).sum.1 :=
            list_sum_fst_pos hne fun a ha ↦
              hlp_pos a (List.mem_of_mem_take (List.mem_of_mem_drop ha))
          intro hzero
          have := congrArg Prod.fst hzero
          rw [Prod.fst_zero] at this
          omega
        · let r := i - lp.length
          let s := j - lp.length
          have hrs : r ≤ s := by dsimp only [r, s]; omega
          have hs_lt : s < (lz_init ++ wn').length := by
            simp only [List.length_append] at hj_lt_mid ⊢; omega
          rw [show j + 1 - lp.length = s + 1 by omega]
          rw [take_drop_append lz_init wn' hrs hs_lt]
          split_ifs with hs_lt2 hr_ge2
          · have htake_lz : lz_init.take (s + 1) = lz'.take (s + 1) := by
              rw [hlz'_eq, List.take_append_of_le_length (by omega)]
            rw [htake_lz]
            exact hlz'_sub r s hrs (by
              have hlen : lz_init.length = lz'.length - 1 := List.length_dropLast
              omega) (by
              have hlen : lz_init.length = lz'.length - 1 := List.length_dropLast
              omega)
          · have hne : (wn'.take (s + 1 - lz_init.length)).drop (r - lz_init.length) ≠ [] :=
              List.ne_nil_of_length_pos (by
                simp only [List.length_append] at hs_lt
                rw [List.length_drop, List.length_take_of_le (by omega)]; omega)
            have hfst : ((wn'.take (s + 1 - lz_init.length)).drop (r - lz_init.length)).sum.1 < 0 :=
              list_sum_fst_neg hne fun b hb ↦
                hwn'_neg b (List.mem_of_mem_take (List.mem_of_mem_drop hb))
            intro hzero
            have := congrArg Prod.fst hzero
            rw [Prod.fst_zero] at this
            omega
          · have hfst1 : (lz_init.drop r).sum.1 = 0 := by
              rw [list_sum_fst]
              apply List.sum_eq_zero
              intro z hz
              rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
              exact hinit0 x (List.mem_of_mem_drop hx)
            have hne : wn'.take (s + 1 - lz_init.length) ≠ [] := List.ne_nil_of_length_pos (by
              simp only [List.length_append] at hs_lt
              rw [List.length_take_of_le (by omega)]; omega)
            have hfst2 : (wn'.take (s + 1 - lz_init.length)).sum.1 < 0 :=
              list_sum_fst_neg hne fun b hb ↦ hwn'_neg b (List.mem_of_mem_take hb)
            intro hzero
            have hfst := congrArg Prod.fst hzero
            rw [List.sum_append, Prod.fst_add, Prod.fst_zero, hfst1, zero_add] at hfst
            omega
        · let s := j - lp.length
          have hs_lt : s < (lz_init ++ wn').length := by
            simp only [List.length_append] at hj_lt_mid ⊢; omega
          rw [show j + 1 - lp.length = s + 1 by omega]
          by_cases hs_in_init : s < lz_init.length
          · rw [List.take_append_of_le_length (by omega), List.sum_append]
            have hfst1 : 0 < (lp.drop i).sum.1 := list_drop_sum_fst_pos hlp_pos (by omega)
            have hfst2 : (lz_init.take (s + 1)).sum.1 = 0 := by
              rw [list_sum_fst]
              apply List.sum_eq_zero
              intro z hz
              rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
              exact hinit0 x (List.mem_of_mem_take hx)
            intro hzero
            have hfst := congrArg Prod.fst hzero
            rw [Prod.fst_add, hfst2, add_zero, Prod.fst_zero] at hfst
            omega
          · let s' := s - lz_init.length
            rw [List.take_append, List.take_of_length_le (by omega), List.sum_append,
              List.sum_append, hinit_sum_eq]
            have hwn_sum_eq : (wn'.take (s + 1 - lz_init.length)).sum =
                -(lq'.take (s' + 1)).sum := by
              rw [show s + 1 - lz_init.length = s' + 1 by omega]
              dsimp only [wn']
              rw [← List.map_take, list_map_neg_sum]
            rw [hwn_sum_eq]
            have h := hdisj i (by omega) s' (by
              simp only [List.length_append, wn', List.length_map] at hs_lt
              omega)
            intro hzero
            apply h
            rw [← sub_eq_zero]
            calc (lp.drop i).sum - ((lq'.take (s' + 1)).sum + z_last)
                = (lp.drop i).sum + (-z_last + -(lq'.take (s' + 1)).sum) := by abel
              _ = 0 := hzero
  · have hneg_sum_fst : (-lz.sum).1 = 0 := by
      rw [Prod.fst_neg, neg_eq_zero, list_sum_fst]
      apply List.sum_eq_zero
      intro z hz
      rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
      exact (hZ0 x ((hlz_mem x).mp hx)).1
    obtain ⟨lp, lq', hlp_perm, hlq'_perm, hdisj⟩ := has_mid (-lz.sum) hneg_sum_fst
    let wn' := lq'.map (-·)
    let w := lp ++ lz ++ wn' ++ [-b₀]
    have hlp_nd : lp.Nodup := hlp_perm.nodup_iff.mpr P.nodup_toList
    have hwn'_nd : wn'.Nodup :=
      (hlq'_perm.nodup_iff.mpr Q'.nodup_toList).map (fun _ _ h ↦ neg_inj.mp h)
    have hw_nd : w.Nodup := by
      have h1 : (lp ++ lz).Nodup := by
        refine List.nodup_append.mpr ⟨hlp_nd, hlz_nd, fun x hx y hy hxy ↦ ?_⟩
        subst hxy
        exact hPZ_disj x (Finset.mem_toList.mp (hlp_perm.mem_iff.mp hx))
          (hZ0 x ((hlz_mem x).mp hy)).1
      have h2 : (lp ++ lz ++ wn').Nodup := by
        refine List.nodup_append.mpr ⟨h1, hwn'_nd, fun x hx y hy hxy ↦ ?_⟩
        subst hxy
        rcases List.mem_map.mp hy with ⟨q, hq, rfl⟩
        have hqQ := Finset.mem_of_mem_erase (Finset.mem_toList.mp (hlq'_perm.mem_iff.mp hq))
        rcases List.mem_append.mp hx with hx1 | hx2
        · exact hPQ_disj (-q) (Finset.mem_toList.mp (hlp_perm.mem_iff.mp hx1)) (by simpa using hqQ)
        · exact hQZ_disj (-q) (by simpa using hqQ) (hZ0 (-q) ((hlz_mem (-q)).mp hx2)).1
      refine List.nodup_append.mpr ⟨h2, List.nodup_singleton _, fun x hx y hy hxy ↦ ?_⟩
      rw [List.mem_singleton] at hy
      subst hxy hy
      rcases List.mem_append.mp hx with hx1 | hx2
      · rcases List.mem_append.mp hx1 with hx11 | hx12
        · exact hPQ_disj (-b₀) (Finset.mem_toList.mp (hlp_perm.mem_iff.mp hx11))
            (by simpa using hb₀Q)
        · exact hQZ_disj (-b₀) (by simpa using hb₀Q) (hZ0 (-b₀) ((hlz_mem (-b₀)).mp hx12)).1
      · rcases List.mem_map.mp hx2 with ⟨q, hq, hqb⟩
        exact (Finset.mem_erase.mp (Finset.mem_toList.mp (hlq'_perm.mem_iff.mp hq))).1
          (neg_inj.mp hqb)
    have hw_mem : ∀ x, x ∈ w ↔ x ∈ S := fun x ↦ by
      rw [hS_part' x]
      simp only [w, wn', List.mem_append, List.mem_map, List.mem_singleton, hlz_mem,
        hlp_perm.mem_iff, hlq'_perm.mem_iff, Finset.mem_toList, Finset.mem_erase, Q']
      constructor
      · rintro (((h | h) | ⟨q, ⟨_, hq⟩, rfl⟩) | rfl)
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr (by simpa using hq))
        · exact Or.inr (Or.inr (by simpa using hb₀Q))
      · rintro (h | h | h)
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inl (Or.inl (Or.inl h))
        · by_cases hxb : -x = b₀
          · exact Or.inr (neg_eq_iff_eq_neg.mp hxb)
          · exact Or.inl (Or.inr ⟨-x, ⟨hxb, h⟩, neg_neg x⟩)
    have hlp_pos : ∀ a ∈ lp, (0 : ℤ) < a.1 := fun a ha ↦
      hPpos a (Finset.mem_toList.mp (hlp_perm.mem_iff.mp ha))
    have hwn'_neg : ∀ b ∈ wn', b.1 < (0 : ℤ) := fun b hb ↦ by
      rcases List.mem_map.mp hb with ⟨q, hq, rfl⟩
      have hq_pos := hQpos q (Finset.mem_of_mem_erase
        (Finset.mem_toList.mp (hlq'_perm.mem_iff.mp hq)))
      simp only [Prod.fst_neg]
      omega
    have hw_sum_fst : w.sum.1 = 0 := by
      have hw_perm : w.Perm S.toList :=
        (List.perm_ext_iff_of_nodup hw_nd S.nodup_toList).mpr fun x ↦ by
          simp [hw_mem]
      rw [hw_perm.sum_eq, Finset.sum_toList]
      exact hS_sum_fst
    have hlp_sum_fst : lp.sum.1 = (∑ a ∈ P, a).1 := by rw [hlp_perm.sum_eq, Finset.sum_toList]
    have hlz_sum_fst : lz.sum.1 = 0 := by
      rw [list_sum_fst]
      apply List.sum_eq_zero
      intro z hz
      rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
      exact (hZ0 x ((hlz_mem x).mp hx)).1
    have hw_len : w.length = lp.length + lz.length + wn'.length + 1 := by
      simp [w, List.length_append, Nat.add_assoc]
    have hw_init_fst_pos : ∀ k, k + 1 < w.length → 0 < (w.take (k + 1)).sum.1 := by
      intro k hk
      have hk_le : k + 1 ≤ (lp ++ lz ++ wn').length := by
        simp only [List.length_append] at hw_len ⊢; omega
      have htake_eq : w.take (k + 1) = (lp ++ lz ++ wn').take (k + 1) := by
        simp only [w]
        exact List.take_append_of_le_length hk_le
      rw [htake_eq]
      by_cases hk1 : k < lp.length
      · rw [List.append_assoc, List.take_append_of_le_length (by omega)]
        exact list_take_succ_sum_fst_pos hlp_pos hk1
      · by_cases hk2 : k < lp.length + lz.length
        · rw [List.take_append_of_le_length (by simp [List.length_append]; omega),
            List.take_append, List.take_of_length_le (by omega), List.sum_append, Prod.fst_add,
            hlp_sum_fst]
          have h0 : (lz.take (k + 1 - lp.length)).sum.1 = 0 := by
            rw [list_sum_fst]
            apply List.sum_eq_zero
            intro z hz
            rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
            exact (hZ0 x ((hlz_mem x).mp (List.mem_of_mem_take hx))).1
          rw [h0, ← hlp_sum_fst, add_zero]
          exact list_sum_fst_pos (by
            intro h
            have := Finset.toList_eq_nil.mp (List.perm_nil.mp (h ▸ hlp_perm.symm))
            exact hPne.ne_empty this) hlp_pos
        · rw [List.take_append, List.take_of_length_le (by simp [List.length_append]; omega),
            List.sum_append, List.sum_append, Prod.fst_add, Prod.fst_add, hlp_sum_fst,
            hlz_sum_fst, add_zero, List.length_append]
          have h1 : (wn'.take (k + 1 - (lp.length + lz.length))).sum =
              -(lq'.take (k + 1 - (lp.length + lz.length))).sum := by
            dsimp only [wn']
            rw [← List.map_take, list_map_neg_sum]
          rw [h1, Prod.fst_neg]
          have hle := list_take_sum_fst_le
            (fun b hb ↦ hQpos b (Finset.mem_of_mem_erase
              (Finset.mem_toList.mp (hlq'_perm.mem_iff.mp hb))))
            (k + 1 - (lp.length + lz.length))
          rw [hlq'_perm.sum_eq, Finset.sum_toList] at hle
          omega
    refine isAddSubsetSequenceable_of_list S w hw_nd hw_mem fun i j hij hj hnot ↦ ?_
    by_cases hi0 : i = 0
    · subst hi0
      rw [List.drop_zero]
      have hj_lt : j + 1 < w.length := by omega
      have hfst := hw_init_fst_pos j hj_lt
      intro hzero
      have := congrArg Prod.fst hzero
      rw [Prod.fst_zero] at this
      omega
    · by_cases hj_last : j + 1 = w.length
      · have hsum_split : (w.take i).sum + ((w.take (j + 1)).drop i).sum = w.sum := by
          rw [hj_last, List.take_length, ← List.sum_append, List.take_append_drop]
        have hfst_split := congrArg Prod.fst hsum_split
        rw [Prod.fst_add, hw_sum_fst] at hfst_split
        have hpref_pos : 0 < (w.take i).sum.1 := by
          have h := hw_init_fst_pos (i - 1) (by omega)
          have heq_take : w.take (i - 1 + 1) = w.take i := by congr 1; omega
          rwa [heq_take] at h
        intro hzero
        rw [hzero, Prod.fst_zero, add_zero] at hfst_split
        omega
      · have hj_lt_mid : j < (lp ++ lz ++ wn').length := by
          simp only [List.length_append] at hw_len hj ⊢; omega
        have htake_eq : (w.take (j + 1)).drop i = ((lp ++ lz ++ wn').take (j + 1)).drop i := by
          simp only [w]
          rw [List.take_append_of_le_length (by
            simp only [List.length_append] at hj_lt_mid ⊢; omega)]
        rw [htake_eq]
        rw [List.append_assoc] at hj_lt_mid ⊢
        rw [take_drop_append lp (lz ++ wn') hij hj_lt_mid]
        split_ifs with hj_lt1 hi_ge1
        · have hne : (lp.take (j + 1)).drop i ≠ [] := List.ne_nil_of_length_pos (by
            rw [List.length_drop, List.length_take_of_le (by omega)]; omega)
          have hfst : 0 < ((lp.take (j + 1)).drop i).sum.1 :=
            list_sum_fst_pos hne fun a ha ↦
              hlp_pos a (List.mem_of_mem_take (List.mem_of_mem_drop ha))
          intro hzero
          have := congrArg Prod.fst hzero
          rw [Prod.fst_zero] at this
          omega
        · let r := i - lp.length
          let s := j - lp.length
          have hrs : r ≤ s := by dsimp only [r, s]; omega
          have hs_lt : s < (lz ++ wn').length := by
            simp only [List.length_append] at hj_lt_mid ⊢; omega
          rw [show j + 1 - lp.length = s + 1 by omega]
          rw [take_drop_append lz wn' hrs hs_lt]
          split_ifs with hs_lt2 hr_ge2
          · by_cases hfull : r = 0 ∧ s + 1 = lz.length
            · rcases hfull with ⟨hr_eq, hs_eq⟩
              rw [hr_eq, hs_eq, List.take_length, List.drop_zero]
              exact hlz_sum
            · exact hlz_sub r s hrs hs_lt2 hfull
          · have hne : (wn'.take (s + 1 - lz.length)).drop (r - lz.length) ≠ [] :=
              List.ne_nil_of_length_pos (by
                simp only [List.length_append] at hs_lt
                rw [List.length_drop, List.length_take_of_le (by omega)]; omega)
            have hfst : ((wn'.take (s + 1 - lz.length)).drop (r - lz.length)).sum.1 < 0 :=
              list_sum_fst_neg hne fun b hb ↦
                hwn'_neg b (List.mem_of_mem_take (List.mem_of_mem_drop hb))
            intro hzero
            have := congrArg Prod.fst hzero
            rw [Prod.fst_zero] at this
            omega
          · have hfst1 : (lz.drop r).sum.1 = 0 := by
              rw [list_sum_fst]
              apply List.sum_eq_zero
              intro z hz
              rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
              exact (hZ0 x ((hlz_mem x).mp (List.mem_of_mem_drop hx))).1
            have hne : wn'.take (s + 1 - lz.length) ≠ [] := List.ne_nil_of_length_pos (by
              simp only [List.length_append] at hs_lt
              rw [List.length_take_of_le (by omega)]; omega)
            have hfst2 : (wn'.take (s + 1 - lz.length)).sum.1 < 0 :=
              list_sum_fst_neg hne fun b hb ↦ hwn'_neg b (List.mem_of_mem_take hb)
            intro hzero
            have hfst := congrArg Prod.fst hzero
            rw [List.sum_append, Prod.fst_add, Prod.fst_zero, hfst1, zero_add] at hfst
            omega
        · let s := j - lp.length
          have hs_lt : s < (lz ++ wn').length := by
            simp only [List.length_append] at hj_lt_mid ⊢; omega
          rw [show j + 1 - lp.length = s + 1 by omega]
          by_cases hs_in_init : s < lz.length
          · rw [List.take_append_of_le_length (by omega), List.sum_append]
            have hfst1 : 0 < (lp.drop i).sum.1 := list_drop_sum_fst_pos hlp_pos (by omega)
            have hfst2 : (lz.take (s + 1)).sum.1 = 0 := by
              rw [list_sum_fst]
              apply List.sum_eq_zero
              intro z hz
              rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
              exact (hZ0 x ((hlz_mem x).mp (List.mem_of_mem_take hx))).1
            intro hzero
            have hfst := congrArg Prod.fst hzero
            rw [Prod.fst_add, hfst2, add_zero, Prod.fst_zero] at hfst
            omega
          · let s' := s - lz.length
            rw [List.take_append, List.take_of_length_le (by omega), List.sum_append,
              List.sum_append]
            have hwn_sum_eq : (wn'.take (s + 1 - lz.length)).sum = -(lq'.take (s' + 1)).sum := by
              rw [show s + 1 - lz.length = s' + 1 by omega]
              dsimp only [wn']
              rw [← List.map_take, list_map_neg_sum]
            rw [hwn_sum_eq]
            have h := hdisj i (by omega) s' (by
              simp only [List.length_append, wn', List.length_map] at hs_lt
              omega)
            intro hzero
            apply h
            rw [← sub_eq_zero]
            calc (lp.drop i).sum - ((lq'.take (s' + 1)).sum + (-lz.sum))
                = (lp.drop i).sum + (lz.sum + -(lq'.take (s' + 1)).sum) := by abel
              _ = 0 := hzero

private lemma isAddSubsetSequenceable_int_prod_of_sum_ne_zero {H : Type u} [AddCommGroup H]
    (hH : GrahamSubsetConjectureFor H) (S : Finset (ℤ × H))
    (h0 : (0 : ℤ × H) ∉ S) (_hsum : ∑ x ∈ S, x ≠ 0) :
    IsAddSubsetSequenceable (S : Set (ℤ × H)) := by
  classical
  let Z := S.filter (fun x : ℤ × H ↦ x.1 = 0)
  let P := S.filter (fun x : ℤ × H ↦ 0 < x.1)
  let N := S.filter (fun x : ℤ × H ↦ x.1 < 0)
  let Q := N.image (-·)
  have hPpos : ∀ a ∈ P, (0 : ℤ) < a.1 := fun a ha ↦ (Finset.mem_filter.mp ha).2
  have hQpos : ∀ b ∈ Q, (0 : ℤ) < b.1 := fun b hb ↦ by
    rcases Finset.mem_image.mp hb with ⟨x, hx, rfl⟩
    have hx_neg := (Finset.mem_filter.mp hx).2
    simp only [Prod.fst_neg]
    omega
  have hS_part : ∀ x, x ∈ S ↔ x.1 = 0 ∧ x ∈ S ∨ x ∈ P ∨ -x ∈ Q := fun x ↦ by
    simp only [P, Q, N, Finset.mem_filter, Finset.mem_image]
    constructor
    · intro hx
      rcases lt_trichotomy x.1 0 with hlt | heq | hgt
      · exact Or.inr (Or.inr ⟨x, ⟨hx, hlt⟩, rfl⟩)
      · exact Or.inl ⟨heq, hx⟩
      · exact Or.inr (Or.inl ⟨hx, hgt⟩)
    · rintro (⟨_, hx⟩ | ⟨hx, _⟩ | ⟨y, ⟨hy, _⟩, hyx⟩)
      · exact hx
      · exact hx
      · exact (neg_inj.mp hyx) ▸ hy
  have hPZ_disj : ∀ x, x ∈ P → x.1 ≠ 0 := fun x hx h ↦ by
    have := hPpos x hx; omega
  have hQZ_disj : ∀ x, -x ∈ Q → x.1 ≠ 0 := fun x hx h ↦ by
    have := hQpos (-x) hx
    simp only [Prod.fst_neg] at this
    omega
  have hPQ_disj : ∀ x, x ∈ P → -x ∉ Q := fun x hxP hxQ ↦ by
    have h1 := hPpos x hxP
    have h2 := hQpos (-x) hxQ
    simp only [Prod.fst_neg] at h2
    omega
  by_cases hPe : P = ∅
  · by_cases hQe : Q = ∅
    · have hNe : N = ∅ := Finset.image_eq_empty.mp hQe
      have hSZ : S = Z := by
        ext x
        simp only [Z, Finset.mem_filter, iff_self_and]
        intro hxS
        rcases lt_trichotomy x.1 0 with hlt | heq | hgt
        · have : x ∈ N := Finset.mem_filter.mpr ⟨hxS, hlt⟩
          simp [hNe] at this
        · exact heq
        · have : x ∈ P := Finset.mem_filter.mpr ⟨hxS, hgt⟩
          simp [hPe] at this
      by_cases hZe : Z = ∅
      · rw [hSZ, hZe, Finset.coe_empty]
        exact isAddSubsetSequenceable_empty
      · have hZne : Z.Nonempty := Finset.nonempty_iff_ne_empty.mpr hZe
        have hZ0 : ∀ z ∈ Z, z.1 = 0 ∧ z ≠ 0 := fun z hz ↦
          ⟨(Finset.mem_filter.mp hz).2, fun h ↦ h0 (h ▸ (Finset.mem_filter.mp hz).1)⟩
        obtain ⟨lz, hlz_nd, hlz_mem, hlz_sub⟩ := exists_sequencing_list_of_graham hH Z hZne hZ0
        refine isAddSubsetSequenceable_of_list S lz hlz_nd (fun x ↦ by rw [hlz_mem, ← hSZ])
          fun i j hij hj hnot ↦ ?_
        exact hlz_sub i j hij hj hnot
    · refine isAddSubsetSequenceable_of_neg_image S ?_
      let S' := S.image (-·)
      have h0' : (0 : ℤ × H) ∉ S' := fun h ↦ by
        rcases Finset.mem_image.mp h with ⟨x, hx, hx0⟩
        exact h0 ((neg_eq_zero.mp hx0) ▸ hx)
      have hQne : Q.Nonempty := Finset.nonempty_iff_ne_empty.mpr hQe
      have hP' : (S'.filter (fun x : ℤ × H ↦ 0 < x.1)).Nonempty := by
        obtain ⟨b, hbQ⟩ := hQne
        rcases Finset.mem_image.mp hbQ with ⟨y, hyN, rfl⟩
        exact ⟨-y, Finset.mem_filter.mpr
          ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mp hyN).1, hQpos (-y) hbQ⟩⟩
      have hN' : S'.filter (fun x : ℤ × H ↦ x.1 < 0) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxS', hx_neg⟩
        rcases Finset.mem_image.mp hxS' with ⟨y, hyS, rfl⟩
        have hy_pos : 0 < y.1 := by simp only [Prod.fst_neg] at hx_neg; omega
        have : y ∈ P := Finset.mem_filter.mpr ⟨hyS, hy_pos⟩
        simp [hPe] at this
      exact isAddSubsetSequenceable_int_prod_of_nonempty_pos_only hH S' h0' hP' hN'
  · have hPne : P.Nonempty := Finset.nonempty_iff_ne_empty.mpr hPe
    by_cases hQe : Q = ∅
    · have hNe : N = ∅ := Finset.image_eq_empty.mp hQe
      exact isAddSubsetSequenceable_int_prod_of_nonempty_pos_only hH S h0 hPne hNe
    · have hQne : Q.Nonempty := Finset.nonempty_iff_ne_empty.mpr hQe
      rcases lt_trichotomy (∑ b ∈ Q, b).1 (∑ a ∈ P, a).1 with hlt | heq | hgt
      · exact isAddSubsetSequenceable_int_prod_of_strict_sum_fst hH S h0 P Q hPne hQne hPpos hQpos
          hlt hS_part hPZ_disj hQZ_disj hPQ_disj
      · exact isAddSubsetSequenceable_int_prod_of_eq_sum_fst hH S h0 P Q hPne hQne hPpos
          hQpos heq hS_part hPZ_disj hQZ_disj hPQ_disj
      · refine isAddSubsetSequenceable_of_neg_image S ?_
        let S' := S.image (-·)
        have h0' : (0 : ℤ × H) ∉ S' := fun h ↦ by
          rcases Finset.mem_image.mp h with ⟨x, hx, hx0⟩
          exact h0 ((neg_eq_zero.mp hx0) ▸ hx)
        have hS'_part : ∀ x, x ∈ S' ↔ x.1 = 0 ∧ x ∈ S' ∨ x ∈ Q ∨ -x ∈ P := fun x ↦ by
          have h := hS_part (-x)
          simp only [S', Finset.mem_image, neg_neg, Prod.fst_neg, neg_eq_zero] at h ⊢
          constructor
          · rintro ⟨y, hyS, rfl⟩
            rcases (hS_part y).mp hyS with ⟨hy0, hyS'⟩ | hyP | hyQ
            · exact Or.inl ⟨by simp [hy0], ⟨y, hyS', rfl⟩⟩
            · exact Or.inr (Or.inr (by simpa using hyP))
            · exact Or.inr (Or.inl hyQ)
          · rintro (⟨_, ⟨y, hyS, rfl⟩⟩ | hxQ | hnxP)
            · exact ⟨y, hyS, rfl⟩
            · exact ⟨-x, (hS_part (-x)).mpr (Or.inr (Or.inr (by simpa using hxQ))), neg_neg x⟩
            · exact ⟨-x, (hS_part (-x)).mpr (Or.inr (Or.inl hnxP)), neg_neg x⟩
        exact isAddSubsetSequenceable_int_prod_of_strict_sum_fst hH S' h0' Q P hQne hPne hQpos
          hPpos hgt hS'_part (fun x hxQ h0x ↦ hQZ_disj (-x) (by simpa using hxQ) (by simp [h0x]))
          (fun x hnxP h0x ↦ hPZ_disj (-x) hnxP (by simp [h0x]))
          (fun x hxQ hnxP ↦ hPQ_disj (-x) hnxP (by simpa using hxQ))

end MainProof

/-- For any abelian group `H : Type u` satisfying `GrahamSubsetConjectureFor H`, every `0`-free
finite subset `S ⊆ ℤ × H` is additively subset-sequenceable. -/
theorem isAddSubsetSequenceable_int_prod_of_grahamSubsetConjectureFor
    {H : Type u} [AddCommGroup H] (hH : GrahamSubsetConjectureFor H)
    (S : Finset (ℤ × H)) (h0 : (0 : ℤ × H) ∉ S) :
    IsAddSubsetSequenceable (S : Set (ℤ × H)) := by
  classical
  by_cases hS : S = ∅
  · subst hS
    simp only [Finset.coe_empty]
    exact isAddSubsetSequenceable_empty
  have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
  by_cases hsum : ∑ x ∈ S, x = 0
  · obtain ⟨x₀, hx₀⟩ := hSne
    have hx₀_ne : x₀ ≠ 0 := fun h ↦ h0 (h ▸ hx₀)
    let S' := S.erase x₀
    have h0' : (0 : ℤ × H) ∉ S' := fun h ↦ h0 (Finset.mem_of_mem_erase h)
    have hS'sum : ∑ x ∈ S', x = -x₀ := by
      have hsum' := Finset.add_sum_erase S id hx₀
      simp only [id_eq] at hsum'
      change x₀ + ∑ x ∈ S', x = ∑ x ∈ S, x at hsum'
      exact eq_neg_of_add_eq_zero_right (hsum'.trans hsum)
    have hS'ne0 : ∑ x ∈ S', x ≠ 0 := by
      rw [hS'sum, neg_ne_zero]
      exact hx₀_ne
    obtain ⟨n, a, ha⟩ := isAddSubsetSequenceable_int_prod_of_sum_ne_zero hH S' h0' hS'ne0
    let b : Fin (n + 1) → ℤ × H := Fin.snoc a x₀
    have hb_inj : Function.Injective b := by
      intro i j hij
      revert hij
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · intro _; rfl
      · intro h
        exfalso
        have hmem : a j' ∈ S' := Finset.mem_coe.mp (ha.range_eq ▸ ⟨j', rfl⟩)
        have hxa : x₀ = a j' := by simpa [b] using h
        exact (Finset.mem_erase.mp hmem).1 hxa.symm
      · intro h
        exfalso
        have hmem : a i' ∈ S' := Finset.mem_coe.mp (ha.range_eq ▸ ⟨i', rfl⟩)
        have hax : a i' = x₀ := by simpa [b] using h
        exact (Finset.mem_erase.mp hmem).1 hax
      · intro h
        have heq : a i' = a j' := by simpa [b] using h
        rw [ha.injective heq]
    have hb_rng : Set.range b = (S : Set (ℤ × H)) := by
      rw [Fin.range_snoc, ha.range_eq]
      ext x
      simp [S', hx₀]
    have ha_sum_univ : ∑ k : Fin n, a k = ∑ x ∈ S', x := by
      let e : Fin n ≃ S' :=
        Equiv.ofBijective (fun k ↦ ⟨a k, Finset.mem_coe.mp (ha.range_eq ▸ ⟨k, rfl⟩)⟩)
          ⟨fun i j hij ↦ ha.injective (congrArg Subtype.val hij), fun ⟨x, hx⟩ ↦ by
            have hx' : x ∈ Set.range a := ha.range_eq ▸ hx
            obtain ⟨k, rfl⟩ := hx'
            exact ⟨k, rfl⟩⟩
      rw [← Finset.sum_coe_sort S']
      exact Fintype.sum_equiv e _ (fun s ↦ (s : ℤ × H)) (fun _ ↦ rfl)
    have hb_sum_univ : ∑ k : Fin (n + 1), b k = 0 := by
      rw [Fin.sum_univ_castSucc]
      have hcast : ∀ k : Fin n, b k.castSucc = a k := fun k ↦
        Fin.snoc_castSucc (α := fun _ ↦ ℤ × H) x₀ a k
      simp_rw [hcast]
      have hlast : b (Fin.last n) = x₀ := Fin.snoc_last (α := fun _ ↦ ℤ × H) x₀ a
      rw [hlast, ha_sum_univ, hS'sum, neg_add_cancel]
    have ha_sub := (isAddSubsetSequencing_iff_forall_subinterval_sum_ne_zero a).mp
      ⟨ha.partialSum_injective, fun i hi ↦ ha.partialSum_ne_zero hi⟩
    refine ⟨n + 1, b, hb_inj, hb_rng, ?_⟩
    refine (isAddSubsetSequencing_iff_forall_subinterval_sum_ne_zero b).mpr
      fun i j hij hnot ↦ ?_
    by_cases hj_lt : j.1 < n
    · let i' : Fin n := ⟨i.1, by omega⟩
      let j' : Fin n := ⟨j.1, hj_lt⟩
      have hsum_eq : ∑ k ∈ Finset.Icc i j, b k = ∑ k ∈ Finset.Icc i' j', a k := by
        refine Finset.sum_bij' (fun k hk ↦ ⟨k.1, by
            have := (Finset.mem_Icc.mp hk).2; omega⟩)
          (fun m _ ↦ m.castSucc) ?_ ?_ ?_ ?_ ?_
        · intro k hk
          simp only [Finset.mem_Icc, Fin.le_def] at hk ⊢
          exact hk
        · intro m hm
          simp only [Finset.mem_Icc, Fin.le_def] at hm ⊢
          exact hm
        · intro k _; exact Fin.ext rfl
        · intro m _; exact Fin.ext rfl
        · intro k hk
          have hk_lt : k.1 < n := by
            have := (Finset.mem_Icc.mp hk).2; omega
          change b (Fin.castSucc ⟨k.1, hk_lt⟩) = a ⟨k.1, hk_lt⟩
          exact Fin.snoc_castSucc (α := fun _ ↦ ℤ × H) x₀ a ⟨k.1, hk_lt⟩
      rw [hsum_eq]
      by_cases hfull : i'.1 = 0 ∧ j'.1 + 1 = n
      · have huniv : Finset.Icc i' j' = Finset.univ := by
          ext m
          simp only [Finset.mem_Icc, Fin.le_def, Finset.mem_univ, iff_true]
          omega
        rw [huniv, ha_sum_univ]
        exact hS'ne0
      · exact ha_sub i' j' hij hfull
    · have hj_eq_n : j.1 = n := by
        have := j.2
        omega
      have hj_last : j = Fin.last n := Fin.ext hj_eq_n
      have hi_pos : 0 < i.1 := by
        by_contra h0i
        exact hnot ⟨by omega, by omega⟩
      by_cases hi_last : i.1 = n
      · have hil : i = Fin.last n := Fin.ext hi_last
        subst hil hj_last
        simp [b, Fin.snoc_last, hx₀_ne]
      · have hi_lt : i.1 < n := by omega
        let z₀ : Fin n := ⟨0, by omega⟩
        let z₀' : Fin (n + 1) := ⟨0, Nat.succ_pos n⟩
        let p : Fin n := ⟨i.1 - 1, by omega⟩
        let p' : Fin (n + 1) := ⟨i.1 - 1, by omega⟩
        have huniv_split : Finset.Icc z₀' p' ∪ Finset.Icc i j = Finset.univ := by
          ext m
          simp only [Finset.mem_union, Finset.mem_Icc, Fin.le_def, Fin.val_last,
            Finset.mem_univ, iff_true, z₀', p', hj_last]
          omega
        have hdisj_split : Disjoint (Finset.Icc z₀' p') (Finset.Icc i j) := by
          rw [Finset.disjoint_left]
          intro m hm1 hm2
          simp only [Finset.mem_Icc, Fin.le_def, p'] at hm1 hm2
          omega
        have hsum_add : ∑ k ∈ Finset.Icc z₀' p', b k + ∑ k ∈ Finset.Icc i j, b k = 0 := by
          rw [← Finset.sum_union hdisj_split, huniv_split, hb_sum_univ]
        have hpref_eq : ∑ k ∈ Finset.Icc z₀' p', b k =
            ∑ k ∈ Finset.Icc z₀ p, a k := by
          refine Finset.sum_bij' (fun k hk ↦ ⟨k.1, by
              have := (Finset.mem_Icc.mp hk).2; simp only [Fin.le_def, p'] at this; omega⟩)
            (fun m _ ↦ m.castSucc) ?_ ?_ ?_ ?_ ?_
          · intro k hk
            simp only [Finset.mem_Icc, Fin.le_def, z₀, z₀'] at hk ⊢
            exact hk
          · intro m hm
            simp only [Finset.mem_Icc, Fin.le_def, z₀, z₀'] at hm ⊢
            exact hm
          · intro k _; exact Fin.ext rfl
          · intro m _; exact Fin.ext rfl
          · intro k hk
            have hk_lt : k.1 < n := by
              have := (Finset.mem_Icc.mp hk).2; simp only [Fin.le_def, p'] at this; omega
            change b (Fin.castSucc ⟨k.1, hk_lt⟩) = a ⟨k.1, hk_lt⟩
            exact Fin.snoc_castSucc (α := fun _ ↦ ℤ × H) x₀ a ⟨k.1, hk_lt⟩
        have hp_ne : ∑ k ∈ Finset.Icc z₀ p, a k ≠ 0 := by
          refine ha_sub z₀ p (by simp [Fin.le_def, z₀]) ?_
          simp [z₀, p]
          omega
        intro hzero
        rw [hzero, add_zero, hpref_eq] at hsum_add
        exact hp_ne hsum_add
  · exact isAddSubsetSequenceable_int_prod_of_sum_ne_zero hH S h0 hsum

/-- Unconditional proof of Kravitz's product-by-`ℤ` theorem (`arXiv:2407.01835`) under standard
Lean axioms: for any abelian group `H : Type u`, `GrahamSubsetConjectureFor H` implies
`GrahamSubsetConjectureFor (ℤ × H)`. -/
theorem kravitzProdIntSequencingHypothesis :
    AddCommGroup.KravitzProdIntSequencingHypothesis.{u} :=
  AddCommGroup.kravitzProdIntSequencingHypothesis_iff.mpr
    fun _ _ hH S h0 ↦ isAddSubsetSequenceable_int_prod_of_grahamSubsetConjectureFor hH S h0

end Papers.arxiv_2407_15785
