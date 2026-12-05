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

public import Papers.arxiv_2407_15785.SemidirectZigzag

import Mathlib.Tactic.Linarith

/-!
# Subset Sequenceability of `ℤ ⋊[φ] H` under Property `(*)`

Formalization of Theorem 3.3 (Costa–Della Fiore, Section 3): if `H` is an abelian group
satisfying `GrahamSubsetConjectureFor H` and `φ : Multiplicative H →* MulAut (Multiplicative ℤ)`
satisfies Property `(*)` (`HasSignAction φ`), then every finite subset
`S ⊆ ((Multiplicative ℤ) ⋊[φ] (Multiplicative H)) \ {1}` is subset-sequenceable assuming
`AddCommGroup.KravitzProdIntSequencingHypothesis` for the unflipped (`F = ∅`) case, and
unconditionally under standard Lean axioms whenever `S` contains at least one flipping element
(`φ x.right ≠ 1`).
-/

public section

namespace Papers.arxiv_2407_15785

open Multiplicative (toAdd ofAdd)

universe u

section MainCases
variable {H : Type*} [AddCommGroup H] {φ : Multiplicative H →* MulAut (Multiplicative ℤ)}

private lemma exists_zigzag_tail_seq (hφ : HasSignAction φ) (hH : GrahamSubsetConjectureFor H)
    (F : Finset (Sdp φ)) (hF : F.Nonempty) (hF_flip : ∀ x ∈ F, φ x.right ≠ 1) :
    ∃ (y₀ : Sdp φ) (Y_seq : List (Sdp φ)), y₀ ∈ F ∧
      toAdd y₀.left = toAdd (zigzagSeq F ⟨0, hF.card_pos⟩).left ∧ Y_seq.length = F.card - 1 ∧
      (y₀ :: Y_seq).Perm F.toList ∧ (∀ k (hk : k < Y_seq.length) (hk' : k + 1 < F.card),
        toAdd Y_seq[k].left = toAdd (zigzagSeq F ⟨k + 1, hk'⟩).left) ∧
      (∀ i j : ℕ, i ≤ j → j < Y_seq.length →
        listSign φ (subList Y_seq i j) = 1 → (subList Y_seq i j).prod ≠ 1) := by
  classical
  let ℓ₁ := zigzagPrefixLen F hF; have hℓ₁_pos := zigzagPrefixLen_pos F hF
  have hℓ₁_le := zigzagPrefixLen_le F hF; let T := zigzagPrefixFinset F hF
  obtain ⟨hT_card, hT_sub, hT_c, hT_inj⟩ := zigzagPrefixFinset_spec F hF
  obtain ⟨y₀, hy₀, hsum⟩ : ∃ y₀ ∈ T, (1 < ℓ₁ → ∑ x ∈ T.erase y₀, toAdd x.right ≠ 0) := by
    by_cases h1 : ℓ₁ = 1
    · exact ⟨zigzagSeq F ⟨0, hF.card_pos⟩,
        zigzagSeq_zero_mem_zigzagPrefixFinset F hF, fun h ↦ absurd h1 h.ne'⟩
    · obtain ⟨y₀, hy₀, hs⟩ :=
        exists_erase_sum_ne_zero T (by rw [show T.card = ℓ₁ from hT_card]; omega) hT_inj
      exact ⟨y₀, hy₀, fun _ ↦ hs⟩
  obtain ⟨F₁_seq, hF₁_perm, hF₁_sub⟩ := exists_list_of_injOn_right hH (T.erase y₀)
    (fun x hx h0 ↦ hF_flip x (hT_sub (Finset.mem_of_mem_erase hx))
      (by rw [right_eq_one_of_toAdd_eq_zero h0, map_one]))
    (hT_inj.mono (Finset.erase_subset y₀ T))
  have hF₁_len : F₁_seq.length = ℓ₁ - 1 := by
    rw [hF₁_perm.length_eq, Finset.length_toList, Finset.card_erase_of_mem hy₀, hT_card]
  let Y_tail := zigzagTail F hF; let Y_seq := F₁_seq ++ Y_tail
  have hY_seq_len : Y_seq.length = F.card - 1 := by
    rw [List.length_append, hF₁_len, zigzagTail_length]; omega
  have hperm : (y₀ :: Y_seq).Perm F.toList :=
    (((hF₁_perm.cons y₀).trans (perm_toList_erase hy₀)).append (.refl Y_tail)).trans
      (zigzagPrefixFinset_append_zigzagTail_perm F hF)
  have hY_seq_align : ∀ k (hk : k < Y_seq.length) (hk' : k + 1 < F.card),
      toAdd Y_seq[k].left = toAdd (zigzagSeq F ⟨k + 1, hk'⟩).left := fun k hk hk' ↦ by
    by_cases hk1 : k < F₁_seq.length
    · rw [List.getElem_append_left hk1, hT_c _ (Finset.mem_of_mem_erase
        (Finset.mem_toList.mp (hF₁_perm.mem_iff.mp (List.getElem_mem hk1))))]
      exact (zigzagPrefixLen_eq_prefix F hF (by omega)).symm
    · rw [List.getElem_append_right (by omega), zigzagTail_getElem]
      exact congrArg (fun idx ↦ toAdd (zigzagSeq F idx).left) (Fin.ext (by dsimp; omega))
  refine ⟨y₀, Y_seq, hT_sub hy₀, hT_c y₀ hy₀, hY_seq_len, hperm, hY_seq_align, ?_⟩
  intro i j hij hj hs; let sub := subList Y_seq i j
  by_cases hj1 : j < F₁_seq.length
  · refine prod_ne_one_of_toAdd_right_ne_zero ?_; change toAdd sub.prod.right ≠ 0
    rw [show sub = subList F₁_seq i j from subList_append_left F₁_seq Y_tail hj1]
    by_cases hfull : i = 0 ∧ j + 1 = F₁_seq.length
    · rw [subList_def, hfull.1, hfull.2, List.take_length, List.drop_zero,
        toAdd_prod_right_eq_finset_sum hF₁_perm]
      exact hsum (by omega)
    · exact hF₁_sub i j hij hj1 hfull
  · refine prod_ne_one_of_toAdd_left_ne_zero ?_
    have hsub_len : sub.length = j + 1 - i := subList_length hj
    have hsub_F : ∀ x ∈ sub, φ x.right ≠ 1 := fun x hx ↦
      hF_flip x (Finset.mem_toList.mp (hperm.mem_iff.mp (List.mem_cons_of_mem y₀ (subList_mem hx))))
    have := even_length_of_listSign_eq_one hsub_F hs
    exact (zigzag_aligned_prod_left hφ F hF sub (i + 1) (by omega) hsub_F hs fun k hk ↦ by
      rw [subList_getElem hj hk, hY_seq_align (i + k) (by omega) (by omega)]
      exact congrArg (fun idx ↦ toAdd (zigzagSeq F idx).left) (Fin.ext (by dsimp; omega))).2.2
      (by omega) (by omega)

private lemma case1_nonconst (hφ : HasSignAction φ) (hH : GrahamSubsetConjectureFor H)
    (S : Finset (Sdp φ)) (hS : S.Nonempty) (hS_flip : ∀ x ∈ S, φ x.right ≠ 1)
    (hne_last : toAdd (zigzagSeq S ⟨S.card - 1, Nat.sub_lt hS.card_pos one_pos⟩).left ≠
      toAdd (zigzagSeq S ⟨0, hS.card_pos⟩).left) : IsSubsetSequenceable (S : Set (Sdp φ)) := by
  classical
  obtain ⟨y₀, Y_seq, _, hy₀c, hY_seq_len, hperm, hY_seq_align, hY_sub⟩ :=
    exists_zigzag_tail_seq hφ hH S hS hS_flip
  let L := Y_seq ++ [y₀]; have hL_perm : L.Perm S.toList :=
    (List.perm_append_singleton y₀ Y_seq).trans hperm
  have hL_len : L.length = S.card := by rw [hL_perm.length_eq, Finset.length_toList]
  have hL_mem : ∀ x, x ∈ L ↔ x ∈ S := fun x ↦ hL_perm.mem_iff.trans Finset.mem_toList
  refine isSubsetSequenceable_of_nodup_list L (hL_perm.nodup_iff.mpr S.nodup_toList) hL_mem
    fun i j hij hj hnot ↦ ?_
  rw [hL_len] at hj hnot; let sub := subList L i j
  have hsub_len : sub.length = j + 1 - i := subList_length (hL_len.symm ▸ hj)
  have hsub_F : ∀ x ∈ sub, φ x.right ≠ 1 := fun x hx ↦ hS_flip x ((hL_mem x).mp (subList_mem hx))
  by_cases hpar : sub.length % 2 = 1
  · exact prod_ne_one_of_listSign_eq_neg_one hφ (listSign_odd_eq_neg_one hsub_F hpar)
  have hs_pos : listSign φ sub = 1 := by
    rw [listSign_eq_of_forall_ne_one hsub_F, show sub.length =
      2 * (sub.length / 2) by omega, pow_mul]; norm_num
  by_cases hj_last : j < S.card - 1
  · have hsub_eq : sub = subList Y_seq i j := subList_append_left Y_seq [y₀] (by omega)
    change sub.prod ≠ 1; rw [hsub_eq]
    exact hY_sub i j hij (by omega) (by rw [← hsub_eq]; exact hs_pos)
  · have hi_pos : 1 ≤ i := by by_contra h0; exact hnot ⟨by omega, by omega⟩
    refine prod_ne_one_of_toAdd_left_ne_zero ?_
    let c := toAdd (zigzagSeq S ⟨0, hS.card_pos⟩).left
    let g : ℕ → ℤ := fun k ↦ if hk : k + 1 < S.card then toAdd (zigzagSeq S ⟨k + 1, hk⟩).left else c
    obtain ⟨_, halt⟩ := list_prod_flip_even_eq_altPairs hφ g i (sub.length / 2) sub (by omega)
      hsub_F fun k hk ↦ by
        rw [subList_getElem (hL_len.symm ▸ hj) hk]; dsimp [g]; split_ifs with hk1
        · rw [List.getElem_append_left (by omega)]; exact hY_seq_align (i + k) (by omega) hk1
        · have hkeq : i + k = Y_seq.length := by omega
          rw [List.getElem_append_right (by omega)]; simp [hkeq, hy₀c, c]
    have hneg : altPairs (fun k ↦ -g k) i (sub.length / 2) = -altPairs g i (sub.length / 2) :=
      altPairs_neg g i (sub.length / 2)
    have hnz := altPairs_ne_zero_of_zigzag (f := fun k ↦ -g k) (c := -c) (N := S.card) (a := i)
      (m := sub.length / 2)
      (fun k _ hk2 ↦ by dsimp [g]; split_ifs with hk1 <;>
        [exact neg_le_neg (zigzagSeq_zero_le_odd S hS (j := ⟨k + 1, hk1⟩) (by dsimp; omega));
         exact le_rfl])
      (fun k _ hk2 ↦ by dsimp [g]; split_ifs with hk1 <;>
        [exact neg_le_neg (zigzagSeq_even_le_zero S hS (i := ⟨k + 1, hk1⟩) (by dsimp; omega));
         exact le_rfl])
      (by omega) ⟨S.card - 2, by omega, by omega, fun heq ↦ hne_last <| by
        have hk1 : S.card - 2 + 1 < S.card := by omega
        dsimp [g] at heq; rw [dite_eq_left hk1] at heq
        have hidx : (⟨S.card - 1, Nat.sub_lt hS.card_pos one_pos⟩ : Fin S.card) =
            ⟨S.card - 2 + 1, hk1⟩ := Fin.ext (by dsimp; omega)
        exact (congrArg (fun idx ↦ toAdd (zigzagSeq S idx).left) hidx).trans (neg_inj.mp heq)⟩
    rw [halt]; omega

private lemma case1_all_flip (hφ : HasSignAction φ) (hH : GrahamSubsetConjectureFor H)
    (S : Finset (Sdp φ)) (hS : S.Nonempty) (hS_flip : ∀ x ∈ S, φ x.right ≠ 1) :
    IsSubsetSequenceable (S : Set (Sdp φ)) := by
  classical
  by_cases hconst : ∃ c : ℤ, ∀ x ∈ S, toAdd x.left = c
  · rcases hconst with ⟨c, hc⟩
    exact isSubsetSequenceable_of_injOn_right hH S
      (fun x hx h0 ↦ hS_flip x hx (by rw [right_eq_one_of_toAdd_eq_zero h0, map_one]))
      ((Finset.union_empty S) ▸ injOn_toAdd_right_union (c₂ := 0)
        (fun x hx ↦ ⟨hS_flip x hx, hc x hx⟩) fun _ hx ↦ False.elim (Finset.notMem_empty _ hx))
  · rcases zigzagSeq_last_ne_zero_or_negLeft S hS hconst with hpos | hneg
    · exact case1_nonconst hφ hH S hS hS_flip hpos
    · exact isSubsetSequenceable_of_negLeftAut S
        (case1_nonconst hφ hH (S.image (negLeftAut φ)) (hS.image _) (fun x hx ↦ by
          rcases Finset.mem_image.mp hx with ⟨y, hy,
            rfl⟩; rw [negLeftAut_right]; exact hS_flip y hy) hneg)

private lemma case2_no_pn (hφ : HasSignAction φ) (hH : GrahamSubsetConjectureFor H)
    (S : Finset (Sdp φ)) (h1 : (1 : Sdp φ) ∉ S) (F Z : Finset (Sdp φ))
    (hF : F.Nonempty) (hZ : Z.Nonempty) (hF_def : ∀ x ∈ F, φ x.right ≠ 1)
    (hZ_def : ∀ x ∈ Z, φ x.right = 1 ∧ toAdd x.left = 0)
    (hS_part : ∀ x, x ∈ S ↔ x ∈ F ∨ x ∈ Z) : IsSubsetSequenceable (S : Set (Sdp φ)) := by
  classical
  have hS_0 : ∀ x ∈ S, toAdd x.right ≠ 0 := fun x hx hr0 ↦ by
    have hr1 := right_eq_one_of_toAdd_eq_zero hr0
    rcases (hS_part x).mp hx with hxF | hxZ
    · exact hF_def x hxF (by rw [hr1, map_one])
    · exact h1 ((SemidirectProduct.ext (toAdd.injective (by
        rw [SemidirectProduct.one_left, toAdd_one]; exact (hZ_def x hxZ).2)) hr1 : x = 1) ▸ hx)
  have hdisj : Disjoint F Z :=
    Finset.disjoint_left.mpr fun x hxF hxZ ↦ hF_def x hxF (hZ_def x hxZ).1
  by_cases hconst : ∃ c : ℤ, ∀ x ∈ F, toAdd x.left = c
  · rcases hconst with ⟨c, hc⟩
    rw [show S = F ∪ Z from Finset.ext fun x ↦ by rw [Finset.mem_union, hS_part]]
    exact isSubsetSequenceable_of_injOn_right hH (F ∪ Z)
      (fun x hx ↦ hS_0 x ((hS_part x).mpr (Finset.mem_union.mp hx)))
      (injOn_toAdd_right_union (fun x hx ↦ ⟨hF_def x hx, hc x hx⟩) hZ_def)
  let ℓ₁ := zigzagPrefixLen F hF; have hℓ₁_pos := zigzagPrefixLen_pos F hF
  have hℓ₁_lt := zigzagPrefixLen_lt_of_nonconst F hF hconst; let F₁ := zigzagPrefixFinset F hF
  obtain ⟨hF₁_card, hF₁_sub, hF₁_c, _⟩ := zigzagPrefixFinset_spec F hF
  have hF₁_disj : Disjoint F₁ Z :=
    Finset.disjoint_left.mpr fun x hx1 hx2 ↦ Finset.disjoint_left.mp hdisj (hF₁_sub hx1) hx2
  let splitZ := F₁.card % 2 = 0 ∧ ∑ x ∈ F₁ ∪ Z, toAdd x.right = 0
  let z₀ := hZ.choose; have hz₀Z : z₀ ∈ Z := hZ.choose_spec
  let Z₁ := if splitZ then Z.erase z₀ else Z
  let Z_tail : List (Sdp φ) := if splitZ then [z₀] else []
  have hZ₁_sub : Z₁ ⊆ Z := by dsimp [Z₁]; split_ifs <;> simp [Finset.erase_subset]
  have hFZ_sub : F₁ ∪ Z₁ ⊆ S := fun x hx ↦
    (hS_part x).mpr ((Finset.mem_union.mp hx).imp (fun h ↦ hF₁_sub h) fun h ↦ hZ₁_sub h)
  have hFZ_inj := injOn_toAdd_right_union
    (fun x hx ↦ ⟨hF_def x (hF₁_sub hx), hF₁_c x hx⟩) (fun x hx ↦ hZ_def x (hZ₁_sub hx))
  obtain ⟨C, hC_perm, hC_sub⟩ :=
    exists_list_of_injOn_right hH (F₁ ∪ Z₁) (fun x hx ↦ hS_0 x (hFZ_sub hx)) hFZ_inj
  have hC_nd : C.Nodup := hC_perm.nodup_iff.mpr (F₁ ∪ Z₁).nodup_toList
  have hC_mem : ∀ x, x ∈ C ↔ x ∈ F₁ ∪ Z₁ := fun x ↦ hC_perm.mem_iff.trans Finset.mem_toList
  let pF : Sdp φ → Bool := fun x ↦ decide (φ x.right ≠ 1)
  have hpF : ∀ x, pF x = true ↔ φ x.right ≠ 1 := fun _ ↦ decide_eq_true_iff
  have hfm : ∀ x, x ∈ C.filter pF ↔ x ∈ F₁ := fun x ↦ by
    simp only [List.mem_filter, hpF, hC_mem, Finset.mem_union]
    exact ⟨fun ⟨h, hn⟩ ↦ h.elim id fun hZ ↦ absurd (hZ_def x (hZ₁_sub hZ)).1 hn,
      fun h ↦ ⟨.inl h, hF_def x (hF₁_sub h)⟩⟩
  have hC_ne : C.prod ≠ 1 := by
    by_cases hpar : F₁.card % 2 = 0
    · refine prod_ne_one_of_toAdd_right_ne_zero ?_; rw [toAdd_prod_right_eq_finset_sum hC_perm]
      by_cases hsum : ∑ x ∈ F₁ ∪ Z, toAdd x.right = 0
      · have hsp : splitZ := ⟨hpar, hsum⟩
        have hadd := Finset.add_sum_erase Z (fun x ↦ toAdd x.right) hz₀Z
        rw [Finset.sum_union hF₁_disj] at hsum; simp only [Z₁, hsp, ↓reduceIte]
        intro hz; rw [Finset.sum_union (hF₁_disj.mono_right (Finset.erase_subset z₀ Z))] at hz
        have h0 : toAdd z₀.right +
            (∑ x ∈ F₁, toAdd x.right + ∑ x ∈ Z.erase z₀, toAdd x.right) = 0 := by
          rw [add_left_comm, hadd, hsum]
        rw [hz, add_zero] at h0; exact hS_0 z₀ ((hS_part z₀).mpr (.inr hz₀Z)) h0
      · simp only [Z₁, show ¬splitZ from fun h ↦ hsum h.2, ↓reduceIte]; exact hsum
    · refine prod_ne_one_of_listSign_eq_neg_one hφ ?_
      rw [← (filter_pred_sign_and_left hφ pF hpF).1]
      have hperm := (List.perm_ext_iff_of_nodup (hC_nd.filter _) F₁.nodup_toList).mpr
        fun x ↦ by rw [hfm, Finset.mem_toList]
      exact listSign_odd_eq_neg_one (fun x hx ↦ hF_def x (hF₁_sub ((hfm x).mp hx)))
        (by rw [hperm.length_eq, Finset.length_toList]; omega)
  let Y_tail := zigzagTail F hF
  have hY_len : Y_tail.length = F.card - ℓ₁ := zigzagTail_length F hF
  let L := C ++ Y_tail ++ Z_tail
  have hL_perm : L.Perm (F.toList ++ Z.toList) := by
    have hZ_p : (Z₁.toList ++ Z_tail).Perm Z.toList := by
      by_cases hsp : splitZ
      · simp only [Z₁, Z_tail, hsp, ↓reduceIte]
        exact (List.perm_append_singleton z₀ _).trans (perm_toList_erase hz₀Z)
      · simp [Z₁, Z_tail, hsp]
    have hsh : ((F₁.toList ++ Z₁.toList) ++ Y_tail ++ Z_tail).Perm
        ((F₁.toList ++ Y_tail) ++ (Z₁.toList ++ Z_tail)) :=
      List.perm_iff_count.mpr fun _ ↦ by simp only [List.count_append]; omega
    exact (((hC_perm.trans (perm_toList_union (hF₁_disj.mono_right hZ₁_sub))).append
      (.refl _)).append (.refl _)).trans
      (hsh.trans ((zigzagPrefixFinset_append_zigzagTail_perm F hF).append hZ_p))
  have hL_nd : L.Nodup := hL_perm.nodup_iff.mpr ((perm_toList_union hdisj).symm.nodup_iff.mpr
    (F ∪ Z).nodup_toList)
  have hL_mem : ∀ x, x ∈ L ↔ x ∈ S := fun x ↦ by
    rw [hL_perm.mem_iff, List.mem_append, Finset.mem_toList, Finset.mem_toList, hS_part]
  refine isSubsetSequenceable_of_nodup_list L hL_nd hL_mem fun i j hij hj _ ↦ ?_
  let sub := subList L i j
  by_cases hs1 : listSign φ sub = -1; · exact prod_ne_one_of_listSign_eq_neg_one hφ hs1
  have hs_pos : listSign φ sub = 1 := (listSign_eq_one_or_neg_one sub).resolve_right hs1
  by_cases hjC : j < C.length
  · have hsub_eq : sub = subList C i j := by
      dsimp only [sub, L]; rw [List.append_assoc, subList_append_left C (Y_tail ++ Z_tail) hjC]
    change sub.prod ≠ 1; rw [hsub_eq]
    by_cases hfull : i = 0 ∧ j + 1 = C.length
    · rw [subList_def, hfull.1, hfull.2, List.take_length, List.drop_zero]; exact hC_ne
    · exact prod_ne_one_of_toAdd_right_ne_zero (hC_sub i j hij hjC hfull)
  by_cases hiY : C.length + Y_tail.length ≤ i
  · have hZ_len_le1 : Z_tail.length ≤ 1 := by dsimp [Z_tail]; split_ifs <;> simp
    have hL_len : L.length = C.length + Y_tail.length + Z_tail.length := by
      simp [L, List.length_append, Nat.add_assoc]
    have hi_eq : i = j := by omega
    have hsub_eq : sub = [L[j]'hj] := by subst hi_eq; exact subList_singleton L hj
    change sub.prod ≠ 1; rw [hsub_eq, List.prod_singleton]
    exact fun h_eq1 ↦ h1 (h_eq1 ▸ (hL_mem _).mp (List.getElem_mem hj))
  refine prod_ne_one_of_toAdd_left_ne_zero ?_
  rw [← (filter_pred_sign_and_left hφ pF hpF).2 fun x hx hφ1 ↦
    ((hS_part x).mp ((hL_mem x).mp (subList_mem hx))).elim
      (fun hxF ↦ absurd hφ1 (hF_def x hxF)) fun hxZ ↦ (hZ_def x hxZ).2]
  let C_pre := if i < C.length then (C.drop i).filter pF else []
  let j_Y := min j (C.length + Y_tail.length - 1) - C.length; let i_Y := i - C.length
  let Y_mid := subList Y_tail i_Y j_Y; let rhs := C_pre ++ Y_mid
  have hrhs_eq : sub.filter pF = rhs := subList_filter_append3 C Y_tail Z_tail pF
    (fun x hx ↦ (hpF x).mpr (hF_def _ (mem_zigzagTail hx)))
    (fun x hx ↦ Bool.eq_false_iff.mpr fun ht ↦ by
      have hxz : x = z₀ := by dsimp [Z_tail] at hx; split_ifs at hx <;> simp_all
      exact (hpF x).mp ht (hxz ▸ (hZ_def z₀ hz₀Z).1)) (by rw [hY_len]; omega) hij (by omega)
    (by omega)
  change toAdd (sub.filter pF).prod.left ≠ 0; rw [hrhs_eq]
  have hCpre_F₁ : ∀ x ∈ C_pre, x ∈ F₁ := fun x hx ↦ by
    dsimp [C_pre] at hx; split_ifs at hx
    · have hx' := List.mem_filter.mp hx
      exact (hfm x).mp (List.mem_filter.mpr ⟨List.mem_of_mem_drop hx'.1, hx'.2⟩)
    · simp at hx
  have hrhs_flip : ∀ x ∈ rhs, φ x.right ≠ 1 := fun x hx ↦ (List.mem_append.mp hx).elim
    (fun h1' ↦ hF_def x (hF₁_sub (hCpre_F₁ x h1'))) fun h2' ↦
      hF_def _ (mem_zigzagTail (subList_mem h2'))
  have hrhs_sign : listSign φ rhs = 1 := by
    rw [← hrhs_eq, (filter_pred_sign_and_left hφ pF hpF).1, hs_pos]
  have hCpre_nd : C_pre.Nodup := by
    dsimp [C_pre]
    split_ifs <;> [exact List.Nodup.filter _ (List.Pairwise.drop hC_nd); exact .nil]
  have hCpre_len : C_pre.length ≤ ℓ₁ := by
    rw [← List.toFinset_card_of_nodup hCpre_nd, ← show F₁.card = ℓ₁ from hF₁_card]
    exact Finset.card_le_card fun x hx ↦ hCpre_F₁ x (List.mem_toFinset.mp hx)
  have hjY_lt : j_Y < Y_tail.length := by dsimp [j_Y]; omega
  have hY_mid_len : Y_mid.length = j_Y + 1 - i_Y := subList_length hjY_lt
  have hCpre0 : ¬i < C.length → C_pre.length = 0 := fun h ↦ by simp [C_pre, h]
  let a_start := if i < C.length then ℓ₁ - C_pre.length else ℓ₁ + i_Y
  have ha_end : a_start + rhs.length = ℓ₁ + j_Y + 1 := by
    have hlen_rhs : rhs.length = C_pre.length + (j_Y + 1 - i_Y) := by
      dsimp only [rhs]; rw [List.length_append, hY_mid_len]
    rw [hlen_rhs]; dsimp only [a_start, i_Y, j_Y]
    split_ifs with hiC <;> [omega; (rw [hCpre0 hiC]; omega)]
  have hrhs_align : ∀ k (hk : k < rhs.length),
      toAdd rhs[k].left = toAdd (zigzagSeq F ⟨a_start + k, by omega⟩).left := fun k hk ↦ by
    by_cases hkC : k < C_pre.length
    · have hiC : i < C.length := by by_contra h; simp [C_pre, h] at hkC
      rw [List.getElem_append_left hkC, hF₁_c _ (hCpre_F₁ _ (List.getElem_mem hkC))]
      exact (zigzagPrefixLen_eq_prefix F hF (by simp only [a_start, hiC, ↓reduceIte]; omega)).symm
    · rw [List.getElem_append_right (Nat.le_of_not_lt hkC)]
      have hkY : k - C_pre.length < Y_mid.length := by
        dsimp only [rhs] at hk; rw [List.length_append] at hk; omega
      rw [subList_getElem hjY_lt hkY, zigzagTail_getElem]
      refine congrArg (fun idx ↦ toAdd (zigzagSeq F idx).left) (Fin.ext ?_)
      dsimp only [a_start, i_Y]; split_ifs with hiC <;> [omega; (rw [hCpre0 hiC]; omega)]
  have := even_length_of_listSign_eq_one hrhs_flip hrhs_sign
  have : 0 < rhs.length := by dsimp only [rhs]; rw [List.length_append, hY_mid_len]; omega
  exact (zigzag_aligned_prod_left hφ F hF rhs a_start (by omega) hrhs_flip hrhs_sign
    hrhs_align).2.2 (by omega) (by omega)

private lemma case3_pos_nonempty (hφ : HasSignAction φ) (hH : GrahamSubsetConjectureFor H)
    (S : Finset (Sdp φ)) (h1 : (1 : Sdp φ) ∉ S) (Z N P F : Finset (Sdp φ))
    (hP : P.Nonempty) (hF : F.Nonempty) (hZ_def : ∀ x ∈ Z, φ x.right = 1 ∧ toAdd x.left = 0)
    (hN_def : ∀ x ∈ N, φ x.right = 1 ∧ toAdd x.left < 0)
    (hP_def : ∀ x ∈ P, φ x.right = 1 ∧ 0 < toAdd x.left) (hF_def : ∀ x ∈ F, φ x.right ≠ 1)
    (hS_part : ∀ x, x ∈ S ↔ x ∈ Z ∨ x ∈ N ∨ x ∈ P ∨ x ∈ F) :
    IsSubsetSequenceable (S : Set (Sdp φ)) := by
  classical
  obtain ⟨y₀, Y_seq, hy₀F, hy₀c, hY_seq_len, hy_perm, hY_seq_align, hY_sub⟩ :=
    exists_zigzag_tail_seq hφ hH F hF hF_def
  have hZ_0 : ∀ x ∈ Z, toAdd x.right ≠ 0 := fun x hx hr0 ↦ h1 ((SemidirectProduct.ext
    (toAdd.injective (by simpa using (hZ_def x hx).2)) (right_eq_one_of_toAdd_eq_zero hr0) :
      x = 1) ▸ (hS_part x).mpr (.inl hx))
  let splitZ := Z.Nonempty ∧ ∑ x ∈ Z, toAdd x.right = 0
  let Z₁ := if h : splitZ then Z.erase h.1.choose else Z
  let gTail : List (Sdp φ) := if h : splitZ then [h.1.choose] else []
  have hZ₁_sub_Z : Z₁ ⊆ Z := by dsimp [Z₁]; split_ifs <;> simp [Finset.erase_subset]
  have hZ₁_inj := (Finset.empty_union Z₁) ▸ injOn_toAdd_right_union (c₁ := 0)
    (fun _ hx ↦ False.elim (Finset.notMem_empty _ hx)) fun x hx ↦ hZ_def x (hZ₁_sub_Z hx)
  obtain ⟨z₁seq, hz₁_p, hz₁_sub⟩ :=
    exists_list_of_injOn_right hH Z₁ (fun x hx ↦ hZ_0 x (hZ₁_sub_Z hx)) hZ₁_inj
  have hz₁_full (i j : ℕ) (hij : i ≤ j) (hj : j < z₁seq.length) :
      toAdd (subList z₁seq i j).prod.right ≠ 0 := by
    by_cases hfull : i = 0 ∧ j + 1 = z₁seq.length
    · rw [subList_def, hfull.1, hfull.2, List.take_length, List.drop_zero,
        toAdd_prod_right_eq_finset_sum hz₁_p]
      by_cases hsp : splitZ
      · simp only [Z₁, hsp, ↓reduceDIte]; intro h0
        have hadd := Finset.add_sum_erase Z (fun x ↦ toAdd x.right) hsp.1.choose_spec
        rw [h0, add_zero] at hadd; exact hZ_0 _ hsp.1.choose_spec (hadd.trans hsp.2)
      · simp only [Z₁, hsp, ↓reduceDIte]
        have hne : Z.Nonempty := Finset.card_pos.mp (by
          have := hz₁_p.length_eq
          simp only [Z₁, hsp, ↓reduceDIte, Finset.length_toList] at this; omega)
        exact fun h0 ↦ hsp ⟨hne, h0⟩
    · exact hz₁_sub i j hij hj hfull
  have hz_perm : (z₁seq ++ gTail).Perm Z.toList := by
    by_cases hsp : splitZ
    · simp only [Z₁, gTail, hsp, ↓reduceDIte] at hz₁_p ⊢
      exact (List.perm_append_singleton hsp.1.choose _).trans
        ((hz₁_p.cons _).trans (perm_toList_erase hsp.1.choose_spec))
    · simp only [Z₁, gTail, hsp, ↓reduceDIte, List.append_nil] at hz₁_p ⊢; exact hz₁_p
  let N_list := N.toList; let P_list := P.toList; let B₄ := gTail ++ P_list
  have hP_pos : 0 < P_list.length := List.length_pos_of_ne_nil fun hn ↦ by
    obtain ⟨p, hp⟩ := hP; have := Finset.mem_toList.mpr hp; simp [P_list, hn] at this
  have hB₄_pos : 0 < B₄.length := by simp [B₄]; omega
  let L := (z₁seq ++ N_list) ++ [y₀] ++ B₄ ++ Y_seq
  have hL_perm : L.Perm S.toList := by
    have hZN : Disjoint Z N := Finset.disjoint_left.mpr fun a h1' h2' ↦ by
      have := (hZ_def a h1').2; have := (hN_def a h2').2; omega
    have hZNP : Disjoint (Z ∪ N) P := Finset.disjoint_left.mpr fun a h1' h2' ↦ by
      rcases Finset.mem_union.mp h1' with h | h <;>
        [have := (hZ_def a h).2; have := (hN_def a h).2] <;> have := (hP_def a h2').2 <;> omega
    have hZNPF : Disjoint (Z ∪ N ∪ P) F := Finset.disjoint_left.mpr fun a h1' h2' ↦ by
      simp only [Finset.mem_union] at h1'
      rcases h1' with (h | h) | h <;> [exact hF_def a h2' (hZ_def a h).1;
        exact hF_def a h2' (hN_def a h).1; exact hF_def a h2' (hP_def a h).1]
    have hS_eq : Z ∪ N ∪ P ∪ F = S :=
      Finset.ext fun x ↦ by simp only [Finset.mem_union, hS_part, or_assoc]
    have hsh : L.Perm ((z₁seq ++ gTail) ++ N_list ++ P_list ++ (y₀ :: Y_seq)) :=
      List.perm_iff_count.mpr fun _ ↦ by
        dsimp only [L, B₄]; simp only [List.count_append, List.count_cons, List.count_nil]; omega
    have hU : (Z.toList ++ N.toList ++ P.toList ++ F.toList).Perm S.toList := by
      rw [← hS_eq]
      exact ((((perm_toList_union hZN).symm.append (.refl _)).trans
        (perm_toList_union hZNP).symm).append (.refl _)).trans (perm_toList_union hZNPF).symm
    exact (hsh.trans (((hz_perm.append (.refl _)).append (.refl _)).append hy_perm)).trans hU
  have hL_nd : L.Nodup := hL_perm.nodup_iff.mpr S.nodup_toList
  have hL_mem : ∀ x, x ∈ L ↔ x ∈ S := fun x ↦ hL_perm.mem_iff.trans Finset.mem_toList
  have hZN_prop : ∀ x ∈ z₁seq ++ N_list, φ x.right = 1 ∧ toAdd x.left ≤ 0 := fun x hx ↦
    (List.mem_append.mp hx).elim
      (fun h' ↦ have hZ := Finset.mem_toList.mp (hz_perm.mem_iff.mp (List.mem_append_left _ h'));
        ⟨(hZ_def x hZ).1, (hZ_def x hZ).2.le⟩)
      (fun h' ↦ have hN := Finset.mem_toList.mp h'; ⟨(hN_def x hN).1, (hN_def x hN).2.le⟩)
  have hB₄_prop : ∀ x ∈ B₄, φ x.right = 1 ∧ 0 ≤ toAdd x.left := fun x hx ↦
    (List.mem_append.mp hx).elim
      (fun h' ↦ have hZ := Finset.mem_toList.mp (hz_perm.mem_iff.mp (List.mem_append_right _ h'));
        ⟨(hZ_def x hZ).1, (hZ_def x hZ).2.ge⟩)
      (fun h' ↦ have hP' := Finset.mem_toList.mp h'; ⟨(hP_def x hP').1, (hP_def x hP').2.le⟩)
  have hB₄_suf_pos : ∀ k < B₄.length, 0 < toAdd (B₄.drop k).prod.left := fun k hk ↦ by
    refine toAdd_prod_left_pos_of_forall hφ (fun x hx ↦ hB₄_prop x (List.mem_of_mem_drop hx)) ?_
    have hgl : B₄[B₄.length - 1]'(by omega) ∈ B₄.drop k := by
      have : B₄[B₄.length - 1]'(by omega) = (B₄.drop k)[B₄.length - 1 - k]'(by simp; omega) := by
        rw [List.getElem_drop]; congr 1; omega
      rw [this]; exact List.getElem_mem _
    refine ⟨_, hgl, ?_⟩; rw [List.getElem_append_right (by simp [B₄]; omega)]
    exact (hP_def _ (Finset.mem_toList.mp (List.getElem_mem _))).2
  refine isSubsetSequenceable_of_nodup_list L hL_nd hL_mem fun i j hij hj _ ↦ ?_
  let sub := subList L i j
  by_cases hs1 : listSign φ sub = -1; · exact prod_ne_one_of_listSign_eq_neg_one hφ hs1
  have hs_pos : listSign φ sub = 1 := (listSign_eq_one_or_neg_one sub).resolve_right hs1
  let c₁ := z₁seq.length; let c₂ := c₁ + N_list.length; let c₃ := c₂ + 1; let c₄ := c₃ + B₄.length
  have hc₂ : (z₁seq ++ N_list).length = c₂ := List.length_append
  have hc₃ : ((z₁seq ++ N_list) ++ [y₀]).length = c₃ := by
    simp only [List.length_append, List.length_singleton, hc₂, c₃]
  have hc₄ : (z₁seq ++ N_list ++ [y₀] ++ B₄).length = c₄ := by
    simp only [List.length_append, hc₃, c₄]
  have hL_assoc : L = (z₁seq ++ N_list ++ [y₀] ++ B₄) ++ Y_seq := rfl
  have hL_len : L.length = c₄ + Y_seq.length := by rw [hL_assoc, List.length_append, hc₄]
  by_cases hj2 : j < c₂
  · have hsub_eq : sub = subList (z₁seq ++ N_list) i j := by
      dsimp only [sub, L]; rw [List.append_assoc, List.append_assoc]
      exact subList_append_left (z₁seq ++ N_list) _ (hc₂.symm ▸ hj2)
    by_cases hj1 : j < c₁
    · refine prod_ne_one_of_toAdd_right_ne_zero ?_; change toAdd sub.prod.right ≠ 0
      rw [hsub_eq, subList_append_left z₁seq N_list hj1]; exact hz₁_full i j hij hj1
    · refine prod_ne_one_of_toAdd_left_ne_zero (ne_of_lt ?_); change toAdd sub.prod.left < 0
      rw [hsub_eq]
      refine (toAdd_prod_left_le_of_forall hφ fun x hx ↦ hZN_prop x (subList_mem hx)).2
        ⟨_, getElem_mem_subList (z₁seq ++ N_list) hij (le_refl j) (hc₂.symm ▸ hj2), ?_⟩
      rw [List.getElem_append_right (Nat.le_of_not_lt hj1)]
      exact (hN_def _ (Finset.mem_toList.mp (List.getElem_mem _))).2
  have hy0 : listSign φ [y₀] = -1 := by
    rw [listSign_cons, signCoeff_of_ne_one (hF_def y₀ hy₀F), listSign_nil, mul_one]
  by_cases hj4 : j < c₄
  · have hL_sub4 : sub = subList (((z₁seq ++ N_list) ++ [y₀]) ++ B₄) i j :=
      subList_append_left _ Y_seq (hc₄.symm ▸ hj4)
    by_cases hi2 : i ≤ c₂
    · exfalso
      have hsub_eq : sub = (z₁seq ++ N_list).drop i ++ [y₀] ++ B₄.take (j + 1 - c₃) := by
        rw [hL_sub4, subList_def, List.take_append, List.take_of_length_le (by rw [hc₃]; omega),
          List.drop_append_of_le_length (by rw [hc₃]; omega),
          List.drop_append_of_le_length (hc₂ ▸ hi2), hc₃, List.append_assoc]
      rw [hsub_eq, listSign_append, listSign_append, listSign_eq_one_of_forall_eq_one (fun x hx ↦
          (hZN_prop x (List.mem_of_mem_drop hx)).1), hy0, listSign_eq_one_of_forall_eq_one
          fun x hx ↦ (hB₄_prop x (List.mem_of_mem_take hx)).1] at hs_pos
      omega
    · have hsub_eq : sub = subList B₄ (i - c₃) (j - c₃) := by
        rw [hL_sub4, subList_append_right _ B₄ (hc₃.symm ▸ by omega) (by omega), hc₃]
      by_cases hij_eq : i = j
      · have hsub_sing : sub = [B₄[i - c₃]'(by omega)] := by
          subst hij_eq; rw [hsub_eq, subList_singleton B₄ (by omega)]
        change sub.prod ≠ 1; rw [hsub_sing, List.prod_singleton]
        exact fun h_eq1 ↦ h1 (h_eq1 ▸ (hL_mem _).mp
          (List.mem_append_left _ (List.mem_append_right _ (List.getElem_mem _))))
      · refine prod_ne_one_of_toAdd_left_ne_zero (ne_of_gt ?_)
        change 0 < toAdd sub.prod.left; rw [hsub_eq]
        refine toAdd_prod_left_pos_of_forall hφ (fun x hx ↦ hB₄_prop x (subList_mem hx))
          ⟨_, getElem_mem_subList B₄ (by omega) (le_refl (j - c₃)) (by omega), ?_⟩
        have hgTail_le : gTail.length ≤ 1 := by dsimp [gTail]; split_ifs <;> simp
        rw [List.getElem_append_right (by omega)]
        exact (hP_def _ (Finset.mem_toList.mp (List.getElem_mem _))).2
  have hjL : j - c₄ < Y_seq.length := by rw [hL_len] at hj; omega
  have hjF : j - c₄ < F.card - 1 := hY_seq_len ▸ hjL
  have hY_mem_F : ∀ x ∈ Y_seq, x ∈ F := fun x hx ↦
    Finset.mem_toList.mp (hy_perm.mem_iff.mp (List.mem_cons_of_mem y₀ hx))
  let Y_pref := Y_seq.take (j - c₄ + 1)
  have hYp_len : Y_pref.length = j - c₄ + 1 := List.length_take_of_le (by omega)
  have hYp_align : ∀ k (hk : k < Y_pref.length),
      toAdd Y_pref[k].left = toAdd (zigzagSeq F ⟨k + 1, by omega⟩).left := fun k hk ↦ by
    rw [List.getElem_take]
    exact (hY_seq_align k (by omega) (by omega)).trans
      (congrArg (fun idx ↦ toAdd (zigzagSeq F idx).left) (Fin.ext rfl))
  by_cases hi2 : i ≤ c₂
  · refine prod_ne_one_of_toAdd_left_ne_zero ?_; let pre := (z₁seq ++ N_list).drop i
    have hsub_eq : sub = pre ++ [y₀] ++ B₄ ++ Y_pref := by
      dsimp [sub]; rw [hL_assoc, subList_append_cross _ Y_seq (hc₄.symm ▸ by omega)
        (hc₄.symm ▸ by omega), hc₄, List.drop_append_of_le_length (by rw [hc₃]; omega),
        List.drop_append_of_le_length (hc₂ ▸ hi2)]
    have hs_pre := listSign_eq_one_of_forall_eq_one (l := pre)
      fun x hx ↦ (hZN_prop x (List.mem_of_mem_drop hx)).1
    have hs_B₄ := listSign_eq_one_of_forall_eq_one fun x hx ↦ (hB₄_prop x hx).1
    have hs_Y : listSign φ Y_pref = -1 := by
      rw [hsub_eq, listSign_append, listSign_append, listSign_append, hs_pre, hy0, hs_B₄]
        at hs_pos
      linarith
    have hY_nonpos : toAdd (y₀ :: Y_pref).prod.left ≤ 0 :=
      (zigzag_aligned_prod_left hφ F hF (y₀ :: Y_pref) 0 (by simp [hYp_len]; omega)
        (fun x hx ↦ (List.mem_cons.mp hx).elim (· ▸ hF_def y₀ hy₀F)
          fun h ↦ hF_def x (hY_mem_F x (List.mem_of_mem_take h)))
        (by rw [listSign_cons, signCoeff_of_ne_one (hF_def y₀ hy₀F), hs_Y]; ring)
        fun k hk ↦ by
          rcases k with _ | k
          · simp [hy₀c]
          · exact (hYp_align k (by simpa using hk)).trans
              (congrArg (fun idx ↦ toAdd (zigzagSeq F idx).left) (Fin.ext (by dsimp; omega)))).1
        rfl
    have hY_exp : toAdd (y₀ :: Y_pref).prod.left = toAdd y₀.left - toAdd Y_pref.prod.left := by
      rw [toAdd_prod_left_cons hφ, signCoeff_of_ne_one (hF_def y₀ hy₀F)]; ring
    have hpre_nonpos := (toAdd_prod_left_le_of_forall hφ (l := pre)
      fun x hx ↦ hZN_prop x (List.mem_of_mem_drop hx)).1
    have hB₄_pos' : 0 < toAdd B₄.prod.left := by simpa using hB₄_suf_pos 0 hB₄_pos
    have hsub_val : toAdd sub.prod.left =
        toAdd pre.prod.left - toAdd B₄.prod.left + toAdd (y₀ :: Y_pref).prod.left := by
      rw [hsub_eq, toAdd_prod_left_append hφ, toAdd_prod_left_append hφ,
        toAdd_prod_left_append hφ, listSign_append, listSign_append, listSign_append,
        hs_pre, hy0, hs_B₄, List.prod_singleton, hY_exp]; ring
    linarith
  by_cases hi4 : i < c₄
  · refine prod_ne_one_of_toAdd_left_ne_zero (ne_of_gt ?_); let mid_suf := B₄.drop (i - c₃)
    have hsub_eq : sub = mid_suf ++ Y_pref := by
      dsimp [sub]; rw [hL_assoc, subList_append_cross _ Y_seq (hc₄.symm ▸ hi4)
        (hc₄.symm ▸ by omega), hc₄, List.drop_append,
        List.drop_eq_nil_iff.mpr (by rw [hc₃]; omega), List.nil_append, hc₃]
    have hs_mid := listSign_eq_one_of_forall_eq_one (l := mid_suf)
      fun x hx ↦ (hB₄_prop x (List.mem_of_mem_drop hx)).1
    have hs_Y : listSign φ Y_pref = 1 := by
      rw [hsub_eq, listSign_append, hs_mid, one_mul] at hs_pos; exact hs_pos
    have hY_nonneg : 0 ≤ toAdd Y_pref.prod.left :=
      (zigzag_aligned_prod_left hφ F hF Y_pref 1 (by rw [hYp_len]; omega)
        (fun x hx ↦ hF_def x (hY_mem_F x (List.mem_of_mem_take hx))) hs_Y fun k hk ↦
          (hYp_align k hk).trans
            (congrArg (fun idx ↦ toAdd (zigzagSeq F idx).left) (Fin.ext (by dsimp; omega)))).2.1
        rfl
    have hmid_pos : 0 < toAdd mid_suf.prod.left := hB₄_suf_pos (i - c₃) (by omega)
    change 0 < toAdd sub.prod.left; rw [hsub_eq, toAdd_prod_left_append hφ, hs_mid, one_mul]
    linarith
  · have hsub_eq : sub = subList Y_seq (i - c₄) (j - c₄) := by
      dsimp only [sub]
      rw [hL_assoc, subList_append_right _ Y_seq (hc₄ ▸ by omega) (by omega), hc₄]
    change sub.prod ≠ 1; rw [hsub_eq]
    exact hY_sub (i - c₄) (j - c₄) (by omega) hjL (by rw [← hsub_eq]; exact hs_pos)
end MainCases

/-- Under standard Lean axioms, every finite subset
`S ⊆ ((Multiplicative ℤ) ⋊[φ] (Multiplicative H)) \ {1}` containing at least one element with
`φ x.right ≠ 1` is subset-sequenceable whenever `H` satisfies `GrahamSubsetConjectureFor H` and
`φ` satisfies Property `(*)`. -/
theorem isSubsetSequenceable_semidirect_int_of_nonempty_flip
    {H : Type*} [AddCommGroup H]
    (φ : Multiplicative H →* MulAut (Multiplicative ℤ))
    (hφ : HasSignAction φ) (hH : GrahamSubsetConjectureFor H)
    (S : Finset ((Multiplicative ℤ) ⋊[φ] (Multiplicative H)))
    (h1 : (1 : (Multiplicative ℤ) ⋊[φ] (Multiplicative H)) ∉ S)
    (hF : ∃ x ∈ S, φ x.right ≠ 1) :
    IsSubsetSequenceable (S : Set ((Multiplicative ℤ) ⋊[φ] (Multiplicative H))) := by
  classical
  let Z := S.filter fun x ↦ φ x.right = 1 ∧ toAdd x.left = 0
  let P := S.filter fun x ↦ φ x.right = 1 ∧ 0 < toAdd x.left
  let N := S.filter fun x ↦ φ x.right = 1 ∧ toAdd x.left < 0
  let F := S.filter fun x ↦ φ x.right ≠ 1
  have hFne : F.Nonempty := let ⟨x, hxS, hne⟩ := hF; ⟨x, Finset.mem_filter.mpr ⟨hxS, hne⟩⟩
  have hpart (A : Finset (Sdp φ)) x : x ∈ A ↔
      x ∈ (A.filter fun y ↦ φ y.right = 1 ∧ toAdd y.left = 0) ∨
      x ∈ (A.filter fun y ↦ φ y.right = 1 ∧ toAdd y.left < 0) ∨
      x ∈ (A.filter fun y ↦ φ y.right = 1 ∧ 0 < toAdd y.left) ∨
      x ∈ (A.filter fun y ↦ φ y.right ≠ 1) := by
    simp only [Finset.mem_filter]; refine ⟨fun hx ↦ ?_, by rintro (h | h | h | h) <;> exact h.1⟩
    by_cases hφ1 : φ x.right = 1
    · rcases lt_trichotomy (toAdd x.left) 0 with h | h | h
      · exact .inr (.inl ⟨hx, hφ1, h⟩)
      · exact .inl ⟨hx, hφ1, h⟩
      · exact .inr (.inr (.inl ⟨hx, hφ1, h⟩))
    · exact .inr (.inr (.inr ⟨hx, hφ1⟩))
  have mf {A : Finset (Sdp φ)} {p : Sdp φ → Prop} [DecidablePred p] {x}
      (hx : x ∈ A.filter p) : p x := (Finset.mem_filter.mp hx).2
  by_cases hPN : (P ∪ N).Nonempty
  · by_cases hPne : P.Nonempty
    · exact case3_pos_nonempty hφ hH S h1 Z N P F hPne hFne (fun _ ↦ mf) (fun _ ↦ mf)
        (fun _ ↦ mf) (fun _ ↦ mf) (hpart S)
    · let S' := S.image (negLeftAut φ)
      have h1' : (1 : Sdp φ) ∉ S' := fun h ↦ by
        rcases Finset.mem_image.mp h with ⟨y, hy, hy1⟩
        exact h1 (((negLeftAut φ).injective (hy1.trans (map_one _).symm)) ▸ hy)
      have hNne : N.Nonempty := let ⟨x, hx⟩ := hPN
        (Finset.mem_union.mp hx).elim (fun hPx ↦ absurd ⟨x, hPx⟩ hPne) (⟨x, ·⟩)
      have hP' : (S'.filter fun x ↦ φ x.right = 1 ∧ 0 < toAdd x.left).Nonempty := by
        obtain ⟨x, hx⟩ := hNne; obtain ⟨hxS, hφ1, hlt⟩ := Finset.mem_filter.mp hx
        exact ⟨negLeftAut φ x, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hxS,
          negLeftAut_right x ▸ hφ1, by rw [toAdd_negLeftAut_left]; linarith⟩⟩
      have hF' : (S'.filter fun x ↦ φ x.right ≠ 1).Nonempty := by
        obtain ⟨x, hx⟩ := hFne; obtain ⟨hxS, hne⟩ := Finset.mem_filter.mp hx
        exact ⟨negLeftAut φ x, Finset.mem_filter.mpr
          ⟨Finset.mem_image_of_mem _ hxS, negLeftAut_right x ▸ hne⟩⟩
      exact isSubsetSequenceable_of_negLeftAut S (case3_pos_nonempty hφ hH S' h1' _ _ _ _ hP' hF'
        (fun _ ↦ mf) (fun _ ↦ mf) (fun _ ↦ mf) (fun _ ↦ mf) (hpart S'))
  · have hPe : P = ∅ :=
    Finset.not_nonempty_iff_eq_empty.mp fun h ↦ hPN (h.mono Finset.subset_union_left)
    have hNe : N = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp fun h ↦ hPN (h.mono Finset.subset_union_right)
    by_cases hZne : Z.Nonempty
    · exact case2_no_pn hφ hH S h1 F Z hFne hZne (fun _ ↦ mf) (fun _ ↦ mf) fun x ↦ by
        have hp := hpart S x; change x ∈ S ↔ x ∈ Z ∨ x ∈ N ∨ x ∈ P ∨ x ∈ F at hp
        rw [hp, hPe, hNe]; simp [or_comm]
    · have hSF : S = F := by
        ext x; have hp := hpart S x; change x ∈ S ↔ x ∈ Z ∨ x ∈ N ∨ x ∈ P ∨ x ∈ F at hp
        rw [hp, Finset.not_nonempty_iff_eq_empty.mp hZne, hNe, hPe]; simp
      exact hSF ▸ case1_all_flip hφ hH F hFne (fun _ ↦ mf)

/-- If `H : Type u` is an abelian group satisfying `GrahamSubsetConjectureFor H`,
`φ : Multiplicative H →* MulAut (Multiplicative ℤ)` satisfies Property `(*)` (`HasSignAction φ`),
and `AddCommGroup.KravitzProdIntSequencingHypothesis.{u}` holds, then every finite subset
`S ⊆ ((Multiplicative ℤ) ⋊[φ] (Multiplicative H)) \ {1}` is subset-sequenceable. -/
theorem isSubsetSequenceable_semidirect_int
    {H : Type u} [AddCommGroup H]
    (hNK : AddCommGroup.KravitzProdIntSequencingHypothesis.{u})
    (φ : Multiplicative H →* MulAut (Multiplicative ℤ))
    (hφ : HasSignAction φ) (hH : GrahamSubsetConjectureFor H)
    (S : Finset ((Multiplicative ℤ) ⋊[φ] (Multiplicative H)))
    (h1 : (1 : (Multiplicative ℤ) ⋊[φ] (Multiplicative H)) ∉ S) :
    IsSubsetSequenceable (S : Set ((Multiplicative ℤ) ⋊[φ] (Multiplicative H))) := by
  classical
  by_cases hF : ∃ x ∈ S, φ x.right ≠ 1
  · exact isSubsetSequenceable_semidirect_int_of_nonempty_flip φ hφ hH S h1 hF
  · have htriv : ∀ x ∈ S, φ x.right = 1 := fun x hx ↦ by by_contra hne; exact hF ⟨x, hx, hne⟩
    let ψ : Sdp φ → Multiplicative (ℤ × H) := fun x ↦ ofAdd (toAdd x.left, toAdd x.right)
    let S' : Finset (ℤ × H) := S.image fun x ↦ (toAdd x.left, toAdd x.right)
    have hψ_inj : ∀ x y : Sdp φ, ψ x = ψ y → x = y := fun x y h ↦
      let hp := ofAdd.injective h
      SemidirectProduct.ext
        (toAdd.injective (congrArg Prod.fst hp)) (toAdd.injective (congrArg Prod.snd hp))
    have h0' : (0 : ℤ × H) ∉ S' := fun h ↦ by
      rcases Finset.mem_image.mp h with ⟨x, hx, hx0⟩
      exact h1 (hψ_inj x 1 (by simp [ψ, hx0]; rfl) ▸ hx)
    have hseq' : IsSubsetSequenceable (ofAdd '' (S' : Set (ℤ × H))) :=
      (isSubsetSequenceable_multiplicative_iff (S' : Set (ℤ × H))).mpr
        ((AddCommGroup.kravitzProdIntSequencingHypothesis_iff.mp hNK) H hH S' h0')
    have hbij : Set.BijOn ψ (S : Set _) (ofAdd '' (S' : Set (ℤ × H))) :=
      ⟨fun x hx ↦ ⟨_, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx), rfl⟩,
       fun x _ y _ ↦ hψ_inj x y, fun y hy ↦ by
         rcases hy with ⟨p, hp, rfl⟩
         rcases Finset.mem_image.mp (Finset.mem_coe.mp hp) with ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩⟩
    have hmul : ∀ {ℓ : ℕ} (a : Fin ℓ → Sdp φ), (∀ i, a i ∈ (S : Set _)) →
        ψ (List.ofFn a).prod = (List.ofFn (ψ ∘ a)).prod := fun {ℓ} a ha ↦ by
      have hleft : toAdd (List.ofFn a).prod.left = ∑ i : Fin ℓ, toAdd (a i).left := by
        rw [hφ.toAdd_list_ofFn_prod_left]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hφp : φ ((List.ofFn fun j ↦ (a j).right).take i.1).prod = 1 := by
          rw [map_list_prod]; exact List.prod_eq_one fun y hy ↦ by
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
            obtain ⟨j, hj⟩ := List.mem_ofFn.mp (List.mem_of_mem_take hx)
            exact hj ▸ htriv (a j) (ha j)
        rw [signCoeff_of_eq_one hφp, one_zsmul]
      have hright : toAdd (List.ofFn a).prod.right = ∑ i : Fin ℓ, toAdd (a i).right := by
        rw [semidirectProduct_list_ofFn_prod_right, List.prod_ofFn, toAdd_prod]
      have hprod_eq : (List.ofFn (ψ ∘ a)).prod =
          ofAdd (∑ i : Fin ℓ, toAdd (a i).left, ∑ i : Fin ℓ, toAdd (a i).right) := by
        rw [List.prod_ofFn]; change (∏ i : Fin ℓ, ofAdd (toAdd (a i).left, toAdd (a i).right)) = _
        rw [← ofAdd_sum]; congr 1
        exact Prod.ext (map_sum (AddMonoidHom.fst ℤ H) _ _) (map_sum (AddMonoidHom.snd ℤ H) _ _)
      rw [hprod_eq]; exact congrArg ofAdd (Prod.ext hleft hright)
    have hiso : IsWeakMulFreimanIso ((S : Set ((Multiplicative ℤ) ⋊[φ] (Multiplicative H))).ncard)
        (S : Set _) (ofAdd '' (S' : Set (ℤ × H))) ψ := by
      refine (isWeakMulFreimanIso_iff _ _ _ _).mpr ⟨hbij, fun ℓ _ a _ ha ↦ ?_⟩
      rw [← hmul a ha]; exact ⟨fun h ↦ hψ_inj _ 1 (by simpa [ψ] using h), fun h ↦ by rw [h]; rfl⟩
    exact (AreWeakMulFreimanIso.isSubsetSequenceable_iff (S := (S : Set _))
      ((areWeakMulFreimanIso_iff _ _ _).mpr ⟨ψ, hiso⟩)).mpr hseq'

end Papers.arxiv_2407_15785
