module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan Partida, "Shifted and Threshold
   Matroids", arXiv:2408.07810 (v2), https://arxiv.org/abs/2408.07810v2, DOI:
   https://doi.org/10.1016/j.dam.2025.08.038. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Matroid.ShiftedDuality
public import Papers.arxiv_2408_07810.BlockDecomposition

/-!
# Gap Lists, Coloop-Shift Block Behavior, and Dual Reversal

Formalizes the gap-list structure, coloop-shift block/gap invariance, dual reversal of blocks and
gaps, and the worked example `blocks_gaps_example_2678` from Section 2.1 of Ethan Partida,
*Shifted and threshold matroids* (`arXiv:2408.07810v2`,
`submission.tex`, L292–305), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2408_07810.length_gaps_of_zero_notMem`,
  `Papers.arxiv_2408_07810.getElem_gaps_succ_of_zero_notMem`,
  `Papers.arxiv_2408_07810.card_getElem_gaps_succ_of_zero_notMem`
- `Papers.arxiv_2408_07810.map_card_gaps_reducedColoopShift`,
  `Papers.arxiv_2408_07810.map_card_blocks_reducedColoopShift_of_zero_notMem`,
  `Papers.arxiv_2408_07810.map_card_blocks_reducedColoopShift_of_zero_mem`,
  `Papers.arxiv_2408_07810.lt_length_gaps_and_card_reducedColoopShift_of_zero_mem`
- `Papers.arxiv_2408_07810.blocks_image_rev`,
  `Papers.arxiv_2408_07810.map_card_blocks_compl_image_rev`,
  `Papers.arxiv_2408_07810.three_blocks_dual_rev_of_last_mem`,
  `Papers.arxiv_2408_07810.blocks_gaps_example_2678`
-/

public section

namespace Papers.arxiv_2408_07810

private theorem mem_foldr_union_iff {α : Type*} [DecidableEq α] {L : List (Finset α)} {x : α} :
    x ∈ L.foldr (· ∪ ·) (∅ : Finset α) ↔ ∃ B ∈ L, x ∈ B := by
  induction L <;> simp [*]

private theorem card_foldr_union_of_pairwise_disjoint {α : Type*} [DecidableEq α]
    {L : List (Finset α)} (hd : L.Pairwise Disjoint) :
    (L.foldr (· ∪ ·) (∅ : Finset α)).card = (L.map Finset.card).sum := by
  induction L with
  | nil => simp
  | cons B L ih =>
    obtain ⟨hBL, hdL⟩ := List.pairwise_cons.mp hd
    have hdisj : Disjoint B (L.foldr (· ∪ ·) (∅ : Finset α)) := Finset.disjoint_left.mpr
      fun _ hxB hxU ↦ let ⟨_, hB'L, hxB'⟩ := mem_foldr_union_iff.mp hxU
      Finset.disjoint_left.mp (hBL _ hB'L) hxB hxB'
    change (B ∪ L.foldr (· ∪ ·) (∅ : Finset α)).card = B.card + (L.map Finset.card).sum
    rw [Finset.card_union_of_disjoint hdisj, ih hdL]

private theorem gaps_eq_explicit_of_zero_notMem {n : ℕ} [NeZero n] {T : Finset (Fin n)}
    (h0 : (0 : Fin n) ∉ T) (hT : T.Nonempty) :
    let ℓ := (blocks T).length
    let hℓ : 0 < ℓ := length_blocks_pos_iff.mpr hT
    let a0 := ((blocks T)[0]'hℓ).min' (getElem_blocks_nonempty 0 hℓ)
    let bLast := ((blocks T)[ℓ - 1]'(by omega)).max' (getElem_blocks_nonempty (ℓ - 1) (by omega))
    let G0 : Finset (Fin n) := Finset.univ.filter fun x ↦ x.val < a0.val
    let Gmid : List (Finset (Fin n)) := List.ofFn fun r : Fin (ℓ - 1) ↦
      Finset.univ.filter fun x : Fin n ↦
        (((blocks T)[r.val]'(by omega)).max' (getElem_blocks_nonempty r.val (by omega))).val <
            x.val ∧
          x.val < (((blocks T)[r.val + 1]'(by omega)).min'
            (getElem_blocks_nonempty (r.val + 1) (by omega))).val
    let Gend : List (Finset (Fin n)) :=
      if (⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ : Fin n) ∈ T then []
      else [Finset.univ.filter fun x : Fin n ↦ bLast.val < x.val]
    gaps T = G0 :: (Gmid ++ Gend) := by
  intro ℓ hℓ a0 bLast G0 Gmid Gend
  have hn := NeZero.pos n
  have ha0_pos : 0 < a0.val := Nat.pos_of_ne_zero fun h ↦ by
    have ha0_eq : a0 = 0 := Fin.ext (by simp [h])
    exact h0 (ha0_eq ▸ getElem_blocks_subset 0 hℓ (Finset.min'_mem _ _))
  have ha0_le : ∀ x ∈ T, a0.val ≤ x.val := fun x hx ↦
    Fin.le_def.mp (Finset.mem_filter.mp
      ((blockSuffix_zero T ▸ blockSuffix_eq_filter_ge_min' T hℓ) ▸ hx)).2
  have hbLast_lt : bLast.val + 1 < n ↔
      (⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : Fin n) ∉ T := by
    have hbn := bLast.isLt; constructor
    · intro hlt hmem; have := le_last_max'_of_mem hℓ hmem
      change (⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : Fin n).val ≤ bLast.val at this
      dsimp at this; omega
    · intro hnot; refine lt_of_le_of_ne hbn fun heq ↦ hnot ?_
      have hbe : (⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : Fin n) = bLast := Fin.ext (by dsimp; omega)
      exact hbe ▸ getElem_blocks_subset (ℓ - 1) (by omega) (Finset.max'_mem _ _)
  have hmid_lt : ∀ r : ℕ, (hr : r < ℓ - 1) →
      (((blocks T)[r]'(by omega)).max' (getElem_blocks_nonempty r (by omega))).val + 1 <
        (((blocks T)[r + 1]'(by omega)).min'
          (getElem_blocks_nonempty (r + 1) (by omega))).val :=
    fun r hr ↦ max'_getElem_blocks_add_one_lt_min'_succ (by omega)
  have hmin_max : ∀ (r : ℕ) (hr : r < ℓ),
      (((blocks T)[r]'hr).min' (getElem_blocks_nonempty r hr)).val ≤
        (((blocks T)[r]'hr).max' (getElem_blocks_nonempty r hr)).val := fun r hr ↦
    Fin.le_def.mp (Finset.min'_le _ _ (Finset.max'_mem _ (getElem_blocks_nonempty r hr)))
  let L : List (Finset (Fin n)) := G0 :: (Gmid ++ Gend)
  have hLlen : L.length =
      ℓ + if (⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : Fin n) ∈ T then 0 else 1 := by
    simp only [L, List.length_cons, List.length_append, List.length_ofFn, Gmid, Gend]
    split_ifs <;> simp <;> omega
  rw [gaps_eq_blocks_sdiff]
  refine (eq_blocks_of_forall_lt (T := Finset.univ \ T) (L := L) ?_ ?_ ?_).symm
  · intro B hB; simp only [L, Gmid, Gend, List.mem_cons, List.mem_append, List.mem_ofFn] at hB
    rcases hB with rfl | ⟨r, rfl⟩ | hB
    · exact isContiguousFinset_iff.mpr
        ⟨⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha0_pos⟩⟩,
          fun _ _ _ _ hz _ hyz ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, lt_of_le_of_lt hyz (Finset.mem_filter.mp hz).2⟩⟩
    · have hsep := hmid_lt r.val r.isLt
      have hlt_n := (((blocks T)[r.val + 1]'(by omega)).min'
        (getElem_blocks_nonempty (r.val + 1) (by omega))).isLt
      exact isContiguousFinset_iff.mpr ⟨⟨⟨(((blocks T)[r.val]'(by omega)).max'
          (getElem_blocks_nonempty r.val (by omega))).val + 1, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_self _, hsep⟩⟩,
        fun _ _ _ hx hz hxy hyz ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          lt_of_lt_of_le (Finset.mem_filter.mp hx).2.1 hxy,
          lt_of_le_of_lt hyz (Finset.mem_filter.mp hz).2.2⟩⟩
    · split_ifs at hB with hn1; · simp at hB
      simp only [List.mem_singleton] at hB; subst hB; have hlt := hbLast_lt.mpr hn1
      exact isContiguousFinset_iff.mpr
        ⟨⟨⟨bLast.val + 1, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_self _⟩⟩,
          fun _ _ _ hx _ hxy _ ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, lt_of_lt_of_le (Finset.mem_filter.mp hx).2 hxy⟩⟩
  · intro r hr x hx y hy
    have hrℓ : r < ℓ := by
      have : r + 1 < L.length := hr; rw [hLlen] at this; split_ifs at this <;> omega
    have hx_lt : x.val < (((blocks T)[r]'hrℓ).min' (getElem_blocks_nonempty r hrℓ)).val := by
      rcases Nat.eq_zero_or_pos r with rfl | hrpos
      · exact (Finset.mem_filter.mp hx).2
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hrpos.ne'
        have hk_mid : k < Gmid.length := by simp [Gmid]; omega
        have hk_app : k < (Gmid ++ Gend).length :=
          lt_of_lt_of_le hk_mid (by simp)
        have hx' : x ∈ (Gmid ++ Gend)[k]'hk_app := by simpa [L] using hx
        rw [List.getElem_append_left hk_mid] at hx'
        simp only [Gmid, List.getElem_ofFn, Finset.mem_filter, Finset.mem_univ, true_and] at hx'
        exact hx'.2
    have hy_gt : (((blocks T)[r]'hrℓ).max' (getElem_blocks_nonempty r hrℓ)).val < y.val := by
      have hy' : y ∈ (Gmid ++ Gend)[r]'(by simp only [L, List.length_cons] at hr; omega) := hy
      rcases lt_or_ge r (ℓ - 1) with hr1 | hr1
      · rw [List.getElem_append_left (by simp [Gmid, hr1])] at hy'
        simp only [Gmid, List.getElem_ofFn, Finset.mem_filter, Finset.mem_univ, true_and] at hy'
        exact hy'.1
      · have hr_eq : r = ℓ - 1 := by omega
        have hn1 : (⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : Fin n) ∉ T := by
          intro hm; rw [hLlen, ite_eq_left_iff.mpr fun h ↦ absurd hm h] at hr; omega
        rw [List.getElem_append_right (by simp [Gmid, hr_eq])] at hy'
        have hidx : r - Gmid.length = 0 := by simp [Gmid, hr_eq]
        have hGend_eq :
            Gend[r - Gmid.length]'(by simp only [Gmid, Gend, hn1, ↓reduceIte, hr_eq]; simp) =
              Finset.univ.filter fun x : Fin n ↦ bLast.val < x.val := by
          simp only [Gend, hn1, ↓reduceIte, hidx, List.getElem_singleton]
        rw [hGend_eq] at hy'
        have hy_flt : bLast.val < y.val := (Finset.mem_filter.mp hy').2
        have hb_eq :
            bLast.val = (((blocks T)[r]'hrℓ).max' (getElem_blocks_nonempty r hrℓ)).val := by
          subst hr_eq; rfl
        exact hb_eq ▸ hy_flt
    have := hmin_max r hrℓ; omega
  · ext x; simp only [mem_foldr_union_iff, L, Gmid, Gend, List.mem_cons, List.mem_append,
      List.mem_ofFn, Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨B, hB, hxB⟩
      rcases hB with rfl | ⟨r, rfl⟩ | hB
      · exact fun hxT ↦ by have := ha0_le x hxT; have := (Finset.mem_filter.mp hxB).2; omega
      · intro hxT; obtain ⟨j, hj, hxBj⟩ := mem_blocks_index_of_mem hxT
        have hflt := (Finset.mem_filter.mp hxB).2
        rcases le_or_gt j r.val with hjr | hjr
        · have hle_m : x.val ≤ (((blocks T)[r.val]'(by omega)).max'
              (getElem_blocks_nonempty r.val (by omega))).val := by
            have h1 := Fin.le_def.mp (Finset.le_max' _ x hxBj)
            rcases eq_or_lt_of_le hjr with rfl | hlt
            · exact h1
            · have h2 := val_add_one_lt_of_lt_blocks hlt (by omega : r.val < ℓ)
                (Finset.max'_mem _ (getElem_blocks_nonempty j hj))
                (Finset.max'_mem _ (getElem_blocks_nonempty r.val (by omega)))
              omega
          omega
        · have hle : r.val + 1 ≤ j := hjr
          have hle_m : (((blocks T)[r.val + 1]'(by omega)).min'
              (getElem_blocks_nonempty (r.val + 1) (by omega))).val ≤ x.val := by
            have h1 := Fin.le_def.mp (Finset.min'_le _ x hxBj)
            rcases eq_or_lt_of_le hle with rfl | hlt
            · exact h1
            · have h2 := val_add_one_lt_of_lt_blocks hlt hj
                (Finset.min'_mem _ (getElem_blocks_nonempty (r.val + 1) (by omega)))
                (Finset.min'_mem _ (getElem_blocks_nonempty j hj))
              omega
          omega
      · split_ifs at hB with hn1; · simp at hB
        simp only [List.mem_singleton] at hB; subst hB
        exact fun hxT ↦
          not_le_of_gt (Finset.mem_filter.mp hxB).2 (le_last_max'_of_mem hℓ hxT)
    · intro hxnot
      by_cases hlt0 : x.val < a0.val
      · exact ⟨G0, Or.inl rfl, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt0⟩⟩
      · let S := Finset.univ.filter fun r : Fin ℓ ↦
          (((blocks T)[r.val]'r.isLt).max' (getElem_blocks_nonempty r.val r.isLt)).val < x.val
        by_cases hSne : S.Nonempty
        · let rm := S.max' hSne
          have hrm := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
          rcases lt_or_ge rm.val (ℓ - 1) with hrm_lt | hrm_ge
          · have hr1_not : ⟨rm.val + 1, by omega⟩ ∉ S := fun hm ↦
              not_le_of_gt (Nat.lt_succ_self rm.val) (Fin.le_def.mp (Finset.le_max' S _ hm))
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hr1_not
            have hx_ne : x.val ≠ (((blocks T)[rm.val + 1]'(by omega)).min'
                (getElem_blocks_nonempty (rm.val + 1) (by omega))).val →
                x.val < (((blocks T)[rm.val + 1]'(by omega)).min'
                  (getElem_blocks_nonempty (rm.val + 1) (by omega))).val := fun _ ↦ by
              by_contra hge; push Not at hge
              have hx_le : x.val ≤ (((blocks T)[rm.val + 1]'(by omega)).max'
                  (getElem_blocks_nonempty (rm.val + 1) (by omega))).val := hr1_not
              exact hxnot (getElem_blocks_subset (rm.val + 1) (by omega)
                ((isContiguousFinset_iff.mp
                  (getElem_blocks_isContiguousFinset (rm.val + 1) (by omega))).2
                    (Finset.min'_mem _ _) (Finset.max'_mem _ _)
                    (Fin.le_def.mpr (by omega)) (Fin.le_def.mpr hx_le)))
            have hne_min : x.val ≠ (((blocks T)[rm.val + 1]'(by omega)).min'
                (getElem_blocks_nonempty (rm.val + 1) (by omega))).val := fun heq ↦
              hxnot (Fin.ext heq ▸
                getElem_blocks_subset (rm.val + 1) (by omega) (Finset.min'_mem _ _))
            exact ⟨_, Or.inr (Or.inl ⟨⟨rm.val, hrm_lt⟩, rfl⟩),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrm, hx_ne hne_min⟩⟩
          · have hrm_eq : rm.val = ℓ - 1 := by omega
            have hbl_lt : bLast.val < x.val := by
              have hb_eq :
                  ∀ {i j : ℕ} (hi : i < (blocks T).length) (hj : j < (blocks T).length),
                    i = j → (((blocks T)[i]'hi).max' (getElem_blocks_nonempty i hi)) =
                      (((blocks T)[j]'hj).max' (getElem_blocks_nonempty j hj)) := by
                rintro i _ hi _ rfl; rfl
              change (((blocks T)[rm.val]'rm.isLt).max'
                (getElem_blocks_nonempty rm.val rm.isLt)).val < x.val at hrm
              simpa [bLast, hb_eq (by omega : ℓ - 1 < (blocks T).length) rm.isLt hrm_eq.symm]
                using hrm
            have hn1 : (⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : Fin n) ∉ T :=
              hbLast_lt.mp (by have := x.isLt; omega)
            exact ⟨Finset.univ.filter fun z : Fin n ↦ bLast.val < z.val,
              Or.inr (Or.inr (by simp [hn1])),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbl_lt⟩⟩
        · have hx_le0 : x.val ≤ (((blocks T)[0]'hℓ).max' (getElem_blocks_nonempty 0 hℓ)).val :=
            not_lt.mp fun hgt ↦ hSne ⟨⟨0, hℓ⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩⟩
          exact (hxnot (getElem_blocks_subset 0 hℓ
            ((isContiguousFinset_iff.mp (getElem_blocks_isContiguousFinset 0 hℓ)).2
              (Finset.min'_mem _ _) (Finset.max'_mem _ _)
              (Fin.le_def.mpr (not_lt.mp hlt0)) (Fin.le_def.mpr hx_le0)))).elim

/-- Number of gaps of a nonempty subset `T` not containing `0`. -/
theorem length_gaps_of_zero_notMem {n : ℕ} [NeZero n] {T : Finset (Fin n)} (h0 : (0 : Fin n) ∉ T)
    (hT : T.Nonempty) :
    (gaps T).length = (blocks T).length +
      if (⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ : Fin n) ∈ T then 0 else 1 := by
  have hlen := length_blocks_pos_iff.mpr hT
  rw [gaps_eq_explicit_of_zero_notMem h0 hT]; split_ifs <;> simp <;> omega

/-- Index bound guaranteeing that `(gaps T)[r + 1]` exists when `(0 : Fin n) ∉ T`. -/
theorem lt_length_gaps_of_zero_notMem {n : ℕ} [NeZero n] {T : Finset (Fin n)}
    (h0 : (0 : Fin n) ∉ T) {r : ℕ} (hr : r + 1 < (blocks T).length) :
    r + 1 < (gaps T).length := by
  rw [length_gaps_of_zero_notMem h0 (length_blocks_pos_iff.mp (by omega))]; omega

/-- Explicit interval formula for the `(r + 1)`-st gap of `T` when `(0 : Fin n) ∉ T`. -/
theorem getElem_gaps_succ_of_zero_notMem {n : ℕ} [NeZero n] {T : Finset (Fin n)}
    (h0 : (0 : Fin n) ∉ T) {r : ℕ} (hr : r + 1 < (blocks T).length)
    (h₀ : ((blocks T)[r]).Nonempty := getElem_blocks_nonempty r (Nat.lt_of_succ_lt hr))
    (h₁ : ((blocks T)[r + 1]).Nonempty := getElem_blocks_nonempty (r + 1) hr) :
    (gaps T)[r + 1]'(lt_length_gaps_of_zero_notMem h0 hr) =
      Finset.univ.filter fun x : Fin n ↦
        (((blocks T)[r]).max' h₀).val < x.val ∧ x.val < (((blocks T)[r + 1]).min' h₁).val := by
  have hEq := gaps_eq_explicit_of_zero_notMem h0 (length_blocks_pos_iff.mp (by omega))
  have hr' : r < (blocks T).length - 1 := by omega
  have hget : (gaps T)[r + 1]'(lt_length_gaps_of_zero_notMem h0 hr) =
      (gaps T)[r + 1]'(by rw [hEq]; simp; omega) := rfl
  rw [hget]; simp only [hEq, List.getElem_cons_succ]; rw [List.getElem_append_left (by simp [hr'])]
  simp

/-- Cardinality of the `(r + 1)`-st gap of `T` when `(0 : Fin n) ∉ T`. -/
theorem card_getElem_gaps_succ_of_zero_notMem {n : ℕ} [NeZero n] {T : Finset (Fin n)}
    (h0 : (0 : Fin n) ∉ T) {r : ℕ} (hr : r + 1 < (blocks T).length)
    (h₀ : ((blocks T)[r]).Nonempty := getElem_blocks_nonempty r (Nat.lt_of_succ_lt hr))
    (h₁ : ((blocks T)[r + 1]).Nonempty := getElem_blocks_nonempty (r + 1) hr) :
    ((gaps T)[r + 1]'(lt_length_gaps_of_zero_notMem h0 hr)).card =
      (((blocks T)[r + 1]).min' h₁).val - (((blocks T)[r]).max' h₀).val - 1 := by
  have hsep := max'_getElem_blocks_add_one_lt_min'_succ hr h₀ h₁
  rw [getElem_gaps_succ_of_zero_notMem h0 hr h₀ h₁]
  let lo : Fin n := ⟨(((blocks T)[r]).max' h₀).val + 1, by
    have := (((blocks T)[r + 1]).min' h₁).isLt; omega⟩
  let hi : Fin n := ⟨(((blocks T)[r + 1]).min' h₁).val - 1, by
    have := (((blocks T)[r + 1]).min' h₁).isLt; omega⟩
  have hIcc : (Finset.univ.filter fun x : Fin n ↦
        (((blocks T)[r]).max' h₀).val < x.val ∧ x.val < (((blocks T)[r + 1]).min' h₁).val) =
      Finset.Icc lo hi := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc, Fin.le_def]
    dsimp [lo, hi]; omega
  rw [hIcc, Fin.card_Icc]; dsimp [lo, hi]; omega

private theorem getElem_of_eq_lists {α : Type*} {L₁ L₂ : List α} (h : L₁ = L₂) {i : ℕ}
    (hi₁ : i < L₁.length) (hi₂ : i < L₂.length) : L₁[i]'hi₁ = L₂[i]'hi₂ := by
  subst h; rfl

private def shiftDownFinset {n : ℕ} (p : ℕ) (S : Finset (Fin n)) : Finset (Fin (n - p)) :=
  Finset.univ.filter fun y : Fin (n - p) ↦ ⟨y.val + p, by have := y.isLt; omega⟩ ∈ S

private theorem card_shiftDownFinset {n p : ℕ} {S : Finset (Fin n)}
    (hge : ∀ x ∈ S, p ≤ x.val) : (shiftDownFinset p S).card = S.card :=
  Finset.card_bij (fun y _ ↦ ⟨y.val + p, by have := y.isLt; omega⟩)
    (fun _ hy ↦ (Finset.mem_filter.mp hy).2)
    (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
    fun x hx ↦ ⟨⟨x.val - p, by have := x.isLt; have := hge x hx; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by convert hx using 1; exact Fin.ext (by have := hge x hx; dsimp; omega)⟩,
      Fin.ext (by have := hge x hx; dsimp; omega)⟩

private theorem blocks_shiftDownFinset {n p : ℕ} {U : Finset (Fin n)} {L : List (Finset (Fin n))}
    (hge : ∀ x ∈ U, p ≤ x.val) (hcont : ∀ B ∈ L, IsContiguousFinset B)
    (hsep : ∀ (r : ℕ) (hr : r + 1 < L.length), ∀ x ∈ L[r], ∀ y ∈ L[r + 1], x.val + 1 < y.val)
    (huni : L.foldr (· ∪ ·) ∅ = U) :
    (blocks (shiftDownFinset p U)).map Finset.card = L.map Finset.card := by
  have hB_sub : ∀ B ∈ L, B ⊆ U := fun B hB _ hx ↦ huni ▸ mem_foldr_union_iff.mpr ⟨B, hB, hx⟩
  have hmap : L.map (shiftDownFinset p) = blocks (shiftDownFinset p U) := by
    refine eq_blocks_of_forall_lt (fun B' hB' ↦ ?_) (fun r hr x hx y hy ↦ ?_) ?_
    · obtain ⟨B, hBL, rfl⟩ := List.mem_map.mp hB'
      have ⟨⟨x₀, hx₀⟩, hBc⟩ := isContiguousFinset_iff.mp (hcont B hBL)
      have hp0 := hge x₀ (hB_sub B hBL hx₀)
      refine isContiguousFinset_iff.mpr ⟨⟨⟨x₀.val - p, by have := x₀.isLt; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by convert hx₀ using 1; exact Fin.ext (by dsimp; omega)⟩⟩,
        fun _ _ _ ha hc hab hbc ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hBc (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hc).2
            (Fin.le_def.mpr (by have := Fin.le_def.mp hab; dsimp; omega))
            (Fin.le_def.mpr (by have := Fin.le_def.mp hbc; dsimp; omega))⟩⟩
    · simp only [List.length_map] at hr; simp only [List.getElem_map] at hx hy
      have hlt := hsep r hr _ (Finset.mem_filter.mp hx).2 _ (Finset.mem_filter.mp hy).2
      dsimp at hlt; omega
    · ext y; simp only [mem_foldr_union_iff, List.mem_map, shiftDownFinset, Finset.mem_filter,
        Finset.mem_univ, true_and, ← huni]
      exact ⟨fun ⟨_, ⟨B, hB, rfl⟩, hy⟩ ↦ ⟨B, hB, (Finset.mem_filter.mp hy).2⟩,
        fun ⟨B, hB, hy⟩ ↦ ⟨_, ⟨B, hB, rfl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩⟩
  rw [← hmap, List.map_map]
  exact List.map_congr_left fun B hBL ↦ card_shiftDownFinset fun x hx ↦ hge x (hB_sub B hBL hx)

/-- When `0 ∉ T`, `FlaggedWeyl.initialPrefixFinset T` is empty. -/
theorem initialPrefixFinset_eq_empty_of_zero_notMem {n : ℕ} [NeZero n] {T : Finset (Fin n)}
    (h0 : (0 : Fin n) ∉ T) : FlaggedWeyl.initialPrefixFinset T = ∅ := by
  ext x; simp only [Finset.notMem_empty, iff_false]; intro hx
  exact h0 (FlaggedWeyl.initialPrefixFinset_subset T
    (FlaggedWeyl.isLowerSet_initialPrefixFinset T (Fin.zero_le x) hx))

/-- `FlaggedWeyl.reducedColoopShift` preserves the list of gap cardinalities. -/
theorem map_card_gaps_reducedColoopShift {n : ℕ} (T : Finset (Fin n)) :
    (gaps (FlaggedWeyl.reducedColoopShift T)).map Finset.card = (gaps T).map Finset.card := by
  let p := (FlaggedWeyl.initialPrefixFinset T).card
  have hge : ∀ x ∈ Finset.univ \ T, p ≤ x.val := fun x hx ↦ not_lt.mp fun hlt ↦
    (Finset.mem_sdiff.mp hx).2 (FlaggedWeyl.initialPrefixFinset_subset T
      ((FlaggedWeyl.mem_initialPrefixFinset_iff_val_lt T x).mpr hlt))
  have hshift : shiftDownFinset p (Finset.univ \ T) =
      Finset.univ \ FlaggedWeyl.reducedColoopShift T := by
    ext y; rw [shiftDownFinset, FlaggedWeyl.reducedColoopShift_def]
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
      FlaggedWeyl.reducedColumn_eq_sdiff_initialPrefixFinset,
      FlaggedWeyl.mem_initialPrefixFinset_iff_val_lt, p]
    exact ⟨fun h hboth ↦ h hboth.1, fun h hT ↦ h ⟨hT, by omega⟩⟩
  simpa [gaps_def, hshift] using blocks_shiftDownFinset hge
    (fun _ hB ↦ isContiguousFinset_of_mem_blocks hB)
    (fun _ hr _ hx _ hy ↦ val_add_one_lt_of_lt_blocks (Nat.lt_succ_self _) hr hx hy)
    (foldr_union_blocks (Finset.univ \ T))

/-- `FlaggedWeyl.reducedColoopShift` preserves the number of gaps. -/
theorem length_gaps_reducedColoopShift {n : ℕ} (T : Finset (Fin n)) :
    (gaps (FlaggedWeyl.reducedColoopShift T)).length = (gaps T).length := by
  have := congrArg List.length (map_card_gaps_reducedColoopShift T); simpa using this

/-- Individual gap cardinalities are preserved by `FlaggedWeyl.reducedColoopShift`. -/
theorem card_getElem_gaps_reducedColoopShift {n : ℕ} (T : Finset (Fin n)) {r : ℕ}
    (hr : r < (gaps T).length) :
    ((gaps (FlaggedWeyl.reducedColoopShift T))[r]'(by
      rw [length_gaps_reducedColoopShift]; exact hr)).card = ((gaps T)[r]).card := by
  have h := getElem_of_eq_lists (map_card_gaps_reducedColoopShift T)
    (by rw [List.length_map, length_gaps_reducedColoopShift]; exact hr)
    (by rw [List.length_map]; exact hr)
  simpa only [List.getElem_map] using h

/-- When `0 ∉ T`, `FlaggedWeyl.reducedColoopShift` preserves block cardinalities. -/
theorem map_card_blocks_reducedColoopShift_of_zero_notMem {n : ℕ} [NeZero n] {T : Finset (Fin n)}
    (h0 : (0 : Fin n) ∉ T) :
    (blocks (FlaggedWeyl.reducedColoopShift T)).map Finset.card = (blocks T).map Finset.card := by
  let p := (FlaggedWeyl.initialPrefixFinset T).card
  have hp0 : p = 0 := by simp [p, initialPrefixFinset_eq_empty_of_zero_notMem h0]
  have hshift : shiftDownFinset p T = FlaggedWeyl.reducedColoopShift T := by
    rw [shiftDownFinset, FlaggedWeyl.reducedColoopShift_def]
    simp [FlaggedWeyl.reducedColumn_eq_sdiff_initialPrefixFinset,
      initialPrefixFinset_eq_empty_of_zero_notMem h0, p]
  simpa [hshift] using blocks_shiftDownFinset (p := p) (U := T) (L := blocks T) (by simp [hp0])
    (fun _ hB ↦ isContiguousFinset_of_mem_blocks hB)
    (fun _ hr _ hx _ hy ↦ val_add_one_lt_of_lt_blocks (Nat.lt_succ_self _) hr hx hy)
    (foldr_union_blocks T)

/-- When `0 ∉ T`, `FlaggedWeyl.reducedColoopShift` preserves the number of blocks. -/
theorem length_blocks_reducedColoopShift_of_zero_notMem {n : ℕ} [NeZero n] {T : Finset (Fin n)}
    (h0 : (0 : Fin n) ∉ T) :
    (blocks (FlaggedWeyl.reducedColoopShift T)).length = (blocks T).length := by
  have := congrArg List.length (map_card_blocks_reducedColoopShift_of_zero_notMem h0)
  simpa using this

/-- When `0 ∉ T`, each block of `FlaggedWeyl.reducedColoopShift T` matches the cardinality of the
corresponding block of `T`. -/
theorem card_getElem_blocks_reducedColoopShift_of_zero_notMem {n : ℕ} [NeZero n]
    {T : Finset (Fin n)} (h0 : (0 : Fin n) ∉ T) {r : ℕ} (hr : r < (blocks T).length) :
    ((blocks (FlaggedWeyl.reducedColoopShift T))[r]'(by
      rw [length_blocks_reducedColoopShift_of_zero_notMem h0]; exact hr)).card =
      ((blocks T)[r]).card := by
  have h := getElem_of_eq_lists (map_card_blocks_reducedColoopShift_of_zero_notMem h0)
    (by rw [List.length_map, length_blocks_reducedColoopShift_of_zero_notMem h0]; exact hr)
    (by rw [List.length_map]; exact hr)
  simpa only [List.getElem_map] using h

/-- When `0 ∈ T`, the first block of `T` equals `FlaggedWeyl.initialPrefixFinset T`. -/
theorem blocks_eq_cons_initialPrefixFinset {n : ℕ} [NeZero n] {T : Finset (Fin n)}
    (h0 : (0 : Fin n) ∈ T) :
    blocks T = FlaggedWeyl.initialPrefixFinset T :: (blocks T).drop 1 := by
  have hlen : 0 < (blocks T).length := length_blocks_pos_iff.mpr ⟨0, h0⟩
  obtain ⟨j, hj, h0j⟩ := mem_blocks_index_of_mem h0
  have hj0 : j = 0 := by
    by_contra hjne
    obtain ⟨x, hx⟩ := getElem_blocks_nonempty 0 hlen
    have := val_add_one_lt_of_lt_blocks (Nat.pos_of_ne_zero hjne) hj hx h0j
    simp at this
  subst hj0
  have hP_sub : FlaggedWeyl.initialPrefixFinset T ⊆ T := FlaggedWeyl.initialPrefixFinset_subset T
  have hP_cont : IsContiguousFinset (FlaggedWeyl.initialPrefixFinset T) :=
    isContiguousFinset_iff.mpr
      ⟨⟨0, FlaggedWeyl.mem_initialPrefixFinset_iff.mpr fun k hk ↦
        (le_antisymm hk (Fin.zero_le k)) ▸ h0⟩,
       fun _ _ _ _ hz _ hyz ↦ FlaggedWeyl.isLowerSet_initialPrefixFinset T hyz hz⟩
  have h0_sub : (blocks T)[0]'hlen ⊆ FlaggedWeyl.initialPrefixFinset T := fun x hx ↦ by
    rw [FlaggedWeyl.mem_initialPrefixFinset_iff]
    intro k hk
    exact getElem_blocks_subset 0 hlen
      ((isContiguousFinset_iff.mp (getElem_blocks_isContiguousFinset 0 hlen)).2
        h0j hx (Fin.zero_le k) hk)
  have hmax := isMaximalBlockOf_iff.mp (isMaximalBlockOf_of_mem_blocks (List.getElem_mem hlen))
  have hB0 : (blocks T)[0]'hlen = FlaggedWeyl.initialPrefixFinset T :=
    (hmax.2.2 h0_sub hP_sub hP_cont).symm
  simpa [hB0] using (List.cons_getElem_drop_succ (l := blocks T) (n := 0) (h := hlen)).symm

/-- When `0 ∈ T`, `FlaggedWeyl.reducedColoopShift` drops the initial prefix block and preserves the
cardinalities of all remaining blocks. -/
theorem map_card_blocks_reducedColoopShift_of_zero_mem {n : ℕ} [NeZero n] {T : Finset (Fin n)}
    (h0 : (0 : Fin n) ∈ T) :
    (blocks (FlaggedWeyl.reducedColoopShift T)).map Finset.card =
      ((blocks T).drop 1).map Finset.card := by
  let p := (FlaggedWeyl.initialPrefixFinset T).card; let rest := (blocks T).drop 1
  have hcons := blocks_eq_cons_initialPrefixFinset h0
  have hpw := pairwise_disjoint_blocks T; rw [hcons, List.pairwise_cons] at hpw
  have huni_all := foldr_union_blocks T; rw [hcons, List.foldr_cons] at huni_all
  have huni_rest : rest.foldr (· ∪ ·) ∅ = FlaggedWeyl.reducedColumn T := by
    rw [FlaggedWeyl.reducedColumn_eq_sdiff_initialPrefixFinset]; ext x; rw [Finset.mem_sdiff]
    refine ⟨fun hx ↦ let ⟨B, hB, hxB⟩ := mem_foldr_union_iff.mp hx
      ⟨by rw [← huni_all, Finset.mem_union]; exact Or.inr hx,
        Finset.disjoint_left.mp (hpw.1 B hB).symm hxB⟩, fun ⟨hxT, hnot⟩ ↦ ?_⟩
    rw [← huni_all] at hxT; exact (Finset.mem_union.mp hxT).resolve_left hnot
  have hge : ∀ x ∈ FlaggedWeyl.reducedColumn T, p ≤ x.val := fun x hx ↦ by
    rw [FlaggedWeyl.reducedColumn_eq_sdiff_initialPrefixFinset, Finset.mem_sdiff,
      FlaggedWeyl.mem_initialPrefixFinset_iff_val_lt] at hx; exact not_lt.mp hx.2
  have hshift : shiftDownFinset p (FlaggedWeyl.reducedColumn T) =
      FlaggedWeyl.reducedColoopShift T := by
    rw [shiftDownFinset, FlaggedWeyl.reducedColoopShift_def]
  simpa [hshift, rest] using blocks_shiftDownFinset hge
    (fun _ hB ↦ isContiguousFinset_of_mem_blocks (List.mem_of_mem_drop hB))
    (fun r hr _ hx _ hy ↦ by
      have hlen_lt : (r + 1) + 1 < (blocks T).length := by
        have hr' : r + 1 < ((blocks T).drop 1).length := hr
        rw [List.length_drop] at hr'; omega
      exact val_add_one_lt_of_lt_blocks (Nat.lt_succ_self (r + 1)) hlen_lt
        (by simpa [rest] using hx) (by simpa [rest] using hy))
    huni_rest

/-- When `0 ∈ T`, `FlaggedWeyl.reducedColoopShift` reduces the block count by `1`. -/
theorem length_blocks_reducedColoopShift_of_zero_mem {n : ℕ} [NeZero n] {T : Finset (Fin n)}
    (h0 : (0 : Fin n) ∈ T) :
    (blocks (FlaggedWeyl.reducedColoopShift T)).length = (blocks T).length - 1 := by
  have := congrArg List.length (map_card_blocks_reducedColoopShift_of_zero_mem h0)
  simpa using this

/-- When `0 ∈ T`, block `r` of `FlaggedWeyl.reducedColoopShift T` has the same cardinality as block
`r + 1` of `T`. -/
theorem card_getElem_blocks_reducedColoopShift_of_zero_mem {n : ℕ} [NeZero n] {T : Finset (Fin n)}
    (h0 : (0 : Fin n) ∈ T) {r : ℕ} (hr : r < (blocks T).length - 1) :
    ((blocks (FlaggedWeyl.reducedColoopShift T))[r]'(by
      rw [length_blocks_reducedColoopShift_of_zero_mem h0]; exact hr)).card =
      ((blocks T)[r + 1]'(by omega)).card := by
  have h := getElem_of_eq_lists (map_card_blocks_reducedColoopShift_of_zero_mem h0)
    (by rw [List.length_map, length_blocks_reducedColoopShift_of_zero_mem h0]; exact hr)
    (by rw [List.length_map, List.length_drop]; omega)
  simpa only [List.getElem_map, List.getElem_drop, Nat.add_comm 1 r] using h

/-- When `0 ∈ T` and `r < (blocks T).length - 1`, gap `r` of `FlaggedWeyl.reducedColoopShift T` has
the same cardinality as gap `r` of `T`. -/
theorem lt_length_gaps_and_card_reducedColoopShift_of_zero_mem {n : ℕ} [NeZero n]
    {T : Finset (Fin n)} (h0 : (0 : Fin n) ∈ T) {r : ℕ} (hr : r < (blocks T).length - 1) :
    ∃ (hg : r < (gaps T).length),
      ((gaps (FlaggedWeyl.reducedColoopShift T))[r]'(by
        rw [length_gaps_reducedColoopShift]; exact hg)).card = ((gaps T)[r]'hg).card := by
  let T' := FlaggedWeyl.reducedColoopShift T
  have hlen' : (blocks T').length = (blocks T).length - 1 :=
    length_blocks_reducedColoopShift_of_zero_mem h0
  obtain ⟨y₀, hy₀⟩ := length_blocks_pos_iff.mp (show 0 < (blocks T').length by omega)
  have _ : NeZero (n - (FlaggedWeyl.initialPrefixFinset T).card) :=
    ⟨(Nat.zero_lt_of_lt y₀.isLt).ne'⟩
  have hlg : (blocks T').length ≤ (gaps T').length := by
    have hgap' :=
      length_gaps_of_zero_notMem (FlaggedWeyl.zero_notMem_reducedColoopShift T) ⟨y₀, hy₀⟩
    dsimp only [T'] at hgap' ⊢; split_ifs at hgap' <;> omega
  have hg : r < (gaps T).length := by
    rw [← length_gaps_reducedColoopShift T]; exact lt_of_lt_of_le (by omega) hlg
  exact ⟨hg, card_getElem_gaps_reducedColoopShift T hg⟩

/-- Reversal `Fin.rev` reverses the block list and maps each block by `Fin.rev`. -/
theorem blocks_image_rev {n : ℕ} (T : Finset (Fin n)) :
    blocks (T.image Fin.rev) = ((blocks T).reverse).map fun B ↦ B.image Fin.rev := by
  refine (eq_blocks_of_forall_lt (fun B' hB' ↦ ?_) (fun r hr x hx y hy ↦ ?_) ?_).symm
  · simp only [List.mem_map, List.mem_reverse] at hB'; obtain ⟨B, hB, rfl⟩ := hB'
    have ⟨⟨x₀, hx₀⟩, hBc⟩ := isContiguousFinset_iff.mp (isContiguousFinset_of_mem_blocks hB)
    refine isContiguousFinset_iff.mpr
      ⟨⟨x₀.rev, Finset.mem_image_of_mem Fin.rev hx₀⟩, fun a b c ha hc hab hbc ↦ ?_⟩
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha; obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp hc
    have h1 := Fin.le_def.mp hab; rw [Fin.val_rev] at h1
    have := a'.isLt; have := b.isLt
    exact Fin.rev_rev b ▸ Finset.mem_image_of_mem Fin.rev
      (hBc hc' ha' (Fin.le_rev_iff.mp hbc) (Fin.le_def.mpr (by rw [Fin.val_rev]; omega)))
  · simp only [List.length_map, List.length_reverse] at hr
    simp only [List.getElem_map, List.getElem_reverse] at hx hy
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx; obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
    have hlt := val_add_one_lt_of_lt_blocks
      (show (blocks T).length - 1 - (r + 1) < (blocks T).length - 1 - r by omega)
      (by omega) hy' hx'
    rw [Fin.val_rev, Fin.val_rev]; have := x'.isLt; have := y'.isLt; omega
  · ext x; simp only [mem_foldr_union_iff, List.mem_map, List.mem_reverse, Finset.mem_image]
    exact ⟨fun ⟨_, ⟨B, hB, rfl⟩, hxB⟩ ↦ let ⟨y, hyB, hy⟩ := Finset.mem_image.mp hxB
      ⟨y, subset_of_mem_blocks hB hyB, hy⟩,
      fun ⟨y, hyT, hy⟩ ↦ let ⟨B, hB, hyB⟩ := mem_iff_exists_mem_blocks.mp hyT
      ⟨B.image Fin.rev, ⟨B, hB, rfl⟩, hy ▸ Finset.mem_image_of_mem Fin.rev hyB⟩⟩

/-- Block cardinalities under `Fin.rev` equal the reversed block-cardinality list. -/
theorem map_card_blocks_image_rev {n : ℕ} (T : Finset (Fin n)) :
    (blocks (T.image Fin.rev)).map Finset.card = ((blocks T).map Finset.card).reverse := by
  rw [blocks_image_rev, List.map_map, ← List.map_reverse]
  exact List.map_congr_left fun B _ ↦ Finset.card_image_of_injective B Fin.rev_injective

/-- Block cardinalities of the reversed complement `(Finset.univ \ T).image Fin.rev` equal the
reversed gap-cardinality list of `T`. -/
theorem map_card_blocks_compl_image_rev {n : ℕ} (T : Finset (Fin n)) :
    (blocks ((Finset.univ \ T).image Fin.rev)).map Finset.card =
      ((gaps T).map Finset.card).reverse := by
  rw [gaps_def]
  exact map_card_blocks_image_rev (Finset.univ \ T)

/-- When `0 ∉ T`, `n - 1 ∈ T`, and `T` has `3` blocks, the reversed complement
`(Finset.univ \ T).image Fin.rev` has `3` blocks, omits `0`, and its middle block size equals the
middle gap size of `T`. -/
theorem three_blocks_dual_rev_of_last_mem {n : ℕ} [NeZero n] {T : Finset (Fin n)}
    (h0 : (0 : Fin n) ∉ T)
    (hn1 : (⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ : Fin n) ∈ T)
    (hlen : (blocks T).length = 3) :
    ∃ (hg : (gaps T).length = 3) (hb : (blocks ((Finset.univ \ T).image Fin.rev)).length = 3),
      (0 : Fin n) ∉ (Finset.univ \ T).image Fin.rev ∧
        ((blocks ((Finset.univ \ T).image Fin.rev))[1]'(by omega)).card =
          ((gaps T)[1]'(by omega)).card := by
  have hg : (gaps T).length = 3 := by
    rw [length_gaps_of_zero_notMem h0 ⟨_, hn1⟩, hlen, ite_eq_left_iff.mpr fun h ↦ (h hn1).elim]
  have hmc := map_card_blocks_compl_image_rev T
  have hb : (blocks ((Finset.univ \ T).image Fin.rev)).length = 3 := by
    have := congrArg List.length hmc
    rw [List.length_map, List.length_reverse, List.length_map, hg] at this; exact this
  have h0_not : (0 : Fin n) ∉ (Finset.univ \ T).image Fin.rev := by
    simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and]
    rintro ⟨x, hxnot, hx0⟩
    have hxeq : x = ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ := by
      have := congrArg Fin.rev hx0; simpa [Fin.rev_rev, Fin.ext_iff, Fin.val_rev] using this
    exact hxnot (hxeq ▸ hn1)
  refine ⟨hg, hb, h0_not, ?_⟩
  have h1 := getElem_of_eq_lists hmc (i := 1)
    (by rw [List.length_map, hb]; decide) (by rw [List.length_reverse, List.length_map, hg]; decide)
  simp only [List.getElem_map, List.getElem_reverse, List.length_map, gaps_def] at h1
  have hlen_g : (blocks (Finset.univ \ T)).length = 3 := by simpa [gaps_def] using hg
  have hidx : (blocks (Finset.univ \ T)).length - 1 - 1 = 1 := by omega
  calc ((blocks ((Finset.univ \ T).image Fin.rev))[1]'(by omega)).card
      = ((blocks (Finset.univ \ T))[(blocks (Finset.univ \ T)).length - 1 - 1]'(by
          omega)).card := h1
    _ = ((gaps T)[1]'(by omega)).card := by simp only [gaps_def, hidx]

/-- Worked example for `T = 2678 ⊆ [9]` (`{1, 5, 6, 7} ⊆ Fin 9`). -/
theorem blocks_gaps_example_2678 :
    blocks ({1, 5, 6, 7} : Finset (Fin 9)) = [{1}, {5, 6, 7}] ∧
      gaps ({1, 5, 6, 7} : Finset (Fin 9)) = [{0}, {2, 3, 4}, {8}] := by
  rw [blocks_def, gaps_def, blocks_def]; decide

end Papers.arxiv_2408_07810
