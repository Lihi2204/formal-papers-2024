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

public import PaperLib.Combinatorics.Matroid.Paving
public import PaperLib.Combinatorics.Matroid.Representable
public import PaperLib.Combinatorics.Matroid.ShiftedDuality
public import Papers.arxiv_2408_07810.GapAndColoopShifts

import PaperLib.Combinatorics.Matroid.BinaryCircuit
import Papers.arxiv_2408_07810.ShiftedCircuits
import Mathlib.Tactic.FinCases

/-!
# Rank-Three, Paving, and Binary Shifted Matroids (Deza–Onn Applications)

Formalizes Section 6.2 of Ethan Partida, *Shifted and threshold matroids* (`arXiv:2408.07810v2`,
`submission.tex`, lines 803–869), including the sharp repairs of
`\label{lem:paving}` and `\label{lem:binary}` together with the block-count bounds feeding into
`\label{thrm:DO}`:

1. **Rank-three shifted matroids (`\label{thrm:DO}` item 1, L817–822)**:
   `blocks_reducedColoopShift_of_card_le_three`.
2. **Shifted paving classification (sharp repair of `\label{lem:paving}`, L826–844)**:
   `lowerSchubertMatroid_isPaving_iff`, `lowerSchubertMatroid_isPaving_iff_of_two_le_card`, and
   `paving_implies_reducedColoopShift_le_two`.
3. **Shifted binary classification (sharp repair of `\label{lem:binary}`, L848–869)**:
   `lowerSchubertMatroid_isBinary_iff` and `binary_implies_reducedColoopShift_le_two`.

## Source correspondence

- `\label{thrm:DO}` (rank-three proposition, L817–822):
  `blocks_reducedColoopShift_of_card_le_three`.
- `\label{lem:paving}` (L826–834): `lowerSchubertMatroid_isPaving_iff`,
  `lowerSchubertMatroid_isPaving_iff_of_two_le_card`.
- `\label{prop:easy}` (L838–844): `paving_implies_reducedColoopShift_le_two`.
- `\label{lem:binary}` (L848–863): `lowerSchubertMatroid_isBinary_iff`.
- `\label{thrm:DO}` (binary proposition, L864–869): `binary_implies_reducedColoopShift_le_two`.
-/

public section

namespace Papers.arxiv_2408_07810

/-! ### Section 1: Rank-Three Shifted Block Bound (`\label{thrm:DO}`, L817–822) -/

/-- If `T.card ≤ 3`, then `FlaggedWeyl.reducedColoopShift T` has at most `3` blocks, and if it has
exactly `3` blocks then its middle block has size `1`. -/
theorem blocks_reducedColoopShift_of_card_le_three {n : ℕ} {T : Finset (Fin n)}
    (hT : T.card ≤ 3) :
    let T' := FlaggedWeyl.reducedColoopShift T
    (blocks T').length ≤ 3 ∧
      ∀ hlen : (blocks T').length = 3, ((blocks T')[1]'(by omega)).card = 1 := by
  dsimp only
  let T' := FlaggedWeyl.reducedColoopShift T
  have hcard' : T'.card ≤ 3 := by
    rw [FlaggedWeyl.card_reducedColoopShift, FlaggedWeyl.reducedColumn_eq_sdiff_initialPrefixFinset]
    exact (Finset.card_le_card Finset.sdiff_subset).trans hT
  have hlen_le : (blocks T').length ≤ 3 := (length_blocks_le_card T').trans hcard'
  refine ⟨hlen_le, fun hlen ↦ ?_⟩
  have hlen' : (blocks T').length = 3 := hlen
  have hsum : ((blocks T').map Finset.card).sum = T'.card := sum_map_card_blocks T'
  have hL : blocks T' = [(blocks T')[0]'(by omega), (blocks T')[1]'(by omega),
      (blocks T')[2]'(by omega)] := by
    refine List.ext_getElem (hlen'.trans rfl) fun i hi _ ↦ ?_
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> rfl
  rw [hL] at hsum
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum
  have hc0 : 1 ≤ ((blocks T')[0]'(by omega)).card :=
    Finset.card_pos.mpr (getElem_blocks_nonempty 0 (by omega))
  have hc1 : 1 ≤ ((blocks T')[1]'(by omega)).card :=
    Finset.card_pos.mpr (getElem_blocks_nonempty 1 (by omega))
  have hc2 : 1 ≤ ((blocks T')[2]'(by omega)).card :=
    Finset.card_pos.mpr (getElem_blocks_nonempty 2 (by omega))
  have hres : ((blocks T')[1]'(by omega)).card = 1 := by omega
  exact hres

/-! ### Section 2: Paving Shifted Matroids (Sharp Repair of `\label{lem:paving}`) -/

private lemma blocks_insert_Ici {n : ℕ} [NeZero n] {ℓ m : Fin n} (hlm : ℓ < m) :
    (ℓ.val + 1 = m.val → blocks (insert ℓ (Finset.Ici m)) = [Finset.Ici ℓ]) ∧
      (ℓ.val + 1 < m.val →
        blocks (insert ℓ (Finset.Ici m)) = [{ℓ}, Finset.Ici m]) := by
  have hlm_val : ℓ.val < m.val := hlm
  constructor
  · intro hadj
    have heq : insert ℓ (Finset.Ici m) = Finset.Ici ℓ := by
      ext x; simp only [Finset.mem_insert, Finset.mem_Ici, Fin.ext_iff, Fin.le_def]; omega
    rw [heq]
    refine (eq_blocks_of_forall_lt (fun B hB ↦ ?_) (fun r hr ↦ by simp at hr) ?_).symm
    · simp only [List.mem_singleton] at hB; subst hB
      have hIcc : Finset.Ici ℓ = Finset.Icc ℓ ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ := by
        ext x; simp only [Finset.mem_Ici, Finset.mem_Icc, Fin.le_def]; have := x.isLt; omega
      rw [hIcc]
      exact isContiguousFinset_Icc (Fin.le_def.mpr (by dsimp; have := ℓ.isLt; omega))
    · simp
  · intro hgap
    refine (eq_blocks_of_forall_lt (fun B hB ↦ ?_) (fun r hr x hx y hy ↦ ?_) ?_).symm
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
      rcases hB with rfl | rfl
      · simpa using isContiguousFinset_Icc (le_refl ℓ)
      · have hIcc :
            Finset.Ici m = Finset.Icc m ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ := by
          ext x; simp only [Finset.mem_Ici, Finset.mem_Icc, Fin.le_def]; have := x.isLt; omega
        rw [hIcc]
        exact isContiguousFinset_Icc (Fin.le_def.mpr (by dsimp; have := m.isLt; omega))
    · obtain rfl : r = 0 := by simp at hr; omega
      simp only [List.getElem_cons_zero, List.getElem_cons_succ, Finset.mem_singleton,
        Finset.mem_Ici] at hx hy
      subst hx; have := Fin.le_def.mp hy; omega
    · ext x; simp

/-- **Sharp repair of `\label{lem:paving}`**: on `Fin n` (`0 < n`), a nonempty defining basis `T`
yields a paving shifted matroid `Matroid.lowerSchubertMatroid T` if and only if `T` has rank `1`
(`T.card = 1`) or `T = insert ℓ (Finset.Ici m)` for some `ℓ < m`. -/
theorem lowerSchubertMatroid_isPaving_iff {n : ℕ} [NeZero n] {T : Finset (Fin n)}
    (hT : T.Nonempty) :
    (Matroid.lowerSchubertMatroid T).IsPaving ↔
      T.card = 1 ∨ ∃ ℓ m : Fin n, ℓ < m ∧ T = insert ℓ (Finset.Ici m) := by
  let M := Matroid.lowerSchubertMatroid T
  have _ : M.Finite := Matroid.finite_of_isShifted (Matroid.isShifted_lowerSchubertMatroid T)
  have hrk : M.rank = T.card := Matroid.lowerSchubertMatroid_rank T
  rw [Matroid.isPaving_iff_forall_ncard_ge_rank, hrk]
  constructor
  · intro hC
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Finset.card_pos.mpr hT)) with h1 | h2
    · exact Or.inl h1.symm
    · right
      let last : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
      have hlast : last ∈ T := by
        by_contra hnot
        have hloop : M.IsLoop last := (Matroid.lowerSchubertMatroid_isLoop_iff T last).mpr
          (Or.inr fun t ht ↦ lt_of_le_of_ne (Fin.le_def.mpr (by
            have := t.isLt; dsimp [last]; omega)) fun h ↦ hnot (h ▸ ht))
        have hc := hC {last} (Matroid.IsLoop.isCircuit hloop)
        rw [Set.ncard_singleton] at hc; omega
      let len := (blocks T).length
      have hlen_pos : 0 < len := length_blocks_pos_iff.mpr hT
      let B_last := (blocks T)[len - 1]'(Nat.sub_lt hlen_pos Nat.one_pos)
      have hB_last_ne : B_last.Nonempty :=
        getElem_blocks_nonempty (len - 1) (Nat.sub_lt hlen_pos Nat.one_pos)
      have hmax_last : B_last.max' hB_last_ne = last := Fin.ext (le_antisymm
        (by have := (B_last.max' hB_last_ne).isLt; dsimp [last]; omega)
        (le_last_max'_of_mem hlen_pos hlast))
      let m := B_last.min' hB_last_ne
      have hB_last_eq : B_last = Finset.Ici m := by
        have hcont : IsContiguousFinset B_last :=
          getElem_blocks_isContiguousFinset (T := T) (len - 1) (Nat.sub_lt hlen_pos Nat.one_pos)
        have hIcc : B_last = Finset.Icc (B_last.min' hB_last_ne) (B_last.max' hB_last_ne) :=
          hcont.eq_Icc_min'_max'
        rw [hIcc, hmax_last]
        ext x; simp only [Finset.mem_Icc, Finset.mem_Ici, Fin.le_def]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by have := x.isLt; dsimp [last]; omega⟩⟩
      have hB_last_sub : Finset.Ici m ⊆ T :=
        hB_last_eq ▸ getElem_blocks_subset (len - 1) (Nat.sub_lt hlen_pos Nat.one_pos)
      have hsdiff_le : (T \ B_last).card ≤ 1 := by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlen_pos) with h1 | hgt1
        · have hT_eq : T = B_last := by
            have hL : blocks T = [B_last] := List.ext_getElem (by simp [len, ← h1]) fun i hi _ ↦ by
              obtain rfl : i = 0 := by omega
              simp [B_last, len, ← h1]
            rw [← foldr_union_blocks T, hL]; simp
          rw [hT_eq, Finset.sdiff_self, Finset.card_empty]; omega
        · have hmin_congr : ∀ {s t : Finset (Fin n)} (hs : s.Nonempty) (ht : t.Nonempty),
              s = t → s.min' hs = t.min' ht := by rintro s t hs ht rfl; rfl
          have hmax_congr : ∀ {s t : Finset (Fin n)} (hs : s.Nonempty) (ht : t.Nonempty),
              s = t → s.max' hs = t.max' ht := by rintro s t hs ht rfl; rfl
          have hlast_eq : (blocks T)[len - 2 + 1]'(by omega) = B_last := by
            dsimp [B_last]; congr 1; omega
          have hmin_eq : ((blocks T)[len - 2 + 1]'(by omega)).min'
              (getElem_blocks_nonempty (len - 2 + 1) (by omega)) = m :=
            hmin_congr _ hB_last_ne hlast_eq
          have hmin_val : (((blocks T)[len - 2 + 1]'(by omega)).min'
              (getElem_blocks_nonempty (len - 2 + 1) (by omega))).val = m.val :=
            congrArg Fin.val hmin_eq
          have hm_pos : 0 < m.val := by
            have := max'_getElem_blocks_add_one_lt_min'_succ (T := T) (r := len - 2) (by omega)
            rw [hmin_val] at this
            omega
          let v : Fin n := ⟨m.val - 1, by have := m.isLt; omega⟩
          have hv_lt : v < m := Fin.lt_def.mpr (by dsimp [v]; omega)
          have hv_gt : ∀ hi : 0 < len - 1, ((blocks T)[len - 1 - 1]'(by omega)).max'
              (getElem_blocks_nonempty (len - 1 - 1) (by omega)) < v := fun _ ↦ by
            have hs := max'_getElem_blocks_add_one_lt_min'_succ (T := T) (r := len - 2) (by omega)
            have hidx : (blocks T)[len - 2]'(by omega) = (blocks T)[len - 1 - 1]'(by omega) := by
              simp only [Nat.sub_sub]
            have heq1 : ((blocks T)[len - 2]'(by omega)).max'
                (getElem_blocks_nonempty (len - 2) (by omega)) =
                ((blocks T)[len - 1 - 1]'(by omega)).max'
                (getElem_blocks_nonempty (len - 1 - 1) (by omega)) :=
              hmax_congr _ _ hidx
            rw [← heq1]
            have hval_lt : (((blocks T)[len - 2]'(by omega)).max'
                (getElem_blocks_nonempty (len - 2) (by omega))).val < m.val - 1 := by
              rw [hmin_val] at hs; omega
            exact Fin.lt_def.mpr (by dsimp [v]; exact hval_lt)
          let idx : Fin len := ⟨len - 1, by omega⟩
          have hcirc := lowerSchubertMatroid_isCircuit_insert_blockSuffix idx hv_lt hv_gt
          have hsuf_eq : blockSuffix T idx.val = B_last := by
            have hd : (blocks T).drop (len - 1) = [B_last] := by
              refine List.ext_getElem (by simp [len]; omega) fun i hi _ ↦ ?_
              simp only [List.length_drop] at hi
              obtain rfl : i = 0 := by omega
              simp [B_last, len]
            rw [blockSuffix_def, hd]; simp
          have hv_not : v ∉ B_last := by
            rw [hB_last_eq, Finset.mem_Ici]; exact not_le_of_gt hv_lt
          have hcard_c := hC _ hcirc
          rw [Set.ncard_coe_finset, Finset.card_insert_of_notMem (hsuf_eq ▸ hv_not),
            hsuf_eq] at hcard_c
          have hs_card := Finset.card_sdiff_of_subset (hB_last_eq ▸ hB_last_sub)
          omega
      rcases Nat.eq_zero_or_pos (T \ B_last).card with h0 | h1
      · have hT_eq : T = Finset.Ici m := by
          rw [← hB_last_eq]
          exact Finset.Subset.antisymm (fun x hx ↦ by_contra fun hnot ↦
            Finset.notMem_empty x ((Finset.card_eq_zero.mp h0) ▸ Finset.mem_sdiff.mpr ⟨hx, hnot⟩))
            (hB_last_eq ▸ hB_last_sub)
        have hm_lt : m.val + 1 < n := by
          by_contra hge; push Not at hge
          have hsub : Finset.Ici m ⊆ {m} := fun x hx ↦ Finset.mem_singleton.mpr (Fin.ext (by
            have := Finset.mem_Ici.mp hx; have := x.isLt; omega))
          have hle1 : T.card ≤ 1 :=
            (hT_eq ▸ Finset.card_le_card hsub).trans (Finset.card_singleton m).le
          omega
        let m' : Fin n := ⟨m.val + 1, hm_lt⟩
        refine ⟨m, m', Fin.lt_def.mpr (Nat.lt_succ_self m.val), ?_⟩
        rw [hT_eq]; ext x; simp only [Finset.mem_insert, Finset.mem_Ici, Fin.ext_iff, Fin.le_def]
        dsimp [m']; omega
      · have hcard1 : (T \ B_last).card = 1 := le_antisymm hsdiff_le h1
        obtain ⟨ℓ, hℓ⟩ := Finset.card_eq_one.mp hcard1
        have hℓ_sdiff : ℓ ∈ T \ B_last := hℓ ▸ Finset.mem_singleton_self ℓ
        rw [Finset.mem_sdiff, hB_last_eq, Finset.mem_Ici, not_le] at hℓ_sdiff
        refine ⟨ℓ, m, hℓ_sdiff.2, ?_⟩
        ext x; simp only [Finset.mem_insert, Finset.mem_Ici]
        constructor
        · intro hx
          by_cases hxm : m ≤ x
          · exact Or.inr hxm
          · have hxs : x ∈ T \ B_last :=
              Finset.mem_sdiff.mpr ⟨hx, fun hxb ↦ hxm (Finset.mem_Ici.mp (hB_last_eq ▸ hxb))⟩
            rw [hℓ, Finset.mem_singleton] at hxs; exact Or.inl hxs
        · rintro (rfl | hxm)
          exacts [hℓ_sdiff.1, hB_last_sub (Finset.mem_Ici.mpr hxm)]
  · rintro (h1 | ⟨ℓ, m, hlm, rfl⟩) C hcirc
    · rw [h1]; exact hcirc.nonempty.ncard_pos
    · have hCfin : C.Finite := M.set_finite C hcirc.subset_ground
      let Cf := hCfin.toFinset
      have hCf_coe : (Cf : Set (Fin n)) = C := hCfin.coe_toFinset
      have hCf_circ := hCf_coe ▸ hcirc
      rw [← hCf_coe, Set.ncard_coe_finset]
      obtain ⟨hCne, ⟨hc1, hloop⟩ | ⟨_, _, i, hc_eq, _, _⟩⟩ :=
        (lowerSchubertMatroid_isCircuit_iff (insert ℓ (Finset.Ici m)) Cf).mp hCf_circ
      · exfalso
        let last : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
        have hlt := hloop last (Finset.mem_insert_of_mem (Finset.mem_Ici.mpr
          (Fin.le_def.mpr (by have := m.isLt; dsimp [last]; omega))))
        have hlt' := Fin.lt_def.mp hlt
        have := (Cf.min' hCne).isLt; dsimp [last] at hlt'; omega
      · rw [hc_eq]
        have hlm_val : ℓ.val < m.val := hlm
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlm_val) with hadj | hgap
        · have hblk := (blocks_insert_Ici hlm).1 hadj
          have hlen_eq : (blocks (insert ℓ (Finset.Ici m))).length = 1 := by rw [hblk]; simp
          have hi0 : i.val = 0 := by have hi_lt : i.val < 1 := i.isLt.trans_eq hlen_eq; omega
          rw [hi0, blockSuffix_zero]; omega
        · have hblk := (blocks_insert_Ici hlm).2 hgap
          have hlen_eq : (blocks (insert ℓ (Finset.Ici m))).length = 2 := by rw [hblk]; simp
          have hi01 : i.val = 0 ∨ i.val = 1 := by
            have hi_lt : i.val < 2 := i.isLt.trans_eq hlen_eq; omega
          rcases hi01 with hi0 | hi1
          · rw [hi0, blockSuffix_zero]; omega
          · have hsuf : blockSuffix (insert ℓ (Finset.Ici m)) 1 = Finset.Ici m := by
              rw [blockSuffix_def, hblk]; simp
            rw [hi1, hsuf]
            have hℓ_not : ℓ ∉ Finset.Ici m := by simp [not_le_of_gt hlm]
            rw [Finset.card_insert_of_notMem hℓ_not]

/-- At rank at least `2`, `Matroid.lowerSchubertMatroid T` is paving if and only if
`T = insert ℓ (Finset.Ici m)` for some `ℓ < m`. -/
theorem lowerSchubertMatroid_isPaving_iff_of_two_le_card {n : ℕ} [NeZero n] {T : Finset (Fin n)}
    (hT : 2 ≤ T.card) :
    (Matroid.lowerSchubertMatroid T).IsPaving ↔
      ∃ ℓ m : Fin n, ℓ < m ∧ T = insert ℓ (Finset.Ici m) := by
  rw [lowerSchubertMatroid_isPaving_iff (Finset.card_pos.mp (by omega))]
  exact ⟨fun h ↦ h.resolve_left (by omega), Or.inr⟩

/-- Every paving shifted matroid (`\label{prop:easy}`, L838–844) has at most `2` blocks after
contracting its coloops. -/
theorem paving_implies_reducedColoopShift_le_two {n : ℕ} [NeZero n] {T : Finset (Fin n)}
    (hT : T.Nonempty) (hP : (Matroid.lowerSchubertMatroid T).IsPaving) :
    (blocks (FlaggedWeyl.reducedColoopShift T)).length ≤ 2 := by
  rcases (lowerSchubertMatroid_isPaving_iff hT).mp hP with h1 | ⟨ℓ, m, hlm, rfl⟩
  · have hle : (FlaggedWeyl.reducedColoopShift T).card ≤ 1 := by
      rw [FlaggedWeyl.card_reducedColoopShift,
        FlaggedWeyl.reducedColumn_eq_sdiff_initialPrefixFinset]
      exact (Finset.card_le_card Finset.sdiff_subset).trans_eq h1
    exact (length_blocks_le_card _).trans (hle.trans (by decide))
  · have hblk_le : (blocks (insert ℓ (Finset.Ici m))).length ≤ 2 := by
      have hlm_val : ℓ.val < m.val := hlm
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlm_val) with hadj | hgap
      · rw [(blocks_insert_Ici hlm).1 hadj]; simp
      · rw [(blocks_insert_Ici hlm).2 hgap]; simp
    by_cases h0 : (0 : Fin n) ∈ insert ℓ (Finset.Ici m)
    · rw [length_blocks_reducedColoopShift_of_zero_mem h0]; omega
    · rw [length_blocks_reducedColoopShift_of_zero_notMem h0]; exact hblk_le

/-! ### Section 3: Binary Shifted Matroids (Sharp Repair of `\label{lem:binary}`) -/

private lemma card_initialPrefix_eq {n : ℕ} (T : Finset (Fin n)) :
    (Finset.univ.filter fun i : Fin n ↦ i.val < T.card).card = T.card := by
  rw [Fin.card_filter_val_lt, Nat.min_eq_right]
  simpa using Finset.card_le_univ T

private lemma gap_filter_card_le_one_iff {n : ℕ} (T : Finset (Fin n)) :
    ((Finset.univ \ T).filter fun v : Fin n ↦ 2 ≤ (T.filter (v < ·)).card).card ≤ 1 ↔
      T = Finset.univ.filter (·.val < T.card) ∨
        ∃ ℓ m : Fin n, ℓ.val < T.card ∧ T.card ≤ m.val ∧
          T = ((Finset.univ.filter (·.val < T.card)).erase ℓ) ∪ {m} := by
  let P := Finset.univ.filter fun i : Fin n ↦ i.val < T.card
  let G := (Finset.univ \ T).filter fun v : Fin n ↦ 2 ≤ (T.filter (v < ·)).card
  have hP_card : P.card = T.card := card_initialPrefix_eq T
  constructor
  · intro hG
    have hPT_eq : (P \ T).card = (T \ P).card := by
      have h1 := Finset.card_sdiff_add_card_inter P T
      have h2 := Finset.card_sdiff_add_card_inter T P
      rw [hP_card] at h1; rw [Finset.inter_comm T P] at h2; omega
    have hPT_le1 : (P \ T).card ≤ 1 := by
      by_contra hgt; push Not at hgt
      have hsub : P \ T ⊆ G := fun v hv ↦ by
        obtain ⟨hvP, hvT⟩ := Finset.mem_sdiff.mp hv
        have hv_lt : v.val < T.card := (Finset.mem_filter.mp hvP).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvT⟩, ?_⟩
        have hsub' : T \ P ⊆ T.filter (v < ·) := fun t ht ↦ by
          obtain ⟨htT, htP⟩ := Finset.mem_sdiff.mp ht
          simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at htP
          exact Finset.mem_filter.mpr ⟨htT, Fin.lt_def.mpr (by omega)⟩
        exact (show 2 ≤ (T \ P).card by omega).trans (Finset.card_le_card hsub')
      have := (Finset.card_le_card hsub).trans hG; omega
    rcases Nat.eq_zero_or_pos (P \ T).card with h0 | h1
    · left
      have he1 : P \ T = ∅ := Finset.card_eq_zero.mp h0
      have he2 : T \ P = ∅ := Finset.card_eq_zero.mp (hPT_eq ▸ h0)
      exact Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp he2)
        (Finset.sdiff_eq_empty_iff_subset.mp he1)
    · have hc1 : (P \ T).card = 1 := le_antisymm hPT_le1 h1
      have hc2 : (T \ P).card = 1 := hPT_eq ▸ hc1
      obtain ⟨ℓ, hℓ⟩ := Finset.card_eq_one.mp hc1
      obtain ⟨m, hm⟩ := Finset.card_eq_one.mp hc2
      have hℓ_mem : ℓ ∈ P \ T := hℓ ▸ Finset.mem_singleton_self ℓ
      have hm_mem : m ∈ T \ P := hm ▸ Finset.mem_singleton_self m
      have hℓ_lt : ℓ.val < T.card := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hℓ_mem).1).2
      have hm_ge : T.card ≤ m.val :=
        not_lt.mp (by simpa [P] using (Finset.mem_sdiff.mp hm_mem).2)
      refine Or.inr ⟨ℓ, m, hℓ_lt, hm_ge, ?_⟩
      ext x; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
      constructor
      · intro hxT
        by_cases hxP : x ∈ P
        · left; refine ⟨fun h ↦ (Finset.mem_sdiff.mp hℓ_mem).2 (h ▸ hxT), hxP⟩
        · right
          have hxm : x ∈ T \ P := Finset.mem_sdiff.mpr ⟨hxT, hxP⟩
          rwa [hm, Finset.mem_singleton] at hxm
      · rintro (⟨hxℓ, hxP⟩ | rfl)
        · by_contra hxT
          have hxs : x ∈ P \ T := Finset.mem_sdiff.mpr ⟨hxP, hxT⟩
          rw [hℓ, Finset.mem_singleton] at hxs; exact hxℓ hxs
        · exact (Finset.mem_sdiff.mp hm_mem).1
  · rintro (hinit | ⟨ℓ, m, hℓ, hm, hpunc⟩)
    · have hG0 : G = ∅ := by
        dsimp only [G]
        rw [Finset.filter_eq_empty_iff]; intro v hv
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hv
        have hv_ge : T.card ≤ v.val := not_lt.mp fun hlt ↦
          hv (hinit ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
        have he : T.filter (v < ·) = ∅ := Finset.filter_eq_empty_iff.mpr fun t ht hvt ↦ by
          have ht_lt : t.val < T.card := by
            rw [hinit] at ht; exact (Finset.mem_filter.mp ht).2
          have := Fin.lt_def.mp hvt; omega
        simp [he]
      change G.card ≤ 1
      rw [hG0, Finset.card_empty]; omega
    · have hsub : G ⊆ {ℓ} := fun v hv ↦ by
        rw [Finset.mem_filter] at hv
        obtain ⟨hvT, h2⟩ := hv
        rw [Finset.mem_sdiff] at hvT
        have hlt_k : v.val < T.card := by
          by_contra hge; push Not at hge
          have hsub_m : T.filter (v < ·) ⊆ {m} := fun t ht ↦ by
            have ht' := (Finset.mem_filter.mp ht).1
            rw [hpunc] at ht'
            simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton] at ht'
            rcases ht' with ⟨_, htP⟩ | htm
            · have := (Finset.mem_filter.mp htP).2
              have := (Finset.mem_filter.mp ht).2
              exact False.elim (not_lt_of_ge (by omega) (Fin.lt_def.mp this))
            · exact Finset.mem_singleton.mpr htm
          have := h2.trans (Finset.card_le_card hsub_m)
          simp at this
        have hvP : v ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_k⟩
        rw [Finset.mem_singleton]
        by_contra hvℓ
        exact hvT.2 (hpunc ▸ Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hvℓ, hvP⟩))
      exact (Finset.card_le_card hsub).trans (by simp)

private lemma isBinary_of_initialPrefix {n : ℕ} (T : Finset (Fin n))
    (hT : T = Finset.univ.filter (·.val < T.card)) :
    (Matroid.lowerSchubertMatroid T).IsBinary := by
  let k := T.card
  let v : Fin n → (Fin k → ZMod 2) := fun j ↦
    if h : j.val < k then Pi.single ⟨j.val, h⟩ 1 else 0
  refine Matroid.IsRepresentableOver.of_vectorMatroid (v := v)
    (Matroid.ext_indep rfl fun I _ ↦ ?_)
  let If : Finset (Fin n) := (Set.toFinite I).toFinset
  have hIf : (If : Set (Fin n)) = I := (Set.toFinite I).coe_toFinset
  rw [← hIf, lowerSchubertMatroid_indep_iff_card_filter_ge, Matroid.vectorMatroid_indep_iff,
    Matroid.lowerSchubertMatroid_ground, and_iff_right (Set.subset_univ _),
    Fintype.linearIndependent_iff]
  constructor
  · rintro ⟨_, hle⟩ g hsum ⟨x, hxIf⟩
    have hxT : x ∈ T := by
      have h1 := hle x
      have hx_in : x ∈ If.filter (x ≤ ·) := Finset.mem_filter.mpr ⟨hxIf, le_rfl⟩
      have hpos : 0 < (T.filter (x ≤ ·)).card := lt_of_lt_of_le (Finset.card_pos.mpr ⟨x, hx_in⟩) h1
      obtain ⟨t, ht⟩ := Finset.card_pos.mp hpos
      have htT := (Finset.mem_filter.mp ht).1
      have hxt := (Finset.mem_filter.mp ht).2
      rw [hT] at htT ⊢
      have ht_lt : t.val < k := (Finset.mem_filter.mp htT).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_lt hxt ht_lt⟩
    have hx_lt : x.val < k := by rw [hT] at hxT; exact (Finset.mem_filter.mp hxT).2
    have hcoord := congrFun hsum ⟨x.val, hx_lt⟩
    rw [Finset.sum_apply, Finset.sum_eq_single ⟨x, hxIf⟩] at hcoord
    · simpa [v, hx_lt] using hcoord
    · intro y _ hyx
      by_cases hy_lt : y.1.val < k
      · have hne : (⟨y.1.val, hy_lt⟩ : Fin k) ≠ ⟨x.val, hx_lt⟩ := fun h ↦
          hyx (Subtype.ext (Fin.ext (congrArg (Fin.val : Fin k → ℕ) h)))
        simp [v, hy_lt, Pi.single_eq_of_ne' hne]
      · simp [v, hy_lt]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · intro hli
    have hsubT : If ⊆ T := fun x hxIf ↦ by
      by_contra hxT
      have hx_nlt : ¬ x.val < k := fun hlt ↦
        hxT (hT ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      let g : If → ZMod 2 := fun y ↦ if y.1 = x then 1 else 0
      have hsum : ∑ y : If, g y • v y.1 = 0 := Finset.sum_eq_zero fun y _ ↦ by
        by_cases hyx : y.1 = x
        · simp [v, hyx, hx_nlt]
        · simp [g, hyx]
      have h1 := hli g hsum ⟨x, hxIf⟩
      simp [g] at h1
    exact ⟨Finset.card_le_card hsubT,
      fun x ↦ Finset.card_le_card (Finset.filter_subset_filter _ hsubT)⟩

private lemma galeLe_puncturedPrefix_iff {n : ℕ} {T B : Finset (Fin n)} {ℓ m : Fin n}
    (hℓ : ℓ.val < T.card) (hm : T.card ≤ m.val)
    (hT : T = ((Finset.univ.filter (·.val < T.card)).erase ℓ) ∪ {m}) (hBk : B.card = T.card) :
    B.GaleLe T ↔
      (∀ x : Fin n, x < ℓ → x ∈ B) ∧ (∀ x ∈ B, x ≤ m) ∧
        (B.filter fun y : Fin n ↦ T.card ≤ y.val).card ≤ 1 := by
  let k := T.card
  let P := Finset.univ.filter fun i : Fin n ↦ i.val < k
  have hk_lt_n : k < n := lt_of_le_of_lt hm m.isLt
  constructor
  · intro hBT
    refine ⟨fun x hxl ↦ ?_, fun x hxB ↦ ?_, ?_⟩
    · have hpref : x ∈ FlaggedWeyl.initialPrefixFinset T := by
        rw [FlaggedWeyl.mem_initialPrefixFinset_iff]; intro y hyx
        have hyl : y < ℓ := lt_of_le_of_lt hyx hxl
        rw [hT]; refine Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hyl.ne, ?_⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans hyl hℓ⟩
      exact FlaggedWeyl.initialPrefixFinset_subset_of_galeLe hBT hpref
    · have hge := ((Finset.galeLe_iff_card_filter_ge B T).mp hBT).2 x
      have hpos : 0 < (T.filter (x ≤ ·)).card :=
        lt_of_lt_of_le (Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hxB, le_rfl⟩⟩) hge
      obtain ⟨t, ht⟩ := Finset.card_pos.mp hpos
      have htT := (Finset.mem_filter.mp ht).1
      have hxt := (Finset.mem_filter.mp ht).2
      rw [hT] at htT
      rcases Finset.mem_union.mp htT with htP | htm
      · have := (Finset.mem_filter.mp (Finset.mem_of_mem_erase htP)).2
        exact hxt.trans (Fin.le_def.mpr (by omega))
      · rw [Finset.mem_singleton] at htm; exact htm ▸ hxt
    · let x₀ : Fin n := ⟨k, hk_lt_n⟩
      have hge := ((Finset.galeLe_iff_card_filter_ge B T).mp hBT).2 x₀
      have hT_sub : T.filter (x₀ ≤ ·) ⊆ {m} := fun t ht ↦ by
        rw [Finset.mem_filter] at ht
        have htT := ht.1; rw [hT] at htT
        rcases Finset.mem_union.mp htT with htP | htm
        · have := (Finset.mem_filter.mp (Finset.mem_of_mem_erase htP)).2
          have := Fin.le_def.mp ht.2; dsimp [x₀] at this; omega
        · exact htm
      have hB_eq : B.filter (fun y : Fin n ↦ k ≤ y.val) = B.filter (x₀ ≤ ·) := by
        ext y; simp [x₀, Fin.le_def]
      rw [hB_eq]; exact hge.trans ((Finset.card_le_card hT_sub).trans (by simp))
  · rintro ⟨hpref, hm_le, h1⟩
    rw [Finset.galeLe_iff_card_filter_ge]
    refine ⟨hBk, fun x ↦ ?_⟩
    rcases le_or_gt x ℓ with hxℓ | hℓx
    · have hB_eq : B.filter (· < x) = Finset.univ.filter (· < x) := by
        ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨hpref y (lt_of_lt_of_le h hxℓ), h⟩⟩
      have hT_eq : T.filter (· < x) = Finset.univ.filter (· < x) := by
        ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun h ↦ h.2, fun hyx ↦ ⟨?_, hyx⟩⟩
        have hyl : y < ℓ := lt_of_lt_of_le hyx hxℓ
        rw [hT]; exact Finset.mem_union_left _ (Finset.mem_erase.mpr
          ⟨hyl.ne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans hyl hℓ⟩⟩)
      have hb := Finset.card_filter_add_card_filter_not (s := B) (p := (x ≤ ·))
      have ht := Finset.card_filter_add_card_filter_not (s := T) (p := (x ≤ ·))
      simp only [not_le] at hb ht; rw [hB_eq, hBk] at hb; rw [hT_eq] at ht; omega
    · rcases lt_or_ge x.val k with hxk | hkx
      · let Q := Finset.univ.filter fun y : Fin n ↦ x.val ≤ y.val ∧ y.val < k
        have hQ_card : Q.card = k - x.val := by
          have hsplit := Finset.card_filter_add_card_filter_not
            (s := Finset.univ.filter fun y : Fin n ↦ y.val < k) (p := fun y : Fin n ↦ x.val ≤ y.val)
          have h1' : (Finset.univ.filter fun y : Fin n ↦ y.val < k).filter (fun y ↦ x.val ≤ y.val) =
              Q := by ext y; simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
          have h2' : (Finset.univ.filter fun y : Fin n ↦ y.val < k).filter
              (fun y ↦ ¬ x.val ≤ y.val) = Finset.univ.filter fun y : Fin n ↦ y.val < x.val := by
            ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]; omega
          rw [h1', h2', Fin.card_filter_val_lt, Fin.card_filter_val_lt,
            Nat.min_eq_right hk_lt_n.le, Nat.min_eq_right x.isLt.le] at hsplit
          omega
        have hB_sub : B.filter (x ≤ ·) ⊆ Q ∪ B.filter (fun y : Fin n ↦ k ≤ y.val) := by
          intro y hy; simp only [Finset.mem_filter, Finset.mem_union, Q, Finset.mem_univ, true_and]
            at hy ⊢
          rcases lt_or_ge y.val k with hyk | hky
          · exact Or.inl ⟨hy.2, hyk⟩
          · exact Or.inr ⟨hy.1, hky⟩
        have hT_sup : Q ∪ {m} ⊆ T.filter (x ≤ ·) := by
          intro y hy; simp only [Finset.mem_union, Q, Finset.mem_filter, Finset.mem_univ,
            Finset.mem_singleton, true_and] at hy ⊢
          rcases hy with ⟨hxy, hyk⟩ | hmy
          · refine ⟨?_, hxy⟩
            rw [hT]; refine Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨?_, ?_⟩)
            · intro hyl; subst hyl; exact not_lt_of_ge hxy hℓx
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyk⟩
          · rw [hmy]
            exact ⟨hT ▸ Finset.mem_union_right _ (Finset.mem_singleton_self m),
              Fin.le_def.mpr (by omega)⟩
        have hdisj : Disjoint Q {m} := Finset.disjoint_singleton_right.mpr fun hmQ ↦ by
          have := (Finset.mem_filter.mp hmQ).2.2; omega
        have hB_le := (Finset.card_le_card hB_sub).trans (Finset.card_union_le _ _)
        have hT_ge := Finset.card_le_card hT_sup
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton, hQ_card] at hT_ge
        rw [hQ_card] at hB_le
        have h1' : (B.filter fun y : Fin n ↦ k ≤ y.val).card ≤ 1 := h1
        have hxk' : x.val < k := hxk
        omega
      · rcases le_or_gt x m with hxm | hmx
        · have hmT : m ∈ T.filter (x ≤ ·) := Finset.mem_filter.mpr
            ⟨hT ▸ Finset.mem_union_right _ (Finset.mem_singleton_self m), hxm⟩
          have hB_sub : B.filter (x ≤ ·) ⊆ B.filter (fun y : Fin n ↦ k ≤ y.val) := fun y hy ↦ by
            rw [Finset.mem_filter] at hy ⊢; exact ⟨hy.1, hkx.trans (Fin.le_def.mp hy.2)⟩
          exact ((Finset.card_le_card hB_sub).trans h1).trans (Finset.card_pos.mpr ⟨m, hmT⟩)
        · have hBe : B.filter (x ≤ ·) = ∅ := Finset.filter_eq_empty_iff.mpr fun y hy ↦
            not_le_of_gt (lt_of_le_of_lt (hm_le y hy) hmx)
          rw [hBe, Finset.card_empty]; exact Nat.zero_le _

private lemma isBinary_of_puncturedPrefix {n : ℕ} {T : Finset (Fin n)} {ℓ m : Fin n}
    (hℓ : ℓ.val < T.card) (hm : T.card ≤ m.val)
    (hT : T = ((Finset.univ.filter (·.val < T.card)).erase ℓ) ∪ {m}) :
    (Matroid.lowerSchubertMatroid T).IsBinary := by
  let k := T.card
  let P := Finset.univ.filter fun i : Fin n ↦ i.val < k
  have hP_card : P.card = k := card_initialPrefix_eq T
  have hk_lt_n : k < n := lt_of_le_of_lt hm m.isLt
  let w : Fin k → ZMod 2 := fun i ↦ if ℓ.val ≤ i.val then 1 else 0
  let v : Fin n → (Fin k → ZMod 2) := fun j ↦
    if h : j.val < k then Pi.single ⟨j.val, h⟩ 1 else if j ≤ m then w else 0
  let N := Matroid.vectorMatroid (ZMod 2) v Set.univ
  have hv_card_le : ∀ I : Finset (Fin n), LinearIndependent (ZMod 2) (fun x : I ↦ v x.1) →
      I.card ≤ k := fun I hli ↦ by
    have hle := hli.fintype_card_le_finrank
    rwa [Fintype.card_coe, Module.finrank_fin_fun] at hle
  have hli_iff_of_card : ∀ B : Finset (Fin n), B.card = k →
      (LinearIndependent (ZMod 2) (fun x : B ↦ v x.1) ↔ B.GaleLe T) := by
    intro B hBk; rw [galeLe_puncturedPrefix_iff hℓ hm hT hBk, Fintype.linearIndependent_iff]
    constructor
    · intro hli
      have hm_le : ∀ x ∈ B, x ≤ m := fun x hxB ↦ by
        by_contra hmx; push Not at hmx
        have hx_nlt : ¬ x.val < k := fun h ↦ by omega
        let g : B → ZMod 2 := fun y ↦ if y.1 = x then 1 else 0
        have hsum : ∑ y : B, g y • v y.1 = 0 := Finset.sum_eq_zero fun y _ ↦ by
          by_cases hyx : y.1 = x
          · simp [v, hyx, hx_nlt, not_le_of_gt hmx]
          · simp [g, hyx]
        have := hli g hsum ⟨x, hxB⟩; simp [g] at this
      have h1 : (B.filter fun y : Fin n ↦ k ≤ y.val).card ≤ 1 := by
        by_contra hgt; push Not at hgt
        obtain ⟨z₁, hz₁, z₂, hz₂, hne⟩ := Finset.one_lt_card.mp hgt
        rw [Finset.mem_filter] at hz₁ hz₂
        let g : B → ZMod 2 := fun y ↦ if y.1 = z₁ ∨ y.1 = z₂ then 1 else 0
        have hsum : ∑ y : B, g y • v y.1 = 0 := by
          ext i; rw [Finset.sum_apply, Pi.zero_apply]
          have hpair : ∑ y : B, (g y • v y.1) i =
              (g ⟨z₁, hz₁.1⟩ • v z₁) i + (g ⟨z₂, hz₂.1⟩ • v z₂) i := by
            let f : B → ZMod 2 := fun y ↦ (g y • v y.1) i
            have hz12 : (⟨z₁, hz₁.1⟩ : B) ≠ ⟨z₂, hz₂.1⟩ := fun h ↦ hne (congrArg Subtype.val h)
            have hf0 : ∀ y : B, y ≠ ⟨z₁, hz₁.1⟩ → y ≠ ⟨z₂, hz₂.1⟩ → f y = 0 := fun y hy1 hy2 ↦ by
              have h1' : y.1 ≠ z₁ := fun h ↦ hy1 (Subtype.ext h)
              have h2' : y.1 ≠ z₂ := fun h ↦ hy2 (Subtype.ext h)
              simp [f, g, h1', h2']
            calc ∑ y : B, f y = f ⟨z₁, hz₁.1⟩ + ∑ y ∈ Finset.univ.erase ⟨z₁, hz₁.1⟩, f y :=
                  (Finset.add_sum_erase Finset.univ f (Finset.mem_univ _)).symm
              _ = f ⟨z₁, hz₁.1⟩ + f ⟨z₂, hz₂.1⟩ := by
                  congr 1
                  exact Finset.sum_eq_single ⟨z₂, hz₂.1⟩
                    (fun y hy hy2 ↦ hf0 y (Finset.mem_erase.mp hy).1 hy2)
                    (fun hn ↦ absurd (Finset.mem_erase.mpr ⟨hz12.symm, Finset.mem_univ _⟩) hn)
          rw [hpair]
          have hv1 : v z₁ = w := by
            simp [v, not_lt.mpr hz₁.2, hm_le z₁ hz₁.1]
          have hv2 : v z₂ = w := by
            simp [v, not_lt.mpr hz₂.2, hm_le z₂ hz₂.1]
          simp only [g, true_or, or_true, ↓reduceIte, one_smul, hv1, hv2]
          exact CharTwo.add_self_eq_zero (w i)
        have := hli g hsum ⟨z₁, hz₁.1⟩; simp [g] at this
      refine ⟨fun x₀ hx₀l ↦ by_contra fun hx₀B ↦ ?_, hm_le, h1⟩
      have hBP_sub : B.filter (·.val < k) ⊆ P.erase x₀ := fun y hy ↦ by
        rw [Finset.mem_filter] at hy
        exact Finset.mem_erase.mpr ⟨fun h ↦ hx₀B (h ▸ hy.1),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy.2⟩⟩
      have hsplit := Finset.card_filter_add_card_filter_not (s := B)
        (p := fun y : Fin n ↦ y.val < k)
      simp only [not_lt] at hsplit
      have hx₀P : x₀ ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans hx₀l hℓ⟩
      have hPe_card : (P.erase x₀).card = k - 1 := by
        rw [Finset.card_erase_of_mem hx₀P, hP_card]
      have hBP_card : (B.filter (·.val < k)).card = k - 1 := by
        have := Finset.card_le_card hBP_sub; omega
      have hBP_eq : B.filter (·.val < k) = P.erase x₀ :=
        Finset.eq_of_subset_of_card_le hBP_sub (by rw [hPe_card, hBP_card])
      have hBk_card : (B.filter (k ≤ ·.val)).card = 1 := by omega
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hBk_card
      have hz_mem : z ∈ B.filter (k ≤ ·.val) := hz ▸ Finset.mem_singleton_self z
      rw [Finset.mem_filter] at hz_mem
      let g : B → ZMod 2 := fun y ↦ if y.1 = z ∨ (ℓ ≤ y.1 ∧ y.1.val < k) then 1 else 0
      have hsum : ∑ y : B, g y • v y.1 = 0 := by
        ext i; rw [Finset.sum_apply, Pi.zero_apply]
        have hzv : v z = w := by simp [v, not_lt.mpr hz_mem.2, hm_le z hz_mem.1]
        have hother : ∀ y : B, y.1 ≠ z → ¬ (y.1.val < k ∧ ℓ ≤ y.1) → (g y • v y.1) i = 0 := by
          intro y hyz hnot
          have h1' : ¬ (y.1 = z ∨ (ℓ ≤ y.1 ∧ y.1.val < k)) := by
            rintro (h | ⟨h1', h2'⟩); exacts [hyz h, hnot ⟨h2', h1'⟩]
          simp [g, h1']
        by_cases hil : ℓ.val ≤ i.val
        · let xi : Fin n := ⟨i.val, lt_trans i.isLt hk_lt_n⟩
          have hxi_in : xi ∈ B.filter (·.val < k) := by
            rw [hBP_eq]; refine Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne ?_,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩⟩
            have : x₀.val < ℓ.val := hx₀l; dsimp [xi]; omega
          have hxiB : xi ∈ B := (Finset.mem_filter.mp hxi_in).1
          have hne_xz : (⟨xi, hxiB⟩ : B) ≠ ⟨z, hz_mem.1⟩ := fun h ↦ by
            have := congrArg (fun q : B ↦ q.1.val) h; dsimp [xi] at this
            have := i.isLt; have := hz_mem.2; omega
          have hsum_pair : ∑ y : B, (g y • v y.1) i =
              (g ⟨z, hz_mem.1⟩ • v z) i + (g ⟨xi, hxiB⟩ • v xi) i := by
            let f : B → ZMod 2 := fun y ↦ (g y • v y.1) i
            have hf0 : ∀ y : B, y ≠ ⟨z, hz_mem.1⟩ → y ≠ ⟨xi, hxiB⟩ → f y = 0 := by
              intro y hyz' hyx'
              have hyz : y.1 ≠ z := fun h ↦ hyz' (Subtype.ext h)
              have hy_lt : y.1.val < k := by
                by_contra hge; push Not at hge
                have ym : y.1 ∈ B.filter (k ≤ ·.val) := Finset.mem_filter.mpr ⟨y.2, hge⟩
                rw [hz, Finset.mem_singleton] at ym; exact hyz ym
              by_cases hyl : ℓ ≤ y.1
              · have hyxi : y.1 ≠ xi := fun h ↦ hyx' (Subtype.ext h)
                have hne_i : (⟨y.1.val, hy_lt⟩ : Fin k) ≠ i := fun h ↦
                  hyxi (Fin.ext (congrArg (Fin.val : Fin k → ℕ) h))
                simp [f, v, hy_lt, Pi.single_eq_of_ne' hne_i]
              · exact hother y hyz (fun h ↦ hyl h.2)
            calc ∑ y : B, f y = f ⟨z, hz_mem.1⟩ + ∑ y ∈ Finset.univ.erase ⟨z, hz_mem.1⟩, f y :=
                  (Finset.add_sum_erase Finset.univ f (Finset.mem_univ _)).symm
              _ = f ⟨z, hz_mem.1⟩ + f ⟨xi, hxiB⟩ := by
                  congr 1
                  exact Finset.sum_eq_single ⟨xi, hxiB⟩
                    (fun y hy hyx' ↦ hf0 y (Finset.mem_erase.mp hy).1 hyx')
                    (fun hn ↦ absurd (Finset.mem_erase.mpr ⟨hne_xz, Finset.mem_univ _⟩) hn)
          rw [hsum_pair]
          have hgz : g ⟨z, hz_mem.1⟩ = 1 := by simp [g]
          have hxi_ge : ℓ ≤ xi := Fin.le_def.mpr hil
          have hxi_lt : xi.val < k := i.isLt
          have hgxi : g ⟨xi, hxiB⟩ = 1 := by simp [g, hxi_ge, hxi_lt]
          have hvxi : (v xi) i = 1 := by simp [v, xi, i.isLt]
          rw [hgz, hgxi, one_smul, one_smul, hzv, hvxi, show w i = 1 by simp [w, hil]]
          exact CharTwo.add_self_eq_zero (1 : ZMod 2)
        · refine Finset.sum_eq_zero fun y _ ↦ ?_
          by_cases hyz : y.1 = z
          · simp [hyz, hzv, w, hil]
          · by_cases hy_lt : y.1.val < k
            · by_cases hyl : ℓ ≤ y.1
              · have hne_i : (⟨y.1.val, hy_lt⟩ : Fin k) ≠ i := fun h ↦
                  hil ((Fin.le_def.mp hyl).trans_eq (congrArg (Fin.val : Fin k → ℕ) h))
                simp [v, hy_lt, Pi.single_eq_of_ne' hne_i]
              · exact hother y hyz (fun h ↦ hyl h.2)
            · have hym : y.1 ∈ B.filter (k ≤ ·.val) :=
                Finset.mem_filter.mpr ⟨y.2, not_lt.mp hy_lt⟩
              rw [hz, Finset.mem_singleton] at hym
              exact absurd hym hyz
      have := hli g hsum ⟨z, hz_mem.1⟩; simp [g] at this
    · rintro ⟨hpref, hm_le, h1⟩ g hsum
      have hz0 : ∀ y : B, k ≤ y.1.val → g y = 0 := fun z hzk ↦ by
        have hlt_sub : B.filter (·.val < k) ⊆ P := fun x hx ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
        have hsplit := Finset.card_filter_add_card_filter_not (s := B)
          (p := fun y : Fin n ↦ y.val < k)
        simp only [not_lt] at hsplit
        have hBk1 : (B.filter (k ≤ ·.val)).card = 1 :=
          le_antisymm h1 (Finset.card_pos.mpr ⟨z.1, Finset.mem_filter.mpr ⟨z.2, hzk⟩⟩)
        have hBP_card : (B.filter (·.val < k)).card = k - 1 := by omega
        have hdiff_card : (P \ B.filter (·.val < k)).card = 1 := by
          have := Finset.card_sdiff_of_subset hlt_sub; omega
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hdiff_card
        have ha_mem : a ∈ P \ B.filter (·.val < k) := ha ▸ Finset.mem_singleton_self a
        rw [Finset.mem_sdiff] at ha_mem
        have ha_lt : a.val < k := (Finset.mem_filter.mp ha_mem.1).2
        have ha_notB : a ∉ B := fun h ↦ ha_mem.2 (Finset.mem_filter.mpr ⟨h, ha_lt⟩)
        have hal : ℓ ≤ a := not_lt.mp fun hlt ↦ ha_notB (hpref a hlt)
        have hcoord := congrFun hsum ⟨a.val, ha_lt⟩
        rw [Finset.sum_apply, Finset.sum_eq_single z] at hcoord
        · have hvz : v z.1 = w := by simp [v, not_lt.mpr hzk, hm_le z.1 z.2]
          rw [hvz] at hcoord
          simpa [w, Fin.le_def.mp hal] using hcoord
        · intro y _ hyz
          by_cases hyk : y.1.val < k
          · have hne : (⟨y.1.val, hyk⟩ : Fin k) ≠ ⟨a.val, ha_lt⟩ := fun h ↦
              ha_notB ((Fin.ext (congrArg (Fin.val : Fin k → ℕ) h) : y.1 = a) ▸ y.2)
            simp [v, hyk, Pi.single_eq_of_ne' hne]
          · exfalso
            have hz1 : z.1 ∈ B.filter (k ≤ ·.val) := Finset.mem_filter.mpr ⟨z.2, hzk⟩
            have hy1 : y.1 ∈ B.filter (k ≤ ·.val) := Finset.mem_filter.mpr ⟨y.2, not_lt.mp hyk⟩
            obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hBk1
            rw [hc, Finset.mem_singleton] at hz1 hy1
            exact hyz (Subtype.ext (hy1.trans hz1.symm))
        · intro hn; exact absurd (Finset.mem_univ _) hn
      intro y
      by_cases hyk : y.1.val < k
      · have hcoord := congrFun hsum ⟨y.1.val, hyk⟩
        rw [Finset.sum_apply, Finset.sum_eq_single y] at hcoord
        · simpa [v, hyk] using hcoord
        · intro x _ hxy
          by_cases hxk : x.1.val < k
          · have hne : (⟨x.1.val, hxk⟩ : Fin k) ≠ ⟨y.1.val, hyk⟩ := fun h ↦
              hxy (Subtype.ext (Fin.ext (congrArg (Fin.val : Fin k → ℕ) h)))
            simp [v, hxk, Pi.single_eq_of_ne' hne]
          · simp [hz0 x (not_lt.mp hxk)]
        · intro hn; exact absurd (Finset.mem_univ _) hn
      · exact hz0 y (not_lt.mp hyk)
  refine Matroid.IsRepresentableOver.of_vectorMatroid (v := v)
    (Matroid.ext_isBase (by simp) fun B _ ↦ ?_)
  rw [Matroid.lowerSchubertMatroid_ground]
  let Bf : Finset (Fin n) := (Set.toFinite B).toFinset
  have hBf : (Bf : Set (Fin n)) = B := (Set.toFinite B).coe_toFinset
  have hT_ind : N.Indep (T : Set (Fin n)) := by
    rw [Matroid.vectorMatroid_indep_iff, and_iff_right (Set.subset_univ _)]
    exact (hli_iff_of_card T rfl).mpr (Finset.GaleLe.refl T)
  have hN_rk_ge : k ≤ N.rank := by
    have := hT_ind.rk_eq_ncard
    rw [Set.ncard_coe_finset] at this
    have hle := N.rk_le_rank (T : Set (Fin n))
    omega
  have hN_rk_le : N.rank ≤ k := by
    obtain ⟨B₀, hB₀⟩ := N.exists_isBase
    have hB₀_fin : B₀.Finite := Set.toFinite B₀
    let B₀f := hB₀_fin.toFinset
    have hB₀f : (B₀f : Set (Fin n)) = B₀ := hB₀_fin.coe_toFinset
    have hB₀_ind := hB₀.indep
    rw [← hB₀f, Matroid.vectorMatroid_indep_iff] at hB₀_ind
    have hle := hv_card_le B₀f hB₀_ind.2
    rw [← hB₀.ncard_eq_rank, ← hB₀f, Set.ncard_coe_finset]; exact hle
  have hN_rk : N.rank = k := le_antisymm hN_rk_le hN_rk_ge
  rw [← hBf, Matroid.lowerSchubertMatroid_isBase_coe_iff]
  constructor
  · intro hBT
    have hBk : Bf.card = k := hBT.card_eq
    have hBf_ind : N.Indep (Bf : Set (Fin n)) := by
      rw [Matroid.vectorMatroid_indep_iff, and_iff_right (Set.subset_univ _)]
      exact (hli_iff_of_card Bf hBk).mpr hBT
    refine hBf_ind.isBase_of_eRk_ge (Finset.finite_toSet Bf) ?_
    rw [hBf_ind.eRk_eq_encard, ← (Finset.finite_toSet Bf).cast_ncard_eq,
      Set.ncard_coe_finset, hBk, ← N.cast_rank_eq, hN_rk]
  · intro hBN
    have hBk : Bf.card = k := by
      have := hBN.ncard_eq_rank
      rw [Set.ncard_coe_finset, hN_rk] at this; exact this
    have hBind := hBN.indep
    rw [Matroid.vectorMatroid_indep_iff] at hBind
    exact (hli_iff_of_card Bf hBk).mp hBind.2

private lemma not_isBinary_of_two_le_gap_filter {n : ℕ} {T : Finset (Fin n)}
    (hG : 2 ≤ ((Finset.univ \ T).filter fun v : Fin n ↦ 2 ≤ (T.filter (v < ·)).card).card) :
    ¬ (Matroid.lowerSchubertMatroid T).IsBinary := by
  intro hbin
  let G := (Finset.univ \ T).filter fun v : Fin n ↦ 2 ≤ (T.filter (v < ·)).card
  have hG' : 2 ≤ G.card := hG
  have hG_ne : G.Nonempty := Finset.card_pos.mp (by omega)
  let v₁ := G.min' hG_ne
  have hv₁ : v₁ ∈ G := Finset.min'_mem G hG_ne
  have hG'_ne : (G.erase v₁).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hv₁]; omega)
  let v₂ := (G.erase v₁).min' hG'_ne
  have hv₂_er : v₂ ∈ G.erase v₁ := Finset.min'_mem (G.erase v₁) hG'_ne
  have hv₂ : v₂ ∈ G := Finset.mem_of_mem_erase hv₂_er
  have hv12 : v₁ < v₂ := lt_of_le_of_ne (Finset.min'_le G v₂ hv₂)
    (Ne.symm (Finset.mem_erase.mp hv₂_er).1)
  have hv₁_not : v₁ ∉ T := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv₁).1).2
  have hv₂_not : v₂ ∉ T := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv₂).1).2
  have hv₁_2 : 2 ≤ (T.filter (v₁ < ·)).card := (Finset.mem_filter.mp hv₁).2
  have hv₂_2 : 2 ≤ (T.filter (v₂ < ·)).card := (Finset.mem_filter.mp hv₂).2
  let S₁ := T.filter (v₁ < ·); let S₂ := T.filter (v₂ < ·)
  have hv₁_2' : 2 ≤ S₁.card := hv₁_2
  have hv₂_2' : 2 ≤ S₂.card := hv₂_2
  have hS₁_ne : S₁.Nonempty := Finset.card_pos.mp (by omega)
  have hS₂_ne : S₂.Nonempty := Finset.card_pos.mp (by omega)
  let t₁ := S₁.min' hS₁_ne; let t₂ := S₂.min' hS₂_ne
  have ht₁_mem := Finset.min'_mem S₁ hS₁_ne; have ht₂_mem := Finset.min'_mem S₂ hS₂_ne
  have ht₁_T := (Finset.mem_filter.mp ht₁_mem).1; have hv₁_t₁ := (Finset.mem_filter.mp ht₁_mem).2
  have ht₂_T := (Finset.mem_filter.mp ht₂_mem).1; have hv₂_t₂ := (Finset.mem_filter.mp ht₂_mem).2
  obtain ⟨i₁, hi₁, ht₁_B⟩ := mem_blocks_index_of_mem ht₁_T
  obtain ⟨i₂, hi₂, ht₂_B⟩ := mem_blocks_index_of_mem ht₂_T
  have hmin_eq : ∀ (v : Fin n) (hv_not : v ∉ T) (hne : (T.filter (v < ·)).Nonempty)
      (i : ℕ) (hi : i < (blocks T).length)
      (htB : (T.filter (v < ·)).min' hne ∈ (blocks T)[i]'hi),
      ((blocks T)[i]'hi).min' (getElem_blocks_nonempty i hi) = (T.filter (v < ·)).min' hne ∧
      ∀ hi_pos : 0 < i, ((blocks T)[i - 1]'(by omega)).max'
        (getElem_blocks_nonempty (i - 1) (by omega)) < v := by
    intro v hv_not hne i hi htB
    let t := (T.filter (v < ·)).min' hne
    have hvt : v < t := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
    have hmin_t : ((blocks T)[i]'hi).min' (getElem_blocks_nonempty i hi) = t := by
      refine le_antisymm (Finset.min'_le _ t htB) ?_
      by_contra hlt; push Not at hlt
      have hmin_le_v : ((blocks T)[i]'hi).min' (getElem_blocks_nonempty i hi) ≤ v := by
        by_contra hvm; push Not at hvm
        exact not_le_of_gt hlt (Finset.min'_le _ _ (Finset.mem_filter.mpr
          ⟨getElem_blocks_subset i hi (Finset.min'_mem _ _), hvm⟩))
      exact hv_not (getElem_blocks_subset i hi ((isContiguousFinset_iff.mp
        (getElem_blocks_isContiguousFinset i hi)).2 (Finset.min'_mem _ _) htB hmin_le_v hvt.le))
    refine ⟨hmin_t, fun hi_pos ↦ ?_⟩
    have hlt_t : (((blocks T)[i - 1]'(by omega)).max'
        (getElem_blocks_nonempty (i - 1) (by omega))).val + 1 < t.val :=
      val_add_one_lt_of_lt_blocks (show i - 1 < i by omega) hi
        (Finset.max'_mem _ (getElem_blocks_nonempty (i - 1) (by omega))) htB
    have hmax_le_v : ((blocks T)[i - 1]'(by omega)).max'
        (getElem_blocks_nonempty (i - 1) (by omega)) ≤ v := by
      by_contra hgt; push Not at hgt
      have hle : t ≤ ((blocks T)[i - 1]'(by omega)).max'
          (getElem_blocks_nonempty (i - 1) (by omega)) :=
        Finset.min'_le _ _ (Finset.mem_filter.mpr
          ⟨getElem_blocks_subset (i - 1) (by omega) (Finset.max'_mem _ _), hgt⟩)
      have := Fin.le_def.mp hle; omega
    exact lt_of_le_of_ne hmax_le_v fun h ↦ hv_not (h ▸ getElem_blocks_subset (i - 1) (by omega)
      (Finset.max'_mem _ _))
  obtain ⟨hmin₁, hgt₁⟩ := hmin_eq v₁ hv₁_not hS₁_ne i₁ hi₁ ht₁_B
  obtain ⟨hmin₂, hgt₂⟩ := hmin_eq v₂ hv₂_not hS₂_ne i₂ hi₂ ht₂_B
  let C₁ := insert v₁ (blockSuffix T i₁)
  let C₂ := insert v₂ (blockSuffix T i₂)
  have hC₁ : (Matroid.lowerSchubertMatroid T).IsCircuit (C₁ : Set (Fin n)) :=
    lowerSchubertMatroid_isCircuit_insert_blockSuffix ⟨i₁, hi₁⟩ (hmin₁ ▸ hv₁_t₁) hgt₁
  have hC₂ : (Matroid.lowerSchubertMatroid T).IsCircuit (C₂ : Set (Fin n)) :=
    lowerSchubertMatroid_isCircuit_insert_blockSuffix ⟨i₂, hi₂⟩ (hmin₂ ▸ hv₂_t₂) hgt₂
  have ht₁_le_t₂ : t₁ ≤ t₂ := Finset.min'_le S₁ t₂
    (Finset.mem_filter.mpr ⟨ht₂_T, lt_trans hv12 hv₂_t₂⟩)
  have hsuf₂_sub : blockSuffix T i₂ ⊆ blockSuffix T i₁ := fun y hy ↦ by
    rw [blockSuffix_eq_filter_ge_min' T hi₂, hmin₂, Finset.mem_filter] at hy
    rw [blockSuffix_eq_filter_ge_min' T hi₁, hmin₁, Finset.mem_filter]
    exact ⟨hy.1, ht₁_le_t₂.trans hy.2⟩
  have hv₁_not_C₂ : v₁ ∉ C₂ := by
    rw [Finset.mem_insert, blockSuffix_eq_filter_ge_min' T hi₂, hmin₂, Finset.mem_filter]
    rintro (h12 | ⟨_, hle⟩)
    · exact hv12.ne h12
    · exact not_le_of_gt (lt_trans hv12 hv₂_t₂) hle
  have hC_ne : (C₁ : Set (Fin n)) ≠ (C₂ : Set (Fin n)) := fun heq ↦ by
    have hv₁_mem : v₁ ∈ (C₂ : Set (Fin n)) := heq ▸ Finset.mem_coe.mpr (Finset.mem_insert_self v₁ _)
    exact hv₁_not_C₂ (Finset.mem_coe.mp hv₁_mem)
  have hdep := hbin.dep_symmDiff_of_isCircuit_of_ne hC₁ hC₂ hC_ne
  let D : Finset (Fin n) := (blockSuffix T i₁ \ blockSuffix T i₂) ∪ {v₁, v₂}
  have hsd_eq : symmDiff (C₁ : Set (Fin n)) (C₂ : Set (Fin n)) = (D : Set (Fin n)) := by
    ext x
    simp only [Set.mem_symmDiff, Finset.mem_coe, D, C₁, C₂, Finset.mem_union, Finset.mem_sdiff,
      Finset.mem_insert, Finset.mem_singleton]
    have hx_sub := @hsuf₂_sub x
    have hv1_suf : v₁ ∉ blockSuffix T i₁ := fun h ↦ hv₁_not (blockSuffix_subset T i₁ h)
    have hv2_suf : v₂ ∉ blockSuffix T i₁ := fun h ↦ hv₂_not (blockSuffix_subset T i₁ h)
    have hv1_suf2 : v₁ ∉ blockSuffix T i₂ := fun h ↦ hv₁_not (blockSuffix_subset T i₂ h)
    have hv2_suf2 : v₂ ∉ blockSuffix T i₂ := fun h ↦ hv₂_not (blockSuffix_subset T i₂ h)
    have hne12 : v₁ ≠ v₂ := hv12.ne
    by_cases hx1 : x ∈ blockSuffix T i₁ <;>
      by_cases hx2 : x ∈ blockSuffix T i₂ <;>
      by_cases hv1 : x = v₁ <;>
      by_cases hv2 : x = v₂ <;>
      simp_all
  have hsuf₂_eq_S₂ : blockSuffix T i₂ = S₂ := by
    rw [blockSuffix_eq_filter_ge_min' T hi₂, hmin₂]; ext y; simp only [S₂, Finset.mem_filter]
    exact ⟨fun ⟨hyT, hle⟩ ↦ ⟨hyT, lt_of_lt_of_le hv₂_t₂ hle⟩,
      fun ⟨hyT, hlt⟩ ↦ ⟨hyT, Finset.min'_le S₂ y (Finset.mem_filter.mpr ⟨hyT, hlt⟩)⟩⟩
  have hsuf₂_card : 2 ≤ (blockSuffix T i₂).card := hsuf₂_eq_S₂ ▸ hv₂_2
  let y₁ := (blockSuffix T i₂).min' (Finset.card_pos.mp (by omega))
  have hy₁_mem := Finset.min'_mem (blockSuffix T i₂) (Finset.card_pos.mp (by omega))
  have hy₂_ne : ((blockSuffix T i₂).erase y₁).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hy₁_mem]; omega)
  let y₂ := ((blockSuffix T i₂).erase y₁).min' hy₂_ne
  have hy₂_er := Finset.min'_mem ((blockSuffix T i₂).erase y₁) hy₂_ne
  have hy₂_mem := Finset.mem_of_mem_erase hy₂_er
  have hy12 : y₁ < y₂ := lt_of_le_of_ne (Finset.min'_le _ y₂ hy₂_mem)
    (Ne.symm (Finset.mem_erase.mp hy₂_er).1)
  have hv₂_lt_y₁ : v₂ < y₁ := by
    have hy₁_S₂ : y₁ ∈ S₂ := hsuf₂_eq_S₂ ▸ hy₁_mem
    exact (Finset.mem_filter.mp hy₁_S₂).2
  let B : Finset (Fin n) := (blockSuffix T i₁ \ blockSuffix T i₂) ∪ {y₁, y₂}
  have hB_sub : B ⊆ T := by
    refine Finset.union_subset (Finset.sdiff_subset.trans (blockSuffix_subset T i₁)) ?_
    rintro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    exacts [blockSuffix_subset T i₂ hy₁_mem, blockSuffix_subset T i₂ hy₂_mem]
  have hdisjD : Disjoint (blockSuffix T i₁ \ blockSuffix T i₂) {v₁, v₂} :=
    Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
      have hzT := blockSuffix_subset T i₁ (Finset.mem_sdiff.mp hz1).1
      rcases (by simpa using hz2 : z = v₁ ∨ z = v₂) with rfl | rfl
      exacts [hv₁_not hzT, hv₂_not hzT]
  have hdisjB : Disjoint (blockSuffix T i₁ \ blockSuffix T i₂) {y₁, y₂} :=
    Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
      have hz2' := (Finset.mem_sdiff.mp hz1).2
      rcases (by simpa using hz2 : z = y₁ ∨ z = y₂) with rfl | rfl
      exacts [hz2' hy₁_mem, hz2' hy₂_mem]
  have hDB_card : D.card = B.card := by
    dsimp only [D, B]
    rw [Finset.card_union_of_disjoint hdisjD, Finset.card_union_of_disjoint hdisjB,
      Finset.card_pair hv12.ne, Finset.card_pair hy12.ne]
  have hDB_flt : ∀ x : Fin n, (D.filter (x ≤ ·)).card ≤ (B.filter (x ≤ ·)).card := fun x ↦ by
    dsimp only [D, B]
    rw [Finset.filter_union, Finset.filter_union,
      Finset.card_union_of_disjoint
        (hdisjD.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
      Finset.card_union_of_disjoint
        (hdisjB.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    refine Nat.add_le_add_left ?_ _
    by_cases hxy₁ : x ≤ y₁
    · have h2 : ({y₁, y₂} : Finset (Fin n)).filter (x ≤ ·) = {y₁, y₂} :=
        Finset.filter_true_of_mem fun z hz ↦ by
          rcases (by simpa using hz : z = y₁ ∨ z = y₂) with rfl | rfl
          exacts [hxy₁, hxy₁.trans hy12.le]
      rw [h2, Finset.card_pair hy12.ne]
      exact (Finset.card_filter_le _ _).trans (Finset.card_pair hv12.ne).le
    · have hxv₂ : v₂ < x := lt_trans hv₂_lt_y₁ (not_le.mp hxy₁)
      have hxv₁ : v₁ < x := lt_trans hv12 hxv₂
      have he : ({v₁, v₂} : Finset (Fin n)).filter (x ≤ ·) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun z hz ↦ by
          rcases (by simpa using hz : z = v₁ ∨ z = v₂) with rfl | rfl
          exacts [not_le_of_gt hxv₁, not_le_of_gt hxv₂]
      rw [he, Finset.card_empty]; exact Nat.zero_le _
  have hindD : (Matroid.lowerSchubertMatroid T).Indep (D : Set (Fin n)) := by
    rw [lowerSchubertMatroid_indep_iff_card_filter_ge]
    exact ⟨hDB_card.symm ▸ Finset.card_le_card hB_sub,
      fun x ↦ (hDB_flt x).trans (Finset.card_le_card (Finset.filter_subset_filter _ hB_sub))⟩
  exact hdep.not_indep (hsd_eq ▸ hindD)

/-- **Sharp repair of `\label{lem:binary}`**: on `Fin n`, a defining basis `T` yields a binary
shifted matroid `Matroid.lowerSchubertMatroid T` if and only if `T` is an initial prefix
`Finset.univ.filter (·.val < T.card)` or a punctured initial prefix plus tail
`((Finset.univ.filter (·.val < T.card)).erase ℓ) ∪ {m}` with `ℓ.val < T.card ≤ m.val`. -/
theorem lowerSchubertMatroid_isBinary_iff {n : ℕ} {T : Finset (Fin n)} :
    (Matroid.lowerSchubertMatroid T).IsBinary ↔
      T = Finset.univ.filter (·.val < T.card) ∨
        ∃ ℓ m : Fin n, ℓ.val < T.card ∧ T.card ≤ m.val ∧
          T = ((Finset.univ.filter (·.val < T.card)).erase ℓ) ∪ {m} := by
  constructor
  · intro hbin
    rw [← gap_filter_card_le_one_iff T]
    by_contra hgt; push Not at hgt
    exact not_isBinary_of_two_le_gap_filter hgt hbin
  · rintro (hinit | ⟨ℓ, m, hℓ, hm, hpunc⟩)
    · exact isBinary_of_initialPrefix T hinit
    · exact isBinary_of_puncturedPrefix hℓ hm hpunc

/-- Every binary shifted matroid (`\label{thrm:DO}` item 3, L864–869) has at most `2` blocks after
contracting its coloops. -/
theorem binary_implies_reducedColoopShift_le_two {n : ℕ} [NeZero n] {T : Finset (Fin n)}
    (hT : T.Nonempty) (hB : (Matroid.lowerSchubertMatroid T).IsBinary) :
    (blocks (FlaggedWeyl.reducedColoopShift T)).length ≤ 2 := by
  rcases lowerSchubertMatroid_isBinary_iff.mp hB with hinit | ⟨ℓ, m, hℓ, hm, hpunc⟩
  · have hsub : T ⊆ FlaggedWeyl.initialPrefixFinset T := fun x hx ↦ by
      rw [FlaggedWeyl.mem_initialPrefixFinset_iff]; intro y hyx
      rw [hinit] at hx ⊢
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        lt_of_le_of_lt hyx (Finset.mem_filter.mp hx).2⟩
    have hc0 : (FlaggedWeyl.reducedColoopShift T).card = 0 := by
      rw [FlaggedWeyl.card_reducedColoopShift,
        FlaggedWeyl.reducedColumn_eq_sdiff_initialPrefixFinset,
        Finset.sdiff_eq_empty_iff_subset.mpr hsub, Finset.card_empty]
    exact (length_blocks_le_card _).trans (by omega)
  · have h_len_le : ∀ (L : List (Finset (Fin n))),
        (∀ B ∈ L, IsContiguousFinset B) →
        (∀ (r : ℕ) (hr : r + 1 < L.length), ∀ x ∈ L[r], ∀ y ∈ L[r + 1], x.val + 1 < y.val) →
        L.foldr (· ∪ ·) ∅ = T → (blocks T).length = L.length := fun L hc hs hu ↦ by
      rw [← eq_blocks_of_forall_lt hc hs hu]
    let k := T.card
    let P := Finset.univ.filter fun i : Fin n ↦ i.val < k
    have hk_lt_n : k < n := lt_of_le_of_lt hm m.isLt
    by_cases hℓ0 : ℓ.val = 0
    · have hℓ_eq : ℓ = 0 := Fin.ext hℓ0
      have h0_not : (0 : Fin n) ∉ T := by
        rw [hpunc, Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
        rintro (⟨h, _⟩ | h)
        · exact h hℓ_eq.symm
        · have := congrArg Fin.val h; dsimp at this; omega
      rw [length_blocks_reducedColoopShift_of_zero_notMem h0_not]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hT.card_pos) with hk1 | hk2
      · have hT_eq : T = Finset.Icc m m := by
          rw [hpunc, Finset.Icc_self]; ext x
          simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
            true_and, Finset.mem_singleton, hℓ_eq]
          exact ⟨by rintro (⟨h1, h2⟩ | rfl); exacts [False.elim (h1 (Fin.ext (by omega))), rfl],
            Or.inr⟩
        have hL := h_len_le [Finset.Icc m m]
          (fun _ hB ↦ (List.mem_singleton.mp hB) ▸ isContiguousFinset_Icc le_rfl)
          (fun r hr ↦ by simp at hr) (by simpa using hT_eq.symm)
        rw [hL]; simp
      · let a₁ : Fin n := ⟨1, by omega⟩; let b₁ : Fin n := ⟨k - 1, by omega⟩
        have hab₁ : a₁ ≤ b₁ := Fin.le_def.mpr (by dsimp [a₁, b₁]; omega)
        rcases eq_or_lt_of_le hm with hmk | hkm
        · have hT_eq : T = Finset.Icc a₁ m := by
            rw [hpunc]; ext x
            simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
              true_and, Finset.mem_singleton, Finset.mem_Icc, Fin.ext_iff, Fin.le_def]
            dsimp [a₁]; omega
          have hL := h_len_le [Finset.Icc a₁ m]
            (fun _ hB ↦ (List.mem_singleton.mp hB) ▸
              isContiguousFinset_Icc (Fin.le_def.mpr (by dsimp [a₁]; omega)))
            (fun r hr ↦ by simp at hr) (by simpa using hT_eq.symm)
          rw [hL]; simp
        · have hT_eq : T = Finset.Icc a₁ b₁ ∪ Finset.Icc m m := by
            rw [hpunc, Finset.Icc_self]; ext x
            simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
              true_and, Finset.mem_singleton, Finset.mem_Icc, Fin.ext_iff, Fin.le_def]
            dsimp [a₁, b₁]; omega
          have hL := h_len_le [Finset.Icc a₁ b₁, Finset.Icc m m]
            (fun B hB ↦ by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
              rcases hB with rfl | rfl
              exacts [isContiguousFinset_Icc hab₁, isContiguousFinset_Icc le_rfl])
            (fun r hr x hx y hy ↦ by
              obtain rfl : r = 0 := by simp at hr; omega
              simp only [List.getElem_cons_zero, List.getElem_cons_succ, Finset.mem_Icc,
                Fin.le_def] at hx hy
              dsimp [b₁] at hx; omega)
            (by simpa using hT_eq.symm)
          rw [hL]; simp
    · have h0_mem : (0 : Fin n) ∈ T := by
        rw [hpunc]; refine Finset.mem_union_left _ (Finset.mem_erase.mpr
          ⟨Fin.ne_of_val_ne (Ne.symm hℓ0), Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hℓ0 |>.trans hℓ⟩⟩)
      rw [length_blocks_reducedColoopShift_of_zero_mem h0_mem]
      let b₀ : Fin n := ⟨ℓ.val - 1, by omega⟩
      have hab₀ : (0 : Fin n) ≤ b₀ := Fin.zero_le _
      rcases eq_or_lt_of_le (show ℓ.val + 1 ≤ k from hℓ) with hadj | hgap
      · have hT_eq : T = Finset.Icc 0 b₀ ∪ Finset.Icc m m := by
          rw [hpunc, Finset.Icc_self]; ext x
          simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
            true_and, Finset.mem_singleton, Finset.mem_Icc, Fin.ext_iff, Fin.le_def, Fin.val_zero]
          dsimp [b₀]; omega
        have hL := h_len_le [Finset.Icc 0 b₀, Finset.Icc m m]
          (fun B hB ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
            rcases hB with rfl | rfl
            exacts [isContiguousFinset_Icc hab₀, isContiguousFinset_Icc le_rfl])
          (fun r hr x hx y hy ↦ by
            obtain rfl : r = 0 := by simp at hr; omega
            simp only [List.getElem_cons_zero, List.getElem_cons_succ, Finset.mem_Icc,
              Fin.le_def] at hx hy
            dsimp [b₀] at hx; omega)
          (by simpa using hT_eq.symm)
        rw [hL]; simp
      · let a₁ : Fin n := ⟨ℓ.val + 1, by omega⟩; let b₁ : Fin n := ⟨k - 1, by omega⟩
        have hab₁ : a₁ ≤ b₁ := Fin.le_def.mpr (by dsimp [a₁, b₁]; omega)
        rcases eq_or_lt_of_le hm with hmk | hkm
        · have hT_eq : T = Finset.Icc 0 b₀ ∪ Finset.Icc a₁ m := by
            rw [hpunc]; ext x
            simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
              true_and, Finset.mem_singleton, Finset.mem_Icc, Fin.ext_iff, Fin.le_def, Fin.val_zero]
            dsimp [b₀, a₁]; omega
          have hL := h_len_le [Finset.Icc 0 b₀, Finset.Icc a₁ m]
            (fun B hB ↦ by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
              rcases hB with rfl | rfl
              exacts [isContiguousFinset_Icc hab₀,
                isContiguousFinset_Icc (hab₁.trans (Fin.le_def.mpr (by dsimp [b₁]; omega)))])
            (fun r hr x hx y hy ↦ by
              obtain rfl : r = 0 := by simp at hr; omega
              simp only [List.getElem_cons_zero, List.getElem_cons_succ, Finset.mem_Icc,
                Fin.le_def] at hx hy
              dsimp [b₀, a₁] at hx hy; omega)
            (by simpa using hT_eq.symm)
          rw [hL]; simp
        · have hT_eq : T = Finset.Icc 0 b₀ ∪ (Finset.Icc a₁ b₁ ∪ Finset.Icc m m) := by
            rw [hpunc, Finset.Icc_self]; ext x
            simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
              true_and, Finset.mem_singleton, Finset.mem_Icc, Fin.ext_iff, Fin.le_def, Fin.val_zero]
            dsimp [b₀, a₁, b₁]; omega
          have hL := h_len_le [Finset.Icc 0 b₀, Finset.Icc a₁ b₁, Finset.Icc m m]
            (fun B hB ↦ by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
              rcases hB with rfl | rfl | rfl
              exacts [isContiguousFinset_Icc hab₀, isContiguousFinset_Icc hab₁,
                isContiguousFinset_Icc le_rfl])
            (fun r hr x hx y hy ↦ by
              rcases (by simp at hr; omega : r = 0 ∨ r = 1) with rfl | rfl
              · simp only [List.getElem_cons_zero, List.getElem_cons_succ, Finset.mem_Icc,
                  Fin.le_def] at hx hy
                dsimp [b₀, a₁] at hx hy; omega
              · simp only [List.getElem_cons_succ, List.getElem_cons_zero, Finset.mem_Icc,
                  Fin.le_def] at hx hy
                dsimp [b₁] at hx; omega)
            (by simpa using hT_eq.symm)
          rw [hL]; simp

end Papers.arxiv_2408_07810
