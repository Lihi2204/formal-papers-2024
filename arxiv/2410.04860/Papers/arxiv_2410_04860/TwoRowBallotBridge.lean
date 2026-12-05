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

public import Papers.arxiv_2410_04860.BallotWordComaj

/-!
# Ballot-Word and Monotone-Threshold Bridge for Two-Row Set-Valued Tableaux

This module establishes the bijection between two-row rectangular set-valued standard Young
tableaux `SetValuedSYT (twoRowRect b) k` and valid ballot-word / threshold-list / corner-choice
triples `ValidWTR b k`, together with the exact identification of `topRowEntryCount` and
`SetValuedSYT.comaj` (`arXiv:2410.04860`, Section 8.1, lines 927–973):
1. `Papers.arxiv_2410_04860.standardTwoRowRectEquivBallotWord`: bijection between
   `StandardYoungTableau (twoRowRect b)` and `ballotGen 0 b b`, and initial subshape formula
   `initialSubshape_standardTwoRowRect_eq`.
2. `Papers.arxiv_2410_04860.ValidWTR` and
   `Papers.arxiv_2410_04860.twoRowRectTripleEquivWTR`: equivalence from
   `SetValuedSYTTriple (twoRowRect b) k` to `ValidWTR b k`.
3. `Papers.arxiv_2410_04860.topRowEntryCount_twoRowRect` and
   `Papers.arxiv_2410_04860.comaj_twoRowRect_eq_listComaj`, plus summation helpers
   `sum_subtype_eq_sum_ite`, `sum_subtype_list_nodup`, and `boolChoiceIte_eq_prod`.

All declarations are proved under standard Lean axioms.

## Source correspondence

Anchored to `Paper__Clean_for_ArXiv_.tex` (`arXiv:2410.04860v2`,
Section 8.1, lines 927–973).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_04860

open Order TauCeti

/-! ### Standard two-row tableaux and ballot words -/

private noncomputable def cellAt {b : ℕ} (T : StandardYoungTableau (twoRowRect b))
    (s : Fin (2 * b)) : ↥(twoRowRect b).cells :=
  T.toTableau.symm (finCongr (card_twoRowRect b).symm s)

private noncomputable def posOfCell {b : ℕ} (T : StandardYoungTableau (twoRowRect b))
    (c : ↥(twoRowRect b).cells) : Fin (2 * b) :=
  finCongr (card_twoRowRect b) (T c)

private noncomputable def wordOfStd {b : ℕ} (T : StandardYoungTableau (twoRowRect b)) :
    Fin (2 * b) → Bool :=
  fun s ↦ decide ((cellAt T s).1.1 = 1)

private lemma cellAt_posOfCell {b : ℕ} (T : StandardYoungTableau (twoRowRect b))
    (c : ↥(twoRowRect b).cells) : cellAt T (posOfCell T c) = c := by
  apply T.toTableau.injective; apply Fin.ext; simp [cellAt, posOfCell]

private lemma posOfCell_cellAt {b : ℕ} (T : StandardYoungTableau (twoRowRect b))
    (s : Fin (2 * b)) : posOfCell T (cellAt T s) = s := by
  change finCongr _ (T.toTableau (T.toTableau.symm (finCongr _ s))) = s; simp

private lemma cellAt_eq_row_zero_or_one {b : ℕ} (T : StandardYoungTableau (twoRowRect b))
    (s : Fin (2 * b)) : (cellAt T s).1.1 = 0 ∨ (cellAt T s).1.1 = 1 := by
  rcases (mem_twoRow_iff le_rfl).mp (cellAt T s).2 with ⟨h, _⟩ | ⟨h, _⟩ <;>
    [exact Or.inl h; exact Or.inr h]

private lemma wordOfStd_eq_iff {b : ℕ} (T : StandardYoungTableau (twoRowRect b))
    (s₁ s₂ : Fin (2 * b)) :
    wordOfStd T s₁ = wordOfStd T s₂ ↔ (cellAt T s₁).1.1 = (cellAt T s₂).1.1 := by
  rcases cellAt_eq_row_zero_or_one T s₁ with h1 | h1 <;>
    rcases cellAt_eq_row_zero_or_one T s₂ with h2 | h2 <;> simp [wordOfStd, h1, h2]

private lemma take_count_ofFn {m : ℕ} (w : Fin m → Bool) (c : Bool) (p : ℕ) :
    ((List.ofFn w).take p).count c =
      (Finset.univ.filter fun s : Fin m ↦ s.val < p ∧ w s = c).card := by
  have h : ∀ (l : List Bool), (l.take p).count c =
      (Finset.univ.filter fun i : Fin l.length ↦ i.val < p ∧ l[i.val] = c).card := by
    intro l
    induction l generalizing p with
    | nil => simp
    | cons a l ih =>
      cases p with
      | zero => simp
      | succ p =>
        rw [List.take_succ_cons, List.count_cons, ih p, Finset.card_filter]
        conv_rhs =>
          rw [Finset.card_filter]; simp only [List.length_cons]; rw [Fin.sum_univ_succ]
          simp only [Fin.val_zero, Nat.zero_lt_succ, true_and, List.getElem_cons_zero,
            Fin.val_succ, Nat.add_lt_add_iff_right, List.getElem_cons_succ]
        cases a <;> cases c <;> simp [add_comm]
  rw [h (List.ofFn w)]
  refine Finset.card_bij
    (fun i _ ↦ ⟨i.val, by have hi := i.isLt; simp only [List.length_ofFn] at hi; exact hi⟩)
    (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp hi).2.1, by simpa using (Finset.mem_filter.mp hi).2.2⟩)
    (fun _ _ _ _ heq ↦ Fin.ext (congrArg (Fin.val : Fin m → ℕ) heq))
    (fun s hs ↦ ⟨⟨s.val, by simp⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp hs).2.1, by simpa using (Finset.mem_filter.mp hs).2.2⟩, Fin.ext rfl⟩)

private lemma row_strict_listPrefCount {b : ℕ} (T : StandardYoungTableau (twoRowRect b))
    (s : Fin (2 * b)) :
    listPrefCount (List.ofFn (wordOfStd T)) (wordOfStd T s) s.val = (cellAt T s).1.2 := by
  rw [listPrefCount_def, take_count_ofFn]
  let c := cellAt T s
  refine (Finset.card_bij (fun x _ ↦ (cellAt T x).1.2)
    (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ hcol ↦ ?_) (fun j hj ↦ ?_)).trans
    (Finset.card_range c.1.2)
  · rcases Finset.mem_filter.mp hx with ⟨_, hx_lt, hx_w⟩
    have hrow : (cellAt T x).1.1 = c.1.1 := (wordOfStd_eq_iff T x s).mp hx_w
    refine Finset.mem_range.mpr ?_; by_contra hge
    rcases eq_or_lt_of_le (le_of_not_gt hge) with heq | hgt
    · have : x = s := by
        calc x = posOfCell T (cellAt T x) := (posOfCell_cellAt T x).symm
          _ = posOfCell T c := by rw [Subtype.ext (Prod.ext hrow heq.symm)]
          _ = s := posOfCell_cellAt T s
      omega
    · have hcx_mem : (c.1.1, (cellAt T x).1.2) ∈ twoRowRect b := by
        rcases (mem_twoRow_iff le_rfl).mp (cellAt T x).2 with ⟨h0, hj⟩ | ⟨h1, hj⟩
        · exact (mem_twoRow_iff le_rfl).mpr (Or.inl ⟨hrow ▸ h0, hj⟩)
        · exact (mem_twoRow_iff le_rfl).mpr (Or.inr ⟨hrow ▸ h1, hj⟩)
      have hlt := T.row_strict hgt hcx_mem
      have hc_sub : (⟨(c.1.1, c.1.2), (twoRowRect b).up_left_mem le_rfl hgt.le hcx_mem⟩ :
          ↥(twoRowRect b).cells) = c := Subtype.ext (Prod.ext rfl rfl)
      have hx_sub : (⟨(c.1.1, (cellAt T x).1.2), hcx_mem⟩ : ↥(twoRowRect b).cells) =
          cellAt T x := Subtype.ext (Prod.ext hrow.symm rfl)
      rw [hc_sub, hx_sub] at hlt
      have hlt' : posOfCell T c < posOfCell T (cellAt T x) := Fin.lt_def.mpr (Fin.lt_def.mp hlt)
      rw [posOfCell_cellAt, posOfCell_cellAt] at hlt'; have hval : s.val < x.val := hlt'; omega
  · have hrow : (cellAt T x₁).1.1 = (cellAt T x₂).1.1 :=
      (wordOfStd_eq_iff T x₁ x₂).mp
        ((Finset.mem_filter.mp hx₁).2.2.trans (Finset.mem_filter.mp hx₂).2.2.symm)
    calc x₁ = posOfCell T (cellAt T x₁) := (posOfCell_cellAt T x₁).symm
      _ = posOfCell T (cellAt T x₂) := by rw [Subtype.ext (Prod.ext hrow hcol)]
      _ = x₂ := posOfCell_cellAt T x₂
  · have hj_lt := Finset.mem_range.mp hj
    let c' : ↥(twoRowRect b).cells := ⟨(c.1.1, j), (twoRowRect b).up_left_mem le_rfl hj_lt.le c.2⟩
    let x := posOfCell T c'
    have hcx : cellAt T x = c' := cellAt_posOfCell T c'
    have hlt := T.row_strict hj_lt (show (c.1.1, c.1.2) ∈ twoRowRect b from c.2)
    have hx_lt : x.val < s.val := by
      rw [show s = posOfCell T c from (posOfCell_cellAt T s).symm]; exact Fin.lt_def.mp hlt
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_lt,
      (wordOfStd_eq_iff T x s).mpr (by rw [hcx])⟩, by rw [hcx]⟩

private lemma ballotWord_len {b : ℕ} {w : List Bool} (hw : w ∈ ballotGen 0 b b) :
    w.length = 2 * b := by
  obtain ⟨hlen, _⟩ := (isBallotWord_iff 0 b b w).mp ((mem_ballotGen_iff 0 b b w).mp hw)
  omega

private lemma ballotWord_pref_tot {b : ℕ} {w : List Bool} (hw : w ∈ ballotGen 0 b b) :
    listPrefCount w false (2 * b) = b ∧ listPrefCount w true (2 * b) = b := by
  obtain ⟨hlen, hcnt, _⟩ := (isBallotWord_iff 0 b b w).mp ((mem_ballotGen_iff 0 b b w).mp hw)
  have hlen' : w.length = 2 * b := by omega
  have hf : listPrefCount w false (2 * b) = b := by
    rw [listPrefCount_def, List.take_of_length_le (le_of_eq hlen')]; exact hcnt
  have htot := listPrefCount_add_compl w (le_of_eq hlen'.symm)
  exact ⟨hf, by omega⟩

private lemma bool_eq_of_ite_zero_one {a b : Bool}
    (h : (if a = true then (1 : ℕ) else 0) = if b = true then 1 else 0) : a = b := by
  cases a <;> cases b <;> simp_all

private noncomputable def ballotCellEquiv (b : ℕ) (w : List Bool) (hw : w ∈ ballotGen 0 b b) :
    Fin (2 * b) ≃ ↥(twoRowRect b).cells :=
  have hlen : w.length = 2 * b := ballotWord_len hw
  have htot := ballotWord_pref_tot hw
  let toCell : Fin (2 * b) → ↥(twoRowRect b).cells := fun s ↦
    ⟨(if w.getD s.val false then 1 else 0, listPrefCount w (w.getD s.val false) s.val),
      (mem_twoRow_iff le_rfl).mpr (by
        have hlt := listPrefCount_lt_of_getD w (by omega) s.isLt
        cases hws : w.getD s.val false
        · exact Or.inl ⟨rfl, by rw [hws] at hlt; omega⟩
        · exact Or.inr ⟨rfl, by rw [hws] at hlt; omega⟩)⟩
  have hinj : Function.Injective toCell := fun s₁ s₂ h ↦ by
    have h1 := congrArg (fun x : ↥(twoRowRect b).cells ↦ x.1.1) h
    have h2 := congrArg (fun x : ↥(twoRowRect b).cells ↦ x.1.2) h
    dsimp only [toCell] at h1 h2
    have h1' : (if w.getD s₁.val false = true then (1 : ℕ) else 0) =
        if w.getD s₂.val false = true then 1 else 0 := h1
    have hws : w.getD s₁.val false = w.getD s₂.val false := bool_eq_of_ite_zero_one h1'
    rcases lt_trichotomy s₁ s₂ with hlt | heq | hgt
    · have hlt' := listPrefCount_lt_of_getD w (by omega) hlt; rw [hws] at hlt' h2; omega
    · exact heq
    · have hlt' := listPrefCount_lt_of_getD w (by omega) hgt; rw [← hws] at hlt' h2; omega
  Equiv.ofBijective toCell ((Fintype.bijective_iff_injective_and_card toCell).mpr
    ⟨hinj, by rw [Fintype.card_fin, SetValuedSYT.card_cells_eq, card_twoRowRect]⟩)

private lemma ballotCellEquiv_apply {b : ℕ} {w : List Bool} (hw : w ∈ ballotGen 0 b b)
    (s : Fin (2 * b)) :
    (ballotCellEquiv b w hw s).1 =
      (if w.getD s.val false then 1 else 0, listPrefCount w (w.getD s.val false) s.val) := rfl

private lemma ballotCellEquiv_symm_props {b : ℕ} {w : List Bool} (hw : w ∈ ballotGen 0 b b)
    (c : ↥(twoRowRect b).cells) :
    w.getD ((ballotCellEquiv b w hw).symm c).val false = decide (c.1.1 = 1) ∧
    listPrefCount w (decide (c.1.1 = 1)) ((ballotCellEquiv b w hw).symm c).val = c.1.2 := by
  have hc := congrArg Subtype.val ((ballotCellEquiv b w hw).apply_symm_apply c)
  rw [ballotCellEquiv_apply] at hc
  have h1 := congrArg Prod.fst hc; have h2 := congrArg Prod.snd hc; dsimp only at h1 h2
  have h1' : (if w.getD ((ballotCellEquiv b w hw).symm c).val false = true then (1 : ℕ) else 0) =
      c.1.1 := h1
  have hws : w.getD ((ballotCellEquiv b w hw).symm c).val false = decide (c.1.1 = 1) := by
    rcases (mem_twoRow_iff le_rfl).mp c.2 with ⟨hr, _⟩ | ⟨hr, _⟩
    · rw [hr]; cases h : w.getD ((ballotCellEquiv b w hw).symm c).val false
      · rfl
      · exfalso; rw [h, hr] at h1'; exact absurd h1' (by decide)
    · rw [hr]; cases h : w.getD ((ballotCellEquiv b w hw).symm c).val false
      · exfalso; rw [h, hr] at h1'; exact absurd h1' (by decide)
      · rfl
  exact ⟨hws, by rw [← hws]; exact h2⟩

private noncomputable def ballotToSYT (b : ℕ) (w : List Bool) (hw : w ∈ ballotGen 0 b b) :
    StandardYoungTableau (twoRowRect b) where
  toTableau := (ballotCellEquiv b w hw).symm.trans (finCongr (card_twoRowRect b).symm)
  row_strict' {i j₁ j₂} hj hcell := by
    let c₁ : ↥(twoRowRect b).cells := ⟨(i, j₁), (twoRowRect b).up_left_mem le_rfl hj.le hcell⟩
    let c₂ : ↥(twoRowRect b).cells := ⟨(i, j₂), hcell⟩
    have hp₁ := ballotCellEquiv_symm_props hw c₁; have hp₂ := ballotCellEquiv_symm_props hw c₂
    apply Fin.lt_def.mpr
    simp only [Equiv.trans_apply, finCongr_apply, Fin.val_cast]
    by_contra hge
    have hle := listPrefCount_mono w (decide (i = 1)) (le_of_not_gt hge)
    change _ ∧ listPrefCount w (decide (i = 1)) ((ballotCellEquiv b w hw).symm c₁).val = j₁ at hp₁
    change _ ∧ listPrefCount w (decide (i = 1)) ((ballotCellEquiv b w hw).symm c₂).val = j₂ at hp₂
    rw [hp₁.2, hp₂.2] at hle; omega
  col_strict' {i₁ i₂ j} hi hcell := by
    rcases (mem_twoRow_iff le_rfl).mp hcell with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · omega
    · have hi₁ : i₁ = 0 := by omega
      subst hi₁
      have hlen : w.length = 2 * b := ballotWord_len hw
      let c₁ : ↥(twoRowRect b).cells := ⟨(0, j), (twoRowRect b).up_left_mem hi.le le_rfl hcell⟩
      let c₂ : ↥(twoRowRect b).cells := ⟨(1, j), hcell⟩
      let s₁ := ((ballotCellEquiv b w hw).symm c₁).val
      let s₂ := ((ballotCellEquiv b w hw).symm c₂).val
      have hp₁ : w.getD s₁ false = false ∧ listPrefCount w false s₁ = j :=
        ballotCellEquiv_symm_props hw c₁
      have hp₂ : w.getD s₂ false = true ∧ listPrefCount w true s₂ = j :=
        ballotCellEquiv_symm_props hw c₂
      have hne : s₁ ≠ s₂ := fun hv ↦ by
        have hget := congrArg (w.getD · false) hv
        rw [hp₁.1, hp₂.1] at hget; exact absurd hget (by decide)
      apply Fin.lt_def.mpr
      simp only [Equiv.trans_apply, finCongr_apply, Fin.val_cast]
      change s₁ < s₂
      by_contra hge
      have hs₂_lt : s₂ < w.length := by
        change ((ballotCellEquiv b w hw).symm c₂).val < w.length; omega
      have hpref₂ := listPrefCount_succ_getD w hs₂_lt
      rw [hp₂.1, hp₂.2] at hpref₂
      have hle := (ballotGen_prefCount_le hw (s₂ + 1)).trans
        (listPrefCount_mono w false (t := s₁) (by omega))
      rw [hpref₂, hp₁.2] at hle; omega

private lemma cellAt_ballotToSYT {b : ℕ} {w : List Bool} (hw : w ∈ ballotGen 0 b b)
    (s : Fin (2 * b)) : cellAt (ballotToSYT b w hw) s = ballotCellEquiv b w hw s := by
  change (((ballotCellEquiv b w hw).symm.trans (finCongr _)).symm) (finCongr _ s) = _
  rw [Equiv.symm_trans_apply, Equiv.symm_symm]; simp

private lemma posOfCell_ballotToSYT_val {b : ℕ} {w : List Bool} (hw : w ∈ ballotGen 0 b b)
    (c : ↥(twoRowRect b).cells) :
    (posOfCell (ballotToSYT b w hw) c).val = ((ballotCellEquiv b w hw).symm c).val := rfl

private lemma cellAt_col_lt {b : ℕ} (T : StandardYoungTableau (twoRowRect b)) (s : Fin (2 * b)) :
    (cellAt T s).1.2 < b := by
  rcases (mem_twoRow_iff le_rfl).mp (cellAt T s).2 with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h

private lemma wordOfStd_mem_ballotGen {b : ℕ} (T : StandardYoungTableau (twoRowRect b)) :
    List.ofFn (wordOfStd T) ∈ ballotGen 0 b b := by
  refine (mem_ballotGen_iff 0 b b _).mpr
    ((isBallotWord_iff 0 b b _).mpr ⟨by simp [two_mul], ?_, fun p _ ↦ ?_⟩)
  · rw [← List.take_of_length_le (show (List.ofFn (wordOfStd T)).length ≤ 2 * b by simp),
      take_count_ofFn]
    refine (Finset.card_bij (fun x _ ↦ (cellAt T x).1.2)
      (fun x _ ↦ Finset.mem_range.mpr (cellAt_col_lt T x))
      (fun x₁ hx₁ x₂ hx₂ hcol ↦ by
        have hr : ∀ x, wordOfStd T x = false → (cellAt T x).1.1 = 0 := fun x hx ↦ by
          rcases cellAt_eq_row_zero_or_one T x with h0 | h1
          · exact h0
          · simp [wordOfStd, h1] at hx
        calc x₁ = posOfCell T (cellAt T x₁) := (posOfCell_cellAt T x₁).symm
          _ = posOfCell T (cellAt T x₂) := by
            rw [Subtype.ext (Prod.ext ((hr x₁ (Finset.mem_filter.mp hx₁).2.2).trans
              (hr x₂ (Finset.mem_filter.mp hx₂).2.2).symm) hcol)]
          _ = x₂ := posOfCell_cellAt T x₂)
      (fun j hj ↦ by
        let c₀ : ↥(twoRowRect b).cells :=
          ⟨(0, j), (mem_twoRow_iff le_rfl).mpr (Or.inl ⟨rfl, Finset.mem_range.mp hj⟩)⟩
        exact ⟨posOfCell T c₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (posOfCell T c₀).isLt,
          by rw [wordOfStd, cellAt_posOfCell]; rfl⟩, by rw [cellAt_posOfCell]⟩)).trans
      (Finset.card_range b)
  · rw [take_count_ofFn, take_count_ofFn, add_zero]
    refine Finset.card_le_card_of_injOn
      (fun x ↦ posOfCell T ⟨(0, (cellAt T x).1.2),
        (mem_twoRow_iff le_rfl).mpr (Or.inl ⟨rfl, cellAt_col_lt T x⟩)⟩)
      (fun x hx ↦ by
        rcases Finset.mem_filter.mp hx with ⟨_, hx_lt, hxw⟩
        have hx1 : (cellAt T x).1.1 = 1 := of_decide_eq_true (by simpa [wordOfStd] using hxw)
        let c₀ : ↥(twoRowRect b).cells :=
          ⟨(0, (cellAt T x).1.2), (mem_twoRow_iff le_rfl).mpr (Or.inl ⟨rfl, cellAt_col_lt T x⟩)⟩
        have hmem1 : (1, (cellAt T x).1.2) ∈ twoRowRect b :=
          (Prod.ext hx1 rfl : (cellAt T x).1 = (1, (cellAt T x).1.2)) ▸ (cellAt T x).2
        have hcol := T.col_strict (by decide : 0 < 1) hmem1
        have hsub : (⟨(1, (cellAt T x).1.2), hmem1⟩ : ↥(twoRowRect b).cells) = cellAt T x :=
          Subtype.ext (Prod.ext hx1.symm rfl)
        rw [hsub] at hcol
        have hlt : (posOfCell T c₀).val < x.val := by
          rw [show x = posOfCell T (cellAt T x) from (posOfCell_cellAt T x).symm]
          exact Fin.lt_def.mp hcol
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt.trans hx_lt,
          by rw [wordOfStd, cellAt_posOfCell]; rfl⟩))
      (fun x₁ hx₁ x₂ hx₂ heq ↦ by
        have h1 : (cellAt T x₁).1.1 = 1 :=
          of_decide_eq_true (by simpa [wordOfStd] using (Finset.mem_filter.mp hx₁).2.2)
        have h2 : (cellAt T x₂).1.1 = 1 :=
          of_decide_eq_true (by simpa [wordOfStd] using (Finset.mem_filter.mp hx₂).2.2)
        have hcol := congrArg (fun x ↦ (cellAt T x).1.2) heq
        rw [cellAt_posOfCell, cellAt_posOfCell] at hcol
        calc x₁ = posOfCell T (cellAt T x₁) := (posOfCell_cellAt T x₁).symm
          _ = posOfCell T (cellAt T x₂) := by
            rw [Subtype.ext (Prod.ext (h1.trans h2.symm) hcol)]
          _ = x₂ := posOfCell_cellAt T x₂)

/-- Bijection between `StandardYoungTableau (twoRowRect b)` and ballot words in
`ballotGen 0 b b`. -/
noncomputable def standardTwoRowRectEquivBallotWord (b : ℕ) :
    StandardYoungTableau (twoRowRect b) ≃ {w : List Bool // w ∈ ballotGen 0 b b} where
  toFun T := ⟨List.ofFn (wordOfStd T), wordOfStd_mem_ballotGen T⟩
  invFun := fun ⟨w, hw⟩ ↦ ballotToSYT b w hw
  left_inv T := by
    ext c
    let s := posOfCell T c
    have hcell :
        ballotCellEquiv b (List.ofFn (wordOfStd T)) (wordOfStd_mem_ballotGen T) s = c := by
      apply Subtype.ext; rw [ballotCellEquiv_apply]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp), Option.getD_some,
        List.getElem_ofFn]
      have hcol := row_strict_listPrefCount T s; rw [cellAt_posOfCell] at hcol
      have hrow : (if wordOfStd T s then 1 else 0) = c.1.1 := by
        rw [wordOfStd, cellAt_posOfCell]
        rcases (mem_twoRow_iff le_rfl).mp c.2 with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
      exact Prod.ext hrow hcol
    change ((finCongr (card_twoRowRect b).symm
      ((ballotCellEquiv b _ (wordOfStd_mem_ballotGen T)).symm c)).val) = (T c).val
    rw [finCongr_apply, Fin.val_cast,
      (ballotCellEquiv b _ (wordOfStd_mem_ballotGen T)).symm_apply_eq.mpr hcell.symm]; rfl
  right_inv := fun ⟨w, hw⟩ ↦ by
    have hlen : w.length = 2 * b := ballotWord_len hw
    refine Subtype.ext (List.ext_getElem (by simp [hlen]) fun i hi _ ↦ ?_)
    have hi' : i < 2 * b := by simpa only [List.length_ofFn] using hi
    simp only [List.getElem_ofFn, wordOfStd, cellAt_ballotToSYT hw ⟨i, hi'⟩]
    have hc := congrArg Prod.fst (ballotCellEquiv_apply hw ⟨i, hi'⟩)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at hc
    change decide ((ballotCellEquiv b w hw ⟨i, hi'⟩).1.1 = 1) = w[i]
    dsimp only at hc
    rw [hc]; cases w[i] <;> rfl

/-- Initial subshape of the standard tableau corresponding to a ballot word `w`. -/
lemma initialSubshape_standardTwoRowRect_eq {b : ℕ}
    (w : {w : List Bool // w ∈ ballotGen 0 b b}) (t : ℕ) (ht : t ≤ 2 * b) :
    initialSubshape ((standardTwoRowRectEquivBallotWord b).symm w) t =
      twoRow (listPrefCount w.1 false t) (listPrefCount w.1 true t)
        (ballotGen_prefCount_le w.2 t) := by
  let T := ballotToSYT b w.1 w.2
  have hlen : w.1.length = 2 * b := ballotWord_len w.2
  have htot := ballotWord_pref_tot w.2
  ext ⟨i, j⟩
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells,
    mem_twoRow_iff (ballotGen_prefCount_le w.2 t)]
  refine ⟨fun hmem ↦ ?_, fun hmem ↦ ?_⟩
  · have hc_rect : (i, j) ∈ twoRowRect b := initialSubshape_le T t hmem
    have hlt : (posOfCell T ⟨(i, j), hc_rect⟩).val < t :=
      (mem_initialSubshape T t hc_rect).mp hmem
    rw [posOfCell_ballotToSYT_val] at hlt
    have hp := ballotCellEquiv_symm_props w.2 ⟨(i, j), hc_rect⟩
    have hlt_c := listPrefCount_lt_of_getD w.1 (by omega) hlt
    rw [hp.1] at hlt_c
    have h2 := hp.2
    rcases (mem_twoRow_iff le_rfl).mp hc_rect with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · change listPrefCount w.1 false _ < listPrefCount w.1 false t at hlt_c
      change listPrefCount w.1 false _ = j at h2
      exact Or.inl ⟨rfl, by omega⟩
    · change listPrefCount w.1 true _ < listPrefCount w.1 true t at hlt_c
      change listPrefCount w.1 true _ = j at h2
      exact Or.inr ⟨rfl, by omega⟩
  · have hc_rect : (i, j) ∈ twoRowRect b := by
      rcases hmem with ⟨rfl, hj⟩ | ⟨rfl, hj⟩
      · exact (mem_twoRow_iff le_rfl).mpr
          (Or.inl ⟨rfl, hj.trans_le ((listPrefCount_mono w.1 false ht).trans_eq htot.1)⟩)
      · exact (mem_twoRow_iff le_rfl).mpr
          (Or.inr ⟨rfl, hj.trans_le ((listPrefCount_mono w.1 true ht).trans_eq htot.2)⟩)
    change (i, j) ∈ initialSubshape T t
    rw [mem_initialSubshape T t hc_rect]
    change (posOfCell T ⟨(i, j), hc_rect⟩).val < t
    rw [posOfCell_ballotToSYT_val]
    have hp := ballotCellEquiv_symm_props w.2 ⟨(i, j), hc_rect⟩
    by_contra hge
    have hts : t ≤ ((ballotCellEquiv b w.1 w.2).symm ⟨(i, j), hc_rect⟩).val :=
      Nat.le_of_not_lt hge
    have h2 := hp.2
    rcases hmem with ⟨rfl, hj⟩ | ⟨rfl, hj⟩
    · have hmono := listPrefCount_mono w.1 false hts
      change listPrefCount w.1 false _ = j at h2; omega
    · have hmono := listPrefCount_mono w.1 true hts
      change listPrefCount w.1 true _ = j at h2; omega

/-! ### Triple bridge for rectangular two-row set-valued tableaux -/

private lemma isCorner_twoRow_iff {F T : ℕ} (hTF : T ≤ F) (c : ℕ × ℕ) :
    YoungDiagram.IsCorner (twoRow F T hTF) c ↔
      (c = (0, F - 1) ∧ T < F) ∨ (c = (1, T - 1) ∧ 0 < T) := by
  rw [YoungDiagram.isCorner_def, mem_twoRow_iff hTF, mem_twoRow_iff hTF, mem_twoRow_iff hTF]
  rcases c with ⟨i, j⟩; simp only [Prod.ext_iff]; omega

/-- Valid `(ballot word, threshold list, corner-row choice)` triples indexing
`SetValuedSYT (twoRowRect b) k`. -/
abbrev ValidWTR (b k : ℕ) : Type :=
  {p : ({w : List Bool // w ∈ ballotGen 0 b b} ×
        {t : List ℕ // t ∈ threshLists 1 (2 * b) k}) × (Fin k → Bool) //
    ∀ i : Fin k,
      let ti := p.1.2.1.getD i.val 0
      if p.2 i = false
      then listPrefCount p.1.1.1 true ti < listPrefCount p.1.1.1 false ti
      else 0 < listPrefCount p.1.1.1 true ti}

/-- Canonical equivalence between `SetValuedSYTTriple (twoRowRect b) k` and `ValidWTR b k`. -/
noncomputable def twoRowRectTripleEquivWTR (b k : ℕ) :
    SetValuedSYTTriple (twoRowRect b) k ≃ ValidWTR b k where
  toFun Y :=
    let w := standardTwoRowRectEquivBallotWord b Y.base
    let tl : List ℕ := List.ofFn fun i : Fin k ↦ (Y.subshapes i).card
    have htl : tl ∈ threshLists 1 (2 * b) k := (mem_threshLists_iff 1 (2 * b) k tl).mpr (by
      refine ⟨List.length_ofFn, fun x hx ↦ ?_,
        List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ ?_⟩
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
        exact ⟨Y.subshapes_pos i, (Finset.card_le_card (Y.subshapes_le i)).trans_eq
          (card_twoRowRect b)⟩
      · simp only [tl, List.getElem_ofFn]
        exact Finset.card_le_card (Y.subshapes_mono (Fin.le_def.mpr hij.le)))
    let r : Fin k → Bool := fun i ↦ decide ((Y.corners i).1 = 1)
    have hcompat : ∀ i : Fin k,
        if r i = false
        then listPrefCount w.1 true (tl.getD i.val 0) < listPrefCount w.1 false (tl.getD i.val 0)
        else 0 < listPrefCount w.1 true (tl.getD i.val 0) := fun i ↦ by
      have hget : tl.getD i.val 0 = (Y.subshapes i).card := by
        simp [tl, List.getD_eq_getElem?_getD]
      have hsub := initialSubshape_standardTwoRowRect_eq w (Y.subshapes i).card
        ((Finset.card_le_card (Y.subshapes_le i)).trans_eq (card_twoRowRect b))
      rw [Equiv.symm_apply_apply, ← Y.subshapes_compat i] at hsub
      have hcor := Y.corners_isCorner i; rw [hsub, isCorner_twoRow_iff] at hcor
      rcases hcor with ⟨hc, hlt⟩ | ⟨hc, hpos⟩
      · have hr : r i = false := by simp [r, hc]
        rw [hr, hget]; exact hlt
      · have hr : r i = true := by simp [r, hc]
        rw [hr, hget]; exact hpos
    ⟨⟨(w, ⟨tl, htl⟩), r⟩, hcompat⟩
  invFun p :=
    let w := p.1.1.1; let t := p.1.1.2; let r := p.1.2
    let base := (standardTwoRowRectEquivBallotWord b).symm w
    have hmem := (mem_threshLists_iff 1 (2 * b) k t.1).mp t.2
    let ti (i : Fin k) : ℕ := t.1.getD i.val 0
    have hti_lt : ∀ i : Fin k, i.val < t.1.length := fun i ↦ hmem.1.symm ▸ i.isLt
    have hti_eq : ∀ i : Fin k, ti i = t.1[i.val]'(hti_lt i) := fun i ↦ by
      simp [ti, List.getD_eq_getElem?_getD, hti_lt i]
    have hti_le : ∀ i : Fin k, ti i ≤ (twoRowRect b).card := fun i ↦ by
      rw [card_twoRowRect, hti_eq i]; exact (hmem.2.1 _ (List.getElem_mem _)).2
    { base := base, subshapes := fun i ↦ initialSubshape base (ti i),
      subshapes_pos := fun i ↦ by
        rw [card_initialSubshape base (hti_le i), hti_eq i]
        exact (hmem.2.1 _ (List.getElem_mem _)).1,
      subshapes_le := fun i ↦ initialSubshape_le base _,
      subshapes_mono := fun i j hij ↦ by
        rcases eq_or_lt_of_le hij with rfl | hlt
        · exact le_rfl
        · dsimp only; rw [hti_eq i, hti_eq j]
          exact initialSubshape_mono base ((List.pairwise_iff_getElem.mp hmem.2.2)
            i.val j.val (hti_lt i) (hti_lt j) hlt),
      subshapes_compat := fun i ↦ by rw [card_initialSubshape base (hti_le i)],
      corners := fun i ↦ if r i = false then (0, listPrefCount w.1 false (ti i) - 1)
        else (1, listPrefCount w.1 true (ti i) - 1),
      corners_isCorner := fun i ↦ by
        have hs_le : ti i ≤ 2 * b := by rw [hti_eq i]; exact (hmem.2.1 _ (List.getElem_mem _)).2
        rw [initialSubshape_standardTwoRowRect_eq w (ti i) hs_le, isCorner_twoRow_iff]
        have hi := p.2 i
        change (if r i = false then listPrefCount w.1 true (ti i) < listPrefCount w.1 false (ti i)
          else 0 < listPrefCount w.1 true (ti i)) at hi
        cases hr : r i <;> rw [hr] at hi
        · exact Or.inl ⟨rfl, by simpa using hi⟩
        · exact Or.inr ⟨rfl, by simpa using hi⟩ }
  left_inv Y := by
    dsimp only
    have hbase : (standardTwoRowRectEquivBallotWord b).symm
        (standardTwoRowRectEquivBallotWord b Y.base) = Y.base :=
      (standardTwoRowRectEquivBallotWord b).left_inv Y.base
    ext1
    · exact hbase
    · funext i
      change initialSubshape ((standardTwoRowRectEquivBallotWord b).symm
        (standardTwoRowRectEquivBallotWord b Y.base))
        ((List.ofFn fun j ↦ (Y.subshapes j).card).getD i.val 0) = Y.subshapes i
      have hget : (List.ofFn fun j : Fin k ↦ (Y.subshapes j).card).getD i.val 0 =
          (Y.subshapes i).card := by simp [List.getD_eq_getElem?_getD]
      rw [hbase, hget, ← Y.subshapes_compat i]
    · funext i
      have hsub := initialSubshape_standardTwoRowRect_eq
        (standardTwoRowRectEquivBallotWord b Y.base) (Y.subshapes i).card
        ((Finset.card_le_card (Y.subshapes_le i)).trans_eq (card_twoRowRect b))
      rw [Equiv.symm_apply_apply, ← Y.subshapes_compat i] at hsub
      have hcor := Y.corners_isCorner i; rw [hsub, isCorner_twoRow_iff] at hcor
      rcases hcor with ⟨hc, _⟩ | ⟨hc, _⟩ <;> simp [hc]
  right_inv p := by
    rcases p with ⟨⟨⟨w, ⟨t, ht⟩⟩, r⟩, _⟩
    have hmem := (mem_threshLists_iff 1 (2 * b) k t).mp ht
    refine Subtype.ext (Prod.ext (Prod.ext ((standardTwoRowRectEquivBallotWord b).right_inv w) ?_)
      ?_)
    · refine Subtype.ext (List.ext_getElem (by simp [hmem.1]) fun i hi _ ↦ ?_)
      simp only [List.getElem_ofFn, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (show i < t.length by omega), Option.getD_some]
      exact card_initialSubshape _
        (by rw [card_twoRowRect]; exact (hmem.2.1 _ (List.getElem_mem _)).2)
    · funext i; cases h : r i <;> simp [h]

/-- Top-row entry count of `S` expressed via the `ValidWTR` corner-choice vector. -/
lemma topRowEntryCount_twoRowRect {b k : ℕ} (S : SetValuedSYT (twoRowRect b) k) :
    topRowEntryCount S =
      b + (Finset.univ.filter fun i : Fin k ↦
        (twoRowRectTripleEquivWTR b k (SetValuedSYT.tripleEquiv (twoRowRect b) k S)).1.2 i =
          false).card := by
  let Y := SetValuedSYT.tripleEquiv (twoRowRect b) k S
  have hbi :
      (Finset.univ.filter fun c : ↥(twoRowRect b).cells ↦ c.1.1 = 0).biUnion (fun c ↦ S c) =
      Finset.univ.filter fun x ↦ (S.cellOf x).1.1 = 0 := by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      SetValuedLinearExtension.mem_iff_cellOf_eq]
    exact ⟨by rintro ⟨c, hc, rfl⟩; exact hc, fun h ↦ ⟨S.cellOf x, h, rfl⟩⟩
  have htop : topRowEntryCount S = (Finset.univ.filter fun x ↦ (S.cellOf x).1.1 = 0).card := by
    rw [topRowEntryCount_def, ← hbi]
    exact (Finset.card_biUnion (t := fun c ↦ S c)
      (fun _ _ _ _ hne ↦ S.pairwise_disjoint hne)).symm
  have hsplit : (Finset.univ.filter fun x ↦ (S.cellOf x).1.1 = 0).card =
      (Finset.univ.filter fun x ↦ (S.cellOf x).1.1 = 0 ∧ x ∉ S.extraEntries).card +
      (Finset.univ.filter fun x ↦ (S.cellOf x).1.1 = 0 ∧ x ∈ S.extraEntries).card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1.2 h2.2)]
    congr 1; ext x; simp; tauto
  have hnonExtra :
      (Finset.univ.filter fun x ↦ (S.cellOf x).1.1 = 0 ∧ x ∉ S.extraEntries).card = b := by
    refine (Finset.card_bij (fun x _ ↦ (S.cellOf x).1.2)
      (fun x hx ↦ by
        rcases (mem_twoRow_iff le_rfl).mp (S.cellOf x).2 with ⟨_, hj⟩ | ⟨h1, _⟩
        · exact Finset.mem_range.mpr hj
        · exact absurd h1 (by have := (Finset.mem_filter.mp hx).2.1; omega))
      (fun x₁ hx₁ x₂ hx₂ hcol ↦ by
        have h1 := (Finset.mem_filter.mp hx₁).2; have h2 := (Finset.mem_filter.mp hx₂).2
        have hmin₁ := not_ne_iff.mp (SetValuedLinearExtension.mem_extraEntries_iff.not.mp h1.2)
        have hmin₂ := not_ne_iff.mp (SetValuedLinearExtension.mem_extraEntries_iff.not.mp h2.2)
        rw [hmin₁, hmin₂, Subtype.ext (Prod.ext (h1.1.trans h2.1.symm) hcol)])
      (fun j hj ↦ by
        have hc : (0, j) ∈ twoRowRect b :=
          (mem_twoRow_iff le_rfl).mpr (Or.inl ⟨rfl, Finset.mem_range.mp hj⟩)
        refine ⟨S.minEntry ⟨(0, j), hc⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, S.minEntry_notMem_extraEntries _⟩, ?_⟩ <;>
          rw [SetValuedLinearExtension.cellOf_minEntry])).trans (Finset.card_range b)
  have hExtra : (Finset.univ.filter fun x ↦ (S.cellOf x).1.1 = 0 ∧ x ∈ S.extraEntries).card =
      (Finset.univ.filter fun i : Fin k ↦
        (twoRowRectTripleEquivWTR b k Y).1.2 i = false).card := by
    let emb := S.extraEntries.orderEmbOfFin S.card_extraEntries
    refine (Finset.card_bij (fun i _ ↦ emb i)
      (fun i hi ↦ by
        have hcor : (Y.corners i).1 = (S.cellOf (emb i)).1.1 := by
          rw [SetValuedSYT.corners_tripleEquiv, SetValuedLinearExtension.cells_tripleEquiv]
        have hnot1 : (Y.corners i).1 ≠ 1 := by
          have := (Finset.mem_filter.mp hi).2
          change decide ((Y.corners i).1 = 1) = false at this; simpa using this
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, Finset.orderEmbOfFin_mem _ _ _⟩
        rcases (mem_twoRow_iff le_rfl).mp (S.cellOf (emb i)).2 with ⟨h0, _⟩ | ⟨h1, _⟩
        · exact h0
        · exact absurd (hcor.trans h1) hnot1)
      (fun _ _ _ _ heq ↦ emb.injective heq)
      (fun x hx ↦ by
        have hmem := Finset.mem_filter.mp hx
        let i := (S.extraEntries.orderIsoOfFin S.card_extraEntries).symm ⟨x, hmem.2.2⟩
        have hi_eq : emb i = x := congrArg Subtype.val
          ((S.extraEntries.orderIsoOfFin S.card_extraEntries).apply_symm_apply _)
        have hcor : (Y.corners i).1 = (S.cellOf (emb i)).1.1 := by
          rw [SetValuedSYT.corners_tripleEquiv, SetValuedLinearExtension.cells_tripleEquiv]
        refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hi_eq⟩
        change decide ((Y.corners i).1 = 1) = false
        rw [hcor, hi_eq, hmem.2.1]; rfl)).symm
  rw [htop, hsplit, hnonExtra, hExtra]

/-- Comajor index of `S : SetValuedSYT (twoRowRect b) k` agrees with `listComaj` on its
`ValidWTR` image. -/
lemma comaj_twoRowRect_eq_listComaj {b k : ℕ} (S : SetValuedSYT (twoRowRect b) k) :
    let p := twoRowRectTripleEquivWTR b k (SetValuedSYT.tripleEquiv (twoRowRect b) k S)
    SetValuedSYT.comaj S = listComaj b p.1.1.1.1 p.1.1.2.1 := by
  intro p
  let hcard : Fintype.card ↥(twoRowRect b).cells = 2 * b :=
    (SetValuedSYT.card_cells_eq (twoRowRect b)).trans (card_twoRowRect b)
  let ω : ↥(twoRowRect b).cells ≃ Fin (2 * b) :=
    (rowMajorLabeling (twoRowRect b)).trans (finCongr (card_twoRowRect b))
  let X := SetValuedLinearExtension.tripleEquiv hcard k S
  have hS : (SetValuedLinearExtension.tripleEquiv hcard k).symm X = S :=
    (SetValuedLinearExtension.tripleEquiv hcard k).left_inv S
  have hω : ω.trans (finCongr hcard.symm) =
      (rowMajorLabeling (twoRowRect b)).trans
        (finCongr (SetValuedSYT.card_cells_eq (twoRowRect b)).symm) := by ext c; simp [ω]
  have hcomaj := SetValuedLinearExtension.comaj_tripleEquiv_symm ω X
  dsimp only at hcomaj; rw [hS, hω, ← SetValuedSYT.comaj_def] at hcomaj
  let Y := SetValuedSYT.tripleEquiv (twoRowRect b) k S
  have htlen : p.1.1.2.1.length = k :=
    ((mem_threshLists_iff 1 (2 * b) k p.1.1.2.1).mp p.1.1.2.2).1
  have hthr_eq : ∀ i : Fin k, X.thresholds i = p.1.1.2.1.getD i.val 0 := fun i ↦ by
    have h1 := SetValuedLinearExtension.thresholds_tripleEquiv hcard S i
    have h2 := (SetValuedSYT.card_subshapes_tripleEquiv S i).trans
      (SetValuedLinearExtension.thresholds_tripleEquiv _ S i)
    change X.thresholds i = (List.ofFn fun j : Fin k ↦ (Y.subshapes j).card).getD i.val 0
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt, ↓reduceDIte,
      Option.getD_some]
    exact h1.trans h2.symm
  have hlin_val : ∀ c : ↥(twoRowRect b).cells, (X.linExt.symm c).val = (Y.base c).val :=
    fun c ↦ by
      have hcard0 := SetValuedSYT.card_cells_eq (twoRowRect b)
      let X0 := SetValuedLinearExtension.tripleEquiv hcard0 k S
      have hS0 : (SetValuedLinearExtension.tripleEquiv hcard0 k).symm X0 = S :=
        (SetValuedLinearExtension.tripleEquiv hcard0 k).left_inv S
      have hm1 := SetValuedLinearExtension.minEntry_tripleEquiv_symm hcard X c
      have hm0 := SetValuedLinearExtension.minEntry_tripleEquiv_symm hcard0 X0 c
      rw [hS] at hm1; rw [hS0] at hm0
      have hfilt :
          (Finset.univ.filter fun i : Fin k ↦ X.thresholds i ≤ (X.linExt.symm c).val).card =
          (Finset.univ.filter fun i : Fin k ↦ X0.thresholds i ≤ (X0.linExt.symm c).val).card := by
        congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← Nat.not_lt]
        rw [SetValuedLinearExtension.linExt_symm_lt_thresholds_tripleEquiv_iff hcard S c i,
          SetValuedLinearExtension.linExt_symm_lt_thresholds_tripleEquiv_iff hcard0 S c i]
      have hbase0 : (Y.base c).val = (X0.linExt.symm c).val :=
        congrArg Fin.val (SetValuedSYT.base_tripleEquiv_apply S c)
      omega
  have hlin_eq : ∀ s : Fin (2 * b), X.linExt s = cellAt Y.base s := fun s ↦ by
    apply Y.base.toTableau.injective; simp only [cellAt, Equiv.apply_symm_apply]
    apply Fin.ext; change (Y.base (X.linExt s)).val = s.val
    rw [← hlin_val, Equiv.symm_apply_apply]
  have hw_len : p.1.1.1.1.length = 2 * b := ballotWord_len p.1.1.1.2
  have hw_eq : ∀ s : Fin (2 * b), p.1.1.1.1.getD s.val false = decide ((X.linExt s).1.1 = 1) :=
    fun s ↦ by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      change (List.ofFn (wordOfStd Y.base))[s.val]'(by simp) = decide ((X.linExt s).1.1 = 1)
      rw [List.getElem_ofFn, wordOfStd, hlin_eq s]
  have hdes_iff : ∀ v : Fin (2 * b), v ∈ Equiv.Perm.descentSet (X.linExt.trans ω) ↔
      ∃ _ : v.val + 1 < 2 * b,
        p.1.1.1.1.getD v.val false = true ∧ p.1.1.1.1.getD (v.val + 1) false = false := by
    intro v; rw [Equiv.Perm.mem_descentSet_iff, Equiv.Perm.isDescentAt_iff]
    refine exists_congr fun h ↦ ?_
    let v₁ : Fin (2 * b) := ⟨v.val + 1, h⟩
    let c₁ := X.linExt v; let c₂ := X.linExt v₁
    have hlt_v : v < v₁ := Fin.lt_def.mpr (Nat.lt_succ_self v.val)
    have hread : ∀ c : ↥(twoRowRect b).cells,
        (ω c).val = if c.1.1 = 0 then c.1.2 else b + c.1.2 := fun c ↦ by
      rw [show (ω c).val = YoungDiagram.readingIndex (twoRowRect b) c.1 by simp [ω],
        YoungDiagram.readingIndex_def]
      rcases (mem_twoRow_iff le_rfl).mp c.2 with ⟨hr, _⟩ | ⟨hr, _⟩ <;> simp [hr]
    have hsame : c₁.1.1 = c₂.1.1 → c₂.1.2 < c₁.1.2 → False := fun hr hlt ↦ by
      have hvlt := X.isLinearExtension.symm_lt_of_lt (SetValuedSYT.cell_lt_iff_ne_and_le.mpr
        ⟨fun heq ↦ absurd (congrArg (fun x ↦ x.1.2) heq) hlt.ne, hr.symm.le, hlt.le⟩)
      simp only [c₁, c₂, Equiv.symm_apply_apply] at hvlt; exact not_lt_of_gt hvlt hlt_v
    have hω_lt : ω c₂ < ω c₁ ↔ c₁.1.1 = 1 ∧ c₂.1.1 = 0 := by
      have h0 : ∀ x y : ℕ, (if (0 : ℕ) = 0 then x else y) = x := fun _ _ ↦ rfl
      have h1 : ∀ x y : ℕ, (if (1 : ℕ) = 0 then x else y) = y := fun _ _ ↦ rfl
      rw [Fin.lt_def, hread c₂, hread c₁]
      rcases (mem_twoRow_iff le_rfl).mp c₁.2 with ⟨h1r, h1c⟩ | ⟨h1r, h1c⟩ <;>
        rcases (mem_twoRow_iff le_rfl).mp c₂.2 with ⟨h2r, h2c⟩ | ⟨h2r, h2c⟩
      · rw [h1r, h2r, h0, h0]
        exact ⟨fun h ↦ False.elim (hsame (h1r.trans h2r.symm) h), fun h ↦ by omega⟩
      · rw [h1r, h2r, h1, h0]
        exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
      · rw [h1r, h2r, h0, h1]
        exact ⟨fun _ ↦ ⟨rfl, rfl⟩, fun _ ↦ by omega⟩
      · rw [h1r, h2r, h1, h1]
        exact ⟨fun h ↦ False.elim (hsame (h1r.trans h2r.symm) (by omega)), fun h ↦ by omega⟩
    change ω c₂ < ω c₁ ↔ _
    rw [hω_lt, hw_eq v, hw_eq v₁]
    change c₁.1.1 = 1 ∧ c₂.1.1 = 0 ↔ decide (c₁.1.1 = 1) = true ∧ decide (c₂.1.1 = 1) = false
    rcases (mem_twoRow_iff le_rfl).mp c₁.2 with ⟨h1r, _⟩ | ⟨h1r, _⟩ <;>
      rcases (mem_twoRow_iff le_rfl).mp c₂.2 with ⟨h2r, _⟩ | ⟨h2r, _⟩ <;> simp [h1r, h2r]
  rw [hcomaj, listComaj_def, htlen]
  have hsum1 : (∑ i : Fin k, (2 * b - X.thresholds i)) = (p.1.1.2.1.map (2 * b - ·)).sum := by
    rw [sum_list_map_eq_fin]
    refine Fintype.sum_equiv (finCongr htlen.symm) _ _ fun i ↦ ?_
    have hi : i.val < p.1.1.2.1.length := by rw [htlen]; exact i.isLt
    rw [hthr_eq i, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    rfl
  have hsum2 :
      (∑ v ∈ (Equiv.Perm.descentSet (X.linExt.trans ω)).filter
          (fun v : Fin (2 * b) ↦ ∀ i : Fin k, X.thresholds i ≠ v.val + 1),
        ((2 * b - 1 - v.val) +
          (Finset.univ.filter fun i : Fin k ↦ v.val + 1 ≤ X.thresholds i).card)) =
      ((List.range (2 * b)).map fun v ↦
        if v + 1 < 2 * b ∧ p.1.1.1.1.getD v false = true ∧
            p.1.1.1.1.getD (v + 1) false = false ∧
            p.1.1.2.1.all (fun ti ↦ decide (ti ≠ v + 1))
        then (2 * b - 1 - v) + p.1.1.2.1.countP (fun ti ↦ decide (v + 1 ≤ ti))
        else 0).sum := by
    have hfilt_eq :
        (Equiv.Perm.descentSet (X.linExt.trans ω)).filter
            (fun v : Fin (2 * b) ↦ ∀ i : Fin k, X.thresholds i ≠ v.val + 1) =
          Finset.univ.filter (fun v : Fin (2 * b) ↦
            v ∈ Equiv.Perm.descentSet (X.linExt.trans ω) ∧
              ∀ i : Fin k, X.thresholds i ≠ v.val + 1) := by ext v; simp
    rw [hfilt_eq, Finset.sum_filter, sum_range_map_eq_fin]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hall_iff : (∀ i : Fin k, X.thresholds i ≠ v.val + 1) ↔
        p.1.1.2.1.all (fun ti ↦ decide (ti ≠ v.val + 1)) = true := by
      rw [List.all_eq_true]; simp only [decide_eq_true_eq, List.mem_iff_getElem]
      exact ⟨fun hall ti ⟨i, hi, heq⟩ ↦ by
          have hi' : i < k := by rw [← htlen]; exact hi
          have hget : p.1.1.2.1.getD i 0 = p.1.1.2.1[i] := by
            simp [List.getD_eq_getElem?_getD, hi]
          rw [← heq, ← hget, ← hthr_eq ⟨i, hi'⟩]; exact hall _,
        fun hall i ↦ by
          have hi : i.val < p.1.1.2.1.length := by rw [htlen]; exact i.isLt
          rw [hthr_eq i, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
            Option.getD_some]
          exact hall p.1.1.2.1[i.val] ⟨i.val, hi, rfl⟩⟩
    have hcond : (v ∈ Equiv.Perm.descentSet (X.linExt.trans ω) ∧
          ∀ i : Fin k, X.thresholds i ≠ v.val + 1) ↔
        (v.val + 1 < 2 * b ∧ p.1.1.1.1.getD v.val false = true ∧
          p.1.1.1.1.getD (v.val + 1) false = false ∧
          p.1.1.2.1.all (fun ti ↦ decide (ti ≠ v.val + 1)) = true) := by
      rw [hdes_iff v, hall_iff]; tauto
    by_cases hc : v.val + 1 < 2 * b ∧ p.1.1.1.1.getD v.val false = true ∧
        p.1.1.1.1.getD (v.val + 1) false = false ∧
        p.1.1.2.1.all (fun ti ↦ decide (ti ≠ v.val + 1)) = true
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hcond.mpr hc) h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hc h), countP_eq_card_fin]
      congr 1
      refine Finset.card_bij
        (fun i _ ↦ (⟨i.val, by rw [htlen]; exact i.isLt⟩ : Fin p.1.1.2.1.length))
        (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hlt := (Finset.mem_filter.mp hi).2
          rw [hthr_eq i, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by rw [htlen]; exact i.isLt), Option.getD_some] at hlt
          exact decide_eq_true hlt⟩)
        (fun _ _ _ _ heq ↦ Fin.ext (congrArg (@Fin.val p.1.1.2.1.length) heq))
        (fun i hi ↦ ⟨⟨i.val, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have hlt := of_decide_eq_true (Finset.mem_filter.mp hi).2
            rw [hthr_eq ⟨i.val, by omega⟩, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem i.isLt, Option.getD_some]
            exact hlt⟩, Fin.ext rfl⟩)
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hcond.mp h) hc),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hc)]
  rw [hsum1, hsum2]

/-- Sum over a decidable subtype equals the filtered `ite` sum over the ambient finite type. -/
lemma sum_subtype_eq_sum_ite {α : Type*} [Fintype α]
    (p : α → Prop) [DecidablePred p] (f : α → ℕ) :
    (∑ x : {x : α // p x}, f x.1) = ∑ x : α, if p x then f x else 0 := by
  classical
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun x _ ↦ x.1)
    (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun x hx ↦ ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)

/-- Sum over a subtype backed by a duplicate-free list equals `(L.map f).sum`. -/
lemma sum_subtype_list_nodup {α : Type*} [DecidableEq α] {L : List α}
    (hL : L.Nodup) (f : α → ℕ) : (∑ x : {x : α // x ∈ L}, f x.1) = (L.map f).sum := by
  rw [← sum_toFinset_of_nodup hL]
  exact Finset.sum_bij (fun x _ ↦ x.1) (fun x _ ↦ List.mem_toFinset.mpr x.2)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun x hx ↦ ⟨⟨x, List.mem_toFinset.mp hx⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)

/-- Product-of-indicators identity for corner-row admissibility conditions. -/
lemma boolChoiceIte_eq_prod {k : ℕ} (w : List Bool) (t : List ℕ) (r : Fin k → Bool) :
    (if ∀ i : Fin k, (if r i = false
        then listPrefCount w true (t.getD i.val 0) < listPrefCount w false (t.getD i.val 0)
        else 0 < listPrefCount w true (t.getD i.val 0)) then (1 : ℕ) else 0) =
      ∏ i : Fin k, if r i = false
        then (if listPrefCount w true (t.getD i.val 0) <
            listPrefCount w false (t.getD i.val 0) then 1 else 0)
        else (if 0 < listPrefCount w true (t.getD i.val 0) then 1 else 0) := by
  by_cases h : ∀ i : Fin k, if r i = false
      then listPrefCount w true (t.getD i.val 0) < listPrefCount w false (t.getD i.val 0)
      else 0 < listPrefCount w true (t.getD i.val 0)
  · rw [ite_eq_left_iff.mpr fun h' ↦ absurd h h']
    symm; refine Finset.prod_eq_one fun i _ ↦ ?_
    have hi := h i
    cases hr : r i <;> simp only [hr, ↓reduceIte, Bool.true_eq_false] at hi ⊢ <;>
      exact ite_eq_left_iff.mpr fun hc ↦ absurd hi hc
  · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h]
    obtain ⟨i, hi⟩ := Classical.not_forall.mp h
    symm; refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    cases hr : r i <;> simp only [hr, ↓reduceIte, Bool.true_eq_false] at hi ⊢ <;>
      exact ite_eq_right_iff.mpr fun hc ↦ absurd hc hi

end Papers.arxiv_2410_04860
