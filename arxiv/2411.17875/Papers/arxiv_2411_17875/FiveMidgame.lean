module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lara Pudwell, "On an Erdős-Szekeres Game",
   arXiv:2411.17875, https://arxiv.org/abs/2411.17875, DOI:
   https://doi.org/10.46298/dmtcs.14855. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_17875.SmallBoardStrategies

/-!
# Midgame and Endgame Invariants for the `(a, 5)` Erdős–Szekeres Board Game

This module formalizes `\widehat{S}`, `\widehat{E}`, and the transition analysis of Section 6
(`\label{S:5}`, lines 551–699 and 729–1470) of Lara Pudwell,
*On an Erdős-Szekeres Game* (`arXiv:2411.17875`, DMTCS 27:1, 2026), under standard Lean axioms:
`b5Board`, `rowOpenCount`, `colOpenCount`, `b5Board_adj_iff`, `InSHat`, `InSHatZeroOpenAllowed`
(`isNPosition_b5_zero_open_state2`), `InEHat`, `inEHat_step`, `isPPosition_of_inEHat`,
`lemma_midgame` (`counterexample_lemma_midgame`), `lemma_end_boundary_step`
(`counterexample_lemma_end`), `inSHat_or_inEHat_step_bounds`, and `isPPosition_of_inSHat`.

## Formalization Notes
- States 2–4 of `\widehat{S}` (lines 566, 580, 595) require a positive even row-1 open count
  (`isNPosition_b5_zero_open_state2`).
- Lemma 5 requires `≥ 2` open cells in row 1 (`≥ 3` in State 2;
  `counterexample_lemma_midgame`), and Lemma 6 can remain in `\widehat{S}` from
  State 7 (`1` open cell) or reach `fullBoard` from State 1 (`counterexample_lemma_end`).
-/

public section
namespace Papers.arxiv_2411_17875

/-! ### 1. `4 × (a - 1)` board builders, open-cell counts, and legal-move decomposition -/

/-- Boundedness and antitonicity of a four-row vector `![r1, r2, r3, r4]` on `BoardState a 5`. -/
theorem isBoundedRowLengths_b5 {a r1 r2 r3 r4 : ℕ} (h1 : r1 ≤ a - 1) (h2 : r2 ≤ r1)
    (h3 : r3 ≤ r2) (h4 : r4 ≤ r3) : IsBoundedRowLengths a 4 ![r1, r2, r3, r4] :=
  ⟨fun i ↦ by fin_cases i <;> (dsimp; omega),
   fun i j hij ↦ by fin_cases i <;> fin_cases j <;> (dsimp at hij ⊢; omega)⟩
/-- Board state for `b = 5` (`4 × (a - 1)` grid) with row counts `(r1, r2, r3, r4)`. -/
def b5Board (a r1 r2 r3 r4 : ℕ) (h1 : r1 ≤ a - 1) (h2 : r2 ≤ r1) (h3 : r3 ≤ r2)
    (h4 : r4 ≤ r3) : BoardState a 5 :=
  ofRowLengths a 4 ![r1, r2, r3, r4] (isBoundedRowLengths_b5 h1 h2 h3 h4)
private abbrev mkB5 (a r1 r2 r3 r4 : ℕ)
    (h : r1 ≤ a - 1 ∧ r2 ≤ r1 ∧ r3 ≤ r2 ∧ r4 ≤ r3 := by omega) : BoardState a 5 :=
  b5Board a r1 r2 r3 r4 h.1 h.2.1 h.2.2.1 h.2.2.2
/-- Number of open (uneliminated) cells in 1-indexed row `r` (`1 ≤ r ≤ 4`) of `boardGrid a 5`. -/
def rowOpenCount (a : ℕ) (S : Finset (ℕ × ℕ)) (r : ℕ) : ℕ :=
  ((boardGrid a 5 \ S).filter fun p ↦ p.2 = r).card
theorem rowOpenCount_def (a : ℕ) (S : Finset (ℕ × ℕ)) (r : ℕ) :
    rowOpenCount a S r = ((boardGrid a 5 \ S).filter fun p ↦ p.2 = r).card := by rfl
/-- Number of open (uneliminated) cells in 1-indexed column `c` (`1 ≤ c ≤ a - 1`). -/
def colOpenCount (a : ℕ) (S : Finset (ℕ × ℕ)) (c : ℕ) : ℕ :=
  ((boardGrid a 5 \ S).filter fun p ↦ p.1 = c).card
theorem colOpenCount_def (a : ℕ) (S : Finset (ℕ × ℕ)) (c : ℕ) :
    colOpenCount a S c = ((boardGrid a 5 \ S).filter fun p ↦ p.1 = c).card := by rfl

section B5BoardAPI
variable (a x y z w : ℕ) (h1 : x ≤ a - 1) (h2 : y ≤ x) (h3 : z ≤ y) (h4 : w ≤ z)
theorem b5Board_def : b5Board a x y z w h1 h2 h3 h4 =
    ofRowLengths a 4 ![x, y, z, w] (isBoundedRowLengths_b5 h1 h2 h3 h4) := by rfl
theorem coe_b5Board :
    (b5Board a x y z w h1 h2 h3 h4).1 = rowLengthsFinset 4 ![x, y, z, w] := by rfl
@[simp] theorem card_b5Board : (b5Board a x y z w h1 h2 h3 h4).1.card = x + y + z + w := by
  have heq : (b5Board a x y z w h1 h2 h3 h4).1 = (Finset.univ : Finset (Fin 4)).biUnion
      fun i ↦ Finset.Icc 1 (![x, y, z, w] i) ×ˢ {i.val + 1} := by
    ext p; rw [coe_b5Board, mem_rowLengthsFinset]
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_product, Finset.mem_Icc,
      Finset.mem_singleton]
    exact ⟨fun ⟨i, b, c⟩ ↦ ⟨i, c, b⟩, fun ⟨i, c, b⟩ ↦ ⟨i, b, c⟩⟩
  rw [heq, Finset.card_biUnion]; · simp [Fin.sum_univ_four, Nat.add_assoc]
  intro i _ j _ hij; change Disjoint _ _; rw [Finset.disjoint_left]; intro p hpi hpj
  simp only [Finset.mem_product, Finset.mem_singleton] at hpi hpj; exact hij (Fin.ext (by omega))
@[simp] theorem rowElimCount_b5Board (i : Fin 4) :
    rowElimCount (b5Board a x y z w h1 h2 h3 h4).1 (i.val + 1) = ![x, y, z, w] i := by
  obtain ⟨u, _, hcnt, heq⟩ := eq_ofRowLengths a 4 (b5Board a x y z w h1 h2 h3 h4)
  rw [← hcnt i]; exact congrFun (ofRowLengths_eq_iff.mp heq).symm i
@[simp] theorem rowElimCount_b5Board_one : rowElimCount (b5Board a x y z w h1 h2 h3 h4).1 1 = x :=
  rowElimCount_b5Board a x y z w h1 h2 h3 h4 0
@[simp] theorem rowElimCount_b5Board_four :
    rowElimCount (b5Board a x y z w h1 h2 h3 h4).1 4 = w :=
  rowElimCount_b5Board a x y z w h1 h2 h3 h4 3
@[simp] theorem rowOpenCount_b5Board (i : Fin 4) :
    rowOpenCount a (b5Board a x y z w h1 h2 h3 h4).1 (i.val + 1) = a - 1 - ![x, y, z, w] i := by
  have hfilt : ((boardGrid a 5 \ (b5Board a x y z w h1 h2 h3 h4).1).filter
      fun p ↦ p.2 = i.val + 1) = Finset.Icc (![x, y, z, w] i + 1) (a - 1) ×ˢ {i.val + 1} := by
    ext ⟨c, r⟩; simp only [Finset.mem_filter, Finset.mem_sdiff, mem_boardGrid, coe_b5Board,
      mem_rowLengthsFinset, Finset.mem_product, Finset.mem_Icc, Finset.mem_singleton]
    refine ⟨fun ⟨⟨⟨hc1, hca, _, _⟩, hnot⟩, hr⟩ ↦ ?_, fun ⟨⟨hcl, hca⟩, hr⟩ ↦ ?_⟩
    · subst hr; exact ⟨⟨by by_contra! hle; exact hnot ⟨i, rfl, hc1, by omega⟩, hca⟩, rfl⟩
    · subst hr; refine ⟨⟨⟨by omega, hca, by omega, by have := i.isLt; omega⟩, ?_⟩, rfl⟩
      rintro ⟨j, hj, _, hcw⟩; have hij : j = i := Fin.ext (by omega); subst hij; omega
  rw [rowOpenCount_def, hfilt, Finset.card_product, Finset.card_singleton, Nat.mul_one,
    Nat.card_Icc]; have := (isBoundedRowLengths_b5 h1 h2 h3 h4).1 i; omega
@[simp] theorem rowOpenCount_b5Board_one :
    rowOpenCount a (b5Board a x y z w h1 h2 h3 h4).1 1 = a - 1 - x :=
  rowOpenCount_b5Board a x y z w h1 h2 h3 h4 0
@[simp] theorem rowOpenCount_b5Board_two :
    rowOpenCount a (b5Board a x y z w h1 h2 h3 h4).1 2 = a - 1 - y :=
  rowOpenCount_b5Board a x y z w h1 h2 h3 h4 1
@[simp] theorem rowOpenCount_b5Board_three :
    rowOpenCount a (b5Board a x y z w h1 h2 h3 h4).1 3 = a - 1 - z :=
  rowOpenCount_b5Board a x y z w h1 h2 h3 h4 2
@[simp] theorem rowOpenCount_b5Board_four :
    rowOpenCount a (b5Board a x y z w h1 h2 h3 h4).1 4 = a - 1 - w :=
  rowOpenCount_b5Board a x y z w h1 h2 h3 h4 3
@[simp] theorem colOpenCount_b5Board (c : ℕ) :
    colOpenCount a (b5Board a x y z w h1 h2 h3 h4).1 c =
      if 1 ≤ c ∧ c ≤ a - 1 then (if x < c then 1 else 0) + (if y < c then 1 else 0) +
        (if z < c then 1 else 0) + (if w < c then 1 else 0) else 0 := by
  by_cases hc : 1 ≤ c ∧ c ≤ a - 1
  · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hc hnot]; obtain ⟨hc1, hca⟩ := hc
    let f : Fin 4 → ℕ × ℕ := fun i ↦ (c, i.val + 1)
    have hinj : Function.Injective f := fun i j hij ↦
      Fin.ext (by have := (Prod.mk.inj hij).2; omega)
    have hfilt : ((boardGrid a 5 \ (b5Board a x y z w h1 h2 h3 h4).1).filter fun p ↦ p.1 = c) =
        ((Finset.univ : Finset (Fin 4)).filter fun i ↦ ![x, y, z, w] i < c).image f := by
      ext ⟨c', r⟩; simp only [Finset.mem_filter, Finset.mem_sdiff, mem_boardGrid, coe_b5Board,
        mem_rowLengthsFinset, Finset.mem_image, Finset.mem_univ, true_and, f]
      refine ⟨fun ⟨⟨⟨_, _, _, _⟩, hnot⟩, hx⟩ ↦ ?_, fun ⟨i, hlt, heq⟩ ↦ ?_⟩
      · subst hx; refine ⟨⟨r - 1, by omega⟩, ?_, Prod.ext rfl (by dsimp; omega)⟩
        by_contra! hle; exact hnot ⟨⟨r - 1, by omega⟩, by dsimp; omega, hc1, hle⟩
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        refine ⟨⟨⟨hc1, hca, by omega, by have := i.isLt; omega⟩, ?_⟩, rfl⟩
        rintro ⟨j, hj, _, hcw⟩; have hij : j = i := Fin.ext (by omega); subst hij; omega
    rw [colOpenCount_def, hfilt, Finset.card_image_of_injective _ hinj, Finset.card_filter,
      Fin.sum_univ_four]; rfl
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc, colOpenCount_def, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]; intro ⟨c', r⟩ hp hxc
    obtain ⟨hx1, hxa, _, _⟩ := mem_boardGrid.mp (Finset.mem_sdiff.mp hp).1
    exact hc ⟨hxc ▸ hx1, hxc ▸ hxa⟩
end B5BoardAPI

@[simp] theorem b5Board_eq_iff {a r1 r2 r3 r4 s1 s2 s3 s4 : ℕ}
    {h1 : r1 ≤ a - 1} {h2 : r2 ≤ r1} {h3 : r3 ≤ r2} {h4 : r4 ≤ r3}
    {g1 : s1 ≤ a - 1} {g2 : s2 ≤ s1} {g3 : s3 ≤ s2} {g4 : s4 ≤ s3} :
    b5Board a r1 r2 r3 r4 h1 h2 h3 h4 = b5Board a s1 s2 s3 s4 g1 g2 g3 g4 ↔
      r1 = s1 ∧ r2 = s2 ∧ r3 = s3 ∧ r4 = s4 := by
  rw [b5Board_def, b5Board_def, ofRowLengths_eq_iff]
  exact ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1, congrFun h 2, congrFun h 3⟩,
    by rintro ⟨rfl, rfl, rfl, rfl⟩; rfl⟩

/-- Every `BoardState a 5` is uniquely of the form `b5Board a r1 r2 r3 r4`. -/
theorem eq_b5Board (a : ℕ) (S : BoardState a 5) :
    ∃ (r1 r2 r3 r4 : ℕ) (h1 : r1 ≤ a - 1) (h2 : r2 ≤ r1) (h3 : r3 ≤ r2) (h4 : r4 ≤ r3),
      r1 = rowElimCount S.1 1 ∧ r2 = rowElimCount S.1 2 ∧
        r3 = rowElimCount S.1 3 ∧ r4 = rowElimCount S.1 4 ∧
        S = b5Board a r1 r2 r3 r4 h1 h2 h3 h4 := by
  obtain ⟨w, hw, hcnt, hS⟩ := eq_ofRowLengths a 4 S
  refine ⟨w 0, w 1, w 2, w 3, hw.1 0, hw.2 (by decide), hw.2 (by decide), hw.2 (by decide),
    hcnt 0, hcnt 1, hcnt 2, hcnt 3, hS.trans ?_⟩
  rw [b5Board_def, ofRowLengths_eq_iff]; ext i; fin_cases i <;> rfl

@[simp] theorem b5Board_zero_eq_emptyBoard (a : ℕ) :
    b5Board a 0 0 0 0 (Nat.zero_le _) le_rfl le_rfl le_rfl = emptyBoard a 5 := by
  apply Subtype.ext; rw [coe_b5Board, coe_emptyBoard]; ext ⟨c, r⟩
  simp only [mem_rowLengthsFinset, Finset.notMem_empty, iff_false]
  rintro ⟨i, _, hc1, hcw⟩; fin_cases i <;> (dsimp at hcw; omega)

@[simp] theorem b5Board_eq_fullBoard_iff {a r1 r2 r3 r4 : ℕ}
    {h1 : r1 ≤ a - 1} {h2 : r2 ≤ r1} {h3 : r3 ≤ r2} {h4 : r4 ≤ r3} :
    b5Board a r1 r2 r3 r4 h1 h2 h3 h4 = fullBoard a 5 ↔
      r1 = a - 1 ∧ r2 = a - 1 ∧ r3 = a - 1 ∧ r4 = a - 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ Subtype.ext (Finset.eq_of_subset_of_card_le
    (b5Board a r1 r2 r3 r4 h1 h2 h3 h4).2.1 (by simp [coe_fullBoard, card_boardGrid]; omega))⟩
  have hc := congrArg (fun S : BoardState a 5 ↦ S.1.card) h
  simp only [card_b5Board, coe_fullBoard, card_boardGrid] at hc; omega

/-- Exact legal-move classification from `emptyBoard a 5` (`a ≥ 2`): only `(1, 1)` is legal. -/
theorem b5Board_adj_empty_iff {a : ℕ} (ha : 2 ≤ a) (T : BoardState a 5) :
    (boardDigraph a 5).Adj (emptyBoard a 5) T ↔
      T = b5Board a 1 0 0 0 (by omega) (Nat.zero_le _) le_rfl le_rfl := by
  have heq : elimCell (emptyBoard a 5) (1, 1)
      (mem_boardGrid.mpr ⟨le_rfl, by omega, le_rfl, by decide⟩) =
      b5Board a 1 0 0 0 (by omega) (Nat.zero_le _) le_rfl le_rfl := by
    apply Subtype.ext; rw [coe_elimCell, coe_emptyBoard, coe_b5Board]; ext ⟨c, r⟩
    simp only [Finset.empty_union, mem_rectTo, mem_rowLengthsFinset]
    exact ⟨fun ⟨hc1, _, _, _⟩ ↦ ⟨0, by dsimp; omega, hc1, by dsimp; omega⟩,
      by rintro ⟨i, hr, hc1, hcw⟩; subst hr; fin_cases i <;> (dsimp at hcw ⊢; omega)⟩
  rw [boardDigraph_adj_iff]
  exact ⟨fun ⟨p, hp, hT⟩ ↦ by obtain ⟨_, rfl⟩ := isBoardLegalMove_empty.mp hp; exact hT.trans heq,
    fun hT ↦ ⟨(1, 1), isBoardLegalMove_empty.mpr
      ⟨mem_boardGrid.mpr ⟨le_rfl, by omega, le_rfl, by decide⟩, rfl⟩, hT.trans heq.symm⟩⟩

/-- Exact four-row move classification for any nonempty `b5Board` (`1 ≤ r1`). -/
theorem b5Board_adj_iff {a r1 r2 r3 r4 : ℕ} (hr1 : 1 ≤ r1)
    (h1 : r1 ≤ a - 1) (h2 : r2 ≤ r1) (h3 : r3 ≤ r2) (h4 : r4 ≤ r3) :
    ∀ T : BoardState a 5, (boardDigraph a 5).Adj (b5Board a r1 r2 r3 r4 h1 h2 h3 h4) T ↔
      (∃ h1' : r1 + 1 ≤ a - 1,
        T = b5Board a (r1 + 1) r2 r3 r4 h1' (Nat.le_succ_of_le h2) h3 h4) ∨
      (∃ (c : ℕ) (hc : r2 < c ∧ c ≤ a - 1 ∧ ((c = r2 + 1 ∧ 1 ≤ r2) ∨ c ≤ r1)),
        T = b5Board a (max r1 c) c r3 r4 (max_le h1 hc.2.1) (le_max_right _ _)
          (le_of_lt (lt_of_le_of_lt h3 hc.1)) h4) ∨
      (∃ (c : ℕ) (hc : r3 < c ∧ c ≤ a - 1 ∧ ((c = r3 + 1 ∧ 1 ≤ r3) ∨ c ≤ r2)),
        T = b5Board a (max r1 c) (max r2 c) c r4 (max_le h1 hc.2.1) (max_le_max_right c h2)
          (le_max_right _ _) (le_of_lt (lt_of_le_of_lt h4 hc.1))) ∨
      (∃ (c : ℕ) (hc : r4 < c ∧ c ≤ a - 1 ∧ ((c = r4 + 1 ∧ 1 ≤ r4) ∨ c ≤ r3)),
        T = b5Board a (max r1 c) (max r2 c) (max r3 c) c (max_le h1 hc.2.1)
          (max_le_max_right c h2) (max_le_max_right c h3) (le_max_right _ _)) := by
  intro T; let hw := isBoundedRowLengths_b5 h1 h2 h3 h4; have hne : 1 ≤ ![r1, r2, r3, r4] 0 := hr1
  have hfin {u v : Fin 4 → ℕ} (e0 : u 0 = v 0) (e1 : u 1 = v 1) (e2 : u 2 = v 2)
      (e3 : u 3 = v 3) : u = v := by ext i; fin_cases i <;> assumption
  constructor
  · rintro ⟨⟨c, r⟩, hm, rfl⟩; obtain ⟨hc1, hca, hr_lo, hr_hi⟩ := mem_boardGrid.mp hm.1
    obtain ⟨_, heq⟩ := elimCell_ofRowLengths ![r1, r2, r3, r4] hw (c, r) hm.1
    rcases (by omega : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4) with rfl | rfl | rfl | rfl
    · have hm' := (isBoardLegalMove_ofRowLengths_iff (by decide) _ hw hne c 0).mp hm; dsimp at hm'
      have hc_eq : c = r1 + 1 := hm'.2.2.2.elim And.left fun ⟨hj, _⟩ ↦ absurd hj (by decide)
      subst hc_eq; exact .inl ⟨hca, heq.trans (ofRowLengths_eq_iff.mpr
        (hfin (by dsimp; omega) rfl rfl rfl))⟩
    · have hm' := (isBoardLegalMove_ofRowLengths_iff (by decide) _ hw hne c 1).mp hm; dsimp at hm'
      exact .inr (.inl ⟨c, ⟨hm'.2.2.1, hca, hm'.2.2.2.elim Or.inl fun ⟨_, hle⟩ ↦ .inr hle⟩,
        heq.trans (ofRowLengths_eq_iff.mpr (hfin rfl (by dsimp; omega) rfl rfl))⟩)
    · have hm' := (isBoardLegalMove_ofRowLengths_iff (by decide) _ hw hne c 2).mp hm; dsimp at hm'
      exact .inr (.inr (.inl ⟨c, ⟨hm'.2.2.1, hca, hm'.2.2.2.elim Or.inl fun ⟨_, hle⟩ ↦ .inr hle⟩,
        heq.trans (ofRowLengths_eq_iff.mpr (hfin rfl rfl (by dsimp; omega) rfl))⟩))
    · have hm' := (isBoardLegalMove_ofRowLengths_iff (by decide) _ hw hne c 3).mp hm; dsimp at hm'
      exact .inr (.inr (.inr ⟨c, ⟨hm'.2.2.1, hca, hm'.2.2.2.elim Or.inl fun ⟨_, hle⟩ ↦ .inr hle⟩,
        heq.trans (ofRowLengths_eq_iff.mpr (hfin rfl rfl rfl (by dsimp; omega)))⟩))
  · rintro (⟨h1', rfl⟩ | ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩)
    · have hm := (isBoardLegalMove_ofRowLengths_iff (by decide) _ hw hne (r1 + 1) 0).mpr
        ⟨by omega, h1', by dsimp; omega, .inl ⟨rfl, hr1⟩⟩
      exact ⟨(r1 + 1, 1), hm, ((elimCell_ofRowLengths _ hw _ hm.1).2.trans
        (ofRowLengths_eq_iff.mpr (hfin (by dsimp; omega) rfl rfl rfl))).symm⟩
    · have hm := (isBoardLegalMove_ofRowLengths_iff (by decide) _ hw hne c 1).mpr
        ⟨by omega, hc.2.1, hc.1, hc.2.2.elim Or.inl fun hle ↦ .inr ⟨le_rfl, by simpa using hle⟩⟩
      exact ⟨(c, 2), hm, ((elimCell_ofRowLengths _ hw _ hm.1).2.trans
        (ofRowLengths_eq_iff.mpr (hfin rfl (by dsimp; omega) rfl rfl))).symm⟩
    · have hm := (isBoardLegalMove_ofRowLengths_iff (by decide) _ hw hne c 2).mpr ⟨by omega,
        hc.2.1, hc.1, hc.2.2.elim Or.inl fun hle ↦ .inr ⟨by decide, by simpa using hle⟩⟩
      exact ⟨(c, 3), hm, ((elimCell_ofRowLengths _ hw _ hm.1).2.trans
        (ofRowLengths_eq_iff.mpr (hfin rfl rfl (by dsimp; omega) rfl))).symm⟩
    · have hm := (isBoardLegalMove_ofRowLengths_iff (by decide) _ hw hne c 3).mpr ⟨by omega,
        hc.2.1, hc.1, hc.2.2.elim Or.inl fun hle ↦ .inr ⟨by decide, by simpa using hle⟩⟩
      exact ⟨(c, 4), hm, ((elimCell_ofRowLengths _ hw _ hm.1).2.trans
        (ofRowLengths_eq_iff.mpr (hfin rfl rfl rfl (by dsimp; omega)))).symm⟩

attribute [local irreducible] b5Board

private theorem b5_cases {a r1 r2 r3 r4 : ℕ} {h1 : r1 ≤ a - 1} {h2 : r2 ≤ r1} {h3 : r3 ≤ r2}
    {h4 : r4 ≤ r3} {T : BoardState a 5} (hST : (boardDigraph a 5).Adj
      (b5Board a r1 r2 r3 r4 h1 h2 h3 h4) T) (hr1 : 1 ≤ r1 := by omega) :
    (∃ h1' : r1 + 1 ≤ a - 1, T = b5Board a (r1 + 1) r2 r3 r4 h1' (Nat.le_succ_of_le h2) h3 h4) ∨
    (∃ (c : ℕ) (hc : r2 < c ∧ c ≤ a - 1 ∧ ((c = r2 + 1 ∧ 1 ≤ r2) ∨ c ≤ r1)),
      T = b5Board a (max r1 c) c r3 r4 (max_le h1 hc.2.1) (le_max_right _ _)
        (le_of_lt (lt_of_le_of_lt h3 hc.1)) h4) ∨
    (∃ (c : ℕ) (hc : r3 < c ∧ c ≤ a - 1 ∧ ((c = r3 + 1 ∧ 1 ≤ r3) ∨ c ≤ r2)),
      T = b5Board a (max r1 c) (max r2 c) c r4 (max_le h1 hc.2.1) (max_le_max_right c h2)
        (le_max_right _ _) (le_of_lt (lt_of_le_of_lt h4 hc.1))) ∨
    (∃ (c : ℕ) (hc : r4 < c ∧ c ≤ a - 1 ∧ ((c = r4 + 1 ∧ 1 ≤ r4) ∨ c ≤ r3)),
      T = b5Board a (max r1 c) (max r2 c) (max r3 c) c (max_le h1 hc.2.1)
        (max_le_max_right c h2) (max_le_max_right c h3) (le_max_right _ _)) :=
  (b5Board_adj_iff hr1 h1 h2 h3 h4 T).mp hST

section B5StepHelpers
variable {a r1 r2 r3 r4 s1 s2 s3 s4 : ℕ} {h1 : r1 ≤ a - 1} {h2 : r2 ≤ r1} {h3 : r3 ≤ r2}
  {h4 : r4 ≤ r3} {g1 : s1 ≤ a - 1} {g2 : s2 ≤ s1} {g3 : s3 ≤ s2} {g4 : s4 ≤ s3}
theorem b5Board_adj_r1 (hr1 : 1 ≤ r1 := by omega) (h1' : r1 + 1 ≤ a - 1 := by omega)
    (heq : r1 + 1 = s1 ∧ r2 = s2 ∧ r3 = s3 ∧ r4 = s4 := by omega) :
    (boardDigraph a 5).Adj (b5Board a r1 r2 r3 r4 h1 h2 h3 h4)
      (b5Board a s1 s2 s3 s4 g1 g2 g3 g4) :=
  (b5Board_adj_iff hr1 h1 h2 h3 h4 _).mpr
    (.inl ⟨h1', b5Board_eq_iff.mpr ⟨heq.1.symm, heq.2.1.symm, heq.2.2.1.symm, heq.2.2.2.symm⟩⟩)
theorem b5Board_adj_r2 (c : ℕ) (hr1 : 1 ≤ r1 := by omega)
    (hc : r2 < c ∧ c ≤ a - 1 ∧ ((c = r2 + 1 ∧ 1 ≤ r2) ∨ c ≤ r1) := by omega)
    (heq : max r1 c = s1 ∧ c = s2 ∧ r3 = s3 ∧ r4 = s4 := by omega) :
    (boardDigraph a 5).Adj (b5Board a r1 r2 r3 r4 h1 h2 h3 h4)
      (b5Board a s1 s2 s3 s4 g1 g2 g3 g4) :=
  (b5Board_adj_iff hr1 h1 h2 h3 h4 _).mpr (.inr (.inl ⟨c, hc,
    b5Board_eq_iff.mpr ⟨heq.1.symm, heq.2.1.symm, heq.2.2.1.symm, heq.2.2.2.symm⟩⟩))
theorem b5Board_adj_r3 (c : ℕ) (hr1 : 1 ≤ r1 := by omega)
    (hc : r3 < c ∧ c ≤ a - 1 ∧ ((c = r3 + 1 ∧ 1 ≤ r3) ∨ c ≤ r2) := by omega)
    (heq : max r1 c = s1 ∧ max r2 c = s2 ∧ c = s3 ∧ r4 = s4 := by omega) :
    (boardDigraph a 5).Adj (b5Board a r1 r2 r3 r4 h1 h2 h3 h4)
      (b5Board a s1 s2 s3 s4 g1 g2 g3 g4) :=
  (b5Board_adj_iff hr1 h1 h2 h3 h4 _).mpr (.inr (.inr (.inl ⟨c, hc,
    b5Board_eq_iff.mpr ⟨heq.1.symm, heq.2.1.symm, heq.2.2.1.symm, heq.2.2.2.symm⟩⟩)))
theorem b5Board_adj_r4 (c : ℕ) (hr1 : 1 ≤ r1 := by omega)
    (hc : r4 < c ∧ c ≤ a - 1 ∧ ((c = r4 + 1 ∧ 1 ≤ r4) ∨ c ≤ r3) := by omega)
    (heq : max r1 c = s1 ∧ max r2 c = s2 ∧ max r3 c = s3 ∧ c = s4 := by omega) :
    (boardDigraph a 5).Adj (b5Board a r1 r2 r3 r4 h1 h2 h3 h4)
      (b5Board a s1 s2 s3 s4 g1 g2 g3 g4) :=
  (b5Board_adj_iff hr1 h1 h2 h3 h4 _).mpr (.inr (.inr (.inr ⟨c, hc,
    b5Board_eq_iff.mpr ⟨heq.1.symm, heq.2.1.symm, heq.2.2.1.symm, heq.2.2.2.symm⟩⟩)))
end B5StepHelpers

/-! ### 2. Midgame family `\widehat{S}` and zero-open boundary counterexample -/

/-- Family 1 of `\widehat{S}`: `(k, k - 1, k - 1, k - 1)` with `k ≥ 2` and odd open count. -/
def IsSHat1 (a : ℕ) (S : BoardState a 5) : Prop :=
  ∃ (k : ℕ) (hk2 : 2 ≤ k) (hka : k < a - 1), Odd (a - 1 - k) ∧
    S = b5Board a k (k - 1) (k - 1) (k - 1) (by omega) (by omega) le_rfl le_rfl
/-- Family 2 of `\widehat{S}`: `(k, k, k, k - 1)` with `k ≥ 1` and positive even open count. -/
def IsSHat2 (a : ℕ) (S : BoardState a 5) : Prop :=
  ∃ (k : ℕ) (hk1 : 1 ≤ k) (hka : k < a - 1), Even (a - 1 - k) ∧
    S = b5Board a k k k (k - 1) (by omega) le_rfl le_rfl (by omega)
/-- Family 3 of `\widehat{S}`: `(k, k, k - 1, k - 3)` with `k ≥ 3` and even open count. -/
def IsSHat3 (a : ℕ) (S : BoardState a 5) : Prop :=
  ∃ (k : ℕ) (hk3 : 3 ≤ k) (hka : k < a - 1), Even (a - 1 - k) ∧
    S = b5Board a k k (k - 1) (k - 3) (by omega) le_rfl (by omega) (by omega)
/-- Family 4 of `\widehat{S}`: `(k, k - 1, k - 1, k - 2)` with `k ≥ 2` and even open count. -/
def IsSHat4 (a : ℕ) (S : BoardState a 5) : Prop :=
  ∃ (k : ℕ) (hk2 : 2 ≤ k) (hka : k < a - 1), Even (a - 1 - k) ∧
    S = b5Board a k (k - 1) (k - 1) (k - 2) (by omega) (by omega) le_rfl (by omega)
/-- Family 5 of `\widehat{S}`: `(k, k, k - 2, k - 2)` with `k ≥ 3` and `k < a - 1`. -/
def IsSHat5 (a : ℕ) (S : BoardState a 5) : Prop := ∃ (k : ℕ) (hk3 : 3 ≤ k) (hka : k < a - 1),
  S = b5Board a k k (k - 2) (k - 2) (by omega) le_rfl (by omega) le_rfl
/-- Family 6 of `\widehat{S}`: `(k, k - 1, k - 2, k - 3)` with `k ≥ 3` and `k < a - 1`. -/
def IsSHat6 (a : ℕ) (S : BoardState a 5) : Prop := ∃ (k : ℕ) (hk3 : 3 ≤ k) (hka : k < a - 1),
  S = b5Board a k (k - 1) (k - 2) (k - 3) (by omega) (by omega) (by omega) (by omega)
/-- Family 7 of `\widehat{S}`: `r1 < a - 1`, `r1 = r2 + 1`, `r3 + 2 ≤ r2`, and `r3 = r4 + 1`. -/
def IsSHat7 (a : ℕ) (S : BoardState a 5) : Prop :=
  ∃ (r1 r2 r3 r4 : ℕ) (hr1 : r1 < a - 1) (h12 : r1 = r2 + 1) (h23 : r3 + 2 ≤ r2)
    (h34 : r3 = r4 + 1), S = b5Board a r1 r2 r3 r4 (by omega) (by omega) (by omega) (by omega)
/-- Midgame state set `\widehat{S}` on `BoardState a 5` (union of the seven midgame families). -/
def InSHat (a : ℕ) (S : BoardState a 5) : Prop :=
  IsSHat1 a S ∨ IsSHat2 a S ∨ IsSHat3 a S ∨ IsSHat4 a S ∨ IsSHat5 a S ∨ IsSHat6 a S ∨ IsSHat7 a S
theorem inSHat_def (a : ℕ) (S : BoardState a 5) :
    InSHat a S ↔ IsSHat1 a S ∨ IsSHat2 a S ∨ IsSHat3 a S ∨ IsSHat4 a S ∨
      IsSHat5 a S ∨ IsSHat6 a S ∨ IsSHat7 a S := by rfl
section InSHatConstructors
variable {a s1 s2 s3 s4 : ℕ} {h1 : s1 ≤ a - 1} {h2 : s2 ≤ s1} {h3 : s3 ≤ s2} {h4 : s4 ≤ s3}
theorem inSHat_one (hk2 : 2 ≤ s1 := by omega) (hka : s1 < a - 1 := by omega)
    (hodd : Odd (a - 1 - s1)) (heq : s2 = s1 - 1 ∧ s3 = s1 - 1 ∧ s4 = s1 - 1 := by omega) :
    InSHat a (b5Board a s1 s2 s3 s4 h1 h2 h3 h4) :=
  .inl ⟨s1, hk2, hka, hodd, b5Board_eq_iff.mpr ⟨rfl, heq.1, heq.2.1, heq.2.2⟩⟩
theorem inSHat_two (hk1 : 1 ≤ s1 := by omega) (hka : s1 < a - 1 := by omega)
    (hev : Even (a - 1 - s1)) (heq : s2 = s1 ∧ s3 = s1 ∧ s4 = s1 - 1 := by omega) :
    InSHat a (b5Board a s1 s2 s3 s4 h1 h2 h3 h4) :=
  .inr (.inl ⟨s1, hk1, hka, hev, b5Board_eq_iff.mpr ⟨rfl, heq.1, heq.2.1, heq.2.2⟩⟩)
theorem inSHat_three (hk3 : 3 ≤ s1 := by omega) (hka : s1 < a - 1 := by omega)
    (hev : Even (a - 1 - s1)) (heq : s2 = s1 ∧ s3 = s1 - 1 ∧ s4 = s1 - 3 := by omega) :
    InSHat a (b5Board a s1 s2 s3 s4 h1 h2 h3 h4) :=
  .inr (.inr (.inl ⟨s1, hk3, hka, hev, b5Board_eq_iff.mpr ⟨rfl, heq.1, heq.2.1, heq.2.2⟩⟩))
theorem inSHat_four (hk2 : 2 ≤ s1 := by omega) (hka : s1 < a - 1 := by omega)
    (hev : Even (a - 1 - s1)) (heq : s2 = s1 - 1 ∧ s3 = s1 - 1 ∧ s4 = s1 - 2 := by omega) :
    InSHat a (b5Board a s1 s2 s3 s4 h1 h2 h3 h4) :=
  .inr (.inr (.inr (.inl ⟨s1, hk2, hka, hev, b5Board_eq_iff.mpr ⟨rfl, heq.1, heq.2.1, heq.2.2⟩⟩)))
theorem inSHat_five (hk3 : 3 ≤ s1 := by omega) (hka : s1 < a - 1 := by omega)
    (heq : s2 = s1 ∧ s3 = s1 - 2 ∧ s4 = s1 - 2 := by omega) :
    InSHat a (b5Board a s1 s2 s3 s4 h1 h2 h3 h4) :=
  .inr (.inr (.inr (.inr (.inl ⟨s1, hk3, hka,
    b5Board_eq_iff.mpr ⟨rfl, heq.1, heq.2.1, heq.2.2⟩⟩))))
theorem inSHat_six (hk3 : 3 ≤ s1 := by omega) (hka : s1 < a - 1 := by omega)
    (heq : s2 = s1 - 1 ∧ s3 = s1 - 2 ∧ s4 = s1 - 3 := by omega) :
    InSHat a (b5Board a s1 s2 s3 s4 h1 h2 h3 h4) :=
  .inr (.inr (.inr (.inr (.inr (.inl ⟨s1, hk3, hka,
    b5Board_eq_iff.mpr ⟨rfl, heq.1, heq.2.1, heq.2.2⟩⟩)))))
theorem inSHat_seven (hr1 : s1 < a - 1 := by omega) (h12 : s1 = s2 + 1 := by omega)
    (h23 : s3 + 2 ≤ s2 := by omega) (h34 : s3 = s4 + 1 := by omega) :
    InSHat a (b5Board a s1 s2 s3 s4 h1 h2 h3 h4) :=
  .inr (.inr (.inr (.inr (.inr (.inr ⟨s1, s2, s3, s4, hr1, h12, h23, h34, rfl⟩)))))
end InSHatConstructors
/-- Exact classification of the five boards in `InSHat 5` on `BoardState 5 5`. -/
theorem inSHat_five_board_iff {u1 u2 u3 u4 : ℕ}
    (g1 : u1 ≤ 4) (g2 : u2 ≤ u1) (g3 : u3 ≤ u2) (g4 : u4 ≤ u3) :
    InSHat 5 (b5Board 5 u1 u2 u3 u4 g1 g2 g3 g4) ↔
      (u1 = 3 ∧ u2 = 2 ∧ u3 = 2 ∧ u4 = 2) ∨ (u1 = 2 ∧ u2 = 2 ∧ u3 = 2 ∧ u4 = 1) ∨
      (u1 = 2 ∧ u2 = 1 ∧ u3 = 1 ∧ u4 = 0) ∨ (u1 = 3 ∧ u2 = 3 ∧ u3 = 1 ∧ u4 = 1) ∨
      (u1 = 3 ∧ u2 = 2 ∧ u3 = 1 ∧ u4 = 0) := by
  constructor
  · rintro (⟨k, hk, hka, ⟨m, hm⟩, heq⟩ | ⟨k, hk, hka, ⟨m, hm⟩, heq⟩ |
      ⟨k, hk, hka, ⟨m, hm⟩, heq⟩ | ⟨k, hk, hka, ⟨m, hm⟩, heq⟩ |
      ⟨k, hk, hka, heq⟩ | ⟨k, hk, hka, heq⟩ | ⟨r1, r2, r3, r4, hr1, h12, h23, h34, _⟩) <;>
      try replace heq := b5Board_eq_iff.mp heq
    exacts [.inl (by omega), .inr (.inl (by omega)), by omega, .inr (.inr (.inl (by omega))),
      .inr (.inr (.inr (.inl (by omega)))), .inr (.inr (.inr (.inr (by omega)))), by omega]
  · rintro (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩)
    exacts [inSHat_one (hodd := ⟨0, rfl⟩), inSHat_two (hev := ⟨1, rfl⟩),
      inSHat_four (hev := ⟨1, rfl⟩), inSHat_five, inSHat_six]
/-- Every board in `InSHat a` has at least one open cell in row 1 (`0 < rowOpenCount a S.1 1`). -/
theorem rowOpenCount_one_pos_of_inSHat {a : ℕ} {S : BoardState a 5} (hS : InSHat a S) :
    0 < rowOpenCount a S.1 1 := by
  rcases hS with ⟨k, _, hka, _, rfl⟩ | ⟨k, _, hka, _, rfl⟩ | ⟨k, _, hka, _, rfl⟩ |
    ⟨k, _, hka, _, rfl⟩ | ⟨k, _, hka, rfl⟩ | ⟨k, _, hka, rfl⟩ |
    ⟨r1, r2, r3, r4, hr1, _, _, _, rfl⟩ <;> simp only [rowOpenCount_b5Board_one] <;> omega
/-- Variant of `InSHat` allowing zero open cells (`k ≤ a - 1`) in even families 2, 3, and 4. -/
def InSHatZeroOpenAllowed (a : ℕ) (S : BoardState a 5) : Prop :=
  IsSHat1 a S ∨
  (∃ (k : ℕ) (hk1 : 1 ≤ k) (hka : k ≤ a - 1), Even (a - 1 - k) ∧
    S = b5Board a k k k (k - 1) hka le_rfl le_rfl (by omega)) ∨
  (∃ (k : ℕ) (hk3 : 3 ≤ k) (hka : k ≤ a - 1), Even (a - 1 - k) ∧
    S = b5Board a k k (k - 1) (k - 3) hka le_rfl (by omega) (by omega)) ∨
  (∃ (k : ℕ) (hk2 : 2 ≤ k) (hka : k ≤ a - 1), Even (a - 1 - k) ∧
    S = b5Board a k (k - 1) (k - 1) (k - 2) hka (by omega) le_rfl (by omega)) ∨
  IsSHat5 a S ∨ IsSHat6 a S ∨ IsSHat7 a S
/-- Boundary counterexample: `b5Board 5 4 4 4 3` is in `InSHatZeroOpenAllowed 5` yet is `N`. -/
theorem isNPosition_b5_zero_open_state2 :
    let S := b5Board 5 4 4 4 3 le_rfl le_rfl le_rfl (by omega)
    InSHatZeroOpenAllowed 5 S ∧
      (boardDigraph 5 5).IsNPosition (boardDigraph_wellFounded_flip 5 5) S := by
  intro S; have hfull : mkB5 5 4 4 4 4 = fullBoard 5 5 := b5Board_eq_fullBoard_iff.mpr (by simp)
  exact ⟨.inr (.inl ⟨4, by omega, le_rfl, Even.zero, rfl⟩), fullBoard 5 5,
    hfull ▸ b5Board_adj_r4 4, isPPosition_fullBoard 5 5⟩

/-! ### 3. Endgame family `\widehat{E}`, row-length characterizations, and tit-for-tat closure -/

/-- Family 1 of `\widehat{E}`: open cells only in columns `a - 2` and `a - 1` (differing by 1). -/
def IsEHat1 (a : ℕ) (S : BoardState a 5) : Prop :=
  3 ≤ a ∧ 0 < colOpenCount a S.1 (a - 1) ∧ 0 < colOpenCount a S.1 (a - 2) ∧
    colOpenCount a S.1 (a - 1) = colOpenCount a S.1 (a - 2) + 1 ∧
    ∀ c, 1 ≤ c → c < a - 2 → colOpenCount a S.1 c = 0
/-- Family 2 of `\widehat{E}`: open cells lie in column `a - 1` or row 4 (equal counts `≥ 2`). -/
def IsEHat2 (a : ℕ) (S : BoardState a 5) : Prop :=
  2 ≤ colOpenCount a S.1 (a - 1) ∧ rowOpenCount a S.1 4 = colOpenCount a S.1 (a - 1) ∧
    ∀ p ∈ boardGrid a 5, p ∉ S.1 → p.1 = a - 1 ∨ p.2 = 4
/-- Family 3 of `\widehat{E}`: only rows 3 and 4 have open cells, with row 4 having one more. -/
def IsEHat3 (a : ℕ) (S : BoardState a 5) : Prop :=
  rowOpenCount a S.1 1 = 0 ∧ rowOpenCount a S.1 2 = 0 ∧ 0 < rowOpenCount a S.1 3 ∧
    0 < rowOpenCount a S.1 4 ∧ rowOpenCount a S.1 4 = rowOpenCount a S.1 3 + 1
/-- Endgame state set `\widehat{E}` on `BoardState a 5` (union of the three endgame families). -/
def InEHat (a : ℕ) (S : BoardState a 5) : Prop := IsEHat1 a S ∨ IsEHat2 a S ∨ IsEHat3 a S
theorem inEHat_def (a : ℕ) (S : BoardState a 5) :
    InEHat a S ↔ IsEHat1 a S ∨ IsEHat2 a S ∨ IsEHat3 a S := by rfl
/-- Exact row-length characterization of `IsEHat1`. -/
theorem isEHat1_b5Board_iff {a r1 r2 r3 r4 : ℕ}
    (h1 : r1 ≤ a - 1) (h2 : r2 ≤ r1) (h3 : r3 ≤ r2) (h4 : r4 ≤ r3) :
    IsEHat1 a (b5Board a r1 r2 r3 r4 h1 h2 h3 h4) ↔ 3 ≤ a ∧
      ((r1 = a - 1 ∧ r2 = a - 1 ∧ r3 = a - 2 ∧ r4 = a - 3) ∨
       (r1 = a - 1 ∧ r2 = a - 2 ∧ r3 = a - 3 ∧ r4 = a - 3) ∨
       (r1 = a - 2 ∧ r2 = a - 3 ∧ r3 = a - 3 ∧ r4 = a - 3)) := by
  unfold IsEHat1; constructor
  · rintro ⟨ha3, hc1_pos, hc2_pos, hceq, hall⟩
    have hr4_ge : a - 3 ≤ r4 := by
      by_cases ha4 : 4 ≤ a
      · have h0 := hall (a - 3) (by omega) (by omega)
        simp only [colOpenCount_b5Board] at h0; split_ifs at h0 <;> omega
      · omega
    simp only [colOpenCount_b5Board] at hc1_pos hc2_pos hceq
    split_ifs at hc1_pos hc2_pos hceq <;> refine ⟨ha3, ?_⟩ <;> omega
  · rintro ⟨ha3, _⟩; refine ⟨ha3, ?_, ?_, ?_, fun c _ _ ↦ ?_⟩ <;>
      { simp only [colOpenCount_b5Board]; split_ifs <;> omega }
/-- Exact row-length characterization of `IsEHat2`. -/
theorem isEHat2_b5Board_iff {a r1 r2 r3 r4 : ℕ}
    (h1 : r1 ≤ a - 1) (h2 : r2 ≤ r1) (h3 : r3 ≤ r2) (h4 : r4 ≤ r3) :
    IsEHat2 a (b5Board a r1 r2 r3 r4 h1 h2 h3 h4) ↔
      (3 ≤ a ∧ r1 = a - 1 ∧ r2 = a - 1 ∧ r3 = a - 2 ∧ r4 = a - 3) ∨
      (4 ≤ a ∧ r1 = a - 1 ∧ r2 = a - 2 ∧ r3 = a - 2 ∧ r4 = a - 4) ∨
      (5 ≤ a ∧ r1 = a - 2 ∧ r2 = a - 2 ∧ r3 = a - 2 ∧ r4 = a - 5) := by
  unfold IsEHat2; constructor
  · rintro ⟨hc1_ge, hrc, hall⟩
    have hr3_ge : a - 2 ≤ r3 := by
      by_contra! hlt
      have hp_not : (r3 + 1, 3) ∉ (b5Board a r1 r2 r3 r4 h1 h2 h3 h4).1 := by
        rw [coe_b5Board, mem_rowLengthsFinset]; rintro ⟨i, hi, _, hle⟩
        have hi2 : i = 2 := Fin.ext (by omega); subst hi2; dsimp at hle; omega
      rcases hall (r3 + 1, 3) (mem_boardGrid.mpr ⟨by omega, by omega, by simp, by simp⟩) hp_not
        with hcr | hcr <;> (dsimp at hcr; omega)
    simp only [colOpenCount_b5Board, rowOpenCount_b5Board_four] at hc1_ge hrc
    split_ifs at hc1_ge hrc <;> omega
  · have hclosed (hr3 : a - 2 ≤ r3) (p : ℕ × ℕ) (hp : p ∈ boardGrid a 5)
        (hnot : p ∉ (b5Board a r1 r2 r3 r4 h1 h2 h3 h4).1) : p.1 = a - 1 ∨ p.2 = 4 := by
      rcases p with ⟨c, r⟩; obtain ⟨hc1, hca, hr_lo, hr_hi⟩ := mem_boardGrid.mp hp
      by_contra! hne; rw [coe_b5Board] at hnot
      exact hnot (mem_rowLengthsFinset.mpr ⟨⟨r - 1, by omega⟩, by dsimp; omega, hc1, by
        rcases (by omega : r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl <;> (dsimp; omega)⟩)
    rintro (⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩) <;>
      refine ⟨by simp only [colOpenCount_b5Board]; split_ifs <;> omega,
        by simp only [rowOpenCount_b5Board_four, colOpenCount_b5Board]; split_ifs <;> omega,
        hclosed (by omega)⟩
/-- Exact row-length characterization of `IsEHat3`. -/
theorem isEHat3_b5Board_iff {a r1 r2 r3 r4 : ℕ}
    (h1 : r1 ≤ a - 1) (h2 : r2 ≤ r1) (h3 : r3 ≤ r2) (h4 : r4 ≤ r3) :
    IsEHat3 a (b5Board a r1 r2 r3 r4 h1 h2 h3 h4) ↔
      r1 = a - 1 ∧ r2 = a - 1 ∧ r3 < a - 1 ∧ r3 = r4 + 1 := by
  unfold IsEHat3; simp only [rowOpenCount_b5Board_one, rowOpenCount_b5Board_two,
    rowOpenCount_b5Board_three, rowOpenCount_b5Board_four]; omega
section InEHatConstructors
variable {a s1 s2 s3 s4 : ℕ} {h1 : s1 ≤ a - 1} {h2 : s2 ≤ s1} {h3 : s3 ≤ s2} {h4 : s4 ≤ s3}
theorem inEHat_one (h : 3 ≤ a ∧ ((s1 = a - 1 ∧ s2 = a - 1 ∧ s3 = a - 2 ∧ s4 = a - 3) ∨
    (s1 = a - 1 ∧ s2 = a - 2 ∧ s3 = a - 3 ∧ s4 = a - 3) ∨
    (s1 = a - 2 ∧ s2 = a - 3 ∧ s3 = a - 3 ∧ s4 = a - 3)) := by omega) :
    InEHat a (b5Board a s1 s2 s3 s4 h1 h2 h3 h4) := .inl ((isEHat1_b5Board_iff _ _ _ _).mpr h)
theorem inEHat_two (h : (3 ≤ a ∧ s1 = a - 1 ∧ s2 = a - 1 ∧ s3 = a - 2 ∧ s4 = a - 3) ∨
    (4 ≤ a ∧ s1 = a - 1 ∧ s2 = a - 2 ∧ s3 = a - 2 ∧ s4 = a - 4) ∨
    (5 ≤ a ∧ s1 = a - 2 ∧ s2 = a - 2 ∧ s3 = a - 2 ∧ s4 = a - 5) := by omega) :
    InEHat a (b5Board a s1 s2 s3 s4 h1 h2 h3 h4) :=
  .inr (.inl ((isEHat2_b5Board_iff _ _ _ _).mpr h))
theorem inEHat_three (h : s1 = a - 1 ∧ s2 = a - 1 ∧ s3 < a - 1 ∧ s3 = s4 + 1 := by omega) :
    InEHat a (b5Board a s1 s2 s3 s4 h1 h2 h3 h4) :=
  .inr (.inr ((isEHat3_b5Board_iff _ _ _ _).mpr h))
end InEHatConstructors
/-- Every state in `InEHat a` has at least `3` open cells (in particular `S ≠ fullBoard a 5`). -/
theorem card_add_three_le_of_inEHat {a : ℕ} {S : BoardState a 5} (hS : InEHat a S) :
    S.1.card + 3 ≤ (fullBoard a 5).1.card := by
  obtain ⟨r1, r2, r3, r4, h1, h2, h3, h4, _, _, _, _, rfl⟩ := eq_b5Board a S
  simp only [card_b5Board, coe_fullBoard, card_boardGrid]; rcases hS with h1' | h2' | h3'
  · rw [isEHat1_b5Board_iff] at h1'; omega
  · rw [isEHat2_b5Board_iff] at h2'; omega
  · rw [isEHat3_b5Board_iff] at h3'; omega
theorem ne_fullBoard_of_inEHat {a : ℕ} {S : BoardState a 5} (hS : InEHat a S) :
    S ≠ fullBoard a 5 := fun heq ↦ by subst heq; have := card_add_three_le_of_inEHat hS; omega

private abbrev EHatRes (a : ℕ) (S T : BoardState a 5) : Prop :=
  ∃ U : BoardState a 5, (boardDigraph a 5).Adj T U ∧
    ((InEHat a U ∧ S.1.card + 2 ≤ U.1.card ∧
        ((IsEHat1 a S ∨ IsEHat2 a S) → U.1.card ≤ S.1.card + 4)) ∨ U = fullBoard a 5)
private lemma mE {a r1 r2 r3 r4 : ℕ} {h1 : r1 ≤ a - 1} {h2 : r2 ≤ r1} {h3 : r3 ≤ r2}
    {h4 : r4 ≤ r3} {T : BoardState a 5} (s1 s2 s3 s4 : ℕ)
    (hs : s1 ≤ a - 1 ∧ s2 ≤ s1 ∧ s3 ≤ s2 ∧ s4 ≤ s3)
    (hTU : (boardDigraph a 5).Adj T (mkB5 a s1 s2 s3 s4 hs))
    (hEU : InEHat a (mkB5 a s1 s2 s3 s4 hs))
    (hb : r1 + r2 + r3 + r4 + 2 ≤ s1 + s2 + s3 + s4 ∧
      s1 + s2 + s3 + s4 ≤ r1 + r2 + r3 + r4 + 4 := by omega) :
    EHatRes a (b5Board a r1 r2 r3 r4 h1 h2 h3 h4) T :=
  ⟨mkB5 a s1 s2 s3 s4 hs, hTU, .inl ⟨hEU, by simpa only [card_b5Board] using hb.1,
    fun _ ↦ by simpa only [card_b5Board] using hb.2⟩⟩
private lemma mkEHatFull {a r1 r2 r3 r4 : ℕ} {h1 : r1 ≤ a - 1} {h2 : r2 ≤ r1} {h3 : r3 ≤ r2}
    {h4 : r4 ≤ r3} {T : BoardState a 5}
    (hTU : (boardDigraph a 5).Adj T (mkB5 a (a - 1) (a - 1) (a - 1) (a - 1)
      ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩)) : EHatRes a (b5Board a r1 r2 r3 r4 h1 h2 h3 h4) T :=
  ⟨mkB5 a (a - 1) (a - 1) (a - 1) (a - 1) ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩, hTU,
    .inr (b5Board_eq_fullBoard_iff.mpr ⟨rfl, rfl, rfl, rfl⟩)⟩

/-- Tit-for-tat closure of `\widehat{E}` (`a ≥ 5`), returning to `InEHat a` or `fullBoard a 5`. -/
theorem inEHat_step {a : ℕ} (ha : 5 ≤ a) {S T : BoardState a 5}
    (hS : InEHat a S) (hST : (boardDigraph a 5).Adj S T) :
    ∃ U : BoardState a 5, (boardDigraph a 5).Adj T U ∧
      ((InEHat a U ∧ S.1.card + 2 ≤ U.1.card ∧
          ((IsEHat1 a S ∨ IsEHat2 a S) → U.1.card ≤ S.1.card + 4)) ∨ U = fullBoard a 5) := by
  obtain ⟨r1, r2, r3, r4, h1, h2, h3, h4, _, _, _, _, hSeq⟩ := eq_b5Board a S; subst hSeq
  by_cases hE3 : IsEHat3 a (b5Board a r1 r2 r3 r4 h1 h2 h3 h4)
  · rw [isEHat3_b5Board_iff] at hE3; rcases hE3 with ⟨rfl, rfl, hr3, hr4⟩
    have hE12 : (IsEHat1 a (b5Board a (a - 1) (a - 1) r3 r4 h1 h2 h3 h4) ∨
        IsEHat2 a (b5Board a (a - 1) (a - 1) r3 r4 h1 h2 h3 h4)) → a - 2 ≤ r3 := by
      rintro (hE1 | hE2); · rw [isEHat1_b5Board_iff] at hE1; omega
      · rw [isEHat2_b5Board_iff] at hE2; omega
    rcases b5_cases hST with ⟨h1', _⟩ | ⟨_, _, _⟩ | ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
    · omega
    · omega
    · by_cases hca : c = a - 1
      · exact mkEHatFull (b5Board_adj_r4 (a - 1))
      · refine ⟨mkB5 a (a - 1) (a - 1) c (c - 1), b5Board_adj_r4 (c - 1),
          .inl ⟨inEHat_three, by simp only [card_b5Board]; omega, fun h12 ↦ ?_⟩⟩
        have := hE12 h12; simp only [card_b5Board]; omega
    · by_cases hr3_top : r3 = a - 2
      · exact mkEHatFull (b5Board_adj_r4 (a - 1))
      · exact mE (a - 1) (a - 1) (r3 + 1) r3 (by omega) (b5Board_adj_r3 (r3 + 1)) inEHat_three
  · rcases hS with hE1 | hE2 | hE3'
    · rw [isEHat1_b5Board_iff] at hE1
      rcases hE1.2 with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · exact absurd ((isEHat3_b5Board_iff _ _ _ _).mpr ⟨rfl, rfl, by omega, by omega⟩) hE3
      · rcases b5_cases hST with ⟨h1', _⟩ | ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
        · omega
        · exact mE (a - 1) (a - 1) (a - 2) (a - 3) (by omega) (b5Board_adj_r3 (a - 2)) inEHat_one
        · exact mE (a - 1) (a - 1) (a - 2) (a - 3) (by omega) (b5Board_adj_r2 (a - 1)) inEHat_one
        · exact mkEHatFull (b5Board_adj_r4 (a - 1))
      · rcases b5_cases hST with ⟨h1', rfl⟩ | ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
        · exact mE (a - 1) (a - 2) (a - 3) (a - 3) (by omega) (b5Board_adj_r2 (a - 2)) inEHat_one
        · exact mE (a - 1) (a - 2) (a - 3) (a - 3) (by omega) b5Board_adj_r1 inEHat_one
        · exact mE (a - 1) (a - 1) (a - 2) (a - 3) (by omega) (b5Board_adj_r2 (a - 1)) inEHat_one
        · exact mkEHatFull (b5Board_adj_r4 (a - 1))
    · rw [isEHat2_b5Board_iff] at hE2
      rcases hE2 with ⟨_, rfl, rfl, rfl, rfl⟩ | ⟨_, rfl, rfl, rfl, rfl⟩ | ⟨_, rfl, rfl, rfl, rfl⟩
      · exact absurd ((isEHat3_b5Board_iff _ _ _ _).mpr ⟨rfl, rfl, by omega, by omega⟩) hE3
      · rcases b5_cases hST with ⟨h1', _⟩ | ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
        · omega
        · exact mE (a - 1) (a - 1) (a - 2) (a - 3) (by omega) (b5Board_adj_r4 (a - 3)) inEHat_two
        · exact mkEHatFull (b5Board_adj_r4 (a - 1))
        · by_cases hc3 : c = a - 3
          · exact mE (a - 1) (a - 1) (a - 2) (a - 3) (by omega)
              (b5Board_adj_r2 (a - 1)) inEHat_two
          · exact mkEHatFull (b5Board_adj_r4 (a - 1))
      · rcases b5_cases hST with ⟨h1', rfl⟩ | ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
        · exact mE (a - 1) (a - 2) (a - 2) (a - 4) (by omega) (b5Board_adj_r4 (a - 4)) inEHat_two
        · exact mE (a - 1) (a - 1) (a - 2) (a - 3) (by omega) (b5Board_adj_r4 (a - 3)) inEHat_two
        · exact mkEHatFull (b5Board_adj_r4 (a - 1))
        · rcases (by omega : c = a - 4 ∨ c = a - 3 ∨ c = a - 2) with rfl | rfl | rfl
          · exact mE (a - 1) (a - 2) (a - 2) (a - 4) (by omega) b5Board_adj_r1 inEHat_two
          · exact mE (a - 1) (a - 1) (a - 2) (a - 3) (by omega)
              (b5Board_adj_r2 (a - 1)) inEHat_two
          · exact mkEHatFull (b5Board_adj_r4 (a - 1))
    · exact absurd hE3' hE3
/-- Every board state in `InEHat a` (`a ≥ 5`) is a `P`-position of `boardDigraph a 5`. -/
theorem isPPosition_of_inEHat {a : ℕ} (ha : 5 ≤ a) :
    ∀ S : BoardState a 5, InEHat a S →
      (boardDigraph a 5).IsPPosition (boardDigraph_wellFounded_flip a 5) S := by
  intro S; induction S using (boardDigraph_wellFounded_flip a 5).transGen.induction with
  | h S ih =>
    intro hS; rw [Digraph.isPPosition_iff_forall_isNPosition]; intro T hST
    obtain ⟨U, hTU, ⟨hEU, _, _⟩ | rfl⟩ := inEHat_step ha hS hST
    · exact ⟨U, hTU, ih U (.tail (.single hTU) hST) hEU⟩
    · exact ⟨fullBoard a 5, hTU, isPPosition_fullBoard a 5⟩

/-! ### 4. Move-count potentials and repaired midgame / boundary endgame transitions -/

/-- Upper-speed potential tracking fast eliminations (`Δ ≤ 4` per move pair). -/
noncomputable def b5FastPot (a : ℕ) (S : BoardState a 5) : ℕ := by
  classical exact if S = fullBoard a 5 then 4 * a - 4 else if InEHat a S then 4 * a - 8
    else if rowElimCount S.1 1 ≤ rowElimCount S.1 4 + 1 then 4 * rowElimCount S.1 1
    else 4 * rowElimCount S.1 1 - 4
/-- Remaining guaranteed extra-cell eliminations (`≥ 3` total across a complete strategy run). -/
noncomputable def b5RemExtra (a : ℕ) (S : BoardState a 5) : ℕ := by
  classical exact if S = fullBoard a 5 then 0
    else if InEHat a S ∨ rowElimCount S.1 1 ≤ rowElimCount S.1 4 + 1 then 1 else 2
@[simp] theorem b5FastPot_fullBoard (a : ℕ) : b5FastPot a (fullBoard a 5) = 4 * a - 4 := by
  classical simp [b5FastPot]
@[simp] theorem b5RemExtra_fullBoard (a : ℕ) : b5RemExtra a (fullBoard a 5) = 0 := by
  classical simp [b5RemExtra]
theorem b5FastPot_of_inEHat {a : ℕ} {S : BoardState a 5} (hS : InEHat a S) :
    b5FastPot a S = 4 * a - 8 := by classical simp [b5FastPot, ne_fullBoard_of_inEHat hS, hS]
theorem b5RemExtra_of_inEHat {a : ℕ} {S : BoardState a 5} (hS : InEHat a S) :
    b5RemExtra a S = 1 := by classical simp [b5RemExtra, ne_fullBoard_of_inEHat hS, hS]
/-- Overlap characterization: for `a ≥ 5`, `InSHat a ∩ InEHat a` is State 1 at `k = a - 2`. -/
theorem inSHat_and_inEHat_imp_state1_top {a : ℕ} (ha : 5 ≤ a) {S : BoardState a 5}
    (hS : InSHat a S) (hE : InEHat a S) :
    S = b5Board a (a - 2) (a - 3) (a - 3) (a - 3) (by omega) (by omega) le_rfl le_rfl := by
  have hcheck : ∀ {r1 r2 r3 r4 : ℕ} (h1 : r1 ≤ a - 1) (h2 : r2 ≤ r1) (h3 : r3 ≤ r2)
      (h4 : r4 ≤ r3), r1 < a - 1 → InEHat a (b5Board a r1 r2 r3 r4 h1 h2 h3 h4) →
      (r1 = a - 2 ∧ r2 = a - 3 ∧ r3 = a - 3 ∧ r4 = a - 3) ∨
      (r1 = a - 2 ∧ r2 = a - 2 ∧ r3 = a - 2 ∧ r4 = a - 5) := by
    rintro r1 r2 r3 r4 h1 h2 h3 h4 hr1 (h1' | h2' | h3')
    · rw [isEHat1_b5Board_iff] at h1'; omega
    · rw [isEHat2_b5Board_iff] at h2'; omega
    · rw [isEHat3_b5Board_iff] at h3'; omega
  rcases hS with ⟨k, _, hka, _, rfl⟩ | ⟨k, _, hka, ⟨m, hm⟩, rfl⟩ | ⟨k, _, hka, ⟨m, hm⟩, rfl⟩ |
    ⟨k, _, hka, ⟨m, hm⟩, rfl⟩ | ⟨k, _, hka, rfl⟩ | ⟨k, _, hka, rfl⟩ |
    ⟨r1, r2, r3, r4, hr1, h12, h23, h34, rfl⟩
  · rcases hcheck _ _ _ _ hka hE with h | h <;> (try omega); exact b5Board_eq_iff.mpr (by omega)
  all_goals { rcases hcheck _ _ _ _ ‹_ < a - 1› hE with h | h <;> omega }
theorem ne_fullBoard_of_inSHat {a : ℕ} {S : BoardState a 5} (hS : InSHat a S) :
    S ≠ fullBoard a 5 := fun heq ↦ by
  subst heq; have hpos := rowOpenCount_one_pos_of_inSHat hS
  rw [coe_fullBoard, rowOpenCount_def, sdiff_self] at hpos; simp at hpos
theorem b5FastPot_of_inSHat {a : ℕ} (ha : 5 ≤ a) {S : BoardState a 5} (hS : InSHat a S) :
    b5FastPot a S = if rowElimCount S.1 1 ≤ rowElimCount S.1 4 + 1 then 4 * rowElimCount S.1 1
      else 4 * rowElimCount S.1 1 - 4 := by
  classical by_cases hE : InEHat a S
  · rw [b5FastPot_of_inEHat hE, inSHat_and_inEHat_imp_state1_top ha hS hE]
    simp only [rowElimCount_b5Board_one, rowElimCount_b5Board_four]; split_ifs <;> omega
  · simp [b5FastPot, ne_fullBoard_of_inSHat hS, hE]
theorem b5RemExtra_of_inSHat {a : ℕ} (ha : 5 ≤ a) {S : BoardState a 5} (hS : InSHat a S) :
    b5RemExtra a S = if rowElimCount S.1 1 ≤ rowElimCount S.1 4 + 1 then 1 else 2 := by
  classical by_cases hE : InEHat a S
  · rw [b5RemExtra_of_inEHat hE, inSHat_and_inEHat_imp_state1_top ha hS hE]
    simp only [rowElimCount_b5Board_one, rowElimCount_b5Board_four]; split_ifs <;> omega
  · simp [b5RemExtra, ne_fullBoard_of_inSHat hS, hE]
private abbrev MidRes (a : ℕ) (S T : BoardState a 5) : Prop :=
  ∃ U : BoardState a 5, (boardDigraph a 5).Adj T U ∧ InSHat a U ∧
    b5FastPot a U ≤ b5FastPot a S + 4 ∧
    S.1.card + b5RemExtra a S + 2 ≤ U.1.card + b5RemExtra a U
private lemma mS {a r1 r2 r3 r4 : ℕ} (ha : 5 ≤ a)
    {h1 : r1 ≤ a - 1} {h2 : r2 ≤ r1} {h3 : r3 ≤ r2} {h4 : r4 ≤ r3} {T : BoardState a 5}
    (hS0 : InSHat a (b5Board a r1 r2 r3 r4 h1 h2 h3 h4)) (s1 s2 s3 s4 : ℕ)
    (hs : s1 ≤ a - 1 ∧ s2 ≤ s1 ∧ s3 ≤ s2 ∧ s4 ≤ s3)
    (hTU : (boardDigraph a 5).Adj T (mkB5 a s1 s2 s3 s4 hs))
    (hU : InSHat a (mkB5 a s1 s2 s3 s4 hs))
    (hb : (if s1 ≤ s4 + 1 then 4 * s1 else 4 * s1 - 4) ≤
        (if r1 ≤ r4 + 1 then 4 * r1 else 4 * r1 - 4) + 4 ∧
      r1 + r2 + r3 + r4 + (if r1 ≤ r4 + 1 then 1 else 2) + 2 ≤
        s1 + s2 + s3 + s4 + (if s1 ≤ s4 + 1 then 1 else 2) := by split_ifs <;> omega) :
    MidRes a (b5Board a r1 r2 r3 r4 h1 h2 h3 h4) T :=
  ⟨mkB5 a s1 s2 s3 s4 hs, hTU, hU,
    by rw [b5FastPot_of_inSHat ha hU, b5FastPot_of_inSHat ha hS0]
       simpa only [rowElimCount_b5Board_one, rowElimCount_b5Board_four] using hb.1,
    by rw [b5RemExtra_of_inSHat ha hU, b5RemExtra_of_inSHat ha hS0]
       simpa only [rowElimCount_b5Board_one, rowElimCount_b5Board_four, card_b5Board] using hb.2⟩

/-- Sharp midgame closure with potentials (`a ≥ 5`, `≥ 2` open in row 1, `≥ 3` in Family 2). -/
theorem lemma_midgame_bounds {a : ℕ} (ha : 5 ≤ a) {S T : BoardState a 5}
    (hS : InSHat a S) (hopen : 2 ≤ rowOpenCount a S.1 1)
    (hopen2 : IsSHat2 a S → 3 ≤ rowOpenCount a S.1 1) (hST : (boardDigraph a 5).Adj S T) :
    ∃ U : BoardState a 5, (boardDigraph a 5).Adj T U ∧ InSHat a U ∧
      b5FastPot a U ≤ b5FastPot a S + 4 ∧
      S.1.card + b5RemExtra a S + 2 ≤ U.1.card + b5RemExtra a U := by
  have hS0 := hS; rcases hS with h1 | h2 | h3 | h4 | h5 | h6 | h7
  · obtain ⟨k, hk2, hka, ⟨m, hm⟩, rfl⟩ := h1; simp only [rowOpenCount_b5Board_one] at hopen
    rcases b5_cases hST with ⟨h1', rfl⟩ | ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
    exacts [mS ha hS0 (k + 1) (k + 1) (k - 1) (k - 1) (by omega) (b5Board_adj_r2 (k + 1))
        inSHat_five,
      mS ha hS0 (k + 1) (k + 1) (k - 1) (k - 1) (by omega) (b5Board_adj_r2 (k + 1)) inSHat_five,
      mS ha hS0 (k + 1) k k (k - 1) (by omega) b5Board_adj_r1
        (inSHat_four (hev := ⟨m, by omega⟩)),
      mS ha hS0 (k + 1) (k + 1) (k + 1) k (by omega) (b5Board_adj_r3 (k + 1))
        (inSHat_two (hev := ⟨m, by omega⟩))]
  · have hopen3 := hopen2 h2; obtain ⟨k, hk1, hka, ⟨m, hm⟩, rfl⟩ := h2
    simp only [rowOpenCount_b5Board_one] at hopen3
    rcases b5_cases hST with ⟨h1', rfl⟩ | ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
    exacts [mS ha hS0 (k + 1) k k k (by omega) (b5Board_adj_r4 k)
        (inSHat_one (hodd := ⟨m - 1, by omega⟩)),
      mS ha hS0 (k + 2) (k + 1) k (k - 1) (by omega) b5Board_adj_r1 inSHat_six,
      mS ha hS0 (k + 2) (k + 2) (k + 1) (k - 1) (by omega) (b5Board_adj_r2 (k + 2))
        (inSHat_three (hev := ⟨m - 1, by omega⟩)),
      mS ha hS0 (k + 1) k k k (by omega) b5Board_adj_r1 (inSHat_one (hodd := ⟨m - 1, by omega⟩))]
  · obtain ⟨k, hk3, hka, hev, rfl⟩ := h3; simp only [rowOpenCount_b5Board_one] at hopen
    rcases b5_cases hST with ⟨h1', rfl⟩ | ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
    · exact mS ha hS0 (k + 1) k (k - 1) (k - 2) (by omega) (b5Board_adj_r4 (k - 2)) inSHat_six
    · exact mS ha hS0 (k + 1) (k + 1) (k - 1) (k - 1) (by omega) (b5Board_adj_r4 (k - 1))
        inSHat_five
    · exact mS ha hS0 k k k (k - 1) (by omega) (b5Board_adj_r4 (k - 1)) (inSHat_two (hev := hev))
    · by_cases hck1 : c = k - 1
      · exact mS ha hS0 (k + 1) (k + 1) (k - 1) (k - 1) (by omega) (b5Board_adj_r2 (k + 1))
          inSHat_five
      · exact mS ha hS0 (k + 1) k (k - 1) (k - 2) (by omega) b5Board_adj_r1 inSHat_six
  · obtain ⟨k, hk2, hka, hev, rfl⟩ := h4; simp only [rowOpenCount_b5Board_one] at hopen
    rcases b5_cases hST with ⟨h1', rfl⟩ | ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
    · exact mS ha hS0 (k + 1) k (k - 1) (k - 2) (by omega) (b5Board_adj_r2 k) inSHat_six
    · exact mS ha hS0 (k + 1) k (k - 1) (k - 2) (by omega) b5Board_adj_r1 inSHat_six
    · exact mS ha hS0 k k k (k - 1) (by omega) (b5Board_adj_r4 (k - 1)) (inSHat_two (hev := hev))
    · exact mS ha hS0 k k k (k - 1) (by omega) (b5Board_adj_r3 k) (inSHat_two (hev := hev))
  · obtain ⟨k, hk3, hka, rfl⟩ := h5; simp only [rowOpenCount_b5Board_one] at hopen
    rcases b5_cases hST with ⟨h1', rfl⟩ | ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
    · exact mS ha hS0 (k + 1) k (k - 1) (k - 2) (by omega) (b5Board_adj_r3 (k - 1)) inSHat_six
    · exact mS ha hS0 (k + 1) (k + 1) (k - 1) (k - 1) (by omega) (b5Board_adj_r4 (k - 1))
        inSHat_five
    · by_cases hck : c = k
      · rcases Nat.even_or_odd (a - 1 - k) with hev | ⟨m, hm⟩
        · exact mS ha hS0 k k k (k - 1) (by omega) (b5Board_adj_r4 (k - 1))
            (inSHat_two (hev := hev))
        · exact mS ha hS0 (k + 1) (k + 1) k (k - 2) (by omega) (b5Board_adj_r2 (k + 1))
            (inSHat_three (hev := ⟨m, by omega⟩))
      · exact mS ha hS0 (k + 1) k (k - 1) (k - 2) (by omega) b5Board_adj_r1 inSHat_six
    · exact mS ha hS0 (k + 1) (k + 1) (k - 1) (k - 1) (by omega) (b5Board_adj_r2 (k + 1))
        inSHat_five
  · obtain ⟨k, hk3, hka, rfl⟩ := h6; simp only [rowOpenCount_b5Board_one] at hopen
    rcases b5_cases hST with ⟨h1', rfl⟩ | ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
    · exact mS ha hS0 (k + 1) k (k - 2) (k - 3) (by omega) (b5Board_adj_r2 k) inSHat_seven
    · exact mS ha hS0 k k (k - 2) (k - 2) (by omega) (b5Board_adj_r4 (k - 2)) inSHat_five
    · rcases Nat.even_or_odd (a - 1 - k) with hev | hodd
      · exact mS ha hS0 k k (k - 1) (k - 3) (by omega) (b5Board_adj_r2 k)
          (inSHat_three (hev := hev))
      · exact mS ha hS0 k (k - 1) (k - 1) (k - 1) (by omega) (b5Board_adj_r4 (k - 1))
          (inSHat_one (hodd := hodd))
    · exact mS ha hS0 k k (k - 2) (k - 2) (by omega) (b5Board_adj_r2 k) inSHat_five
  · obtain ⟨r1, r2, r3, r4, hr1, h12, h23, h34, rfl⟩ := h7
    simp only [rowOpenCount_b5Board_one] at hopen
    rcases b5_cases hST with ⟨h1', rfl⟩ | ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
    · exact mS ha hS0 (r1 + 1) r1 r3 r4 (by omega) (b5Board_adj_r2 r1) inSHat_seven
    · exact mS ha hS0 (r1 + 1) r1 r3 r4 (by omega) b5Board_adj_r1 inSHat_seven
    · by_cases hcr2 : c = r2
      · rcases Nat.even_or_odd (a - 1 - r1) with hev | hodd
        · exact mS ha hS0 r1 (r1 - 1) (r1 - 1) (r1 - 2) (by omega) (b5Board_adj_r4 (r2 - 1))
            (inSHat_four (hev := hev))
        · exact mS ha hS0 r1 (r1 - 1) (r1 - 1) (r1 - 1) (by omega) (b5Board_adj_r4 r2)
            (inSHat_one (hodd := hodd))
      · by_cases hc_edge : c = r2 - 1
        · exact mS ha hS0 r1 (r1 - 1) (r1 - 2) (r1 - 3) (by omega) (b5Board_adj_r4 (c - 1))
            inSHat_six
        · exact mS ha hS0 r1 r2 c (c - 1) (by omega) (b5Board_adj_r4 (c - 1)) inSHat_seven
    · by_cases hr3_edge : r3 + 2 = r2
      · exact mS ha hS0 r1 (r1 - 1) (r1 - 2) (r1 - 3) (by omega) (b5Board_adj_r3 (r3 + 1))
          inSHat_six
      · exact mS ha hS0 r1 r2 (r3 + 1) r3 (by omega) (b5Board_adj_r3 (r3 + 1)) inSHat_seven
/-- Sharp repaired midgame closure (`a ≥ 5`, `≥ 2` open cells in row 1, `≥ 3` in Family 2). -/
theorem lemma_midgame {a : ℕ} (ha : 5 ≤ a) {S T : BoardState a 5}
    (hS : InSHat a S) (hopen : 2 ≤ rowOpenCount a S.1 1)
    (hopen2 : IsSHat2 a S → 3 ≤ rowOpenCount a S.1 1) (hST : (boardDigraph a 5).Adj S T) :
    ∃ U : BoardState a 5, (boardDigraph a 5).Adj T U ∧ InSHat a U :=
  (lemma_midgame_bounds ha hS hopen hopen2 hST).imp fun _ hU ↦ ⟨hU.1, hU.2.1⟩
/-- Boundary counterexamples showing both row-1 open-cell guards in `lemma_midgame` are sharp. -/
theorem counterexample_lemma_midgame :
    (let S₁ := b5Board 5 3 2 1 0 (by omega) (by omega) (by omega) (by omega)
     let T₁ := b5Board 5 4 2 1 0 le_rfl (by omega) (by omega) (by omega)
     InSHat 5 S₁ ∧ 0 < rowOpenCount 5 S₁.1 1 ∧ (boardDigraph 5 5).Adj S₁ T₁ ∧
       ∀ U : BoardState 5 5, (boardDigraph 5 5).Adj T₁ U → ¬ InSHat 5 U) ∧
    (let S₂ := b5Board 5 2 2 2 1 (by omega) le_rfl le_rfl (by omega)
     let T₂ := b5Board 5 3 3 2 1 (by omega) le_rfl (by omega) (by omega)
     IsSHat2 5 S₂ ∧ rowOpenCount 5 S₂.1 1 = 2 ∧ (boardDigraph 5 5).Adj S₂ T₂ ∧
       ∀ U : BoardState 5 5, (boardDigraph 5 5).Adj T₂ U → ¬ InSHat 5 U) := by
  constructor
  · refine ⟨inSHat_six, by simp, b5Board_adj_r1, fun U hTU hU ↦ ?_⟩
    have hpos := rowOpenCount_one_pos_of_inSHat hU
    rcases b5_cases hTU with ⟨h1', _⟩ | ⟨c, hc, hUeq⟩ | ⟨c, hc, hUeq⟩ | ⟨c, hc, hUeq⟩
    · omega
    all_goals { rw [hUeq, rowOpenCount_b5Board_one] at hpos; omega }
  · refine ⟨⟨2, by omega, by omega, ⟨1, rfl⟩, rfl⟩, by simp, b5Board_adj_r2 3, fun U hTU hU ↦ ?_⟩
    rcases b5_cases hTU with ⟨h1', hUeq⟩ | ⟨c, hc, hUeq⟩ | ⟨c, hc, hUeq⟩ | ⟨c, hc, hUeq⟩ <;>
      { rw [hUeq] at hU; rcases (inSHat_five_board_iff _ _ _ _).mp hU with h | h | h | h | h <;>
          omega }
private lemma step_of_inEHat_bounds {a : ℕ} (ha : 5 ≤ a) {S T : BoardState a 5}
    (hE : InEHat a S) (hST : (boardDigraph a 5).Adj S T) :
    ∃ U : BoardState a 5, (boardDigraph a 5).Adj T U ∧ (InEHat a U ∨ U = fullBoard a 5) ∧
      b5FastPot a U ≤ b5FastPot a S + 4 ∧
      S.1.card + b5RemExtra a S + 2 ≤ U.1.card + b5RemExtra a U := by
  obtain ⟨U, hTU, ⟨hEU, hcard_lo, _⟩ | rfl⟩ := inEHat_step ha hE hST
  · exact ⟨U, hTU, .inl hEU, by rw [b5FastPot_of_inEHat hEU, b5FastPot_of_inEHat hE]; omega,
      by rw [b5RemExtra_of_inEHat hEU, b5RemExtra_of_inEHat hE]; omega⟩
  · refine ⟨fullBoard a 5, hTU, .inr rfl,
      by rw [b5FastPot_fullBoard, b5FastPot_of_inEHat hE]; omega, ?_⟩
    rw [b5RemExtra_fullBoard, b5RemExtra_of_inEHat hE]; have := card_add_three_le_of_inEHat hE
    omega
private abbrev EndRes (a : ℕ) (S T : BoardState a 5) : Prop :=
  ∃ U : BoardState a 5, (boardDigraph a 5).Adj T U ∧
    (InEHat a U ∨ U = fullBoard a 5 ∨ (InSHat a U ∧ rowOpenCount a U.1 1 = 1)) ∧
    b5FastPot a U ≤ b5FastPot a S + 4 ∧
    S.1.card + b5RemExtra a S + 2 ≤ U.1.card + b5RemExtra a U
private lemma eE {a r1 r2 r3 r4 : ℕ} (ha : 5 ≤ a)
    {h1 : r1 ≤ a - 1} {h2 : r2 ≤ r1} {h3 : r3 ≤ r2} {h4 : r4 ≤ r3} {T : BoardState a 5}
    (hS0 : InSHat a (b5Board a r1 r2 r3 r4 h1 h2 h3 h4)) (s1 s2 s3 s4 : ℕ)
    (hs : s1 ≤ a - 1 ∧ s2 ≤ s1 ∧ s3 ≤ s2 ∧ s4 ≤ s3)
    (hTU : (boardDigraph a 5).Adj T (mkB5 a s1 s2 s3 s4 hs))
    (hEU : InEHat a (mkB5 a s1 s2 s3 s4 hs))
    (hb : 4 * a - 8 ≤ (if r1 ≤ r4 + 1 then 4 * r1 else 4 * r1 - 4) + 4 ∧
      r1 + r2 + r3 + r4 + (if r1 ≤ r4 + 1 then 1 else 2) + 2 ≤ s1 + s2 + s3 + s4 + 1 := by
        split_ifs <;> omega) : EndRes a (b5Board a r1 r2 r3 r4 h1 h2 h3 h4) T :=
  ⟨mkB5 a s1 s2 s3 s4 hs, hTU, .inl hEU,
    by rw [b5FastPot_of_inEHat hEU, b5FastPot_of_inSHat ha hS0]
       simpa only [rowElimCount_b5Board_one, rowElimCount_b5Board_four] using hb.1,
    by rw [b5RemExtra_of_inEHat hEU, b5RemExtra_of_inSHat ha hS0]
       simpa only [rowElimCount_b5Board_one, rowElimCount_b5Board_four, card_b5Board] using hb.2⟩
private lemma eS {a r1 r2 r3 r4 : ℕ} (ha : 5 ≤ a)
    {h1 : r1 ≤ a - 1} {h2 : r2 ≤ r1} {h3 : r3 ≤ r2} {h4 : r4 ≤ r3} {T : BoardState a 5}
    (hS0 : InSHat a (b5Board a r1 r2 r3 r4 h1 h2 h3 h4)) (h1open : a - 1 - r1 = 1) (s3 s4 : ℕ)
    (hs : r1 ≤ a - 1 ∧ r2 ≤ r1 ∧ s3 ≤ r2 ∧ s4 ≤ s3)
    (hTU : (boardDigraph a 5).Adj T (mkB5 a r1 r2 s3 s4 hs))
    (hSU : InSHat a (mkB5 a r1 r2 s3 s4 hs))
    (hb : r3 < s3 ∧ s4 + 1 = s3 ∧ r4 + 1 = r3 ∧ r1 = r2 + 1 := by omega) :
    EndRes a (b5Board a r1 r2 r3 r4 h1 h2 h3 h4) T :=
  ⟨mkB5 a r1 r2 s3 s4 hs, hTU, .inr (.inr ⟨hSU, by simpa [mkB5] using h1open⟩),
    by rw [b5FastPot_of_inSHat ha hSU, b5FastPot_of_inSHat ha hS0]
       simp only [mkB5, rowElimCount_b5Board_one, rowElimCount_b5Board_four]; split_ifs <;> omega,
    by rw [b5RemExtra_of_inSHat ha hSU, b5RemExtra_of_inSHat ha hS0]
       simp only [mkB5, rowElimCount_b5Board_one, rowElimCount_b5Board_four, card_b5Board]
       split_ifs <;> omega⟩

/-- Sharp boundary endgame transition with potential bounds (`a ≥ 5`). -/
theorem lemma_end_boundary_step_bounds {a : ℕ} (ha : 5 ≤ a) {S T : BoardState a 5}
    (hS : InSHat a S)
    (hbdry : rowOpenCount a S.1 1 = 1 ∨ (IsSHat2 a S ∧ rowOpenCount a S.1 1 = 2))
    (hST : (boardDigraph a 5).Adj S T) :
    ∃ U : BoardState a 5, (boardDigraph a 5).Adj T U ∧
      (InEHat a U ∨ U = fullBoard a 5 ∨ (InSHat a U ∧ rowOpenCount a U.1 1 = 1)) ∧
      b5FastPot a U ≤ b5FastPot a S + 4 ∧
      S.1.card + b5RemExtra a S + 2 ≤ U.1.card + b5RemExtra a U := by
  have hS0 := hS; rcases hbdry with h1open | ⟨hS2, h2open⟩
  · rcases hS with h1 | h2 | h3 | h4 | h5 | h6 | h7
    · obtain ⟨k, _, hka, _, rfl⟩ := h1; simp only [rowOpenCount_b5Board_one] at h1open
      exact (step_of_inEHat_bounds ha inEHat_one hST).imp fun _ ⟨h1, h2, h3, h4⟩ ↦
        ⟨h1, h2.elim Or.inl (.inr ∘ .inl), h3, h4⟩
    · obtain ⟨k, _, _, ⟨m, _⟩, rfl⟩ := h2; simp only [rowOpenCount_b5Board_one] at h1open; omega
    · obtain ⟨k, _, _, ⟨m, _⟩, rfl⟩ := h3; simp only [rowOpenCount_b5Board_one] at h1open; omega
    · obtain ⟨k, _, _, ⟨m, _⟩, rfl⟩ := h4; simp only [rowOpenCount_b5Board_one] at h1open; omega
    · obtain ⟨k, hk3, hka, rfl⟩ := h5; simp only [rowOpenCount_b5Board_one] at h1open
      rcases b5_cases hST with ⟨h1', rfl⟩ | ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
      · exact eE ha hS0 (a - 1) (a - 2) (a - 2) (a - 4) (by omega)
          (b5Board_adj_r3 (a - 2)) inEHat_two
      · exact eE ha hS0 (a - 1) (a - 1) (a - 3) (a - 4) (by omega)
          (b5Board_adj_r3 (a - 3)) inEHat_three
      · by_cases hca2 : c = a - 2
        · exact eE ha hS0 (a - 1) (a - 2) (a - 2) (a - 4) (by omega) b5Board_adj_r1 inEHat_two
        · exact eE ha hS0 (a - 1) (a - 1) (a - 3) (a - 4) (by omega)
            (b5Board_adj_r2 (a - 1)) inEHat_three
      · exact eE ha hS0 (a - 1) (a - 2) (a - 3) (a - 3) (by omega) b5Board_adj_r1 inEHat_one
    · obtain ⟨k, hk3, hka, rfl⟩ := h6; simp only [rowOpenCount_b5Board_one] at h1open
      rcases b5_cases hST with ⟨h1', rfl⟩ | ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
      exacts [eE ha hS0 (a - 1) (a - 1) (a - 4) (a - 5) (by omega) (b5Board_adj_r2 (a - 1))
          inEHat_three,
        eE ha hS0 (a - 1) (a - 1) (a - 4) (a - 5) (by omega) (b5Board_adj_r2 (a - 1))
          inEHat_three,
        eE ha hS0 (a - 2) (a - 3) (a - 3) (a - 3) (by omega) (b5Board_adj_r4 (a - 3)) inEHat_one,
        eE ha hS0 (a - 2) (a - 3) (a - 3) (a - 3) (by omega) (b5Board_adj_r4 (a - 3)) inEHat_one]
    · obtain ⟨r1, r2, r3, r4, hr1, h12, h23, h34, rfl⟩ := h7
      simp only [rowOpenCount_b5Board_one] at h1open
      rcases b5_cases hST with ⟨h1', rfl⟩ | ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
      · exact eE ha hS0 (a - 1) (a - 1) r3 r4 (by omega) (b5Board_adj_r2 (a - 1)) inEHat_three
      · exact eE ha hS0 (a - 1) (a - 1) r3 r4 (by omega) (b5Board_adj_r2 (a - 1)) inEHat_three
      · by_cases hca3 : c = a - 3
        · exact eE ha hS0 (a - 2) (a - 3) (a - 3) (a - 3) (by omega)
            (b5Board_adj_r4 (a - 3)) inEHat_one
        · exact eS ha hS0 h1open c (c - 1) (by omega) (b5Board_adj_r4 (c - 1))
            (if hc4 : c = r2 - 1 then inSHat_six else inSHat_seven)
      · exact eS ha hS0 h1open (r3 + 1) r3 (by omega) (b5Board_adj_r3 (r3 + 1))
          (if hr3_edge : r3 + 2 = r2 then inSHat_six else inSHat_seven)
  · obtain ⟨k, hk1, hka, hev, rfl⟩ := hS2; simp only [rowOpenCount_b5Board_one] at h2open
    rcases b5_cases hST with ⟨h1', rfl⟩ | ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
    exacts [
      eE ha hS0 (a - 2) (a - 3) (a - 3) (a - 3) (by omega) (b5Board_adj_r4 (a - 3)) inEHat_one,
      eE ha hS0 (a - 1) (a - 1) (a - 3) (a - 4) (by omega) (b5Board_adj_r2 (a - 1)) inEHat_three,
      eE ha hS0 (a - 1) (a - 2) (a - 2) (a - 4) (by omega) b5Board_adj_r1 inEHat_two,
      eE ha hS0 (a - 2) (a - 3) (a - 3) (a - 3) (by omega) b5Board_adj_r1 inEHat_one]
/-- Sharp boundary endgame transition (`a ≥ 5`) from `InSHat a` at the row-1 boundary. -/
theorem lemma_end_boundary_step {a : ℕ} (ha : 5 ≤ a) {S T : BoardState a 5}
    (hS : InSHat a S)
    (hbdry : rowOpenCount a S.1 1 = 1 ∨ (IsSHat2 a S ∧ rowOpenCount a S.1 1 = 2))
    (hST : (boardDigraph a 5).Adj S T) :
    ∃ U : BoardState a 5, (boardDigraph a 5).Adj T U ∧
      (InEHat a U ∨ U = fullBoard a 5 ∨ (InSHat a U ∧ rowOpenCount a U.1 1 = 1)) :=
  (lemma_end_boundary_step_bounds ha hS hbdry hST).imp fun _ hU ↦ ⟨hU.1, hU.2.1⟩
/-- Boundary counterexamples to the unguarded 1-step `\widehat{E}` transition claim on `a = 5`. -/
theorem counterexample_lemma_end :
    (let S := b5Board 5 3 2 2 2 (by omega) (by omega) le_rfl le_rfl
     let T := b5Board 5 3 3 3 3 (by omega) le_rfl le_rfl le_rfl
     InSHat 5 S ∧ rowOpenCount 5 S.1 1 = 1 ∧ (boardDigraph 5 5).Adj S T ∧
       (boardDigraph 5 5).Adj T (fullBoard 5 5) ∧
       ∀ U : BoardState 5 5, (boardDigraph 5 5).Adj T U → ¬ InEHat 5 U) ∧
    (let S' := b5Board 5 2 1 1 0 (by omega) (by omega) le_rfl (by omega)
     let T' := b5Board 5 3 1 1 0 (by omega) (by omega) le_rfl (by omega)
     InSHat 5 S' ∧ rowOpenCount 5 S'.1 1 = 2 ∧ (boardDigraph 5 5).Adj S' T' ∧
       ∀ U : BoardState 5 5, (boardDigraph 5 5).Adj T' U → ¬ InEHat 5 U) := by
  have hnotE5 {u1 u2 u3 u4 : ℕ} (g1 : u1 ≤ 4) (g2 : u2 ≤ u1) (g3 : u3 ≤ u2) (g4 : u4 ≤ u3)
      (hEU : InEHat 5 (b5Board 5 u1 u2 u3 u4 g1 g2 g3 g4)) :
      u4 ≤ 2 ∧ ((2 ≤ u3 ∧ 2 ≤ u4) ∨ (3 ≤ u2 ∧ 3 ≤ u3) ∨ (u1 = 4 ∧ u2 = 4)) := by
    rcases hEU with h1 | h2 | h3
    · have := (isEHat1_b5Board_iff g1 g2 g3 g4).mp h1; exact ⟨by omega, .inl (by omega)⟩
    · have := (isEHat2_b5Board_iff g1 g2 g3 g4).mp h2; exact ⟨by omega, .inr (.inl (by omega))⟩
    · have := (isEHat3_b5Board_iff g1 g2 g3 g4).mp h3
      exact ⟨by omega, .inr (.inr (by omega))⟩
  constructor
  · have hfull : mkB5 5 4 4 4 4 = fullBoard 5 5 := b5Board_eq_fullBoard_iff.mpr (by simp)
    refine ⟨inSHat_one (hodd := ⟨0, rfl⟩), by simp, b5Board_adj_r4 3, hfull ▸ b5Board_adj_r4 4,
      fun U hTU hEU ↦ ?_⟩
    rcases b5_cases hTU with ⟨h1', hUeq⟩ | ⟨c, hc, hUeq⟩ | ⟨c, hc, hUeq⟩ | ⟨c, hc, hUeq⟩ <;>
      { rw [hUeq] at hEU; have := (hnotE5 _ _ _ _ hEU).1; omega }
  · refine ⟨inSHat_four (hev := ⟨1, rfl⟩), by simp, b5Board_adj_r1, fun U hTU hEU ↦ ?_⟩
    rcases b5_cases hTU with ⟨h1', hUeq⟩ | ⟨c, hc, hUeq⟩ | ⟨c, hc, hUeq⟩ | ⟨c, hc, hUeq⟩ <;>
      { rw [hUeq] at hEU; rcases (hnotE5 _ _ _ _ hEU).2 with h | h | h <;> omega }
/-- Unified strategy step with potential bounds on `InSHat a ∪ InEHat a` (`a ≥ 5`). -/
theorem inSHat_or_inEHat_step_bounds {a : ℕ} (ha : 5 ≤ a) {S T : BoardState a 5}
    (hS : InSHat a S ∨ InEHat a S) (hST : (boardDigraph a 5).Adj S T) :
    ∃ U : BoardState a 5, (boardDigraph a 5).Adj T U ∧
      (InSHat a U ∨ InEHat a U ∨ U = fullBoard a 5) ∧
      b5FastPot a U ≤ b5FastPot a S + 4 ∧
      S.1.card + b5RemExtra a S + 2 ≤ U.1.card + b5RemExtra a U := by
  by_cases hE : InEHat a S
  · exact (step_of_inEHat_bounds ha hE hST).imp fun _ ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, .inr h2, h3, h4⟩
  · have hS' : InSHat a S := hS.resolve_right hE
    have hpos := rowOpenCount_one_pos_of_inSHat hS'
    by_cases hbdry : rowOpenCount a S.1 1 = 1 ∨ (IsSHat2 a S ∧ rowOpenCount a S.1 1 = 2)
    · obtain ⟨U, hTU, hU, hp, hr⟩ := lemma_end_boundary_step_bounds ha hS' hbdry hST
      exact ⟨U, hTU, hU.elim (.inr ∘ .inl) (·.elim (.inr ∘ .inr) fun h ↦ .inl h.1), hp, hr⟩
    · obtain ⟨U, hTU, hSU, hp, hr⟩ := lemma_midgame_bounds ha hS' (by omega)
        (fun hS2 ↦ by have : rowOpenCount a S.1 1 ≠ 2 := fun heq ↦ hbdry (.inr ⟨hS2, heq⟩); omega)
        hST
      exact ⟨U, hTU, .inl hSU, hp, hr⟩
/-- Unified strategy step on `InSHat a ∪ InEHat a` (`a ≥ 5`). -/
theorem inSHat_or_inEHat_step {a : ℕ} (ha : 5 ≤ a) {S T : BoardState a 5}
    (hS : InSHat a S ∨ InEHat a S) (hST : (boardDigraph a 5).Adj S T) :
    ∃ U : BoardState a 5, (boardDigraph a 5).Adj T U ∧
      (InSHat a U ∨ InEHat a U ∨ U = fullBoard a 5) :=
  (inSHat_or_inEHat_step_bounds ha hS hST).imp fun _ hU ↦ ⟨hU.1, hU.2.1⟩
/-- Every board state in `InSHat a` (`a ≥ 5`) is a `P`-position of `boardDigraph a 5`. -/
theorem isPPosition_of_inSHat {a : ℕ} (ha : 5 ≤ a) :
    ∀ S : BoardState a 5, InSHat a S →
      (boardDigraph a 5).IsPPosition (boardDigraph_wellFounded_flip a 5) S := by
  have hboth : ∀ S : BoardState a 5, InSHat a S ∨ InEHat a S →
      (boardDigraph a 5).IsPPosition (boardDigraph_wellFounded_flip a 5) S := by
    intro S; induction S using (boardDigraph_wellFounded_flip a 5).transGen.induction with
    | h S ih =>
      intro hS; rw [Digraph.isPPosition_iff_forall_isNPosition]; intro T hST
      obtain ⟨U, hTU, hSU | hEU | rfl⟩ := inSHat_or_inEHat_step ha hS hST
      · exact ⟨U, hTU, ih U (.tail (.single hTU) hST) (.inl hSU)⟩
      · exact ⟨U, hTU, ih U (.tail (.single hTU) hST) (.inr hEU)⟩
      · exact ⟨fullBoard a 5, hTU, isPPosition_fullBoard a 5⟩
  exact fun S hS ↦ hboth S (.inl hS)

end Papers.arxiv_2411_17875
