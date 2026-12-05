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

public import Mathlib.Combinatorics.Young.YoungDiagram
public import Papers.arxiv_2411_17875.SmallBoardStrategies

/-!
# Young Diagrams, Binomial Board Enumeration, and Class-P Counts (Section 7.4, Table 2)

This module formalizes Section 7.4 (`\label{S:other}`, Table 2, lines
1523–1550) of Lara Pudwell, *On an Erdős-Szekeres Game* (`arXiv:2411.17875`, DMTCS vol. 27:1,
2026), under standard Lean axioms:

1. **`YoungDiagram` order isomorphism**: `boardStateOrderIsoYoungDiagram` identifies
   `BoardState a b` with `YoungDiagram`s fitting inside `range (b - 1) ×ˢ range (a - 1)` and
   commutes with board transposition (`boardStateOrderIsoYoungDiagram_transpose`).
2. **Binomial board enumeration**: `card_allBoardStates` and `natCard_boardState` prove that
   `allBoardStates a b` has cardinality `((a - 1) + (b - 1)).choose (a - 1)`.
3. **Class-`P` board characterization and Table 2 verification**: `isBoardPPosBool_eq_true_iff`,
   `pPositionBoardCount_eq_card_filter`, closed forms `pPositionBoardCount_two` and
   `pPositionBoardCount_three`, and kernel-verified DP verification `table2_pPositionBoardCounts`
   for all 30 entries (`2 ≤ b ≤ 6`, `b ≤ a ≤ 9`) of Table 2.

## Source correspondence

- `ESgame_final.tex`:
  - Section 7.4 (Table 2, lines 1523–1550): Young-diagram bijection,
    `\binom{(a - 1) + (b - 1)}{a - 1}` enumeration, and class-`P` board counts.

## Formalization Notes

None.
-/

public section

open Function

namespace Papers.arxiv_2411_17875

section YoungDiagramsAndEnumerations

/-! ### 1. `YoungDiagram` isomorphism and binomial enumeration -/

/-- Order isomorphism identifying 1-indexed `(a, b)` board states `(c, r) ∈ S.1` with 0-indexed
`YoungDiagram`s `μ` whose cells `(r - 1, c - 1)` lie in `range (b - 1) ×ˢ range (a - 1)`. -/
def boardStateOrderIsoYoungDiagram (a b : ℕ) :
    BoardState a b ≃o
      { μ : YoungDiagram // μ.cells ⊆ Finset.range (b - 1) ×ˢ Finset.range (a - 1) } where
  toFun S :=
    ⟨⟨S.1.image fun p ↦ (p.2 - 1, p.1 - 1), fun q u hle hq ↦ by
      obtain ⟨p, hpS, rfl⟩ := Finset.mem_coe.mp hq |> Finset.mem_image.mp
      obtain ⟨hp1, _, hp2, _⟩ := mem_boardGrid.mp (S.2.1 hpS)
      obtain ⟨h1, h2⟩ := Prod.le_def.mp hle; dsimp at h1 h2
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(u.2 + 1, u.1 + 1),
        S.2.2 p hpS (mem_rectTo.mpr ⟨by omega, by omega, by omega, by omega⟩),
        by apply Prod.ext <;> omega⟩)⟩,
     fun q hq ↦ by
      obtain ⟨p, hpS, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨h1, h2, h3, h4⟩ := mem_boardGrid.mp (S.2.1 hpS)
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
        Finset.mem_range.mpr (by omega)⟩⟩
  invFun μ :=
    ⟨μ.1.cells.image fun q ↦ (q.2 + 1, q.1 + 1),
     fun p hp ↦ by
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp (μ.2 hq); rw [Finset.mem_range] at h1 h2
      exact mem_boardGrid.mpr ⟨by omega, by omega, by omega, by omega⟩,
     fun p hp u hu ↦ by
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨hu1, hup1, hu2, hup2⟩ := mem_rectTo.mp hu
      refine Finset.mem_image.mpr ⟨(u.2 - 1, u.1 - 1), ?_, by apply Prod.ext <;> omega⟩
      exact (μ.1.mem_cells _).mpr (μ.1.up_left_mem (by dsimp at hup2 ⊢; omega)
        (by dsimp at hup1 ⊢; omega) ((μ.1.mem_cells q).mp hq))⟩
  left_inv S := Subtype.ext <| by
    ext ⟨c, r⟩; simp only [Finset.mem_image]
    refine ⟨fun ⟨_, ⟨⟨c', r'⟩, hS, rfl⟩, heq⟩ ↦ ?_, fun hS ↦ ?_⟩
    · obtain ⟨h1, _, h3, _⟩ := mem_boardGrid.mp (S.2.1 hS)
      convert hS using 1; rw [← heq]; apply Prod.ext <;> dsimp <;> omega
    · obtain ⟨h1, _, h3, _⟩ := mem_boardGrid.mp (S.2.1 hS)
      exact ⟨(r - 1, c - 1), ⟨(c, r), hS, rfl⟩, by apply Prod.ext <;> dsimp <;> omega⟩
  right_inv μ := Subtype.ext <| YoungDiagram.ext <| by
    ext ⟨i, j⟩; simp only [Finset.mem_image]
    exact ⟨fun ⟨_, ⟨⟨i', j'⟩, hμ, rfl⟩, heq⟩ ↦ by convert hμ using 1; rw [← heq]; simp,
      fun hμ ↦ ⟨(j + 1, i + 1), ⟨(i, j), hμ, rfl⟩, by simp⟩⟩
  map_rel_iff' {S₁ S₂} := by
    change (S₁.1.image fun p ↦ (p.2 - 1, p.1 - 1)) ⊆
        (S₂.1.image fun p ↦ (p.2 - 1, p.1 - 1)) ↔ S₁.1 ⊆ S₂.1
    refine ⟨fun h p hp ↦ ?_, Finset.image_subset_image⟩
    obtain ⟨h1, _, h3, _⟩ := mem_boardGrid.mp (S₁.2.1 hp)
    obtain ⟨q, hq, heq⟩ := Finset.mem_image.mp (h (Finset.mem_image.mpr ⟨p, hp, rfl⟩))
    obtain ⟨hq1, _, hq3, _⟩ := mem_boardGrid.mp (S₂.2.1 hq)
    convert hq using 1; apply Prod.ext <;> (have := Prod.mk.inj heq; omega)

/-- `boardStateOrderIsoYoungDiagram` commutes with `transposeBoard` and `YoungDiagram.transpose`. -/
theorem boardStateOrderIsoYoungDiagram_transpose {a b : ℕ} (S : BoardState a b) :
    (boardStateOrderIsoYoungDiagram b a (transposeBoard S)).1 =
      (boardStateOrderIsoYoungDiagram a b S).1.transpose := by
  apply YoungDiagram.ext; ext ⟨i, j⟩
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, YoungDiagram.mem_transpose,
    ← YoungDiagram.mem_cells]
  change (i, j) ∈ ((S.1.image Prod.swap).image fun p ↦ (p.2 - 1, p.1 - 1)) ↔
    (j, i) ∈ (S.1.image fun p ↦ (p.2 - 1, p.1 - 1))
  simp only [Finset.mem_image]
  exact ⟨fun ⟨⟨r, c⟩, ⟨⟨c', r'⟩, hS, hswap⟩, heq⟩ ↦
      ⟨(c', r'), hS, by cases hswap; obtain ⟨h1, h2⟩ := Prod.mk.inj heq; exact Prod.ext h2 h1⟩,
    fun ⟨⟨c, r⟩, hS, heq⟩ ↦
      ⟨(r, c), ⟨(c, r), hS, rfl⟩, by obtain ⟨h1, h2⟩ := Prod.mk.inj heq; exact Prod.ext h2 h1⟩⟩

/-- Finset of all valid `(a, b)` board states. -/
def allBoardStates (a b : ℕ) : Finset (BoardState a b) :=
  (boardGrid a b).powerset.subtype (IsBoardState a b)

@[simp] theorem mem_allBoardStates (a b : ℕ) (S : BoardState a b) : S ∈ allBoardStates a b :=
  Finset.mem_subtype.mpr (Finset.mem_powerset.mpr S.2.1)

/-- Structurally recursive enumeration of all antitone lists of length `R` bounded by `M`. -/
@[expose] def antitoneLists (M : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | R + 1 => (List.range (M + 1)).flatMap fun m ↦ (antitoneLists m R).map (m :: ·)

private lemma antitoneLists_zero_left : ∀ R : ℕ, antitoneLists 0 R = [List.replicate R 0]
  | 0 => rfl
  | R + 1 => by simp [antitoneLists, antitoneLists_zero_left R, List.replicate_succ]

private lemma antitoneLists_succ_succ (M R : ℕ) :
    antitoneLists (M + 1) (R + 1) =
      antitoneLists M (R + 1) ++ (antitoneLists (M + 1) R).map ((M + 1) :: ·) := by
  simp [antitoneLists, List.range_succ]

private lemma length_antitoneLists : ∀ M R : ℕ, (antitoneLists M R).length = (M + R).choose M
  | M, 0 => by simp [antitoneLists]
  | 0, R + 1 => by simp [antitoneLists_zero_left]
  | M + 1, R + 1 => by
    rw [antitoneLists_succ_succ, List.length_append, List.length_map,
      length_antitoneLists M (R + 1), length_antitoneLists (M + 1) R,
      show M + (R + 1) = M + R + 1 by omega, show M + 1 + R = M + R + 1 by omega,
      show M + 1 + (R + 1) = M + R + 1 + 1 by omega, Nat.choose_succ_succ' (M + R + 1) M]
  termination_by M R => M + R

private lemma mem_antitoneLists_iff :
    ∀ (M R : ℕ) (l : List ℕ),
      l ∈ antitoneLists M R ↔ l.length = R ∧ (∀ x ∈ l, x ≤ M) ∧ l.Pairwise (· ≥ ·)
  | M, 0, l => by
    simp only [antitoneLists, List.mem_singleton, List.length_eq_zero_iff]
    exact ⟨fun h ↦ by subst h; simp, fun h ↦ h.1⟩
  | 0, R + 1, l => by
    simp only [antitoneLists_zero_left, List.mem_singleton]
    refine ⟨fun h ↦ ?_, fun ⟨hlen, hbd, _⟩ ↦ List.ext_getElem (by simp [hlen]) fun i h1 _ ↦ ?_⟩
    · subst h; exact ⟨List.length_replicate, fun x hx ↦ (List.eq_of_mem_replicate hx).le,
        List.pairwise_replicate.mpr (.inr le_rfl)⟩
    · simp only [List.getElem_replicate]; exact Nat.le_zero.mp (hbd l[i] (List.getElem_mem h1))
  | M + 1, R + 1, l => by
    simp only [antitoneLists_succ_succ, List.mem_append, List.mem_map,
      mem_antitoneLists_iff M (R + 1), mem_antitoneLists_iff (M + 1) R]
    refine ⟨?_, fun ⟨hlen, hbd, hsort⟩ ↦ ?_⟩
    · rintro (⟨hlen, hbd, hsort⟩ | ⟨tl, ⟨hlen, hbd, hsort⟩, rfl⟩)
      · exact ⟨hlen, fun x hx ↦ (hbd x hx).trans (Nat.le_succ M), hsort⟩
      · exact ⟨by simp [hlen], fun x hx ↦ (List.mem_cons.mp hx).elim (·.le) (hbd x),
          List.pairwise_cons.mpr ⟨fun b hb ↦ hbd b hb, hsort⟩⟩
    · cases l with
      | nil => simp at hlen
      | cons hd tl =>
        rw [List.pairwise_cons] at hsort
        rcases lt_or_eq_of_le (hbd hd List.mem_cons_self) with hlt | rfl
        · refine .inl ⟨hlen, fun x hx ↦ (List.mem_cons.mp hx).elim (fun _ ↦ by omega) fun htl ↦
            (hsort.1 x htl).trans (by omega), List.pairwise_cons.mpr hsort⟩
        · exact .inr ⟨tl, ⟨by simpa using hlen, fun x hx ↦ hbd x (List.mem_cons_of_mem _ hx),
            hsort.2⟩, rfl⟩
  termination_by M R _ => M + R

private lemma nodup_antitoneLists : ∀ M R : ℕ, (antitoneLists M R).Nodup
  | M, 0 => by simp [antitoneLists]
  | 0, R + 1 => by simp [antitoneLists_zero_left]
  | M + 1, R + 1 => by
    rw [antitoneLists_succ_succ, List.nodup_append]
    refine ⟨nodup_antitoneLists M (R + 1),
      (nodup_antitoneLists (M + 1) R).map fun _ _ h ↦ List.cons.inj h |>.2,
      fun l hl₁ _ hl₂ heq ↦ ?_⟩
    subst heq; obtain ⟨_, hbd, _⟩ := (mem_antitoneLists_iff M (R + 1) l).mp hl₁
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hl₂
    have := hbd (M + 1) List.mem_cons_self; omega
  termination_by M R => M + R

/-- Row-length list of a board state on `R` rows (`b = R + 1`). -/
def boardToRowList {a R : ℕ} (S : BoardState a (R + 1)) : List ℕ :=
  List.ofFn (fun i : Fin R ↦ rowElimCount S.1 (i.val + 1))

private lemma boardToRowList_ofRowLengths {a R : ℕ} {w : Fin R → ℕ}
    (hw : IsBoundedRowLengths a R w) :
    boardToRowList (ofRowLengths a R w hw) = List.ofFn w := by
  obtain ⟨w', _, hw'_eq, heq⟩ := eq_ofRowLengths a R (ofRowLengths a R w hw)
  have hww := ofRowLengths_eq_iff.mp heq
  exact congrArg List.ofFn (funext fun i ↦ by rw [← hw'_eq i, hww])

private lemma boardToRowList_mem_antitoneLists {a R : ℕ} (S : BoardState a (R + 1)) :
    boardToRowList S ∈ antitoneLists (a - 1) R := by
  obtain ⟨w, hw, _, rfl⟩ := eq_ofRowLengths a R S
  rw [boardToRowList_ofRowLengths hw, mem_antitoneLists_iff, List.length_ofFn]
  exact ⟨rfl, fun x hx ↦ by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx; exact hw.1 i,
    List.pairwise_iff_getElem.mpr fun i j _ _ hij ↦ by
      simp only [List.getElem_ofFn]; exact hw.2 (Fin.le_def.mpr hij.le)⟩

private lemma boardToRowList_injective {a R : ℕ} :
    Function.Injective (boardToRowList (a := a) (R := R)) := fun S₁ S₂ heq ↦ by
  obtain ⟨w₁, hw₁, _, rfl⟩ := eq_ofRowLengths a R S₁
  obtain ⟨w₂, hw₂, _, rfl⟩ := eq_ofRowLengths a R S₂
  rw [boardToRowList_ofRowLengths hw₁, boardToRowList_ofRowLengths hw₂] at heq
  exact ofRowLengths_eq_iff.mpr (funext fun i ↦ by simpa using congrArg (·[i.val]?) heq)

private lemma exists_boardState_of_mem_antitoneLists {a R : ℕ} {l : List ℕ}
    (hl : l ∈ antitoneLists (a - 1) R) : ∃ S : BoardState a (R + 1), boardToRowList S = l := by
  obtain ⟨hlen, hbd, hsort⟩ := (mem_antitoneLists_iff (a - 1) R l).mp hl
  let w : Fin R → ℕ := fun i ↦ l[i.val]'(by omega)
  have hw : IsBoundedRowLengths a R w :=
    ⟨fun i ↦ hbd _ (List.getElem_mem _), fun i j hij ↦ by
      rcases eq_or_lt_of_le (Fin.le_def.mp hij) with heq | hlt
      · dsimp [w]; simp [heq]
      · exact (List.pairwise_iff_getElem.mp hsort) i.val j.val _ _ hlt⟩
  exact ⟨ofRowLengths a R w hw, (boardToRowList_ofRowLengths hw).trans
    (List.ext_getElem (by simp [hlen]) fun i _ _ ↦ by simp [w])⟩

/-- The number of `(a, b)` board states equals `((a - 1) + (b - 1)).choose (a - 1)`. -/
theorem card_allBoardStates (a b : ℕ) :
    (allBoardStates a b).card = ((a - 1) + (b - 1)).choose (a - 1) := by
  cases b with
  | zero =>
    have heq : allBoardStates a 0 = {emptyBoard a 0} := by
      ext S; simp only [mem_allBoardStates, Finset.mem_singleton, true_iff]
      apply Subtype.ext; ext p; simp only [coe_emptyBoard, Finset.notMem_empty, iff_false]
      intro hp; have := (mem_boardGrid.mp (S.2.1 hp)).2.2; omega
    rw [heq, Finset.card_singleton]; simp
  | succ R =>
    rw [Finset.card_bij (fun S _ ↦ boardToRowList S)
      (fun S _ ↦ List.mem_toFinset.mpr (boardToRowList_mem_antitoneLists S))
      (fun _ _ _ _ h ↦ boardToRowList_injective h)
      (fun l hl ↦ by
        obtain ⟨S, rfl⟩ := exists_boardState_of_mem_antitoneLists (List.mem_toFinset.mp hl)
        exact ⟨S, mem_allBoardStates _ _ S, rfl⟩),
      List.toFinset_card_of_nodup (nodup_antitoneLists (a - 1) R), length_antitoneLists]
    simp

/-- Cardinality of the type `BoardState a b` equals `((a - 1) + (b - 1)).choose (a - 1)`. -/
theorem natCard_boardState (a b : ℕ) :
    Nat.card (BoardState a b) = ((a - 1) + (b - 1)).choose (a - 1) := by
  let instFin : Fintype (BoardState a b) := ⟨allBoardStates a b, mem_allBoardStates a b⟩
  rw [@Nat.card_eq_fintype_card _ instFin,
    show @Fintype.card _ instFin = (allBoardStates a b).card from rfl, card_allBoardStates]

/-! ### 2. Row-list transition relation and general `BoolTrie` DP -/

private def applyRowMove (w : List ℕ) (c : ℕ) : ℕ → List ℕ
  | 0 => match w with | [] => [] | x :: xs => max x c :: xs
  | j + 1 => match w with | [] => [] | x :: xs => max x c :: applyRowMove xs c j

private lemma length_applyRowMove (c : ℕ) :
    ∀ (w : List ℕ) (j : ℕ), (applyRowMove w c j).length = w.length
  | [], 0 | _ :: _, 0 | [], _ + 1 => rfl
  | _ :: xs, j + 1 => by simp [applyRowMove, length_applyRowMove c xs j]

private lemma getElem_applyRowMove (c : ℕ) :
    ∀ (w : List ℕ) (j i : ℕ) (hi : i < w.length),
      (applyRowMove w c j)[i]'(by rwa [length_applyRowMove]) =
        if i ≤ j then max w[i] c else w[i]
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, 0, _ | _ :: _, 0, _ + 1, _ | _ :: _, _ + 1, 0, _ => by simp [applyRowMove]
  | _ :: xs, j + 1, i + 1, hi => by
    simp only [applyRowMove, List.getElem_cons_succ,
      getElem_applyRowMove c xs j i (Nat.lt_of_succ_lt_succ hi), Nat.succ_le_succ_iff]

private def nextRowLists (M R : ℕ) (w : List ℕ) : List (List ℕ) :=
  if w = List.replicate R 0 then
    if 1 ≤ M ∧ 1 ≤ R then [1 :: List.replicate (R - 1) 0] else []
  else
    (List.range R).flatMap fun j ↦
      let wj := w[j]?.getD 0
      let cs := (if 1 ≤ wj ∧ wj < M then [wj + 1] else []) ++
        if j = 0 then [] else (List.range (min M (w[j - 1]?.getD 0) + 1)).filter (wj < ·)
      cs.map (fun c ↦ applyRowMove w c j)

private lemma mem_nextRowLists_iff {a R : ℕ} {w : Fin R → ℕ}
    (hw : IsBoundedRowLengths a R w) (u : List ℕ) :
    u ∈ nextRowLists (a - 1) R (List.ofFn w) ↔
      ∃ T : BoardState a (R + 1),
        (boardDigraph a (R + 1)).Adj (ofRowLengths a R w hw) T ∧ u = boardToRowList T := by
  by_cases hz : List.ofFn w = List.replicate R 0
  · have hwz : w = fun _ ↦ 0 := funext fun i ↦ by simpa using congrArg (·[i.val]?) hz
    subst hwz; have hemp := ofRowLengths_zero_eq_empty a R
    rw [nextRowLists, ite_eq_left hz]
    by_cases hMR : 1 ≤ a - 1 ∧ 1 ≤ R
    · rw [ite_eq_left hMR, List.mem_singleton]
      have hpgrid : (1, 1) ∈ boardGrid a (R + 1) :=
        mem_boardGrid.mpr ⟨le_rfl, hMR.1, le_rfl, hMR.2⟩
      have hm11 : IsBoardLegalMove a (R + 1) (ofRowLengths a R (fun _ ↦ 0) hw).1 (1, 1) := by
        rw [hemp, coe_emptyBoard, isBoardLegalMove_empty]; exact ⟨hpgrid, rfl⟩
      obtain ⟨hw1, heq1⟩ := elimCell_ofRowLengths (fun _ : Fin R ↦ 0) hw (1, 1) hpgrid
      have hlist1 : List.ofFn (fun i : Fin R ↦ if i.val + 1 ≤ 1 then max 0 1 else 0) =
          1 :: List.replicate (R - 1) 0 :=
        List.ext_getElem (by simp; omega) fun k _ _ ↦ by cases k <;> simp
      refine ⟨fun h ↦ ⟨elimCell _ (1, 1) hpgrid, ⟨(1, 1), hm11, rfl⟩, ?_⟩, ?_⟩
      · rw [h, heq1, boardToRowList_ofRowLengths hw1, hlist1]
      · rintro ⟨T, ⟨p, hm, rfl⟩, rfl⟩
        rw [hemp, coe_emptyBoard, isBoardLegalMove_empty] at hm
        obtain ⟨_, rfl⟩ := hm; rw [heq1, boardToRowList_ofRowLengths hw1, hlist1]
    · rw [ite_eq_right hMR]; simp only [List.not_mem_nil, false_iff]
      rintro ⟨T, ⟨p, hm, _⟩, _⟩; rw [hemp, coe_emptyBoard, isBoardLegalMove_empty] at hm
      obtain ⟨hpgrid, rfl⟩ := hm
      obtain ⟨_, hc, _, hr⟩ := mem_boardGrid.mp hpgrid; exact hMR ⟨hc, hr⟩
  · have hR : 0 < R := by by_contra h0; obtain rfl := Nat.eq_zero_of_not_pos h0; exact hz (by simp)
    have hw0 : 1 ≤ w ⟨0, hR⟩ := by
      by_contra h0; refine hz (List.ext_getElem (by simp) fun k hk _ ↦ ?_)
      simp only [List.length_ofFn] at hk; simp only [List.getElem_ofFn, List.getElem_replicate]
      have := hw.2 (show (⟨0, hR⟩ : Fin R) ≤ ⟨k, hk⟩ from Fin.le_def.mpr (Nat.zero_le k)); omega
    rw [nextRowLists, ite_eq_right hz, List.mem_flatMap]
    constructor
    · rintro ⟨j, hjR, huj⟩; rw [List.mem_range] at hjR
      obtain ⟨c, hc_mem, rfl⟩ := List.mem_map.mp huj
      have hleg : IsBoardLegalMove a (R + 1) (ofRowLengths a R w hw).1
          (c, (⟨j, hjR⟩ : Fin R).val + 1) := by
        rw [isBoardLegalMove_ofRowLengths_iff hR w hw hw0 c ⟨j, hjR⟩]
        simp only [List.getElem?_ofFn, hjR, dite_true, Option.getD_some, List.mem_append] at hc_mem
        rcases hc_mem with hleft | hright
        · split_ifs at hleft with hcond
          · obtain rfl := List.mem_singleton.mp hleft
            exact ⟨by omega, by omega, by omega, .inl ⟨rfl, hcond.1⟩⟩
          · simp at hleft
        · by_cases hj0 : j = 0
          · simp [hj0] at hright
          · have hj1 : j - 1 < R := by omega
            simp only [hj0, ↓reduceIte, hj1, dite_true, Option.getD_some,
              List.mem_filter, List.mem_range, decide_eq_true_eq] at hright
            have hc_min := Nat.lt_succ_iff.mp hright.1
            exact ⟨by omega, hc_min.trans (min_le_left _ _), hright.2,
              .inr ⟨by dsimp; omega, hc_min.trans (min_le_right _ _)⟩⟩
      obtain ⟨hw', heq'⟩ := elimCell_ofRowLengths w hw (c, j + 1) hleg.1
      refine ⟨elimCell _ (c, j + 1) hleg.1, ⟨(c, j + 1), hleg, rfl⟩, ?_⟩
      rw [heq', boardToRowList_ofRowLengths hw']
      refine List.ext_getElem (by simp [length_applyRowMove]) fun i _ hi2 ↦ ?_
      rw [List.length_ofFn] at hi2
      rw [getElem_applyRowMove c (List.ofFn w) j i (by simp [hi2])]; simp
    · rintro ⟨T, ⟨⟨c, r⟩, hm, rfl⟩, rfl⟩
      obtain ⟨hc1, hca, hr1, hrR⟩ := mem_boardGrid.mp hm.1
      let jf : Fin R := ⟨r - 1, by omega⟩
      have hm_jf : IsBoardLegalMove a (R + 1) (ofRowLengths a R w hw).1 (c, jf.val + 1) :=
        (show r = jf.val + 1 by dsimp [jf]; omega) ▸ hm
      obtain ⟨_, _, hwjc, hadj⟩ := (isBoardLegalMove_ofRowLengths_iff hR w hw hw0 c jf).mp hm_jf
      obtain ⟨hw', heq'⟩ := elimCell_ofRowLengths w hw (c, r) hm.1
      refine ⟨jf.val, List.mem_range.mpr jf.isLt, List.mem_map.mpr ⟨c, ?_, ?_⟩⟩
      · simp only [List.getElem?_ofFn, jf.isLt, dite_true, Option.getD_some, Fin.eta,
          List.mem_append]
        rcases hadj with ⟨hc_eq, hw1⟩ | ⟨hj1, hcle⟩
        · refine .inl ?_; rw [hc_eq, ite_eq_left ⟨hw1, by omega⟩]; exact List.mem_singleton_self _
        · refine .inr ?_; rw [ite_eq_right (by omega)]
          simp only [show jf.val - 1 < R by omega, dite_true, Option.getD_some, List.mem_filter,
            List.mem_range, decide_eq_true_eq]
          exact ⟨Nat.lt_succ_of_le (le_min hca hcle), hwjc⟩
      · rw [heq', boardToRowList_ofRowLengths hw']
        refine List.ext_getElem (by simp [length_applyRowMove]) fun i _ hi2 ↦ ?_
        rw [List.length_ofFn] at hi2
        rw [getElem_applyRowMove c (List.ofFn w) jf.val i (by simp [hi2])]
        simp only [jf, List.getElem_ofFn]; split_ifs <;> omega

private inductive BoolTrie
  | leaf (val : Bool)
  | branch (children : List BoolTrie)

private def mkFalseTrie (M : ℕ) : ℕ → BoolTrie
  | 0 => .leaf false
  | R + 1 => .branch (List.replicate (M + 1) (mkFalseTrie M R))

private def trieGet : List ℕ → BoolTrie → Bool
  | [], .leaf b => b
  | x :: xs, .branch cs => match cs[x]? with | some sub => trieGet xs sub | none => false
  | _, _ => false

private def trieSet : List ℕ → Bool → BoolTrie → BoolTrie
  | [], b, _ => .leaf b
  | x :: xs, b, .branch cs => match cs[x]? with
    | some sub => .branch (cs.set x (trieSet xs b sub))
    | none => .branch cs
  | _, _, t => t

private def IsSizedTrie (M : ℕ) : ℕ → BoolTrie → Prop
  | 0, .leaf _ => True
  | R + 1, .branch cs => cs.length = M + 1 ∧ ∀ sub ∈ cs, IsSizedTrie M R sub
  | _, _ => False

private lemma isSizedTrie_mkFalseTrie (M : ℕ) : ∀ R : ℕ, IsSizedTrie M R (mkFalseTrie M R)
  | 0 => trivial
  | R + 1 =>
    ⟨List.length_replicate, fun _ h ↦ List.eq_of_mem_replicate h ▸ isSizedTrie_mkFalseTrie M R⟩

private lemma isSizedTrie_trieSet (M : ℕ) :
    ∀ {R : ℕ} {w : List ℕ} (b : Bool) {t : BoolTrie},
      IsSizedTrie M R t → w.length = R → (∀ x ∈ w, x ≤ M) → IsSizedTrie M R (trieSet w b t)
  | 0, [], _, .leaf _, _, _, _ => trivial
  | R + 1, x :: xs, b, .branch cs, ⟨hclen, hcs⟩, hlen, hbd => by
    have hx : x < cs.length := hclen ▸ Nat.lt_succ_of_le (hbd x List.mem_cons_self)
    have hbd' : ∀ z ∈ xs, z ≤ M := fun z hz ↦ hbd z (List.mem_cons_of_mem _ hz)
    simp only [trieSet, List.getElem?_eq_getElem hx]
    refine ⟨by simp [hclen], fun sub hsub ↦ ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hsub
    by_cases hix : x = i
    · subst hix; rw [List.getElem_set_self (by simp [hx])]
      exact isSizedTrie_trieSet M b (hcs _ (List.getElem_mem hx)) (Nat.succ.inj hlen) hbd'
    · rw [List.getElem_set_of_ne hix _ hi]; exact hcs _ (List.getElem_mem _)

private lemma trieGet_trieSet (M : ℕ) :
    ∀ {R : ℕ} {w u : List ℕ} (b : Bool) {t : BoolTrie},
      IsSizedTrie M R t → w.length = R → u.length = R → (∀ x ∈ w, x ≤ M) →
      trieGet u (trieSet w b t) = if u = w then b else trieGet u t
  | 0, [], [], b, .leaf _, _, _, _, _ => by simp [trieSet, trieGet]
  | R + 1, x :: xs, y :: ys, b, .branch cs, ⟨hclen, hcs⟩, hlenw, hlenu, hbd => by
    have hx : x < cs.length := hclen ▸ Nat.lt_succ_of_le (hbd x List.mem_cons_self)
    have hbd' : ∀ z ∈ xs, z ≤ M := fun z hz ↦ hbd z (List.mem_cons_of_mem _ hz)
    simp only [trieSet, trieGet, List.getElem?_eq_getElem hx, List.cons.injEq]
    by_cases hxy : y = x
    · subst hxy
      rw [List.getElem?_eq_getElem (by simp [hx]), List.getElem_set_self (by simp [hx]),
        List.getElem?_eq_getElem hx]; dsimp only
      rw [trieGet_trieSet M b (hcs _ (List.getElem_mem hx))
        (Nat.succ.inj hlenw) (Nat.succ.inj hlenu) hbd']; simp
    · by_cases hy : y < cs.length
      · rw [List.getElem?_eq_getElem (by simp [hy]),
          List.getElem_set_of_ne (Ne.symm hxy) _ (by simp [hy]), List.getElem?_eq_getElem hy]
        simp [hxy]
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]; simp [hxy]

private lemma pairwise_antitoneLists :
    ∀ (M R : ℕ), (antitoneLists M R).Pairwise
      (fun w u ↦ ¬ ∀ i (hu : i < u.length) (hw : i < w.length), u[i] ≤ w[i])
  | M, 0 => by simp [antitoneLists]
  | 0, R + 1 => by simp [antitoneLists_zero_left]
  | M + 1, R + 1 => by
    rw [antitoneLists_succ_succ, List.pairwise_append]
    refine ⟨pairwise_antitoneLists M (R + 1), List.pairwise_map.mpr ?_, fun w hw u hu hdom ↦ ?_⟩
    · exact (pairwise_antitoneLists (M + 1) R).imp fun h hdom ↦ h fun i hi1 hi2 ↦
        hdom (i + 1) (Nat.succ_lt_succ hi1) (Nat.succ_lt_succ hi2)
    · obtain ⟨_, hbdw, _⟩ := (mem_antitoneLists_iff M (R + 1) w).mp hw
      obtain ⟨tlu, _, rfl⟩ := List.mem_map.mp hu
      cases w with
      | nil =>
        obtain ⟨hlen, _, _⟩ := (mem_antitoneLists_iff M (R + 1) []).mp hw; simp at hlen
      | cons w0 _ =>
        have h0 := hdom 0 (by simp) (by simp); have := hbdw w0 List.mem_cons_self
        dsimp at h0; omega
  termination_by M R => M + R

private def dpStep (M R : ℕ) (w : List ℕ) (acc : BoolTrie) : BoolTrie :=
  trieSet w ((nextRowLists M R w).all (fun u ↦ !trieGet u acc)) acc

private def dpPTrie (M R : ℕ) : BoolTrie :=
  (antitoneLists M R).foldr (dpStep M R) (mkFalseTrie M R)

/-- Predicate deciding whether `S : BoardState a b` is a `P`-position of `boardDigraph a b`. -/
def isBoardPPosBool (a b : ℕ) (S : BoardState a b) : Bool :=
  match b with
  | 0 => true
  | R + 1 => trieGet (boardToRowList S) (dpPTrie (a - 1) R)

/-- Exact count of class-`P` board states on `(a, b)`. -/
def pPositionBoardCount (a b : ℕ) : ℕ :=
  match b with
  | 0 => 1
  | R + 1 => ((antitoneLists (a - 1) R).filter fun w ↦ trieGet w (dpPTrie (a - 1) R)).length

private lemma adj_rowList_dom_and_ne {a R : ℕ} {v : Fin R → ℕ} (hv : IsBoundedRowLengths a R v)
    {T : BoardState a (R + 1)} (hadj : (boardDigraph a (R + 1)).Adj (ofRowLengths a R v hv) T) :
    List.ofFn v ≠ boardToRowList T ∧
      ∀ i (hw_i : i < (List.ofFn v).length) (hu_i : i < (boardToRowList T).length),
        (List.ofFn v)[i] ≤ (boardToRowList T)[i] := by
  obtain ⟨vT, hvT, _, rfl⟩ := eq_ofRowLengths a R T
  have hu_fn := boardToRowList_ofRowLengths hvT
  refine ⟨fun heq ↦ ?_, fun i hi1 _ ↦ ?_⟩
  · have hv_eq : v = vT := funext fun k ↦ by simpa using congrArg (·[k.val]?) (heq.trans hu_fn)
    subst hv_eq; obtain ⟨p, hm, hp_eq⟩ := hadj; obtain ⟨hp1, _, hp2, _⟩ := mem_boardGrid.mp hm.1
    exact not_mem_of_isBoardLegalMove hm
      (hp_eq ▸ Finset.mem_union_right _ (mem_rectTo.mpr ⟨hp1, le_rfl, hp2, le_rfl⟩))
  · rw [List.length_ofFn] at hi1
    have hsub : (ofRowLengths a R v hv).1 ⊆ (ofRowLengths a R vT hvT).1 := by
      obtain ⟨_, _, h_eq⟩ := hadj; rw [h_eq]; exact Finset.subset_union_left
    by_cases h0 : v ⟨i, hi1⟩ = 0
    · simp [h0]
    · have hm_i : (v ⟨i, hi1⟩, i + 1) ∈ (ofRowLengths a R vT hvT).1 :=
        hsub (mem_rowLengthsFinset.mpr ⟨⟨i, hi1⟩, rfl, by omega, le_rfl⟩)
      obtain ⟨j, hj, _, hle⟩ := mem_rowLengthsFinset.mp hm_i
      obtain rfl : j = ⟨i, hi1⟩ := Fin.ext (by simpa using hj.symm); simpa [hu_fn] using hle

private lemma dpPTrie_invariant (a R : ℕ) :
    ∀ (sfx : List (List ℕ)), sfx <:+ antitoneLists (a - 1) R →
      let trie := sfx.foldr (dpStep (a - 1) R) (mkFalseTrie (a - 1) R)
      IsSizedTrie (a - 1) R trie ∧
      (∀ w ∈ sfx, ∀ (v : Fin R → ℕ) (hv : IsBoundedRowLengths a R v), w = List.ofFn v →
        (trieGet w trie = true ↔ (boardDigraph a (R + 1)).IsPPosition
          (boardDigraph_wellFounded_flip a (R + 1)) (ofRowLengths a R v hv)))
  | [], _ => ⟨isSizedTrie_mkFalseTrie (a - 1) R, fun _ h ↦ absurd h List.not_mem_nil⟩
  | w₀ :: sfx', ⟨pre, hsplit⟩ => by
    set M := a - 1
    obtain ⟨hvt', hsnd'⟩ := dpPTrie_invariant a R sfx' ⟨pre ++ [w₀], by simpa using hsplit⟩
    obtain ⟨hlen₀, hbd₀, _⟩ := (mem_antitoneLists_iff M R w₀).mp
      (hsplit ▸ List.mem_append_right pre List.mem_cons_self)
    have hpw := pairwise_antitoneLists M R
    rw [← hsplit, List.pairwise_append, List.pairwise_cons] at hpw
    have hnd := nodup_antitoneLists M R
    rw [← hsplit, List.nodup_append, List.nodup_cons] at hnd
    set trie' := sfx'.foldr (dpStep M R) (mkFalseTrie M R)
    set b₀ := (nextRowLists M R w₀).all (fun u ↦ !trieGet u trie')
    refine ⟨isSizedTrie_trieSet M b₀ hvt' hlen₀ hbd₀, fun w hw v hv hwv ↦ ?_⟩
    change trieGet w (trieSet w₀ b₀ trie') = true ↔ _
    rw [trieGet_trieSet M b₀ hvt' hlen₀ (by rw [hwv]; simp) hbd₀]
    rcases List.mem_cons.mp hw with rfl | hw_sfx
    · rw [ite_eq_left rfl]; dsimp only [b₀]
      rw [List.all_eq_true, Digraph.isPPosition_iff_forall_isNPosition]
      have hmem_sfx : ∀ {T : BoardState a (R + 1)},
          (boardDigraph a (R + 1)).Adj (ofRowLengths a R v hv) T → boardToRowList T ∈ sfx' := by
        intro T hadj; obtain ⟨hne, hdom⟩ := adj_rowList_dom_and_ne hv hadj
        have hu_all := boardToRowList_mem_antitoneLists T; rw [← hsplit] at hu_all
        rcases List.mem_append.mp hu_all with hu_pre | hu_cons
        · exact absurd (fun i h1 h2 ↦ hwv ▸ hdom i (hwv ▸ h1) h2)
            (hpw.2.2 _ hu_pre w List.mem_cons_self)
        · exact (List.mem_cons.mp hu_cons).resolve_left (hwv ▸ hne).symm
      refine ⟨fun hall T hadj ↦ ?_, fun hallN u hu_next ↦ ?_⟩
      · obtain ⟨vT, hvT, _, hT⟩ := eq_ofRowLengths a R T
        have hfalse : trieGet (boardToRowList T) trie' = false := by
          simpa using hall _ (hwv ▸ (mem_nextRowLists_iff hv _).mpr ⟨T, hadj, rfl⟩)
        rw [hT, Digraph.isNPosition_iff_not_isPPosition,
          ← hsnd' _ (hmem_sfx hadj) vT hvT (hT ▸ boardToRowList_ofRowLengths hvT), hfalse]
        decide
      · obtain ⟨T, hadj, rfl⟩ := (mem_nextRowLists_iff hv u).mp (hwv ▸ hu_next)
        obtain ⟨vT, hvT, _, hT⟩ := eq_ofRowLengths a R T
        have hNP := hallN T hadj
        rw [hT, Digraph.isNPosition_iff_not_isPPosition,
          ← hsnd' _ (hmem_sfx hadj) vT hvT (hT ▸ boardToRowList_ofRowLengths hvT)] at hNP
        simp [Bool.eq_false_iff.mpr hNP]
    · rw [ite_eq_right (fun h : w = w₀ ↦ hnd.2.1.1 (h ▸ hw_sfx))]
      exact hsnd' w hw_sfx v hv hwv

/-- `isBoardPPosBool a b S` decides whether `S` is a `P`-position of `boardDigraph a b`. -/
theorem isBoardPPosBool_eq_true_iff (a b : ℕ) (S : BoardState a b) :
    isBoardPPosBool a b S = true ↔
      (boardDigraph a b).IsPPosition (boardDigraph_wellFounded_flip a b) S := by
  cases b with
  | zero =>
    simp only [isBoardPPosBool, true_iff]
    exact Digraph.isPPosition_of_isSink fun _ ⟨_, hm, _⟩ ↦ by
      have := (mem_boardGrid.mp hm.1).2.2; omega
  | succ R =>
    obtain ⟨v, hv, _, rfl⟩ := eq_ofRowLengths a R S
    exact (dpPTrie_invariant a R (antitoneLists (a - 1) R) (List.suffix_refl _)).2 _
      (boardToRowList_mem_antitoneLists _) v hv (boardToRowList_ofRowLengths hv)

/-- `pPositionBoardCount a b` equals the cardinality of the class-`P` board states in
`allBoardStates a b`. -/
theorem pPositionBoardCount_eq_card_filter (a b : ℕ) [DecidablePred
    ((boardDigraph a b).IsPPosition (boardDigraph_wellFounded_flip a b))] :
    pPositionBoardCount a b =
      ((allBoardStates a b).filter
        ((boardDigraph a b).IsPPosition (boardDigraph_wellFounded_flip a b))).card := by
  have hflt : (allBoardStates a b).filter
      ((boardDigraph a b).IsPPosition (boardDigraph_wellFounded_flip a b)) =
      (allBoardStates a b).filter (fun S ↦ isBoardPPosBool a b S = true) := by
    ext S; simp [isBoardPPosBool_eq_true_iff]
  rw [hflt]
  cases b with
  | zero =>
    have heq : (allBoardStates a 0).filter (fun S ↦ isBoardPPosBool a 0 S = true) =
        {emptyBoard a 0} := by
      ext S; simp only [Finset.mem_filter, mem_allBoardStates, isBoardPPosBool, and_self,
        Finset.mem_singleton, true_iff]
      apply Subtype.ext; ext p; simp only [coe_emptyBoard, Finset.notMem_empty, iff_false]
      intro hp; have := (mem_boardGrid.mp (S.2.1 hp)).2.2; omega
    rw [heq]; rfl
  | succ R =>
    rw [pPositionBoardCount,
      ← List.toFinset_card_of_nodup ((nodup_antitoneLists (a - 1) R).filter _)]
    symm
    refine Finset.card_bij (fun S _ ↦ boardToRowList S)
      (fun S hS ↦ List.mem_toFinset.mpr (List.mem_filter.mpr
        ⟨boardToRowList_mem_antitoneLists S, (Finset.mem_filter.mp hS).2⟩))
      (fun _ _ _ _ h ↦ boardToRowList_injective h)
      (fun l hl ↦ by
        obtain ⟨hl_mem, htr⟩ := List.mem_filter.mp (List.mem_toFinset.mp hl)
        obtain ⟨S, hS_eq⟩ := exists_boardState_of_mem_antitoneLists hl_mem
        exact ⟨S, Finset.mem_filter.mpr
          ⟨mem_allBoardStates _ _ S, by simpa [isBoardPPosBool, hS_eq] using htr⟩, hS_eq⟩)

/-! ### 3. Exact closed-form formulas for `b ∈ {2, 3}` -/

/-- Closed-form class-`P` board count when `b = 2` (`2 ≤ a`): `(a + 1) / 2`. -/
theorem pPositionBoardCount_two {a : ℕ} (ha : 2 ≤ a) :
    pPositionBoardCount a 2 = (a + 1) / 2 := by
  classical
  rw [pPositionBoardCount_eq_card_filter]
  let mkB2 (k : ℕ) (hk : k ≤ a - 1) : BoardState a 2 :=
    ofRowLengths a 1 (fun _ ↦ k) ⟨fun _ ↦ hk, fun _ _ _ ↦ le_rfl⟩
  have hb2_iff : ∀ d ≤ a - 1,
      (boardDigraph a 2).IsPPosition (boardDigraph_wellFounded_flip a 2)
        (mkB2 (a - 1 - d) (by omega)) ↔ Even d := fun d ↦ by
    induction d with
    | zero =>
      refine fun _ ↦ ⟨fun _ ↦ Even.zero,
        fun _ ↦ Digraph.isPPosition_of_isSink fun _ ⟨_, hm, _⟩ ↦ ?_⟩
      obtain ⟨hc1, _, _, _⟩ := mem_boardGrid.mp hm.1
      exact not_mem_of_isBoardLegalMove hm
        (mem_rowLengthsFinset.mpr ⟨0, by omega, hc1, by dsimp; omega⟩)
    | succ d ih =>
      intro hd; rw [Digraph.isPPosition_iff_forall_isNPosition]
      let k := a - 1 - (d + 1)
      have hk_le : k ≤ a - 1 := by omega
      have hpgrid : (k + 1, 1) ∈ boardGrid a 2 :=
        mem_boardGrid.mpr ⟨by omega, by omega, le_rfl, le_rfl⟩
      have hemp_k : k = 0 → (mkB2 k hk_le).1 = ∅ := fun hk0 ↦ by
        change (ofRowLengths a 1 (fun _ ↦ k) _).1 = ∅
        have : (fun _ : Fin 1 ↦ k) = fun _ ↦ 0 := funext fun _ ↦ hk0
        simp only [this]; exact congrArg Subtype.val (ofRowLengths_zero_eq_empty a 1)
      have hm_step : IsBoardLegalMove a 2 (mkB2 k hk_le).1 (k + 1, 1) := by
        by_cases hk0 : k = 0
        · rw [hemp_k hk0, isBoardLegalMove_empty]; exact ⟨hpgrid, by simp [hk0]⟩
        · exact (isBoardLegalMove_ofRowLengths_iff Nat.one_pos (fun _ ↦ k) _ (by omega)
            (k + 1) 0).mpr ⟨by omega, by omega, by omega, .inl ⟨rfl, by omega⟩⟩
      obtain ⟨_, heq'⟩ := elimCell_ofRowLengths (fun _ : Fin 1 ↦ k)
        ⟨fun _ ↦ hk_le, fun _ _ _ ↦ le_rfl⟩ (k + 1, 1) hpgrid
      have hnext : elimCell (mkB2 k hk_le) (k + 1, 1) hpgrid = mkB2 (a - 1 - d) (by omega) :=
        heq'.trans (ofRowLengths_eq_iff.mpr (funext fun idx ↦ by fin_cases idx; dsimp [k]; omega))
      refine ⟨fun hP ↦ ?_, fun hev1 T ⟨⟨c, r⟩, hm, hT_eq⟩ ↦ ?_⟩
      · have hN := hP _ ⟨(k + 1, 1), hm_step, hnext.symm⟩
        rw [Digraph.isNPosition_iff_not_isPPosition, ih (by omega)] at hN
        exact Nat.even_add_one.mpr hN
      · subst hT_eq; obtain ⟨_, _, hr1, hr2⟩ := mem_boardGrid.mp hm.1
        obtain rfl : r = 1 := by omega
        have hc_eq : c = k + 1 := by
          by_cases hk0 : k = 0
          · rw [hemp_k hk0, isBoardLegalMove_empty] at hm; have := (Prod.mk.inj hm.2).1; omega
          · obtain ⟨_, _, _, hadj⟩ := (isBoardLegalMove_ofRowLengths_iff Nat.one_pos
              (fun _ ↦ k) _ (by omega) c 0).mp hm
            exact hadj.elim And.left fun ⟨hj, _⟩ ↦ by dsimp at hj; omega
        subst hc_eq; rw [hnext, Digraph.isNPosition_iff_not_isPPosition, ih (by omega)]
        exact Nat.even_add_one.mp hev1
  rw [← Finset.card_range ((a + 1) / 2)]; symm
  refine Finset.card_bij (fun m hm ↦ mkB2 (a - 1 - 2 * m) (by omega))
    (fun m hm ↦ ?_) (fun m₁ hm₁ m₂ hm₂ heq ↦ ?_) (fun S hS ↦ ?_)
  · rw [Finset.mem_range] at hm
    exact Finset.mem_filter.mpr
      ⟨mem_allBoardStates _ _ _, (hb2_iff (2 * m) (by omega)).mpr ⟨m, by omega⟩⟩
  · rw [Finset.mem_range] at hm₁ hm₂
    have h0 : a - 1 - 2 * m₁ = a - 1 - 2 * m₂ :=
      congrArg (fun f : Fin 1 → ℕ ↦ f 0) (ofRowLengths_eq_iff.mp heq)
    omega
  · obtain ⟨_, hP⟩ := Finset.mem_filter.mp hS
    obtain ⟨w, hw, _, hS_eq⟩ := eq_ofRowLengths a 1 S
    have hw0 := hw.1 0
    have hSb : S = mkB2 (a - 1 - (a - 1 - w 0)) (by omega) :=
      hS_eq.trans (ofRowLengths_eq_iff.mpr (funext fun i ↦ by
        fin_cases i; change w 0 = a - 1 - (a - 1 - w 0); omega))
    rw [hSb, hb2_iff (a - 1 - w 0) (by omega)] at hP
    obtain ⟨m, hm_eq⟩ := hP
    refine ⟨m, Finset.mem_range.mpr (by omega), ?_⟩
    rw [hSb]; exact ofRowLengths_eq_iff.mpr (funext fun _ ↦ by omega)

/-- Closed-form class-`P` board count when `b = 3` (`3 ≤ a`): `a - 1`. -/
theorem pPositionBoardCount_three {a : ℕ} (ha : 3 ≤ a) :
    pPositionBoardCount a 3 = a - 1 := by
  classical
  rw [pPositionBoardCount_eq_card_filter]
  have hb3_iff : ∀ (r1 r2 : ℕ) (h1 : r1 ≤ a - 1) (h2 : r2 ≤ r1),
      (boardDigraph a 3).IsPPosition (boardDigraph_wellFounded_flip a 3)
        (b3Board a r1 r2 h1 h2) ↔
      (r1 = a - 1 ∧ r2 = a - 1) ∨ (1 ≤ r1 ∧ r1 ≤ a - 2 ∧ r2 = r1 - 1) := by
    intro r1 r2 h1 h2
    have hmk_move : ∀ (c : ℕ) (j : Fin 2) (_ : 1 ≤ r1) (_ : 1 ≤ c) (hca : c ≤ a - 1)
        (_ : ![r1, r2] j < c)
        (_ : (c = ![r1, r2] j + 1 ∧ 1 ≤ ![r1, r2] j) ∨
          ∃ hj : 1 ≤ j.val, c ≤ ![r1, r2] ⟨j.val - 1, by omega⟩),
        ∃ T : BoardState a 3,
          (boardDigraph a 3).Adj (b3Board a r1 r2 h1 h2) T ∧
          T = ofRowLengths a 2
            (fun idx ↦
              if idx.val + 1 ≤ j.val + 1 then max (![r1, r2] idx) c else ![r1, r2] idx)
            ⟨fun idx ↦ by fin_cases idx <;> fin_cases j <;> dsimp <;> omega,
             fun i₁ i₂ hij ↦ by
               fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j <;> simp at hij ⊢ <;> omega⟩ := by
      intro c j hr1p hc1 hca hwjc hadj
      have hm := (isBoardLegalMove_ofRowLengths_iff (show 0 < 2 by omega) ![r1, r2]
        (valid_b3 h1 h2) (by dsimp; omega) c j).mpr ⟨hc1, hca, hwjc, hadj⟩
      obtain ⟨hw', heq⟩ := elimCell_ofRowLengths ![r1, r2] (valid_b3 h1 h2) (c, j.val + 1) hm.1
      exact ⟨_, ⟨(c, j.val + 1), hm, rfl⟩, heq.trans (ofRowLengths_eq_iff.mpr rfl)⟩
    constructor
    · intro hP; by_contra hnot
      have hN : (boardDigraph a 3).IsNPosition (boardDigraph_wellFounded_flip a 3)
          (b3Board a r1 r2 h1 h2) := by
        by_cases hr10 : r1 = 0
        · have hemp : b3Board a r1 r2 h1 h2 = emptyBoard a 3 := by
            rw [← ofRowLengths_zero_eq_empty a 2]
            exact ofRowLengths_eq_iff.mpr (funext fun idx ↦ by fin_cases idx <;> dsimp <;> omega)
          rw [hemp, ← playerOneWinsMisere_iff_board_isNPosition (by omega) (by omega)]
          exact playerOneWinsMisere_three ha
        · by_cases hr1_top : r1 = a - 1
          · obtain ⟨T, hadj, hT⟩ := hmk_move (a - 1) 1 (by omega) (by omega) le_rfl
              (by dsimp; omega) (.inr ⟨le_rfl, by dsimp; omega⟩)
            exact ⟨T, hadj, ((hT.trans (ofRowLengths_eq_iff.mpr (funext fun idx ↦ by
              fin_cases idx <;> dsimp <;> omega))).trans (ofRowLengths_const_eq_fullBoard a 2)).symm
              ▸ isPPosition_fullBoard a 3⟩
          · by_cases heq_r : r2 = r1
            · by_cases hr1_sub : r1 = a - 2
              · obtain ⟨T, hadj, hT⟩ := hmk_move (a - 1) 1 (by omega) (by omega) le_rfl
                  (by dsimp; omega) (.inl ⟨by dsimp; omega, by dsimp; omega⟩)
                exact ⟨T, hadj, ((hT.trans (ofRowLengths_eq_iff.mpr (funext fun idx ↦ by
                  fin_cases idx <;> dsimp <;> omega))).trans
                  (ofRowLengths_const_eq_fullBoard a 2)).symm ▸ isPPosition_fullBoard a 3⟩
              · obtain ⟨T, hadj, hT⟩ := hmk_move (r1 + 1) 0 (by omega) (by omega) (by omega)
                  (by dsimp; omega) (.inl ⟨rfl, by dsimp; omega⟩)
                have hdiag : T = b3Board a (a - 2 - (a - 3 - r1)) (a - 2 - (a - 3 - r1) - 1)
                    (by omega) (by omega) := hT.trans (ofRowLengths_eq_iff.mpr
                  (funext fun idx ↦ by fin_cases idx <;> dsimp <;> omega))
                exact ⟨T, hadj, hdiag.symm ▸ isPPosition_b3_diag ha (a - 3 - r1) (by omega)⟩
            · obtain ⟨T, hadj, hT⟩ := hmk_move (r1 - 1) 1 (by omega) (by omega) (by omega)
                (by dsimp; omega) (.inr ⟨le_rfl, by dsimp; omega⟩)
              have hdiag : T = b3Board a (a - 2 - (a - 2 - r1)) (a - 2 - (a - 2 - r1) - 1)
                  (by omega) (by omega) := hT.trans (ofRowLengths_eq_iff.mpr
                (funext fun idx ↦ by fin_cases idx <;> dsimp <;> omega))
              exact ⟨T, hadj, hdiag.symm ▸ isPPosition_b3_diag ha (a - 2 - r1) (by omega)⟩
      exact (Digraph.isNPosition_iff_not_isPPosition.mp hN) hP
    · rintro (⟨rfl, rfl⟩ | ⟨hr1_ge, hr1_le, rfl⟩)
      · have hfull : b3Board a (a - 1) (a - 1) h1 h2 = fullBoard a 3 :=
          (ofRowLengths_eq_iff.mpr (funext fun idx ↦ by fin_cases idx <;> rfl)).trans
            (ofRowLengths_const_eq_fullBoard a 2)
        exact hfull.symm ▸ isPPosition_fullBoard a 3
      · have heq : b3Board a r1 (r1 - 1) h1 h2 =
            b3Board a (a - 2 - (a - 2 - r1)) (a - 2 - (a - 2 - r1) - 1) (by omega) (by omega) :=
          ofRowLengths_eq_iff.mpr (funext fun idx ↦ by fin_cases idx <;> dsimp <;> omega)
        exact heq.symm ▸ isPPosition_b3_diag ha (a - 2 - r1) (by omega)
  rw [← Finset.card_range (a - 1)]; symm
  refine Finset.card_bij
    (fun k hk ↦ b3Board a (k + 1) (if k + 1 = a - 1 then a - 1 else k)
      (by rw [Finset.mem_range] at hk; omega) (by split_ifs <;> omega))
    (fun k hk ↦ ?_) (fun k₁ _ k₂ _ heq ↦ ?_) (fun S hS ↦ ?_)
  · rw [Finset.mem_range] at hk
    refine Finset.mem_filter.mpr ⟨mem_allBoardStates _ _ _, (hb3_iff _ _ _ _).mpr ?_⟩
    split_ifs with htop
    · exact .inl ⟨htop, rfl⟩
    · exact .inr ⟨by omega, by omega, rfl⟩
  · have h0 := congrArg (fun f : Fin 2 → ℕ ↦ f 0) (ofRowLengths_eq_iff.mp heq)
    dsimp at h0; omega
  · obtain ⟨_, hP⟩ := Finset.mem_filter.mp hS
    obtain ⟨w, hw, _, hS_eq⟩ := eq_ofRowLengths a 2 S
    have hb3_eq : S = b3Board a (w 0) (w 1) (hw.1 0) (hw.2 (by decide)) :=
      hS_eq.trans (ofRowLengths_eq_iff.mpr (funext fun idx ↦ by fin_cases idx <;> rfl))
    rw [hb3_eq, hb3_iff] at hP
    refine ⟨w 0 - 1, Finset.mem_range.mpr (by rcases hP with ⟨h1, _⟩ | ⟨h1, h2, _⟩ <;> omega), ?_⟩
    rw [hb3_eq]; apply ofRowLengths_eq_iff.mpr; ext idx; fin_cases idx <;> dsimp
    · rcases hP with ⟨h1, _⟩ | ⟨h1, _, _⟩ <;> omega
    · split_ifs <;> (rcases hP with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ <;> omega)

/-! ### 4. Fast kernel DP evaluator and Table 2 verification (`2 ≤ b ≤ 6`, `b ≤ a ≤ 9`) -/

private inductive BTrie
  | empty
  | leaf (val : Bool)
  | br (c0 c1 c2 c3 c4 c5 c6 c7 c8 : BTrie)

private def btGet1 : ℕ → BTrie → BTrie
  | 0, .br c0 _ _ _ _ _ _ _ _ => c0
  | 1, .br _ c1 _ _ _ _ _ _ _ => c1
  | 2, .br _ _ c2 _ _ _ _ _ _ => c2
  | 3, .br _ _ _ c3 _ _ _ _ _ => c3
  | 4, .br _ _ _ _ c4 _ _ _ _ => c4
  | 5, .br _ _ _ _ _ c5 _ _ _ => c5
  | 6, .br _ _ _ _ _ _ c6 _ _ => c6
  | 7, .br _ _ _ _ _ _ _ c7 _ => c7
  | 8, .br _ _ _ _ _ _ _ _ c8 => c8
  | _, _ => .empty

private def btGet : List ℕ → BTrie → Bool
  | [], .leaf b => b
  | x :: xs, t => btGet xs (btGet1 x t)
  | _, _ => false

private def btUpdBr {α : Type} (f : BTrie → (BTrie → α) → α)
    (i : ℕ) (c0 c1 c2 c3 c4 c5 c6 c7 c8 : BTrie) (k : BTrie → α) : α :=
  match i with
  | 0 => f c0 (fun x ↦ k (.br x c1 c2 c3 c4 c5 c6 c7 c8))
  | 1 => f c1 (fun x ↦ k (.br c0 x c2 c3 c4 c5 c6 c7 c8))
  | 2 => f c2 (fun x ↦ k (.br c0 c1 x c3 c4 c5 c6 c7 c8))
  | 3 => f c3 (fun x ↦ k (.br c0 c1 c2 x c4 c5 c6 c7 c8))
  | 4 => f c4 (fun x ↦ k (.br c0 c1 c2 c3 x c5 c6 c7 c8))
  | 5 => f c5 (fun x ↦ k (.br c0 c1 c2 c3 c4 x c6 c7 c8))
  | 6 => f c6 (fun x ↦ k (.br c0 c1 c2 c3 c4 c5 x c7 c8))
  | 7 => f c7 (fun x ↦ k (.br c0 c1 c2 c3 c4 c5 c6 x c8))
  | 8 => f c8 (fun x ↦ k (.br c0 c1 c2 c3 c4 c5 c6 c7 x))
  | _ => k (.br c0 c1 c2 c3 c4 c5 c6 c7 c8)

private def btUpd1 {α : Type} (f : BTrie → (BTrie → α) → α)
    (i : ℕ) (t : BTrie) (k : BTrie → α) : α :=
  match t with
  | .br c0 c1 c2 c3 c4 c5 c6 c7 c8 => btUpdBr f i c0 c1 c2 c3 c4 c5 c6 c7 c8 k
  | .empty => btUpdBr f i .empty .empty .empty .empty .empty .empty .empty .empty .empty k
  | _ => k t

private def btSet {α : Type} : List ℕ → Bool → BTrie → (BTrie → α) → α
  | [], b, _, k => k (.leaf b)
  | x :: xs, b, t, k => btUpd1 (btSet xs b) x t k

private def isZeroList : List ℕ → Bool
  | [] => true
  | 0 :: xs => isZeroList xs
  | _ :: _ => false

private def zeroTail : ℕ → List ℕ
  | 0 => []
  | k + 1 => 0 :: zeroTail k

private def revApply : ℕ → List ℕ → List ℕ → List ℕ
  | _, [], acc => acc
  | c, x :: xs, acc => revApply c xs (max x c :: acc)

private def checkRange (trie : BTrie) (rpfx sfx : List ℕ) (c : ℕ) : ℕ → Bool
  | 0 => true
  | d + 1 =>
    !btGet (revApply (c + d) rpfx ((c + d) :: sfx)) trie && checkRange trie rpfx sfx c d

private def checkTail (M : ℕ) (trie : BTrie) (rpfx : List ℕ) (prev : ℕ) : List ℕ → Bool
  | [] => true
  | wj :: sfx =>
    let okExtra := if wj = prev ∧ 1 ≤ wj ∧ wj < M then
      !btGet (revApply (wj + 1) rpfx ((wj + 1) :: sfx)) trie else true
    okExtra && checkRange trie rpfx sfx (wj + 1) (prev - wj) &&
      checkTail M trie (wj :: rpfx) wj sfx

private def fastIsP (M R : ℕ) (trie : BTrie) (w : List ℕ) : Bool :=
  if isZeroList w then
    if 1 ≤ M ∧ 1 ≤ R then !btGet (1 :: zeroTail (R - 1)) trie else true
  else
    match w with
    | [] => true
    | w0 :: rest =>
      (if 1 ≤ w0 ∧ w0 < M then !btGet ((w0 + 1) :: rest) trie else true) &&
        checkTail M trie [w0] w0 rest

private inductive RowTree
  | single (w : List ℕ)
  | node (left right : RowTree)

private def buildRowTree : ℕ → ℕ → ℕ → List ℕ → RowTree
  | _, _, 0, pfx => .single pfx.reverse
  | _, 0, R + 1, pfx => .single (pfx.reverse ++ zeroTail (R + 1))
  | 0, _, _, pfx => .single pfx.reverse
  | fuel + 1, M + 1, R + 1, pfx =>
    .node (buildRowTree fuel (M + 1) R ((M + 1) :: pfx)) (buildRowTree fuel M (R + 1) pfx)

private def dpFast (M R : ℕ) : RowTree → BTrie → ℕ → BTrie × ℕ
  | .single w, trie, cnt =>
    match fastIsP M R trie w with
    | true => btSet w true trie (fun trie' ↦ (trie', Nat.succ cnt))
    | false => btSet w false trie (fun trie' ↦ (trie', cnt))
  | .node l r, trie, cnt =>
    match dpFast M R l trie cnt with
    | (trie₁, cnt₁) => dpFast M R r trie₁ cnt₁

private def pPosCountFast (M R : ℕ) : ℕ :=
  (dpFast M R (buildRowTree (M + R) M R []) .empty 0).2

private lemma btUpdBr_eq {α : Type} {f₁ : BTrie → (BTrie → α) → α}
    {f₂ : BTrie → (BTrie → BTrie) → BTrie} {g : BTrie → BTrie}
    (hf₁ : ∀ t k, f₁ t k = k (g t)) (hf₂ : ∀ t k, f₂ t k = k (g t))
    (i : ℕ) (c0 c1 c2 c3 c4 c5 c6 c7 c8 : BTrie) (k : BTrie → α) :
    btUpdBr f₁ i c0 c1 c2 c3 c4 c5 c6 c7 c8 k =
      k (btUpdBr f₂ i c0 c1 c2 c3 c4 c5 c6 c7 c8 id) := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp [btUpdBr, hf₁, hf₂]

private lemma btUpdBr_id {f : BTrie → (BTrie → BTrie) → BTrie} {g : BTrie → BTrie}
    (hf : ∀ t k, f t k = k (g t))
    (i : ℕ) (c0 c1 c2 c3 c4 c5 c6 c7 c8 : BTrie) :
    btUpdBr f i c0 c1 c2 c3 c4 c5 c6 c7 c8 id =
      btUpdBr (fun t k' ↦ k' (g t)) i c0 c1 c2 c3 c4 c5 c6 c7 c8 id := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp [btUpdBr, hf]

private lemma btSet_eq {α : Type} :
    ∀ (w : List ℕ) (b : Bool) (t : BTrie) (k : BTrie → α),
      btSet w b t k = k (btSet w b t id)
  | [], true, _, _ | [], false, _, _ => rfl
  | x :: xs, b, t, k => by
    cases t <;> simp only [btSet, btUpd1]
    · exact btUpdBr_eq (btSet_eq xs b) (btSet_eq xs b) x _ _ _ _ _ _ _ _ _ k
    · rfl
    · exact btUpdBr_eq (btSet_eq xs b) (btSet_eq xs b) x _ _ _ _ _ _ _ _ _ k

private def IsBTrieDepth : ℕ → BTrie → Prop
  | _, .empty => True
  | 0, .leaf _ => True
  | R + 1, .br c0 c1 c2 c3 c4 c5 c6 c7 c8 =>
    IsBTrieDepth R c0 ∧ IsBTrieDepth R c1 ∧ IsBTrieDepth R c2 ∧ IsBTrieDepth R c3 ∧
      IsBTrieDepth R c4 ∧ IsBTrieDepth R c5 ∧ IsBTrieDepth R c6 ∧ IsBTrieDepth R c7 ∧
      IsBTrieDepth R c8
  | _, _ => False

private lemma btGet_empty : ∀ (u : List ℕ), btGet u .empty = false
  | [] => rfl
  | x :: xs => by
    have h1 : btGet1 x .empty = .empty := by
      rcases x with _ | _ | _ | _ | _ | _ | _ | _ | _ | x <;> rfl
    change btGet xs (btGet1 x .empty) = false
    rw [h1]; exact btGet_empty xs

private lemma isBTrieDepth_btUpdBr {R : ℕ} {f : BTrie → BTrie}
    (hf : ∀ t, IsBTrieDepth R t → IsBTrieDepth R (f t))
    (i : ℕ) {c0 c1 c2 c3 c4 c5 c6 c7 c8 : BTrie}
    (h0 : IsBTrieDepth R c0) (h1 : IsBTrieDepth R c1) (h2 : IsBTrieDepth R c2)
    (h3 : IsBTrieDepth R c3) (h4 : IsBTrieDepth R c4) (h5 : IsBTrieDepth R c5)
    (h6 : IsBTrieDepth R c6) (h7 : IsBTrieDepth R c7) (h8 : IsBTrieDepth R c8) :
    IsBTrieDepth (R + 1) (btUpdBr (fun t k ↦ k (f t)) i c0 c1 c2 c3 c4 c5 c6 c7 c8 id) := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;>
    exact ⟨by first | exact hf _ h0 | exact h0, by first | exact hf _ h1 | exact h1,
      by first | exact hf _ h2 | exact h2, by first | exact hf _ h3 | exact h3,
      by first | exact hf _ h4 | exact h4, by first | exact hf _ h5 | exact h5,
      by first | exact hf _ h6 | exact h6, by first | exact hf _ h7 | exact h7,
      by first | exact hf _ h8 | exact h8⟩

private lemma isBTrieDepth_btSet :
    ∀ {R : ℕ} {w : List ℕ} (b : Bool) {t : BTrie},
      IsBTrieDepth R t → w.length = R → IsBTrieDepth R (btSet w b t id)
  | 0, [], _, _, _, _ => trivial
  | R + 1, x :: xs, b, t, ht, hlen => by
    have hxs : xs.length = R := Nat.succ.inj hlen
    have ih : ∀ sub, IsBTrieDepth R sub → IsBTrieDepth R (btSet xs b sub id) :=
      fun _ hs ↦ isBTrieDepth_btSet b hs hxs
    cases t with
    | empty =>
      simp only [btSet, btUpd1]
      rw [btUpdBr_id (g := fun s ↦ btSet xs b s id) (btSet_eq xs b)]
      have he : IsBTrieDepth R .empty := by cases R <;> trivial
      exact isBTrieDepth_btUpdBr ih x he he he he he he he he he
    | leaf _ => exact absurd ht False.elim
    | br c0 c1 c2 c3 c4 c5 c6 c7 c8 =>
      obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := ht
      simp only [btSet, btUpd1]
      rw [btUpdBr_id (g := fun s ↦ btSet xs b s id) (btSet_eq xs b)]
      exact isBTrieDepth_btUpdBr ih x h0 h1 h2 h3 h4 h5 h6 h7 h8

private lemma btGet1_btUpdBr (f : BTrie → BTrie) {i : ℕ} (hi : i ≤ 8) (j : ℕ)
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 : BTrie) :
    btGet1 j (btUpdBr (fun t k ↦ k (f t)) i c0 c1 c2 c3 c4 c5 c6 c7 c8 id) =
      if j = i then f (btGet1 i (.br c0 c1 c2 c3 c4 c5 c6 c7 c8))
      else btGet1 j (.br c0 c1 c2 c3 c4 c5 c6 c7 c8) := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8)
    with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | j <;> rfl

private lemma btGet_btSet :
    ∀ {R : ℕ} {w u : List ℕ} (b : Bool) {t : BTrie},
      IsBTrieDepth R t → w.length = R → u.length = R → (∀ x ∈ w, x ≤ 8) →
      btGet u (btSet w b t id) = if u = w then b else btGet u t
  | 0, [], [], _, _, _, _, _, _ => by simp [btSet, btGet]
  | R + 1, x :: xs, y :: ys, b, t, ht, hlenw, hlenu, hbd => by
    have hx8 : x ≤ 8 := hbd x List.mem_cons_self
    have hbd' : ∀ z ∈ xs, z ≤ 8 := fun z hz ↦ hbd z (List.mem_cons_of_mem _ hz)
    have hsub : ∀ sub, IsBTrieDepth R sub →
        btGet ys (btSet xs b sub id) = if ys = xs then b else btGet ys sub :=
      fun _ hs ↦ btGet_btSet b hs (Nat.succ.inj hlenw) (Nat.succ.inj hlenu) hbd'
    have hsub_empty : IsBTrieDepth R .empty := by cases R <;> trivial
    cases t with
    | empty =>
      simp only [btSet, btUpd1]
      rw [btUpdBr_id (g := fun s ↦ btSet xs b s id) (btSet_eq xs b)]
      change btGet ys (btGet1 y _) = _
      rw [btGet1_btUpdBr _ hx8 y]
      have hbt1 : ∀ k, btGet1 k (.br .empty .empty .empty .empty .empty .empty .empty .empty
          .empty) = .empty := fun k ↦ by
        rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;> rfl
      by_cases hyx : y = x
      · subst hyx; rw [ite_eq_left rfl, hbt1, hsub .empty hsub_empty, btGet_empty]
        simp [btGet_empty]
      · rw [ite_eq_right hyx, hbt1, btGet_empty, btGet_empty]; simp [hyx]
    | leaf _ => exact absurd ht False.elim
    | br c0 c1 c2 c3 c4 c5 c6 c7 c8 =>
      obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := ht
      have hxsub : IsBTrieDepth R (btGet1 x (.br c0 c1 c2 c3 c4 c5 c6 c7 c8)) := by
        rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨
          x = 8) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
      simp only [btSet, btUpd1]
      rw [btUpdBr_id (g := fun s ↦ btSet xs b s id) (btSet_eq xs b)]
      change btGet ys (btGet1 y _) = _
      rw [btGet1_btUpdBr _ hx8 y]
      by_cases hyx : y = x
      · subst hyx; rw [ite_eq_left rfl, hsub _ hxsub]; simp [btGet]
      · rw [ite_eq_right hyx]; simp [hyx, btGet]

private lemma revApply_eq (c : ℕ) :
    ∀ l acc : List ℕ, revApply c l acc = l.reverse.map (max · c) ++ acc
  | [], _ => rfl
  | x :: xs, acc => by
    rw [revApply, revApply_eq c xs, List.reverse_cons, List.map_append, List.map_singleton,
      List.append_assoc, List.singleton_append]

private lemma applyRowMove_append (c : ℕ) :
    ∀ (pfx : List ℕ) (wj : ℕ) (sfx : List ℕ),
      applyRowMove (pfx ++ wj :: sfx) c pfx.length = pfx.map (max · c) ++ max wj c :: sfx
  | [], _, _ => rfl
  | x :: xs, wj, sfx => by
    simp only [List.cons_append, List.length_cons, applyRowMove, List.map_cons,
      applyRowMove_append c xs wj sfx]

private lemma zeroTail_eq_replicate : ∀ k : ℕ, zeroTail k = List.replicate k 0
  | 0 => rfl
  | k + 1 => by simp [zeroTail, List.replicate_succ, zeroTail_eq_replicate k]

private lemma isZeroList_iff_eq_replicate :
    ∀ (w : List ℕ), isZeroList w = true ↔ w = List.replicate w.length 0
  | [] => by simp [isZeroList]
  | 0 :: xs => by simp [isZeroList, isZeroList_iff_eq_replicate xs, List.replicate_succ]
  | (n + 1) :: _ => by simp [isZeroList, List.replicate_succ]

private lemma checkRange_eq_true_iff (bt : BTrie) (t : BoolTrie) (M R : ℕ)
    (hagree : ∀ u, u.length = R → (∀ x ∈ u, x ≤ M) → btGet u bt = trieGet u t)
    {pfx : List ℕ} {wj prev : ℕ} {sfx : List ℕ}
    (hlen : pfx.length + 1 + sfx.length = R) (hbd_w : ∀ x ∈ pfx ++ wj :: sfx, x ≤ M)
    (hprev : prev ≤ M) (c : ℕ) (hc : wj < c) :
    ∀ (d : ℕ), c + d ≤ prev + 1 →
      (checkRange bt pfx.reverse sfx c d = true ↔
        ∀ k, c ≤ k → k < c + d →
          trieGet (applyRowMove (pfx ++ wj :: sfx) k pfx.length) t = false)
  | 0, _ => by simp [checkRange]; omega
  | d + 1, hcd => by
    rw [checkRange, Bool.and_eq_true, Bool.not_eq_true']
    have ih := checkRange_eq_true_iff bt t M R hagree hlen hbd_w hprev c hc d (by omega)
    have hrew : revApply (c + d) pfx.reverse ((c + d) :: sfx) =
        pfx.map (max · (c + d)) ++ (c + d) :: sfx := by
      rw [revApply_eq, List.reverse_reverse]
    have hlen_u : (pfx.map (max · (c + d)) ++ (c + d) :: sfx).length = R := by
      simp only [List.length_append, List.length_map, List.length_cons]; omega
    have hbd_u : ∀ x ∈ pfx.map (max · (c + d)) ++ (c + d) :: sfx, x ≤ M := fun x hx ↦ by
      simp only [List.mem_append, List.mem_map, List.mem_cons] at hx
      rcases hx with ⟨y, hy, rfl⟩ | rfl | hx
      · exact max_le (hbd_w y (List.mem_append_left _ hy)) (by omega)
      · omega
      · exact hbd_w x (List.mem_append_right _ (List.mem_cons_of_mem _ hx))
    have hget := hagree (revApply (c + d) pfx.reverse ((c + d) :: sfx))
      (by rw [hrew]; exact hlen_u) (by rw [hrew]; exact hbd_u)
    have hwk : wj < c + d := by omega
    have hmv : applyRowMove (pfx ++ wj :: sfx) (c + d) pfx.length =
        pfx.map (max · (c + d)) ++ (c + d) :: sfx := by
      rw [applyRowMove_append, Nat.max_eq_right hwk.le]
    constructor
    · rintro ⟨h1, h2⟩ k hk1 hk2
      rcases lt_or_eq_of_le (show k ≤ c + d by omega) with hk_lt | rfl
      · exact ih.mp h2 k hk1 hk_lt
      · rw [hmv, ← hrew, ← hget]; exact h1
    · intro hall; refine ⟨?_, ih.mpr fun k hk1 hk2 ↦ hall k hk1 (Nat.lt_succ_of_lt hk2)⟩
      rw [hget, hrew, ← hmv]; exact hall (c + d) (by omega) (Nat.lt_succ_self _)

private lemma getElem?_sub_one_append {pfx sfx : List ℕ} (hpfx : pfx ≠ []) :
    (pfx ++ sfx)[pfx.length - 1]? = some (pfx.getLast hpfx) := by
  have heq := List.dropLast_append_getLast hpfx
  have hlen : pfx.dropLast.length = pfx.length - 1 := List.length_dropLast
  conv_lhs => arg 1; rw [← heq, List.append_assoc, List.singleton_append]
  rw [← hlen, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]

private def rowNextAt (M : ℕ) (w : List ℕ) (j : ℕ) : List (List ℕ) :=
  let wj := w[j]?.getD 0
  let cs := (if 1 ≤ wj ∧ wj < M then [wj + 1] else []) ++
    if j = 0 then [] else (List.range (min M (w[j - 1]?.getD 0) + 1)).filter (wj < ·)
  cs.map (fun c ↦ applyRowMove w c j)

private lemma checkTail_eq_true_iff (M R : ℕ) (bt : BTrie) (t : BoolTrie)
    (hagree : ∀ u, u.length = R → (∀ x ∈ u, x ≤ M) → btGet u bt = trieGet u t) :
    ∀ (sfx pfx : List ℕ) (prev : ℕ) (hpfx : pfx ≠ []) (_hlast : pfx.getLast hpfx = prev)
      (_hlen : (pfx ++ sfx).length = R) (_hbd : ∀ x ∈ pfx ++ sfx, x ≤ M)
      (_hpw : (pfx ++ sfx).Pairwise (· ≥ ·)),
      checkTail M bt pfx.reverse prev sfx = true ↔
        ∀ j, pfx.length ≤ j → j < R → ∀ u ∈ rowNextAt M (pfx ++ sfx) j, trieGet u t = false
  | [], pfx, prev, hpfx, _, hlen, _, _ => by
    simp only [checkTail, List.append_nil] at hlen ⊢
    exact ⟨fun _ _ h1 h2 ↦ by omega, fun _ ↦ trivial⟩
  | wj :: sfx', pfx, prev, hpfx, hlast, hlen, hbd, hpw => by
    have hprev_le_M : prev ≤ M :=
      hbd prev (hlast ▸ List.mem_append_left (wj :: sfx') (List.getLast_mem hpfx))
    have hwj_le_prev : wj ≤ prev :=
      (List.pairwise_append.mp hpw).2.2 _ (hlast ▸ List.getLast_mem hpfx) _ List.mem_cons_self
    have hlen' : pfx.length + 1 + sfx'.length = R := by
      simp only [List.length_append, List.length_cons] at hlen; omega
    have hrange := checkRange_eq_true_iff bt t M R hagree hlen' hbd hprev_le_M
      (wj + 1) (Nat.lt_succ_self wj) (prev - wj) (by omega)
    have hrew_extra : revApply (wj + 1) pfx.reverse ((wj + 1) :: sfx') =
        applyRowMove (pfx ++ wj :: sfx') (wj + 1) pfx.length := by
      rw [revApply_eq, List.reverse_reverse, applyRowMove_append,
        Nat.max_eq_right (Nat.le_succ wj)]
    have hget_extra : wj < M → btGet (revApply (wj + 1) pfx.reverse ((wj + 1) :: sfx')) bt =
        trieGet (applyRowMove (pfx ++ wj :: sfx') (wj + 1) pfx.length) t := fun hwjM ↦ by
      rw [hrew_extra]; refine hagree _ ?_ fun x hx ↦ ?_
      · rw [length_applyRowMove]; exact hlen
      · rw [applyRowMove_append, Nat.max_eq_right (Nat.le_succ wj)] at hx
        simp only [List.mem_append, List.mem_map, List.mem_cons] at hx
        rcases hx with ⟨y, hy, rfl⟩ | rfl | hx
        · exact max_le (hbd y (List.mem_append_left (wj :: sfx') hy)) (by omega)
        · omega
        · exact hbd x (List.mem_append_right _ (List.mem_cons_of_mem _ hx))
    have hpfx' : pfx ++ [wj] ≠ [] := List.append_ne_nil_of_right_ne_nil pfx (List.cons_ne_nil _ _)
    have hlast' : (pfx ++ [wj]).getLast hpfx' = wj := by simp
    have hlen_app : ((pfx ++ [wj]) ++ sfx').length = R := by simpa [List.append_assoc] using hlen
    have hbd_app : ∀ x ∈ (pfx ++ [wj]) ++ sfx', x ≤ M := by simpa [List.append_assoc] using hbd
    have hpw_app : ((pfx ++ [wj]) ++ sfx').Pairwise (· ≥ ·) := by
      simpa [List.append_assoc] using hpw
    have ih := checkTail_eq_true_iff M R bt t hagree sfx' (pfx ++ [wj]) wj hpfx' hlast' hlen_app
      hbd_app hpw_app
    simp only [List.append_assoc, List.singleton_append, List.length_append,
      List.length_singleton] at ih
    have hrow_cur : (∀ u ∈ rowNextAt M (pfx ++ wj :: sfx') pfx.length, trieGet u t = false) ↔
        ((if wj = prev ∧ 1 ≤ wj ∧ wj < M then
          !btGet (revApply (wj + 1) pfx.reverse ((wj + 1) :: sfx')) bt else true) &&
          checkRange bt pfx.reverse sfx' (wj + 1) (prev - wj)) = true := by
      have hp_pos : pfx.length ≠ 0 := List.length_pos_of_ne_nil hpfx |>.ne'
      have hget_j : (pfx ++ wj :: sfx')[pfx.length]?.getD 0 = wj := by
        rw [List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
      have hget_jm1 : (pfx ++ wj :: sfx')[pfx.length - 1]?.getD 0 = prev := by
        rw [getElem?_sub_one_append hpfx, hlast]; rfl
      simp only [rowNextAt, hget_j, hget_jm1, hp_pos, ↓reduceIte, min_eq_right hprev_le_M,
        List.mem_map, List.mem_append, List.mem_filter, List.mem_range, decide_eq_true_eq,
        Bool.and_eq_true, hrange]
      constructor
      · intro hall; refine ⟨?_, fun k hk1 hk2 ↦ ?_⟩
        · split_ifs with hcond
          · simp only [Bool.not_eq_true', hget_extra hcond.2.2]
            exact hall _ ⟨wj + 1, .inl (by rw [ite_eq_left hcond.2, List.mem_singleton]), rfl⟩
          · rfl
        · exact hall _ ⟨k, .inr ⟨Nat.lt_succ_of_le (by omega), by omega⟩, rfl⟩
      · rintro ⟨hex, hrng⟩ u ⟨c, hc, rfl⟩
        rcases hc with hleft | ⟨hc1, hc2⟩
        · split_ifs at hleft with hcond
          · obtain rfl := List.mem_singleton.mp hleft
            rcases eq_or_lt_of_le hwj_le_prev with rfl | hlt
            · rw [ite_eq_left ⟨rfl, hcond⟩, Bool.not_eq_true', hget_extra hcond.2] at hex
              exact hex
            · exact hrng (wj + 1) le_rfl (by omega)
          · simp at hleft
        · exact hrng c hc2 (by omega)
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append] at ih
    rw [checkTail, Bool.and_eq_true, ← hrow_cur, ih]
    constructor
    · rintro ⟨hhead, htail⟩ j hj1 hj2 u hu
      rcases eq_or_lt_of_le hj1 with rfl | hgt
      · exact hhead u hu
      · exact htail j hgt hj2 u hu
    · intro hall
      exact ⟨hall pfx.length le_rfl (by omega), fun j hj1 hj2 ↦ hall j (by omega) hj2⟩

private lemma fastIsP_eq_all_nextRowLists {M R : ℕ} (bt : BTrie) (t : BoolTrie)
    (hagree : ∀ u, u.length = R → (∀ x ∈ u, x ≤ M) → btGet u bt = trieGet u t)
    {w : List ℕ} (hw : w ∈ antitoneLists M R) :
    fastIsP M R bt w = (nextRowLists M R w).all (fun u ↦ !trieGet u t) := by
  obtain ⟨hlen, hbd, hpw⟩ := (mem_antitoneLists_iff M R w).mp hw
  apply Bool.eq_iff_iff.mpr
  rw [List.all_eq_true]
  by_cases hz : isZeroList w = true
  · have hw_rep : w = List.replicate R 0 := hlen ▸ (isZeroList_iff_eq_replicate w).mp hz
    dsimp only [fastIsP]; rw [ite_eq_left hz, nextRowLists, ite_eq_left hw_rep]
    by_cases hMR : 1 ≤ M ∧ 1 ≤ R
    · rw [ite_eq_left hMR, ite_eq_left hMR]
      simp only [List.mem_singleton, forall_eq, Bool.not_eq_true']
      rw [zeroTail_eq_replicate, hagree (1 :: List.replicate (R - 1) 0) (by simp; omega)
        fun x hx ↦ (List.mem_cons.mp hx).elim (· ▸ hMR.1) fun hx' ↦
          (List.eq_of_mem_replicate hx') ▸ Nat.zero_le M]
    · rw [ite_eq_right hMR, ite_eq_right hMR]; simp
  · have hnot_rep : w ≠ List.replicate R 0 := fun heq ↦
      hz ((isZeroList_iff_eq_replicate w).mpr (hlen.symm ▸ heq))
    cases w with
    | nil => exact absurd rfl hz
    | cons w0 rest =>
      have hw0_pos : 1 ≤ w0 := by
        by_contra! h0; obtain rfl : w0 = 0 := by omega
        refine hz ((isZeroList_iff_eq_replicate (0 :: rest)).mpr (List.ext_getElem (by simp)
          fun i hi _ ↦ ?_))
        cases i with
        | zero => simp
        | succ i =>
          simp only [List.getElem_cons_succ, List.getElem_replicate]
          have := (List.pairwise_cons.mp hpw).1 (rest[i]'(Nat.lt_of_succ_lt_succ hi))
            (List.getElem_mem _)
          omega
      have hw0_M : w0 ≤ M := hbd w0 List.mem_cons_self
      have hnext_eq : nextRowLists M R (w0 :: rest) =
          (List.range R).flatMap (rowNextAt M (w0 :: rest)) := by
        rw [nextRowLists, ite_eq_right hnot_rep]; rfl
      have hhead : (if 1 ≤ w0 ∧ w0 < M then !btGet ((w0 + 1) :: rest) bt else true) = true ↔
          ∀ u ∈ rowNextAt M (w0 :: rest) 0, trieGet u t = false := by
        simp only [rowNextAt, List.getElem?_cons_zero, Option.getD_some, ↓reduceIte,
          List.append_nil, List.mem_map]
        by_cases hlt : w0 < M
        · have hu_len : ((w0 + 1) :: rest).length = R := by simpa using hlen
          have hu_bd : ∀ x ∈ (w0 + 1) :: rest, x ≤ M := fun x hx ↦
            (List.mem_cons.mp hx).elim (fun h ↦ h ▸ hlt) fun h ↦ hbd x (List.mem_cons_of_mem _ h)
          have hmv : applyRowMove (w0 :: rest) (w0 + 1) 0 = (w0 + 1) :: rest := by
            simp [applyRowMove]
          simp [hw0_pos, hlt, hmv, hagree _ hu_len hu_bd]
        · simp [hw0_pos, hlt]
      have htail := checkTail_eq_true_iff M R bt t hagree rest [w0] w0 (List.cons_ne_nil _ _)
        rfl hlen hbd hpw
      simp only [List.reverse_singleton, List.singleton_append, List.length_singleton] at htail
      dsimp only [fastIsP]; rw [ite_eq_right hz, Bool.and_eq_true, hhead, htail, hnext_eq]
      simp only [List.mem_flatMap, List.mem_range, Bool.not_eq_true']
      refine ⟨fun ⟨h0, ht⟩ u ⟨j, hj, hu⟩ ↦ ?_, fun hall ↦
        ⟨fun u hu ↦ hall u ⟨0, by simp only [List.length_cons] at hlen; omega, hu⟩,
         fun j hj1 hj2 u hu ↦ hall u ⟨j, hj2, hu⟩⟩⟩
      cases j with
      | zero => exact h0 u hu
      | succ j => exact ht (j + 1) (Nat.succ_le_succ (Nat.zero_le _)) hj u hu

private def rowTreeToList : RowTree → List (List ℕ)
  | .single w => [w]
  | .node l r => rowTreeToList l ++ rowTreeToList r

private lemma rowTreeToList_buildRowTree :
    ∀ (fuel M R : ℕ) (pfx : List ℕ), M + R ≤ fuel →
      rowTreeToList (buildRowTree fuel M R pfx) =
        ((antitoneLists M R).map (pfx.reverse ++ ·)).reverse
  | _, _, 0, pfx, _ => by simp [buildRowTree, rowTreeToList, antitoneLists]
  | _, 0, R + 1, pfx, _ => by
    simp [buildRowTree, rowTreeToList, antitoneLists_zero_left, zeroTail_eq_replicate]
  | 0, M + 1, R + 1, _, h => by omega
  | fuel + 1, M + 1, R + 1, pfx, h => by
    rw [buildRowTree, rowTreeToList,
      rowTreeToList_buildRowTree fuel (M + 1) R ((M + 1) :: pfx) (by omega),
      rowTreeToList_buildRowTree fuel M (R + 1) pfx (by omega),
      antitoneLists_succ_succ, List.map_append, List.reverse_append, List.map_map]
    congr 1; congr 1; congr 1
    ext l; simp [List.reverse_cons, List.append_assoc]

private def dpListFast (M R : ℕ) (ws : List (List ℕ)) (bt : BTrie) (cnt : ℕ) : BTrie × ℕ :=
  match ws with
  | [] => (bt, cnt)
  | w :: ws' =>
    match fastIsP M R bt w with
    | true => dpListFast M R ws' (btSet w true bt id) (cnt + 1)
    | false => dpListFast M R ws' (btSet w false bt id) cnt

private lemma dpListFast_append (M R : ℕ) :
    ∀ (l₁ l₂ : List (List ℕ)) (bt : BTrie) (cnt : ℕ),
      dpListFast M R (l₁ ++ l₂) bt cnt =
        let res := dpListFast M R l₁ bt cnt
        dpListFast M R l₂ res.1 res.2
  | [], _, _, _ => rfl
  | w :: ws, l₂, bt, cnt => by
    dsimp only [List.cons_append, dpListFast]
    cases fastIsP M R bt w <;> exact dpListFast_append M R ws l₂ _ _

private lemma dpFast_eq_dpListFast (M R : ℕ) :
    ∀ (tr : RowTree) (bt : BTrie) (cnt : ℕ),
      dpFast M R tr bt cnt = dpListFast M R (rowTreeToList tr) bt cnt
  | .single w, bt, cnt => by
    dsimp only [dpFast, rowTreeToList, dpListFast]
    cases fastIsP M R bt w <;> (dsimp only; rw [btSet_eq])
  | .node l r, bt, cnt => by
    rw [dpFast, rowTreeToList, dpListFast_append, dpFast_eq_dpListFast M R l]
    rcases dpListFast M R (rowTreeToList l) bt cnt with ⟨trie₁, cnt₁⟩
    exact dpFast_eq_dpListFast M R r trie₁ cnt₁

private lemma trieGet_mkFalseTrie (M : ℕ) :
    ∀ (R : ℕ) (u : List ℕ), trieGet u (mkFalseTrie M R) = false
  | 0, [] => rfl
  | 0, _ :: _ => rfl
  | R + 1, [] => rfl
  | R + 1, x :: xs => by
    dsimp [mkFalseTrie, trieGet]
    rcases h : (List.replicate (M + 1) (mkFalseTrie M R))[x]? with _ | sub
    · rfl
    · rw [List.getElem?_replicate] at h
      split_ifs at h
      cases h
      exact trieGet_mkFalseTrie M R xs

private lemma dpListFast_invariant (M R : ℕ) (hM : M ≤ 8) :
    ∀ (sfx : List (List ℕ)), sfx <:+ antitoneLists M R →
      let t := sfx.foldr (dpStep M R) (mkFalseTrie M R)
      let res := dpListFast M R sfx.reverse .empty 0
      IsBTrieDepth R res.1 ∧ IsSizedTrie M R t ∧
      (∀ u, u.length = R → (∀ x ∈ u, x ≤ M) → btGet u res.1 = trieGet u t) ∧
      res.2 = (sfx.filter fun w ↦ trieGet w t).length
  | [], _ => ⟨by cases R <;> trivial, isSizedTrie_mkFalseTrie M R,
      fun u _ _ ↦ by
        simp only [List.reverse_nil, dpListFast, List.foldr_nil]
        rw [btGet_empty, trieGet_mkFalseTrie], rfl⟩
  | w₀ :: sfx', ⟨pre, hsplit⟩ => by
    obtain ⟨hd', hs', hagree', hcnt'⟩ :=
      dpListFast_invariant M R hM sfx' ⟨pre ++ [w₀], by simpa using hsplit⟩
    obtain ⟨hlen₀, hbd₀, _⟩ := (mem_antitoneLists_iff M R w₀).mp
      (hsplit ▸ List.mem_append_right pre List.mem_cons_self)
    have hnd := nodup_antitoneLists M R
    rw [← hsplit, List.nodup_append, List.nodup_cons] at hnd
    set t' := sfx'.foldr (dpStep M R) (mkFalseTrie M R)
    set res' := dpListFast M R sfx'.reverse .empty 0
    have hP_eq : fastIsP M R res'.1 w₀ = (nextRowLists M R w₀).all (fun u ↦ !trieGet u t') :=
      fastIsP_eq_all_nextRowLists res'.1 t' hagree'
        (hsplit ▸ List.mem_append_right pre List.mem_cons_self)
    set b₀ := (nextRowLists M R w₀).all (fun u ↦ !trieGet u t')
    have hstep_rw : dpListFast M R (w₀ :: sfx').reverse .empty 0 =
        dpListFast M R [w₀] res'.1 res'.2 := by
      rw [List.reverse_cons, dpListFast_append]
    have hbd₀_8 : ∀ x ∈ w₀, x ≤ 8 := fun x hx ↦ (hbd₀ x hx).trans hM
    have hagree_next : ∀ u, u.length = R → (∀ x ∈ u, x ≤ M) →
        btGet u (btSet w₀ b₀ res'.1 id) = trieGet u (trieSet w₀ b₀ t') := fun u hlu hbu ↦ by
      rw [btGet_btSet b₀ hd' hlen₀ hlu hbd₀_8, trieGet_trieSet M b₀ hs' hlen₀ hlu hbd₀]
      split_ifs with hu
      · rfl
      · exact hagree' u hlu hbu
    have hflt_eq : sfx'.filter (fun w ↦ trieGet w (trieSet w₀ b₀ t')) =
        sfx'.filter (fun w ↦ trieGet w t') :=
      List.filter_congr fun w hw ↦ by
        obtain ⟨hlenw, _, _⟩ := (mem_antitoneLists_iff M R w).mp
          (hsplit ▸ List.mem_append_right pre (List.mem_cons_of_mem _ hw))
        rw [trieGet_trieSet M b₀ hs' hlen₀ hlenw hbd₀,
          ite_eq_right (fun h : w = w₀ ↦ hnd.2.1.1 (h ▸ hw))]
    have hres_eq : dpListFast M R [w₀] res'.1 res'.2 =
        (btSet w₀ b₀ res'.1 id, if b₀ then res'.2 + 1 else res'.2) := by
      dsimp only [dpListFast]; rw [hP_eq]; cases b₀ <;> rfl
    change IsBTrieDepth R (dpListFast M R (w₀ :: sfx').reverse .empty 0).1 ∧
      IsSizedTrie M R (trieSet w₀ b₀ t') ∧ _ ∧
      (dpListFast M R (w₀ :: sfx').reverse .empty 0).2 =
        ((w₀ :: sfx').filter fun w ↦ trieGet w (trieSet w₀ b₀ t')).length
    rw [hstep_rw, hres_eq]
    refine ⟨isBTrieDepth_btSet b₀ hd' hlen₀, isSizedTrie_trieSet M b₀ hs' hlen₀ hbd₀, hagree_next,
      ?_⟩
    rw [List.filter_cons, hflt_eq, trieGet_trieSet M b₀ hs' hlen₀ hlen₀ hbd₀, ite_eq_left rfl,
      hcnt']
    cases b₀ <;> simp [Nat.add_comm]

private lemma pPositionBoardCount_eq_pPosCountFast {a R : ℕ} (ha : a - 1 ≤ 8) :
    pPositionBoardCount a (R + 1) = pPosCountFast (a - 1) R := by
  have htr : rowTreeToList (buildRowTree ((a - 1) + R) (a - 1) R []) =
      (antitoneLists (a - 1) R).reverse := by
    rw [rowTreeToList_buildRowTree _ _ _ _ le_rfl]; simp
  rw [pPosCountFast, dpFast_eq_dpListFast, htr]
  exact ((dpListFast_invariant (a - 1) R ha (antitoneLists (a - 1) R)
    (List.suffix_refl _)).2.2.2).symm

private lemma table2_row2 :
    ([2, 3, 4, 5, 6, 7, 8, 9].map fun a ↦ pPositionBoardCount a 2) =
      [1, 2, 2, 3, 3, 4, 4, 5] := by
  simp only [List.map_cons, List.map_nil]
  rw [pPositionBoardCount_two (by omega), pPositionBoardCount_two (by omega),
    pPositionBoardCount_two (by omega), pPositionBoardCount_two (by omega),
    pPositionBoardCount_two (by omega), pPositionBoardCount_two (by omega),
    pPositionBoardCount_two (by omega), pPositionBoardCount_two (by omega)]

private lemma table2_row3 :
    ([3, 4, 5, 6, 7, 8, 9].map fun a ↦ pPositionBoardCount a 3) = [2, 3, 4, 5, 6, 7, 8] := by
  simp only [List.map_cons, List.map_nil]
  rw [pPositionBoardCount_three (by omega), pPositionBoardCount_three (by omega),
    pPositionBoardCount_three (by omega), pPositionBoardCount_three (by omega),
    pPositionBoardCount_three (by omega), pPositionBoardCount_three (by omega),
    pPositionBoardCount_three (by omega)]

private lemma table2_row4 :
    ([4, 5, 6, 7, 8, 9].map fun a ↦ pPositionBoardCount a 4) = [6, 10, 15, 21, 28, 36] := by
  simp only [List.map_cons, List.map_nil]
  rw [pPositionBoardCount_eq_pPosCountFast (by omega),
    pPositionBoardCount_eq_pPosCountFast (by omega),
    pPositionBoardCount_eq_pPosCountFast (by omega),
    pPositionBoardCount_eq_pPosCountFast (by omega),
    pPositionBoardCount_eq_pPosCountFast (by omega),
    pPositionBoardCount_eq_pPosCountFast (by omega)]
  decide

private lemma table2_row5 :
    ([5, 6, 7, 8, 9].map fun a ↦ pPositionBoardCount a 5) = [18, 31, 46, 67, 91] := by
  simp only [List.map_cons, List.map_nil]
  rw [pPositionBoardCount_eq_pPosCountFast (by omega),
    pPositionBoardCount_eq_pPosCountFast (by omega),
    pPositionBoardCount_eq_pPosCountFast (by omega),
    pPositionBoardCount_eq_pPosCountFast (by omega),
    pPositionBoardCount_eq_pPosCountFast (by omega)]
  decide

private lemma table2_6_6 : pPositionBoardCount 6 6 = 58 := by
  rw [pPositionBoardCount_eq_pPosCountFast (by omega)]; decide

private lemma table2_7_6 : pPositionBoardCount 7 6 = 103 := by
  rw [pPositionBoardCount_eq_pPosCountFast (by omega)]; decide

private lemma table2_8_6 : pPositionBoardCount 8 6 = 164 := by
  rw [pPositionBoardCount_eq_pPosCountFast (by omega)]; decide

private lemma table2_9_6 : pPositionBoardCount 9 6 = 253 := by
  rw [pPositionBoardCount_eq_pPosCountFast (by omega)]; decide

/-- Exact verification of all 30 class-`P` board counts for `2 ≤ b ≤ 6` and `b ≤ a ≤ 9`
(Table 2). -/
theorem table2_pPositionBoardCounts :
    ([2, 3, 4, 5, 6, 7, 8, 9].map fun a ↦ pPositionBoardCount a 2) = [1, 2, 2, 3, 3, 4, 4, 5] ∧
    ([3, 4, 5, 6, 7, 8, 9].map fun a ↦ pPositionBoardCount a 3) = [2, 3, 4, 5, 6, 7, 8] ∧
    ([4, 5, 6, 7, 8, 9].map fun a ↦ pPositionBoardCount a 4) = [6, 10, 15, 21, 28, 36] ∧
    ([5, 6, 7, 8, 9].map fun a ↦ pPositionBoardCount a 5) = [18, 31, 46, 67, 91] ∧
    ([6, 7, 8, 9].map fun a ↦ pPositionBoardCount a 6) = [58, 103, 164, 253] :=
  ⟨table2_row2, table2_row3, table2_row4, table2_row5,
    by simp [table2_6_6, table2_7_6, table2_8_6, table2_9_6]⟩

end YoungDiagramsAndEnumerations

end Papers.arxiv_2411_17875

