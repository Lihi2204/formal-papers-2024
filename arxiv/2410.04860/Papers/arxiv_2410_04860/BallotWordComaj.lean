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

public import Papers.arxiv_2410_04860.TableauTriple

import Mathlib.Data.List.Nodup

/-!
# Top-Row Entry Counts, Ballot Words, Threshold Lists, and Comajor Sums

This module defines the top-row entry statistic and the computable ballot-word, threshold-list,
and comajor-sum primitives used in the enumeration of two-row rectangular set-valued tableaux
(`arXiv:2410.04860`, Section 8.1, lines 927–973):
1. `Papers.arxiv_2410_04860.topRowEntryCount` and its row-cardinality bounds
   (`topRowEntryCount_bounds`).
2. Ballot-word generator `ballotGen` (`IsBallotWord`, `mem_ballotGen_iff`, `nodup_ballotGen`) and
   prefix-count helpers `listPrefCount`.
3. Monotone threshold-list generator `threshLists` (`mem_threshLists_iff`, `nodup_threshLists`).
4. Computable comajor index `listComaj`, choice multiplicities `listChoiceCount` and
   `listSubsetChoice`, and their finite-sum identities (`subsetChoiceList_eq`,
   `sum_prod_bool_list`).

All declarations are proved under standard Lean axioms.

## Source correspondence

Anchored to `Paper__Clean_for_ArXiv_.tex` (`arXiv:2410.04860v1`,
Section 8.1, lines 927–973).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_04860

open Order TauCeti

/-! ### Top-row entry count for two-row set-valued tableaux -/

/-- Total number of entries assigned to the top row (row $0$) of a set-valued tableau $S$. -/
def topRowEntryCount {μ : YoungDiagram} {k : ℕ} (S : SetValuedSYT μ k) : ℕ :=
  ∑ c ∈ Finset.univ.filter (fun c : ↥μ.cells ↦ c.1.1 = 0), (S c).card

/-- Definitional characterization of `topRowEntryCount`. -/
theorem topRowEntryCount_def {μ : YoungDiagram} {k : ℕ} (S : SetValuedSYT μ k) :
    topRowEntryCount S =
      ∑ c ∈ Finset.univ.filter (fun c : ↥μ.cells ↦ c.1.1 = 0), (S c).card :=
  (rfl)

/-- Each row `r ∈ {0, 1}` of `twoRowRect b` contains exactly `b` cells. -/
lemma card_filter_twoRowRect_row (b r : ℕ) (hr : r = 0 ∨ r = 1) :
    (Finset.univ.filter fun c : ↥(twoRowRect b).cells ↦ c.1.1 = r).card = b := by
  refine (Finset.card_bij (fun c _ ↦ c.1.2)
    (fun c _ ↦ by
      rcases (mem_twoRow_iff le_rfl).mp c.2 with ⟨_, hj⟩ | ⟨_, hj⟩ <;>
        exact Finset.mem_range.mpr hj)
    (fun c₁ hc₁ c₂ hc₂ hcol ↦ Subtype.ext (Prod.ext
      ((Finset.mem_filter.mp hc₁).2.trans (Finset.mem_filter.mp hc₂).2.symm) hcol))
    (fun j hj ↦ ?_)).trans (Finset.card_range b)
  have hmem : (r, j) ∈ twoRowRect b := by
    rcases hr with rfl | rfl
    · exact (mem_twoRow_iff le_rfl).mpr (Or.inl ⟨rfl, Finset.mem_range.mp hj⟩)
    · exact (mem_twoRow_iff le_rfl).mpr (Or.inr ⟨rfl, Finset.mem_range.mp hj⟩)
  exact ⟨⟨(r, j), hmem⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩

/-- Bounds `b ≤ topRowEntryCount S ≤ b + k` for any `S : SetValuedSYT (twoRowRect b) k`. -/
lemma topRowEntryCount_bounds {b k : ℕ} (S : SetValuedSYT (twoRowRect b) k) :
    b ≤ topRowEntryCount S ∧ topRowEntryCount S ≤ b + k := by
  have hsum_all : (∑ c : ↥(twoRowRect b).cells, (S c).card) = 2 * b + k := by
    have hcard2 := (SetValuedSYT.card_cells_eq (twoRowRect b)).trans (card_twoRowRect b)
    simpa [hcard2] using S.sum_card
  let row0 := Finset.univ.filter (fun c : ↥(twoRowRect b).cells ↦ c.1.1 = 0)
  let row1 := Finset.univ.filter (fun c : ↥(twoRowRect b).cells ↦ c.1.1 = 1)
  have hunion : row0 ∪ row1 = Finset.univ := by
    ext c
    simp only [row0, row1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    rcases (mem_twoRow_iff le_rfl).mp c.2 with ⟨h, _⟩ | ⟨h, _⟩ <;>
      [exact Or.inl h; exact Or.inr h]
  have hsplit : (∑ c : ↥(twoRowRect b).cells, (S c).card) =
      (∑ c ∈ row0, (S c).card) + ∑ c ∈ row1, (S c).card := by
    rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h0 h1 ↦ by omega), hunion]
  have hrow0_ge : b ≤ ∑ c ∈ row0, (S c).card :=
    calc b = ∑ _c ∈ row0, 1 := by
          rw [Finset.sum_const, smul_eq_mul, mul_one, card_filter_twoRowRect_row b 0 (Or.inl rfl)]
      _ ≤ ∑ c ∈ row0, (S c).card :=
        Finset.sum_le_sum fun c _ ↦ Finset.card_pos.mpr (S.nonempty_apply c)
  have hrow1_ge : b ≤ ∑ c ∈ row1, (S c).card :=
    calc b = ∑ _c ∈ row1, 1 := by
          rw [Finset.sum_const, smul_eq_mul, mul_one, card_filter_twoRowRect_row b 1 (Or.inr rfl)]
      _ ≤ ∑ c ∈ row1, (S c).card :=
        Finset.sum_le_sum fun c _ ↦ Finset.card_pos.mpr (S.nonempty_apply c)
  change b ≤ ∑ c ∈ row0, (S c).card ∧ (∑ c ∈ row0, (S c).card) ≤ b + k
  omega

/-! ### Ballot-word and threshold enumeration primitives -/

/-- Number of occurrences of `c` in the prefix `w.take t`. -/
@[expose] def listPrefCount (w : List Bool) (c : Bool) (t : ℕ) : ℕ :=
  (w.take t).count c

/-- Definitional characterization of `listPrefCount`. -/
theorem listPrefCount_def (w : List Bool) (c : Bool) (t : ℕ) :
    listPrefCount w c t = (w.take t).count c :=
  (rfl)

lemma listPrefCount_mono (w : List Bool) (c : Bool) {s t : ℕ} (hst : s ≤ t) :
    listPrefCount w c s ≤ listPrefCount w c t := by
  induction w generalizing s t with
  | nil => simp [listPrefCount]
  | cons a w ih =>
    cases s with
    | zero => simp [listPrefCount]
    | succ s =>
      cases t with
      | zero => omega
      | succ t =>
        have h := ih (s := s) (t := t) (by omega)
        simp only [listPrefCount, List.take_succ_cons, List.count_cons] at h ⊢; omega

private lemma getD_eq_getElem_of_lt {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by simp [List.getD_eq_getElem?_getD, hi]

lemma listPrefCount_lt_of_getD (w : List Bool) {s t : ℕ} (hs : s < w.length)
    (hst : s < t) : listPrefCount w (w.getD s false) s < listPrefCount w (w.getD s false) t := by
  rw [getD_eq_getElem_of_lt w false hs]
  induction w generalizing s t with
  | nil => simp at hs
  | cons a w ih =>
    cases t with
    | zero => omega
    | succ t =>
      cases s with
      | zero => simp [listPrefCount]
      | succ s =>
        have hlt := ih (s := s) (t := t) (by simp only [List.length_cons] at hs; omega) (by omega)
        simp only [listPrefCount, List.getElem_cons_succ, List.take_succ_cons, List.count_cons]
          at hlt ⊢; omega

lemma listPrefCount_succ_getD (w : List Bool) {s : ℕ} (hs : s < w.length) :
    listPrefCount w (w.getD s false) (s + 1) = listPrefCount w (w.getD s false) s + 1 := by
  rw [getD_eq_getElem_of_lt w false hs]
  induction w generalizing s with
  | nil => simp at hs
  | cons a w ih =>
    cases s with
    | zero => simp [listPrefCount]
    | succ s =>
      have h := ih (s := s) (by simp only [List.length_cons] at hs; omega)
      simp only [listPrefCount, List.getElem_cons_succ, List.take_succ_cons, List.count_cons]
        at h ⊢; omega

lemma listPrefCount_add_compl (w : List Bool) {t : ℕ} (ht : t ≤ w.length) :
    listPrefCount w false t + listPrefCount w true t = t := by
  induction w generalizing t with
  | nil => simp only [List.length_nil, Nat.le_zero] at ht; subst ht; simp [listPrefCount]
  | cons a w ih =>
    cases t with
    | zero => simp [listPrefCount]
    | succ t =>
      have := ih (t := t) (by simp only [List.length_cons] at ht; omega)
      simp only [listPrefCount, List.take_succ_cons, List.count_cons] at this ⊢
      cases a <;> simp <;> omega

/-- A Boolean list `l` is a ballot word with initial balance `bal`, `f` `false` entries, and `t`
`true` entries when every prefix has at most `bal` more `true`s than `false`s. -/
def IsBallotWord (bal f t : ℕ) (l : List Bool) : Prop :=
  l.length = f + t ∧ l.count false = f ∧
    ∀ p ≤ l.length, (l.take p).count true ≤ (l.take p).count false + bal

/-- Equivalence characterization of `IsBallotWord`. -/
theorem isBallotWord_iff (bal f t : ℕ) (l : List Bool) :
    IsBallotWord bal f t l ↔
      l.length = f + t ∧ l.count false = f ∧
        ∀ p ≤ l.length, (l.take p).count true ≤ (l.take p).count false + bal :=
  Iff.rfl

/-- Auxiliary length-indexed ballot-word generator. -/
@[expose] def ballotGenAux : ℕ → ℕ → ℕ → ℕ → List (List Bool)
  | 0, _, _, _ => [[]]
  | n + 1, bal, f, t =>
    (if 0 < f then (ballotGenAux n (bal + 1) (f - 1) t).map (false :: ·) else []) ++
    (if 0 < bal ∧ 0 < t then (ballotGenAux n (bal - 1) f (t - 1)).map (true :: ·) else [])

/-- Computable list of all ballot words of initial balance `bal` with `f` `false`s and `t`
`true`s. -/
@[expose] def ballotGen (bal f t : ℕ) : List (List Bool) := ballotGenAux (f + t) bal f t

/-- Definitional characterization of `ballotGen`. -/
theorem ballotGen_def (bal f t : ℕ) : ballotGen bal f t = ballotGenAux (f + t) bal f t := (rfl)

private lemma mem_ballotGenAux_iff (n bal f t : ℕ) (hn : f + t = n) (l : List Bool) :
    l ∈ ballotGenAux n bal f t ↔ IsBallotWord bal f t l := by
  induction n generalizing bal f t l with
  | zero =>
    obtain rfl : f = 0 := by omega
    obtain rfl : t = 0 := by omega
    simp only [ballotGenAux, List.mem_singleton, IsBallotWord, add_zero]
    exact ⟨by rintro rfl; exact ⟨rfl, rfl, fun p hp ↦ by
        simp only [List.length_nil, Nat.le_zero] at hp; subst hp; simp⟩,
      fun ⟨hlen, _⟩ ↦ List.eq_nil_of_length_eq_zero hlen⟩
  | succ n ih =>
    rw [ballotGenAux, List.mem_append]; constructor
    · rintro (h | h) <;> split_ifs at h with hc
      · obtain ⟨l', hl', rfl⟩ := List.mem_map.mp h
        obtain ⟨hlen, hcnt, hpref⟩ := (ih (bal + 1) (f - 1) t (by omega) l').mp hl'
        refine ⟨by simp [hlen]; omega, by simp [hcnt]; omega, fun p hp ↦ ?_⟩
        cases p with
        | zero => simp
        | succ p =>
          have := hpref p (by simp only [List.length_cons] at hp; omega)
          simp only [List.take_succ_cons, List.count_cons, beq_self_eq_true, beq_iff_eq,
            Bool.false_eq_true, ↓reduceIte]
          omega
      · simp at h
      · obtain ⟨l', hl', rfl⟩ := List.mem_map.mp h
        obtain ⟨hlen, hcnt, hpref⟩ := (ih (bal - 1) f (t - 1) (by omega) l').mp hl'
        refine ⟨by simp [hlen]; omega, by simp [hcnt], fun p hp ↦ ?_⟩
        cases p with
        | zero => simp
        | succ p =>
          have := hpref p (by simp only [List.length_cons] at hp; omega)
          simp only [List.take_succ_cons, List.count_cons, beq_self_eq_true, beq_iff_eq,
            Bool.true_eq_false, ↓reduceIte]
          omega
      · simp at h
    · rintro ⟨hlen, hcnt, hpref⟩
      cases l with
      | nil => simp only [List.length_nil] at hlen; omega
      | cons a l' =>
        cases a
        · left
          have hf : 0 < f := by
            simp only [List.count_cons, beq_self_eq_true, ↓reduceIte] at hcnt; omega
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hf h]
          refine List.mem_map.mpr ⟨l', (ih (bal + 1) (f - 1) t (by omega) l').mpr
            ⟨by simp only [List.length_cons] at hlen; omega,
             by simp only [List.count_cons, beq_self_eq_true, ↓reduceIte] at hcnt; omega,
             fun p hp ↦ ?_⟩, rfl⟩
          have := hpref (p + 1) (by simp [hp])
          simp only [List.take_succ_cons, List.count_cons, beq_self_eq_true, beq_iff_eq,
            Bool.false_eq_true, ↓reduceIte] at this; omega
        · right
          have hbal : 0 < bal := by
            have := hpref 1 (by simp)
            simp only [List.take_succ_cons, List.take_zero, List.count_nil, List.count_cons,
              beq_self_eq_true, beq_iff_eq, Bool.true_eq_false, ↓reduceIte] at this; omega
          have hle : l'.count false ≤ l'.length := List.count_le_length
          simp only [List.count_cons, List.length_cons, beq_iff_eq, Bool.true_eq_false,
            ↓reduceIte, add_zero] at hcnt hlen
          have ht : 0 < t := by omega
          rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hbal, ht⟩ h]
          refine List.mem_map.mpr ⟨l', (ih (bal - 1) f (t - 1) (by omega) l').mpr
            ⟨by omega, hcnt, fun p hp ↦ ?_⟩, rfl⟩
          have := hpref (p + 1) (by simp [hp])
          simp only [List.take_succ_cons, List.count_cons, beq_self_eq_true, beq_iff_eq,
            Bool.true_eq_false, ↓reduceIte] at this; omega

lemma mem_ballotGen_iff (bal f t : ℕ) (l : List Bool) :
    l ∈ ballotGen bal f t ↔ IsBallotWord bal f t l := mem_ballotGenAux_iff (f + t) bal f t rfl l

private lemma nodup_ballotGenAux (n bal f t : ℕ) : (ballotGenAux n bal f t).Nodup := by
  induction n generalizing bal f t with
  | zero => simp [ballotGenAux]
  | succ n ih =>
    rw [ballotGenAux, List.nodup_append]
    refine ⟨by split_ifs; exacts [(ih _ _ _).map List.cons_injective, List.nodup_nil],
      by split_ifs; exacts [(ih _ _ _).map List.cons_injective, List.nodup_nil],
      fun l₁ hl₁ l₂ hl₂ ↦ ?_⟩
    split_ifs at hl₁ <;> [obtain ⟨_, _, rfl⟩ := List.mem_map.mp hl₁; simp at hl₁]
    split_ifs at hl₂ <;> [obtain ⟨_, _, rfl⟩ := List.mem_map.mp hl₂; simp at hl₂]
    simp

lemma nodup_ballotGen (bal f t : ℕ) : (ballotGen bal f t).Nodup :=
  nodup_ballotGenAux (f + t) bal f t

lemma ballotGen_prefCount_le {b : ℕ} {w : List Bool} (hw : w ∈ ballotGen 0 b b)
    (t : ℕ) : listPrefCount w true t ≤ listPrefCount w false t := by
  obtain ⟨_, _, hpref⟩ := (mem_ballotGen_iff 0 b b w).mp hw
  by_cases ht : t ≤ w.length
  · simpa [listPrefCount] using hpref t ht
  · simpa [listPrefCount, List.take_of_length_le (le_of_not_ge ht)] using hpref w.length le_rfl

/-- Computable list of all weakly increasing `k`-tuples in `[lo, hi]`. -/
@[expose] def threshLists (lo hi : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | k + 1 => (List.range' lo (hi + 1 - lo)).flatMap fun a ↦ (threshLists a hi k).map (a :: ·)

lemma mem_threshLists_iff (lo hi k : ℕ) (l : List ℕ) :
    l ∈ threshLists lo hi k ↔
      l.length = k ∧ (∀ x ∈ l, lo ≤ x ∧ x ≤ hi) ∧ l.Pairwise (· ≤ ·) := by
  induction k generalizing lo l with
  | zero =>
    simp only [threshLists, List.mem_singleton, List.length_eq_zero_iff]
    exact ⟨by rintro rfl; exact ⟨rfl, by simp, List.Pairwise.nil⟩, fun ⟨h, _⟩ ↦ h⟩
  | succ k ih =>
    simp only [threshLists, List.mem_flatMap, List.mem_range', List.mem_map, one_mul]; constructor
    · rintro ⟨a, ⟨i, hi_lt, rfl⟩, l', hl', rfl⟩
      obtain ⟨hlen, hmem, hpw⟩ := (ih (lo + i) l').mp hl'
      refine ⟨by simp [hlen], fun x hx ↦ ?_,
        List.pairwise_cons.mpr ⟨fun y hy ↦ (hmem y hy).1, hpw⟩⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · omega
      · exact ⟨by have := (hmem x hx').1; omega, (hmem x hx').2⟩
    · rintro ⟨hlen, hmem, hpw⟩
      cases l with
      | nil => simp only [List.length_nil] at hlen; exact absurd hlen (by omega)
      | cons a l' =>
        rw [List.pairwise_cons] at hpw
        have ha := hmem a List.mem_cons_self
        refine ⟨a, ⟨a - lo, by omega, by omega⟩, l', (ih a l').mpr
          ⟨by simp only [List.length_cons] at hlen; omega,
           fun x hx ↦ ⟨hpw.1 x hx, (hmem x (List.mem_cons_of_mem _ hx)).2⟩, hpw.2⟩, rfl⟩

private lemma pairwise_ne_range' (a n : ℕ) : (List.range' a n).Pairwise (· ≠ ·) := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [List.range'_succ, List.pairwise_cons]
    exact ⟨fun b hb ↦ by obtain ⟨i, _, rfl⟩ := List.mem_range'.mp hb; omega, ih (a + 1)⟩

lemma nodup_threshLists (lo hi k : ℕ) : (threshLists lo hi k).Nodup := by
  induction k generalizing lo with
  | zero => simp [threshLists]
  | succ k ih =>
    rw [threshLists, List.nodup_flatMap]
    refine ⟨fun a _ ↦ (ih a).map List.cons_injective,
      (pairwise_ne_range' lo (hi + 1 - lo)).imp fun {a₁ a₂} hne ↦
        List.disjoint_left.mpr fun l hl₁ hl₂ ↦ ?_⟩
    obtain ⟨l₁, _, rfl⟩ := List.mem_map.mp hl₁
    obtain ⟨l₂, _, h⟩ := List.mem_map.mp hl₂
    exact hne (List.cons.inj h).1.symm

/-- Comajor statistic computed directly from a ballot word `w` and threshold list `t`. -/
@[expose] def listComaj (b : ℕ) (w : List Bool) (t : List ℕ) : ℕ :=
  t.length.choose 2 + (t.map (2 * b - ·)).sum +
    ((List.range (2 * b)).map fun v ↦
      if v + 1 < 2 * b ∧ w.getD v false = true ∧ w.getD (v + 1) false = false ∧
          t.all (fun ti ↦ decide (ti ≠ v + 1))
      then (2 * b - 1 - v) + t.countP (fun ti ↦ decide (v + 1 ≤ ti))
      else 0).sum

/-- Definitional characterization of `listComaj`. -/
theorem listComaj_def (b : ℕ) (w : List Bool) (t : List ℕ) :
    listComaj b w t =
      t.length.choose 2 + (t.map (2 * b - ·)).sum +
        ((List.range (2 * b)).map fun v ↦
          if v + 1 < 2 * b ∧ w.getD v false = true ∧ w.getD (v + 1) false = false ∧
              t.all (fun ti ↦ decide (ti ≠ v + 1))
          then (2 * b - 1 - v) + t.countP (fun ti ↦ decide (v + 1 ≤ ti))
          else 0).sum :=
  (rfl)

/-- Product of valid corner choices over all thresholds in `t` for ballot word `w`. -/
@[expose] def listChoiceCount (w : List Bool) (t : List ℕ) : ℕ :=
  (t.map fun ti ↦
    (if listPrefCount w true ti < listPrefCount w false ti then 1 else 0) +
    (if 0 < listPrefCount w true ti then 1 else 0)).prod

/-- Definitional characterization of `listChoiceCount`. -/
theorem listChoiceCount_def (w : List Bool) (t : List ℕ) :
    listChoiceCount w t =
      (t.map fun ti ↦
        (if listPrefCount w true ti < listPrefCount w false ti then 1 else 0) +
        (if 0 < listPrefCount w true ti then 1 else 0)).prod :=
  (rfl)

/-- Coefficient-extraction recursion for weighted binary subset choices of size `m`. -/
@[expose] def subsetChoiceList : List ℕ → List ℕ → ℕ → ℕ
  | [], _, m => if m = 0 then 1 else 0
  | _, [], m => if m = 0 then 1 else 0
  | a₀ :: as, c₀ :: cs, m =>
    (if m = 0 then 0 else a₀ * subsetChoiceList as cs (m - 1)) +
    c₀ * subsetChoiceList as cs m

/-- Number of valid corner choices with exactly `m` top-row extra entries. -/
@[expose] def listSubsetChoice (w : List Bool) (t : List ℕ) (m : ℕ) : ℕ :=
  subsetChoiceList
    (t.map fun ti ↦ if listPrefCount w true ti < listPrefCount w false ti then 1 else 0)
    (t.map fun ti ↦ if 0 < listPrefCount w true ti then 1 else 0)
    m

/-- Definitional characterization of `listSubsetChoice`. -/
theorem listSubsetChoice_def (w : List Bool) (t : List ℕ) (m : ℕ) :
    listSubsetChoice w t m =
      subsetChoiceList
        (t.map fun ti ↦ if listPrefCount w true ti < listPrefCount w false ti then 1 else 0)
        (t.map fun ti ↦ if 0 < listPrefCount w true ti then 1 else 0)
        m :=
  (rfl)

/-! ### Finite-sum and list identities -/

lemma sum_toFinset_of_nodup {α : Type*} [DecidableEq α] {L : List α}
    (hL : L.Nodup) (f : α → ℕ) : ∑ x ∈ L.toFinset, f x = (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.nodup_cons] at hL
    rw [List.toFinset_cons, Finset.sum_insert (List.mem_toFinset.not.mpr hL.1),
      List.map_cons, List.sum_cons, ih hL.2]

private lemma sum_fin_cons {α : Type*} (a : α) (l : List α) (g : ℕ → α → ℕ) :
    (∑ i : Fin (a :: l).length, g i.val (a :: l)[i.val]) =
      g 0 a + ∑ i : Fin l.length, g (i.val + 1) l[i.val] :=
  Fin.sum_univ_succ (fun i : Fin (l.length + 1) ↦ g i.val (a :: l)[i.val])

lemma sum_list_map_eq_fin {α : Type*} (l : List α) (f : α → ℕ) :
    (l.map f).sum = ∑ i : Fin l.length, f l[i.val] := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.map_cons, List.sum_cons, sum_fin_cons a l (fun _ x ↦ f x), ih]

lemma countP_eq_card_fin {α : Type*} (l : List α) (p : α → Bool) :
    l.countP p = (Finset.univ.filter fun i : Fin l.length ↦ p l[i.val] = true).card := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.countP_cons, Finset.card_filter,
      sum_fin_cons a l (fun _ x ↦ if p x = true then 1 else 0), ← Finset.card_filter, ← ih]
    cases p a <;> simp [add_comm]

lemma sum_range_map_eq_fin (m : ℕ) (f : ℕ → ℕ) :
    ((List.range m).map f).sum = ∑ i : Fin m, f i.val := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Fin.sum_univ_castSucc, ih]; simp

private def finSuccBoolEquiv (k : ℕ) : (Fin (k + 1) → Bool) ≃ Bool × (Fin k → Bool) :=
  ⟨fun r ↦ (r 0, fun i ↦ r i.succ),
   fun ⟨b, r'⟩ ↦ (Fin.cons b r' : Fin (k + 1) → Bool),
   fun _ ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i,
   fun ⟨_, _⟩ ↦ Prod.ext rfl (funext fun _ ↦ rfl)⟩

lemma subsetChoiceList_eq {k : ℕ} (t : List ℕ) (ht : t.length = k)
    (f g : ℕ → ℕ) (m : ℕ) :
    subsetChoiceList (t.map f) (t.map g) m =
      ∑ r : Fin k → Bool,
        (if (Finset.univ.filter fun i : Fin k ↦ r i = false).card = m then 1 else 0) *
          ∏ i : Fin k, if r i = false then f (t.getD i.val 0) else g (t.getD i.val 0) := by
  induction k generalizing t m with
  | zero =>
    obtain rfl : t = [] := List.eq_nil_of_length_eq_zero ht
    have h0 : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ _, fun r _ ↦ Subsingleton.elim r _⟩
    rw [h0, Finset.sum_singleton]; simp [subsetChoiceList]; split_ifs <;> omega
  | succ k ih =>
    cases t with
    | nil => simp only [List.length_nil] at ht; exact absurd ht (by omega)
    | cons a t =>
      have ht' : t.length = k := by simp only [List.length_cons] at ht; omega
      rw [← Equiv.sum_comp (finSuccBoolEquiv k).symm, Fintype.sum_prod_type, Fintype.sum_bool,
        add_comm]
      simp_rw [Finset.card_filter]
      dsimp only [finSuccBoolEquiv, Equiv.coe_fn_symm_mk]
      simp_rw [Fin.sum_univ_succ, Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, ↓reduceIte, Bool.true_eq_false, Fin.val_zero,
        List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ, ← Finset.card_filter, zero_add]
      have hpull : ∀ (c m' : ℕ),
          (∑ y : Fin k → Bool, (if (Finset.univ.filter fun i : Fin k ↦ y i = false).card = m'
              then 1 else 0) * (c * ∏ i : Fin k,
                if y i = false then f (t.getD i.val 0) else g (t.getD i.val 0))) =
            c * ∑ y : Fin k → Bool,
              (if (Finset.univ.filter fun i : Fin k ↦ y i = false).card = m' then 1 else 0) *
                ∏ i : Fin k,
                  if y i = false then f (t.getD i.val 0) else g (t.getD i.val 0) :=
        fun c m' ↦ by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_; ring
      rcases m with _ | m
      · have hne : ∀ c : ℕ, (1 + c = 0) ↔ False := fun c ↦ by simp
        simp only [List.map_cons, subsetChoiceList, ↓reduceIte, hne, zero_mul,
          Finset.sum_const_zero, zero_add, hpull (g a) 0, ih t ht' 0]
      · have h1 : ∀ c : ℕ, (1 + c = m + 1) ↔ c = m := fun c ↦ by
          rw [Nat.add_comm 1 c]; exact Nat.add_right_cancel_iff
        simp only [List.map_cons, subsetChoiceList, Nat.succ_ne_zero, ↓reduceIte,
          Nat.add_sub_cancel, h1, hpull (g a) (m + 1), hpull (f a) m, ih t ht']

lemma sum_prod_bool_list {k : ℕ} (t : List ℕ) (ht : t.length = k) (f g : ℕ → ℕ) :
    (∑ r : Fin k → Bool, ∏ i : Fin k,
        if r i = false then f (t.getD i.val 0) else g (t.getD i.val 0)) =
      (t.map fun ti ↦ f ti + g ti).prod := by
  induction k generalizing t with
  | zero =>
    obtain rfl : t = [] := List.eq_nil_of_length_eq_zero ht
    have h0 : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ _, fun r _ ↦ Subsingleton.elim r _⟩
    rw [h0, Finset.sum_singleton]; simp
  | succ k ih =>
    cases t with
    | nil => simp only [List.length_nil] at ht; exact absurd ht (by omega)
    | cons a t =>
      have ht' : t.length = k := by simp only [List.length_cons] at ht; omega
      rw [← Equiv.sum_comp (finSuccBoolEquiv k).symm, Fintype.sum_prod_type, Fintype.sum_bool,
        add_comm]
      dsimp only [finSuccBoolEquiv, Equiv.coe_fn_symm_mk]
      simp_rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, ↓reduceIte, Bool.true_eq_false, Fin.val_zero,
        List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ]
      simp_rw [← Finset.mul_sum, ih t ht', List.map_cons, List.prod_cons]; ring

end Papers.arxiv_2410_04860
