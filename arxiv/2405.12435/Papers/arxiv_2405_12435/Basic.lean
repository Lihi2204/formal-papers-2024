module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toufik Mansour, Mark Shattuck, "Avoidance
   of vincular patterns by Catalan words", arXiv:2405.12435 (v2),
   https://arxiv.org/abs/2405.12435. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Motzkin
public import PaperLib.Combinatorics.LatticePath.Motzkin
public import PaperLib.Combinatorics.PermutationPattern.Defs
public import PaperLib.Combinatorics.Words.RunLength
public import Mathlib.Combinatorics.Enumerative.DyckWord

import TauCeti.Combinatorics.Enumerative.DyckWord

/-!
# Catalan Words, Dyck Bijection, and Vincular Pattern Avoidance

This module formalizes Section 1 of Toufik Mansour and Mark Shattuck,
*"Avoidance of vincular patterns by Catalan words"* (`arXiv:2405.12435v2`):

- **Catalan words** (`IsStepWord`, `IsCatalanWord`, `catalanWords n`): sequences `w = w₁ ⋯ wₙ` of
  positive integers (`w : List ℕ`) satisfying `w₁ = 1` and `w_{i+1} ≤ w_i + 1` for
  `1 ≤ i ≤ n - 1` (with `catalanWords 0 = {[]}`).
- **Dyck-path bijection** (`catalanWordToDyckWord`, `dyckWordToCatalanWord`,
  `catalanWordsEquivDyckWord`): the canonical bijection
  `ι : C_n ≃ {d : DyckWord // d.semilength = n}` mapping `w` to the Dyck path whose `j`-th up-step
  ends at height `w_j`, establishing `|C_n| = C_n` (`card_catalanWords_eq_catalan`) and matching
  the final letter of `w` with the terminal `D`-run length of `ι(w)`
  (`terminalDownRun_catalanWordToDyckWord`).
- **Order-isomorphism and pattern avoidance on words** (`IsWordOrderIso`, `IsTripleOrderIso`,
  `ContainsClassical3`, `AvoidsClassical3`, `ContainsVincular12`, `AvoidsVincular12`,
  `ContainsVincular21`, `AvoidsVincular21`, `AvoidsLevels`): faithful pairwise `<`, `>`, and `=`
  order-isomorphism on general words (handling repeated pattern letters such as `1-11`, `2-21`,
  `11-2`, `21-1`), classical 3-letter avoidance, vincular avoidance of types `(1, 2)` (`x-yz`) and
  `(2, 1)` (`xy-z`), and level-free words (`AvoidsLevels`).
- **Avoidance classes and counting sequences** (`catalanAvoid12`, `c12`, `catalanAvoid21`, `c21`,
  `catalanAvoidClassical3`, `cClassical3`, `catalanAvoid12Series`, `catalanAvoid21Series`):
  finite avoidance subsets `C_n(τ)`, their cardinalities `c_n(τ) = |C_n(τ)|`, their ordinary
  generating series `∑_{n ≥ 1} c_n(τ) X^n`, and the trivial full-avoidance identities
  `c_n(2-13) = C_n` and `c_n(13-2) = C_n`.
- **Motzkin paths and Motzkin left-factors** (`card_motzkinPath_zero_zero_eq_motzkin`,
  `motzkinLeftFactor`, `sum_card_motzkinPath_eq_motzkinLeftFactor`, `motzkinLeftFactor_rec`):
  `Fintype.card (MotzkinPath p 0 0) = Nat.motzkin p` and OEIS A005773 (`L_n`), enumerating
  non-negative lattice paths of length `n - 1` from `(0, 0)` using up, level, and down steps,
  together with its convolution recurrence `L_n = M_{n-1} + ∑_{i=1}^{n-1} M_{i-1} L_{n-i}`.

All declarations are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2405_12435.IsCatalanWord`
- `Papers.arxiv_2405_12435.catalanWords`
- `Papers.arxiv_2405_12435.catalanWordsEquivDyckWord`
- `Papers.arxiv_2405_12435.card_catalanWords_eq_catalan`
- `Papers.arxiv_2405_12435.terminalDownRun_catalanWordToDyckWord`
- `Papers.arxiv_2405_12435.IsWordOrderIso`
- `Papers.arxiv_2405_12435.AvoidsVincular12`
- `Papers.arxiv_2405_12435.AvoidsVincular21`
- `Papers.arxiv_2405_12435.catalanAvoid12`
- `Papers.arxiv_2405_12435.catalanAvoid21`
- `Papers.arxiv_2405_12435.c12`
- `Papers.arxiv_2405_12435.c21`
- `Papers.arxiv_2405_12435.c12_213_eq_catalan`
- `Papers.arxiv_2405_12435.c21_132_eq_catalan`
- `Papers.arxiv_2405_12435.card_motzkinPath_zero_zero_eq_motzkin`
- `Papers.arxiv_2405_12435.motzkinLeftFactor`
- `Papers.arxiv_2405_12435.motzkinLeftFactor_rec`

## Source correspondence

- `main.tex`, Section 1 (lines 93–153) and Section 2.1 (line 179):
  - Catalan word definition, `C_4` benchmark, and `|C_n| = C_n` via Dyck bijection `ι` (lines
    101–104): `IsCatalanWord`, `catalanWords`, `catalanWords_four`, `catalanWordsEquivDyckWord`,
    `card_catalanWords_eq_catalan`, `terminalDownRun_catalanWordToDyckWord`.
  - Pattern containment and vincular types `(1, 2)` and `(2, 1)` (lines 95–108):
    `IsWordOrderIso`, `AvoidsClassical3`, `AvoidsVincular12`, `AvoidsVincular21`,
    `catalanAvoid12`, `catalanAvoid21`, `c12`, `c21`, `catalanAvoid12Series`,
    `catalanAvoid21Series`, `benchmark_123411232_avoids_13_2_contains_132`.
  - Trivial cases `2-13` and `13-2` (`\label{tab1}` line 128, `\label{tab2}` line 148, line 113):
    `avoidsVincular12_213`, `c12_213_eq_catalan`, `avoidsVincular21_132`, `c21_132_eq_catalan`.
  - Motzkin numbers `M_n` and Motzkin left-factors `L_n` (line 179, line 515):
    `card_motzkinPath_zero_zero_eq_motzkin`, `motzkinLeftFactor`,
    `sum_card_motzkinPath_eq_motzkinLeftFactor`, `motzkinLeftFactor_rec`.

## Formalization Notes

None in Section 1 (a minor notation typo `\mathcal{A}_n` for `\mathcal{C}_n` on line 103 does not
affect any mathematical statement).
-/

@[expose] public section

namespace Papers.arxiv_2405_12435

open Finset
open scoped PowerSeries

/-! ### Step-bounded positive words and Catalan words -/

/-- Predicate on `List ℕ` asserting that every entry is positive (`1 ≤ x`) and adjacent entries
grow by at most `1` (`w_{i+1} ≤ w_i + 1`). This general growth-restricted class underlies Catalan
words as well as bounded `m`-ary word families. -/
def IsStepWord (w : List ℕ) : Prop :=
  (∀ x ∈ w, 1 ≤ x) ∧ ∀ i : ℕ, (hi : i + 1 < w.length) → w[i + 1] ≤ w[i] + 1

/-- Definitional unfolding of `IsStepWord`. -/
theorem isStepWord_def (w : List ℕ) :
    IsStepWord w ↔ (∀ x ∈ w, 1 ≤ x) ∧ ∀ i : ℕ, (hi : i + 1 < w.length) → w[i + 1] ≤ w[i] + 1 :=
  Iff.rfl

/-- Decidability of `IsStepWord` on concrete words. -/
instance instDecidablePredIsStepWord : DecidablePred IsStepWord := fun w ↦
  decidable_of_iff
    (w.all (fun x ↦ decide (1 ≤ x)) ∧
      (List.range (w.length - 1)).all (fun i ↦
        if hi : i + 1 < w.length then decide (w[i + 1] ≤ w[i] + 1) else true))
    (by
      rw [isStepWord_def]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨?_, ?_⟩
        · intro x hx
          simpa using List.all_eq_true.mp h1 x hx
        · intro i hi
          have hmem : i ∈ List.range (w.length - 1) := List.mem_range.mpr (by omega)
          have hall := List.all_eq_true.mp h2 i hmem
          simpa [hi] using hall
      · rintro ⟨h1, h2⟩
        refine ⟨List.all_eq_true.mpr fun x hx ↦ decide_eq_true (h1 x hx),
          List.all_eq_true.mpr fun i _ ↦ ?_⟩
        split_ifs with hlt
        · exact decide_eq_true (h2 i hlt)
        · rfl)

@[simp]
theorem isStepWord_nil : IsStepWord [] :=
  ⟨by simp, by simp⟩

@[simp, grind =]
theorem isStepWord_singleton {a : ℕ} : IsStepWord [a] ↔ 1 ≤ a := by
  simp [isStepWord_def]

theorem isStepWord_cons_cons {a b : ℕ} {w : List ℕ} :
    IsStepWord (a :: b :: w) ↔ 1 ≤ a ∧ b ≤ a + 1 ∧ IsStepWord (b :: w) := by
  constructor
  · rintro ⟨hpos, hstep⟩
    refine ⟨hpos a List.mem_cons_self, ?_, ⟨fun x hx ↦ hpos x (List.mem_cons_of_mem a hx), ?_⟩⟩
    · simpa using hstep 0 (by simp)
    · intro i hi
      have hi' : (i + 1) + 1 < (a :: b :: w).length := by simpa using hi
      have hs := hstep (i + 1) hi'
      simpa [List.getElem_cons_succ] using hs
  · rintro ⟨ha, hab, hpos, hstep⟩
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ha
      · exact hpos x hx'
    · intro i hi
      cases i with
      | zero => simpa using hab
      | succ j =>
        have hj : j + 1 < (b :: w).length := by simpa using hi
        simpa [List.getElem_cons_succ] using hstep j hj

/-- A **Catalan word** (`w ∈ C_n`) is either the empty word `[]` (for `n = 0`) or a positive
integer word starting with `1` whose adjacent entries satisfy `w_{i+1} ≤ w_i + 1`. -/
def IsCatalanWord (w : List ℕ) : Prop :=
  IsStepWord w ∧ ∀ h : w ≠ [], w.head h = 1

/-- Definitional unfolding of `IsCatalanWord`. -/
theorem isCatalanWord_def (w : List ℕ) :
    IsCatalanWord w ↔ IsStepWord w ∧ ∀ h : w ≠ [], w.head h = 1 :=
  Iff.rfl

/-- Decidability of `IsCatalanWord`. -/
instance instDecidablePredIsCatalanWord : DecidablePred IsCatalanWord := fun w ↦
  match w with
  | [] => isTrue ⟨isStepWord_nil, fun h ↦ (h rfl).elim⟩
  | a :: ws =>
    decidable_of_iff (IsStepWord (a :: ws) ∧ a = 1)
      (by simp [isCatalanWord_def])

@[simp]
theorem isCatalanWord_nil : IsCatalanWord [] :=
  ⟨isStepWord_nil, fun h ↦ (h rfl).elim⟩

@[simp, grind =]
theorem isCatalanWord_singleton {a : ℕ} : IsCatalanWord [a] ↔ a = 1 := by
  simp [isCatalanWord_def]
  omega

theorem isCatalanWord_cons_iff {a : ℕ} {w : List ℕ} :
    IsCatalanWord (a :: w) ↔ a = 1 ∧ IsStepWord (1 :: w) := by
  constructor
  · rintro ⟨hstep, hhead⟩
    have ha : a = 1 := hhead (List.cons_ne_nil a w)
    subst ha
    exact ⟨rfl, hstep⟩
  · rintro ⟨rfl, hstep⟩
    exact ⟨hstep, fun _ ↦ rfl⟩

/-- Every entry `w[i]` of a Catalan word is bounded by `i + 1`. -/
theorem getElem_le_add_one_of_isCatalanWord {w : List ℕ} (hw : IsCatalanWord w)
    (i : ℕ) (hi : i < w.length) : w[i] ≤ i + 1 := by
  induction i with
  | zero =>
    rcases w with _ | ⟨a, ws⟩
    · simp at hi
    · have ha : a = 1 := hw.2 (List.cons_ne_nil a ws)
      simp [ha]
  | succ i ih =>
    have hstep := hw.1.2 i hi
    have hprev := ih (Nat.lt_of_succ_lt hi)
    omega

/-- Every entry of a Catalan word of length `n` lies in `{1, …, n}`. -/
theorem mem_Icc_of_isCatalanWord {w : List ℕ} (hw : IsCatalanWord w) {x : ℕ} (hx : x ∈ w) :
    1 ≤ x ∧ x ≤ w.length := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  exact ⟨hw.1.1 _ (List.getElem_mem hi), (getElem_le_add_one_of_isCatalanWord hw i hi).trans hi⟩

/-- Appending a positive letter `b ≤ w.getLast + 1` to a nonempty Catalan word preserves
`IsCatalanWord`. -/
theorem isCatalanWord_concat_iff {w : List ℕ} (hw_ne : w ≠ []) (b : ℕ) :
    IsCatalanWord (w ++ [b]) ↔ IsCatalanWord w ∧ 1 ≤ b ∧ b ≤ w.getLast hw_ne + 1 := by
  have hlen_pos : 0 < w.length := List.length_pos_iff.mpr hw_ne
  constructor
  · rintro ⟨⟨hpos, hstep⟩, hhead⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · refine ⟨?_, ?_⟩
      · intro x hx
        exact hpos x (List.mem_append_left [b] hx)
      · intro i hi
        have hi' : i + 1 < (w ++ [b]).length := by simp; omega
        have hs := hstep i hi'
        rwa [List.getElem_append_left hi, List.getElem_append_left (Nat.lt_of_succ_lt hi)] at hs
    · intro _
      have h' : w ++ [b] ≠ [] := by simp
      have hh := hhead h'
      rwa [List.head_append_of_ne_nil hw_ne] at hh
    · refine ⟨hpos b (by simp), ?_⟩
      have hi' : (w.length - 1) + 1 < (w ++ [b]).length := by simp; omega
      have hs := hstep (w.length - 1) hi'
      have hlast : w.getLast hw_ne = w[w.length - 1] := List.getLast_eq_getElem hw_ne
      have hidx : (w.length - 1) + 1 = w.length := by omega
      rw [hlast]
      simpa [hidx, List.getElem_append_left (Nat.sub_lt hlen_pos Nat.zero_lt_one)] using hs
  · rintro ⟨⟨⟨hpos, hstep⟩, hhead⟩, hb1, hblast⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with hxw | hxb
      · exact hpos x hxw
      · rcases List.mem_singleton.mp hxb with rfl
        exact hb1
    · intro i hi
      simp only [List.length_append, List.length_singleton] at hi
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hilt | hieq
      · rw [List.getElem_append_left hilt, List.getElem_append_left (Nat.lt_of_succ_lt hilt)]
        exact hstep i hilt
      · have hiw : i < w.length := by omega
        have hlast : w.getLast hw_ne = w[w.length - 1] := List.getLast_eq_getElem hw_ne
        have heq : i = w.length - 1 := by omega
        subst heq
        rw [List.getElem_append_left hiw]
        have hr : (w ++ [b])[w.length - 1 + 1] = b := by
          have hidx : w.length - 1 + 1 = w.length := by omega
          simp [hidx]
        rw [hr, ← hlast]
        exact hblast
    · intro _
      rw [List.head_append_of_ne_nil hw_ne]
      exact hhead hw_ne

/-- Constructive finite set `C_n` of Catalan words of length `n`
(`catalanWords n : Finset (List ℕ)`), built recursively by appending each `b ∈ {1, …, last + 1}` to
words in `C_{n-1}`. -/
def catalanWords : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | 1 => {[1]}
  | n + 2 =>
    (catalanWords (n + 1)).biUnion fun w ↦
      if hw : w = [] then ∅
      else (Finset.Icc 1 (w.getLast hw + 1)).image fun b ↦ w ++ [b]

@[simp, grind =]
theorem catalanWords_zero : catalanWords 0 = {[]} := rfl

@[simp, grind =]
theorem catalanWords_one : catalanWords 1 = {[1]} := rfl

/-- Exact membership characterization: `w ∈ catalanWords n` iff `w` has length `n` and is a
Catalan word. -/
@[simp, grind =]
theorem mem_catalanWords_iff {n : ℕ} {w : List ℕ} :
    w ∈ catalanWords n ↔ w.length = n ∧ IsCatalanWord w := by
  induction n generalizing w with
  | zero =>
    simp only [catalanWords_zero, Finset.mem_singleton, List.length_eq_zero_iff]
    exact ⟨fun h ↦ ⟨h, h ▸ isCatalanWord_nil⟩, fun ⟨h, _⟩ ↦ h⟩
  | succ n ih =>
    cases n with
    | zero =>
      rw [catalanWords_one, Finset.mem_singleton]
      constructor
      · rintro rfl
        exact ⟨rfl, by simp⟩
      · rintro ⟨hlen, hcat⟩
        rcases w with _ | ⟨a, _ | ⟨b, ws⟩⟩
        · simp at hlen
        · simp only [isCatalanWord_singleton] at hcat
          subst hcat; rfl
        · simp at hlen
    | succ m =>
      rw [catalanWords, Finset.mem_biUnion]
      constructor
      · rintro ⟨u, hu, hw⟩
        obtain ⟨hu_len, hu_cat⟩ := ih.mp hu
        have hu_ne : u ≠ [] := by intro h; simp [h] at hu_len
        split_ifs at hw with hnil
        · exact (hu_ne hnil).elim
        · simp only [Finset.mem_image, Finset.mem_Icc] at hw
          obtain ⟨b, ⟨hb1, hb2⟩, rfl⟩ := hw
          exact ⟨by simp [hu_len], (isCatalanWord_concat_iff hu_ne b).mpr ⟨hu_cat, hb1, hb2⟩⟩
      · rintro ⟨hlen, hcat⟩
        have hw_ne : w ≠ [] := by intro h; simp [h] at hlen
        set u := w.dropLast
        set b := w.getLast hw_ne
        have hsplit : u ++ [b] = w := List.dropLast_append_getLast hw_ne
        have hu_len : u.length = m + 1 := by
          have hdl : u.length = w.length - 1 := @List.length_dropLast _ w
          omega
        have hu_ne : u ≠ [] := by intro h; simp [h] at hu_len
        rw [← hsplit] at hcat
        obtain ⟨hu_cat, hb1, hb2⟩ := (isCatalanWord_concat_iff hu_ne b).mp hcat
        refine ⟨u, ih.mpr ⟨hu_len, hu_cat⟩, ?_⟩
        split_ifs with hnil
        · exact (hu_ne hnil).elim
        · simp only [Finset.mem_image, Finset.mem_Icc]
          exact ⟨b, ⟨hb1, hb2⟩, hsplit⟩

/-- Enumeration of the 14 Catalan words of length `4`. -/
theorem catalanWords_four :
    catalanWords 4 =
      {[1, 1, 1, 1], [1, 1, 2, 1], [1, 2, 1, 1], [1, 2, 2, 1], [1, 2, 3, 1],
       [1, 1, 1, 2], [1, 1, 2, 2], [1, 2, 1, 2], [1, 2, 2, 2], [1, 2, 3, 2],
       [1, 1, 2, 3], [1, 2, 2, 3], [1, 2, 3, 3], [1, 2, 3, 4]} := by
  decide

/-! ### Bijection `ι` between Catalan words and Dyck paths, and `|C_n| = C_n` -/

/-- Auxiliary step list constructing `ι(w)` from a Catalan word: at current height `h`, reaching
next up-step target height `x` emits `(h + 1 - x)` down-steps followed by one up-step `U`. -/
def catalanStepsAux : ℕ → List ℕ → List DyckStep
  | h, [] => List.replicate h DyckStep.D
  | h, x :: xs => List.replicate (h + 1 - x) DyckStep.D ++ (DyckStep.U :: catalanStepsAux x xs)

/-- Inverse height-extraction pass scanning a list of `DyckStep`s from current height `h` and
recording the ending height `h + 1` of each `U` step. -/
def dyckHeightsAux : ℕ → List DyckStep → List ℕ
  | _, [] => []
  | h, DyckStep.U :: ss => (h + 1) :: dyckHeightsAux (h + 1) ss
  | h, DyckStep.D :: ss => dyckHeightsAux (h - 1) ss

private lemma count_U_replicate_D (n : ℕ) : (List.replicate n DyckStep.D).count DyckStep.U = 0 := by
  simp [List.count_replicate, show DyckStep.D ≠ DyckStep.U by decide]

private lemma count_D_replicate_D (n : ℕ) : (List.replicate n DyckStep.D).count DyckStep.D = n := by
  simp

private lemma count_U_catalanStepsAux (h : ℕ) (w : List ℕ) :
    (catalanStepsAux h w).count DyckStep.U = w.length := by
  induction w generalizing h with
  | nil => simp [catalanStepsAux, count_U_replicate_D]
  | cons x xs ih => simp [catalanStepsAux, count_U_replicate_D, ih x]

private lemma stepTail_props {x : ℕ} {xs : List ℕ}
    (hpos : ∀ y ∈ x :: xs, 1 ≤ y)
    (hstep : ∀ i : ℕ, (hi : i + 1 < (x :: xs).length) → (x :: xs)[i + 1] ≤ (x :: xs)[i] + 1) :
    (∀ y ∈ xs, 1 ≤ y) ∧
      (∀ h_ne : xs ≠ [], xs.head h_ne ≤ x + 1) ∧
      (∀ i : ℕ, (hi : i + 1 < xs.length) → xs[i + 1] ≤ xs[i] + 1) :=
  ⟨fun y hy ↦ hpos y (List.mem_cons_of_mem x hy),
    fun hne ↦ by
      rcases xs with _ | ⟨y, ys⟩
      · exact (hne rfl).elim
      · simpa using hstep 0 (by simp),
    fun i hi ↦ by
      have hi' : (i + 1) + 1 < (x :: xs).length := by simpa using hi
      simpa [List.getElem_cons_succ] using hstep (i + 1) hi'⟩

private lemma count_D_catalanStepsAux :
    ∀ {h : ℕ} {w : List ℕ},
      (∀ y ∈ w, 1 ≤ y) →
      (∀ h_ne : w ≠ [], w.head h_ne ≤ h + 1) →
      (∀ i : ℕ, (hi : i + 1 < w.length) → w[i + 1] ≤ w[i] + 1) →
      (catalanStepsAux h w).count DyckStep.D = h + w.length
  | h, [], _, _, _ => by simp [catalanStepsAux]
  | h, x :: xs, hpos, hhead, hstep => by
    have hx1 : 1 ≤ x := hpos x List.mem_cons_self
    have hxh : x ≤ h + 1 := hhead (List.cons_ne_nil x xs)
    obtain ⟨hpos', hhead', hstep'⟩ := stepTail_props hpos hstep
    have ih := count_D_catalanStepsAux hpos' hhead' hstep'
    have hc : (catalanStepsAux h (x :: xs)).count DyckStep.D =
        (h + 1 - x) + (catalanStepsAux x xs).count DyckStep.D := by
      simp [catalanStepsAux, show DyckStep.U ≠ DyckStep.D by decide]
    rw [hc, ih, List.length_cons]
    omega

private lemma prefix_balance_catalanStepsAux :
    ∀ {h : ℕ} {w : List ℕ},
      (∀ y ∈ w, 1 ≤ y) →
      (∀ h_ne : w ≠ [], w.head h_ne ≤ h + 1) →
      (∀ i : ℕ, (hi : i + 1 < w.length) → w[i + 1] ≤ w[i] + 1) →
      ∀ k : ℕ, ((catalanStepsAux h w).take k).count DyckStep.D ≤
        h + ((catalanStepsAux h w).take k).count DyckStep.U
  | h, [], _, _, _, k => by
    have hc : ((catalanStepsAux h []).take k).count DyckStep.D = min k h := by
      simp [catalanStepsAux]
    rw [hc]
    omega
  | h, x :: xs, hpos, hhead, hstep, k => by
    have hx1 : 1 ≤ x := hpos x List.mem_cons_self
    have hxh : x ≤ h + 1 := hhead (List.cons_ne_nil x xs)
    set d := h + 1 - x
    simp only [catalanStepsAux]
    by_cases hk : k ≤ d
    · rw [List.take_append_of_le_length (by simp [d, hk]), List.take_replicate,
        min_eq_left hk, count_D_replicate_D, count_U_replicate_D]
      omega
    · push Not at hk
      obtain ⟨m, rfl⟩ : ∃ m, k = d + 1 + m := ⟨k - d - 1, by omega⟩
      have htake :
          (List.replicate d DyckStep.D ++ (DyckStep.U :: catalanStepsAux x xs)).take (d + 1 + m) =
            List.replicate d DyckStep.D ++ (DyckStep.U :: (catalanStepsAux x xs).take m) := by
        rw [show d + 1 + m = d + (m + 1) by omega, List.take_append]
        simp
      rw [htake]
      obtain ⟨hpos', hhead', hstep'⟩ := stepTail_props hpos hstep
      have ih := prefix_balance_catalanStepsAux hpos' hhead' hstep' m
      have hcD :
          (List.replicate d DyckStep.D ++ (DyckStep.U :: (catalanStepsAux x xs).take m)).count
            DyckStep.D = d + ((catalanStepsAux x xs).take m).count DyckStep.D := by
        simp [show DyckStep.U ≠ DyckStep.D by decide]
      have hcU :
          (List.replicate d DyckStep.D ++ (DyckStep.U :: (catalanStepsAux x xs).take m)).count
            DyckStep.U = ((catalanStepsAux x xs).take m).count DyckStep.U + 1 := by
        simp [count_U_replicate_D]
      rw [hcD, hcU]
      omega

private lemma dyckHeightsAux_replicate_D :
    ∀ (d cur : ℕ) (rest : List DyckStep), d ≤ cur →
      dyckHeightsAux cur (List.replicate d DyckStep.D ++ rest) = dyckHeightsAux (cur - d) rest
  | 0, cur, rest, _ => by simp
  | d + 1, cur, rest, hd => by
    rw [List.replicate_succ, List.cons_append, dyckHeightsAux,
      dyckHeightsAux_replicate_D d (cur - 1) rest (by omega)]
    congr 1
    omega

private lemma dyckHeightsAux_catalanStepsAux :
    ∀ {h : ℕ} {w : List ℕ},
      (∀ y ∈ w, 1 ≤ y) →
      (∀ h_ne : w ≠ [], w.head h_ne ≤ h + 1) →
      (∀ i : ℕ, (hi : i + 1 < w.length) → w[i + 1] ≤ w[i] + 1) →
      dyckHeightsAux h (catalanStepsAux h w) = w
  | h, [], _, _, _ => by
    have hrep := dyckHeightsAux_replicate_D h h [] (le_refl h)
    simpa [catalanStepsAux, dyckHeightsAux] using hrep
  | h, x :: xs, hpos, hhead, hstep => by
    have hx1 : 1 ≤ x := hpos x List.mem_cons_self
    have hxh : x ≤ h + 1 := hhead (List.cons_ne_nil x xs)
    obtain ⟨hpos', hhead', hstep'⟩ := stepTail_props hpos hstep
    simp only [catalanStepsAux]
    rw [dyckHeightsAux_replicate_D (h + 1 - x) h _ (by omega),
      show h - (h + 1 - x) = x - 1 by omega, dyckHeightsAux, show x - 1 + 1 = x by omega]
    congr 1
    exact dyckHeightsAux_catalanStepsAux hpos' hhead' hstep'

/-- Forward map `ι : C_n → D_n` sending a Catalan word `w` (satisfying `IsCatalanWord w`) to the
Dyck word whose `j`-th `U` step ends at height `w_j`. -/
def catalanWordToDyckWord (w : List ℕ) (hw : IsCatalanWord w) : DyckWord where
  toList := catalanStepsAux 0 w
  count_U_eq_count_D := by
    rw [count_U_catalanStepsAux, count_D_catalanStepsAux (h := 0) hw.1.1
      (fun hne ↦ by rw [hw.2 hne]) hw.1.2, zero_add]
  count_D_le_count_U i := by
    simpa using prefix_balance_catalanStepsAux (h := 0) hw.1.1
      (fun hne ↦ by rw [hw.2 hne]) hw.1.2 i

/-- Semilength of `catalanWordToDyckWord w hw` equals `w.length`. -/
@[simp, grind =]
theorem semilength_catalanWordToDyckWord (w : List ℕ) (hw : IsCatalanWord w) :
    (catalanWordToDyckWord w hw).semilength = w.length := by
  rw [DyckWord.semilength, catalanWordToDyckWord]
  have hlen := List.count_U_add_count_D (catalanStepsAux 0 w)
  have hU := count_U_catalanStepsAux 0 w
  have hD := count_D_catalanStepsAux (h := 0) hw.1.1 (fun hne ↦ by rw [hw.2 hne]) hw.1.2
  omega

/-- Inverse map `ι⁻¹ : D_n → C_n` extracting the sequence of ending heights of the `U` steps of a
`DyckWord`. -/
def dyckWordToCatalanWord (d : DyckWord) : List ℕ :=
  dyckHeightsAux 0 d.toList

private lemma dyckHeightsAux_props :
    ∀ (s : List DyckStep) (h : ℕ),
      (∀ k : ℕ, (s.take k).count DyckStep.D ≤ h + (s.take k).count DyckStep.U) →
      (dyckHeightsAux h s).length = s.count DyckStep.U ∧
      (∀ y ∈ dyckHeightsAux h s, 1 ≤ y) ∧
      (∀ hne : dyckHeightsAux h s ≠ [], (dyckHeightsAux h s).head hne ≤ h + 1) ∧
      (∀ i : ℕ, (hi : i + 1 < (dyckHeightsAux h s).length) →
        (dyckHeightsAux h s)[i + 1] ≤ (dyckHeightsAux h s)[i] + 1) ∧
      (s.count DyckStep.D = h + s.count DyckStep.U →
        catalanStepsAux h (dyckHeightsAux h s) = s)
  | [], h, _ => by
    refine ⟨by simp [dyckHeightsAux], by simp [dyckHeightsAux], by simp [dyckHeightsAux],
      by simp [dyckHeightsAux], fun hbal ↦ ?_⟩
    simp only [List.count_nil, add_zero] at hbal
    subst hbal
    rfl
  | DyckStep.U :: ss, h, hpref => by
    have hpref' : ∀ k : ℕ,
        (ss.take k).count DyckStep.D ≤ (h + 1) + (ss.take k).count DyckStep.U := by
      intro k
      have hk := hpref (k + 1)
      have hcD : ((DyckStep.U :: ss).take (k + 1)).count DyckStep.D =
          (ss.take k).count DyckStep.D := by simp
      have hcU : ((DyckStep.U :: ss).take (k + 1)).count DyckStep.U =
          (ss.take k).count DyckStep.U + 1 := by simp
      rw [hcD, hcU] at hk
      omega
    obtain ⟨hlen, hpos, hhead, hstep, hrec⟩ := dyckHeightsAux_props ss (h + 1) hpref'
    refine ⟨by simp [dyckHeightsAux, hlen], ?_, ?_, ?_, ?_⟩
    · intro y hy
      simp only [dyckHeightsAux, List.mem_cons] at hy
      rcases hy with rfl | hy'
      · omega
      · exact hpos y hy'
    · intro _
      simp [dyckHeightsAux]
    · intro i hi
      simp only [dyckHeightsAux, List.length_cons] at hi
      cases i with
      | zero =>
        rcases hxs : dyckHeightsAux (h + 1) ss with _ | ⟨z, zs⟩
        · simp [hxs] at hi
        · have hz : z ≤ (h + 1) + 1 := by
            have hh := hhead (by simp [hxs])
            simpa [hxs] using hh
          simpa [dyckHeightsAux, hxs] using hz
      | succ j =>
        simpa [dyckHeightsAux] using hstep j (by simpa using hi)
    · intro hbal
      have hcD : (DyckStep.U :: ss).count DyckStep.D = ss.count DyckStep.D := by simp
      have hcU : (DyckStep.U :: ss).count DyckStep.U = ss.count DyckStep.U + 1 := by simp
      rw [hcD, hcU] at hbal
      have hss := hrec (by omega)
      simp [dyckHeightsAux, catalanStepsAux, hss]
  | DyckStep.D :: ss, h, hpref => by
    have hh_pos : 1 ≤ h := by
      have hk := hpref 1
      simp at hk
      omega
    have hpref' : ∀ k : ℕ,
        (ss.take k).count DyckStep.D ≤ (h - 1) + (ss.take k).count DyckStep.U := by
      intro k
      have hk := hpref (k + 1)
      have hcD : ((DyckStep.D :: ss).take (k + 1)).count DyckStep.D =
          (ss.take k).count DyckStep.D + 1 := by simp
      have hcU : ((DyckStep.D :: ss).take (k + 1)).count DyckStep.U =
          (ss.take k).count DyckStep.U := by simp
      rw [hcD, hcU] at hk
      omega
    obtain ⟨hlen, hpos, hhead, hstep, hrec⟩ := dyckHeightsAux_props ss (h - 1) hpref'
    refine ⟨by simp [dyckHeightsAux, hlen], hpos, ?_, hstep, ?_⟩
    · intro hne
      have hh := hhead hne
      simp only [dyckHeightsAux]
      omega
    · intro hbal
      have hcD : (DyckStep.D :: ss).count DyckStep.D = ss.count DyckStep.D + 1 := by simp
      have hcU : (DyckStep.D :: ss).count DyckStep.U = ss.count DyckStep.U := by simp
      rw [hcD, hcU] at hbal
      have hss := hrec (by omega)
      simp only [dyckHeightsAux]
      rcases hxs : dyckHeightsAux (h - 1) ss with _ | ⟨z, zs⟩
      · rw [hxs] at hss
        simp only [catalanStepsAux] at hss ⊢
        rw [← hss, ← List.replicate_succ]
        congr 1
        omega
      · have hz1 : 1 ≤ z := hpos z (by simp [hxs])
        have hzh : z ≤ h := by
          have hh := hhead (by simp [hxs])
          have hh' : z ≤ h - 1 + 1 := by simpa [hxs] using hh
          omega
        rw [hxs] at hss
        simp only [catalanStepsAux] at hss ⊢
        rw [show h + 1 - z = (h - 1 + 1 - z) + 1 by omega, List.replicate_succ, List.cons_append,
          hss]

theorem length_dyckWordToCatalanWord (d : DyckWord) :
    (dyckWordToCatalanWord d).length = d.semilength := by
  obtain ⟨hlen, _, _, _, _⟩ := dyckHeightsAux_props d.toList 0 (by
    intro k; simpa using d.count_D_le_count_U k)
  rw [dyckWordToCatalanWord, hlen, DyckWord.semilength]

theorem isCatalanWord_dyckWordToCatalanWord (d : DyckWord) :
    IsCatalanWord (dyckWordToCatalanWord d) := by
  obtain ⟨_, hpos, hhead, hstep, _⟩ := dyckHeightsAux_props d.toList 0 (by
    intro k; simpa using d.count_D_le_count_U k)
  refine ⟨⟨hpos, hstep⟩, fun hne ↦ ?_⟩
  have h1 : 1 ≤ (dyckWordToCatalanWord d).head hne := hpos _ (List.head_mem hne)
  have h2 : (dyckWordToCatalanWord d).head hne ≤ 1 := hhead hne
  omega

@[simp, grind =]
theorem dyckWordToCatalanWord_catalanWordToDyckWord (w : List ℕ) (hw : IsCatalanWord w) :
    dyckWordToCatalanWord (catalanWordToDyckWord w hw) = w :=
  dyckHeightsAux_catalanStepsAux (h := 0) hw.1.1 (fun hne ↦ by rw [hw.2 hne]) hw.1.2

@[simp, grind =]
theorem catalanWordToDyckWord_dyckWordToCatalanWord (d : DyckWord) :
    catalanWordToDyckWord (dyckWordToCatalanWord d)
      (isCatalanWord_dyckWordToCatalanWord d) = d := by
  obtain ⟨_, _, _, _, hrec⟩ := dyckHeightsAux_props d.toList 0 (by
    intro k; simpa using d.count_D_le_count_U k)
  ext1
  change catalanStepsAux 0 (dyckHeightsAux 0 d.toList) = d.toList
  exact hrec (by simpa using d.count_U_eq_count_D.symm)

/-- The canonical bijection `ι : C_n ≃ {d : DyckWord // d.semilength = n}` between Catalan words
of length `n` and Dyck paths of semilength `n`. -/
def catalanWordsEquivDyckWord (n : ℕ) :
    {w : List ℕ // w ∈ catalanWords n} ≃ {d : DyckWord // d.semilength = n} where
  toFun w := ⟨catalanWordToDyckWord w.1 (mem_catalanWords_iff.mp w.2).2,
    by rw [semilength_catalanWordToDyckWord, (mem_catalanWords_iff.mp w.2).1]⟩
  invFun d := ⟨dyckWordToCatalanWord d.1,
    mem_catalanWords_iff.mpr ⟨by rw [length_dyckWordToCatalanWord, d.2],
      isCatalanWord_dyckWordToCatalanWord d.1⟩⟩
  left_inv w := by
    ext1
    exact dyckWordToCatalanWord_catalanWordToDyckWord w.1 (mem_catalanWords_iff.mp w.2).2
  right_inv d := by
    ext1
    exact catalanWordToDyckWord_dyckWordToCatalanWord d.1

/-- The number of Catalan words of length `n` equals the `n`-th Catalan number `catalan n`
(`|C_n| = C_n` for all `n ≥ 0`). -/
@[simp]
theorem card_catalanWords_eq_catalan (n : ℕ) :
    (catalanWords n).card = catalan n := by
  rw [← Fintype.card_coe, Fintype.card_congr (catalanWordsEquivDyckWord n),
    DyckWord.card_dyckWord_semilength_eq_catalan]

/-- Length of the terminal run of `D` steps of a `DyckWord` (`leadingRun D` on the reversed step
list). -/
def terminalDownRun (d : DyckWord) : ℕ :=
  List.leadingRun DyckStep.D d.toList.reverse

private lemma leadingRun_append_of_mem_U {u v : List DyckStep} (hu : DyckStep.U ∈ u) :
    List.leadingRun DyckStep.D (u ++ v) = List.leadingRun DyckStep.D u := by
  induction u with
  | nil => simp at hu
  | cons s us ih =>
    cases s with
    | U => simp
    | D =>
      have hu' : DyckStep.U ∈ us := by simpa using hu
      simp [ih hu']

private lemma leadingRun_reverse_catalanStepsAux :
    ∀ (h : ℕ) (w : List ℕ) (hne : w ≠ []),
      List.leadingRun DyckStep.D (catalanStepsAux h w).reverse = w.getLast hne
  | h, [x], _ => by
    have hrev : (catalanStepsAux h [x]).reverse =
        List.replicate x DyckStep.D ++ (DyckStep.U :: List.replicate (h + 1 - x) DyckStep.D) := by
      simp [catalanStepsAux, List.reverse_append]
    have hrep : ∀ k : ℕ,
        List.leadingRun DyckStep.D
            (List.replicate k DyckStep.D ++
              (DyckStep.U :: List.replicate (h + 1 - x) DyckStep.D)) = k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => simp [List.replicate_succ, ih]
    rw [hrev, hrep x]
    rfl
  | h, x :: y :: ys, _ => by
    have ih := leadingRun_reverse_catalanStepsAux x (y :: ys) (List.cons_ne_nil y ys)
    have hrev : (catalanStepsAux h (x :: y :: ys)).reverse =
        (catalanStepsAux x (y :: ys)).reverse ++
          (DyckStep.U :: (List.replicate (h + 1 - x) DyckStep.D).reverse) := by
      simp [catalanStepsAux, List.reverse_append]
    have hmemU : DyckStep.U ∈ (catalanStepsAux x (y :: ys)).reverse := by
      simp [catalanStepsAux]
    rw [hrev, leadingRun_append_of_mem_U hmemU, ih]
    simp

/-- Under the bijection `ι`, the final letter of a nonempty Catalan word `w` equals the length of
the terminal run of `D` steps in `ι(w)`. -/
theorem terminalDownRun_catalanWordToDyckWord {w : List ℕ} (hw : IsCatalanWord w) (hne : w ≠ []) :
    terminalDownRun (catalanWordToDyckWord w hw) = w.getLast hne :=
  leadingRun_reverse_catalanStepsAux 0 w hne

/-! ### Order-isomorphism on general words and vincular pattern avoidance -/

/-- Pairwise order-isomorphism between two sequences `u, v : Fin m → ℕ` preserving `<`, `>`, and
`=`. Checking `∀ i j, u i < u j ↔ v i < v j` in both directions over `ℕ` enforces equality
preservation `u i = u j ↔ v i = v j` as well. -/
def IsWordOrderIso {m : ℕ} (u v : Fin m → ℕ) : Prop :=
  IsOrderIsomorphic u v

theorem isWordOrderIso_iff {m : ℕ} {u v : Fin m → ℕ} :
    IsWordOrderIso u v ↔ ∀ i j : Fin m, u i < u j ↔ v i < v j :=
  Iff.rfl

/-- Over `ℕ`, `IsWordOrderIso u v` preserves equality `u i = u j ↔ v i = v j` as well as `<` and
`>` (critical for repeated-letter patterns such as `1-11`, `2-21`, `11-2`, `21-1`). -/
theorem IsWordOrderIso.eq_iff {m : ℕ} {u v : Fin m → ℕ} (h : IsWordOrderIso u v) (i j : Fin m) :
    u i = u j ↔ v i = v j := by
  have h1 := h i j
  have h2 := h j i
  omega

/-- Over a 3-element tuple `(x, y, z)` vs `(p₁, p₂, p₃)`, pairwise `<` equivalence reduces to
comparing all 6 ordered index pairs (equivalently both `<` and `=` on the 3 unordered pairs). -/
def IsTripleOrderIso (x y z p₁ p₂ p₃ : ℕ) : Prop :=
  (x < y ↔ p₁ < p₂) ∧ (y < x ↔ p₂ < p₁) ∧
  (x < z ↔ p₁ < p₃) ∧ (z < x ↔ p₃ < p₁) ∧
  (y < z ↔ p₂ < p₃) ∧ (z < y ↔ p₃ < p₂)

instance instDecidableIsTripleOrderIso (x y z p₁ p₂ p₃ : ℕ) :
    Decidable (IsTripleOrderIso x y z p₁ p₂ p₃) := by
  unfold IsTripleOrderIso
  infer_instance

/-- `IsTripleOrderIso` agrees exactly with `IsWordOrderIso ![x, y, z] ![p₁, p₂, p₃]`. -/
theorem isTripleOrderIso_iff_isWordOrderIso (x y z p₁ p₂ p₃ : ℕ) :
    IsTripleOrderIso x y z p₁ p₂ p₃ ↔ IsWordOrderIso ![x, y, z] ![p₁, p₂, p₃] := by
  constructor
  · rintro ⟨h01, h10, h02, h20, h12, h21⟩ i j
    fin_cases i <;> fin_cases j <;> simp_all
  · intro h
    exact ⟨h 0 1, h 1 0, h 0 2, h 2 0, h 1 2, h 2 1⟩

theorem IsTripleOrderIso.eq_first_second {x y z p₁ p₂ p₃ : ℕ}
    (h : IsTripleOrderIso x y z p₁ p₂ p₃) :
    x = y ↔ p₁ = p₂ := by
  obtain ⟨h01, h10, _, _, _, _⟩ := h
  omega

theorem IsTripleOrderIso.eq_first_third {x y z p₁ p₂ p₃ : ℕ}
    (h : IsTripleOrderIso x y z p₁ p₂ p₃) :
    x = z ↔ p₁ = p₃ := by
  obtain ⟨_, _, h02, h20, _, _⟩ := h
  omega

theorem IsTripleOrderIso.eq_second_third {x y z p₁ p₂ p₃ : ℕ}
    (h : IsTripleOrderIso x y z p₁ p₂ p₃) :
    y = z ↔ p₂ = p₃ := by
  obtain ⟨_, _, _, _, h12, h21⟩ := h
  omega

/-- Containment of a classical 3-letter pattern `p₁-p₂-p₃` in `w : List ℕ`: there exist indices
`i < j < k < w.length` such that `(w[i], w[j], w[k])` is order-isomorphic to `(p₁, p₂, p₃)`. -/
def ContainsClassical3 (p₁ p₂ p₃ : ℕ) (w : List ℕ) : Prop :=
  ∃ (i j k : ℕ) (_ : i < j) (_ : j < k) (hk : k < w.length),
    IsTripleOrderIso
      (w[i]'(Nat.lt_trans (Nat.lt_trans ‹i < j› ‹j < k›) hk))
      (w[j]'(Nat.lt_trans ‹j < k› hk))
      (w[k]'hk) p₁ p₂ p₃

/-- Avoidance of a classical 3-letter pattern `p₁-p₂-p₃` by `w : List ℕ`. -/
def AvoidsClassical3 (p₁ p₂ p₃ : ℕ) (w : List ℕ) : Prop :=
  ¬ ContainsClassical3 p₁ p₂ p₃ w

/-- Containment of a vincular pattern `p₁-p₂p₃` of type `(1, 2)` in `w : List ℕ`: there exist
indices `i < j` with `j + 1 < w.length` such that `(w[i], w[j], w[j + 1])` is order-isomorphic to
`(p₁, p₂, p₃)`. -/
def ContainsVincular12 (p₁ p₂ p₃ : ℕ) (w : List ℕ) : Prop :=
  ∃ (i j : ℕ) (_ : i < j) (hj : j + 1 < w.length),
    IsTripleOrderIso
      (w[i]'(Nat.lt_trans ‹i < j› (Nat.lt_of_succ_lt hj)))
      (w[j]'(Nat.lt_of_succ_lt hj))
      (w[j + 1]'hj) p₁ p₂ p₃

/-- Avoidance of a vincular pattern `p₁-p₂p₃` of type `(1, 2)` by `w : List ℕ`. -/
def AvoidsVincular12 (p₁ p₂ p₃ : ℕ) (w : List ℕ) : Prop :=
  ¬ ContainsVincular12 p₁ p₂ p₃ w

/-- Containment of a vincular pattern `p₁p₂-p₃` of type `(2, 1)` in `w : List ℕ`: there exist
indices `i` and `k` with `i + 1 < k` and `k < w.length` such that `(w[i], w[i + 1], w[k])` is
order-isomorphic to `(p₁, p₂, p₃)`. -/
def ContainsVincular21 (p₁ p₂ p₃ : ℕ) (w : List ℕ) : Prop :=
  ∃ (i k : ℕ) (_ : i + 1 < k) (hk : k < w.length),
    IsTripleOrderIso
      (w[i]'(Nat.lt_trans (Nat.lt_of_succ_lt ‹i + 1 < k›) hk))
      (w[i + 1]'(Nat.lt_trans ‹i + 1 < k› hk))
      (w[k]'hk) p₁ p₂ p₃

/-- Avoidance of a vincular pattern `p₁p₂-p₃` of type `(2, 1)` by `w : List ℕ`. -/
def AvoidsVincular21 (p₁ p₂ p₃ : ℕ) (w : List ℕ) : Prop :=
  ¬ ContainsVincular21 p₁ p₂ p₃ w

/-- Level-free predicate (`AvoidsLevels w`, avoiding the consecutive subword `11`, i.e. containing
no two equal adjacent entries `w[i] = w[i + 1]`). -/
def AvoidsLevels (w : List ℕ) : Prop :=
  ∀ i : ℕ, (hi : i + 1 < w.length) → w[i] ≠ w[i + 1]

@[simp]
theorem avoidsLevels_nil : AvoidsLevels [] := by simp [AvoidsLevels]

@[simp]
theorem avoidsLevels_singleton (a : ℕ) : AvoidsLevels [a] := by simp [AvoidsLevels]

theorem avoidsLevels_cons_cons {a b : ℕ} {w : List ℕ} :
    AvoidsLevels (a :: b :: w) ↔ a ≠ b ∧ AvoidsLevels (b :: w) := by
  constructor
  · intro h
    refine ⟨by simpa using h 0 (by simp), fun i hi ↦ ?_⟩
    have hi' : (i + 1) + 1 < (a :: b :: w).length := by simpa using hi
    have hstep := h (i + 1) hi'
    simpa [List.getElem_cons_succ] using hstep
  · rintro ⟨hab, hw⟩ i hi
    cases i with
    | zero => simpa using hab
    | succ j => exact hw j (by simpa using hi)

instance instDecidableAvoidsLevels : DecidablePred AvoidsLevels := fun w ↦
  decidable_of_iff
    ((List.range (w.length - 1)).all fun i ↦
      if hi : i + 1 < w.length then decide (w[i] ≠ w[i + 1]) else true)
    (by
      simp only [AvoidsLevels]
      constructor
      · intro hall i hi
        have hm : i ∈ List.range (w.length - 1) := List.mem_range.mpr (by omega)
        have h := List.all_eq_true.mp hall i hm
        simpa [hi] using h
      · intro h
        refine List.all_eq_true.mpr fun i _ ↦ ?_
        split_ifs with hi
        · exact decide_eq_true (h i hi)
        · rfl)

instance instDecidableContainsVincular12 (p₁ p₂ p₃ : ℕ) :
    DecidablePred (ContainsVincular12 p₁ p₂ p₃) := fun w ↦
  decidable_of_iff
    ((List.finRange w.length).any fun k ↦
      (List.finRange w.length).any fun j ↦
        (List.finRange w.length).any fun i ↦
          decide (i.1 < j.1 ∧ k.1 = j.1 + 1 ∧ IsTripleOrderIso w[i.1] w[j.1] w[k.1] p₁ p₂ p₃))
    (by
      simp only [ContainsVincular12, List.any_eq_true, List.mem_finRange, decide_eq_true_eq,
        true_and]
      constructor
      · rintro ⟨⟨k, hk⟩, ⟨j, hj⟩, ⟨i, hi⟩, hij, rfl, hiso⟩
        exact ⟨i, j, hij, hk, hiso⟩
      · rintro ⟨i, j, hij, hj, hiso⟩
        exact ⟨⟨j + 1, hj⟩, ⟨j, Nat.lt_of_succ_lt hj⟩,
          ⟨i, Nat.lt_trans hij (Nat.lt_of_succ_lt hj)⟩, hij, rfl, hiso⟩)

instance instDecidableAvoidsVincular12 (p₁ p₂ p₃ : ℕ) :
    DecidablePred (AvoidsVincular12 p₁ p₂ p₃) := fun w ↦
  inferInstanceAs (Decidable (¬ ContainsVincular12 p₁ p₂ p₃ w))

instance instDecidableContainsVincular21 (p₁ p₂ p₃ : ℕ) :
    DecidablePred (ContainsVincular21 p₁ p₂ p₃) := fun w ↦
  decidable_of_iff
    ((List.finRange w.length).any fun k ↦
      (List.finRange w.length).any fun j ↦
        (List.finRange w.length).any fun i ↦
          decide (j.1 = i.1 + 1 ∧ i.1 + 1 < k.1 ∧
            IsTripleOrderIso w[i.1] w[j.1] w[k.1] p₁ p₂ p₃))
    (by
      simp only [ContainsVincular21, List.any_eq_true, List.mem_finRange, decide_eq_true_eq,
        true_and]
      constructor
      · rintro ⟨⟨k, hk⟩, ⟨j, hj⟩, ⟨i, hi⟩, rfl, hik, hiso⟩
        exact ⟨i, k, hik, hk, hiso⟩
      · rintro ⟨i, k, hik, hk, hiso⟩
        exact ⟨⟨k, hk⟩, ⟨i + 1, Nat.lt_trans hik hk⟩,
          ⟨i, Nat.lt_trans (Nat.lt_of_succ_lt hik) hk⟩, rfl, hik, hiso⟩)

instance instDecidableAvoidsVincular21 (p₁ p₂ p₃ : ℕ) :
    DecidablePred (AvoidsVincular21 p₁ p₂ p₃) := fun w ↦
  inferInstanceAs (Decidable (¬ ContainsVincular21 p₁ p₂ p₃ w))

instance instDecidableContainsClassical3 (p₁ p₂ p₃ : ℕ) :
    DecidablePred (ContainsClassical3 p₁ p₂ p₃) := fun w ↦
  decidable_of_iff
    ((List.finRange w.length).any fun k ↦
      (List.finRange w.length).any fun j ↦
        (List.finRange w.length).any fun i ↦
          decide (i.1 < j.1 ∧ j.1 < k.1 ∧ IsTripleOrderIso w[i.1] w[j.1] w[k.1] p₁ p₂ p₃))
    (by
      simp only [ContainsClassical3, List.any_eq_true, List.mem_finRange, decide_eq_true_eq,
        true_and]
      constructor
      · rintro ⟨⟨k, hk⟩, ⟨j, hj⟩, ⟨i, hi⟩, hij, hjk, hiso⟩
        exact ⟨i, j, k, hij, hjk, hk, hiso⟩
      · rintro ⟨i, j, k, hij, hjk, hk, hiso⟩
        exact ⟨⟨k, hk⟩, ⟨j, Nat.lt_trans hjk hk⟩,
          ⟨i, Nat.lt_trans (Nat.lt_trans hij hjk) hk⟩, hij, hjk, hiso⟩)

instance instDecidableAvoidsClassical3 (p₁ p₂ p₃ : ℕ) :
    DecidablePred (AvoidsClassical3 p₁ p₂ p₃) := fun w ↦
  inferInstanceAs (Decidable (¬ ContainsClassical3 p₁ p₂ p₃ w))

/-- Every classical-avoiding word also avoids the corresponding `(1, 2)` vincular pattern. -/
theorem avoidsVincular12_of_avoidsClassical3 {p₁ p₂ p₃ : ℕ} {w : List ℕ}
    (h : AvoidsClassical3 p₁ p₂ p₃ w) : AvoidsVincular12 p₁ p₂ p₃ w :=
  fun ⟨i, j, hij, hj, hiso⟩ ↦ h ⟨i, j, j + 1, hij, Nat.lt_succ_self j, hj, hiso⟩

/-- Every classical-avoiding word also avoids the corresponding `(2, 1)` vincular pattern. -/
theorem avoidsVincular21_of_avoidsClassical3 {p₁ p₂ p₃ : ℕ} {w : List ℕ}
    (h : AvoidsClassical3 p₁ p₂ p₃ w) : AvoidsVincular21 p₁ p₂ p₃ w :=
  fun ⟨i, k, hik, hk, hiso⟩ ↦ h ⟨i, i + 1, k, Nat.lt_succ_self i, hik, hk, hiso⟩

/-- Concrete witness showing `π = 123411232` avoids the vincular pattern `13-2` while containing
the classical pattern `1-3-2`. -/
theorem benchmark_123411232_avoids_13_2_contains_132 :
    AvoidsVincular21 1 3 2 [1, 2, 3, 4, 1, 1, 2, 3, 2] ∧
      ContainsClassical3 1 3 2 [1, 2, 3, 4, 1, 1, 2, 3, 2] := by
  decide

/-! ### Avoidance subsets `C_n(τ)`, cardinalities `c_n(τ)`, and generating series -/

/-- The subset `C_n(p₁-p₂p₃)` of Catalan words of length `n` avoiding the `(1, 2)` vincular pattern
`p₁-p₂p₃`. -/
def catalanAvoid12 (p₁ p₂ p₃ n : ℕ) : Finset (List ℕ) :=
  (catalanWords n).filter (AvoidsVincular12 p₁ p₂ p₃)

/-- The cardinality `c_n(p₁-p₂p₃) = |C_n(p₁-p₂p₃)|`. -/
def c12 (p₁ p₂ p₃ n : ℕ) : ℕ :=
  (catalanAvoid12 p₁ p₂ p₃ n).card

/-- The subset `C_n(p₁p₂-p₃)` of Catalan words of length `n` avoiding the `(2, 1)` vincular pattern
`p₁p₂-p₃`. -/
def catalanAvoid21 (p₁ p₂ p₃ n : ℕ) : Finset (List ℕ) :=
  (catalanWords n).filter (AvoidsVincular21 p₁ p₂ p₃)

/-- The cardinality `c_n(p₁p₂-p₃) = |C_n(p₁p₂-p₃)|`. -/
def c21 (p₁ p₂ p₃ n : ℕ) : ℕ :=
  (catalanAvoid21 p₁ p₂ p₃ n).card

/-- The subset `C_n(p₁-p₂-p₃)` of Catalan words of length `n` avoiding the classical pattern
`p₁-p₂-p₃`. -/
def catalanAvoidClassical3 (p₁ p₂ p₃ n : ℕ) : Finset (List ℕ) :=
  (catalanWords n).filter (AvoidsClassical3 p₁ p₂ p₃)

/-- The cardinality `c_n(p₁-p₂-p₃) = |C_n(p₁-p₂-p₃)|`. -/
def cClassical3 (p₁ p₂ p₃ n : ℕ) : ℕ :=
  (catalanAvoidClassical3 p₁ p₂ p₃ n).card

@[simp, grind =]
theorem mem_catalanAvoid12_iff {p₁ p₂ p₃ n : ℕ} {w : List ℕ} :
    w ∈ catalanAvoid12 p₁ p₂ p₃ n ↔
      w.length = n ∧ IsCatalanWord w ∧ AvoidsVincular12 p₁ p₂ p₃ w := by
  simp [catalanAvoid12, and_assoc]

@[simp, grind =]
theorem mem_catalanAvoid21_iff {p₁ p₂ p₃ n : ℕ} {w : List ℕ} :
    w ∈ catalanAvoid21 p₁ p₂ p₃ n ↔
      w.length = n ∧ IsCatalanWord w ∧ AvoidsVincular21 p₁ p₂ p₃ w := by
  simp [catalanAvoid21, and_assoc]

@[simp, grind =]
theorem mem_catalanAvoidClassical3_iff {p₁ p₂ p₃ n : ℕ} {w : List ℕ} :
    w ∈ catalanAvoidClassical3 p₁ p₂ p₃ n ↔
      w.length = n ∧ IsCatalanWord w ∧ AvoidsClassical3 p₁ p₂ p₃ w := by
  simp [catalanAvoidClassical3, and_assoc]

/-- Ordinary generating series `∑_{n ≥ 1} c_n(p₁-p₂p₃) X^n ∈ R⟦X⟧` over a semiring `R`. -/
def catalanAvoid12Series (R : Type*) [Semiring R] (p₁ p₂ p₃ : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ if n = 0 then 0 else (c12 p₁ p₂ p₃ n : R)

/-- Ordinary generating series `∑_{n ≥ 1} c_n(p₁p₂-p₃) X^n ∈ R⟦X⟧` over a semiring `R`. -/
def catalanAvoid21Series (R : Type*) [Semiring R] (p₁ p₂ p₃ : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ if n = 0 then 0 else (c21 p₁ p₂ p₃ n : R)

@[simp]
theorem constantCoeff_catalanAvoid12Series (R : Type*) [Semiring R] (p₁ p₂ p₃ : ℕ) :
    PowerSeries.constantCoeff (catalanAvoid12Series R p₁ p₂ p₃) = 0 := by
  simp [catalanAvoid12Series]

@[simp]
theorem constantCoeff_catalanAvoid21Series (R : Type*) [Semiring R] (p₁ p₂ p₃ : ℕ) :
    PowerSeries.constantCoeff (catalanAvoid21Series R p₁ p₂ p₃) = 0 := by
  simp [catalanAvoid21Series]

@[simp]
theorem coeff_catalanAvoid12Series_succ (R : Type*) [Semiring R] (p₁ p₂ p₃ n : ℕ) :
    PowerSeries.coeff (n + 1) (catalanAvoid12Series R p₁ p₂ p₃) = (c12 p₁ p₂ p₃ (n + 1) : R) := by
  simp [catalanAvoid12Series]

@[simp]
theorem coeff_catalanAvoid21Series_succ (R : Type*) [Semiring R] (p₁ p₂ p₃ n : ℕ) :
    PowerSeries.coeff (n + 1) (catalanAvoid21Series R p₁ p₂ p₃) = (c21 p₁ p₂ p₃ (n + 1) : R) := by
  simp [catalanAvoid21Series]

/-! ### Trivial cases `2-13` and `13-2` -/

/-- Every Catalan word avoids `2-13` because `w[j] < w[i] < w[j + 1]` contradicts
`w[j + 1] ≤ w[j] + 1`. -/
theorem avoidsVincular12_213 {w : List ℕ} (hw : IsCatalanWord w) : AvoidsVincular12 2 1 3 w := by
  rintro ⟨i, j, hij, hj, _, h10, h02, _, _, _⟩
  have hstep := hw.1.2 j hj
  have hji : w[j] < w[i] := h10.mpr (by omega)
  have hij1 : w[i] < w[j + 1] := h02.mpr (by omega)
  omega

/-- Full avoidance identity `c_n(2-13) = C_n`. -/
@[simp]
theorem c12_213_eq_catalan (n : ℕ) : c12 2 1 3 n = catalan n := by
  have hfilt : catalanAvoid12 2 1 3 n = catalanWords n :=
    Finset.filter_eq_self.mpr fun w hw ↦ avoidsVincular12_213 (mem_catalanWords_iff.mp hw).2
  rw [c12, hfilt, card_catalanWords_eq_catalan]

/-- Every Catalan word avoids `13-2` because `w[i] < w[k] < w[i + 1]` contradicts
`w[i + 1] ≤ w[i] + 1`. -/
theorem avoidsVincular21_132 {w : List ℕ} (hw : IsCatalanWord w) : AvoidsVincular21 1 3 2 w := by
  rintro ⟨i, k, hik, hk, _, _, h02, _, _, h21⟩
  have hstep := hw.1.2 i (Nat.lt_trans hik hk)
  have hik_lt : w[i] < w[k] := h02.mpr (by omega)
  have hki1_lt : w[k] < w[i + 1] := h21.mpr (by omega)
  omega

/-- Full avoidance identity `c_n(13-2) = C_n`. -/
@[simp]
theorem c21_132_eq_catalan (n : ℕ) : c21 1 3 2 n = catalan n := by
  have hfilt : catalanAvoid21 1 3 2 n = catalanWords n :=
    Finset.filter_eq_self.mpr fun w hw ↦ avoidsVincular21_132 (mem_catalanWords_iff.mp hw).2
  rw [c21, hfilt, card_catalanWords_eq_catalan]

/-! ### Motzkin paths of length `p` and Motzkin left-factors `L_n` (OEIS A005773) -/

/-- Every `MotzkinPath p j l` has ending height `l ≤ j + p`. -/
theorem endHeight_le_of_motzkinPath {p j l : ℕ} (ω : Combinatorics.MotzkinPath p j l) :
    l ≤ j + p := by
  induction ω with
  | nil j => omega
  | @cons p j k l s hs tail ih =>
    cases s with
    | up => cases hs; omega
    | level => cases hs; omega
    | down =>
      cases j with
      | zero => simp at hs
      | succ j' => cases hs; omega

/-- `MotzkinPath p j l` is empty whenever `j + p < l`. -/
theorem card_motzkinPath_eq_zero_of_lt {p j l : ℕ} (hlt : j + p < l) :
    Fintype.card (Combinatorics.MotzkinPath p j l) = 0 := by
  rw [Fintype.card_eq_zero_iff]
  exact ⟨fun ω ↦ Nat.not_le_of_gt hlt (endHeight_le_of_motzkinPath ω)⟩

/-- Unit-weighted `motzkinWeightSum` equals `Fintype.card (MotzkinPath p j l)`. -/
private lemma motzkinWeightSum_one_eq_card (p j l : ℕ) :
    Combinatorics.motzkinWeightSum (fun _ ↦ (1 : ℕ)) (fun _ ↦ (1 : ℕ)) p j l =
      Fintype.card (Combinatorics.MotzkinPath p j l) := by
  rw [Combinatorics.motzkinWeightSum_def]
  have hw : ∀ {q a b : ℕ} (ω : Combinatorics.MotzkinPath q a b),
      ω.weight (fun _ ↦ (1 : ℕ)) (fun _ ↦ (1 : ℕ)) = 1 := by
    intro q a b ω
    induction ω with
    | nil _ => rfl
    | cons s _ tail ih =>
      cases s <;> simp [Combinatorics.MotzkinPath.weight_cons, ih]
  simp [hw]

private lemma card_motzkinPath_zero_eq (j l : ℕ) :
    Fintype.card (Combinatorics.MotzkinPath 0 j l) = if j = l then 1 else 0 := by
  rw [← motzkinWeightSum_one_eq_card, Combinatorics.motzkinWeightSum_zero]

private lemma card_motzkinPath_succ_zero_left (p l : ℕ) :
    Fintype.card (Combinatorics.MotzkinPath (p + 1) 0 l) =
      Fintype.card (Combinatorics.MotzkinPath p 1 l) +
        Fintype.card (Combinatorics.MotzkinPath p 0 l) := by
  have h := Combinatorics.motzkinWeightSum_succ_left (fun _ ↦ (1 : ℕ)) (fun _ ↦ (1 : ℕ)) p 0 l
  simpa [motzkinWeightSum_one_eq_card] using h

private lemma card_motzkinPath_succ_succ_left (p j l : ℕ) :
    Fintype.card (Combinatorics.MotzkinPath (p + 1) (j + 1) l) =
      Fintype.card (Combinatorics.MotzkinPath p (j + 2) l) +
        Fintype.card (Combinatorics.MotzkinPath p (j + 1) l) +
        Fintype.card (Combinatorics.MotzkinPath p j l) := by
  have h := Combinatorics.motzkinWeightSum_succ_left (fun _ ↦ (1 : ℕ)) (fun _ ↦ (1 : ℕ))
    p (j + 1) l
  simpa [motzkinWeightSum_one_eq_card] using h

/-- First-hit-zero identity for Motzkin path counts starting at height `j + 1` and ending at
height `l`:
`card (MotzkinPath p (j + 1) l) = (if l = 0 then 0 else card (MotzkinPath p j (l - 1))) +
  ∑ k < p, card (MotzkinPath k j 0) * card (MotzkinPath (p - 1 - k) 0 l)`. -/
private lemma card_motzkinPath_succ_start_eq_firstHit :
    ∀ (p j l : ℕ),
      Fintype.card (Combinatorics.MotzkinPath p (j + 1) l) =
        (if l = 0 then 0 else Fintype.card (Combinatorics.MotzkinPath p j (l - 1))) +
          ∑ k ∈ Finset.range p,
            Fintype.card (Combinatorics.MotzkinPath k j 0) *
              Fintype.card (Combinatorics.MotzkinPath (p - 1 - k) 0 l)
  | 0, j, l => by
    simp only [card_motzkinPath_zero_eq, Finset.range_zero, Finset.sum_empty, add_zero]
    cases l <;> simp
  | p + 1, 0, l => by
    rw [card_motzkinPath_succ_succ_left, card_motzkinPath_succ_start_eq_firstHit p 1 l,
      card_motzkinPath_succ_start_eq_firstHit p 0 l, Finset.sum_range_succ']
    simp only [card_motzkinPath_zero_eq, ↓reduceIte, one_mul,
      show p + 1 - 1 - 0 = p by omega]
    have hcomb :
        (∑ k ∈ Finset.range p,
            Fintype.card (Combinatorics.MotzkinPath k 1 0) *
              Fintype.card (Combinatorics.MotzkinPath (p - 1 - k) 0 l)) +
          (∑ k ∈ Finset.range p,
            Fintype.card (Combinatorics.MotzkinPath k 0 0) *
              Fintype.card (Combinatorics.MotzkinPath (p - 1 - k) 0 l)) =
          ∑ k ∈ Finset.range p,
            Fintype.card (Combinatorics.MotzkinPath (k + 1) 0 0) *
              Fintype.card (Combinatorics.MotzkinPath (p + 1 - 1 - (k + 1)) 0 l) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← add_mul, card_motzkinPath_succ_zero_left,
        show p + 1 - 1 - (k + 1) = p - 1 - k by omega]
    cases l with
    | zero =>
      simp only [↓reduceIte, zero_add] at hcomb ⊢
      linarith
    | succ l' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, show l' + 1 - 1 = l' by omega] at hcomb ⊢
      have h0 := card_motzkinPath_succ_zero_left p l'
      linarith
  | p + 1, j' + 1, l => by
    rw [card_motzkinPath_succ_succ_left, card_motzkinPath_succ_start_eq_firstHit p (j' + 2) l,
      card_motzkinPath_succ_start_eq_firstHit p (j' + 1) l,
      card_motzkinPath_succ_start_eq_firstHit p j' l, Finset.sum_range_succ']
    simp only [card_motzkinPath_zero_eq, Nat.succ_ne_zero, ↓reduceIte, zero_mul, add_zero]
    have hcomb :
        (∑ k ∈ Finset.range p,
            Fintype.card (Combinatorics.MotzkinPath k (j' + 2) 0) *
              Fintype.card (Combinatorics.MotzkinPath (p - 1 - k) 0 l)) +
          (∑ k ∈ Finset.range p,
            Fintype.card (Combinatorics.MotzkinPath k (j' + 1) 0) *
              Fintype.card (Combinatorics.MotzkinPath (p - 1 - k) 0 l)) +
          (∑ k ∈ Finset.range p,
            Fintype.card (Combinatorics.MotzkinPath k j' 0) *
              Fintype.card (Combinatorics.MotzkinPath (p - 1 - k) 0 l)) =
          ∑ k ∈ Finset.range p,
            Fintype.card (Combinatorics.MotzkinPath (k + 1) (j' + 1) 0) *
              Fintype.card (Combinatorics.MotzkinPath (p + 1 - 1 - (k + 1)) 0 l) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← add_mul, ← add_mul, card_motzkinPath_succ_succ_left,
        show p + 1 - 1 - (k + 1) = p - 1 - k by omega]
    cases l with
    | zero =>
      simp only [↓reduceIte, zero_add] at hcomb ⊢
      exact hcomb
    | succ l' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, show l' + 1 - 1 = l' by omega] at hcomb ⊢
      have h0 := card_motzkinPath_succ_succ_left p j' l'
      linarith

/-- Number of Motzkin paths of length `p` from `(0, 0)` to `(p, 0)` equals `Nat.motzkin p`. -/
@[simp]
theorem card_motzkinPath_zero_zero_eq_motzkin (p : ℕ) :
    Fintype.card (Combinatorics.MotzkinPath p 0 0) = Nat.motzkin p := by
  refine Nat.eq_motzkin_of_rec
    (f := fun m ↦ Fintype.card (Combinatorics.MotzkinPath m 0 0))
    (by rw [card_motzkinPath_zero_eq]; simp)
    (by rw [card_motzkinPath_succ_zero_left, card_motzkinPath_zero_eq, card_motzkinPath_zero_eq]
        simp)
    (fun n ↦ ?_) p
  rw [card_motzkinPath_succ_zero_left (n + 1) 0,
    card_motzkinPath_succ_start_eq_firstHit (n + 1) 0 0]
  simp only [↓reduceIte, zero_add, show n + 1 - 1 = n by omega]
  exact add_comm _ _

/-- The `n`-th **Motzkin left-factor number** `L_n` (OEIS A005773),
defined for `n ≥ 1` as the total number of Motzkin paths of length `n - 1` starting at `(0, 0)`
and ending at any non-negative height `l ≤ n - 1` (with `L_0 = 1` per OEIS A005773). -/
def motzkinLeftFactor : ℕ → ℕ
  | 0 => 1
  | n + 1 => ∑ l ∈ Finset.range (n + 1), Fintype.card (Combinatorics.MotzkinPath n 0 l)

@[simp, grind =]
theorem motzkinLeftFactor_zero : motzkinLeftFactor 0 = 1 := rfl

@[simp, grind =]
theorem motzkinLeftFactor_one : motzkinLeftFactor 1 = 1 := by
  simp [motzkinLeftFactor, card_motzkinPath_zero_eq]

theorem motzkinLeftFactor_succ (n : ℕ) :
    motzkinLeftFactor (n + 1) =
      ∑ l ∈ Finset.range (n + 1), Fintype.card (Combinatorics.MotzkinPath n 0 l) := rfl

/-- Over any upper bound `B ≥ p + 1`, summing `Fintype.card (MotzkinPath p 0 l)` for `l < B`
equals `motzkinLeftFactor (p + 1)`. -/
theorem sum_card_motzkinPath_eq_motzkinLeftFactor {p B : ℕ} (hB : p + 1 ≤ B) :
    ∑ l ∈ Finset.range B, Fintype.card (Combinatorics.MotzkinPath p 0 l) =
      motzkinLeftFactor (p + 1) := by
  rw [motzkinLeftFactor_succ]
  refine (Finset.sum_subset (Finset.range_mono hB) fun l _ hl ↦ ?_).symm
  rw [Finset.mem_range, not_lt] at hl
  exact card_motzkinPath_eq_zero_of_lt (by omega)

/-- Total cardinality of the sigma type `(l : Fin (p + 1)) × MotzkinPath p 0 l` equals
`motzkinLeftFactor (p + 1)`. -/
theorem card_sigma_motzkinPath_eq_motzkinLeftFactor (p : ℕ) :
    Fintype.card ((l : Fin (p + 1)) × Combinatorics.MotzkinPath p 0 l.1) =
      motzkinLeftFactor (p + 1) := by
  rw [Fintype.card_sigma, Fin.sum_univ_eq_sum_range
    (fun l ↦ Fintype.card (Combinatorics.MotzkinPath p 0 l)), motzkinLeftFactor_succ]

/-- First-return recurrence for `motzkinLeftFactor`:
`L_{p+2} = 2 L_{p+1} + ∑_{k=0}^{p-1} M_k L_{p-k}`. -/
theorem motzkinLeftFactor_add_two (p : ℕ) :
    motzkinLeftFactor (p + 2) =
      2 * motzkinLeftFactor (p + 1) +
        ∑ k ∈ Finset.range p, Nat.motzkin k * motzkinLeftFactor (p - k) := by
  rw [motzkinLeftFactor_succ (p + 1)]
  have hl : ∀ l : ℕ,
      Fintype.card (Combinatorics.MotzkinPath (p + 1) 0 l) =
        Fintype.card (Combinatorics.MotzkinPath p 0 l) +
          (if l = 0 then 0 else Fintype.card (Combinatorics.MotzkinPath p 0 (l - 1))) +
          ∑ k ∈ Finset.range p,
            Nat.motzkin k * Fintype.card (Combinatorics.MotzkinPath (p - 1 - k) 0 l) := by
    intro l
    rw [card_motzkinPath_succ_zero_left, card_motzkinPath_succ_start_eq_firstHit]
    simp only [card_motzkinPath_zero_zero_eq_motzkin]
    omega
  simp_rw [hl, Finset.sum_add_distrib]
  have hsum1 :
      ∑ l ∈ Finset.range (p + 2), Fintype.card (Combinatorics.MotzkinPath p 0 l) =
        motzkinLeftFactor (p + 1) :=
    sum_card_motzkinPath_eq_motzkinLeftFactor (by omega)
  have hsum2 :
      ∑ l ∈ Finset.range (p + 2),
          (if l = 0 then 0 else Fintype.card (Combinatorics.MotzkinPath p 0 (l - 1))) =
        motzkinLeftFactor (p + 1) := by
    rw [Finset.sum_range_succ']
    simp [motzkinLeftFactor_succ]
  have hsum3 :
      ∑ x ∈ Finset.range (p + 2),
          ∑ k ∈ Finset.range p,
            Nat.motzkin k * Fintype.card (Combinatorics.MotzkinPath (p - 1 - k) 0 x) =
        ∑ k ∈ Finset.range p, Nat.motzkin k * motzkinLeftFactor (p - k) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [← Finset.mul_sum, sum_card_motzkinPath_eq_motzkinLeftFactor (by omega),
      show p - 1 - k + 1 = p - k by omega]
  rw [hsum1, hsum2, hsum3]
  omega

private lemma sum_conv_swap_aux (f₁ f₂ g : ℕ → ℕ) :
    ∀ m : ℕ,
      ∑ k ∈ Finset.range (m + 1),
          (∑ i ∈ Finset.range k, f₁ i * f₂ (k - 1 - i)) * g (m + 1 - k) =
        ∑ i ∈ Finset.range (m + 1),
          f₁ i * ∑ r ∈ Finset.range (m - i), f₂ r * g (m - i - r)
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_range_succ, Finset.sum_range_succ (n := m + 1)]
    have hlast : m + 1 - (m + 1) = 0 := by omega
    rw [hlast, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
    have hsplit :
        (∑ i ∈ Finset.range (m + 1), f₁ i * f₂ (m + 1 - 1 - i)) * g (m + 2 - (m + 1)) =
          ∑ i ∈ Finset.range (m + 1), f₁ i * (f₂ (m - i) * g 1) := by
      rw [show m + 2 - (m + 1) = 1 by omega, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      rw [show m + 1 - 1 - i = m - i by omega, mul_assoc]
    have hprev := sum_conv_swap_aux f₁ f₂ (fun x ↦ g (x + 1)) m
    have hlhs :
        ∑ k ∈ Finset.range (m + 1),
            (∑ i ∈ Finset.range k, f₁ i * f₂ (k - 1 - i)) * g (m + 2 - k) =
          ∑ k ∈ Finset.range (m + 1),
            (∑ i ∈ Finset.range k, f₁ i * f₂ (k - 1 - i)) * g ((m + 1 - k) + 1) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [show m + 2 - k = (m + 1 - k) + 1 by omega]
    rw [hlhs, hprev, hsplit, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [← mul_add, show m + 1 - i = (m - i) + 1 by omega, Finset.sum_range_succ]
    congr 1
    rw [show (m - i) + 1 - (m - i) = 1 by omega]
    congr 1
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_range] at hr
    rw [show (m - i) + 1 - r = (m - i - r) + 1 by omega]

private lemma motzkinLeftFactor_add_two_eq_range (p : ℕ) :
    motzkinLeftFactor (p + 2) =
      Nat.motzkin (p + 1) +
        ∑ j ∈ Finset.range (p + 1), Nat.motzkin j * motzkinLeftFactor (p + 1 - j) := by
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    rw [motzkinLeftFactor_add_two p]
    cases p with
    | zero => simp
    | succ q =>
      have ihq := ih q (Nat.lt_succ_self q)
      have hconv :
          ∑ j ∈ Finset.range (q + 2), Nat.motzkin j * motzkinLeftFactor (q + 2 - j) =
            motzkinLeftFactor (q + 2) +
              ∑ k ∈ Finset.range (q + 1),
                Nat.motzkin (k + 1) * motzkinLeftFactor (q + 1 - k) := by
        rw [Finset.sum_range_succ']
        simp only [Nat.motzkin_zero, one_mul, Nat.sub_zero]
        rw [add_comm]
        congr 1
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        rw [show q + 2 - (k + 1) = q + 1 - k by omega]
      have hexpand :
          Nat.motzkin (q + 2) +
              ∑ k ∈ Finset.range (q + 1),
                Nat.motzkin (k + 1) * motzkinLeftFactor (q + 1 - k) =
            Nat.motzkin (q + 1) +
              ∑ k ∈ Finset.range (q + 1), Nat.motzkin k * motzkinLeftFactor (q + 1 - k) +
              ∑ i ∈ Finset.range (q + 1),
                Nat.motzkin i *
                  (Nat.motzkin (q - i) +
                    ∑ r ∈ Finset.range (q - i),
                      Nat.motzkin r * motzkinLeftFactor (q - i - r)) := by
        rw [Nat.motzkin_add_two q]
        have hmot_step :
            ∑ k ∈ Finset.range (q + 1),
                Nat.motzkin (k + 1) * motzkinLeftFactor (q + 1 - k) =
              ∑ k ∈ Finset.range (q + 1),
                Nat.motzkin k * motzkinLeftFactor (q + 1 - k) +
              ∑ k ∈ Finset.range (q + 1),
                (∑ i ∈ Finset.range k, Nat.motzkin i * Nat.motzkin (k - 1 - i)) *
                  motzkinLeftFactor (q + 1 - k) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Nat.motzkin_succ k, add_mul]
        rw [hmot_step, sum_conv_swap_aux Nat.motzkin Nat.motzkin motzkinLeftFactor q]
        have hdist :
            ∑ i ∈ Finset.range (q + 1),
                Nat.motzkin i *
                  (Nat.motzkin (q - i) +
                    ∑ r ∈ Finset.range (q - i),
                      Nat.motzkin r * motzkinLeftFactor (q - i - r)) =
              (∑ i ∈ Finset.range (q + 1), Nat.motzkin i * Nat.motzkin (q - i)) +
              ∑ i ∈ Finset.range (q + 1),
                Nat.motzkin i *
                  ∑ r ∈ Finset.range (q - i),
                    Nat.motzkin r * motzkinLeftFactor (q - i - r) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
        linarith
      have hinner :
          ∑ i ∈ Finset.range (q + 1),
              Nat.motzkin i *
                (Nat.motzkin (q - i) +
                  ∑ r ∈ Finset.range (q - i),
                    Nat.motzkin r * motzkinLeftFactor (q - i - r)) =
            ∑ i ∈ Finset.range (q + 1),
              Nat.motzkin i * motzkinLeftFactor (q + 1 - i) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_range] at hi
        congr 1
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hilt
        · simp
        · have ih_sub := ih (q - i - 1) (by omega)
          rw [show q - i - 1 + 2 = q + 1 - i by omega,
            show q - i - 1 + 1 = q - i by omega] at ih_sub
          exact ih_sub.symm
      rw [hconv]
      linarith [ihq, hexpand, hinner]

/-- Convolution recurrence for Motzkin left-factors `L_n`: for `n ≥ 2`,
`L_n = M_{n-1} + ∑_{i=1}^{n-1} M_{i-1} L_{n-i}`. -/
theorem motzkinLeftFactor_rec {n : ℕ} (hn : 2 ≤ n) :
    motzkinLeftFactor n =
      Nat.motzkin (n - 1) +
        ∑ i ∈ Finset.Icc 1 (n - 1), Nat.motzkin (i - 1) * motzkinLeftFactor (n - i) := by
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 2 := ⟨n - 2, by omega⟩
  rw [show p + 2 - 1 = p + 1 by omega, motzkinLeftFactor_add_two_eq_range p]
  congr 1
  refine (Finset.sum_bij (fun i _ ↦ i - 1) ?_ ?_ ?_ ?_).symm
  · intro i hi; simp only [Finset.mem_Icc, Finset.mem_range] at hi ⊢; omega
  · intro i₁ hi₁ i₂ hi₂ h; simp only [Finset.mem_Icc] at hi₁ hi₂; omega
  · intro j hj; simp only [Finset.mem_range] at hj
    exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro i hi; simp only [Finset.mem_Icc] at hi
    rw [show p + 1 - (i - 1) = p + 2 - i by omega]

end Papers.arxiv_2405_12435
