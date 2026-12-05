module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shuo Li,
"On the Orthogonality of Generalized Pattern Sequences", arXiv:2406.16411 (v1),
https://arxiv.org/abs/2406.16411v1 (EPTCS 403, 2024, pp. 139-144, doi:10.4204/EPTCS.403.29).
Original paper copyright (c) 2024 Shuo Li, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Generalized Pattern Sequences and Block-Counting Functions (`arXiv:2406.16411`)

Foundational definitions and structural propositions for generalized pattern sequences,
block-counting sequences, digital sequences, finite weighted sets of words, window functions,
and leading-zero reduction to proper weighted sets.

## Main declarations

- **Words and base-`b` evaluation**: `GeneralizedPatternSequence.wordVal`,
  `GeneralizedPatternSequence.IsNonAllZeroWord`, `GeneralizedPatternSequence.IsProperWord`.
- **Block-counting sequences**: `GeneralizedPatternSequence.blockCount`,
  `GeneralizedPatternSequence.blockCount_eq_card_filter_range`,
  `GeneralizedPatternSequence.blockCount_eq_ncard`,
  `GeneralizedPatternSequence.blockCount_eq_sum_cons`,
  `GeneralizedPatternSequence.blockCount_zero_cons`,
  `GeneralizedPatternSequence.blockCount_mul_pow_add_of_isProperWord`.
- **Weighted sets, digital sequences, and generalized pattern sequences**:
  `GeneralizedPatternSequence.IsValidWeightedSet`,
  `GeneralizedPatternSequence.IsProperWeightedSet`,
  `GeneralizedPatternSequence.maxWordLen`,
  `GeneralizedPatternSequence.digitalSeq`,
  `GeneralizedPatternSequence.wordPatternSeq`,
  `GeneralizedPatternSequence.patternSeq`.
- **Orthogonality and zero-mean property**:
  `GeneralizedPatternSequence.AreOrthogonalRealSeq`,
  `GeneralizedPatternSequence.AreOrthogonalSeq`,
  `GeneralizedPatternSequence.HasZeroMeanProperty`,
  `GeneralizedPatternSequence.hasZeroMeanProperty_iff_range`.
- **Window functions**:
  `GeneralizedPatternSequence.alpha1`, `GeneralizedPatternSequence.alpha2`,
  `GeneralizedPatternSequence.inWindow_pow_iff`,
  `GeneralizedPatternSequence.wordWindowFun`,
  `GeneralizedPatternSequence.windowPhase`,
  `GeneralizedPatternSequence.windowFun`.
- **Multiplicativity and reduction to proper weighted sets**:
  `GeneralizedPatternSequence.patternSeq_add`,
  `GeneralizedPatternSequence.areOrthogonalSeq_patternSeq_iff_hasZeroMeanProperty`,
  `GeneralizedPatternSequence.areOrthogonalRealSeq_patternSeq_re_iff`,
  `GeneralizedPatternSequence.properize`,
  `GeneralizedPatternSequence.isProperWeightedSet_properize`,
  `GeneralizedPatternSequence.properize_eq_self_of_isProperWeightedSet`,
  `GeneralizedPatternSequence.maxWordLen_properize_le`,
  `GeneralizedPatternSequence.digitalSeq_properize`,
  `GeneralizedPatternSequence.patternSeq_properize`,
  `GeneralizedPatternSequence.exists_isProperWeightedSet_patternSeq_eq`.

## Source correspondence

All references are to `blockcounting.tex` (`arXiv:2406.16411v1`):
- Section 1 (lines 120–130): `wordVal`, `IsNonAllZeroWord`, `blockCount`, `digitalSeq`,
  `wordPatternSeq`, `patternSeq`, `AreOrthogonalRealSeq`, `AreOrthogonalSeq`,
  `HasZeroMeanProperty`, and sanity benchmarks `blockCount_two_0011_6`, `blockCount_two_0011_51`.
- Section 2 (`\label{sec:wind}`, lines 137–154): `IsProperWord`, `IsProperWeightedSet`,
  `alpha1`, `alpha2`, `wordWindowFun`, `windowPhase`, `windowFun`.
- Section 2, Proposition 1 (`\label{prop:multi}`, lines 155–161): `patternSeq_add`,
  `areOrthogonalSeq_patternSeq_iff_hasZeroMeanProperty`, and
  `areOrthogonalRealSeq_patternSeq_re_iff`.
- Section 2, Proposition 2 (`\label{prop:change}`, lines 164–168) and Section 3 example
  (lines 308–312): `properize`, `isProperWeightedSet_properize`, `digitalSeq_properize`,
  `patternSeq_properize`, and `exists_isProperWeightedSet_patternSeq_eq`.

## Formalization Notes

None.
-/

namespace GeneralizedPatternSequence

@[expose] public section

/-! ### Finite Words over `Fin b` and Base-`b` Evaluation -/

/-- Base-`b` value of a finite word `w : List (Fin b)` read most-significant digit first. -/
def wordVal (b : ℕ) (w : List (Fin b)) : ℕ :=
  w.foldl (fun acc d ↦ acc * b + d.1) 0

/-- Unfolding formula for `wordVal`. -/
theorem wordVal_def (b : ℕ) (w : List (Fin b)) :
    wordVal b w = w.foldl (fun acc d ↦ acc * b + d.1) 0 := rfl

/-- The empty word evaluates to `0` in any base. -/
@[simp, grind =]
theorem wordVal_nil (b : ℕ) : wordVal b [] = 0 := rfl

private lemma wordVal_foldl_eq (b : ℕ) (w : List (Fin b)) (init : ℕ) :
    w.foldl (fun acc d ↦ acc * b + d.1) init = init * b ^ w.length + wordVal b w := by
  induction w generalizing init with
  | nil => simp [wordVal]
  | cons d w ih =>
    rw [List.foldl_cons, ih]
    conv_rhs => rw [wordVal, List.foldl_cons, ih]
    simp only [List.length_cons, zero_mul, zero_add]
    ring

/-- Base-`b` value of a cons word `d :: w`. -/
@[simp, grind =]
theorem wordVal_cons (b : ℕ) (d : Fin b) (w : List (Fin b)) :
    wordVal b (d :: w) = d.1 * b ^ w.length + wordVal b w := by
  simpa [wordVal] using wordVal_foldl_eq b w d.1

/-- Base-`b` value of a concatenated word `u ++ v`. -/
theorem wordVal_append (b : ℕ) (u v : List (Fin b)) :
    wordVal b (u ++ v) = wordVal b u * b ^ v.length + wordVal b v := by
  simpa [wordVal, List.foldl_append] using wordVal_foldl_eq b v (wordVal b u)

/-- Every word `w` over `Fin b` has base-`b` value strictly below `b ^ w.length`. -/
theorem wordVal_lt_pow (b : ℕ) (w : List (Fin b)) : wordVal b w < b ^ w.length := by
  induction w with
  | nil => simp
  | cons d w ih =>
    rw [wordVal_cons, List.length_cons, pow_succ']
    calc
      d.1 * b ^ w.length + wordVal b w < d.1 * b ^ w.length + b ^ w.length := by omega
      _ = (d.1 + 1) * b ^ w.length := by ring
      _ ≤ b * b ^ w.length := Nat.mul_le_mul_right _ d.isLt

/-- A word `d :: w` with nonzero leading digit has base-`b` value at least `b ^ w.length`. -/
theorem pow_pred_le_wordVal_of_head_ne_zero {b : ℕ} {d : Fin b} (hd : (d : ℕ) ≠ 0)
    (w : List (Fin b)) : b ^ w.length ≤ wordVal b (d :: w) := by
  rw [wordVal_cons]
  calc
    b ^ w.length = 1 * b ^ w.length := (one_mul _).symm
    _ ≤ (d : ℕ) * b ^ w.length := Nat.mul_le_mul_right _ (Nat.pos_of_ne_zero hd)
    _ ≤ (d : ℕ) * b ^ w.length + wordVal b w := Nat.le_add_right _ _

/-- A word over `Fin b` is non-all-zero if it contains at least one nonzero digit. -/
def IsNonAllZeroWord {b : ℕ} (w : List (Fin b)) : Prop :=
  ∃ d ∈ w, (d : ℕ) ≠ 0

/-- Unfolding characterization of `IsNonAllZeroWord`. -/
theorem isNonAllZeroWord_def {b : ℕ} (w : List (Fin b)) :
    IsNonAllZeroWord w ↔ ∃ d ∈ w, (d : ℕ) ≠ 0 := Iff.rfl

/-- The empty word is not non-all-zero. -/
@[simp, grind =]
theorem isNonAllZeroWord_nil (b : ℕ) : IsNonAllZeroWord ([] : List (Fin b)) ↔ False := by
  simp [IsNonAllZeroWord]

/-- Cons characterization of `IsNonAllZeroWord`. -/
@[simp, grind =]
theorem isNonAllZeroWord_cons {b : ℕ} (d : Fin b) (w : List (Fin b)) :
    IsNonAllZeroWord (d :: w) ↔ (d : ℕ) ≠ 0 ∨ IsNonAllZeroWord w := by
  simp [IsNonAllZeroWord]

/-- Prepending any digit to a non-all-zero word preserves `IsNonAllZeroWord`. -/
theorem IsNonAllZeroWord.cons {b : ℕ} (d : Fin b) {w : List (Fin b)}
    (hw : IsNonAllZeroWord w) : IsNonAllZeroWord (d :: w) :=
  (isNonAllZeroWord_cons d w).mpr (Or.inr hw)

/-- A word is non-all-zero if and only if its base-`b` value is strictly positive. -/
theorem isNonAllZeroWord_iff_wordVal_pos (b : ℕ) (w : List (Fin b)) :
    IsNonAllZeroWord w ↔ 0 < wordVal b w := by
  induction w with
  | nil => simp
  | cons d w ih =>
    rw [isNonAllZeroWord_cons, wordVal_cons, ih]
    constructor
    · rintro (hd | hw)
      · exact Nat.add_pos_left
          (Nat.mul_pos (Nat.pos_of_ne_zero hd) (pow_pos (Nat.zero_lt_of_lt d.isLt) w.length)) _
      · exact Nat.add_pos_right _ hw
    · intro h
      by_cases hd : (d : ℕ) = 0
      · right; simpa [hd] using h
      · exact Or.inl hd

/-- Every non-all-zero word has positive length. -/
theorem IsNonAllZeroWord.length_pos {b : ℕ} {w : List (Fin b)} (hw : IsNonAllZeroWord w) :
    0 < w.length := by
  rcases hw with ⟨d, hd, _⟩; exact List.length_pos_of_mem hd

/-- Every non-all-zero word over `Fin b` forces `1 < b`. -/
theorem IsNonAllZeroWord.one_lt_base {b : ℕ} {w : List (Fin b)} (hw : IsNonAllZeroWord w) :
    1 < b := by
  rcases hw with ⟨d, _, hd⟩; exact lt_of_le_of_lt (Nat.pos_of_ne_zero hd) d.isLt

/-- Every non-all-zero word has positive base-`b` value. -/
theorem IsNonAllZeroWord.wordVal_pos {b : ℕ} {w : List (Fin b)} (hw : IsNonAllZeroWord w) :
    0 < wordVal b w :=
  (isNonAllZeroWord_iff_wordVal_pos b w).mp hw

/-- Every non-all-zero word has nonzero base-`b` value. -/
theorem IsNonAllZeroWord.wordVal_ne_zero {b : ℕ} {w : List (Fin b)} (hw : IsNonAllZeroWord w) :
    wordVal b w ≠ 0 :=
  hw.wordVal_pos.ne'

/-- A word over `Fin b` is proper if it is nonempty and its leading digit is nonzero. -/
def IsProperWord {b : ℕ} (w : List (Fin b)) : Prop :=
  match w with
  | [] => False
  | d :: _ => (d : ℕ) ≠ 0

/-- Unfolding characterization of `IsProperWord`. -/
theorem isProperWord_def {b : ℕ} (w : List (Fin b)) :
    IsProperWord w ↔ match w with | [] => False | d :: _ => (d : ℕ) ≠ 0 := Iff.rfl

/-- The empty word is not proper. -/
@[simp, grind =]
theorem isProperWord_nil (b : ℕ) : IsProperWord ([] : List (Fin b)) ↔ False := by
  simp [IsProperWord]

/-- A cons word `d :: w` is proper if and only if its head digit `d` is nonzero. -/
@[simp, grind =]
theorem isProperWord_cons {b : ℕ} (d : Fin b) (w : List (Fin b)) :
    IsProperWord (d :: w) ↔ (d : ℕ) ≠ 0 := Iff.rfl

/-- Every proper word is non-all-zero. -/
theorem IsProperWord.isNonAllZeroWord {b : ℕ} {w : List (Fin b)} (hw : IsProperWord w) :
    IsNonAllZeroWord w := by
  cases w with
  | nil => exact False.elim hw
  | cons d w => exact (isNonAllZeroWord_cons d w).mpr (Or.inl hw)

/-- Every proper word has positive base-`b` value. -/
theorem IsProperWord.wordVal_pos {b : ℕ} {w : List (Fin b)} (hw : IsProperWord w) :
    0 < wordVal b w :=
  hw.isNonAllZeroWord.wordVal_pos

/-- Every proper word has positive length. -/
theorem IsProperWord.length_pos {b : ℕ} {w : List (Fin b)} (hw : IsProperWord w) :
    0 < w.length :=
  hw.isNonAllZeroWord.length_pos

/-! ### Block-Counting Sequence `blockCount` -/

/-- Number of occurrences of the word `w` in the canonical infinite-leading-zero base-`b`
expansion of `n`, returning `0` when `w` is all-zero or empty. -/
def blockCount (b : ℕ) (w : List (Fin b)) (n : ℕ) : ℕ :=
  if wordVal b w = 0 then 0
  else ((Finset.range (n + 1)).filter (fun k ↦ (n / b ^ k) % b ^ w.length = wordVal b w)).card

/-- Unfolding formula for `blockCount`. -/
theorem blockCount_def (b : ℕ) (w : List (Fin b)) (n : ℕ) :
    blockCount b w n =
      if wordVal b w = 0 then 0
      else ((Finset.range (n + 1)).filter
        (fun k ↦ (n / b ^ k) % b ^ w.length = wordVal b w)).card := rfl

/-- For an all-zero or empty word, `blockCount` vanishes identically. -/
theorem blockCount_eq_zero_of_wordVal_eq_zero {b : ℕ} {w : List (Fin b)}
    (hw : wordVal b w = 0) (n : ℕ) : blockCount b w n = 0 := by
  simp [blockCount, hw]

private lemma pow_le_of_div_mod_eq_wordVal {b : ℕ} {w : List (Fin b)}
    (hw : wordVal b w ≠ 0) {n k : ℕ} (hk : (n / b ^ k) % b ^ w.length = wordVal b w) :
    b ^ k ≤ n := by
  have hdiv_pos : 0 < n / b ^ k := by
    by_contra h0
    rw [Nat.eq_zero_of_not_pos h0, Nat.zero_mod] at hk
    exact hw hk.symm
  by_contra hlt
  exact (Nat.ne_of_gt hdiv_pos) (Nat.div_eq_of_lt (Nat.lt_of_not_le hlt))

/-- For `1 < b` and a non-all-zero word `w`, `blockCount b w n` can be computed by filtering
`Finset.range K` for any `K` with `n < b ^ K`. -/
theorem blockCount_eq_card_filter_range {b : ℕ} (hb : 1 < b) {w : List (Fin b)}
    (hw : IsNonAllZeroWord w) {n K : ℕ} (hK : n < b ^ K) :
    blockCount b w n =
      ((Finset.range K).filter (fun k ↦ (n / b ^ k) % b ^ w.length = wordVal b w)).card := by
  have hval : wordVal b w ≠ 0 := hw.wordVal_ne_zero
  rw [blockCount, ite_eq_right (fun h ↦ False.elim (hval h))]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_range, and_congr_left_iff]
  intro hk
  have hpow_le : b ^ k ≤ n := pow_le_of_div_mod_eq_wordVal hval hk
  exact ⟨fun _ ↦ (Nat.pow_lt_pow_iff_right hb).mp (lt_of_le_of_lt hpow_le hK),
    fun _ ↦ Nat.lt_succ_of_lt (lt_of_lt_of_le (Nat.lt_pow_self hb) hpow_le)⟩

/-- For `1 < b` and a non-all-zero word `w`, `blockCount b w n` equals the `Set.ncard` of all
positions `k : ℕ` where `w` occurs in the infinite-leading-zero base-`b` expansion of `n`. -/
theorem blockCount_eq_ncard {b : ℕ} (hb : 1 < b) {w : List (Fin b)}
    (hw : IsNonAllZeroWord w) (n : ℕ) :
    blockCount b w n = Set.ncard {k : ℕ | (n / b ^ k) % b ^ w.length = wordVal b w} := by
  have hval : wordVal b w ≠ 0 := hw.wordVal_ne_zero
  rw [blockCount, ite_eq_right (fun h ↦ False.elim (hval h))]
  have hset :
      ({k : ℕ | (n / b ^ k) % b ^ w.length = wordVal b w} : Set ℕ) =
        (((Finset.range (n + 1)).filter
          (fun k ↦ (n / b ^ k) % b ^ w.length = wordVal b w) : Finset ℕ) : Set ℕ) := by
    ext k
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun hk ↦ ⟨Nat.lt_succ_of_lt (lt_of_lt_of_le (Nat.lt_pow_self hb)
      (pow_le_of_div_mod_eq_wordVal hval hk)), hk⟩, And.right⟩
  rw [hset, Set.ncard_coe_finset]

/-- Benchmark check: in base `2`, the word `0011` occurs once in the binary expansion of `6`. -/
theorem blockCount_two_0011_6 : blockCount 2 [0, 0, 1, 1] 6 = 1 := by
  have hne : IsNonAllZeroWord ([0, 0, 1, 1] : List (Fin 2)) := ⟨1, by simp, by norm_num⟩
  rw [blockCount_eq_card_filter_range (by omega) hne (K := 3) (by norm_num)]
  decide

/-- Benchmark check: in base `2`, the word `0011` occurs twice in the infinite-leading-zero
binary expansion of `51`. -/
theorem blockCount_two_0011_51 : blockCount 2 [0, 0, 1, 1] 51 = 2 := by
  have hne : IsNonAllZeroWord ([0, 0, 1, 1] : List (Fin 2)) := ⟨1, by simp, by norm_num⟩
  rw [blockCount_eq_card_filter_range (by omega) hne (K := 6) (by norm_num)]
  decide

/-- Every block-counting sequence vanishes at `0`. -/
@[simp, grind =]
theorem blockCount_zero_right (b : ℕ) (w : List (Fin b)) : blockCount b w 0 = 0 := by
  rw [blockCount]
  split_ifs with h
  · rfl
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro k _
    simp [Nat.zero_div, Nat.zero_mod, Ne.symm h]

private lemma nat_mod_mul_eq (q b m : ℕ) (hb : 0 < b) (hm : 0 < m) :
    q % (b * m) = ((q / m) % b) * m + q % m := by
  have h1 : q = m * (q / m) + q % m := (Nat.div_add_mod q m).symm
  have h2 : q / m = b * ((q / m) / b) + (q / m) % b := (Nat.div_add_mod (q / m) b).symm
  have hlt1 : q % m < m := Nat.mod_lt q hm
  have hlt2 : (q / m) % b < b := Nat.mod_lt (q / m) hb
  have hbound : ((q / m) % b) * m + q % m < b * m := by
    calc
      ((q / m) % b) * m + q % m < ((q / m) % b) * m + m := Nat.add_lt_add_left hlt1 _
      _ = ((q / m) % b + 1) * m := by ring
      _ ≤ b * m := Nat.mul_le_mul_right m hlt2
  conv_lhs => rw [h1, h2]
  have hrew : m * (b * (q / m / b) + q / m % b) + q % m =
      (q / m % b * m + q % m) + (b * m) * (q / m / b) := by ring
  rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hbound]

private lemma div_mod_unique_of_lt {m a₁ r₁ a₂ r₂ : ℕ} (hr₁ : r₁ < m) (hr₂ : r₂ < m)
    (h : a₁ * m + r₁ = a₂ * m + r₂) : a₁ = a₂ ∧ r₁ = r₂ := by
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _) hr₁
  have h' : m * a₁ + r₁ = m * a₂ + r₂ := by simpa [mul_comm] using h
  have hdiv : (m * a₁ + r₁) / m = (m * a₂ + r₂) / m := congrArg (· / m) h'
  have hmod : (m * a₁ + r₁) % m = (m * a₂ + r₂) % m := congrArg (· % m) h'
  rw [Nat.mul_add_div hm, Nat.mul_add_div hm, Nat.div_eq_of_lt hr₁, Nat.div_eq_of_lt hr₂,
    add_zero, add_zero] at hdiv
  rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hr₁, Nat.mod_eq_of_lt hr₂] at hmod
  exact ⟨hdiv, hmod⟩

/-- Leading-digit partition identity: for a non-all-zero word `v`, occurrences of `v` split
disjointly by the preceding digit `d : Fin b`. -/
theorem blockCount_eq_sum_cons {b : ℕ} (hb : 1 < b) {v : List (Fin b)}
    (hv : IsNonAllZeroWord v) (n : ℕ) :
    blockCount b v n = ∑ d : Fin b, blockCount b (d :: v) n := by
  have hb_pos : 0 < b := Nat.zero_lt_of_lt hb
  have hm_pos : 0 < b ^ v.length := pow_pos hb_pos v.length
  have hv_ne : wordVal b v ≠ 0 := hv.wordVal_ne_zero
  rw [blockCount, ite_eq_right (fun h ↦ False.elim (hv_ne h))]
  have hcons_card : ∀ d : Fin b,
      blockCount b (d :: v) n = ((Finset.range (n + 1)).filter
        (fun k ↦ (n / b ^ k) % b ^ (d :: v).length = wordVal b (d :: v))).card := by
    intro d
    rw [blockCount, ite_eq_right (fun h ↦ False.elim ((hv.cons d).wordVal_ne_zero h))]
  rw [Finset.sum_congr rfl fun d _ ↦ hcons_card d]
  let S : Finset ℕ := (Finset.range (n + 1)).filter
    (fun k ↦ (n / b ^ k) % b ^ v.length = wordVal b v)
  let Sd : Fin b → Finset ℕ := fun d ↦ (Finset.range (n + 1)).filter
    (fun k ↦ (n / b ^ k) % b ^ (d :: v).length = wordVal b (d :: v))
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin b)) Sd := by
    intro d₁ _ d₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro k hk₁ hk₂
    simp only [Sd, Finset.mem_filter, List.length_cons, pow_succ', wordVal_cons] at hk₁ hk₂
    rw [nat_mod_mul_eq (n / b ^ k) b (b ^ v.length) hb_pos hm_pos] at hk₁ hk₂
    have hq₁ := (div_mod_unique_of_lt (Nat.mod_lt _ hm_pos) (wordVal_lt_pow b v) hk₁.2).1
    have hq₂ := (div_mod_unique_of_lt (Nat.mod_lt _ hm_pos) (wordVal_lt_pow b v) hk₂.2).1
    exact hne (Fin.ext (hq₁.symm.trans hq₂))
  have hunion : S = Finset.univ.biUnion Sd := by
    ext k
    simp only [S, Sd, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and,
      List.length_cons, pow_succ', wordVal_cons]
    constructor
    · rintro ⟨hk_range, hk_mod⟩
      refine ⟨⟨(n / b ^ k / b ^ v.length) % b, Nat.mod_lt _ hb_pos⟩, hk_range, ?_⟩
      rw [nat_mod_mul_eq (n / b ^ k) b (b ^ v.length) hb_pos hm_pos, hk_mod]
    · rintro ⟨d, hk_range, hk_mod⟩
      rw [nat_mod_mul_eq (n / b ^ k) b (b ^ v.length) hb_pos hm_pos] at hk_mod
      exact ⟨hk_range, (div_mod_unique_of_lt (Nat.mod_lt _ hm_pos) (wordVal_lt_pow b v) hk_mod).2⟩
  change S.card = ∑ d : Fin b, (Sd d).card
  rw [hunion, Finset.card_biUnion hdisj]

/-- Leading-zero elimination identity in `ℤ` for a non-all-zero word `v`. -/
theorem blockCount_zero_cons {b : ℕ} (hb : 1 < b) {v : List (Fin b)}
    (hv : IsNonAllZeroWord v) (n : ℕ) :
    (blockCount b (⟨0, by omega⟩ :: v) n : ℤ) =
      (blockCount b v n : ℤ) -
        ∑ d ∈ Finset.univ.filter (fun d : Fin b ↦ (d : ℕ) ≠ 0),
          (blockCount b (d :: v) n : ℤ) := by
  have hsum := blockCount_eq_sum_cons hb hv n
  let z : Fin b := ⟨0, by omega⟩
  have hsplit : ∑ d : Fin b, blockCount b (d :: v) n =
      blockCount b (z :: v) n + ∑ d ∈ Finset.univ.erase z, blockCount b (d :: v) n :=
    (Finset.add_sum_erase Finset.univ (fun d : Fin b ↦ blockCount b (d :: v) n)
      (Finset.mem_univ z)).symm
  have herase : Finset.univ.erase z = Finset.univ.filter (fun d : Fin b ↦ (d : ℕ) ≠ 0) := by
    ext d; simp [z, Fin.ext_iff]
  rw [hsplit, herase] at hsum
  have hcast := congrArg (Nat.cast (R := ℤ)) hsum
  push_cast at hcast
  linarith

private lemma div_pow_mod_ne_wordVal {b : ℕ} (hb : 1 < b) {d₀ : Fin b} (hd₀ : (d₀ : ℕ) ≠ 0)
    (w' : List (Fin b)) {x N k : ℕ} (hx : x < b ^ N) (hkN : k ≤ N)
    (hNk : N - k ≤ w'.length) :
    (x / b ^ k) % b ^ (w'.length + 1) ≠ wordVal b (d₀ :: w') := by
  have hb_pos : 0 < b := zero_lt_one.trans hb
  have hpowN : b ^ N = b ^ (N - k) * b ^ k := by rw [← pow_add, Nat.sub_add_cancel hkN]
  have hdiv_lt : x / b ^ k < b ^ (N - k) := by
    rw [Nat.div_lt_iff_lt_mul (pow_pos hb_pos k), ← hpowN]; exact hx
  have hdiv_lt_L : x / b ^ k < b ^ w'.length :=
    lt_of_lt_of_le hdiv_lt (Nat.pow_le_pow_right hb_pos hNk)
  have hge := pow_pred_le_wordVal_of_head_ne_zero hd₀ w'
  have hlt : wordVal b (d₀ :: w') < b ^ (w'.length + 1) := by
    simpa [List.length_cons] using wordVal_lt_pow b (d₀ :: w')
  rw [Nat.mod_eq_of_lt (lt_trans (lt_of_lt_of_le hdiv_lt_L hge) hlt)]
  exact ne_of_lt (lt_of_lt_of_le hdiv_lt_L hge)

private lemma filter_range_eq_of_forall_ge {K N : ℕ} (hKN : K ≤ N) (P : ℕ → Prop)
    [DecidablePred P] (hP : ∀ k, K ≤ k → k < N → ¬P k) :
    (Finset.range N).filter P = (Finset.range K).filter P := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨fun ⟨hkN, hkP⟩ ↦ ⟨lt_of_not_ge fun hge ↦ hP k hge hkN hkP, hkP⟩,
    fun ⟨hkK, hkP⟩ ↦ ⟨lt_of_lt_of_le hkK hKN, hkP⟩⟩

/-- High-digit split identity for proper words `d₀ :: w'`: prepending digit `d` at place `b ^ M`
(with `w'.length ≤ M`) preserves all lower occurrences in `r < b ^ M` and adds `1` precisely when
`d = d₀` and the top `w'.length` digits of `r` match `w'`. -/
theorem blockCount_mul_pow_add_of_isProperWord {b : ℕ} (hb : 1 < b) {d₀ : Fin b}
    (hd₀ : (d₀ : ℕ) ≠ 0) (w' : List (Fin b)) {M : ℕ} (hM : w'.length ≤ M)
    (d : Fin b) {r : ℕ} (hr : r < b ^ M) :
    blockCount b (d₀ :: w') (d.1 * b ^ M + r) =
      blockCount b (d₀ :: w') r +
        if d = d₀ ∧ r / b ^ (M - w'.length) = wordVal b w' then 1 else 0 := by
  have hb_pos : 0 < b := zero_lt_one.trans hb
  have hnonz : IsNonAllZeroWord (d₀ :: w') :=
    (isProperWord_cons d₀ w').mpr hd₀ |>.isNonAllZeroWord
  let n := d.1 * b ^ M + r
  have hr_lt : r < b ^ (M + 1) := by
    rw [pow_succ']
    calc
      r < b ^ M := hr
      _ = 1 * b ^ M := (one_mul _).symm
      _ ≤ b * b ^ M := Nat.mul_le_mul_right _ (le_of_lt hb)
  have hn_lt : n < b ^ (M + 1) := by
    rw [pow_succ']
    calc
      d.1 * b ^ M + r < d.1 * b ^ M + b ^ M := by omega
      _ = (d.1 + 1) * b ^ M := by ring
      _ ≤ b * b ^ M := Nat.mul_le_mul_right _ d.isLt
  rw [blockCount_eq_card_filter_range hb hnonz hn_lt,
    blockCount_eq_card_filter_range hb hnonz hr_lt]
  let L := w'.length
  let K := M - L
  let Pn : ℕ → Prop := fun k ↦ (n / b ^ k) % b ^ (L + 1) = wordVal b (d₀ :: w')
  let Pr : ℕ → Prop := fun k ↦ (r / b ^ k) % b ^ (L + 1) = wordVal b (d₀ :: w')
  classical
  have hlow : ∀ k < K, Pn k ↔ Pr k := by
    intro k hk
    have hk_le_M : k ≤ M := le_trans (le_of_lt hk) (Nat.sub_le M L)
    have hpowM : b ^ M = b ^ k * b ^ (M - k) := by rw [← pow_add, Nat.add_sub_cancel' hk_le_M]
    have hdiv_n : n / b ^ k = d.1 * b ^ (M - k) + r / b ^ k := by
      change (d.1 * b ^ M + r) / b ^ k = _
      rw [hpowM, show d.1 * (b ^ k * b ^ (M - k)) = b ^ k * (d.1 * b ^ (M - k)) by ring,
        Nat.mul_add_div (pow_pos hb_pos k)]
    have hL1_le : L + 1 ≤ M - k := by omega
    have hpowMk : b ^ (M - k) = b ^ (L + 1) * b ^ (M - k - (L + 1)) := by
      rw [← pow_add, Nat.add_sub_cancel' hL1_le]
    have hmod_n : (n / b ^ k) % b ^ (L + 1) = (r / b ^ k) % b ^ (L + 1) := by
      rw [hdiv_n, hpowMk,
        show d.1 * (b ^ (L + 1) * b ^ (M - k - (L + 1))) =
          b ^ (L + 1) * (d.1 * b ^ (M - k - (L + 1))) by ring,
        Nat.mul_add_mod]
    simp only [Pn, Pr, hmod_n]
  have hn_K_iff : Pn K ↔ d = d₀ ∧ r / b ^ K = wordVal b w' := by
    have hpowM : b ^ M = b ^ L * b ^ K := by rw [← pow_add, Nat.add_sub_of_le hM]
    have hr_div_lt : r / b ^ K < b ^ L := by
      rw [Nat.div_lt_iff_lt_mul (pow_pos hb_pos K), ← hpowM]; exact hr
    have hdiv_n : n / b ^ K = d.1 * b ^ L + r / b ^ K := by
      change (d.1 * b ^ M + r) / b ^ K = _
      rw [hpowM, show d.1 * (b ^ L * b ^ K) = b ^ K * (d.1 * b ^ L) by ring,
        Nat.mul_add_div (pow_pos hb_pos K)]
    have hn_div_lt : d.1 * b ^ L + r / b ^ K < b ^ (L + 1) := by
      rw [pow_succ']
      calc
        d.1 * b ^ L + r / b ^ K < d.1 * b ^ L + b ^ L := by omega
        _ = (d.1 + 1) * b ^ L := by ring
        _ ≤ b * b ^ L := Nat.mul_le_mul_right _ d.isLt
    dsimp only [Pn]
    rw [hdiv_n, Nat.mod_eq_of_lt hn_div_lt, wordVal_cons]
    exact ⟨fun heq ↦ let hu := div_mod_unique_of_lt hr_div_lt (wordVal_lt_pow b w') heq
        ⟨Fin.ext hu.1, hu.2⟩,
      fun ⟨hd_eq, hr_eq⟩ ↦ by rw [hd_eq, hr_eq]⟩
  have hr_eq_rangeK :
      (Finset.range (M + 1)).filter Pr = (Finset.range K).filter Pr :=
    filter_range_eq_of_forall_ge (le_trans (Nat.sub_le M L) (Nat.le_succ M)) Pr fun k hkK hkM ↦
      div_pow_mod_ne_wordVal hb hd₀ w' hr (Nat.lt_succ_iff.mp hkM) (by omega)
  have hn_low_eq : (Finset.range K).filter Pn = (Finset.range K).filter Pr := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range]; exact and_congr_right (hlow k)
  by_cases hC : d = d₀ ∧ r / b ^ K = wordVal b w'
  · have hn_eq_insert :
        (Finset.range (M + 1)).filter Pn = insert K ((Finset.range K).filter Pn) := by
      ext k
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hkM, hkPn⟩
        by_cases hkK : k < K
        · exact Or.inr ⟨hkK, hkPn⟩
        · rcases eq_or_lt_of_le (Nat.not_lt.mp hkK) with rfl | hgt
          · exact Or.inl rfl
          · exact False.elim (div_pow_mod_ne_wordVal hb hd₀ w' hn_lt (le_of_lt hkM)
              (by omega) hkPn)
      · rintro (rfl | ⟨hkK, hkPn⟩)
        · exact ⟨Nat.lt_succ_of_le (Nat.sub_le M L), hn_K_iff.mpr hC⟩
        · exact ⟨lt_of_lt_of_le hkK (le_trans (Nat.sub_le M L) (Nat.le_succ M)), hkPn⟩
    have hK_not_mem : K ∉ (Finset.range K).filter Pn := by simp
    change ((Finset.range (M + 1)).filter Pn).card =
      ((Finset.range (M + 1)).filter Pr).card + if d = d₀ ∧ r / b ^ K = wordVal b w' then 1 else 0
    rw [ite_eq_left hC, hr_eq_rangeK, hn_eq_insert, Finset.card_insert_of_notMem hK_not_mem,
      hn_low_eq]
  · have hn_eq_rangeK :
        (Finset.range (M + 1)).filter Pn = (Finset.range K).filter Pn :=
      filter_range_eq_of_forall_ge (le_trans (Nat.sub_le M L) (Nat.le_succ M)) Pn fun k hkK hkM ↦ by
        rcases eq_or_lt_of_le hkK with rfl | hgt
        · exact fun hkPn ↦ hC (hn_K_iff.mp hkPn)
        · exact div_pow_mod_ne_wordVal hb hd₀ w' hn_lt (le_of_lt hkM) (by omega)
    change ((Finset.range (M + 1)).filter Pn).card =
      ((Finset.range (M + 1)).filter Pr).card + if d = d₀ ∧ r / b ^ K = wordVal b w' then 1 else 0
    rw [ite_eq_right (fun h ↦ False.elim (hC h)), hr_eq_rangeK, hn_eq_rangeK, hn_low_eq, add_zero]

/-! ### Finite Weighted Subsets, Digital Sequences, and Generalized Pattern Sequences -/

/-- A finite real-weighted set `S : List (Fin b) →₀ ℝ` is valid if every word in its support
is non-all-zero. -/
def IsValidWeightedSet {b : ℕ} (S : List (Fin b) →₀ ℝ) : Prop :=
  ∀ w ∈ S.support, IsNonAllZeroWord w

/-- Unfolding characterization of `IsValidWeightedSet`. -/
theorem isValidWeightedSet_def {b : ℕ} (S : List (Fin b) →₀ ℝ) :
    IsValidWeightedSet S ↔ ∀ w ∈ S.support, IsNonAllZeroWord w := Iff.rfl

/-- Pointwise characterization of `IsValidWeightedSet`. -/
theorem isValidWeightedSet_iff {b : ℕ} (S : List (Fin b) →₀ ℝ) :
    IsValidWeightedSet S ↔ ∀ w, S w ≠ 0 → IsNonAllZeroWord w := by
  simp only [IsValidWeightedSet, Finsupp.mem_support_iff]

/-- The zero weighted set is valid. -/
@[simp]
theorem isValidWeightedSet_zero (b : ℕ) :
    IsValidWeightedSet (0 : List (Fin b) →₀ ℝ) := by
  simp [IsValidWeightedSet]

/-- Validity of weighted sets is closed under addition. -/
theorem IsValidWeightedSet.add {b : ℕ} {S₁ S₂ : List (Fin b) →₀ ℝ}
    (h₁ : IsValidWeightedSet S₁) (h₂ : IsValidWeightedSet S₂) :
    IsValidWeightedSet (S₁ + S₂) := by
  classical
  intro w hw
  rcases Finset.mem_union.mp (Finsupp.support_add hw) with h | h
  · exact h₁ w h
  · exact h₂ w h

/-- A singleton weighted set supported on a non-all-zero word is valid. -/
theorem isValidWeightedSet_single {b : ℕ} {w : List (Fin b)} (hw : IsNonAllZeroWord w)
    (c : ℝ) : IsValidWeightedSet (Finsupp.single w c) := by
  intro u hu
  rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hu)]
  exact hw

/-- A finite real-weighted set `S : List (Fin b) →₀ ℝ` is proper if every word in its support
is proper (nonempty without leading zero). -/
def IsProperWeightedSet {b : ℕ} (S : List (Fin b) →₀ ℝ) : Prop :=
  ∀ w ∈ S.support, IsProperWord w

/-- Unfolding characterization of `IsProperWeightedSet`. -/
theorem isProperWeightedSet_def {b : ℕ} (S : List (Fin b) →₀ ℝ) :
    IsProperWeightedSet S ↔ ∀ w ∈ S.support, IsProperWord w := Iff.rfl

/-- Pointwise characterization of `IsProperWeightedSet`. -/
theorem isProperWeightedSet_iff {b : ℕ} (S : List (Fin b) →₀ ℝ) :
    IsProperWeightedSet S ↔ ∀ w, S w ≠ 0 → IsProperWord w := by
  simp only [IsProperWeightedSet, Finsupp.mem_support_iff]

/-- Every proper weighted set is valid. -/
theorem IsProperWeightedSet.isValidWeightedSet {b : ℕ} {S : List (Fin b) →₀ ℝ}
    (hS : IsProperWeightedSet S) : IsValidWeightedSet S :=
  fun w hw ↦ (hS w hw).isNonAllZeroWord

/-- The zero weighted set is proper. -/
@[simp]
theorem isProperWeightedSet_zero (b : ℕ) :
    IsProperWeightedSet (0 : List (Fin b) →₀ ℝ) := by
  simp [IsProperWeightedSet]

/-- Properness of weighted sets is closed under addition. -/
theorem IsProperWeightedSet.add {b : ℕ} {S₁ S₂ : List (Fin b) →₀ ℝ}
    (h₁ : IsProperWeightedSet S₁) (h₂ : IsProperWeightedSet S₂) :
    IsProperWeightedSet (S₁ + S₂) := by
  classical
  intro w hw
  rcases Finset.mem_union.mp (Finsupp.support_add hw) with h | h
  · exact h₁ w h
  · exact h₂ w h

/-- Properness of weighted sets is closed under subtraction. -/
theorem IsProperWeightedSet.sub {b : ℕ} {S₁ S₂ : List (Fin b) →₀ ℝ}
    (h₁ : IsProperWeightedSet S₁) (h₂ : IsProperWeightedSet S₂) :
    IsProperWeightedSet (S₁ - S₂) := by
  classical
  intro w hw
  rcases Finset.mem_union.mp (Finsupp.support_sub hw) with h | h
  · exact h₁ w h
  · exact h₂ w h

/-- Properness of weighted sets is closed under real scalar multiplication. -/
theorem IsProperWeightedSet.smul {b : ℕ} (c : ℝ) {S : List (Fin b) →₀ ℝ}
    (hS : IsProperWeightedSet S) : IsProperWeightedSet (c • S) :=
  fun w hw ↦ hS w (Finsupp.support_smul hw)

/-- A singleton weighted set supported on a proper word is proper. -/
theorem isProperWeightedSet_single {b : ℕ} {w : List (Fin b)} (hw : IsProperWord w)
    (c : ℝ) : IsProperWeightedSet (Finsupp.single w c) := by
  intro u hu
  rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hu)]
  exact hw

/-- Maximum word length among words in the support of `S` (and `0` if `S = 0`). -/
def maxWordLen {b : ℕ} (S : List (Fin b) →₀ ℝ) : ℕ :=
  S.support.sup List.length

/-- Unfolding formula for `maxWordLen`. -/
theorem maxWordLen_def {b : ℕ} (S : List (Fin b) →₀ ℝ) :
    maxWordLen S = S.support.sup List.length := rfl

/-- The zero weighted set has maximum word length `0`. -/
@[simp, grind =]
theorem maxWordLen_zero (b : ℕ) : maxWordLen (0 : List (Fin b) →₀ ℝ) = 0 := by
  simp [maxWordLen]

/-- Every word in the support of `S` has length at most `maxWordLen S`. -/
theorem length_le_maxWordLen {b : ℕ} {S : List (Fin b) →₀ ℝ} {w : List (Fin b)}
    (hw : w ∈ S.support) : w.length ≤ maxWordLen S :=
  Finset.le_sup hw

/-- A nonzero valid weighted set has maximum word length at least `1`. -/
theorem one_le_maxWordLen_of_ne_zero {b : ℕ} {S : List (Fin b) →₀ ℝ}
    (hS : IsValidWeightedSet S) (hne : S ≠ 0) : 1 ≤ maxWordLen S := by
  obtain ⟨w, hw⟩ := Finsupp.support_nonempty_iff.mpr hne
  exact le_trans (hS w hw).length_pos (length_le_maxWordLen hw)

/-- Upper bound characterization for `maxWordLen`. -/
theorem maxWordLen_le_iff {b : ℕ} {S : List (Fin b) →₀ ℝ} {N : ℕ} :
    maxWordLen S ≤ N ↔ ∀ w ∈ S.support, w.length ≤ N :=
  Finset.sup_le_iff

/-- `maxWordLen` of a sum is at most the maximum of the two `maxWordLen`s. -/
theorem maxWordLen_add_le {b : ℕ} (S₁ S₂ : List (Fin b) →₀ ℝ) :
    maxWordLen (S₁ + S₂) ≤ max (maxWordLen S₁) (maxWordLen S₂) := by
  classical
  rw [maxWordLen_le_iff]
  intro w hw
  rcases Finset.mem_union.mp (Finsupp.support_add hw) with h | h
  · exact le_trans (length_le_maxWordLen h) (le_max_left _ _)
  · exact le_trans (length_le_maxWordLen h) (le_max_right _ _)

/-- `maxWordLen` of a difference is at most the maximum of the two `maxWordLen`s. -/
theorem maxWordLen_sub_le {b : ℕ} (S₁ S₂ : List (Fin b) →₀ ℝ) :
    maxWordLen (S₁ - S₂) ≤ max (maxWordLen S₁) (maxWordLen S₂) := by
  classical
  rw [maxWordLen_le_iff]
  intro w hw
  rcases Finset.mem_union.mp (Finsupp.support_sub hw) with h | h
  · exact le_trans (length_le_maxWordLen h) (le_max_left _ _)
  · exact le_trans (length_le_maxWordLen h) (le_max_right _ _)

/-- `maxWordLen` of a singleton is at most the word's length. -/
theorem maxWordLen_single_le {b : ℕ} (w : List (Fin b)) (c : ℝ) :
    maxWordLen (Finsupp.single w c) ≤ w.length := by
  rw [maxWordLen_le_iff]
  intro u hu
  rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hu)]

/-- Digital sequence `e_{b,S}(n)` associated to a finite weighted set `S`. -/
noncomputable def digitalSeq (b : ℕ) (S : List (Fin b) →₀ ℝ) (n : ℕ) : ℝ :=
  S.sum (fun w c ↦ c * (blockCount b w n : ℝ))

/-- Unfolding formula for `digitalSeq`. -/
theorem digitalSeq_def (b : ℕ) (S : List (Fin b) →₀ ℝ) (n : ℕ) :
    digitalSeq b S n = S.sum (fun w c ↦ c * (blockCount b w n : ℝ)) := rfl

/-- The digital sequence of the zero weighted set vanishes identically. -/
@[simp, grind =]
theorem digitalSeq_zero (b n : ℕ) : digitalSeq b (0 : List (Fin b) →₀ ℝ) n = 0 := rfl

/-- `digitalSeq` is additive in the weighted set `S`. -/
@[simp, grind =]
theorem digitalSeq_add (b : ℕ) (S₁ S₂ : List (Fin b) →₀ ℝ) (n : ℕ) :
    digitalSeq b (S₁ + S₂) n = digitalSeq b S₁ n + digitalSeq b S₂ n := by
  rw [digitalSeq]
  exact Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ c₁ c₂ ↦ add_mul c₁ c₂ _)

/-- `digitalSeq` respects subtraction of weighted sets. -/
@[simp, grind =]
theorem digitalSeq_sub (b : ℕ) (S₁ S₂ : List (Fin b) →₀ ℝ) (n : ℕ) :
    digitalSeq b (S₁ - S₂) n = digitalSeq b S₁ n - digitalSeq b S₂ n := by
  have h := digitalSeq_add b (S₁ - S₂) S₂ n
  rw [sub_add_cancel] at h
  linarith

/-- `digitalSeq` commutes with scalar multiplication of the weighted set. -/
@[simp, grind =]
theorem digitalSeq_smul (b : ℕ) (r : ℝ) (S : List (Fin b) →₀ ℝ) (n : ℕ) :
    digitalSeq b (r • S) n = r * digitalSeq b S n := by
  rw [digitalSeq, Finsupp.sum, digitalSeq, Finsupp.sum, Finset.mul_sum,
    Finset.sum_subset Finsupp.support_smul]
  · refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
  · intro w _ hnot
    rw [Finsupp.notMem_support_iff.mp hnot, zero_mul]

/-- Evaluation of `digitalSeq` on a singleton weighted set. -/
@[simp, grind =]
theorem digitalSeq_single (b : ℕ) (w : List (Fin b)) (c : ℝ) (n : ℕ) :
    digitalSeq b (Finsupp.single w c) n = c * (blockCount b w n : ℝ) := by
  simp [digitalSeq, Finsupp.sum_single_index]

/-- Every digital sequence vanishes at `0`. -/
@[simp, grind =]
theorem digitalSeq_zero_right (b : ℕ) (S : List (Fin b) →₀ ℝ) :
    digitalSeq b S 0 = 0 := by
  simp [digitalSeq, Finsupp.sum]

/-- Generalized pattern sequence `a_{b,m,w}(n)` for a single word `w`. -/
noncomputable def wordPatternSeq (b m : ℕ) (w : List (Fin b)) (n : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (blockCount b w n : ℂ) / (m : ℂ))

/-- Unfolding formula for `wordPatternSeq`. -/
theorem wordPatternSeq_def (b m : ℕ) (w : List (Fin b)) (n : ℕ) :
    wordPatternSeq b m w n =
      Complex.exp (2 * Real.pi * Complex.I * (blockCount b w n : ℂ) / (m : ℂ)) := rfl

/-- Generalized pattern sequence `a_{b,m,S}(n)` for a finite weighted set `S`. -/
noncomputable def patternSeq (b m : ℕ) (S : List (Fin b) →₀ ℝ) (n : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (digitalSeq b S n : ℂ) / (m : ℂ))

/-- Unfolding formula for `patternSeq`. -/
theorem patternSeq_def (b m : ℕ) (S : List (Fin b) →₀ ℝ) (n : ℕ) :
    patternSeq b m S n =
      Complex.exp (2 * Real.pi * Complex.I * (digitalSeq b S n : ℂ) / (m : ℂ)) := rfl

/-- Every value of `patternSeq` lies on the unit circle. -/
@[simp, grind =]
theorem norm_patternSeq (b m : ℕ) (S : List (Fin b) →₀ ℝ) (n : ℕ) :
    ‖patternSeq b m S n‖ = 1 := by
  have hexp : (2 * Real.pi * Complex.I * (digitalSeq b S n : ℂ) / (m : ℂ)) =
      ((2 * Real.pi * digitalSeq b S n / (m : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [patternSeq, hexp, Complex.norm_exp_ofReal_mul_I]

/-- Every value of `wordPatternSeq` lies on the unit circle. -/
@[simp, grind =]
theorem norm_wordPatternSeq (b m : ℕ) (w : List (Fin b)) (n : ℕ) :
    ‖wordPatternSeq b m w n‖ = 1 := by
  have hexp : (2 * Real.pi * Complex.I * (blockCount b w n : ℂ) / (m : ℂ)) =
      ((2 * Real.pi * (blockCount b w n : ℝ) / (m : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [wordPatternSeq, hexp, Complex.norm_exp_ofReal_mul_I]

/-- Every generalized pattern sequence takes the value `1` at `0`. -/
@[simp, grind =]
theorem patternSeq_zero_right (b m : ℕ) (S : List (Fin b) →₀ ℝ) :
    patternSeq b m S 0 = 1 := by
  simp [patternSeq]

/-- The generalized pattern sequence of the zero weighted set is identically `1`. -/
@[simp, grind =]
theorem patternSeq_zero_set (b m n : ℕ) :
    patternSeq b m (0 : List (Fin b) →₀ ℝ) n = 1 := by
  simp [patternSeq]

/-- On a singleton with weight `1`, `patternSeq` agrees with `wordPatternSeq`. -/
@[simp, grind =]
theorem patternSeq_single_one (b m : ℕ) (w : List (Fin b)) (n : ℕ) :
    patternSeq b m (Finsupp.single w 1) n = wordPatternSeq b m w n := by
  simp [patternSeq, wordPatternSeq]

/-! ### Orthogonality and Zero-Mean Property -/

/-- Two real sequences `f` and `g` are orthogonal if `(1 / N) * ∑_{n=0}^N f n * g n → 0`. -/
def AreOrthogonalRealSeq (f g : ℕ → ℝ) : Prop :=
  Filter.Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) * ∑ n ∈ Finset.range (N + 1), f n * g n)
    Filter.atTop (nhds 0)

/-- Unfolding characterization of `AreOrthogonalRealSeq`. -/
theorem areOrthogonalRealSeq_def (f g : ℕ → ℝ) :
    AreOrthogonalRealSeq f g ↔
      Filter.Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) * ∑ n ∈ Finset.range (N + 1), f n * g n)
        Filter.atTop (nhds 0) := Iff.rfl

/-- Two complex sequences `f` and `g` are orthogonal if `(1 / N) * ∑_{n=0}^N f n * g n → 0`. -/
def AreOrthogonalSeq (f g : ℕ → ℂ) : Prop :=
  Filter.Tendsto (fun N : ℕ ↦ (1 / (N : ℂ)) * ∑ n ∈ Finset.range (N + 1), f n * g n)
    Filter.atTop (nhds 0)

/-- Unfolding characterization of `AreOrthogonalSeq`. -/
theorem areOrthogonalSeq_def (f g : ℕ → ℂ) :
    AreOrthogonalSeq f g ↔
      Filter.Tendsto (fun N : ℕ ↦ (1 / (N : ℂ)) * ∑ n ∈ Finset.range (N + 1), f n * g n)
        Filter.atTop (nhds 0) := Iff.rfl

/-- Property `(⋆)` for `patternSeq b m S`: `(1 / N) * ∑_{n=0}^N a_{b,m,S}(n) → 0`. -/
def HasZeroMeanProperty (b m : ℕ) (S : List (Fin b) →₀ ℝ) : Prop :=
  Filter.Tendsto (fun N : ℕ ↦ (1 / (N : ℂ)) * ∑ n ∈ Finset.range (N + 1), patternSeq b m S n)
    Filter.atTop (nhds 0)

/-- Unfolding characterization of `HasZeroMeanProperty`. -/
theorem hasZeroMeanProperty_def (b m : ℕ) (S : List (Fin b) →₀ ℝ) :
    HasZeroMeanProperty b m S ↔
      Filter.Tendsto (fun N : ℕ ↦ (1 / (N : ℂ)) * ∑ n ∈ Finset.range (N + 1), patternSeq b m S n)
        Filter.atTop (nhds 0) := Iff.rfl

/-- The zero-mean property over `0 ≤ n ≤ N` is equivalent to the same limit over
`0 ≤ n < N`. -/
theorem hasZeroMeanProperty_iff_range (b m : ℕ) (S : List (Fin b) →₀ ℝ) :
    HasZeroMeanProperty b m S ↔
      Filter.Tendsto (fun N : ℕ ↦ (1 / (N : ℂ)) * ∑ n ∈ Finset.range N, patternSeq b m S n)
        Filter.atTop (nhds 0) := by
  have hdiff_tendsto :
      Filter.Tendsto (fun N : ℕ ↦ (1 / (N : ℂ)) * patternSeq b m S N)
        Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun N : ℕ ↦ ‖(1 / (N : ℂ)) * patternSeq b m S N‖) =
        fun N : ℕ ↦ 1 / (N : ℝ) := by
      ext N; simp [norm_patternSeq]
    rw [hnorm]
    exact tendsto_one_div_atTop_nhds_zero_nat
  have hdiff_eq :
      (fun N : ℕ ↦ (1 / (N : ℂ)) * ∑ n ∈ Finset.range (N + 1), patternSeq b m S n) =
        fun N : ℕ ↦
          (1 / (N : ℂ)) * ∑ n ∈ Finset.range N, patternSeq b m S n +
            (1 / (N : ℂ)) * patternSeq b m S N := by
    ext N; rw [Finset.sum_range_succ, mul_add]
  have hsub_eq :
      (fun N : ℕ ↦ (1 / (N : ℂ)) * ∑ n ∈ Finset.range N, patternSeq b m S n) =
        fun N : ℕ ↦
          (1 / (N : ℂ)) * ∑ n ∈ Finset.range (N + 1), patternSeq b m S n -
            (1 / (N : ℂ)) * patternSeq b m S N := by
    ext N; rw [Finset.sum_range_succ, mul_add, add_sub_cancel_right]
  rw [HasZeroMeanProperty]
  constructor
  · intro h; rw [hsub_eq]; simpa only [sub_zero] using h.sub hdiff_tendsto
  · intro h; rw [hdiff_eq]; simpa only [add_zero] using h.add hdiff_tendsto

/-! ### Window Functions -/

/-- Lower normalized window endpoint `α¹_w = (w')_b / b ^ (|w| - 1)`. -/
noncomputable def alpha1 (b : ℕ) (w : List (Fin b)) : ℝ :=
  (wordVal b w.tail : ℝ) / ((b : ℝ) ^ (w.length - 1))

/-- Unfolding formula for `alpha1`. -/
theorem alpha1_def (b : ℕ) (w : List (Fin b)) :
    alpha1 b w = (wordVal b w.tail : ℝ) / ((b : ℝ) ^ (w.length - 1)) := rfl

/-- Upper normalized window endpoint `α²_w = ((w')_b + 1) / b ^ (|w| - 1)`. -/
noncomputable def alpha2 (b : ℕ) (w : List (Fin b)) : ℝ :=
  ((wordVal b w.tail : ℝ) + 1) / ((b : ℝ) ^ (w.length - 1))

/-- Unfolding formula for `alpha2`. -/
theorem alpha2_def (b : ℕ) (w : List (Fin b)) :
    alpha2 b w = ((wordVal b w.tail : ℝ) + 1) / ((b : ℝ) ^ (w.length - 1)) := rfl

private lemma nat_cast_lt_add_one (a i : ℕ) : (a : ℝ) < (i : ℝ) + 1 ↔ a ≤ i := by
  rw [← Nat.lt_succ_iff]
  exact_mod_cast (Iff.rfl : a < i + 1 ↔ a < i + 1)

private lemma nat_cast_add_one_le (i c : ℕ) : (i : ℝ) + 1 ≤ (c : ℝ) ↔ i < c := by
  rw [← Nat.succ_le_iff]
  exact_mod_cast (Iff.rfl : i + 1 ≤ c ↔ i + 1 ≤ c)

/-- Equivalence between falling into the `(α¹_w, α²_w]` window of length `b ^ M` and having the
top `w.tail.length` digits of `i` in base `b` match `w.tail`. -/
theorem inWindow_pow_iff {b : ℕ} (hb : 1 < b) (w : List (Fin b)) {M : ℕ}
    (hM : w.tail.length ≤ M) (i : ℕ) :
    alpha1 b w * (b ^ M : ℝ) < (i : ℝ) + 1 ∧ (i : ℝ) + 1 ≤ alpha2 b w * (b ^ M : ℝ) ↔
      i / b ^ (M - w.tail.length) = wordVal b w.tail := by
  have hb_pos_nat : 0 < b := zero_lt_one.trans hb
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb_pos_nat
  have hlen : w.length - 1 = w.tail.length := List.length_tail.symm
  have hMK : M = (M - w.tail.length) + w.tail.length := (Nat.sub_add_cancel hM).symm
  have hpowL_pos : (0 : ℝ) < (b : ℝ) ^ w.tail.length := pow_pos hb_pos w.tail.length
  have hpowM : (b ^ M : ℝ) = (b : ℝ) ^ (M - w.tail.length) * (b : ℝ) ^ w.tail.length := by
    conv_lhs => rw [hMK, pow_add]
  have halpha1 : alpha1 b w * (b ^ M : ℝ) =
      ((wordVal b w.tail * b ^ (M - w.tail.length) : ℕ) : ℝ) := by
    rw [alpha1, hlen, hpowM, mul_comm ((b : ℝ) ^ (M - w.tail.length)), ← mul_assoc,
      div_mul_cancel₀ _ hpowL_pos.ne']
    norm_cast
  have halpha2 : alpha2 b w * (b ^ M : ℝ) =
      (((wordVal b w.tail + 1) * b ^ (M - w.tail.length) : ℕ) : ℝ) := by
    rw [alpha2, hlen, hpowM, mul_comm ((b : ℝ) ^ (M - w.tail.length)), ← mul_assoc,
      div_mul_cancel₀ _ hpowL_pos.ne']
    norm_cast
  rw [halpha1, halpha2, nat_cast_lt_add_one, nat_cast_add_one_le]
  have hK_pos : 0 < b ^ (M - w.tail.length) := pow_pos hb_pos_nat _
  constructor
  · rintro ⟨h1, h2⟩
    have hle : wordVal b w.tail ≤ i / b ^ (M - w.tail.length) :=
      (Nat.le_div_iff_mul_le hK_pos).mpr h1
    have hlt : i / b ^ (M - w.tail.length) < wordVal b w.tail + 1 :=
      (Nat.div_lt_iff_lt_mul hK_pos).mpr h2
    omega
  · intro hdiv
    rw [← hdiv]
    refine ⟨Nat.div_mul_le_self i _, ?_⟩
    rw [Nat.succ_mul]
    exact Nat.lt_div_mul_add hK_pos

/-- Single-word window operator `φ_{b,m,w}` acting on finite complex lists `v : List ℂ`. -/
noncomputable def wordWindowFun (b m : ℕ) (w : List (Fin b)) (v : List ℂ) : List ℂ :=
  List.ofFn (fun i : Fin v.length ↦
    if alpha1 b w * (v.length : ℝ) < (i.1 : ℝ) + 1 ∧ (i.1 : ℝ) + 1 ≤ alpha2 b w * (v.length : ℝ)
    then Complex.exp (2 * Real.pi * Complex.I / (m : ℂ)) * v[i.1]
    else v[i.1])

/-- Unfolding formula for `wordWindowFun`. -/
theorem wordWindowFun_def (b m : ℕ) (w : List (Fin b)) (v : List ℂ) :
    wordWindowFun b m w v =
      List.ofFn (fun i : Fin v.length ↦
        if alpha1 b w * (v.length : ℝ) < (i.1 : ℝ) + 1 ∧
            (i.1 : ℝ) + 1 ≤ alpha2 b w * (v.length : ℝ)
        then Complex.exp (2 * Real.pi * Complex.I / (m : ℂ)) * v[i.1]
        else v[i.1]) := rfl

/-- Phase multiplier applied at coordinate `i` of a length-`len` list by `windowFun b m S`. -/
noncomputable def windowPhase (b m : ℕ) (S : List (Fin b) →₀ ℝ) (len i : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I *
    ((∑ w ∈ S.support with
      alpha1 b w * (len : ℝ) < (i : ℝ) + 1 ∧ (i : ℝ) + 1 ≤ alpha2 b w * (len : ℝ),
      S w : ℝ) : ℂ) / (m : ℂ))

/-- Unfolding formula for `windowPhase`. -/
theorem windowPhase_def (b m : ℕ) (S : List (Fin b) →₀ ℝ) (len i : ℕ) :
    windowPhase b m S len i =
      Complex.exp (2 * Real.pi * Complex.I *
        ((∑ w ∈ S.support with
          alpha1 b w * (len : ℝ) < (i : ℝ) + 1 ∧ (i : ℝ) + 1 ≤ alpha2 b w * (len : ℝ),
          S w : ℝ) : ℂ) / (m : ℂ)) := rfl

/-- Window operator `φ_{b,m,S}` associated to a finite weighted set `S`. -/
noncomputable def windowFun (b m : ℕ) (S : List (Fin b) →₀ ℝ) (v : List ℂ) : List ℂ :=
  List.ofFn (fun i : Fin v.length ↦ windowPhase b m S v.length i.1 * v[i.1])

/-- Unfolding formula for `windowFun`. -/
theorem windowFun_def (b m : ℕ) (S : List (Fin b) →₀ ℝ) (v : List ℂ) :
    windowFun b m S v =
      List.ofFn (fun i : Fin v.length ↦ windowPhase b m S v.length i.1 * v[i.1]) := rfl

/-- Every window phase factor has unit modulus. -/
@[simp, grind =]
theorem norm_windowPhase (b m : ℕ) (S : List (Fin b) →₀ ℝ) (len i : ℕ) :
    ‖windowPhase b m S len i‖ = 1 := by
  let x : ℝ := ∑ w ∈ S.support with
    alpha1 b w * (len : ℝ) < (i : ℝ) + 1 ∧ (i : ℝ) + 1 ≤ alpha2 b w * (len : ℝ), S w
  have hexp : 2 * Real.pi * Complex.I * (x : ℂ) / (m : ℂ) =
      ((2 * Real.pi * x / (m : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [windowPhase]
  change ‖Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) / (m : ℂ))‖ = 1
  rw [hexp, Complex.norm_exp_ofReal_mul_I]

/-- `wordWindowFun` preserves list length. -/
@[simp, grind =]
theorem length_wordWindowFun (b m : ℕ) (w : List (Fin b)) (v : List ℂ) :
    (wordWindowFun b m w v).length = v.length := by
  simp [wordWindowFun]

/-- `windowFun` preserves list length. -/
@[simp, grind =]
theorem length_windowFun (b m : ℕ) (S : List (Fin b) →₀ ℝ) (v : List ℂ) :
    (windowFun b m S v).length = v.length := by
  simp [windowFun]

/-- Coordinate formula for `wordWindowFun`. -/
theorem getElem_wordWindowFun (b m : ℕ) (w : List (Fin b)) (v : List ℂ) {i : ℕ}
    (hi : i < v.length) :
    (wordWindowFun b m w v)[i]'(by rw [length_wordWindowFun]; exact hi) =
      if alpha1 b w * (v.length : ℝ) < (i : ℝ) + 1 ∧ (i : ℝ) + 1 ≤ alpha2 b w * (v.length : ℝ)
      then Complex.exp (2 * Real.pi * Complex.I / (m : ℂ)) * v[i]
      else v[i] := by
  simp [wordWindowFun]

/-- Coordinate formula for `windowFun`. -/
theorem getElem_windowFun (b m : ℕ) (S : List (Fin b) →₀ ℝ) (v : List ℂ) {i : ℕ}
    (hi : i < v.length) :
    (windowFun b m S v)[i]'(by rw [length_windowFun]; exact hi) =
      windowPhase b m S v.length i * v[i] := by
  simp [windowFun]

/-- The window operator of the zero weighted set is the identity. -/
@[simp, grind =]
theorem windowFun_zero (b m : ℕ) (v : List ℂ) :
    windowFun b m (0 : List (Fin b) →₀ ℝ) v = v := by
  refine List.ext_getElem (length_windowFun b m 0 v) fun i hi _ ↦ ?_
  rw [getElem_windowFun b m 0 v (by simpa [length_windowFun] using hi)]
  simp [windowPhase]

/-- The window operator of a unit singleton equals `wordWindowFun`. -/
@[simp, grind =]
theorem windowFun_single_one (b m : ℕ) (w : List (Fin b)) (v : List ℂ) :
    windowFun b m (Finsupp.single w 1) v = wordWindowFun b m w v := by
  refine List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_
  have hi : i < v.length := by simpa using hi₁
  rw [getElem_windowFun b m (Finsupp.single w 1) v hi, getElem_wordWindowFun b m w v hi]
  have hsum :
      (∑ u ∈ (Finsupp.single w (1 : ℝ)).support with
        alpha1 b u * (v.length : ℝ) < (i : ℝ) + 1 ∧
          (i : ℝ) + 1 ≤ alpha2 b u * (v.length : ℝ),
        (Finsupp.single w (1 : ℝ)) u) =
        if alpha1 b w * (v.length : ℝ) < (i : ℝ) + 1 ∧
            (i : ℝ) + 1 ≤ alpha2 b w * (v.length : ℝ)
        then 1 else 0 := by
    rw [Finset.sum_filter]
    change (Finsupp.single w (1 : ℝ)).sum (fun u c ↦
      if alpha1 b u * (v.length : ℝ) < (i : ℝ) + 1 ∧
          (i : ℝ) + 1 ≤ alpha2 b u * (v.length : ℝ)
      then c else 0) = _
    exact Finsupp.sum_single_index (by simp)
  rw [windowPhase, hsum]
  by_cases hwin :
      alpha1 b w * (v.length : ℝ) < (i : ℝ) + 1 ∧ (i : ℝ) + 1 ≤ alpha2 b w * (v.length : ℝ)
  · simp [hwin]
  · simp [hwin]

/-- Additivity of `windowFun`: `φ_{b,m,S₁+S₂} = φ_{b,m,S₁} ∘ φ_{b,m,S₂}`. -/
theorem windowFun_add (b m : ℕ) (S₁ S₂ : List (Fin b) →₀ ℝ) (v : List ℂ) :
    windowFun b m (S₁ + S₂) v = windowFun b m S₁ (windowFun b m S₂ v) := by
  refine List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_
  have hi : i < v.length := by simpa using hi₁
  rw [getElem_windowFun b m (S₁ + S₂) v hi,
    getElem_windowFun b m S₁ (windowFun b m S₂ v) (by simpa using hi),
    getElem_windowFun b m S₂ v hi, length_windowFun, ← mul_assoc]
  congr 1
  let P : List (Fin b) → Prop := fun w ↦
    alpha1 b w * (v.length : ℝ) < (i : ℝ) + 1 ∧ (i : ℝ) + 1 ≤ alpha2 b w * (v.length : ℝ)
  have hsum_eq : ∀ S : List (Fin b) →₀ ℝ,
      (∑ w ∈ S.support with P w, S w) = S.sum (fun w c ↦ if P w then c else 0) := by
    intro S; rw [Finset.sum_filter, Finsupp.sum]
  have hadd_sum :
      (∑ w ∈ (S₁ + S₂).support with P w, (S₁ + S₂) w) =
        (∑ w ∈ S₁.support with P w, S₁ w) + (∑ w ∈ S₂.support with P w, S₂ w) := by
    rw [hsum_eq (S₁ + S₂), hsum_eq S₁, hsum_eq S₂]
    exact Finsupp.sum_add_index' (fun _ ↦ by simp)
      (fun _ c₁ c₂ ↦ by split_ifs <;> simp)
  rw [windowPhase, windowPhase, windowPhase, ← Complex.exp_add]
  congr 1
  have hsum_c :
      ((∑ w ∈ (S₁ + S₂).support with P w, (S₁ + S₂) w : ℝ) : ℂ) =
        ((∑ w ∈ S₁.support with P w, S₁ w : ℝ) : ℂ) +
          ((∑ w ∈ S₂.support with P w, S₂ w : ℝ) : ℂ) := by
    exact_mod_cast hadd_sum
  change 2 * Real.pi * Complex.I *
      ((∑ w ∈ (S₁ + S₂).support with P w, (S₁ + S₂) w : ℝ) : ℂ) / (m : ℂ) =
    2 * Real.pi * Complex.I * ((∑ w ∈ S₁.support with P w, S₁ w : ℝ) : ℂ) / (m : ℂ) +
      2 * Real.pi * Complex.I * ((∑ w ∈ S₂.support with P w, S₂ w : ℝ) : ℂ) / (m : ℂ)
  rw [hsum_c]; ring

/-- For a natural weight `k`, `windowFun` of `Finsupp.single w k` equals the `k`-fold iterate
of `wordWindowFun b m w`. -/
theorem windowFun_single_nat (b m : ℕ) (w : List (Fin b)) (k : ℕ) (v : List ℂ) :
    windowFun b m (Finsupp.single w (k : ℝ)) v = (wordWindowFun b m w)^[k] v := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, Finsupp.single_zero, windowFun_zero, Function.iterate_zero, id_eq]
  | succ k ih =>
    rw [Nat.cast_succ, add_comm, Finsupp.single_add, windowFun_add, windowFun_single_one, ih,
      Function.iterate_succ_apply']

/-! ### Multiplicativity and Reduction to Proper Weighted Sets -/

/-- Multiplicativity of generalized pattern sequences under addition of weighted sets. -/
@[simp, grind =]
theorem patternSeq_add (b m : ℕ) (S₁ S₂ : List (Fin b) →₀ ℝ) (n : ℕ) :
    patternSeq b m S₁ n * patternSeq b m S₂ n = patternSeq b m (S₁ + S₂) n := by
  simp only [patternSeq, digitalSeq_add, Complex.ofReal_add, ← Complex.exp_add]
  congr 1; ring

/-- Orthogonality of two generalized pattern sequences is equivalent to the zero-mean property
`(⋆)` of their sum weighted set. -/
theorem areOrthogonalSeq_patternSeq_iff_hasZeroMeanProperty (b m : ℕ)
    (S₁ S₂ : List (Fin b) →₀ ℝ) :
    AreOrthogonalSeq (patternSeq b m S₁) (patternSeq b m S₂) ↔
      HasZeroMeanProperty b m (S₁ + S₂) := by
  simp only [AreOrthogonalSeq, HasZeroMeanProperty, patternSeq_add]

/-- When `m = 2` and `S` has integer weights, `patternSeq b 2 S n` is real-valued. -/
theorem patternSeq_two_im_eq_zero (b : ℕ) {S : List (Fin b) →₀ ℝ}
    (hS : ∀ w, ∃ k : ℤ, S w = k) (n : ℕ) :
    (patternSeq b 2 S n).im = 0 := by
  have hint : ∃ K : ℤ, digitalSeq b S n = K := by
    choose k hk using hS
    refine ⟨∑ w ∈ S.support, k w * (blockCount b w n : ℤ), ?_⟩
    simp only [digitalSeq, Finsupp.sum, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
    exact Finset.sum_congr rfl fun w _ ↦ by rw [hk w]
  rcases hint with ⟨K, hK⟩
  rw [patternSeq, hK]
  have hexp : 2 * Real.pi * Complex.I * ((K : ℝ) : ℂ) / ((2 : ℕ) : ℂ) =
      (((K : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hexp, Complex.exp_ofReal_mul_I_im, Real.sin_int_mul_pi]

/-- For `m = 2` and integer-weighted sets `S₁, S₂`, real orthogonality of `(patternSeq b 2 S₁ ·).re`
and `(patternSeq b 2 S₂ ·).re` is equivalent to `HasZeroMeanProperty b 2 (S₁ + S₂)`. -/
theorem areOrthogonalRealSeq_patternSeq_re_iff (b : ℕ) {S₁ S₂ : List (Fin b) →₀ ℝ}
    (h₁ : ∀ w, ∃ k : ℤ, S₁ w = k) (h₂ : ∀ w, ∃ k : ℤ, S₂ w = k) :
    AreOrthogonalRealSeq (fun n ↦ (patternSeq b 2 S₁ n).re)
      (fun n ↦ (patternSeq b 2 S₂ n).re) ↔
      HasZeroMeanProperty b 2 (S₁ + S₂) := by
  have hreal : ∀ n,
      (((patternSeq b 2 S₁ n).re * (patternSeq b 2 S₂ n).re : ℝ) : ℂ) =
        patternSeq b 2 (S₁ + S₂) n := by
    intro n
    have hre₁ : ((patternSeq b 2 S₁ n).re : ℂ) = patternSeq b 2 S₁ n :=
      Complex.ext rfl (by simp [patternSeq_two_im_eq_zero b h₁ n])
    have hre₂ : ((patternSeq b 2 S₂ n).re : ℂ) = patternSeq b 2 S₂ n :=
      Complex.ext rfl (by simp [patternSeq_two_im_eq_zero b h₂ n])
    rw [Complex.ofReal_mul, hre₁, hre₂, patternSeq_add]
  have hcast :
      (fun N : ℕ ↦ (1 / (N : ℂ)) * ∑ n ∈ Finset.range (N + 1), patternSeq b 2 (S₁ + S₂) n) =
        Complex.ofReal ∘ fun N : ℕ ↦
          (1 / (N : ℝ)) * ∑ n ∈ Finset.range (N + 1),
            (patternSeq b 2 S₁ n).re * (patternSeq b 2 S₂ n).re := by
    ext N; simp [hreal]
  rw [AreOrthogonalRealSeq, HasZeroMeanProperty, hcast]
  constructor
  · intro h
    simpa only [Complex.ofReal_zero] using Complex.continuous_ofReal.continuousAt.tendsto.comp h
  · intro h
    simpa only [Function.comp_def, Complex.ofReal_re, Complex.zero_re] using
      Complex.continuous_re.continuousAt.tendsto.comp h

/-- Canonical replacement of a single word by a proper weighted combination preserving `e_{b,w}`
when `w` is non-all-zero. -/
noncomputable def properizeWord (b : ℕ) : List (Fin b) → (List (Fin b) →₀ ℝ)
  | [] => 0
  | d :: v =>
    if (d : ℕ) ≠ 0 then Finsupp.single (d :: v) 1
    else properizeWord b v -
      ∑ d' ∈ Finset.univ.filter (fun d' : Fin b ↦ (d' : ℕ) ≠ 0),
        Finsupp.single (d' :: v) 1

/-- Unfolding value of `properizeWord` on the empty word. -/
@[simp, grind =]
theorem properizeWord_nil (b : ℕ) : properizeWord b [] = 0 := rfl

/-- Unfolding formula for `properizeWord` on a cons word `d :: v`. -/
theorem properizeWord_cons (b : ℕ) (d : Fin b) (v : List (Fin b)) :
    properizeWord b (d :: v) =
      if (d : ℕ) ≠ 0 then Finsupp.single (d :: v) 1
      else properizeWord b v -
        ∑ d' ∈ Finset.univ.filter (fun d' : Fin b ↦ (d' : ℕ) ≠ 0),
          Finsupp.single (d' :: v) 1 := rfl

/-- Canonical linear map reducing any valid finite weighted set to an equivalent proper finite
weighted set by inductively eliminating leading zeros. -/
noncomputable def properize (b : ℕ) (S : List (Fin b) →₀ ℝ) : List (Fin b) →₀ ℝ :=
  S.sum (fun w c ↦ c • properizeWord b w)

/-- Unfolding formula for `properize`. -/
theorem properize_def (b : ℕ) (S : List (Fin b) →₀ ℝ) :
    properize b S = S.sum (fun w c ↦ c • properizeWord b w) := rfl

/-- `properize` sends `0` to `0`. -/
@[simp, grind =]
theorem properize_zero (b : ℕ) : properize b (0 : List (Fin b) →₀ ℝ) = 0 := rfl

/-- `properize` is additive in `S`. -/
@[simp, grind =]
theorem properize_add (b : ℕ) (S₁ S₂ : List (Fin b) →₀ ℝ) :
    properize b (S₁ + S₂) = properize b S₁ + properize b S₂ := by
  rw [properize]
  exact Finsupp.sum_add_index' (fun _ ↦ zero_smul ℝ _) (fun _ c₁ c₂ ↦ add_smul c₁ c₂ _)

private lemma isProperWeightedSet_properizeWord {b : ℕ} {w : List (Fin b)}
    (hw : IsNonAllZeroWord w) : IsProperWeightedSet (properizeWord b w) := by
  induction w with
  | nil => exact False.elim ((isNonAllZeroWord_nil b).mp hw)
  | cons d v ih =>
    rw [properizeWord_cons]
    by_cases hd : (d : ℕ) ≠ 0
    · rw [ite_eq_left hd]
      exact isProperWeightedSet_single ((isProperWord_cons d v).mpr hd) 1
    · rw [ite_eq_right (fun h ↦ False.elim (hd h))]
      have hv : IsNonAllZeroWord v :=
        ((isNonAllZeroWord_cons d v).mp hw).resolve_left hd
      refine (ih hv).sub ?_
      intro u hu
      classical
      have hsub := Finsupp.support_finsetSum
        (s := Finset.univ.filter (fun d' : Fin b ↦ (d' : ℕ) ≠ 0))
        (f := fun d' : Fin b ↦ Finsupp.single (d' :: v) (1 : ℝ)) hu
      rcases Finset.mem_biUnion.mp hsub with ⟨d', hd', hu'⟩
      exact isProperWeightedSet_single ((isProperWord_cons d' v).mpr (Finset.mem_filter.mp hd').2)
        1 u hu'

/-- `properize b S` is a proper weighted set whenever `S` is valid. -/
theorem isProperWeightedSet_properize {b : ℕ} {S : List (Fin b) →₀ ℝ}
    (hS : IsValidWeightedSet S) : IsProperWeightedSet (properize b S) := by
  classical
  intro u hu
  rw [properize, Finsupp.sum] at hu
  rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum hu) with ⟨w, hw, huw⟩
  exact isProperWeightedSet_properizeWord (hS w hw) u (Finsupp.support_smul huw)

/-- `properize` fixes every proper weighted set. -/
theorem properize_eq_self_of_isProperWeightedSet {b : ℕ} {S : List (Fin b) →₀ ℝ}
    (hS : IsProperWeightedSet S) : properize b S = S := by
  rw [properize]
  have hcongr :
      S.sum (fun w c ↦ c • properizeWord b w) = S.sum (fun w c ↦ Finsupp.single w c) := by
    refine Finsupp.sum_congr fun w hw ↦ ?_
    have hpw : IsProperWord w := hS w hw
    cases w with
    | nil => exact False.elim hpw
    | cons d v =>
      have hd : (d : ℕ) ≠ 0 := (isProperWord_cons d v).mp hpw
      rw [properizeWord_cons, ite_eq_left hd, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hcongr, Finsupp.sum_single]

private lemma maxWordLen_properizeWord_le (b : ℕ) (w : List (Fin b)) :
    maxWordLen (properizeWord b w) ≤ w.length := by
  induction w with
  | nil => simp
  | cons d v ih =>
    rw [properizeWord_cons, List.length_cons]
    by_cases hd : (d : ℕ) ≠ 0
    · rw [ite_eq_left hd]; exact maxWordLen_single_le (d :: v) 1
    · rw [ite_eq_right (fun h ↦ False.elim (hd h))]
      refine le_trans (maxWordLen_sub_le _ _) (max_le (le_trans ih (Nat.le_succ _)) ?_)
      rw [maxWordLen_le_iff]
      intro u hu
      classical
      have hsub := Finsupp.support_finsetSum
        (s := Finset.univ.filter (fun d' : Fin b ↦ (d' : ℕ) ≠ 0))
        (f := fun d' : Fin b ↦ Finsupp.single (d' :: v) (1 : ℝ)) hu
      rcases Finset.mem_biUnion.mp hsub with ⟨d', _, hu'⟩
      rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hu'), List.length_cons]

/-- `properize` never increases maximum word length. -/
theorem maxWordLen_properize_le (b : ℕ) (S : List (Fin b) →₀ ℝ) :
    maxWordLen (properize b S) ≤ maxWordLen S := by
  rw [maxWordLen_le_iff]
  intro u hu
  classical
  rw [properize, Finsupp.sum] at hu
  rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum hu) with ⟨w, hw, huw⟩
  exact le_trans (le_trans (length_le_maxWordLen (Finsupp.support_smul huw))
    (maxWordLen_properizeWord_le b w)) (length_le_maxWordLen hw)

private lemma digitalSeq_finsetSum_aux {b : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → List (Fin b) →₀ ℝ) (n : ℕ) :
    digitalSeq b (∑ i ∈ s, f i) n = ∑ i ∈ s, digitalSeq b (f i) n := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hnot ih => simp [Finset.sum_insert hnot, ih]

private lemma digitalSeq_properizeWord {b : ℕ} (hb : 1 < b) {w : List (Fin b)}
    (hw : IsNonAllZeroWord w) (n : ℕ) :
    digitalSeq b (properizeWord b w) n = (blockCount b w n : ℝ) := by
  induction w with
  | nil => exact False.elim ((isNonAllZeroWord_nil b).mp hw)
  | cons d v ih =>
    rw [properizeWord_cons]
    by_cases hd : (d : ℕ) ≠ 0
    · rw [ite_eq_left hd, digitalSeq_single, one_mul]
    · rw [ite_eq_right (fun h ↦ False.elim (hd h))]
      have hv : IsNonAllZeroWord v :=
        ((isNonAllZeroWord_cons d v).mp hw).resolve_left hd
      have hdeq : d = ⟨0, by omega⟩ := Fin.ext (not_not.mp hd)
      rw [digitalSeq_sub, ih hv, digitalSeq_finsetSum_aux]
      have hsum_d :
          ∑ d' ∈ Finset.univ.filter (fun d' : Fin b ↦ (d' : ℕ) ≠ 0),
            digitalSeq b (Finsupp.single (d' :: v) 1) n =
            ∑ d' ∈ Finset.univ.filter (fun d' : Fin b ↦ (d' : ℕ) ≠ 0),
              (blockCount b (d' :: v) n : ℝ) :=
        Finset.sum_congr rfl fun d' _ ↦ by rw [digitalSeq_single, one_mul]
      rw [hsum_d]
      have hz := congrArg (Int.cast (R := ℝ)) (blockCount_zero_cons hb hv n)
      push_cast at hz
      rw [← hdeq] at hz
      linarith

/-- For any valid weighted set `S` and base `1 < b`, `properize b S` has the exact same digital
sequence as `S`. -/
theorem digitalSeq_properize {b : ℕ} (hb : 1 < b) {S : List (Fin b) →₀ ℝ}
    (hS : IsValidWeightedSet S) (n : ℕ) :
    digitalSeq b (properize b S) n = digitalSeq b S n := by
  rw [properize, Finsupp.sum, digitalSeq_finsetSum_aux, digitalSeq, Finsupp.sum]
  exact Finset.sum_congr rfl fun w hw ↦
    by rw [digitalSeq_smul, digitalSeq_properizeWord hb (hS w hw) n]

/-- For any valid weighted set `S` and base `1 < b`, `properize b S` has the exact same
generalized pattern sequence as `S`. -/
theorem patternSeq_properize {b : ℕ} (hb : 1 < b) (m : ℕ) {S : List (Fin b) →₀ ℝ}
    (hS : IsValidWeightedSet S) (n : ℕ) :
    patternSeq b m (properize b S) n = patternSeq b m S n := by
  simp only [patternSeq, digitalSeq_properize hb hS n]

/-- `properize` on a singleton weighted set scales `properizeWord`. -/
@[simp, grind =]
theorem properize_single (b : ℕ) (w : List (Fin b)) (c : ℝ) :
    properize b (Finsupp.single w c) = c • properizeWord b w := by
  rw [properize]
  exact Finsupp.sum_single_index (zero_smul ℝ _)

/-- `properize` is idempotent on valid weighted sets. -/
theorem properize_properize {b : ℕ} {S : List (Fin b) →₀ ℝ} (hS : IsValidWeightedSet S) :
    properize b (properize b S) = properize b S :=
  properize_eq_self_of_isProperWeightedSet (isProperWeightedSet_properize hS)

/-- Every valid finite weighted set `S` admits a proper finite weighted set `S'` generating the
same generalized pattern sequence. -/
theorem exists_isProperWeightedSet_patternSeq_eq {b : ℕ} (hb : 1 < b) (m : ℕ)
    {S : List (Fin b) →₀ ℝ} (hS : IsValidWeightedSet S) :
    ∃ S' : List (Fin b) →₀ ℝ, IsProperWeightedSet S' ∧
      ∀ n : ℕ, patternSeq b m S n = patternSeq b m S' n :=
  ⟨properize b S, isProperWeightedSet_properize hS, fun n ↦ (patternSeq_properize hb m hS n).symm⟩

end

end GeneralizedPatternSequence
