module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Nilsson, "The Pattern Complexity of
   the 2-Dimensional Paperfolding Sequence", arXiv:2409.03068v1 (arXiv:2409.03068),
   https://arxiv.org/abs/2409.03068. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_03068.PhaseCounts
import Mathlib.Tactic.FinCases

/-!
# Base Values for Phase-Split Pattern Counts and Initial Pattern Complexity

This module verifies the initial values of the phase-split subpattern cardinality sequences
`termA`, `termB`, and `termC` (`a_{i,j}(n)`, `b_{i,j}(n)`, and `c_{i,j}(n)`) for `i, j ∈ {1, 2}`,
together with the `3 × 3` supertile subpattern count `|P(T, 3 × 3)| = 184` and the initial square
pattern complexities `A_1 = 4`, `A_2 = 68`, `A_3 = 184`, and `A_4 = 316` under standard Lean axioms:

1. Generic base-`b` pattern encoding and tail-recursive list deduplication over the 76-element
   `2 × 2` supertile code list `codesT5`, reducing level-1 `patternsPijT` (`m, n ≤ 3`) and
   level-2 `patternsQijT` (`m, n ≤ 4`) cardinalities to bounded kernel evaluations.
2. Exact base values `a_{i,j}(n)` for `1 ≤ n ≤ 4` and `b_{i,j}(n)`, `c_{i,j}(n)` for `1 ≤ n ≤ 3`
   across all four phases `(i, j) ∈ {1, 2} × {1, 2}`.
3. Exact initial values `card_patternsInfT_three_three` and `patternComplexity` at `n = 1, 2, 3, 4`.

## Main declarations

* `Papers.«arxiv-2409.03068».termA_one_one_one` through
  `Papers.«arxiv-2409.03068».termA_two_two_four`
* `Papers.«arxiv-2409.03068».termB_one_one_one` through
  `Papers.«arxiv-2409.03068».termB_two_two_three`
* `Papers.«arxiv-2409.03068».termC_one_one_one` through
  `Papers.«arxiv-2409.03068».termC_two_two_three`
* `Papers.«arxiv-2409.03068».card_patternsInfT_three_three`,
  `Papers.«arxiv-2409.03068».patternComplexity_one`,
  `Papers.«arxiv-2409.03068».patternComplexity_two`,
  `Papers.«arxiv-2409.03068».patternComplexity_three`,
  `Papers.«arxiv-2409.03068».patternComplexity_four`

## Source correspondence

* Section 3 (`\label{sec:patterns}`), Example `\label{ex:patterncount}` (`arXiv:2409.03068v1`).
* Section 5 (`\label{sec:recursions}`), Table `\label{table:initialvalues}` (`arXiv:2409.03068v1`).
-/

public section

namespace Papers.arxiv_2409_03068

/-! ### 1. Generic Pattern Encoding and Tail-Recursive List Deduplication -/

private theorem eq_and_eq_of_add_mul_eq {B a₁ a₂ x₁ x₂ : ℕ}
    (ha₁ : a₁ < B) (ha₂ : a₂ < B) (h : a₁ + B * x₁ = a₂ + B * x₂) :
    a₁ = a₂ ∧ x₁ = x₂ := by
  have hB : 0 < B := Nat.lt_of_le_of_lt (Nat.zero_le _) ha₁
  have hm := congr_arg (· % B) h
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt ha₁, Nat.mod_eq_of_lt ha₂] at hm
  have hd := congr_arg (· / B) h
  rw [Nat.add_mul_div_left _ _ hB, Nat.add_mul_div_left _ _ hB,
    Nat.div_eq_of_lt ha₁, Nat.div_eq_of_lt ha₂, Nat.zero_add, Nat.zero_add] at hd
  exact ⟨hm, hd⟩

private def encodeRow {α : Type*} {b : ℕ} (f : α → Fin b) {m n : ℕ}
    (p : Pattern α m n) (r : Fin m) : (c : ℕ) → c ≤ n → ℕ
  | 0, _ => 0
  | c + 1, hc => (f (p r ⟨c, hc⟩)).1 + b * encodeRow f p r c (Nat.le_of_succ_le hc)

private def encodeRows {α : Type*} {b : ℕ} (f : α → Fin b) {m n : ℕ}
    (p : Pattern α m n) : (r : ℕ) → r ≤ m → ℕ
  | 0, _ => 0
  | r + 1, hr =>
    encodeRow f p ⟨r, hr⟩ n (Nat.le_refl n) + b ^ n * encodeRows f p r (Nat.le_of_succ_le hr)

private def encodePat {α : Type*} {b : ℕ} (f : α → Fin b) {m n : ℕ}
    (p : Pattern α m n) : ℕ :=
  encodeRows f p m (Nat.le_refl m)

private theorem encodeRow_lt {α : Type*} {b : ℕ} (hb : 0 < b) (f : α → Fin b) {m n : ℕ}
    (p : Pattern α m n) (r : Fin m) :
    ∀ (c : ℕ) (hc : c ≤ n), encodeRow f p r c hc < b ^ c
  | 0, _ => by simp [encodeRow]
  | c + 1, hc => by
    dsimp only [encodeRow]
    have hf := (f (p r ⟨c, hc⟩)).2
    have ih := encodeRow_lt hb f p r c (Nat.le_of_succ_le hc)
    calc (f (p r ⟨c, hc⟩)).1 + b * encodeRow f p r c (Nat.le_of_succ_le hc)
      _ < b + b * encodeRow f p r c (Nat.le_of_succ_le hc) := Nat.add_lt_add_right hf _
      _ = b * (encodeRow f p r c (Nat.le_of_succ_le hc) + 1) := by
          rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
      _ ≤ b * b ^ c := Nat.mul_le_mul_left b ih
      _ = b ^ (c + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

private theorem encodeRow_eq_imp {α : Type*} {b : ℕ} {f : α → Fin b}
    (hf : Function.Injective f) {m n : ℕ} {p q : Pattern α m n} {r : Fin m} :
    ∀ {c : ℕ} {hc : c ≤ n}, encodeRow f p r c hc = encodeRow f q r c hc →
      ∀ (j : Fin n), j.1 < c → p r j = q r j
  | 0, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | c + 1, hc, h, j, hj => by
    dsimp only [encodeRow] at h
    obtain ⟨hhead, htail⟩ :=
      eq_and_eq_of_add_mul_eq (f (p r ⟨c, hc⟩)).2 (f (q r ⟨c, hc⟩)).2 h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
    · exact encodeRow_eq_imp hf htail j hlt
    · have hj_eq : j = ⟨c, hc⟩ := Fin.ext heq
      exact hj_eq ▸ hf (Fin.ext hhead)

private theorem encodeRows_eq_imp {α : Type*} {b : ℕ} (hb : 0 < b) {f : α → Fin b}
    (hf : Function.Injective f) {m n : ℕ} {p q : Pattern α m n} :
    ∀ {r : ℕ} {hr : r ≤ m}, encodeRows f p r hr = encodeRows f q r hr →
      ∀ (i : Fin m), i.1 < r → ∀ (j : Fin n), p i j = q i j
  | 0, _, _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | r + 1, hr, h, i, hi, j => by
    dsimp only [encodeRows] at h
    obtain ⟨hrow, hrest⟩ := eq_and_eq_of_add_mul_eq
      (encodeRow_lt hb f p ⟨r, hr⟩ n (Nat.le_refl n))
      (encodeRow_lt hb f q ⟨r, hr⟩ n (Nat.le_refl n)) h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · exact encodeRows_eq_imp hb hf hrest i hlt j
    · have hi_eq : i = ⟨r, hr⟩ := Fin.ext heq
      exact hi_eq ▸ encodeRow_eq_imp hf hrow j j.2

private theorem encodePat_injective {α : Type*} {b : ℕ} (hb : 0 < b) {f : α → Fin b}
    (hf : Function.Injective f) {m n : ℕ} :
    Function.Injective (encodePat f (m := m) (n := n)) :=
  fun _ _ h ↦ Pattern.ext fun i j ↦ encodeRows_eq_imp hb hf h i i.2 j

private def dedupNatAcc (acc : List ℕ) : List ℕ → List ℕ
  | [] => acc
  | x :: xs => if x ∈ acc then dedupNatAcc acc xs else dedupNatAcc (x :: acc) xs

private theorem nodup_dedupNatAcc {acc xs : List ℕ} (h : acc.Nodup) :
    (dedupNatAcc acc xs).Nodup := by
  induction xs generalizing acc with
  | nil => exact h
  | cons x xs ih =>
    dsimp only [dedupNatAcc]; split_ifs with hx
    · exact ih h
    · exact ih (List.nodup_cons.mpr ⟨hx, h⟩)

private theorem mem_dedupNatAcc_iff {acc xs : List ℕ} {y : ℕ} :
    y ∈ dedupNatAcc acc xs ↔ y ∈ acc ∨ y ∈ xs := by
  induction xs generalizing acc with
  | nil => simp [dedupNatAcc]
  | cons x xs ih =>
    dsimp only [dedupNatAcc]; split_ifs with hx
    · rw [ih, List.mem_cons]
      constructor
      · rintro (hy | hy)
        · exact Or.inl hy
        · exact Or.inr (Or.inr hy)
      · rintro (hy | rfl | hy)
        · exact Or.inl hy
        · exact Or.inl hx
        · exact Or.inr hy
    · rw [ih, List.mem_cons, List.mem_cons]; tauto

private theorem card_toFinset_eq_length_dedupNatAcc (xs : List ℕ) :
    xs.toFinset.card = (dedupNatAcc [] xs).length := by
  rw [← List.toFinset_card_of_nodup (nodup_dedupNatAcc List.nodup_nil)]
  congr 1; ext y; simp [mem_dedupNatAcc_iff]

/-! ### 2. Computable Phase-Window Cardinality Bridges via `codesT5` -/

private theorem image_patternsInfT_two_two_eq_toFinset_codesT5 {β : Type*} [DecidableEq β]
    (g : Pattern LetterA 2 2 → β) :
    (patternsInfT 2 2).image g = (codesT5.map fun k ↦ g (decodeA2x2 k)).toFinset := by
  ext c
  simp only [Finset.mem_image, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_patternsInfT_two_two_iff_encode_mem_codesT5] at hx
    exact ⟨encodeA2x2 x, hx, by rw [decodeA2x2_encodeA2x2]⟩
  · rintro ⟨k, hk, rfl⟩
    refine ⟨decodeA2x2 k, ?_, rfl⟩
    rw [mem_patternsInfT_two_two_iff_encode_mem_codesT5,
      encodeA2x2_decodeA2x2 (codesT5_all_lt k hk)]
    exact hk

private def pijTCodes (i₀ j₀ m n : ℕ) : List ℕ :=
  if h : i₀ + m ≤ 2 * 2 ∧ j₀ + n ≤ 2 * 2 then
    codesT5.map fun k ↦
      encodePat LetterA.toFin16
        ((muSubst (decodeA2x2 k)).subpattern i₀ j₀ m n h.1 h.2)
  else []

private def pijTCount (i₀ j₀ m n : ℕ) : ℕ :=
  (dedupNatAcc [] (pijTCodes i₀ j₀ m n)).length

private theorem card_patternsPijT_eq_pijTCount {i j m n : ℕ}
    (hm1 : 1 ≤ m) (hn1 : 1 ≤ n) (hm3 : m ≤ 3) (hn3 : n ≤ 3) :
    (patternsPijT i j m n).card = pijTCount ((i - 1) % 2) ((j - 1) % 2) m n := by
  have heq := patternsPijT_eq_image_of_le (i := i) (j := j) (m := m) (n := n)
    (m' := 2) (n' := 2) hm1 hn1 (by omega) (by omega)
  rw [heq, ← Finset.card_image_of_injective _
    (encodePat_injective (f := LetterA.toFin16) (by decide) LetterA.equivFin16.injective),
    Finset.image_image, image_patternsInfT_two_two_eq_toFinset_codesT5,
    card_toFinset_eq_length_dedupNatAcc]
  dsimp only [pijTCount, pijTCodes]
  split_ifs with h
  · rfl
  · omega

private def qijTCodes (i₀ j₀ m n : ℕ) : List ℕ :=
  if h : i₀ + m ≤ 4 * 2 ∧ j₀ + n ≤ 4 * 2 then
    codesT5.map fun k ↦
      encodePat LetterA.toFin16
        ((mu2Subst (decodeA2x2 k)).subpattern i₀ j₀ m n h.1 h.2)
  else []

private def qijTCount (i₀ j₀ m n : ℕ) : ℕ :=
  (dedupNatAcc [] (qijTCodes i₀ j₀ m n)).length

private theorem card_patternsQijT_eq_qijTCount {i j m n : ℕ}
    (hm1 : 1 ≤ m) (hn1 : 1 ≤ n) (hm4 : m ≤ 4) (hn4 : n ≤ 4) :
    (patternsQijT i j m n).card = qijTCount ((i - 1) % 4) ((j - 1) % 4) m n := by
  have heq := patternsQijT_eq_image_of_le (i := i) (j := j) (m := m) (n := n)
    (m' := 2) (n' := 2) hm1 hn1 (by omega) (by omega)
  rw [heq, ← Finset.card_image_of_injective _
    (encodePat_injective (f := LetterA.toFin16) (by decide) LetterA.equivFin16.injective),
    Finset.image_image, image_patternsInfT_two_two_eq_toFinset_codesT5,
    card_toFinset_eq_length_dedupNatAcc]
  dsimp only [qijTCount, qijTCodes]
  split_ifs with h
  · rfl
  · omega

private theorem termA_le_three_eq {i j n : ℕ} (hn1 : 1 ≤ n) (hn3 : n ≤ 3) :
    termA i j n = pijTCount ((i - 1) % 2) ((j - 1) % 2) n n := by
  rw [termA_def]
  exact card_patternsPijT_eq_pijTCount hn1 hn1 hn3 hn3

private theorem termB_le_two_eq {i j n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ 2) :
    termB i j n = pijTCount ((i - 1) % 2) ((j - 1) % 2) n (n + 1) := by
  rw [termB_def]
  exact card_patternsPijT_eq_pijTCount hn1 (by omega) (by omega) (by omega)

private theorem termC_le_two_eq {i j n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ 2) :
    termC i j n = pijTCount ((i - 1) % 2) ((j - 1) % 2) (n + 1) n := by
  rw [termC_def]
  exact card_patternsPijT_eq_pijTCount (by omega) hn1 (by omega) (by omega)

private theorem card_patternsPijT_eq_sum_qijTCount {i j m n : ℕ}
    (hi : i ∈ ({1, 2} : Finset ℕ)) (hj : j ∈ ({1, 2} : Finset ℕ))
    (hm2 : 2 ≤ m) (hn2 : 2 ≤ n) (hm4 : m ≤ 4) (hn4 : n ≤ 4) :
    (patternsPijT i j m n).card =
      qijTCount ((i - 1) % 4) ((j - 1) % 4) m n +
        qijTCount ((i - 1) % 4) ((j + 1) % 4) m n +
        qijTCount ((i + 1) % 4) ((j - 1) % 4) m n +
        qijTCount ((i + 1) % 4) ((j + 1) % 4) m n := by
  rw [card_patternsPijT_eq_sum_patternsQijT hi hj hm2 hn2,
    card_patternsQijT_eq_qijTCount (by omega) (by omega) hm4 hn4,
    card_patternsQijT_eq_qijTCount (by omega) (by omega) hm4 hn4,
    card_patternsQijT_eq_qijTCount (by omega) (by omega) hm4 hn4,
    card_patternsQijT_eq_qijTCount (by omega) (by omega) hm4 hn4]
  simp only [show i + 2 - 1 = i + 1 by omega, show j + 2 - 1 = j + 1 by omega]

private theorem termA_four_eq {i j : ℕ}
    (hi : i ∈ ({1, 2} : Finset ℕ)) (hj : j ∈ ({1, 2} : Finset ℕ)) :
    termA i j 4 =
      qijTCount ((i - 1) % 4) ((j - 1) % 4) 4 4 +
        qijTCount ((i - 1) % 4) ((j + 1) % 4) 4 4 +
        qijTCount ((i + 1) % 4) ((j - 1) % 4) 4 4 +
        qijTCount ((i + 1) % 4) ((j + 1) % 4) 4 4 := by
  rw [termA_def]
  exact card_patternsPijT_eq_sum_qijTCount hi hj (by decide) (by decide) (by decide) (by decide)

private theorem termB_three_eq {i j : ℕ}
    (hi : i ∈ ({1, 2} : Finset ℕ)) (hj : j ∈ ({1, 2} : Finset ℕ)) :
    termB i j 3 =
      qijTCount ((i - 1) % 4) ((j - 1) % 4) 3 4 +
        qijTCount ((i - 1) % 4) ((j + 1) % 4) 3 4 +
        qijTCount ((i + 1) % 4) ((j - 1) % 4) 3 4 +
        qijTCount ((i + 1) % 4) ((j + 1) % 4) 3 4 := by
  rw [termB_def]
  exact card_patternsPijT_eq_sum_qijTCount hi hj (by decide) (by decide) (by decide) (by decide)

private theorem termC_three_eq {i j : ℕ}
    (hi : i ∈ ({1, 2} : Finset ℕ)) (hj : j ∈ ({1, 2} : Finset ℕ)) :
    termC i j 3 =
      qijTCount ((i - 1) % 4) ((j - 1) % 4) 4 3 +
        qijTCount ((i - 1) % 4) ((j + 1) % 4) 4 3 +
        qijTCount ((i + 1) % 4) ((j - 1) % 4) 4 3 +
        qijTCount ((i + 1) % 4) ((j + 1) % 4) 4 3 := by
  rw [termC_def]
  exact card_patternsPijT_eq_sum_qijTCount hi hj (by decide) (by decide) (by decide) (by decide)

/-! ### 3. Base Values of `termA`, `termB`, and `termC` -/

/-- Exact initial value `a_{1,1}(1) = 4`. -/
@[simp] theorem termA_one_one_one : termA 1 1 1 = 4 := by
  rw [termA_le_three_eq (by decide) (by decide)]; decide

/-- Exact initial value `a_{1,2}(1) = 4`. -/
@[simp] theorem termA_one_two_one : termA 1 2 1 = 4 := by
  rw [termA_le_three_eq (by decide) (by decide)]; decide

/-- Exact initial value `a_{2,1}(1) = 4`. -/
@[simp] theorem termA_two_one_one : termA 2 1 1 = 4 := by
  rw [termA_le_three_eq (by decide) (by decide)]; decide

/-- Exact initial value `a_{2,2}(1) = 4`. -/
@[simp] theorem termA_two_two_one : termA 2 2 1 = 4 := by
  rw [termA_le_three_eq (by decide) (by decide)]; decide

/-- Exact initial value `a_{1,1}(2) = 16`. -/
@[simp] theorem termA_one_one_two : termA 1 1 2 = 16 := by
  rw [termA_le_three_eq (by decide) (by decide)]; decide

/-- Exact initial value `a_{1,2}(2) = 20`. -/
@[simp] theorem termA_one_two_two : termA 1 2 2 = 20 := by
  rw [termA_le_three_eq (by decide) (by decide)]; decide

/-- Exact initial value `a_{2,1}(2) = 20`. -/
@[simp] theorem termA_two_one_two : termA 2 1 2 = 20 := by
  rw [termA_le_three_eq (by decide) (by decide)]; decide

/-- Exact initial value `a_{2,2}(2) = 20`. -/
@[simp] theorem termA_two_two_two : termA 2 2 2 = 20 := by
  rw [termA_le_three_eq (by decide) (by decide)]; decide

/-- Exact initial value `a_{1,1}(3) = 48`. -/
@[simp] theorem termA_one_one_three : termA 1 1 3 = 48 := by
  rw [termA_le_three_eq (by decide) (by decide)]; decide

/-- Exact initial value `a_{1,2}(3) = 20`. -/
@[simp] theorem termA_one_two_three : termA 1 2 3 = 20 := by
  rw [termA_le_three_eq (by decide) (by decide)]; decide

/-- Exact initial value `a_{2,1}(3) = 76`. -/
@[simp] theorem termA_two_one_three : termA 2 1 3 = 76 := by
  rw [termA_le_three_eq (by decide) (by decide)]; decide

/-- Exact initial value `a_{2,2}(3) = 40`. -/
@[simp] theorem termA_two_two_three : termA 2 2 3 = 40 := by
  rw [termA_le_three_eq (by decide) (by decide)]; decide

/-- Exact initial value `a_{1,1}(4) = 76`. -/
@[simp] theorem termA_one_one_four : termA 1 1 4 = 76 := by
  rw [termA_four_eq (by decide) (by decide)]; decide

/-- Exact initial value `a_{1,2}(4) = 80`. -/
@[simp] theorem termA_one_two_four : termA 1 2 4 = 80 := by
  rw [termA_four_eq (by decide) (by decide)]; decide

/-- Exact initial value `a_{2,1}(4) = 80`. -/
@[simp] theorem termA_two_one_four : termA 2 1 4 = 80 := by
  rw [termA_four_eq (by decide) (by decide)]; decide

/-- Exact initial value `a_{2,2}(4) = 80`. -/
@[simp] theorem termA_two_two_four : termA 2 2 4 = 80 := by
  rw [termA_four_eq (by decide) (by decide)]; decide

/-- Exact initial value `b_{1,1}(1) = 8`. -/
@[simp] theorem termB_one_one_one : termB 1 1 1 = 8 := by
  rw [termB_le_two_eq (by decide) (by decide)]; decide

/-- Exact initial value `b_{1,2}(1) = 8`. -/
@[simp] theorem termB_one_two_one : termB 1 2 1 = 8 := by
  rw [termB_le_two_eq (by decide) (by decide)]; decide

/-- Exact initial value `b_{2,1}(1) = 8`. -/
@[simp] theorem termB_two_one_one : termB 2 1 1 = 8 := by
  rw [termB_le_two_eq (by decide) (by decide)]; decide

/-- Exact initial value `b_{2,2}(1) = 16`. -/
@[simp] theorem termB_two_two_one : termB 2 2 1 = 16 := by
  rw [termB_le_two_eq (by decide) (by decide)]; decide

/-- Exact initial value `b_{1,1}(2) = 40`. -/
@[simp] theorem termB_one_one_two : termB 1 1 2 = 40 := by
  rw [termB_le_two_eq (by decide) (by decide)]; decide

/-- Exact initial value `b_{1,2}(2) = 20`. -/
@[simp] theorem termB_one_two_two : termB 1 2 2 = 20 := by
  rw [termB_le_two_eq (by decide) (by decide)]; decide

/-- Exact initial value `b_{2,1}(2) = 48`. -/
@[simp] theorem termB_two_one_two : termB 2 1 2 = 48 := by
  rw [termB_le_two_eq (by decide) (by decide)]; decide

/-- Exact initial value `b_{2,2}(2) = 20`. -/
@[simp] theorem termB_two_two_two : termB 2 2 2 = 20 := by
  rw [termB_le_two_eq (by decide) (by decide)]; decide

/-- Exact initial value `b_{1,1}(3) = 48`. -/
@[simp] theorem termB_one_one_three : termB 1 1 3 = 48 := by
  rw [termB_three_eq (by decide) (by decide)]; decide

/-- Exact initial value `b_{1,2}(3) = 48`. -/
@[simp] theorem termB_one_two_three : termB 1 2 3 = 48 := by
  rw [termB_three_eq (by decide) (by decide)]; decide

/-- Exact initial value `b_{2,1}(3) = 76`. -/
@[simp] theorem termB_two_one_three : termB 2 1 3 = 76 := by
  rw [termB_three_eq (by decide) (by decide)]; decide

/-- Exact initial value `b_{2,2}(3) = 80`. -/
@[simp] theorem termB_two_two_three : termB 2 2 3 = 80 := by
  rw [termB_three_eq (by decide) (by decide)]; decide

/-- Exact initial value `c_{1,1}(1) = 8`. -/
@[simp] theorem termC_one_one_one : termC 1 1 1 = 8 := by
  rw [termC_le_two_eq (by decide) (by decide)]; decide

/-- Exact initial value `c_{1,2}(1) = 8`. -/
@[simp] theorem termC_one_two_one : termC 1 2 1 = 8 := by
  rw [termC_le_two_eq (by decide) (by decide)]; decide

/-- Exact initial value `c_{2,1}(1) = 12`. -/
@[simp] theorem termC_two_one_one : termC 2 1 1 = 12 := by
  rw [termC_le_two_eq (by decide) (by decide)]; decide

/-- Exact initial value `c_{2,2}(1) = 8`. -/
@[simp] theorem termC_two_two_one : termC 2 2 1 = 8 := by
  rw [termC_le_two_eq (by decide) (by decide)]; decide

/-- Exact initial value `c_{1,1}(2) = 20`. -/
@[simp] theorem termC_one_one_two : termC 1 1 2 = 20 := by
  rw [termC_le_two_eq (by decide) (by decide)]; decide

/-- Exact initial value `c_{1,2}(2) = 20`. -/
@[simp] theorem termC_one_two_two : termC 1 2 2 = 20 := by
  rw [termC_le_two_eq (by decide) (by decide)]; decide

/-- Exact initial value `c_{2,1}(2) = 36`. -/
@[simp] theorem termC_two_one_two : termC 2 1 2 = 36 := by
  rw [termC_le_two_eq (by decide) (by decide)]; decide

/-- Exact initial value `c_{2,2}(2) = 40`. -/
@[simp] theorem termC_two_two_two : termC 2 2 2 = 40 := by
  rw [termC_le_two_eq (by decide) (by decide)]; decide

/-- Exact initial value `c_{1,1}(3) = 76`. -/
@[simp] theorem termC_one_one_three : termC 1 1 3 = 76 := by
  rw [termC_three_eq (by decide) (by decide)]; decide

/-- Exact initial value `c_{1,2}(3) = 40`. -/
@[simp] theorem termC_one_two_three : termC 1 2 3 = 40 := by
  rw [termC_three_eq (by decide) (by decide)]; decide

/-- Exact initial value `c_{2,1}(3) = 80`. -/
@[simp] theorem termC_two_one_three : termC 2 1 3 = 80 := by
  rw [termC_three_eq (by decide) (by decide)]; decide

/-- Exact initial value `c_{2,2}(3) = 40`. -/
@[simp] theorem termC_two_two_three : termC 2 2 3 = 40 := by
  rw [termC_three_eq (by decide) (by decide)]; decide

/-! ### 4. Initial Square Pattern Complexities `A_1`, `A_2`, `A_3`, and `A_4` -/

private theorem mem_patternsOf_fig4S2_singleton (b : LetterB) :
    Pattern.singleton b ∈ patternsOf fig4S2 1 1 := by
  cases b
  · exact mem_patternsOf_iff.mpr ⟨1, 1, by decide, by decide,
      Pattern.ext fun r c ↦ by fin_cases r; fin_cases c; rfl⟩
  · exact mem_patternsOf_iff.mpr ⟨0, 1, by decide, by decide,
      Pattern.ext fun r c ↦ by fin_cases r; fin_cases c; rfl⟩
  · exact mem_patternsOf_iff.mpr ⟨0, 0, by decide, by decide,
      Pattern.ext fun r c ↦ by fin_cases r; fin_cases c; rfl⟩
  · exact mem_patternsOf_iff.mpr ⟨0, 3, by decide, by decide,
      Pattern.ext fun r c ↦ by fin_cases r; fin_cases c; rfl⟩

private theorem patternsInfS_one_one_eq_univ :
    patternsInfS 1 1 = Finset.univ := by
  ext p
  simp only [Finset.mem_univ, iff_true]
  have hp : p = Pattern.singleton (p 0 0) :=
    Pattern.ext fun r c ↦ by fin_cases r; fin_cases c; rfl
  rw [hp]
  have hmem : Pattern.singleton (p 0 0) ∈ patternsOf (tileS 2) 1 1 := by
    rw [tileS_two_eq_fig4S2]
    exact mem_patternsOf_fig4S2_singleton (p 0 0)
  exact patternsOf_tileS_subset_patternsInfS (by decide) 1 1 hmem

/-- Exact `1 × 1` pattern complexity `A_1 = 4` of the coded paperfolding grid `infS`. -/
@[simp] theorem patternComplexity_one : patternComplexity 1 = 4 := by
  rw [patternComplexity_def, patternsInfS_one_one_eq_univ, Finset.card_univ,
    Pattern.card_eq, card_letterB]
  rfl

private def pijS2x2Codes (i₀ j₀ : ℕ) : List ℕ :=
  if h : i₀ + 2 ≤ 2 * 2 ∧ j₀ + 2 ≤ 2 * 2 then
    codesT5.map fun k ↦
      encodePat LetterB.toFin4
        ((phiSubst (decodeA2x2 k)).subpattern i₀ j₀ 2 2 h.1 h.2)
  else []

private theorem image_encodePat_patternsPijS_two_two (i j : ℕ) :
    (patternsPijS i j 2 2).image (encodePat LetterB.toFin4) =
      (pijS2x2Codes ((i - 1) % 2) ((j - 1) % 2)).toFinset := by
  have heq := patternsPijS_eq_image_of_le (i := i) (j := j) (m := 2) (n := 2)
    (m' := 2) (n' := 2) (by decide) (by decide) (by omega) (by omega)
  rw [heq, Finset.image_image, image_patternsInfT_two_two_eq_toFinset_codesT5]
  dsimp only [pijS2x2Codes]
  split_ifs with h
  · rfl
  · omega

private def allS2x2Codes : List ℕ :=
  dedupNatAcc (dedupNatAcc (dedupNatAcc (dedupNatAcc [] (pijS2x2Codes 0 0)) (pijS2x2Codes 0 1))
    (pijS2x2Codes 1 0)) (pijS2x2Codes 1 1)

private theorem length_allS2x2Codes : allS2x2Codes.length = 68 := by decide

/-- Exact `2 × 2` pattern complexity `A_2 = 68` of the coded paperfolding grid `infS`. -/
@[simp] theorem patternComplexity_two : patternComplexity 2 = 68 := by
  rw [patternComplexity_def, ← Finset.card_image_of_injective _
    (encodePat_injective (f := LetterB.toFin4) (by decide) LetterB.equivFin4.injective)]
  have hunion : patternsInfS 2 2 =
      patternsPijS 1 1 2 2 ∪ patternsPijS 1 2 2 2 ∪
        patternsPijS 2 1 2 2 ∪ patternsPijS 2 2 2 2 := by
    rw [patternsInfS_eq_biUnion_patternsPijS (by decide) (by decide),
      (by decide : ({1, 2} ×ˢ {1, 2} : Finset (ℕ × ℕ)) = {(1, 1), (1, 2), (2, 1), (2, 2)})]
    ext p; simp
  have himg : (patternsInfS 2 2).image (encodePat LetterB.toFin4) = allS2x2Codes.toFinset := by
    rw [hunion, Finset.image_union, Finset.image_union, Finset.image_union,
      image_encodePat_patternsPijS_two_two 1 1, image_encodePat_patternsPijS_two_two 1 2,
      image_encodePat_patternsPijS_two_two 2 1, image_encodePat_patternsPijS_two_two 2 2]
    ext c; simp [allS2x2Codes, mem_dedupNatAcc_iff, or_assoc]
  have hnodup : allS2x2Codes.Nodup :=
    nodup_dedupNatAcc (nodup_dedupNatAcc (nodup_dedupNatAcc (nodup_dedupNatAcc List.nodup_nil)))
  rw [himg, List.toFinset_card_of_nodup hnodup, length_allS2x2Codes]

/-- Exact `3 × 3` subpattern count `|P(T, 3 × 3)| = 184` in the infinite supertile grid `infT`. -/
@[simp] theorem card_patternsInfT_three_three : (patternsInfT 3 3).card = 184 := by
  rw [card_patternsInfT_eq_sum_termA (by decide),
    termA_one_one_three, termA_one_two_three, termA_two_one_three, termA_two_two_three]

/-- Exact `3 × 3` pattern complexity `A_3 = 184` of the coded paperfolding grid `infS`. -/
@[simp] theorem patternComplexity_three : patternComplexity 3 = 184 := by
  rw [patternComplexity_eq_card_patternsInfT (by decide), card_patternsInfT_three_three]

/-- Exact `4 × 4` pattern complexity `A_4 = 316` of the coded paperfolding grid `infS`. -/
@[simp] theorem patternComplexity_four : patternComplexity 4 = 316 := by
  rw [patternComplexity_eq_card_patternsInfT (by decide), card_patternsInfT_four_four]

end Papers.arxiv_2409_03068
