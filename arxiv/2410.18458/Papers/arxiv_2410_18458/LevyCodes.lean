module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lidija Stanovnik, Miha Moškon, Miha Mraz,
   "On maximal almost balanced non-overlapping codes and non-overlapping codes with restricted
   run-lengths", arXiv:2410.18458 (v1), https://arxiv.org/abs/2410.18458v1, DOI:
   https://doi.org/10.1007/s40314-024-03055-0. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.UpperLatticePath
public import PaperLib.Combinatorics.Words.RunLength
public import Papers.arxiv_2410_18458.Basic

import PaperLib.Combinatorics.Words.Smirnov
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Levy–Yaakobi Run-Restricted Polarity-Balanced Non-Overlapping Codes

Formalizes the Levy–Yaakobi construction of polarity-balanced non-overlapping codes with bounded
zero runs and its exact four-mode composition enumeration from Section 2.2 of Lidija Stanovnik,
Miha Moškon, and Miha Mraz, *"On maximal almost balanced non-overlapping codes and
non-overlapping codes with restricted run-lengths"* (`arXiv:2410.18458v1`), under standard Lean
axioms:

1. **Four-mode alternating run-bounded core enumeration** (`boundedRunCoreWords`,
   `card_boundedRunCoreWords`, `card_boundedRunCoreWords_macaulayRamp`): bijective decomposition
   of binary words of length `A + B` with `B ≥ 1` ones (`true`), maximum `false`-run at most `l₀`,
   and maximum `true`-run at most `l₁` into the four alternating run patterns, exported in full
   generality so downstream run-length balanced constructions can specialize both `l₀` and `l₁`.
2. **Bounded-composition lower-bound truncation** (`boundedCompCount_eq_zero_of_mul_lt`,
   `sum_Icc_zero_mul_boundedCompCount_eq`): vanishing of `c(A, r, l)` when `r * l < A`, yielding
   the exact outer summation lower bound `r = ⌈n / (2k)⌉ - 1`.
3. **Levy–Yaakobi codes `C(n, k)`** (`levyCode`): non-overlapping property, polarity-balance for
   even `n ≥ 4`, maximum `false`-run bound `k`, emptiness for `k = 1` (`card_levyCode_one`),
   exact cardinality formulas (`card_levyCode_of_two_le`, `card_levyCode_eq_sum_boundedCompCount`,
   `card_levyCode_of_two_le_expanded`, `card_levyCode_repaired`), and nonemptiness for
   `2 ≤ k ≤ n / 2` (`levyCode_nonempty`).

## Main declarations

- `Papers.arxiv_2410_18458.boundedRunCoreWords`,
  `Papers.arxiv_2410_18458.card_boundedRunCoreWords`,
  `Papers.arxiv_2410_18458.card_boundedRunCoreWords_macaulayRamp`,
  `Papers.arxiv_2410_18458.boundedCompCount_eq_zero_of_mul_lt`,
  `Papers.arxiv_2410_18458.sum_Icc_zero_mul_boundedCompCount_eq`: reusable two-sided
  run-bounded core word enumeration and `⌈n / (2k)⌉ - 1` summation truncation.
- `Papers.arxiv_2410_18458.levyCode`, `Papers.arxiv_2410_18458.levyCode_isNonOverlapping`,
  `Papers.arxiv_2410_18458.levyCode_isPolarityBalanced`,
  `Papers.arxiv_2410_18458.levyCode_hasMaxRun_false`,
  `Papers.arxiv_2410_18458.levyCode_nonempty`.
- `Papers.arxiv_2410_18458.card_levyCode_one`,
  `Papers.arxiv_2410_18458.card_levyCode_of_two_le`,
  `Papers.arxiv_2410_18458.card_levyCode_eq_sum_boundedCompCount`,
  `Papers.arxiv_2410_18458.card_levyCode_of_two_le_expanded`,
  `Papers.arxiv_2410_18458.card_levyCode_repaired`.

## Source correspondence

Corresponds to `main.tex` (Section 2.2, L125–L146):
- Construction 2 (`\label{construction:levy}`, L127–L130) and zero-run remark (L125) —
  `levyCode`, `levyCode_isNonOverlapping`, `levyCode_isPolarityBalanced`,
  `levyCode_hasMaxRun_false`.
- Proposition 1 (`\label{proposition:size_levy}`, L132–L146) — `card_levyCode_one`,
  `card_levyCode_of_two_le`, `card_levyCode_eq_sum_boundedCompCount`,
  `card_levyCode_of_two_le_expanded`, `card_levyCode_repaired`.

## Formalization Notes

In Construction 2 and Proposition 1 (`\label{construction:levy}`,
L127–L146 of `arXiv:2410.18458v1`):
1. Polarity-balance of `0^k 1 c 1` requires `n` to be even (`Even n`), since each codeword has
   `(n / 2 - 2) + 2 = n / 2` ones.
2. In Proposition 1 (L135 and L143), the first binomial factor is printed as
   `\binom{n/2 - 3}{r + i}`, whereas the proof display on L142
   (`2\binom{n/2 - 3}{r - 1} + \binom{n/2 - 3}{r} + \binom{n/2 - 3}{r - 2}`) corresponds to
   `\binom{n/2 - 3}{r - 1 + i}` for `i ∈ {-1, 0, 1}`.
3. In the expanded triple sum on L135, the inner `j`-summation upper bound is printed as
   `\lfloor (n/2 - 2k)/r \rfloor` instead of `\lfloor (n/2 - k - r)/(k - 1) \rfloor` obtained by
   substituting `(n/2 - k, r, k - 1)` into `\eqref{eq:cnkl}` (which also requires `2 ≤ k`, while
   `C(n, 1) = ∅` for even `n > 4`). At `(n, k) = (8, 2)`, `|C(8, 2)| = 3`
   (`card_levyCode_eight_two`), whereas L135 evaluates to `4` and L143 with `r + i` evaluates to
   `1`.
-/

public section

namespace Papers.arxiv_2410_18458

open Finset

/-! ### Binary count, run-length, and bounded-composition helpers -/

private lemma count_true_replicate_false (n : ℕ) :
    (List.replicate n false).count true = 0 := by rw [List.count_replicate]; simp

private lemma count_true_add_count_false (w : List Bool) :
    w.count true + w.count false = w.length := by
  induction w with
  | nil => simp
  | cons b w ih => cases b <;> simp <;> omega

private lemma leadingRun_replicate_append {α : Type*} [DecidableEq α]
    (a : α) (k : ℕ) (r : List α) :
    k ≤ List.leadingRun a (List.replicate k a ++ r) := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.replicate_succ, List.cons_append, List.leadingRun_cons_self]; omega

private lemma longestRun_append_right_le {α : Type*} [DecidableEq α]
    (a : α) (u v : List α) :
    List.longestRun a v ≤ List.longestRun a (u ++ v) := by
  induction u with
  | nil => simp
  | cons b u ih =>
    rw [List.cons_append, List.longestRun_cons]; exact ih.trans (le_max_right _ _)

private lemma le_longestRun_of_replicate_infix {α : Type*} [DecidableEq α]
    {a : α} {k : ℕ} {l r : List α} :
    k ≤ List.longestRun a (l ++ List.replicate k a ++ r) := by
  rw [List.append_assoc]
  exact (leadingRun_replicate_append a k r).trans
    ((List.leadingRun_le_longestRun a _).trans (longestRun_append_right_le a l _))

private lemma leadingRun_replicate_append_of_head_ne {a : Bool} (m : ℕ) {rest : List Bool}
    (hrest : rest.head? ≠ some a) :
    List.leadingRun a (List.replicate m a ++ rest) = m := by
  induction m with
  | zero => simpa using (List.leadingRun_eq_zero_iff a rest).mpr hrest
  | succ m ih => rw [List.replicate_succ, List.cons_append, List.leadingRun_cons_self, ih]

private lemma longestRun_replicate_append_self_of_head_ne {a : Bool} (m : ℕ) {rest : List Bool}
    (hrest : rest.head? ≠ some a) :
    List.longestRun a (List.replicate m a ++ rest) = max m (List.longestRun a rest) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append, List.longestRun_cons,
      List.leadingRun_cons_self, leadingRun_replicate_append_of_head_ne m hrest, ih]
    omega

private lemma longestRun_replicate_append_other (a : Bool) (m : ℕ) (rest : List Bool) :
    List.longestRun (!a) (List.replicate m a ++ rest) = List.longestRun (!a) rest := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append,
      List.longestRun_cons_of_ne (by cases a <;> decide), ih]

private lemma longestRun_append_singleton_other (a : Bool) (d : List Bool) :
    List.longestRun a (d ++ [!a]) = List.longestRun a d := by
  induction d with
  | nil => cases a <;> simp
  | cons b d ih =>
    by_cases hba : b = a
    · subst hba
      have hlead : List.leadingRun b (b :: (d ++ [!b])) = List.leadingRun b (b :: d) := by
        clear ih
        induction d with
        | nil => cases b <;> simp
        | cons x d ihd =>
          by_cases hxb : x = b
          · subst hxb; simp only [List.cons_append, List.leadingRun_cons_self] at ihd ⊢; omega
          · simp [List.leadingRun_cons_of_ne hxb]
      rw [List.cons_append, List.longestRun_cons, List.longestRun_cons, hlead, ih]
    · rw [List.cons_append, List.longestRun_cons_of_ne hba, List.longestRun_cons_of_ne hba, ih]

/-- Longest `false`-run of a framed word `false^k ++ [true] ++ c ++ [true]`. -/
lemma longestRun_false_levyWord (k : ℕ) (c : List Bool) :
    List.longestRun false (List.replicate k false ++ [true] ++ c ++ [true]) =
      max k (List.longestRun false c) := by
  rw [show List.replicate k false ++ [true] ++ c ++ [true] =
    List.replicate k false ++ (true :: (c ++ [true])) by simp [List.append_assoc],
    longestRun_replicate_append_self_of_head_ne k (by simp),
    List.longestRun_cons_of_ne (by decide)]
  simpa using congrArg (max k) (longestRun_append_singleton_other false c)

/-- Longest `true`-run of a framed word `false^k ++ [true] ++ c ++ [true]`. -/
lemma longestRun_true_levyWord (k : ℕ) (c : List Bool) :
    List.longestRun true (List.replicate k false ++ [true] ++ c ++ [true]) =
      List.longestRun true ([true] ++ c ++ [true]) := by
  rw [show List.replicate k false ++ [true] ++ c ++ [true] =
    List.replicate k false ++ ([true] ++ c ++ [true]) by simp [List.append_assoc]]
  exact longestRun_replicate_append_other false k ([true] ++ c ++ [true])

private lemma leadingRun_le_count {α : Type*} [DecidableEq α] (a : α) (w : List α) :
    List.leadingRun a w ≤ w.count a := by
  induction w with
  | nil => simp
  | cons b w ih =>
    by_cases hba : b = a
    · subst hba; rw [List.leadingRun_cons_self, List.count_cons_self]; omega
    · rw [List.leadingRun_cons_of_ne hba]; exact Nat.zero_le _

private lemma longestRun_le_count {α : Type*} [DecidableEq α] (a : α) (w : List α) :
    List.longestRun a w ≤ w.count a := by
  induction w with
  | nil => simp
  | cons b w ih =>
    rw [List.longestRun_cons]
    refine max_le (leadingRun_le_count a (b :: w)) (ih.trans ?_)
    by_cases hba : b = a
    · subst hba; rw [List.count_cons_self]; omega
    · rw [List.count_cons_of_ne hba]

private lemma list_sum_le_length_mul {K : List ℕ} {l : ℕ} (h : ∀ a ∈ K, a ≤ l) :
    K.sum ≤ K.length * l := by
  induction K with
  | nil => simp
  | cons a K ih =>
    have ha : a ≤ l := h a List.mem_cons_self
    have hK : K.sum ≤ K.length * l := ih fun x hx ↦ h x (List.mem_cons_of_mem a hx)
    simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

/-- If `r * l < A`, no composition of `A` into `r` parts of size at most `l` exists, so
`boundedCompCount A r l = 0`. -/
theorem boundedCompCount_eq_zero_of_mul_lt {A r l : ℕ} (h : r * l < A) :
    boundedCompCount A r l = 0 := by
  rw [← card_boundedPosCompositions A r l]
  suffices hempty : boundedPosCompositions A r l = ∅ by simp [hempty]
  ext K
  simp only [mem_boundedPosCompositions_iff, Finset.notMem_empty, iff_false]
  rintro ⟨rfl, hbd, rfl⟩
  have hle := list_sum_le_length_mul fun a ha ↦ (hbd a ha).2
  omega

/-- For even `n` and `1 ≤ k ≤ n / 2`, `⌈(n : ℝ) / (2 * (k : ℝ))⌉₊ - 1 ≤ n / 2 - k`. -/
theorem ceil_div_two_mul_sub_one_le {n k : ℕ} (heven : Even n) (hk1 : 1 ≤ k) (hkn : k ≤ n / 2) :
    ⌈(n : ℝ) / (2 * (k : ℝ))⌉₊ - 1 ≤ n / 2 - k := by
  let m := n / 2
  have hn_eq : n = 2 * m := by rcases heven with ⟨t, rfl⟩; omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hdiv : (n : ℝ) / (2 * (k : ℝ)) = (m : ℝ) / (k : ℝ) := by
    rw [hn_eq, Nat.cast_mul, Nat.cast_ofNat]
    exact mul_div_mul_left (m : ℝ) (k : ℝ) two_ne_zero
  suffices hceil : ⌈(m : ℝ) / (k : ℝ)⌉₊ ≤ m - k + 1 by rw [hdiv]; omega
  rw [Nat.ceil_le, div_le_iff₀ hk_pos]
  have hnat : m ≤ (m - k + 1) * k := by
    have hd : m - k ≤ (m - k) * k := Nat.le_mul_of_pos_right (m - k) hk1
    have hmul : (m - k + 1) * k = (m - k) * k + k := Nat.succ_mul (m - k) k
    omega
  exact_mod_cast hnat

/-- Truncating `r ∈ Finset.Icc 0 (n / 2 - k)` to
`r ∈ Finset.Icc (⌈(n : ℝ) / (2 * (k : ℝ))⌉₊ - 1) (n / 2 - k)` preserves any sum weighted by
`boundedCompCount (n / 2 - k) r (k - 1)` when `n` is even and `1 ≤ k ≤ n / 2`. -/
theorem sum_Icc_zero_mul_boundedCompCount_eq {n k : ℕ} (heven : Even n) (hk1 : 1 ≤ k)
    (hkn : k ≤ n / 2) (f : ℕ → ℤ) :
    ∑ r ∈ Finset.Icc 0 (n / 2 - k), f r * boundedCompCount (n / 2 - k) r (k - 1) =
      ∑ r ∈ Finset.Icc (⌈(n : ℝ) / (2 * (k : ℝ))⌉₊ - 1) (n / 2 - k),
        f r * boundedCompCount (n / 2 - k) r (k - 1) := by
  let lb := ⌈(n : ℝ) / (2 * (k : ℝ))⌉₊ - 1
  let A := n / 2 - k
  have hlb_le : lb ≤ A := ceil_div_two_mul_sub_one_le heven hk1 hkn
  symm
  refine Finset.sum_subset_zero_on_sdiff
    (fun r hr ↦ by rw [Finset.mem_Icc] at hr ⊢; omega) (fun r hr ↦ ?_) (fun _ _ ↦ rfl)
  rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc] at hr
  have hr_lt : r < lb := by omega
  have hr1_lt : r + 1 < ⌈(n : ℝ) / (2 * (k : ℝ))⌉₊ := by dsimp [lb] at hr_lt; omega
  have hnot_le : ¬ ((n : ℝ) / (2 * (k : ℝ)) ≤ ((r + 1 : ℕ) : ℝ)) := by
    intro hle; exact absurd (Nat.ceil_le.mpr hle) (by omega)
  have hk_pos : (0 : ℝ) < 2 * (k : ℝ) := by positivity
  have hreal_lt : ((r + 1 : ℕ) : ℝ) * (2 * (k : ℝ)) < (n : ℝ) :=
    (lt_div_iff₀ hk_pos).mp (lt_of_not_ge hnot_le)
  have hn_eq : 2 * (n / 2) = n := by rcases heven with ⟨t, rfl⟩; omega
  have hnat_mul : 2 * ((r + 1) * k) < 2 * (n / 2) := by
    refine Nat.cast_lt (α := ℝ).mp ?_
    have hlhs : ((2 * ((r + 1) * k) : ℕ) : ℝ) = ((r + 1 : ℕ) : ℝ) * (2 * (k : ℝ)) := by
      push_cast; ring
    have hrhs : ((2 * (n / 2) : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hn_eq
    linarith
  have hrk : r * k + k < n / 2 := by rw [← Nat.add_one_mul]; omega
  have hle_sub : r * (k - 1) ≤ r * k := Nat.mul_le_mul_left r (Nat.sub_le k 1)
  rw [boundedCompCount_eq_zero_of_mul_lt (show r * (k - 1) < A by dsimp [A]; omega), mul_zero]

private lemma card_posCompositionsOfLength_eq_chooseInt {B s : ℕ} (hB : 1 ≤ B) :
    (Combinatorics.posCompositionsOfLength s B).card = (B - 1).chooseInt ((s : ℤ) - 1) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · rw [Combinatorics.posCompositionsOfLength_zero_left,
      ite_eq_right_iff.mpr fun h ↦ by omega, Finset.card_empty]
    exact (Nat.chooseInt_of_neg (B - 1) (by omega)).symm
  · by_cases hsB : s ≤ B
    · rw [Combinatorics.card_posCompositionsOfLength_of_one_le hs_pos hB,
        show ((s : ℤ) - 1) = ((s - 1 : ℕ) : ℤ) by omega, Nat.chooseInt_natCast]
    · rw [Combinatorics.posCompositionsOfLength_eq_empty_of_lt (by omega), Finset.card_empty]
      exact (Nat.chooseInt_of_gt (B - 1) (by omega)).symm

/-- When `1 ≤ B` and `B ≤ l`, the part-size bound `a ≤ l` is automatic for every positive
composition of `B`, so `boundedCompCount B s l = (B - 1).chooseInt ((s : ℤ) - 1)`. -/
theorem boundedCompCount_of_le {B s l : ℕ} (hB : 1 ≤ B) (hl : B ≤ l) :
    boundedCompCount B s l = ((B - 1).chooseInt ((s : ℤ) - 1) : ℤ) := by
  rw [← card_boundedPosCompositions B s l]
  have heq : boundedPosCompositions B s l = Combinatorics.posCompositionsOfLength s B := by
    ext K
    rw [mem_boundedPosCompositions_iff, Combinatorics.mem_posCompositionsOfLength_iff]
    refine ⟨fun ⟨hlen, hbd, hsum⟩ ↦ ⟨hlen, fun a ha ↦ (hbd a ha).1, hsum⟩, ?_⟩
    rintro ⟨hlen, hpos, hsum⟩
    refine ⟨hlen, fun a ha ↦ ⟨hpos a ha, ?_⟩, hsum⟩
    have ha_le : a ≤ K.sum := List.le_sum_of_mem ha
    omega
  rw [heq, card_posCompositionsOfLength_eq_chooseInt hB]

/-! ### Four-mode alternating run-bounded core words -/

/-- Binary core words of length `A + B` containing exactly `B` ones (`true`), maximum `false`-run
at most `l₀`, and maximum `true`-run at most `l₁`. -/
def boundedRunCoreWords (B A l₀ l₁ : ℕ) : Finset (List Bool) :=
  (List.wordsOfLength Bool (A + B)).filter fun c ↦
    c.count true = B ∧ List.HasMaxRun false l₀ c ∧ List.HasMaxRun true l₁ c

lemma boundedRunCoreWords_def (B A l₀ l₁ : ℕ) :
    boundedRunCoreWords B A l₀ l₁ =
      (List.wordsOfLength Bool (A + B)).filter fun c ↦
        c.count true = B ∧ List.HasMaxRun false l₀ c ∧ List.HasMaxRun true l₁ c := by rfl

@[simp, grind =] lemma mem_boundedRunCoreWords_iff {B A l₀ l₁ : ℕ} {c : List Bool} :
    c ∈ boundedRunCoreWords B A l₀ l₁ ↔
      c.length = A + B ∧ c.count true = B ∧
        List.HasMaxRun false l₀ c ∧ List.HasMaxRun true l₁ c := by
  rw [boundedRunCoreWords_def, Finset.mem_filter, List.mem_wordsOfLength]

private def interleaveRuns (b : Bool) : List ℕ → List ℕ → List Bool
  | [], [] => []
  | a :: α, β => List.replicate a b ++ interleaveRuns (!b) β α
  | [], _ :: _ => []
termination_by L₁ L₂ => L₁.length + L₂.length

private def ValidRunPair (L₁ L₂ : List ℕ) : Prop :=
  (∀ x ∈ L₁, 1 ≤ x) ∧ (∀ y ∈ L₂, 1 ≤ y) ∧
    (L₁.length = L₂.length ∨ L₁.length = L₂.length + 1)

private lemma validRunPair_step {a : ℕ} {α L₂ : List ℕ} (h : ValidRunPair (a :: α) L₂) :
    1 ≤ a ∧ ValidRunPair L₂ α := by
  rcases h with ⟨hpos1, hpos2, hlen⟩
  simp only [List.length_cons] at hlen
  exact ⟨hpos1 a List.mem_cons_self, hpos2, fun x hx ↦ hpos1 x (List.mem_cons_of_mem a hx),
    by omega⟩

private lemma interleaveRuns_head? {b : Bool} {L₁ L₂ : List ℕ} (h : ValidRunPair L₁ L₂) :
    (interleaveRuns b L₁ L₂).head? = if L₁ = [] then none else some b := by
  rcases L₁ with _ | ⟨a, α⟩
  · rcases L₂ with _ | ⟨y, β⟩
    · simp [interleaveRuns]
    · rcases h with ⟨_, _, hlen⟩; simp at hlen
  · obtain ⟨ha, _⟩ := validRunPair_step h
    rcases a with _ | a'; · omega
    · simp [interleaveRuns, List.replicate_succ]

private lemma interleaveRuns_inj_aux :
    ∀ (N : ℕ) {b₁ b₂ : Bool} {L₁ L₂ M₁ M₂ : List ℕ},
      L₁.length + L₂.length = N → ValidRunPair L₁ L₂ → L₁ ≠ [] →
      ValidRunPair M₁ M₂ → M₁ ≠ [] →
      interleaveRuns b₁ L₁ L₂ = interleaveRuns b₂ M₁ M₂ →
      b₁ = b₂ ∧ L₁ = M₁ ∧ L₂ = M₂
  | 0, _, _, L₁, _, _, _, hN, _, hLne, _, _, _ =>
    absurd (List.eq_nil_of_length_eq_zero (by omega)) hLne
  | N + 1, b₁, b₂, L₁, L₂, M₁, M₂, hN, hL, hLne, hM, hMne, heq => by
    rcases L₁ with _ | ⟨a, α⟩; · contradiction
    rcases M₁ with _ | ⟨a', α'⟩; · contradiction
    have hhead := congrArg List.head? heq
    rw [interleaveRuns_head? hL, interleaveRuns_head? hM] at hhead
    simp only [List.cons_ne_nil, ↓reduceIte, Option.some.injEq] at hhead
    subst hhead
    obtain ⟨_, hL'⟩ := validRunPair_step hL
    obtain ⟨_, hM'⟩ := validRunPair_step hM
    have hnot_L : (interleaveRuns (!b₁) L₂ α).head? ≠ some b₁ := by
      rw [interleaveRuns_head? hL']; split_ifs <;> cases b₁ <;> simp
    have hnot_M : (interleaveRuns (!b₁) M₂ α').head? ≠ some b₁ := by
      rw [interleaveRuns_head? hM']; split_ifs <;> cases b₁ <;> simp
    have hlead := congrArg (List.leadingRun b₁) heq
    simp only [interleaveRuns] at hlead
    rw [leadingRun_replicate_append_of_head_ne a hnot_L,
      leadingRun_replicate_append_of_head_ne a' hnot_M] at hlead
    subst hlead
    simp only [interleaveRuns, List.append_cancel_left_eq] at heq
    by_cases hL₂ : L₂ = []
    · subst hL₂
      have hα : α = [] := by rcases hL' with ⟨_, _, hlen⟩; cases α <;> simp at hlen ⊢
      subst hα; simp only [interleaveRuns] at heq
      have hM₂ : M₂ = [] := by
        by_contra hne
        have hh := congrArg List.head? heq.symm
        rw [interleaveRuns_head? hM'] at hh; simp [hne] at hh
      subst hM₂
      have hα' : α' = [] := by rcases hM' with ⟨_, _, hlen⟩; cases α' <;> simp at hlen ⊢
      subst hα'; exact ⟨rfl, rfl, rfl⟩
    · have hM₂ : M₂ ≠ [] := by
        intro hnil; subst hnil
        have hα' : α' = [] := by rcases hM' with ⟨_, _, hlen⟩; cases α' <;> simp at hlen ⊢
        subst hα'
        have hh := congrArg List.head? heq
        rw [interleaveRuns_head? hL'] at hh; simp [hL₂, interleaveRuns] at hh
      have hN' : L₂.length + α.length = N := by simp only [List.length_cons] at hN; omega
      obtain ⟨_, rfl, rfl⟩ := interleaveRuns_inj_aux N hN' hL' hL₂ hM' hM₂ heq
      exact ⟨rfl, rfl, rfl⟩

private lemma interleaveRuns_inj {b₁ b₂ : Bool} {L₁ L₂ M₁ M₂ : List ℕ}
    (hL : ValidRunPair L₁ L₂) (hLne : L₁ ≠ [])
    (hM : ValidRunPair M₁ M₂) (hMne : M₁ ≠ [])
    (heq : interleaveRuns b₁ L₁ L₂ = interleaveRuns b₂ M₁ M₂) :
    b₁ = b₂ ∧ L₁ = M₁ ∧ L₂ = M₂ :=
  interleaveRuns_inj_aux (L₁.length + L₂.length) rfl hL hLne hM hMne heq

private lemma interleaveRuns_counts_aux :
    ∀ (N : ℕ) (b : Bool) {L₁ L₂ : List ℕ}, L₁.length + L₂.length = N → ValidRunPair L₁ L₂ →
      (interleaveRuns b L₁ L₂).count b = L₁.sum ∧ (interleaveRuns b L₁ L₂).count (!b) = L₂.sum
  | 0, b, L₁, L₂, hN, _ => by
    have h₁ : L₁ = [] := List.eq_nil_of_length_eq_zero (by omega)
    have h₂ : L₂ = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst h₁ h₂; simp [interleaveRuns]
  | N + 1, b, L₁, L₂, hN, hL => by
    rcases L₁ with _ | ⟨a, α⟩
    · rcases L₂ with _ | ⟨y, β⟩; · simp at hN
      · rcases hL with ⟨_, _, hlen⟩; simp at hlen
    · obtain ⟨_, hL'⟩ := validRunPair_step hL
      obtain ⟨ih1, ih2⟩ := interleaveRuns_counts_aux N (!b)
        (by simp only [List.length_cons] at hN; omega) hL'
      cases b <;> simp only [Bool.not_false, Bool.not_true] at ih1 ih2 <;>
        simp [interleaveRuns, List.count_replicate, ih1, ih2]

private lemma interleaveRuns_counts (b : Bool) {L₁ L₂ : List ℕ} (hL : ValidRunPair L₁ L₂) :
    (interleaveRuns b L₁ L₂).count b = L₁.sum ∧ (interleaveRuns b L₁ L₂).count (!b) = L₂.sum :=
  interleaveRuns_counts_aux (L₁.length + L₂.length) b rfl hL

private def maxList (L : List ℕ) : ℕ := L.foldr max 0

private lemma maxList_le_iff {L : List ℕ} {l : ℕ} :
    maxList L ≤ l ↔ ∀ x ∈ L, x ≤ l := by
  induction L with
  | nil => simp [maxList]
  | cons a L ih =>
    simp only [maxList, List.foldr_cons, max_le_iff, List.mem_cons, forall_eq_or_imp]
    rw [← maxList, ih]

private lemma interleaveRuns_longestRun_aux :
    ∀ (N : ℕ) (b : Bool) {L₁ L₂ : List ℕ}, L₁.length + L₂.length = N → ValidRunPair L₁ L₂ →
      List.longestRun b (interleaveRuns b L₁ L₂) = maxList L₁ ∧
        List.longestRun (!b) (interleaveRuns b L₁ L₂) = maxList L₂
  | 0, b, L₁, L₂, hN, _ => by
    have h₁ : L₁ = [] := List.eq_nil_of_length_eq_zero (by omega)
    have h₂ : L₂ = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst h₁ h₂; simp [interleaveRuns, maxList]
  | N + 1, b, L₁, L₂, hN, hL => by
    rcases L₁ with _ | ⟨a, α⟩
    · rcases L₂ with _ | ⟨y, β⟩; · simp at hN
      · rcases hL with ⟨_, _, hlen⟩; simp at hlen
    · obtain ⟨_, hL'⟩ := validRunPair_step hL
      obtain ⟨ih1, ih2⟩ := interleaveRuns_longestRun_aux N (!b)
        (by simp only [List.length_cons] at hN; omega) hL'
      simp only [Bool.not_not] at ih2
      have hnot_head : (interleaveRuns (!b) L₂ α).head? ≠ some b := by
        rw [interleaveRuns_head? hL']; split_ifs <;> cases b <;> simp
      simp only [interleaveRuns]
      rw [longestRun_replicate_append_self_of_head_ne a hnot_head,
        longestRun_replicate_append_other b a, ih2, ih1]
      exact ⟨rfl, rfl⟩

private lemma interleaveRuns_longestRun (b : Bool) {L₁ L₂ : List ℕ} (hL : ValidRunPair L₁ L₂) :
    List.longestRun b (interleaveRuns b L₁ L₂) = maxList L₁ ∧
      List.longestRun (!b) (interleaveRuns b L₁ L₂) = maxList L₂ :=
  interleaveRuns_longestRun_aux (L₁.length + L₂.length) b rfl hL

private lemma take_leadingRun_eq_replicate (b : Bool) (c : List Bool) :
    c.take (List.leadingRun b c) = List.replicate (List.leadingRun b c) b ∧
      (c.drop (List.leadingRun b c)).head? ≠ some b := by
  induction c with
  | nil => simp
  | cons d c ih =>
    by_cases hdb : d = b
    · subst hdb
      rw [List.leadingRun_cons_self, List.take_succ_cons, List.replicate_succ,
        List.drop_succ_cons]
      exact ⟨congrArg (d :: ·) ih.1, ih.2⟩
    · rw [List.leadingRun_cons_of_ne hdb]; simp [hdb]

private lemma exists_interleaveRuns_of_ne_nil_aux :
    ∀ (N : ℕ) {c : List Bool}, c.length ≤ N → c ≠ [] →
      ∃ b : Bool, ∃ L₁ L₂ : List ℕ, L₁ ≠ [] ∧ ValidRunPair L₁ L₂ ∧ interleaveRuns b L₁ L₂ = c
  | 0, _, hlen, hc => absurd (List.eq_nil_of_length_eq_zero (by omega)) hc
  | N + 1, c, hlen, hc => by
    let b := c.head hc
    let a := List.leadingRun b c
    have ha_pos : 1 ≤ a := by
      rcases c with _ | ⟨d, tl⟩; · contradiction
      · change 1 ≤ List.leadingRun d (d :: tl); rw [List.leadingRun_cons_self]; omega
    obtain ⟨htake, hdrop_head⟩ := take_leadingRun_eq_replicate b c
    let rest := c.drop a
    have hc_sp : List.replicate a b ++ rest = c := htake ▸ List.take_append_drop a c
    have hrest_len : rest.length ≤ N := by simp only [rest, List.length_drop]; omega
    by_cases hrest : rest = []
    · refine ⟨b, [a], [], by simp, ⟨by simp [ha_pos], by simp, Or.inr rfl⟩, ?_⟩
      rw [hrest, List.append_nil] at hc_sp
      simp [interleaveRuns, hc_sp]
    · obtain ⟨b', M₁, M₂, hM₁_ne, hM_valid, hM_eq⟩ :=
        exists_interleaveRuns_of_ne_nil_aux N hrest_len hrest
      have hb' : b' = !b := by
        have hh := congrArg List.head? hM_eq
        rw [interleaveRuns_head? hM_valid] at hh
        simp only [hM₁_ne, ↓reduceIte] at hh
        have hne_b : b' ≠ b := by
          rintro rfl
          exact hdrop_head hh.symm
        revert hne_b
        generalize b = b₀
        cases b₀ <;> cases b' <;> simp
      subst hb'
      rcases hM_valid with ⟨hposM1, hposM2, hlenM⟩
      refine ⟨b, a :: M₂, M₁, by simp, ⟨fun x hx ↦ ?_, hposM1, by simp; omega⟩, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx'; · exact ha_pos
        · exact hposM2 x hx'
      · rw [interleaveRuns, hM_eq, hc_sp]

private lemma exists_interleaveRuns_of_ne_nil {c : List Bool} (hc : c ≠ []) :
    ∃ b : Bool, ∃ L₁ L₂ : List ℕ, L₁ ≠ [] ∧ ValidRunPair L₁ L₂ ∧ interleaveRuns b L₁ L₂ = c :=
  exists_interleaveRuns_of_ne_nil_aux c.length le_rfl hc

private def boundedRunPairSlice (B A l₀ l₁ : ℕ) (b : Bool) (r s : ℕ) : Finset (List Bool) :=
  (boundedPosCompositions A r l₀ ×ˢ boundedPosCompositions B s l₁).image fun p ↦
    if b then interleaveRuns true p.2 p.1 else interleaveRuns false p.1 p.2

private def ValidLengthMode (b : Bool) (r s : ℕ) : Prop :=
  if b then s = r ∨ s = r + 1 else r = s ∨ r = s + 1

private lemma mem_boundedRunPairSlice_valid {B A l₀ l₁ : ℕ} (hB : 1 ≤ B) {b : Bool} {r s : ℕ}
    (hmode : ValidLengthMode b r s) {c : List Bool}
    (hc : c ∈ boundedRunPairSlice B A l₀ l₁ b r s) :
    ∃ L₁ L₂ : List ℕ,
      L₁ ≠ [] ∧ ValidRunPair L₁ L₂ ∧ interleaveRuns b L₁ L₂ = c ∧
      (if b then L₂ else L₁) ∈ boundedPosCompositions A r l₀ ∧
      (if b then L₁ else L₂) ∈ boundedPosCompositions B s l₁ := by
  simp only [boundedRunPairSlice, Finset.mem_image, Finset.mem_product, Prod.exists] at hc
  rcases hc with ⟨α, β, ⟨hα, hβ⟩, rfl⟩
  have hα' := mem_boundedPosCompositions_iff.mp hα
  have hβ' := mem_boundedPosCompositions_iff.mp hβ
  have hs_pos : 1 ≤ s := by
    rcases Nat.eq_zero_or_pos s with rfl | hp
    · have hnil := List.eq_nil_of_length_eq_zero hβ'.1; subst hnil; simp at hβ'; omega
    · exact hp
  cases b <;> simp only [ValidLengthMode, Bool.false_eq_true, ↓reduceIte] at hmode ⊢
  · exact ⟨α, β, List.ne_nil_of_length_pos (by omega),
      ⟨fun x hx ↦ (hα'.2.1 x hx).1, fun y hy ↦ (hβ'.2.1 y hy).1, by omega⟩, rfl, hα, hβ⟩
  · exact ⟨β, α, List.ne_nil_of_length_pos (by omega),
      ⟨fun y hy ↦ (hβ'.2.1 y hy).1, fun x hx ↦ (hα'.2.1 x hx).1, by omega⟩, rfl, hα, hβ⟩

private lemma card_boundedRunPairSlice {B A l₀ l₁ : ℕ} (hB : 1 ≤ B) {b : Bool} {r s : ℕ}
    (hmode : ValidLengthMode b r s) :
    ((boundedRunPairSlice B A l₀ l₁ b r s).card : ℤ) =
      boundedCompCount B s l₁ * boundedCompCount A r l₀ := by
  rw [boundedRunPairSlice, Finset.card_image_of_injOn, Finset.card_product]
  · push_cast
    rw [card_boundedPosCompositions A r l₀, card_boundedPosCompositions B s l₁]; ring
  · rintro ⟨α₁, β₁⟩ h₁ ⟨α₂, β₂⟩ h₂ heq
    rw [Finset.mem_coe, Finset.mem_product] at h₁ h₂
    have hα₁ := mem_boundedPosCompositions_iff.mp h₁.1
    have hβ₁ := mem_boundedPosCompositions_iff.mp h₁.2
    have hα₂ := mem_boundedPosCompositions_iff.mp h₂.1
    have hβ₂ := mem_boundedPosCompositions_iff.mp h₂.2
    have hs_pos : 1 ≤ s := by
      rcases Nat.eq_zero_or_pos s with rfl | hp
      · have hnil := List.eq_nil_of_length_eq_zero hβ₁.1; subst hnil; simp at hβ₁; omega
      · exact hp
    cases b <;> simp only [ValidLengthMode, Bool.false_eq_true, ↓reduceIte] at hmode heq
    · obtain ⟨_, rfl, rfl⟩ := interleaveRuns_inj
        ⟨fun x hx ↦ (hα₁.2.1 x hx).1, fun y hy ↦ (hβ₁.2.1 y hy).1, by omega⟩
        (List.ne_nil_of_length_pos (by omega))
        ⟨fun x hx ↦ (hα₂.2.1 x hx).1, fun y hy ↦ (hβ₂.2.1 y hy).1, by omega⟩
        (List.ne_nil_of_length_pos (by omega)) heq
      rfl
    · obtain ⟨_, rfl, rfl⟩ := interleaveRuns_inj
        ⟨fun y hy ↦ (hβ₁.2.1 y hy).1, fun x hx ↦ (hα₁.2.1 x hx).1, by omega⟩
        (List.ne_nil_of_length_pos (by omega))
        ⟨fun y hy ↦ (hβ₂.2.1 y hy).1, fun x hx ↦ (hα₂.2.1 x hx).1, by omega⟩
        (List.ne_nil_of_length_pos (by omega)) heq
      rfl

private def modeIndexSet (A : ℕ) : Finset (Bool × ℕ × ℕ) :=
  (Finset.Icc 0 A).biUnion fun r ↦
    ({(false, r, r), (true, r, r), (true, r, r + 1)} : Finset (Bool × ℕ × ℕ)) ∪
      if 1 ≤ r then {(false, r, r - 1)} else ∅

private lemma validLengthMode_of_mem_modeIndexSet {A : ℕ} {p : Bool × ℕ × ℕ}
    (hp : p ∈ modeIndexSet A) :
    ValidLengthMode p.1 p.2.1 p.2.2 := by
  simp only [modeIndexSet, Finset.mem_biUnion, Finset.mem_Icc] at hp
  rcases hp with ⟨r, _, hp⟩
  split_ifs at hp with hr1
  · simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with (rfl | rfl | rfl) | rfl <;> simp [ValidLengthMode]; omega
  · simp only [Finset.union_empty, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> simp [ValidLengthMode]

private lemma boundedRunCoreWords_eq_biUnion {B A l₀ l₁ : ℕ} (hB : 1 ≤ B) :
    boundedRunCoreWords B A l₀ l₁ =
      (modeIndexSet A).biUnion fun p ↦ boundedRunPairSlice B A l₀ l₁ p.1 p.2.1 p.2.2 := by
  ext c
  simp only [mem_boundedRunCoreWords_iff, Finset.mem_biUnion]
  constructor
  · rintro ⟨hcl, hct, hrun0, hrun1⟩
    have hc_ne : c ≠ [] := by intro hnil; subst hnil; simp at hct; omega
    obtain ⟨b, L₁, L₂, hL₁_ne, hvalid, heq⟩ := exists_interleaveRuns_of_ne_nil hc_ne
    obtain ⟨hcb, hcnb⟩ := interleaveRuns_counts b hvalid
    obtain ⟨hlrb, hlrnb⟩ := interleaveRuns_longestRun b hvalid
    rw [heq] at hcb hcnb hlrb hlrnb
    have hsum_cf : c.count false = A := by have := count_true_add_count_false c; omega
    cases b
    · simp only [Bool.not_false] at hcnb hlrnb
      rw [List.hasMaxRun_def, hlrb, maxList_le_iff] at hrun0
      rw [List.hasMaxRun_def, hlrnb, maxList_le_iff] at hrun1
      let r := L₁.length
      have hr_pos : 1 ≤ r := List.length_pos_of_ne_nil hL₁_ne
      have hrA : r ≤ A := by have := Combinatorics.length_le_sum_of_forall_pos hvalid.1; omega
      have hL₁_mem : L₁ ∈ boundedPosCompositions A r l₀ :=
        mem_boundedPosCompositions_iff.mpr ⟨rfl, fun x hx ↦ ⟨hvalid.1 x hx, hrun0 x hx⟩, by omega⟩
      rcases hvalid.2.2 with hlen_eq | hlen_succ
      · have hL₂_mem : L₂ ∈ boundedPosCompositions B r l₁ :=
          mem_boundedPosCompositions_iff.mpr
            ⟨hlen_eq.symm, fun y hy ↦ ⟨hvalid.2.1 y hy, hrun1 y hy⟩, by omega⟩
        refine ⟨(false, r, r), Finset.mem_biUnion.mpr ⟨r, Finset.mem_Icc.mpr ⟨Nat.zero_le _, hrA⟩,
          by simp⟩, ?_⟩
        exact Finset.mem_image.mpr ⟨(L₁, L₂), Finset.mem_product.mpr ⟨hL₁_mem, hL₂_mem⟩, heq⟩
      · have hL₂_mem : L₂ ∈ boundedPosCompositions B (r - 1) l₁ :=
          mem_boundedPosCompositions_iff.mpr
            ⟨by dsimp [r]; omega, fun y hy ↦ ⟨hvalid.2.1 y hy, hrun1 y hy⟩, by omega⟩
        refine ⟨(false, r, r - 1), Finset.mem_biUnion.mpr ⟨r,
          Finset.mem_Icc.mpr ⟨Nat.zero_le _, hrA⟩, by simp [hr_pos]⟩, ?_⟩
        exact Finset.mem_image.mpr ⟨(L₁, L₂), Finset.mem_product.mpr ⟨hL₁_mem, hL₂_mem⟩, heq⟩
    · simp only [Bool.not_true] at hcnb hlrnb
      rw [List.hasMaxRun_def, hlrb, maxList_le_iff] at hrun1
      rw [List.hasMaxRun_def, hlrnb, maxList_le_iff] at hrun0
      let r := L₂.length
      have hrA : r ≤ A := by have := Combinatorics.length_le_sum_of_forall_pos hvalid.2.1; omega
      have hL₂_mem : L₂ ∈ boundedPosCompositions A r l₀ :=
        mem_boundedPosCompositions_iff.mpr
          ⟨rfl, fun x hx ↦ ⟨hvalid.2.1 x hx, hrun0 x hx⟩, by omega⟩
      rcases hvalid.2.2 with hlen_eq | hlen_succ
      · have hL₁_mem : L₁ ∈ boundedPosCompositions B r l₁ :=
          mem_boundedPosCompositions_iff.mpr
            ⟨hlen_eq, fun y hy ↦ ⟨hvalid.1 y hy, hrun1 y hy⟩, by omega⟩
        refine ⟨(true, r, r), Finset.mem_biUnion.mpr ⟨r, Finset.mem_Icc.mpr ⟨Nat.zero_le _, hrA⟩,
          by simp⟩, ?_⟩
        exact Finset.mem_image.mpr ⟨(L₂, L₁), Finset.mem_product.mpr ⟨hL₂_mem, hL₁_mem⟩, heq⟩
      · have hL₁_mem : L₁ ∈ boundedPosCompositions B (r + 1) l₁ :=
          mem_boundedPosCompositions_iff.mpr
            ⟨hlen_succ, fun y hy ↦ ⟨hvalid.1 y hy, hrun1 y hy⟩, by omega⟩
        refine ⟨(true, r, r + 1), Finset.mem_biUnion.mpr ⟨r,
          Finset.mem_Icc.mpr ⟨Nat.zero_le _, hrA⟩, by simp⟩, ?_⟩
        exact Finset.mem_image.mpr ⟨(L₂, L₁), Finset.mem_product.mpr ⟨hL₂_mem, hL₁_mem⟩, heq⟩
  · rintro ⟨⟨b, r, s⟩, hp_mem, hc_sl⟩
    dsimp only at hc_sl
    have hmode : ValidLengthMode b r s := validLengthMode_of_mem_modeIndexSet hp_mem
    obtain ⟨L₁, L₂, _, hvalid, rfl, hα_mem, hβ_mem⟩ :=
      mem_boundedRunPairSlice_valid hB hmode hc_sl
    obtain ⟨hcb, hcnb⟩ := interleaveRuns_counts b hvalid
    obtain ⟨hlrb, hlrnb⟩ := interleaveRuns_longestRun b hvalid
    have htot := count_true_add_count_false (interleaveRuns b L₁ L₂)
    rw [mem_boundedPosCompositions_iff] at hα_mem hβ_mem
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hα_mem hβ_mem hcnb hlrnb
      refine ⟨by omega, by omega, ?_, ?_⟩
      · rw [List.hasMaxRun_def, hlrb, maxList_le_iff]
        exact fun x hx ↦ (hα_mem.2.1 x hx).2
      · rw [List.hasMaxRun_def, hlrnb, maxList_le_iff]
        exact fun y hy ↦ (hβ_mem.2.1 y hy).2
    · simp only [↓reduceIte, Bool.not_true] at hα_mem hβ_mem hcnb hlrnb
      refine ⟨by omega, by omega, ?_, ?_⟩
      · rw [List.hasMaxRun_def, hlrnb, maxList_le_iff]
        exact fun x hx ↦ (hα_mem.2.1 x hx).2
      · rw [List.hasMaxRun_def, hlrb, maxList_le_iff]
        exact fun y hy ↦ (hβ_mem.2.1 y hy).2

private lemma disjoint_boundedRunPairSlice {B A l₀ l₁ : ℕ} (hB : 1 ≤ B)
    {p₁ p₂ : Bool × ℕ × ℕ} (hp₁ : p₁ ∈ modeIndexSet A) (hp₂ : p₂ ∈ modeIndexSet A)
    (hne : p₁ ≠ p₂) :
    Disjoint (boundedRunPairSlice B A l₀ l₁ p₁.1 p₁.2.1 p₁.2.2)
      (boundedRunPairSlice B A l₀ l₁ p₂.1 p₂.2.1 p₂.2.2) := by
  refine Finset.disjoint_left.mpr fun c hc₁ hc₂ ↦ ?_
  obtain ⟨L₁, L₂, hLne, hLv, heq₁, hα₁, hβ₁⟩ :=
    mem_boundedRunPairSlice_valid hB (validLengthMode_of_mem_modeIndexSet hp₁) hc₁
  obtain ⟨M₁, M₂, hMne, hMv, heq₂, hα₂, hβ₂⟩ :=
    mem_boundedRunPairSlice_valid hB (validLengthMode_of_mem_modeIndexSet hp₂) hc₂
  obtain ⟨hb_eq, rfl, rfl⟩ := interleaveRuns_inj hLv hLne hMv hMne (heq₁.trans heq₂.symm)
  rcases p₁ with ⟨b₁, r₁, s₁⟩; rcases p₂ with ⟨b₂, r₂, s₂⟩
  simp only at hb_eq hα₁ hβ₁ hα₂ hβ₂; subst hb_eq
  rw [mem_boundedPosCompositions_iff] at hα₁ hα₂ hβ₁ hβ₂
  exact hne (by rw [← hα₁.1, hα₂.1, ← hβ₁.1, hβ₂.1])

/-- Exact cardinality of `boundedRunCoreWords B A l₀ l₁` for `1 ≤ B`, decomposed over the
number `r ∈ [0, A]` of `false`-runs and the four alternating run-length modes `i ∈ {-1, 0, 1}`. -/
theorem card_boundedRunCoreWords {B A l₀ l₁ : ℕ} (hB : 1 ≤ B) :
    ((boundedRunCoreWords B A l₀ l₁).card : ℤ) =
      ∑ r ∈ Finset.Icc 0 A,
        (∑ i ∈ Finset.Icc (-1 : ℤ) 1,
          (2 - |i|) *
            (if (r : ℤ) + i < 0 then 0 else boundedCompCount B ((r : ℤ) + i).toNat l₁)) *
          boundedCompCount A r l₀ := by
  rw [boundedRunCoreWords_eq_biUnion hB, Finset.card_biUnion]
  · push_cast
    have hr_of_mem : ∀ {r : ℕ} {p : Bool × ℕ × ℕ},
        p ∈ (({(false, r, r), (true, r, r), (true, r, r + 1)} : Finset (Bool × ℕ × ℕ)) ∪
          if 1 ≤ r then {(false, r, r - 1)} else ∅) → p.2.1 = r := by
      intro r p hp
      split_ifs at hp
      · simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with (rfl | rfl | rfl) | rfl <;> rfl
      · simp only [Finset.union_empty, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl <;> rfl
    rw [modeIndexSet, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [show Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} by decide, Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton,
        show |(-1 : ℤ)| = 1 by decide, show |(0 : ℤ)| = 0 by decide, show |(1 : ℤ)| = 1 by decide]
      rcases Nat.eq_zero_or_pos r with rfl | hr_pos
      · simp only [show ¬(1 ≤ 0) by omega, ↓reduceIte, Finset.union_empty]
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
          card_boundedRunPairSlice hB (by simp [ValidLengthMode]),
          card_boundedRunPairSlice hB (by simp [ValidLengthMode]),
          card_boundedRunPairSlice hB (by simp [ValidLengthMode])]
        simp only [Nat.cast_zero, zero_add, show (-1 : ℤ) < 0 by omega,
          show ¬((0 : ℤ) < 0) by omega, show ¬((1 : ℤ) < 0) by omega, ↓reduceIte]
        have ht0 : (0 : ℤ).toNat = 0 := rfl
        have ht1 : (1 : ℤ).toNat = 1 := rfl
        rw [ht0, ht1]; ring
      · simp only [show 1 ≤ r from hr_pos, ↓reduceIte]
        have hdisj_u : Disjoint
            ({(false, r, r), (true, r, r), (true, r, r + 1)} : Finset (Bool × ℕ × ℕ))
            {(false, r, r - 1)} := by
          simp only [Finset.disjoint_singleton_right, Finset.mem_insert, Finset.mem_singleton,
            Prod.mk.injEq]; omega
        rw [Finset.sum_union hdisj_u, Finset.sum_singleton,
          Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton,
          card_boundedRunPairSlice hB (by simp [ValidLengthMode]),
          card_boundedRunPairSlice hB (by simp [ValidLengthMode]),
          card_boundedRunPairSlice hB (by simp [ValidLengthMode]),
          card_boundedRunPairSlice hB (by simp [ValidLengthMode]; omega)]
        have hn_neg1 : ¬((r : ℤ) + -1 < 0) := by omega
        have hn_zero : ¬((r : ℤ) + 0 < 0) := by omega
        have hn_pos1 : ¬((r : ℤ) + 1 < 0) := by omega
        have ht_neg1 : ((r : ℤ) + -1).toNat = r - 1 := by omega
        have ht_zero : ((r : ℤ) + 0).toNat = r := by omega
        have ht_pos1 : ((r : ℤ) + 1).toNat = r + 1 := by omega
        simp only [hn_neg1, hn_zero, hn_pos1, ↓reduceIte, ht_neg1, ht_zero, ht_pos1]
        ring
    · intro r₁ _ r₂ _ hne
      exact Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦
        hne ((hr_of_mem hp₁).symm.trans (hr_of_mem hp₂))
  · exact fun _ hp₁ _ hp₂ hne ↦ disjoint_boundedRunPairSlice hB hp₁ hp₂ hne

/-- Equivalent form of `card_boundedRunCoreWords` using `macaulayRamp ((r : ℤ) + i)` directly
(since `boundedCompCount B 0 l₁ = 0` for `1 ≤ B`). -/
theorem card_boundedRunCoreWords_macaulayRamp {B A l₀ l₁ : ℕ} (hB : 1 ≤ B) :
    ((boundedRunCoreWords B A l₀ l₁).card : ℤ) =
      ∑ r ∈ Finset.Icc 0 A,
        (∑ i ∈ Finset.Icc (-1 : ℤ) 1,
          (2 - |i|) * boundedCompCount B (macaulayRamp ((r : ℤ) + i)) l₁) *
          boundedCompCount A r l₀ := by
  rw [card_boundedRunCoreWords hB]
  refine Finset.sum_congr rfl fun r _ ↦ congrArg (· * boundedCompCount A r l₀) ?_
  refine Finset.sum_congr rfl fun i _ ↦ congrArg ((2 - |i|) * ·) ?_
  by_cases hneg : (r : ℤ) + i < 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hneg h, macaulayRamp_of_le_zero (by omega),
      boundedCompCount_zero_mid, ite_eq_right_iff.mpr fun h ↦ by omega]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hneg, macaulayRamp_def]

/-! ### Levy–Yaakobi code `C(n, k)` and its properties -/

/-- Run-restricted balanced code `C(n, k)` consisting of binary words `0^k 1 c 1` of block length
`n` where `c` has length `n - k - 2`, exactly `n / 2 - 2` ones (`true`), and maximum `false`-run
length at most `k - 1`. -/
def levyCode (n k : ℕ) : Finset (List Bool) :=
  if k + 2 ≤ n then
    ((List.wordsOfLength Bool (n - k - 2)).filter fun c ↦
      c.count true = n / 2 - 2 ∧ List.HasMaxRun false (k - 1) c).image fun c ↦
      List.replicate k false ++ [true] ++ c ++ [true]
  else ∅

lemma levyCode_def (n k : ℕ) :
    levyCode n k =
      if k + 2 ≤ n then
        ((List.wordsOfLength Bool (n - k - 2)).filter fun c ↦
          c.count true = n / 2 - 2 ∧ List.HasMaxRun false (k - 1) c).image fun c ↦
          List.replicate k false ++ [true] ++ c ++ [true]
      else ∅ := by rfl

@[simp, grind =] lemma mem_levyCode_iff {n k : ℕ} {w : List Bool} :
    w ∈ levyCode n k ↔
      w.length = n ∧
        ∃ c : List Bool,
          c.length = n - k - 2 ∧ c.count true = n / 2 - 2 ∧ List.HasMaxRun false (k - 1) c ∧
          List.replicate k false ++ [true] ++ c ++ [true] = w := by
  rw [levyCode_def]
  split_ifs with hkn
  · simp only [Finset.mem_image, Finset.mem_filter, List.mem_wordsOfLength]
    constructor
    · rintro ⟨c, ⟨hcl, hct, hrun⟩, rfl⟩
      exact ⟨by simp [hcl]; omega, c, hcl, hct, hrun, rfl⟩
    · rintro ⟨_, c, hcl, hct, hrun, rfl⟩
      exact ⟨c, ⟨hcl, hct, hrun⟩, rfl⟩
  · simp only [Finset.notMem_empty, false_iff, not_and, not_exists]
    intro hw_len c _ _ _ heq
    have := congrArg List.length heq
    simp only [List.length_append, List.length_replicate, List.length_singleton, hw_len] at this
    omega

/-- Every codeword in `levyCode n k` has length `n`. -/
lemma length_of_mem_levyCode {n k : ℕ} {w : List Bool} (hw : w ∈ levyCode n k) :
    w.length = n := (mem_levyCode_iff.mp hw).1

/-- For `1 ≤ k`, `levyCode n k` is a non-overlapping code of block length `n`. -/
theorem levyCode_isNonOverlapping {n k : ℕ} (hk : 1 ≤ k) :
    IsNonOverlapping n (levyCode n k) := by
  rw [isNonOverlapping_iff]
  refine ⟨fun w hw ↦ length_of_mem_levyCode hw, fun u hu v hv p hp_ne hp_lt hp_pref hp_suff ↦ ?_⟩
  rcases (mem_levyCode_iff.mp hu).2 with ⟨c₁, _, _, _, rfl⟩
  rcases (mem_levyCode_iff.mp hv).2 with ⟨c₂, _, _, hc₂_run, rfl⟩
  by_cases hpk : p.length ≤ k
  · have hp_eq : p = List.replicate p.length false := by
      rcases hp_pref with ⟨r, hr⟩
      have htake := congrArg (List.take p.length) hr
      rw [List.take_left] at htake
      simp only [List.append_assoc] at htake
      rw [List.take_append_of_le_length (by simp; omega), List.take_replicate,
        min_eq_left hpk] at htake
      exact htake
    have hlast_p : p.getLast hp_ne = false := by
      have hmem : p.getLast hp_ne ∈ p := List.getLast_mem hp_ne
      generalize p.getLast hp_ne = b at hmem ⊢
      rw [hp_eq] at hmem
      exact List.eq_of_mem_replicate hmem
    rcases hp_suff with ⟨l, hl⟩
    rw [← List.dropLast_append_getLast hp_ne, ← List.append_assoc] at hl
    have hsing : [p.getLast hp_ne] = [true] := List.append_inj_right' hl (by simp)
    simp [hlast_p] at hsing
  · have hrep_pref : List.replicate k false <+: p := by
      rcases hp_pref with ⟨r, hr⟩
      have htake : p.take k = List.replicate k false := by
        have h1 := congrArg (List.take k) hr
        rw [List.take_append_of_le_length (by omega)] at h1
        simp only [List.append_assoc] at h1
        rw [List.take_append_of_le_length (by simp), List.take_replicate, min_self] at h1
        exact h1
      rw [← htake]; exact List.take_prefix k p
    rcases hrep_pref with ⟨p', rfl⟩
    rcases hp_suff with ⟨l, hl⟩
    have hl_pos : 1 ≤ l.length := by
      have hlen_eq := congrArg List.length hl
      simp only [List.length_append, List.length_replicate,
        List.length_singleton] at hlen_eq hp_lt
      omega
    by_cases hlk : l.length ≤ k
    · have hidx : k < (l ++ (List.replicate k false ++ p')).length := by simp; omega
      have hget_lhs : (l ++ (List.replicate k false ++ p'))[k]'hidx = false := by
        rw [List.getElem_append_right hlk, List.getElem_append_left (by simp; omega)]; simp
      have hidx_rhs : k < (List.replicate k false ++ [true] ++ c₂ ++ [true]).length := by simp
      have hget_rhs : (List.replicate k false ++ [true] ++ c₂ ++ [true])[k]'hidx_rhs = true := by
        simp only [List.append_assoc]; rw [List.getElem_append_right (by simp)]; simp
      have hget_eq : (l ++ (List.replicate k false ++ p'))[k]'hidx =
          (List.replicate k false ++ [true] ++ c₂ ++ [true])[k]'hidx_rhs := by congr 1
      rw [hget_lhs, hget_rhs] at hget_eq
      exact Bool.noConfusion hget_eq
    · have hc₂_suff : List.replicate k false ++ p' <:+ c₂ ++ [true] := by
        have hdrop := congrArg (List.drop (k + 1)) hl
        have hrhs : (List.replicate k false ++ [true] ++ c₂ ++ [true]).drop (k + 1) =
            c₂ ++ [true] := by
          rw [show List.replicate k false ++ [true] ++ c₂ ++ [true] =
            (List.replicate k false ++ [true]) ++ (c₂ ++ [true]) by simp [List.append_assoc],
            List.drop_left' (by simp)]
        rw [hrhs, List.drop_append_of_le_length (by omega)] at hdrop
        exact ⟨l.drop (k + 1), hdrop⟩
      rcases hc₂_suff with ⟨q, hq⟩
      have hp'_ne : p' ≠ [] := by
        rintro rfl
        have hk_eq : List.replicate k false = List.replicate (k - 1) false ++ [false] := by
          conv_lhs => rw [← Nat.sub_add_cancel hk, List.replicate_succ']
        rw [List.append_nil, hk_eq, ← List.append_assoc] at hq
        have hsing : [false] = [true] := List.append_inj_right' hq (by simp)
        simp at hsing
      rw [← List.dropLast_append_getLast hp'_ne,
        show q ++ (List.replicate k false ++ (p'.dropLast ++ [p'.getLast hp'_ne])) =
          (q ++ List.replicate k false ++ p'.dropLast) ++ [p'.getLast hp'_ne] by
          simp [List.append_assoc]] at hq
      have hc₂_eq : q ++ List.replicate k false ++ p'.dropLast = c₂ :=
        List.append_inj_left' hq (by simp)
      have hge_k : k ≤ List.longestRun false c₂ := hc₂_eq ▸ le_longestRun_of_replicate_infix
      rw [List.hasMaxRun_def] at hc₂_run; omega

/-- For even `n ≥ 4`, every codeword in `levyCode n k` is polarity-balanced relative to `{true}`.
-/
theorem levyCode_isPolarityBalanced {n k : ℕ} (heven : Even n) (hn : 4 ≤ n)
    {w : List Bool} (hw : w ∈ levyCode n k) :
    IsPolarityBalanced ({true} : Finset Bool) w := by
  rcases mem_levyCode_iff.mp hw with ⟨hw_len, c, _, hct, _, rfl⟩
  rw [isPolarityBalanced_iff_even (hw_len.symm ▸ heven), posCount_bool_singleton_true, hw_len]
  simp only [List.count_append, count_true_replicate_false, List.count_singleton,
    beq_self_eq_true, ↓reduceIte, hct]
  rcases heven with ⟨m, rfl⟩; omega

/-- For `1 ≤ k`, every codeword in `levyCode n k` has maximum `false`-run length at most `k`. -/
theorem levyCode_hasMaxRun_false {n k : ℕ} (hk : 1 ≤ k) {w : List Bool}
    (hw : w ∈ levyCode n k) :
    List.HasMaxRun false k w := by
  rcases (mem_levyCode_iff.mp hw).2 with ⟨c, _, _, hc_run, rfl⟩
  rw [List.hasMaxRun_def] at hc_run ⊢
  rw [longestRun_false_levyWord]; omega

/-! ### Exact cardinality of `levyCode n k` -/

/-- When `k = 1`, `n` is even, and `4 < n`, `levyCode n 1` is empty. -/
theorem card_levyCode_one {n : ℕ} (heven : Even n) (hn : 4 < n) :
    (levyCode n 1).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro w hw
  rcases mem_levyCode_iff.mp hw with ⟨_, c, hcl, hct, hrun, _⟩
  rw [Nat.sub_self, List.hasMaxRun_def, Nat.le_zero, List.longestRun_eq_zero_iff] at hrun
  have hcf : c.count false = 0 := List.count_eq_zero.mpr hrun
  have hsum := count_true_add_count_false c
  rcases heven with ⟨m, rfl⟩; omega

/-- Exact cardinality of `levyCode n k` when `n` is even, `4 < n`, and `2 ≤ k ≤ n / 2`, expressed
via `boundedCompCount` over `r ∈ Finset.Icc (⌈(n : ℝ) / (2 * (k : ℝ))⌉₊ - 1) (n / 2 - k)`. -/
theorem card_levyCode_of_two_le {n k : ℕ} (heven : Even n) (hn : 4 < n)
    (hk2 : 2 ≤ k) (hkn : k ≤ n / 2) :
    ((levyCode n k).card : ℤ) =
      ∑ r ∈ Finset.Icc (⌈(n : ℝ) / (2 * (k : ℝ))⌉₊ - 1) (n / 2 - k),
        (∑ i ∈ Finset.Icc (-1 : ℤ) 1,
          (2 - |i|) * ((n / 2 - 3).chooseInt ((r : ℤ) - 1 + i) : ℤ)) *
          boundedCompCount (n / 2 - k) r (k - 1) := by
  have hev_eq : 2 * (n / 2) = n := by rcases heven with ⟨m, rfl⟩; omega
  have hkn_add : k + 2 ≤ n := by omega
  let B := n / 2 - 2
  let A := n / 2 - k
  let l₀ := k - 1
  have hB : 1 ≤ B := by omega
  have hcard_eq_core : (levyCode n k).card = (boundedRunCoreWords B A l₀ B).card := by
    rw [levyCode_def, ite_eq_left_iff.mpr fun h ↦ absurd hkn_add h]
    have hfilter :
        ((List.wordsOfLength Bool (n - k - 2)).filter fun c ↦
          c.count true = B ∧ List.HasMaxRun false l₀ c) = boundedRunCoreWords B A l₀ B := by
      ext c
      simp only [Finset.mem_filter, List.mem_wordsOfLength, mem_boundedRunCoreWords_iff,
        show A + B = n - k - 2 by omega]
      refine ⟨fun ⟨hl, ht, hr0⟩ ↦ ⟨hl, ht, hr0, ?_⟩, fun ⟨hl, ht, hr0, _⟩ ↦ ⟨hl, ht, hr0⟩⟩
      rw [List.hasMaxRun_def, ← ht]
      exact longestRun_le_count true c
    rw [hfilter, Finset.card_image_of_injOn]
    intro c₁ _ c₂ _ heq
    simp only [List.append_assoc, List.append_cancel_left_eq] at heq
    exact List.append_cancel_right heq
  rw [hcard_eq_core, card_boundedRunCoreWords hB]
  have Dinner : ∀ r : ℕ,
      (∑ i ∈ Finset.Icc (-1 : ℤ) 1,
        (2 - |i|) *
          (if (r : ℤ) + i < 0 then 0 else boundedCompCount B ((r : ℤ) + i).toNat B)) =
      ∑ i ∈ Finset.Icc (-1 : ℤ) 1,
        (2 - |i|) * ((n / 2 - 3).chooseInt ((r : ℤ) - 1 + i) : ℤ) := fun r ↦ by
    refine Finset.sum_congr rfl fun i _ ↦ congrArg ((2 - |i|) * ·) ?_
    have hBm1 : B - 1 = n / 2 - 3 := by omega
    by_cases hneg : (r : ℤ) + i < 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hneg h,
        Nat.chooseInt_of_neg (n / 2 - 3) (by omega), Nat.cast_zero]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hneg, boundedCompCount_of_le hB le_rfl, hBm1,
        Int.toNat_of_nonneg (by omega), show (r : ℤ) + i - 1 = (r : ℤ) - 1 + i by ring]
  have hsum0 :
      (∑ r ∈ Finset.Icc 0 A,
        (∑ i ∈ Finset.Icc (-1 : ℤ) 1,
          (2 - |i|) *
            (if (r : ℤ) + i < 0 then 0 else boundedCompCount B ((r : ℤ) + i).toNat B)) *
          boundedCompCount A r l₀) =
      ∑ r ∈ Finset.Icc 0 A,
        (∑ i ∈ Finset.Icc (-1 : ℤ) 1,
          (2 - |i|) * ((n / 2 - 3).chooseInt ((r : ℤ) - 1 + i) : ℤ)) *
          boundedCompCount A r l₀ :=
    Finset.sum_congr rfl fun r _ ↦ congrArg (· * boundedCompCount A r l₀) (Dinner r)
  rw [hsum0]
  exact sum_Icc_zero_mul_boundedCompCount_eq heven (by omega) hkn _

/-- Uniform `boundedCompCount` cardinality formula for `levyCode n k` across all `1 ≤ k ≤ n / 2`
when `n` is even and `4 < n` (including `k = 1`, where `boundedCompCount (n / 2 - 1) r 0 = 0`). -/
theorem card_levyCode_eq_sum_boundedCompCount {n k : ℕ} (heven : Even n) (hn : 4 < n)
    (hk1 : 1 ≤ k) (hkn : k ≤ n / 2) :
    ((levyCode n k).card : ℤ) =
      ∑ r ∈ Finset.Icc (⌈(n : ℝ) / (2 * (k : ℝ))⌉₊ - 1) (n / 2 - k),
        (∑ i ∈ Finset.Icc (-1 : ℤ) 1,
          (2 - |i|) * ((n / 2 - 3).chooseInt ((r : ℤ) - 1 + i) : ℤ)) *
          boundedCompCount (n / 2 - k) r (k - 1) := by
  by_cases hk_one : k = 1
  · subst hk_one
    rw [card_levyCode_one heven hn, Nat.cast_zero, Nat.sub_self]
    symm
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    rw [Finset.mem_Icc] at hr
    have hgt1 : (1 : ℝ) < (n : ℝ) / (2 * ((1 : ℕ) : ℝ)) := by
      rw [Nat.cast_one, mul_one, one_lt_div (by positivity)]
      exact_mod_cast (show 2 < n by omega)
    have hceil_ge2 : 2 ≤ ⌈(n : ℝ) / (2 * ((1 : ℕ) : ℝ))⌉₊ := by
      by_contra hlt
      have hle1 : (n : ℝ) / (2 * ((1 : ℕ) : ℝ)) ≤ ((1 : ℕ) : ℝ) :=
        Nat.ceil_le.mp (by omega)
      simp only [Nat.cast_one] at hle1; linarith
    rw [boundedCompCount_zero_right (by omega), mul_zero]
  · exact card_levyCode_of_two_le heven hn (by omega) hkn

/-- Expanded triple-sum cardinality formula for `levyCode n k` when `n` is even, `4 < n`, and
`2 ≤ k ≤ n / 2`, substituting the inclusion-exclusion sum for `boundedCompCount`. -/
theorem card_levyCode_of_two_le_expanded {n k : ℕ} (heven : Even n) (hn : 4 < n)
    (hk2 : 2 ≤ k) (hkn : k ≤ n / 2) :
    ((levyCode n k).card : ℤ) =
      ∑ r ∈ Finset.Icc (⌈(n : ℝ) / (2 * (k : ℝ))⌉₊ - 1) (n / 2 - k),
        ∑ i ∈ Finset.Icc (-1 : ℤ) 1,
          ∑ j ∈ Finset.range ((n / 2 - k - r) / (k - 1) + 1),
            (-1 : ℤ) ^ j * (2 - |i|) * ((n / 2 - 3).chooseInt ((r : ℤ) - 1 + i) : ℤ) *
              (r.choose j : ℤ) * ((n / 2 - k - (k - 1) * j - 1).choose (r - 1) : ℤ) := by
  rw [card_levyCode_of_two_le heven hn hk2 hkn]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.mem_Icc] at hr
  have hbcc :
      boundedCompCount (n / 2 - k) r (k - 1) =
        ∑ j ∈ Finset.range ((n / 2 - k - r) / (k - 1) + 1),
          (-1 : ℤ) ^ j * (r.choose j : ℤ) *
            ((n / 2 - k - (k - 1) * j - 1).choose (r - 1) : ℤ) := by
    by_cases hkeq : k = n / 2
    · have hr0 : r = 0 := by omega
      subst hr0
      simp [hkeq]
    · have hn_eq : 2 * (n / 2) = n := by rcases heven with ⟨m, rfl⟩; omega
      have hgt1 : (1 : ℝ) < (n : ℝ) / (2 * (k : ℝ)) := by
        rw [one_lt_div (by positivity)]
        exact_mod_cast (show 2 * k < n by omega)
      have hceil_ge2 : 2 ≤ ⌈(n : ℝ) / (2 * (k : ℝ))⌉₊ := by
        by_contra hlt
        have hle1 : (n : ℝ) / (2 * (k : ℝ)) ≤ ((1 : ℕ) : ℝ) := Nat.ceil_le.mp (by omega)
        simp only [Nat.cast_one] at hle1; linarith
      have hr1 : 1 ≤ r := by omega
      rw [boundedCompCount_def, ite_eq_right_iff.mpr fun h ↦ by omega,
        ite_eq_right_iff.mpr fun h ↦ by omega, ite_eq_right_iff.mpr fun h ↦ by omega]
  rw [hbcc, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Repaired expanded triple-sum cardinality formula for `levyCode n k` across all
`1 ≤ k ≤ n / 2` when `n` is even and `4 < n`. -/
theorem card_levyCode_repaired {n k : ℕ} (heven : Even n) (hn : 4 < n)
    (hk1 : 1 ≤ k) (hkn : k ≤ n / 2) :
    ((levyCode n k).card : ℤ) =
      if k = 1 then 0
      else
        ∑ r ∈ Finset.Icc (⌈(n : ℝ) / (2 * (k : ℝ))⌉₊ - 1) (n / 2 - k),
          ∑ i ∈ Finset.Icc (-1 : ℤ) 1,
            ∑ j ∈ Finset.range ((n / 2 - k - r) / (k - 1) + 1),
              (-1 : ℤ) ^ j * (2 - |i|) * ((n / 2 - 3).chooseInt ((r : ℤ) - 1 + i) : ℤ) *
                (r.choose j : ℤ) * ((n / 2 - k - (k - 1) * j - 1).choose (r - 1) : ℤ) := by
  by_cases hk_one : k = 1
  · subst hk_one; simp [card_levyCode_one heven hn]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk_one]
    exact card_levyCode_of_two_le_expanded heven hn (by omega) hkn

/-- Concrete evaluation at `(n, k) = (8, 2)`: `levyCode 8 2` has exactly `3` codewords
(`00101011`, `00110101`, `00101101`). -/
theorem card_levyCode_eight_two : (levyCode 8 2).card = 3 := by
  have h := card_levyCode_of_two_le (n := 8) (k := 2) (by decide) (by omega) (by omega) (by omega)
  have hceil : ⌈((8 : ℕ) : ℝ) / (2 * ((2 : ℕ) : ℝ))⌉₊ = 2 := by
    rw [show ((8 : ℕ) : ℝ) / (2 * ((2 : ℕ) : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Nat.ceil_natCast]
  rw [hceil] at h
  change ((levyCode 8 2).card : ℤ) =
    ∑ r ∈ Finset.Icc (1 : ℕ) 2,
      (∑ i ∈ Finset.Icc (-1 : ℤ) 1,
        (2 - |i|) * ((1 : ℕ).chooseInt ((r : ℤ) - 1 + i) : ℤ)) *
        boundedCompCount 2 r 1 at h
  rw [show Finset.Icc (1 : ℕ) 2 = {1, 2} by decide, Finset.sum_insert (by decide),
    Finset.sum_singleton, boundedCompCount_eq_zero_of_mul_lt (show 1 * 1 < 2 by omega),
    mul_zero, zero_add] at h
  have hbcc2 : boundedCompCount 2 2 1 = 1 := by simp [boundedCompCount_def]
  rw [hbcc2, mul_one, show Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at h
  have hc_0 : (1 : ℕ).chooseInt 0 = 1 := Nat.chooseInt_zero_right 1
  have hc_1 : (1 : ℕ).chooseInt 1 = 1 := Nat.chooseInt_self 1
  have hc_2 : (1 : ℕ).chooseInt 2 = 0 := Nat.chooseInt_of_gt 1 (by omega)
  norm_num [hc_0, hc_1, hc_2] at h
  exact_mod_cast h

/-- At `(n, k) = (8, 2)`, `((levyCode 8 2).card : ℤ)` disagrees with both the unshifted
`chooseInt ((r : ℤ) + i)` sum (which equals `1`) and the `(n / 2 - 2 * k) / r` truncated triple
sum with `chooseInt ((r : ℤ) + i)` (which equals `4`). -/
theorem card_levyCode_eight_two_ne_unshifted :
    ((levyCode 8 2).card : ℤ) ≠
      (∑ r ∈ Finset.Icc (⌈((8 : ℕ) : ℝ) / (2 * ((2 : ℕ) : ℝ))⌉₊ - 1) (8 / 2 - 2),
        (∑ i ∈ Finset.Icc (-1 : ℤ) 1,
          (2 - |i|) * ((8 / 2 - 3).chooseInt ((r : ℤ) + i) : ℤ)) *
          boundedCompCount (8 / 2 - 2) r (2 - 1)) ∧
    ((levyCode 8 2).card : ℤ) ≠
      (∑ r ∈ Finset.Icc (⌈((8 : ℕ) : ℝ) / (2 * ((2 : ℕ) : ℝ))⌉₊ - 1) (8 / 2 - 2),
        ∑ i ∈ Finset.Icc (-1 : ℤ) 1,
          ∑ j ∈ Finset.range ((8 / 2 - 2 * 2) / r + 1),
            (-1 : ℤ) ^ j * (2 - |i|) * ((8 / 2 - 3).chooseInt ((r : ℤ) + i) : ℤ) *
              (r.choose j : ℤ) * ((8 / 2 - 2 - (2 - 1) * j - 1).choose (r - 1) : ℤ)) := by
  have hceil : ⌈((8 : ℕ) : ℝ) / (2 * ((2 : ℕ) : ℝ))⌉₊ = 2 := by
    rw [show ((8 : ℕ) : ℝ) / (2 * ((2 : ℕ) : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Nat.ceil_natCast]
  rw [card_levyCode_eight_two, hceil]
  have hbcc1 : boundedCompCount 2 1 1 = 0 := boundedCompCount_eq_zero_of_mul_lt (by omega)
  have hbcc2 : boundedCompCount 2 2 1 = 1 := by simp [boundedCompCount_def]
  have hc0 : (1 : ℕ).chooseInt 0 = 1 := Nat.chooseInt_zero_right 1
  have hc1 : (1 : ℕ).chooseInt 1 = 1 := Nat.chooseInt_self 1
  have hc2 : (1 : ℕ).chooseInt 2 = 0 := Nat.chooseInt_of_gt 1 (by omega)
  have hc3 : (1 : ℕ).chooseInt 3 = 0 := Nat.chooseInt_of_gt 1 (by omega)
  rw [show 2 - 1 = 1 by rfl, show 8 / 2 - 2 = 2 by rfl,
    show 8 / 2 - 2 * 2 = 0 by rfl, show Finset.Icc (1 : ℕ) 2 = {1, 2} by decide,
    show Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} by decide]
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)),
    Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1} : Finset ℤ)),
    Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1} : Finset ℤ)),
    Finset.sum_singleton, hbcc1, hbcc2, Nat.zero_div]
  norm_num [hc0, hc1, hc2, hc3]

private lemma longestRun_false_alternating_append_trues (t m : ℕ) :
    List.longestRun false
      (List.flatten (List.replicate t [false, true]) ++ List.replicate m true) ≤ 1 := by
  induction t with
  | zero =>
    simp only [List.replicate_zero, List.flatten_nil, List.nil_append]
    rw [(List.longestRun_eq_zero_iff false _).mpr (by simp)]; omega
  | succ t iht =>
    simp only [List.replicate_succ, List.flatten_cons, List.cons_append, List.nil_append]
    rw [List.longestRun_cons, List.leadingRun_cons_self,
      List.leadingRun_cons_of_ne (by decide), List.longestRun_cons_of_ne (by decide)]
    exact max_le le_rfl iht

/-- For every even `n ≥ 4` and `2 ≤ k ≤ n / 2`, `levyCode n k` is nonempty. -/
theorem levyCode_nonempty {n k : ℕ} (heven : Even n) (hn : 4 ≤ n)
    (hk2 : 2 ≤ k) (hkn : k ≤ n / 2) :
    (levyCode n k).Nonempty := by
  let A := n / 2 - k
  let B := n / 2 - 2
  let c := List.flatten (List.replicate A [false, true]) ++ List.replicate (B - A) true
  have hc_len : c.length = n - k - 2 := by
    have hev_eq : 2 * (n / 2) = n := by rcases heven with ⟨m, rfl⟩; omega
    simp only [c, List.length_append, List.length_flatten, List.map_replicate, List.length_cons,
      List.length_nil, List.sum_replicate, smul_eq_mul, List.length_replicate]; omega
  have hc_true : c.count true = B := by
    have hfl_t : ∀ t : ℕ, (List.flatten (List.replicate t [false, true])).count true = t := by
      intro t; induction t with
      | zero => simp
      | succ t iht => simp [List.replicate_succ, iht]
    simp only [c, List.count_append, hfl_t, List.count_replicate_self]; omega
  have hc_run : List.HasMaxRun false (k - 1) c := by
    rw [List.hasMaxRun_def]
    exact (longestRun_false_alternating_append_trues A (B - A)).trans (by omega)
  exact ⟨List.replicate k false ++ [true] ++ c ++ [true],
    mem_levyCode_iff.mpr ⟨by simp [hc_len]; omega, c, hc_len, hc_true, hc_run, rfl⟩⟩

end Papers.arxiv_2410_18458
