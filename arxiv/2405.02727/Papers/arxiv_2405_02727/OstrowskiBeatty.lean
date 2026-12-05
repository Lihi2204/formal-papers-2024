module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Barnoff, Curtis Bright, Jeffrey
   Shallit, "Using finite automata to compute the base-$b$ representation of the golden ratio
   and other quadratic irrationals", arXiv:2405.02727 (v1), https://arxiv.org/abs/2405.02727,
   DOI: https://doi.org/10.1007/978-3-031-71112-1_3. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_02727.Defs
public import PaperLib.Dynamics.Circle.Ostrowski
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ostrowski Numeration, Continued Fractions, and Beatty Shift Identities

Formalizes Section 4.2 of Aaron Barnoff, Curtis Bright, and Jeffrey Shallit, *"Using finite
automata to compute the base-`b` representation of the golden ratio and other quadratic
irrationals"* (`arXiv:2405.02727v1`), on canonical `GenContFract.cfDen`, `GenContFract.cfNum`,
`Dynamics.cfIter`, `Dynamics.cfPartQuot`, `Dynamics.cfPartQuotNat`, and `Dynamics.convDen`,
under standard Lean axioms.

## Main declarations

* `ostrowskiEval`, `ostrowskiNumEval`, `IsValidOstrowski`, `ostrowskiEval_lt_cfDen`,
  `existsUnique_ostrowski`, `ostrowskiWordEval`, `IsValidOstrowskiWord`,
  `IsCanonicalOstrowskiWord`, `ostrowskiFinWordEval`, `IsValidOstrowskiFinWord`,
  `existsUnique_ostrowskiWord`.
* `piPartialQuotients`, `sqrtThreeAddOnePartialQuotients`,
  `sqrtThreeSubOneDivTwoPartialQuotients`, `bronzePartialQuotients`, `cf0311PartialQuotients`,
  `irrational_sqrtThreeSubOneDivTwo`, `irrational_sqrtThreeAddOne`, `irrational_bronzeFrac`,
  `irrational_cf0311`, and `cfPartQuotNat_*` periodicity proofs.
* `errata_line443_dropped_zero`, `ostrowski_sqrtThreeAddOne_37_example`,
  `errata_line443_reversed_rule3`, `cfDen_add_period`, `ostrowskiNumEval_eq_natFloor`,
  `ostrowski_beatty_shift`, `ostrowskiWordEval_beatty_shift`,
  `ostrowski_beatty_shift_of_periodic_real`, `errata_line502_counterexample`,
  `repaired_line502_identity`, `line511_example`, `floor_mul_ratLinear_eq_div`,
  `floor_mul_ratLinear_eq_floor_div`, `natFloor_mul_ratLinear_eq_div`,
  `natFloor_mul_ratLinear_eq_natFloor_div`.
-/

public section

namespace Papers.arxiv_2405_02727

/-! ### Part 1: Ostrowski Evaluation, Rules 1–3, and Uniqueness on Canonical `cfDen` -/

/-- Least-significant-digit-first Ostrowski evaluation `∑_{0 ≤ i < n} a_i q_i` on
`GenContFract.cfDen`. -/
@[expose] def ostrowskiEval (d a : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ i : Fin n, a i.val * GenContFract.cfDen (fun j ↦ d (j + 1)) i.val

/-- Dual unit-interval numerator evaluation `∑_{0 ≤ i < n} a_i p_i` on `GenContFract.cfNum`. -/
@[expose] def ostrowskiNumEval (d a : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ i : Fin n, a i.val * GenContFract.cfNum (fun j ↦ d (j + 1)) i.val

theorem ostrowskiEval_def (d a : ℕ → ℕ) (n : ℕ) :
    ostrowskiEval d a n =
      ∑ i : Fin n, a i.val * GenContFract.cfDen (fun j ↦ d (j + 1)) i.val := rfl
theorem ostrowskiNumEval_def (d a : ℕ → ℕ) (n : ℕ) :
    ostrowskiNumEval d a n =
      ∑ i : Fin n, a i.val * GenContFract.cfNum (fun j ↦ d (j + 1)) i.val := rfl
@[simp, grind =] theorem ostrowskiEval_zero (d a : ℕ → ℕ) : ostrowskiEval d a 0 = 0 := by
  simp [ostrowskiEval]
@[simp, grind =] theorem ostrowskiNumEval_zero (d a : ℕ → ℕ) : ostrowskiNumEval d a 0 = 0 := by
  simp [ostrowskiNumEval]
@[simp, grind =] theorem ostrowskiEval_succ (d a : ℕ → ℕ) (n : ℕ) :
    ostrowskiEval d a (n + 1) =
      ostrowskiEval d a n + a n * GenContFract.cfDen (fun j ↦ d (j + 1)) n := by
  simp [ostrowskiEval, Fin.sum_univ_castSucc]
@[simp, grind =] theorem ostrowskiNumEval_succ (d a : ℕ → ℕ) (n : ℕ) :
    ostrowskiNumEval d a (n + 1) =
      ostrowskiNumEval d a n + a n * GenContFract.cfNum (fun j ↦ d (j + 1)) n := by
  simp [ostrowskiNumEval, Fin.sum_univ_castSucc]

theorem ostrowskiEval_congr {d a b : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, a i = b i) :
    ostrowskiEval d a n = ostrowskiEval d b n :=
  Finset.sum_congr rfl fun i _ ↦ by rw [h i.val i.isLt]
theorem ostrowskiNumEval_congr {d a b : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, a i = b i) :
    ostrowskiNumEval d a n = ostrowskiNumEval d b n :=
  Finset.sum_congr rfl fun i _ ↦ by rw [h i.val i.isLt]

/-- Validity of an LSB-first Ostrowski digit sequence `a : ℕ → ℕ` of length `n` under Rules 1–3:
(1) `a 0 < d 1`, (2) `a i ≤ d (i + 1)` for `1 ≤ i < n`, and
(3) for `1 ≤ i < n`, `a i = d (i + 1) → a (i - 1) = 0`. -/
def IsValidOstrowski (d a : ℕ → ℕ) (n : ℕ) : Prop :=
  (0 < n → a 0 < d 1) ∧ (∀ i < n, 1 ≤ i → a i ≤ d (i + 1)) ∧
  (∀ i < n, 1 ≤ i → a i = d (i + 1) → a (i - 1) = 0)

theorem isValidOstrowski_iff (d a : ℕ → ℕ) (n : ℕ) :
    IsValidOstrowski d a n ↔
      (0 < n → a 0 < d 1) ∧ (∀ i < n, 1 ≤ i → a i ≤ d (i + 1)) ∧
      (∀ i < n, 1 ≤ i → a i = d (i + 1) → a (i - 1) = 0) := Iff.rfl
@[simp] theorem isValidOstrowski_zero (d a : ℕ → ℕ) : IsValidOstrowski d a 0 := by
  simp [IsValidOstrowski]
theorem IsValidOstrowski.of_le {d a : ℕ → ℕ} {n m : ℕ} (h : IsValidOstrowski d a n)
    (hmn : m ≤ n) : IsValidOstrowski d a m :=
  ⟨fun hm ↦ h.1 (lt_of_lt_of_le hm hmn), fun i hi h1 ↦ h.2.1 i (lt_of_lt_of_le hi hmn) h1,
   fun i hi h1 heq ↦ h.2.2 i (lt_of_lt_of_le hi hmn) h1 heq⟩
private theorem isValidOstrowski_of_congr {d a b : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, a i = b i)
    (ha : IsValidOstrowski d a n) : IsValidOstrowski d b n :=
  ⟨fun hn ↦ by rw [← h 0 hn]; exact ha.1 hn,
   fun i hi h1 ↦ by rw [← h i hi]; exact ha.2.1 i hi h1,
   fun i hi h1 heq ↦ by rw [← h (i - 1) (by omega)]; exact ha.2.2 i hi h1 (by rwa [h i hi])⟩
theorem isValidOstrowski_congr {d a b : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, a i = b i) :
    IsValidOstrowski d a n ↔ IsValidOstrowski d b n :=
  ⟨isValidOstrowski_of_congr h, isValidOstrowski_of_congr fun i hi ↦ (h i hi).symm⟩

/-- When all partial quotients `d i` (`i ≥ 1`) are positive, `cfDen` is nondecreasing. -/
theorem cfDen_le_succ {d : ℕ → ℕ} (hd : ∀ i ≥ 1, 1 ≤ d i) (k : ℕ) :
    GenContFract.cfDen (fun j ↦ d (j + 1)) k ≤ GenContFract.cfDen (fun j ↦ d (j + 1)) (k + 1) := by
  cases k with
  | zero => exact hd 1 (by omega)
  | succ m =>
    rw [GenContFract.cfDen_add_two]
    have : GenContFract.cfDen (fun j ↦ d (j + 1)) (m + 1) ≤
        d (m + 1 + 1) * GenContFract.cfDen (fun j ↦ d (j + 1)) (m + 1) :=
      Nat.le_mul_of_pos_left _ (hd (m + 2) (by omega))
    omega

/-- Every valid Ostrowski representation `a` of length `n` satisfies
`∑_{0 ≤ i < n} a_i q_i < q_n`. -/
theorem ostrowskiEval_lt_cfDen {d a : ℕ → ℕ} {n : ℕ} (ha : IsValidOstrowski d a n) :
    ostrowskiEval d a n < GenContFract.cfDen (fun j ↦ d (j + 1)) n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | k
    · simp
    · simpa using ha.1 Nat.zero_lt_one
    · have ih1 := ih (k + 1) (by omega) (ha.of_le (by omega))
      have ih0 := ih k (by omega) (ha.of_le (by omega))
      have hle := ha.2.1 (k + 1) (by omega) (by omega)
      have heqd : d (k + 1 + 1) = d (k + 2) := rfl
      rw [ostrowskiEval_succ, GenContFract.cfDen_add_two, heqd]
      by_cases heq : a (k + 1) = d (k + 2)
      · have hk0 : a k = 0 := ha.2.2 (k + 1) (by omega) (by omega) heq
        rw [heq, ostrowskiEval_succ, hk0, zero_mul, add_zero]; omega
      · have : (a (k + 1) + 1) * GenContFract.cfDen (fun j ↦ d (j + 1)) (k + 1) ≤
            d (k + 2) * GenContFract.cfDen (fun j ↦ d (j + 1)) (k + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        nlinarith

/-! ### Part 2: MSB-First Ostrowski Words, Bridges, and Greedy Uniqueness -/

/-- LSB-first digit at index `i` of an MSB-first word `w : List ℕ` (zero beyond `w.length`). -/
@[expose] def ostrowskiWordDigit (w : List ℕ) (i : ℕ) : ℕ := w.reverse.getD i 0

@[simp, grind =] theorem ostrowskiWordDigit_nil (i : ℕ) : ostrowskiWordDigit [] i = 0 := rfl
theorem ostrowskiWordDigit_cons_of_lt (x : ℕ) (w : List ℕ) {i : ℕ} (hi : i < w.length) :
    ostrowskiWordDigit (x :: w) i = ostrowskiWordDigit w i := by
  simp only [ostrowskiWordDigit, List.reverse_cons, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by simpa using hi)]
@[simp, grind =] theorem ostrowskiWordDigit_cons_length (x : ℕ) (w : List ℕ) :
    ostrowskiWordDigit (x :: w) w.length = x := by
  simp [ostrowskiWordDigit, List.getD_eq_getElem?_getD]

/-- Most-significant-digit-first Ostrowski word evaluation
`[a_{n-1} ⋯ a_0]_α = ∑_{0 ≤ i < n} a_i q_i`. -/
@[expose] def ostrowskiWordEval (d : ℕ → ℕ) (w : List ℕ) : ℕ :=
  ostrowskiEval d (ostrowskiWordDigit w) w.length

/-- Validity of an MSB-first Ostrowski word `w : List ℕ` under Rules 1–3. -/
def IsValidOstrowskiWord (d : ℕ → ℕ) (w : List ℕ) : Prop :=
  IsValidOstrowski d (ostrowskiWordDigit w) w.length

/-- Canonical MSB-first Ostrowski words are valid and have no leading zero. -/
def IsCanonicalOstrowskiWord (d : ℕ → ℕ) (w : List ℕ) : Prop :=
  IsValidOstrowskiWord d w ∧ ∀ h : w ≠ [], w.head h ≠ 0

/-- MSB-first Ostrowski evaluation of a bounded-alphabet word `w : List (Fin (c + 1))`. -/
@[expose] def ostrowskiFinWordEval (d : ℕ → ℕ) {c : ℕ} (w : List (Fin (c + 1))) : ℕ :=
  ostrowskiWordEval d (w.map Fin.val)

/-- Validity of a bounded-alphabet MSB-first Ostrowski word `w : List (Fin (c + 1))`. -/
def IsValidOstrowskiFinWord (d : ℕ → ℕ) {c : ℕ} (w : List (Fin (c + 1))) : Prop :=
  IsValidOstrowskiWord d (w.map Fin.val)

theorem ostrowskiWordEval_def (d : ℕ → ℕ) (w : List ℕ) :
    ostrowskiWordEval d w = ostrowskiEval d (ostrowskiWordDigit w) w.length := rfl
theorem isValidOstrowskiWord_iff (d : ℕ → ℕ) (w : List ℕ) :
    IsValidOstrowskiWord d w ↔ IsValidOstrowski d (ostrowskiWordDigit w) w.length := Iff.rfl
theorem isCanonicalOstrowskiWord_iff (d : ℕ → ℕ) (w : List ℕ) :
    IsCanonicalOstrowskiWord d w ↔ IsValidOstrowskiWord d w ∧ ∀ h : w ≠ [], w.head h ≠ 0 :=
  Iff.rfl
@[simp, grind =] theorem ostrowskiFinWordEval_eq (d : ℕ → ℕ) {c : ℕ} (w : List (Fin (c + 1))) :
    ostrowskiFinWordEval d w = ostrowskiWordEval d (w.map Fin.val) := rfl
@[simp, grind =] theorem isValidOstrowskiFinWord_iff (d : ℕ → ℕ) {c : ℕ} (w : List (Fin (c + 1))) :
    IsValidOstrowskiFinWord d w ↔ IsValidOstrowskiWord d (w.map Fin.val) := Iff.rfl
@[simp, grind =] theorem ostrowskiWordEval_nil (d : ℕ → ℕ) : ostrowskiWordEval d [] = 0 := by
  simp [ostrowskiWordEval]
@[simp, grind =] theorem ostrowskiWordEval_cons (d : ℕ → ℕ) (x : ℕ) (w : List ℕ) :
    ostrowskiWordEval d (x :: w) =
      ostrowskiWordEval d w + x * GenContFract.cfDen (fun j ↦ d (j + 1)) w.length := by
  rw [ostrowskiWordEval_def, List.length_cons, ostrowskiEval_succ,
    ostrowskiWordDigit_cons_length, ostrowskiWordEval_def]
  exact congrArg (· + _) (ostrowskiEval_congr fun _ hi ↦ ostrowskiWordDigit_cons_of_lt x w hi)
@[grind =] theorem ostrowskiWordEval_zero_cons (d : ℕ → ℕ) (w : List ℕ) :
    ostrowskiWordEval d (0 :: w) = ostrowskiWordEval d w := by simp
@[simp, grind =] theorem ostrowskiWordEval_replicate_zero_append (d : ℕ → ℕ) (k : ℕ) (w : List ℕ) :
    ostrowskiWordEval d (List.replicate k 0 ++ w) = ostrowskiWordEval d w := by
  induction k with | zero => simp | succ k ih => simp [List.replicate_succ, ih]
@[simp] theorem isValidOstrowskiWord_nil (d : ℕ → ℕ) : IsValidOstrowskiWord d [] := by
  simp [IsValidOstrowskiWord]

/-- Dropping the most-significant digit preserves validity of an MSB-first Ostrowski word. -/
theorem IsValidOstrowskiWord.of_cons {d : ℕ → ℕ} {x : ℕ} {w : List ℕ}
    (h : IsValidOstrowskiWord d (x :: w)) : IsValidOstrowskiWord d w :=
  (isValidOstrowski_congr fun _ hi ↦ ostrowskiWordDigit_cons_of_lt x w hi).mp
    (h.of_le (Nat.le_succ _))

/-- Prepending a leading zero preserves validity of an MSB-first Ostrowski word when `d i ≥ 1`. -/
theorem isValidOstrowskiWord_zero_cons {d : ℕ → ℕ} (hd : ∀ i ≥ 1, 1 ≤ d i) (w : List ℕ) :
    IsValidOstrowskiWord d (0 :: w) ↔ IsValidOstrowskiWord d w := by
  refine ⟨IsValidOstrowskiWord.of_cons, fun hw ↦ ?_⟩
  rw [isValidOstrowskiWord_iff, isValidOstrowski_iff] at hw ⊢
  refine ⟨fun _ ↦ ?_, fun i hi h1 ↦ ?_, fun i hi h1 heq ↦ ?_⟩
  · cases w with
    | nil => have := hd 1 (by omega); simp [ostrowskiWordDigit]; omega
    | cons y t => rw [ostrowskiWordDigit_cons_of_lt 0 (y :: t) (by simp)]; exact hw.1 (by simp)
  · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
    · rw [ostrowskiWordDigit_cons_of_lt 0 w hlt]; exact hw.2.1 i hlt h1
    · rw [ostrowskiWordDigit_cons_length]; exact Nat.zero_le _
  · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
    · rw [ostrowskiWordDigit_cons_of_lt 0 w hlt] at heq
      rw [ostrowskiWordDigit_cons_of_lt 0 w (by omega)]; exact hw.2.2 i hlt h1 heq
    · rw [ostrowskiWordDigit_cons_length] at heq; have := hd (w.length + 1) (by omega); omega

/-- Every valid MSB-first Ostrowski word `w` evaluates strictly below `q_{w.length}`. -/
theorem ostrowskiWordEval_lt_cfDen {d : ℕ → ℕ} {w : List ℕ} (hw : IsValidOstrowskiWord d w) :
    ostrowskiWordEval d w < GenContFract.cfDen (fun j ↦ d (j + 1)) w.length :=
  ostrowskiEval_lt_cfDen hw

/-- Fixed-length greedy MSB-first Ostrowski representation of `N < q_k` using `k` digits. -/
@[expose] def ostrowskiWordAux (d : ℕ → ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, N =>
    let q := GenContFract.cfDen (fun j ↦ d (j + 1)) k
    (N / q) :: ostrowskiWordAux d k (N % q)

@[simp, grind =] theorem length_ostrowskiWordAux (d : ℕ → ℕ) (k N : ℕ) :
    (ostrowskiWordAux d k N).length = k := by
  induction k generalizing N with | zero => rfl | succ k ih => simp [ostrowskiWordAux, ih]

private theorem ostrowskiWordAux_spec {d : ℕ → ℕ} (hd : ∀ i ≥ 1, 1 ≤ d i) (k : ℕ) :
    ∀ N < GenContFract.cfDen (fun j ↦ d (j + 1)) k,
      ostrowskiWordEval d (ostrowskiWordAux d k N) = N ∧
        IsValidOstrowskiWord d (ostrowskiWordAux d k N) := by
  induction k with
  | zero => intro N hN; simp only [GenContFract.cfDen_zero] at hN; simp [ostrowskiWordAux]; omega
  | succ k ih =>
    intro N hN
    set q := GenContFract.cfDen (fun j ↦ d (j + 1)) k with hq_def
    have hq_pos : 0 < q := GenContFract.one_le_cfDen (fun j ↦ hd (j + 1) (by omega)) k
    rcases ih (N % q) (Nat.mod_lt N hq_pos) with ⟨heval_rec, hvalid_rec⟩
    set w := ostrowskiWordAux d k (N % q) with hw_def
    have hw_len : w.length = k := length_ostrowskiWordAux d k (N % q)
    refine ⟨?_, ?_⟩
    · rw [ostrowskiWordAux, ostrowskiWordEval_cons, hw_len, ← hq_def, heval_rec]
      have := Nat.div_add_mod N q; have : N / q * q = q * (N / q) := mul_comm _ _; omega
    · rcases k with _ | m
      · rw [ostrowskiWordAux, ostrowskiWordAux]
        simp only [GenContFract.cfDen_zero, Nat.div_one] at hN ⊢
        exact ⟨fun _ ↦ by simpa [ostrowskiWordDigit] using hN,
          fun _ hi h1 ↦ by simp at hi; omega, fun _ hi h1 _ ↦ by simp at hi; omega⟩
      · rw [ostrowskiWordAux]; rw [GenContFract.cfDen_add_two, ← hq_def] at hN
        have hdiv_le : N / q ≤ d (m + 2) := by
          rw [Nat.div_le_iff_le_mul_add_pred hq_pos]
          have : GenContFract.cfDen (fun j ↦ d (j + 1)) m ≤ q := cfDen_le_succ hd m
          have : q * d (m + 2) = d (m + 1 + 1) * q := mul_comm _ _; omega
        have htop : ostrowskiWordDigit ((N / q) :: w) (m + 1) = N / q := by
          simpa [hw_len] using ostrowskiWordDigit_cons_length (N / q) w
        rw [isValidOstrowskiWord_iff, isValidOstrowski_iff] at hvalid_rec ⊢
        refine ⟨fun _ ↦ ?_, fun i hi h1 ↦ ?_, fun i hi h1 heq ↦ ?_⟩
        · rw [ostrowskiWordDigit_cons_of_lt (N / q) w (by omega)]; exact hvalid_rec.1 (by omega)
        · rw [List.length_cons, hw_len] at hi
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
          · rw [ostrowskiWordDigit_cons_of_lt (N / q) w (by omega)]
            exact hvalid_rec.2.1 i (by omega) h1
          · rw [← hq_def, ← hw_def, htop]; exact hdiv_le
        · rw [List.length_cons, hw_len] at hi
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
          · rw [ostrowskiWordDigit_cons_of_lt (N / q) w (by omega)] at heq
            rw [ostrowskiWordDigit_cons_of_lt (N / q) w (by omega)]
            exact hvalid_rec.2.2 i (by omega) h1 heq
          · rw [← hq_def, ← hw_def, htop] at heq
            have hdm := Nat.div_add_mod N q; have heqd : d (m + 1 + 1) = d (m + 2) := rfl
            have hmod_lt : N % q < GenContFract.cfDen (fun j ↦ d (j + 1)) m := by nlinarith
            rw [← hq_def, ← hw_def, ostrowskiWordDigit_cons_of_lt (N / q) w (by omega)]
            simp only [Nat.add_sub_cancel, w, ostrowskiWordAux]
            set qm := GenContFract.cfDen (fun j ↦ d (j + 1)) m
            rw [show ostrowskiWordDigit ((N % q / qm) :: ostrowskiWordAux d m (N % q % qm)) m =
                N % q / qm by simpa [length_ostrowskiWordAux] using
                  ostrowskiWordDigit_cons_length (N % q / qm) (ostrowskiWordAux d m (N % q % qm))]
            exact Nat.div_eq_of_lt hmod_lt

/-- Every valid MSB-first Ostrowski word `w` is uniquely determined by its length and value. -/
theorem eq_ostrowskiWordAux_of_isValidOstrowskiWord {d : ℕ → ℕ} (hd : ∀ i ≥ 1, 1 ≤ d i)
    {w : List ℕ} (hw : IsValidOstrowskiWord d w) :
    w = ostrowskiWordAux d w.length (ostrowskiWordEval d w) := by
  induction w with
  | nil => rfl
  | cons x t ih =>
    have ht := hw.of_cons; have hlt := ostrowskiWordEval_lt_cfDen ht
    have hq : 0 < GenContFract.cfDen (fun j ↦ d (j + 1)) t.length :=
      GenContFract.one_le_cfDen (fun j ↦ hd (j + 1) (by omega)) t.length
    rw [List.length_cons, ostrowskiWordAux, ostrowskiWordEval_cons,
      Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt hlt, zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt, ← ih ht]

/-- Existence and uniqueness of valid MSB-first length-`n` Ostrowski words for every `N < q_n`. -/
theorem existsUnique_ostrowskiWord {d : ℕ → ℕ} (hd : ∀ i ≥ 1, 1 ≤ d i) (n : ℕ) {N : ℕ}
    (hN : N < GenContFract.cfDen (fun j ↦ d (j + 1)) n) :
    ∃! w : List ℕ, w.length = n ∧ IsValidOstrowskiWord d w ∧ ostrowskiWordEval d w = N := by
  refine ⟨ostrowskiWordAux d n N, ?_, ?_⟩
  · rcases ostrowskiWordAux_spec hd n N hN with ⟨heval, hvalid⟩
    exact ⟨length_ostrowskiWordAux d n N, hvalid, heval⟩
  · rintro w ⟨hlen, hvalid, heval⟩
    have := eq_ostrowskiWordAux_of_isValidOstrowskiWord hd hvalid; rwa [hlen, heval] at this

private theorem ostrowskiWordDigit_ofFn_reverse {n : ℕ} (a : Fin n → ℕ) {i : ℕ} (hi : i < n) :
    ostrowskiWordDigit ((List.ofFn a).reverse) i = a ⟨i, hi⟩ := by
  simp [ostrowskiWordDigit, List.getD_eq_getElem?_getD, hi]

/-- Existence and uniqueness of valid length-`n` LSB-first Ostrowski digit tuples `a : Fin n → ℕ`
for every `N < q_n`. -/
theorem existsUnique_ostrowski {d : ℕ → ℕ} (hd : ∀ i ≥ 1, 1 ≤ d i) (n : ℕ) {N : ℕ}
    (hN : N < GenContFract.cfDen (fun j ↦ d (j + 1)) n) :
    ∃! a : Fin n → ℕ,
      IsValidOstrowski d (fun i ↦ if h : i < n then a ⟨i, h⟩ else 0) n ∧
        ostrowskiEval d (fun i ↦ if h : i < n then a ⟨i, h⟩ else 0) n = N := by
  rcases existsUnique_ostrowskiWord hd n hN with ⟨w, ⟨hlen, hvalid, heval⟩, huniq⟩
  refine ⟨fun i ↦ ostrowskiWordDigit w i.val, ?_, ?_⟩
  · have hcongr : ∀ i < n, (if h : i < n then ostrowskiWordDigit w i else 0) =
        ostrowskiWordDigit w i := fun i hi ↦ by simp [hi]
    exact ⟨(isValidOstrowski_congr hcongr).mpr (hlen ▸ hvalid),
      by rw [ostrowskiEval_congr hcongr, ← hlen]; exact heval⟩
  · rintro a ⟨ha_valid, ha_eval⟩
    let wa : List ℕ := (List.ofFn a).reverse
    have hwa_len : wa.length = n := by simp [wa]
    have hcongr : ∀ i < n, ostrowskiWordDigit wa i = (if h : i < n then a ⟨i, h⟩ else 0) :=
      fun i hi ↦ by simp [wa, hi, ostrowskiWordDigit_ofFn_reverse]
    have hwa_eq : wa = w := huniq wa ⟨hwa_len,
      by rw [isValidOstrowskiWord_iff, hwa_len]; exact (isValidOstrowski_congr hcongr).mpr ha_valid,
      by rw [ostrowskiWordEval_def, hwa_len, ostrowskiEval_congr hcongr]; exact ha_eval⟩
    funext i; rw [← hwa_eq]; exact (ostrowskiWordDigit_ofFn_reverse a i.isLt).symm

/-! ### Part 3: Concrete Partial-Quotient Sequences and Canonical `cfPartQuotNat` Proofs -/

/-- Initial partial quotients `[3, 7, 15, 1, ...]` of `π` from Section 4.2. -/
@[expose] def piPartialQuotients : ℕ → ℕ
  | 0 => 3 | 1 => 7 | 2 => 15 | _ => 1
/-- Partial quotients `[2, \overline{1, 2}]` of `α = √3 + 1` from Section 4.2. -/
@[expose] def sqrtThreeAddOnePartialQuotients : ℕ → ℕ
  | 0 => 2 | n + 1 => if n % 2 = 0 then 1 else 2
/-- Partial quotients `[0, \overline{2, 1}]` of `β = (√3 - 1)/2` from Section 4.2. -/
@[expose] def sqrtThreeSubOneDivTwoPartialQuotients : ℕ → ℕ
  | 0 => 0 | n + 1 => if n % 2 = 0 then 2 else 1
/-- Partial quotients `[0, \overline{3}]` of `(√13 - 3)/2` from Section 4.4.1. -/
@[expose] def bronzePartialQuotients : ℕ → ℕ
  | 0 => 0 | _ + 1 => 3
/-- Partial quotients `[0, \overline{3, 1, 1}]` of `(√17 - 3)/4` from Section 4.4.3. -/
@[expose] def cf0311PartialQuotients : ℕ → ℕ
  | 0 => 0 | n + 1 => if n % 3 = 0 then 3 else 1

/-- Convergent denominators `1, 7, 106, 113` for `π`. -/
theorem cfDen_pi_example :
    [0, 1, 2, 3].map (GenContFract.cfDen (fun j ↦ piPartialQuotients (j + 1))) =
      [1, 7, 106, 113] := by decide
/-- Convergent denominators `1, 1, 3, 4, 11, 15` for `√3 + 1 = [2, \overline{1, 2}]`. -/
theorem cfDen_sqrtThreeAddOne_example :
    [0, 1, 2, 3, 4, 5].map (GenContFract.cfDen (fun j ↦ sqrtThreeAddOnePartialQuotients (j + 1))) =
      [1, 1, 3, 4, 11, 15] := by decide
/-- Convergent denominators `1, 2, 3, 8, 11, 30` for `(√3 - 1)/2 = [0, \overline{2, 1}]`. -/
theorem cfDen_sqrtThreeSubOneDivTwo_example :
    [0, 1, 2, 3, 4, 5].map
      (GenContFract.cfDen (fun j ↦ sqrtThreeSubOneDivTwoPartialQuotients (j + 1))) =
      [1, 2, 3, 8, 11, 30] := by decide
/-- Convergent denominators `1, 3, 10, 33` for `(√13 - 3)/2 = [0, \overline{3}]`. -/
theorem cfDen_bronze_example :
    [0, 1, 2, 3].map (GenContFract.cfDen (fun j ↦ bronzePartialQuotients (j + 1))) =
      [1, 3, 10, 33] := by decide
/-- Convergent denominators `1, 3, 4, 7, 25, 32` for `(√17 - 3)/4 = [0, \overline{3, 1, 1}]`. -/
theorem cfDen_cf0311_example :
    [0, 1, 2, 3, 4, 5].map (GenContFract.cfDen (fun j ↦ cf0311PartialQuotients (j + 1))) =
      [1, 3, 4, 7, 25, 32] := by decide

private theorem sqrt_nat_bounds {a b c : ℕ} (h1 : a ^ 2 < c) (h2 : c < b ^ 2) :
    (a : ℝ) < Real.sqrt (c : ℝ) ∧ Real.sqrt (c : ℝ) < (b : ℝ) := by
  constructor
  · rw [← Real.sqrt_sq (Nat.cast_nonneg a)]
    exact Real.sqrt_lt_sqrt (by positivity) (by exact_mod_cast h1)
  · rw [← Real.sqrt_sq (Nat.cast_nonneg b)]
    exact Real.sqrt_lt_sqrt (by positivity) (by exact_mod_cast h2)

private theorem sqrt3_bnd : (1 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < 2 := by
  simpa using sqrt_nat_bounds (a := 1) (b := 2) (c := 3) (by decide) (by decide)
private theorem sqrt13_bnd : (3 : ℝ) < Real.sqrt 13 ∧ Real.sqrt 13 < 4 := by
  simpa using sqrt_nat_bounds (a := 3) (b := 4) (c := 13) (by decide) (by decide)
private theorem sqrt17_bnd : (4 : ℝ) < Real.sqrt 17 ∧ Real.sqrt 17 < 5 := by
  simpa using sqrt_nat_bounds (a := 4) (b := 5) (c := 17) (by decide) (by decide)
private theorem flEq {x : ℝ} (z : ℤ) (h1 : (z : ℝ) ≤ x) (h2 : x < (z : ℝ) + 1) : ⌊x⌋ = z :=
  Int.floor_eq_iff.mpr ⟨h1, h2⟩
private theorem cfSt {x y : ℝ} (z : ℤ) (h1 : (z : ℝ) ≤ x) (h2 : x < (z : ℝ) + 1)
    (hinv : (x - (z : ℝ)) * y = 1) : (Int.fract x)⁻¹ = y := by
  rw [Int.fract, flEq z h1 h2]; exact inv_eq_of_mul_eq_one_right hinv
private theorem irrational_sqrt_sub_div {p m k : ℕ} (hp : Nat.Prime p) (hk : k ≠ 0) :
    Irrational ((Real.sqrt (p : ℝ) - (m : ℝ)) / (k : ℝ)) := by
  simpa using ((hp.irrational_sqrt).sub_natCast m).div_natCast hk

/-- Irrationality of `β = (√3 - 1)/2`. -/
theorem irrational_sqrtThreeSubOneDivTwo : Irrational ((Real.sqrt 3 - 1) / 2) := by
  simpa using irrational_sqrt_sub_div (p := 3) (m := 1) (k := 2) (by decide) (by decide)
/-- Irrationality of `α = √3 + 1`. -/
theorem irrational_sqrtThreeAddOne : Irrational (Real.sqrt 3 + 1) := by
  simpa using (show Nat.Prime 3 by decide).irrational_sqrt.add_natCast 1
/-- Irrationality of the bronze-ratio fractional part `(√13 - 3)/2`. -/
theorem irrational_bronzeFrac : Irrational ((Real.sqrt 13 - 3) / 2) := by
  simpa using irrational_sqrt_sub_div (p := 13) (m := 3) (k := 2) (by decide) (by decide)
/-- Irrationality of `(√17 - 3)/4`. -/
theorem irrational_cf0311 : Irrational ((Real.sqrt 17 - 3) / 4) := by
  simpa using irrational_sqrt_sub_div (p := 17) (m := 3) (k := 4) (by decide) (by decide)

private theorem cfIter_sqrtThreeSubOneDivTwo_succ (k : ℕ) :
    Dynamics.cfIter ((Real.sqrt 3 - 1) / 2) (k + 1) =
      if k % 2 = 0 then Real.sqrt 3 + 1 else (Real.sqrt 3 + 1) / 2 := by
  have ⟨hlo, hhi⟩ := sqrt3_bnd
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  induction k with
  | zero =>
    rw [Dynamics.cfIter_succ, Dynamics.cfIter_zero]
    simpa using cfSt 0 (by norm_num; linarith) (by norm_num; linarith)
      (by push_cast; nlinarith : ((Real.sqrt 3 - 1) / 2 - (0 : ℤ)) * (Real.sqrt 3 + 1) = 1)
  | succ k ih =>
    rw [Dynamics.cfIter_succ, ih]
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
      exact cfSt 2 (by norm_num; linarith) (by norm_num; linarith) (by push_cast; nlinarith)
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
        ite_eq_left_iff.mpr fun h ↦ absurd (by omega : (k + 1) % 2 = 0) h]
      exact cfSt 1 (by norm_num; linarith) (by norm_num; linarith) (by push_cast; nlinarith)

/-- Exact continued-fraction partial quotients of `(√3 - 1)/2 = [0, \overline{2, 1}]`. -/
theorem cfPartQuotNat_sqrtThreeSubOneDivTwo (k : ℕ) :
    Dynamics.cfPartQuotNat ((Real.sqrt 3 - 1) / 2) k = sqrtThreeSubOneDivTwoPartialQuotients k := by
  have ⟨hlo, hhi⟩ := sqrt3_bnd; rw [Dynamics.cfPartQuotNat_def, Dynamics.cfPartQuot_def]
  rcases k with _ | n
  · rw [Dynamics.cfIter_zero, flEq 0 (by norm_num; linarith) (by norm_num; linarith)]; rfl
  · rw [cfIter_sqrtThreeSubOneDivTwo_succ n, sqrtThreeSubOneDivTwoPartialQuotients]; split_ifs
    · rw [flEq 2 (by norm_num; linarith) (by norm_num; linarith)]; rfl
    · rw [flEq 1 (by norm_num; linarith) (by norm_num; linarith)]; rfl

/-- Canonical convergent denominator identification for `(√3 - 1)/2`. -/
theorem convDen_sqrtThreeSubOneDivTwo (k : ℕ) :
    Dynamics.convDen ((Real.sqrt 3 - 1) / 2) k =
      GenContFract.cfDen (fun j ↦ sqrtThreeSubOneDivTwoPartialQuotients (j + 1)) k := by
  rw [Dynamics.convDen_def]
  exact GenContFract.cfDen_congr fun j _ ↦ cfPartQuotNat_sqrtThreeSubOneDivTwo (j + 1)

private theorem cfIter_sqrtThreeAddOne (k : ℕ) :
    Dynamics.cfIter (Real.sqrt 3 + 1) k = Dynamics.cfIter ((Real.sqrt 3 - 1) / 2) (k + 1) := by
  induction k with
  | zero => rw [Dynamics.cfIter_zero, cfIter_sqrtThreeSubOneDivTwo_succ 0]; simp
  | succ k ih => rw [Dynamics.cfIter_succ, ih, ← Dynamics.cfIter_succ]

/-- Exact continued-fraction partial quotients of `√3 + 1 = [2, \overline{1, 2}]`. -/
theorem cfPartQuotNat_sqrtThreeAddOne (k : ℕ) :
    Dynamics.cfPartQuotNat (Real.sqrt 3 + 1) k = sqrtThreeAddOnePartialQuotients k := by
  have h : Dynamics.cfPartQuotNat (Real.sqrt 3 + 1) k =
      Dynamics.cfPartQuotNat ((Real.sqrt 3 - 1) / 2) (k + 1) := by
    simp only [Dynamics.cfPartQuotNat_def, Dynamics.cfPartQuot_def, cfIter_sqrtThreeAddOne]
  rw [h, cfPartQuotNat_sqrtThreeSubOneDivTwo (k + 1)]
  rcases k with _ | n
  · rfl
  · simp only [sqrtThreeSubOneDivTwoPartialQuotients, sqrtThreeAddOnePartialQuotients]
    split_ifs <;> omega

private theorem cfIter_bronzeFrac_succ (k : ℕ) :
    Dynamics.cfIter ((Real.sqrt 13 - 3) / 2) (k + 1) = (Real.sqrt 13 + 3) / 2 := by
  have ⟨hlo, hhi⟩ := sqrt13_bnd
  have hsq : Real.sqrt 13 * Real.sqrt 13 = 13 := Real.mul_self_sqrt (by norm_num)
  induction k with
  | zero =>
    rw [Dynamics.cfIter_succ, Dynamics.cfIter_zero]
    exact cfSt 0 (by norm_num; linarith) (by norm_num; linarith) (by push_cast; nlinarith)
  | succ k ih =>
    rw [Dynamics.cfIter_succ, ih]
    exact cfSt 3 (by norm_num; linarith) (by norm_num; linarith) (by push_cast; nlinarith)

/-- Exact continued-fraction partial quotients of `(√13 - 3)/2 = [0, \overline{3}]`. -/
theorem cfPartQuotNat_bronzeFrac (k : ℕ) :
    Dynamics.cfPartQuotNat ((Real.sqrt 13 - 3) / 2) k = bronzePartialQuotients k := by
  have ⟨hlo, hhi⟩ := sqrt13_bnd; rw [Dynamics.cfPartQuotNat_def, Dynamics.cfPartQuot_def]
  rcases k with _ | n
  · rw [Dynamics.cfIter_zero, flEq 0 (by norm_num; linarith) (by norm_num; linarith)]; rfl
  · rw [cfIter_bronzeFrac_succ n, bronzePartialQuotients,
      flEq 3 (by norm_num; linarith) (by norm_num; linarith)]; rfl

private theorem cfIter_cf0311_succ (k : ℕ) :
    Dynamics.cfIter ((Real.sqrt 17 - 3) / 4) (k + 1) =
      if k % 3 = 0 then (Real.sqrt 17 + 3) / 2
      else if k % 3 = 1 then (Real.sqrt 17 + 3) / 4
      else (Real.sqrt 17 + 1) / 4 := by
  have ⟨hlo, hhi⟩ := sqrt17_bnd
  have hsq : Real.sqrt 17 * Real.sqrt 17 = 17 := Real.mul_self_sqrt (by norm_num)
  induction k with
  | zero =>
    rw [Dynamics.cfIter_succ, Dynamics.cfIter_zero]
    simpa using cfSt 0 (by norm_num; linarith) (by norm_num; linarith)
      (by push_cast; nlinarith : ((Real.sqrt 17 - 3) / 4 - (0 : ℤ)) * ((Real.sqrt 17 + 3) / 2) = 1)
  | succ k ih =>
    rw [Dynamics.cfIter_succ, ih]
    rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with h0 | h1 | h2
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd h0 h, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
        ite_eq_left_iff.mpr fun h ↦ absurd (by omega : (k + 1) % 3 = 1) h]
      exact cfSt 3 (by norm_num; linarith) (by norm_num; linarith) (by push_cast; nlinarith)
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
        ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
        ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
      exact cfSt 1 (by norm_num; linarith) (by norm_num; linarith) (by push_cast; nlinarith)
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
        ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
        ite_eq_left_iff.mpr fun h ↦ absurd (by omega : (k + 1) % 3 = 0) h]
      exact cfSt 1 (by norm_num; linarith) (by norm_num; linarith) (by push_cast; nlinarith)

/-- Exact continued-fraction partial quotients of `(√17 - 3)/4 = [0, \overline{3, 1, 1}]`. -/
theorem cfPartQuotNat_cf0311 (k : ℕ) :
    Dynamics.cfPartQuotNat ((Real.sqrt 17 - 3) / 4) k = cf0311PartialQuotients k := by
  have ⟨hlo, hhi⟩ := sqrt17_bnd; rw [Dynamics.cfPartQuotNat_def, Dynamics.cfPartQuot_def]
  rcases k with _ | n
  · rw [Dynamics.cfIter_zero, flEq 0 (by norm_num; linarith) (by norm_num; linarith)]; rfl
  · rw [cfIter_cf0311_succ n, cf0311PartialQuotients]; split_ifs
    · rw [flEq 3 (by norm_num; linarith) (by norm_num; linarith)]; rfl
    · rw [flEq 1 (by norm_num; linarith) (by norm_num; linarith)]; rfl
    · rw [flEq 1 (by norm_num; linarith) (by norm_num; linarith)]; rfl

/-! ### Part 4: Erratum #1 (Section 4.2, Dropped Trailing Zero and Reversed Rule 3) -/

private theorem sqrtThreeAddOne_pos : ∀ i ≥ 1, 1 ≤ sqrtThreeAddOnePartialQuotients i := by
  intro i hi; rcases i with _ | k; · omega
  · simp only [sqrtThreeAddOnePartialQuotients]; split_ifs <;> omega

/-- Corrected Section 4.2 example for `α = √3 + 1 = [2, \overline{1, 2}]`:
`37 = 2 q_5 + q_3 + q_2 = [201100]_α` is canonical and valid. -/
theorem ostrowski_sqrtThreeAddOne_37_example :
    IsCanonicalOstrowskiWord sqrtThreeAddOnePartialQuotients [2, 0, 1, 1, 0, 0] ∧
      ostrowskiWordEval sqrtThreeAddOnePartialQuotients [2, 0, 1, 1, 0, 0] = 37 ∧
      2 * GenContFract.cfDen (fun j ↦ sqrtThreeAddOnePartialQuotients (j + 1)) 5 +
        GenContFract.cfDen (fun j ↦ sqrtThreeAddOnePartialQuotients (j + 1)) 3 +
        GenContFract.cfDen (fun j ↦ sqrtThreeAddOnePartialQuotients (j + 1)) 2 = 37 := by
  refine ⟨⟨?_, by decide⟩, by decide, by decide⟩
  have hspec := (ostrowskiWordAux_spec sqrtThreeAddOne_pos 6 37 (by decide)).2
  have heq : ostrowskiWordAux sqrtThreeAddOnePartialQuotients 6 37 = [2, 0, 1, 1, 0, 0] := by decide
  rwa [heq] at hspec

/-- Erratum #1a (Section 4.2, dropped trailing zero): for `α = √3 + 1`, `[20110]_α = 26 ≠ 37`,
whereas `[201100]_α = 37`. -/
theorem errata_line443_dropped_zero :
    ostrowskiWordEval sqrtThreeAddOnePartialQuotients [2, 0, 1, 1, 0] = 26 ∧
      ostrowskiWordEval sqrtThreeAddOnePartialQuotients [2, 0, 1, 1, 0] ≠ 37 ∧
      ostrowskiWordEval sqrtThreeAddOnePartialQuotients [2, 0, 1, 1, 0, 0] = 37 := by decide

/-- Erratum #1b (Section 4.2, reversed Rule 3 prose): for `α = √3 + 1`, the valid canonical
representation `[1, 1, 0, 0]` of `7 = q_3 + q_2` satisfies Rules 1–3 (`IsValidOstrowski`),
yet has `a_2 = d_3 = 1` and `a_3 = 1 ≠ 0`, refuting `"if a_2 = d_3 = 1, then a_3 = 0"`. -/
theorem errata_line443_reversed_rule3 :
    let w := [1, 1, 0, 0]
    let d := sqrtThreeAddOnePartialQuotients
    IsCanonicalOstrowskiWord d w ∧ IsValidOstrowski d (ostrowskiWordDigit w) 4 ∧
      ostrowskiWordEval d w = 7 ∧ ostrowskiWordDigit w 2 = d 3 ∧ d 3 = 1 ∧
      ostrowskiWordDigit w 3 = 1 ∧ ostrowskiWordDigit w 3 ≠ 0 ∧
      ¬ (∀ a : ℕ → ℕ, IsValidOstrowski d a 4 → a 2 = d 3 → a 3 = 0) := by
  have hvalid : IsValidOstrowskiWord sqrtThreeAddOnePartialQuotients [1, 1, 0, 0] := by
    have hspec := (ostrowskiWordAux_spec sqrtThreeAddOne_pos 4 7 (by decide)).2
    have heq : ostrowskiWordAux sqrtThreeAddOnePartialQuotients 4 7 = [1, 1, 0, 0] := by decide
    rwa [heq] at hspec
  refine ⟨⟨hvalid, by decide⟩, hvalid, by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro hrev
  have h0 : ostrowskiWordDigit [1, 1, 0, 0] 3 = 0 := hrev _ hvalid (by decide)
  have h1 : ostrowskiWordDigit [1, 1, 0, 0] 3 = 1 := by decide
  omega

/-! ### Part 5: Period-Shift Identity, Numerator Floor Theorem, and Equation (1) -/

/-- Period-shift identity for purely `m`-periodic partial quotients (`m ≥ 1`):
`q_{k+m} = q_m q_k + q_{m-1} p_k`. -/
theorem cfDen_add_period {d : ℕ → ℕ} {m : ℕ} (hm : 1 ≤ m)
    (hper : ∀ k ≥ 1, d (k + m) = d k) (k : ℕ) :
    GenContFract.cfDen (fun j ↦ d (j + 1)) (k + m) =
      GenContFract.cfDen (fun j ↦ d (j + 1)) m * GenContFract.cfDen (fun j ↦ d (j + 1)) k +
        GenContFract.cfDen (fun j ↦ d (j + 1)) (m - 1) *
          GenContFract.cfNum (fun j ↦ d (j + 1)) k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rcases k with _ | _ | n
    · simp
    · rcases m with _ | l
      · omega
      · have h1m : 1 + (l + 1) = l + 2 := by omega
        have hd1 : d (l + 2) = d 1 := by have := hper 1 (by omega); rwa [h1m] at this
        rw [h1m, GenContFract.cfDen_add_two, show l + 1 + 1 = l + 2 by omega, hd1,
          GenContFract.cfDen_one, GenContFract.cfNum_one, Nat.add_sub_cancel]; ring
    · have ih0 := ih n (by omega); have ih1 := ih (n + 1) (by omega)
      have hnm : n + 2 + m = (n + m) + 2 := by omega
      have hper_n : d ((n + m) + 2) = d (n + 2) := by rw [← hnm]; exact hper (n + 2) (by omega)
      rw [hnm, GenContFract.cfDen_add_two, show n + m + 1 + 1 = n + m + 2 by omega, hper_n,
        show n + m + 1 = n + 1 + m by omega, ih1, ih0, GenContFract.cfDen_add_two,
        GenContFract.cfNum_add_two]; ring

/-- Shift an LSB-first digit sequence `a : ℕ → ℕ` up by `m` low-order zero positions. -/
@[expose] def ostrowskiShift (m : ℕ) (a : ℕ → ℕ) (i : ℕ) : ℕ := if i < m then 0 else a (i - m)
@[simp, grind =] theorem ostrowskiShift_of_lt {m : ℕ} {a : ℕ → ℕ} {i : ℕ} (hi : i < m) :
    ostrowskiShift m a i = 0 := ite_eq_left_iff.mpr fun h ↦ absurd hi h
@[simp, grind =] theorem ostrowskiShift_add (m : ℕ) (a : ℕ → ℕ) (k : ℕ) :
    ostrowskiShift m a (k + m) = a k := by simp [ostrowskiShift]

/-- Shifting an LSB-first Ostrowski representation by `m` low-order zeros under a purely
`m`-periodic continued fraction yields `q_m * ostrowskiEval + q_{m-1} * ostrowskiNumEval`. -/
theorem ostrowskiEval_shift {d a : ℕ → ℕ} {m : ℕ} (hm : 1 ≤ m)
    (hper : ∀ k ≥ 1, d (k + m) = d k) (n : ℕ) :
    ostrowskiEval d (ostrowskiShift m a) (n + m) =
      GenContFract.cfDen (fun j ↦ d (j + 1)) m * ostrowskiEval d a n +
        GenContFract.cfDen (fun j ↦ d (j + 1)) (m - 1) * ostrowskiNumEval d a n := by
  induction n with
  | zero =>
    rw [ostrowskiEval_zero, ostrowskiNumEval_zero, mul_zero, mul_zero, add_zero, ostrowskiEval]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [ostrowskiShift_of_lt (by omega : i.val < m), zero_mul]
  | succ k ih =>
    rw [show k + 1 + m = (k + m) + 1 by omega, ostrowskiEval_succ, ih, ostrowskiShift_add,
      cfDen_add_period hm hper k, ostrowskiEval_succ, ostrowskiNumEval_succ]; ring

/-- Continued-fraction convergent alternation condition for `β ∈ (0, 1)` with partial quotients
`d`: for every `k : ℕ`, the signed residual `(-1)^k (q_k β - p_k)` is strictly positive. -/
def IsOstrowskiConvergentFor (d : ℕ → ℕ) (β : ℝ) : Prop :=
  ∀ k : ℕ, 0 < (-1 : ℝ) ^ k *
    (((GenContFract.cfDen (fun j ↦ d (j + 1)) k : ℕ) : ℝ) * β -
      ((GenContFract.cfNum (fun j ↦ d (j + 1)) k : ℕ) : ℝ))

/-- Every irrational `β ∈ (0, 1)` satisfies `IsOstrowskiConvergentFor (Dynamics.cfPartQuotNat β) β`,
proved directly from `Dynamics.cfIter` and `Dynamics.one_lt_cfIter_succ`. -/
theorem isOstrowskiConvergentFor_cfPartQuotNat {β : ℝ} (hβ : Irrational β)
    (hβ0 : 0 < β) (hβ1 : β < 1) : IsOstrowskiConvergentFor (Dynamics.cfPartQuotNat β) β := by
  let d := Dynamics.cfPartQuotNat β
  let x (k : ℕ) : ℝ := (-1 : ℝ) ^ k *
    (((GenContFract.cfDen (fun j ↦ d (j + 1)) k : ℕ) : ℝ) * β -
      ((GenContFract.cfNum (fun j ↦ d (j + 1)) k : ℕ) : ℝ))
  have hd_cast : ∀ j : ℕ, (d (j + 1) : ℝ) = (⌊Dynamics.cfIter β (j + 1)⌋ : ℝ) := fun j ↦ by
    have h1 : (1 : ℤ) ≤ Dynamics.cfPartQuot β (j + 1) := Dynamics.one_le_cfPartQuot_succ hβ j
    have hnat : (d (j + 1) : ℤ) = Dynamics.cfPartQuot β (j + 1) := by
      simp only [d, Dynamics.cfPartQuotNat_def]
      exact Int.toNat_of_nonneg (by omega)
    rw [← Dynamics.cfPartQuot_def, ← hnat]; norm_cast
  have hrec : ∀ k : ℕ, 0 < x k ∧ x k = Dynamics.cfIter β (k + 2) * x (k + 1) := by
    intro k
    induction k with
    | zero =>
      have hx0 : x 0 = β := by simp [x]
      have hx1 : x 1 = 1 - (d 1 : ℝ) * β := by simp [x]
      have hf0 : Int.fract β = β := Int.fract_eq_self.mpr ⟨hβ0.le, hβ1⟩
      have hit1 : Dynamics.cfIter β 1 = β⁻¹ := by
        rw [Dynamics.cfIter_succ, Dynamics.cfIter_zero, hf0]
      have hit2_gt : 1 < Dynamics.cfIter β 2 := Dynamics.one_lt_cfIter_succ hβ 1
      have hfr1_ne : Int.fract (Dynamics.cfIter β 1) ≠ 0 := by
        intro hz
        have : Dynamics.cfIter β 2 = 0 := by rw [Dynamics.cfIter_succ, hz, inv_zero]
        linarith
      have hx1_eq : x 1 = β * Int.fract (Dynamics.cfIter β 1) := by
        rw [hx1, Int.fract, ← hd_cast 0, hit1, mul_sub, mul_inv_cancel₀ hβ0.ne']; ring
      refine ⟨by rw [hx0]; exact hβ0, ?_⟩
      rw [hx0, hx1_eq, Dynamics.cfIter_succ]
      have : (Int.fract (Dynamics.cfIter β 1))⁻¹ * (β * Int.fract (Dynamics.cfIter β 1)) = β := by
        rw [mul_comm β, ← mul_assoc, inv_mul_cancel₀ hfr1_ne, one_mul]
      exact this.symm
    | succ k ih =>
      rcases ih with ⟨hpos, heq⟩
      have hit_gt : 1 < Dynamics.cfIter β (k + 2) := Dynamics.one_lt_cfIter_succ hβ (k + 1)
      have hpos1 : 0 < x (k + 1) := by nlinarith
      have hx2 : x (k + 2) = x k - (d (k + 2) : ℝ) * x (k + 1) := by
        simp only [x, GenContFract.cfDen_add_two, GenContFract.cfNum_add_two]
        push_cast
        have hp2 : (-1 : ℝ) ^ (k + 2) = (-1 : ℝ) ^ k := by rw [pow_add]; ring
        have hp1 : (-1 : ℝ) ^ (k + 1) = -((-1 : ℝ) ^ k) := by rw [pow_succ]; ring
        rw [hp2, hp1]; ring
      have hfr_ne : Int.fract (Dynamics.cfIter β (k + 2)) ≠ 0 := by
        intro hz
        have hgt : 1 < Dynamics.cfIter β (k + 3) := Dynamics.one_lt_cfIter_succ hβ (k + 2)
        have : Dynamics.cfIter β (k + 3) = 0 := by rw [Dynamics.cfIter_succ, hz, inv_zero]
        linarith
      have hx2_eq : x (k + 2) = Int.fract (Dynamics.cfIter β (k + 2)) * x (k + 1) := by
        rw [hx2, heq, hd_cast (k + 1), Int.fract]; ring
      refine ⟨hpos1, ?_⟩
      rw [hx2_eq, Dynamics.cfIter_succ, ← mul_assoc, inv_mul_cancel₀ hfr_ne, one_mul]
  exact fun k ↦ (hrec k).1

private def cfTheta (d : ℕ → ℕ) (β : ℝ) (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k * (((GenContFract.cfDen (fun j ↦ d (j + 1)) k : ℕ) : ℝ) * β -
    ((GenContFract.cfNum (fun j ↦ d (j + 1)) k : ℕ) : ℝ))
private def ostrowskiErr (d a : ℕ → ℕ) (β : ℝ) (k : ℕ) : ℝ :=
  (ostrowskiEval d a k : ℝ) * β - (ostrowskiNumEval d a k : ℝ)
private theorem cfTheta_zero (d : ℕ → ℕ) (β : ℝ) : cfTheta d β 0 = β := by simp [cfTheta]
private theorem cfTheta_one (d : ℕ → ℕ) (β : ℝ) :
    (d 1 : ℝ) * cfTheta d β 0 + cfTheta d β 1 = 1 := by
  simp only [cfTheta, pow_zero, pow_one, GenContFract.cfDen_zero, GenContFract.cfNum_zero,
    GenContFract.cfDen_one, GenContFract.cfNum_one, Nat.cast_one, Nat.cast_zero]; ring
private theorem cfTheta_rec (d : ℕ → ℕ) (β : ℝ) (k : ℕ) :
    cfTheta d β k = (d (k + 2) : ℝ) * cfTheta d β (k + 1) + cfTheta d β (k + 2) := by
  simp only [cfTheta, pow_succ, GenContFract.cfDen_add_two, GenContFract.cfNum_add_two,
    Nat.cast_add, Nat.cast_mul]; ring
private theorem ostrowskiErr_succ (d a : ℕ → ℕ) (β : ℝ) (n : ℕ) :
    ostrowskiErr d a β (n + 1) =
      ostrowskiErr d a β n + (-1 : ℝ) ^ n * (a n : ℝ) * cfTheta d β n := by
  have h1 : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  simp only [ostrowskiErr, cfTheta, ostrowskiEval_succ, ostrowskiNumEval_succ, Nat.cast_add,
    Nat.cast_mul]
  rw [mul_assoc, mul_left_comm (a n : ℝ), ← mul_assoc ((-1 : ℝ) ^ n), h1, one_mul]; ring

private theorem ostrowskiError_bounds {d a : ℕ → ℕ} {β : ℝ} (hβ : IsOstrowskiConvergentFor d β) :
    ∀ {k : ℕ}, IsValidOstrowski d a k → 1 ≤ k →
      (k % 2 = 1 → -cfTheta d β 0 + cfTheta d β (k - 1) ≤ ostrowskiErr d a β k ∧
        ostrowskiErr d a β k ≤ 1 - cfTheta d β 0 - cfTheta d β k) ∧
      (k % 2 = 0 → -cfTheta d β 0 + cfTheta d β k ≤ ostrowskiErr d a β k ∧
        ostrowskiErr d a β k ≤ 1 - cfTheta d β 0 - cfTheta d β (k - 1)) := by
  intro k; induction k with
  | zero => intro _ hk; omega
  | succ m ih =>
    intro hvalid _; have hstep := ostrowskiErr_succ d a β m
    rcases m with _ | m
    · have ha0_lt := hvalid.1 Nat.zero_lt_one
      have ha0_le : (a 0 : ℝ) + 1 ≤ (d 1 : ℝ) := by exact_mod_cast (by omega : a 0 + 1 ≤ d 1)
      have ha0_nn : (0 : ℝ) ≤ (a 0 : ℝ) := Nat.cast_nonneg _
      have hθ0 : 0 < cfTheta d β 0 := hβ 0; have hθ1_eq := cfTheta_one d β
      have hval : ostrowskiErr d a β 1 = (a 0 : ℝ) * cfTheta d β 0 := by
        simpa [ostrowskiErr] using hstep
      refine ⟨fun _ ↦ ?_, fun h ↦ by omega⟩; rw [hval, Nat.sub_self]; constructor <;> nlinarith
    · rcases ih (hvalid.of_le (Nat.le_succ _)) (Nat.succ_pos m) with ⟨ih_odd, ih_even⟩
      have ha_le : (a (m + 1) : ℝ) ≤ (d (m + 2) : ℝ) := by
        exact_mod_cast hvalid.2.1 (m + 1) (by omega) (by omega)
      have ha_nn : (0 : ℝ) ≤ (a (m + 1) : ℝ) := Nat.cast_nonneg _
      have hθ_pos : 0 < cfTheta d β (m + 1) := hβ (m + 1); have hrec := cfTheta_rec d β m
      rw [hstep, Nat.add_sub_cancel]
      rcases Nat.mod_two_eq_zero_or_one (m + 1) with hmod | hmod
      · have hbnd := ih_even hmod; rw [Nat.add_sub_cancel] at hbnd
        rw [Even.neg_one_pow (Nat.even_iff.mpr hmod)]
        exact ⟨fun _ ↦ ⟨by nlinarith, by nlinarith⟩, fun h ↦ by omega⟩
      · have hbnd := ih_odd hmod; rw [Nat.add_sub_cancel] at hbnd
        rw [Odd.neg_one_pow (Nat.odd_iff.mpr hmod)]
        exact ⟨fun h ↦ by omega, fun _ ↦ ⟨by nlinarith, by nlinarith⟩⟩

/-- Ostrowski numerator floor theorem: for any valid Ostrowski representation `a` of `n - 1`
(`1 ≤ n`) under `d` with `d 1 ≥ 1` and `IsOstrowskiConvergentFor d β`,
`ostrowskiNumEval d a k = ⌊n * β⌋₊`. -/
theorem ostrowskiNumEval_eq_natFloor {d a : ℕ → ℕ} {β : ℝ} (hd1 : 1 ≤ d 1)
    (hβ : IsOstrowskiConvergentFor d β) {k : ℕ} (ha : IsValidOstrowski d a k)
    {n : ℕ} (hn : 1 ≤ n) (heval : ostrowskiEval d a k = n - 1) :
    ostrowskiNumEval d a k = ⌊(n : ℝ) * β⌋₊ := by
  have hθ0_pos : 0 < cfTheta d β 0 := hβ 0; have hθ1_pos : 0 < cfTheta d β 1 := hβ 1
  have hθ1_eq := cfTheta_one d β; have hd1_real : (1 : ℝ) ≤ (d 1 : ℝ) := by exact_mod_cast hd1
  have hβ_pos : 0 < β := by rwa [cfTheta_zero] at hθ0_pos
  have hβ_lt_one : β < 1 := by rw [cfTheta_zero] at hθ1_eq hθ0_pos; nlinarith
  have herr : -β < ostrowskiErr d a β k ∧ ostrowskiErr d a β k < 1 - β := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp only [ostrowskiErr, ostrowskiEval_zero, ostrowskiNumEval_zero, Nat.cast_zero, zero_mul,
        sub_zero]; exact ⟨by linarith, by linarith⟩
    · rcases ostrowskiError_bounds hβ ha hpos with ⟨hodd, heven⟩
      have hθ_k : 0 < cfTheta d β k := hβ k; have hθ_sub : 0 < cfTheta d β (k - 1) := hβ (k - 1)
      rw [cfTheta_zero] at hodd heven
      rcases Nat.mod_two_eq_zero_or_one k with hm | hm
      · have := heven hm; exact ⟨by linarith, by linarith⟩
      · have := hodd hm; exact ⟨by linarith, by linarith⟩
  simp only [ostrowskiErr, show (ostrowskiEval d a k : ℝ) = (n : ℝ) - 1 by
    rw [heval, Nat.cast_sub hn, Nat.cast_one]] at herr
  symm; rw [Nat.floor_eq_iff (by positivity)]; constructor <;> linarith

/-- Direct canonical-carrier Ostrowski numerator floor theorem for any irrational `β ∈ (0, 1)`. -/
theorem ostrowskiNumEval_cfPartQuotNat_eq_natFloor {β : ℝ} (hβ : Irrational β)
    (hβ0 : 0 < β) (hβ1 : β < 1) {a : ℕ → ℕ} {k : ℕ}
    (ha : IsValidOstrowski (Dynamics.cfPartQuotNat β) a k) {n : ℕ} (hn : 1 ≤ n)
    (heval : ostrowskiEval (Dynamics.cfPartQuotNat β) a k = n - 1) :
    ostrowskiNumEval (Dynamics.cfPartQuotNat β) a k = ⌊(n : ℝ) * β⌋₊ :=
  ostrowskiNumEval_eq_natFloor (Dynamics.one_le_cfPartQuotNat_succ hβ 0)
    (isOstrowskiConvergentFor_cfPartQuotNat hβ hβ0 hβ1) ha hn heval

/-- Equation (1): for a purely `m`-periodic continued fraction `d` with
`d 1 ≥ 1` and `IsOstrowskiConvergentFor d β`, shifting a valid Ostrowski representation `a` of
`n - 1` (`1 ≤ n`) by `m` low-order zeros yields `q_m (n - 1) + q_{m-1} ⌊n β⌋₊`. -/
theorem ostrowski_beatty_shift {d a : ℕ → ℕ} {m : ℕ} (hm : 1 ≤ m) (hd1 : 1 ≤ d 1)
    (hper : ∀ k ≥ 1, d (k + m) = d k) {β : ℝ} (hβ : IsOstrowskiConvergentFor d β)
    {k : ℕ} (ha_valid : IsValidOstrowski d a k) {n : ℕ} (hn : 1 ≤ n)
    (ha : ostrowskiEval d a k = n - 1) :
    ostrowskiEval d (ostrowskiShift m a) (k + m) =
      GenContFract.cfDen (fun j ↦ d (j + 1)) m * (n - 1) +
        GenContFract.cfDen (fun j ↦ d (j + 1)) (m - 1) * ⌊(n : ℝ) * β⌋₊ := by
  rw [ostrowskiEval_shift hm hper k, ha, ostrowskiNumEval_eq_natFloor hd1 hβ ha_valid hn ha]

private theorem ostrowskiWordDigit_append_replicate_zero (w : List ℕ) (m i : ℕ) :
    ostrowskiWordDigit (w ++ List.replicate m 0) i = ostrowskiShift m (ostrowskiWordDigit w) i := by
  simp only [ostrowskiWordDigit, ostrowskiShift, List.reverse_append, List.reverse_replicate,
    List.getD_eq_getElem?_getD]
  by_cases hi : i < m
  · simp [hi, List.getElem?_append_left (show i < (List.replicate m 0).length by simpa using hi)]
  · have hge : (List.replicate m 0).length ≤ i := by simpa using Nat.le_of_not_lt hi
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi, List.getElem?_append_right hge,
      List.length_replicate]

/-- MSB-first word form of Equation (1):
`[(n-1)_β 0^m]_β = q_m (n - 1) + q_{m-1} ⌊n β⌋₊`. -/
theorem ostrowskiWordEval_beatty_shift {d : ℕ → ℕ} {m : ℕ} (hm : 1 ≤ m) (hd1 : 1 ≤ d 1)
    (hper : ∀ k ≥ 1, d (k + m) = d k) {β : ℝ} (hβ : IsOstrowskiConvergentFor d β)
    {w : List ℕ} (hw_valid : IsValidOstrowskiWord d w) {n : ℕ} (hn : 1 ≤ n)
    (hw : ostrowskiWordEval d w = n - 1) :
    ostrowskiWordEval d (w ++ List.replicate m 0) =
      GenContFract.cfDen (fun j ↦ d (j + 1)) m * (n - 1) +
        GenContFract.cfDen (fun j ↦ d (j + 1)) (m - 1) * ⌊(n : ℝ) * β⌋₊ := by
  rw [ostrowskiWordEval_def, List.length_append, List.length_replicate,
    ostrowskiEval_congr fun i _ ↦ ostrowskiWordDigit_append_replicate_zero w m i]
  exact ostrowski_beatty_shift hm hd1 hper hβ hw_valid hn hw

/-- Direct Equation (1) corollary for an actual irrational `β ∈ (0, 1)` with purely `m`-periodic
`Dynamics.cfPartQuotNat β`, stated in terms of `Dynamics.convDen β`. -/
theorem ostrowski_beatty_shift_of_periodic_real {β : ℝ} (hβ : Irrational β)
    (hβ0 : 0 < β) (hβ1 : β < 1) {m : ℕ} (hm : 1 ≤ m)
    (hper : ∀ k ≥ 1, Dynamics.cfPartQuotNat β (k + m) = Dynamics.cfPartQuotNat β k)
    {w : List ℕ} (hw_valid : IsValidOstrowskiWord (Dynamics.cfPartQuotNat β) w)
    {n : ℕ} (hn : 1 ≤ n) (hw : ostrowskiWordEval (Dynamics.cfPartQuotNat β) w = n - 1) :
    ostrowskiWordEval (Dynamics.cfPartQuotNat β) (w ++ List.replicate m 0) =
      Dynamics.convDen β m * (n - 1) + Dynamics.convDen β (m - 1) * ⌊(n : ℝ) * β⌋₊ := by
  simpa only [Dynamics.convDen_def] using
    ostrowskiWordEval_beatty_shift hm (Dynamics.one_le_cfPartQuotNat_succ hβ 0) hper
      (isOstrowskiConvergentFor_cfPartQuotNat hβ hβ0 hβ1) hw_valid hn hw

/-! ### Part 6: Concrete Convergent Alternation, Erratum #2, and Line 511 Example -/

private theorem isOstrowskiConvergentFor_of_cfPartQuotNat {d : ℕ → ℕ} {β : ℝ} (hβ : Irrational β)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hd : ∀ k, Dynamics.cfPartQuotNat β k = d k) :
    IsOstrowskiConvergentFor d β := by
  have h := isOstrowskiConvergentFor_cfPartQuotNat hβ hβ0 hβ1
  have hfun : (fun j ↦ Dynamics.cfPartQuotNat β (j + 1)) = (fun j ↦ d (j + 1)) :=
    funext fun j ↦ hd (j + 1)
  intro k; simpa only [IsOstrowskiConvergentFor, hfun] using h k

/-- `(√3 - 1)/2 = [0, \overline{2, 1}]` satisfies `IsOstrowskiConvergentFor`. -/
theorem isOstrowskiConvergentFor_sqrtThreeSubOneDivTwo :
    IsOstrowskiConvergentFor sqrtThreeSubOneDivTwoPartialQuotients ((Real.sqrt 3 - 1) / 2) := by
  have ⟨hlo, hhi⟩ := sqrt3_bnd
  exact isOstrowskiConvergentFor_of_cfPartQuotNat irrational_sqrtThreeSubOneDivTwo
    (by linarith) (by linarith) cfPartQuotNat_sqrtThreeSubOneDivTwo
/-- `(√13 - 3)/2 = [0, \overline{3}]` satisfies `IsOstrowskiConvergentFor`. -/
theorem isOstrowskiConvergentFor_bronzeFrac :
    IsOstrowskiConvergentFor bronzePartialQuotients ((Real.sqrt 13 - 3) / 2) := by
  have ⟨hlo, hhi⟩ := sqrt13_bnd
  exact isOstrowskiConvergentFor_of_cfPartQuotNat irrational_bronzeFrac
    (by linarith) (by linarith) cfPartQuotNat_bronzeFrac
/-- `(√17 - 3)/4 = [0, \overline{3, 1, 1}]` satisfies `IsOstrowskiConvergentFor`. -/
theorem isOstrowskiConvergentFor_cf0311 :
    IsOstrowskiConvergentFor cf0311PartialQuotients ((Real.sqrt 17 - 3) / 4) := by
  have ⟨hlo, hhi⟩ := sqrt17_bnd
  exact isOstrowskiConvergentFor_of_cfPartQuotNat irrational_cf0311
    (by linarith) (by linarith) cfPartQuotNat_cf0311

private theorem sqrtThreeSubOneDivTwo_periodic :
    ∀ k ≥ 1, sqrtThreeSubOneDivTwoPartialQuotients (k + 2) =
      sqrtThreeSubOneDivTwoPartialQuotients k := by
  intro k hk; rcases k with _ | n; · omega
  · simp [sqrtThreeSubOneDivTwoPartialQuotients, Nat.add_mod_right]

/-- Repaired specialization of Equation (1) to `β = (√3 - 1)/2 = [0, \overline{2, 1}]`:
`[(n-1)_β 00]_β = 3(n - 1) + 2 ⌊n β⌋₊`. -/
theorem repaired_line502_identity {w : List ℕ} {n : ℕ} (hn : 1 ≤ n)
    (hw_valid : IsValidOstrowskiWord sqrtThreeSubOneDivTwoPartialQuotients w)
    (hw : ostrowskiWordEval sqrtThreeSubOneDivTwoPartialQuotients w = n - 1) :
    ostrowskiWordEval sqrtThreeSubOneDivTwoPartialQuotients (w ++ [0, 0]) =
      3 * (n - 1) + 2 * ⌊(n : ℝ) * ((Real.sqrt 3 - 1) / 2)⌋₊ := by
  have h := ostrowskiWordEval_beatty_shift (m := 2) (by omega) (by decide)
    sqrtThreeSubOneDivTwo_periodic isOstrowskiConvergentFor_sqrtThreeSubOneDivTwo hw_valid hn hw
  simpa only [List.replicate_succ, List.replicate_zero,
    show GenContFract.cfDen (fun j ↦ sqrtThreeSubOneDivTwoPartialQuotients (j + 1)) 2 = 3
      by decide,
    show GenContFract.cfDen (fun j ↦ sqrtThreeSubOneDivTwoPartialQuotients (j + 1)) 1 = 2
      by decide] using h

/-- Erratum #2 (Section 4.2, transposed coefficients): counterexample at `n = 2` to the printed
prose formula `3 ⌊n β⌋₊ + 2(n - 1)`. -/
theorem errata_line502_counterexample :
    IsCanonicalOstrowskiWord sqrtThreeSubOneDivTwoPartialQuotients [1] ∧
      ostrowskiWordEval sqrtThreeSubOneDivTwoPartialQuotients [1] = 2 - 1 ∧
      ostrowskiWordEval sqrtThreeSubOneDivTwoPartialQuotients [1, 0, 0] = 3 ∧
      3 * (2 - 1) + 2 * ⌊(2 : ℝ) * ((Real.sqrt 3 - 1) / 2)⌋₊ = 3 ∧
      3 * ⌊(2 : ℝ) * ((Real.sqrt 3 - 1) / 2)⌋₊ + 2 * (2 - 1) = 2 ∧
      ostrowskiWordEval sqrtThreeSubOneDivTwoPartialQuotients [1, 0, 0] ≠
        3 * ⌊(2 : ℝ) * ((Real.sqrt 3 - 1) / 2)⌋₊ + 2 * (2 - 1) := by
  have ⟨hlo, hhi⟩ := sqrt3_bnd
  have hfloor : ⌊(2 : ℝ) * ((Real.sqrt 3 - 1) / 2)⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
  have hcan : IsCanonicalOstrowskiWord sqrtThreeSubOneDivTwoPartialQuotients [1] :=
    ⟨⟨by decide, fun _ hi h1 ↦ by simp at hi; omega, fun _ hi h1 _ ↦ by simp at hi; omega⟩,
      by decide⟩
  have heval100 : ostrowskiWordEval sqrtThreeSubOneDivTwoPartialQuotients [1, 0, 0] = 3 := by decide
  refine ⟨hcan, by decide, heval100, ?_, ?_, ?_⟩ <;> omega

/-- Verification of the worked Section 4.2 example for `α = √3 + 1` and `β = (√3 - 1)/2` at
`n = 5`: `(5)_β = 110`, `⌊5 α⌋₊ = 13`, and `(13)_β = 10010`. -/
theorem line511_example :
    ostrowskiWordEval sqrtThreeSubOneDivTwoPartialQuotients [1, 1, 0] = 5 ∧
      ⌊(5 : ℝ) * (Real.sqrt 3 + 1)⌋₊ = 13 ∧
      ostrowskiWordEval sqrtThreeSubOneDivTwoPartialQuotients [1, 0, 0, 1, 0] = 13 := by
  refine ⟨by decide, ?_, by decide⟩
  have hlow : (173 : ℝ) / 100 < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hhigh : Real.sqrt 3 < (174 : ℝ) / 100 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  rw [Nat.floor_eq_iff (by positivity)]; push_cast; constructor <;> linarith

/-! ### Part 7: Equation (2) -/

/-- For any real number `x` and positive integer `c ≥ 1`, `⌊x / c⌋ = ⌊x⌋ / c`. -/
theorem intFloor_div_eq_div (x : ℝ) {c : ℤ} (hc : 1 ≤ c) : ⌊x / (c : ℝ)⌋ = ⌊x⌋ / c := by
  set m := ⌊x⌋; set q := m / c; set r := m % c
  have hdiv : c * q + r = m := Int.mul_ediv_add_emod m c
  have hr0 : 0 ≤ r := Int.emod_nonneg m (by omega)
  have hrc : r < c := Int.emod_lt_of_pos m (by omega)
  have hm_le : (m : ℝ) ≤ x := Int.floor_le x
  have hx_lt : x < (m : ℝ) + 1 := Int.lt_floor_add_one x
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  have h1 : (c : ℝ) * (q : ℝ) ≤ x := le_trans (by exact_mod_cast (by omega : c * q ≤ m)) hm_le
  have h2 : x < (c : ℝ) * ((q : ℝ) + 1) :=
    lt_of_lt_of_le hx_lt (by exact_mod_cast (by nlinarith : m + 1 ≤ c * (q + 1)))
  rw [Int.floor_eq_iff]
  exact ⟨(le_div_iff₀ hc_pos).mpr (by linarith), (div_lt_iff₀ hc_pos).mpr (by linarith)⟩

/-- Integer division form of Equation (2): for `α = (a + b β)/c` with
`c ≥ 1`, `⌊n α⌋ = (⌊b n β⌋ + a n) / c`. -/
theorem floor_mul_ratLinear_eq_div (β : ℝ) (a b : ℤ) {c : ℤ} (hc : 1 ≤ c) (n : ℤ) :
    ⌊(n : ℝ) * (((a : ℝ) + (b : ℝ) * β) / (c : ℝ))⌋ = (⌊(b * n : ℝ) * β⌋ + a * n) / c := by
  rw [show (n : ℝ) * (((a : ℝ) + (b : ℝ) * β) / (c : ℝ)) =
      ((b * n : ℝ) * β + ((a * n : ℤ) : ℝ)) / (c : ℝ) by push_cast; ring,
    intFloor_div_eq_div _ hc, Int.floor_add_intCast]

/-- Nested real-floor form of Equation (2): for `α = (a + b β)/c` with
`c ≥ 1`, `⌊n α⌋ = ⌊(⌊b n β⌋ + a n) / c⌋`. -/
theorem floor_mul_ratLinear_eq_floor_div (β : ℝ) (a b : ℤ) {c : ℤ} (hc : 1 ≤ c) (n : ℤ) :
    ⌊(n : ℝ) * (((a : ℝ) + (b : ℝ) * β) / (c : ℝ))⌋ =
      ⌊((⌊(b * n : ℝ) * β⌋ : ℝ) + (a : ℝ) * (n : ℝ)) / (c : ℝ)⌋ := by
  rw [floor_mul_ratLinear_eq_div β a b hc n,
    show (⌊(b * n : ℝ) * β⌋ : ℝ) + (a : ℝ) * (n : ℝ) =
      ((⌊(b * n : ℝ) * β⌋ + a * n : ℤ) : ℝ) by push_cast; ring,
    intFloor_div_eq_div _ hc, Int.floor_intCast]

/-- Natural-number Euclidean division form of Equation (2). -/
theorem natFloor_mul_ratLinear_eq_div {β : ℝ} (hβ : 0 ≤ β) (a b : ℕ) {c : ℕ} (hc : 1 ≤ c)
    (n : ℕ) :
    ⌊(n : ℝ) * (((a : ℝ) + (b : ℝ) * β) / (c : ℝ))⌋₊ = (⌊(b * n : ℝ) * β⌋₊ + a * n) / c := by
  apply Nat.cast_injective (R := ℤ)
  rw [Int.natCast_floor_eq_floor (by positivity), Int.natCast_div, Int.natCast_add,
    Int.natCast_floor_eq_floor (by positivity)]
  simpa [Int.natCast_mul] using
    floor_mul_ratLinear_eq_div β (a : ℤ) (b : ℤ) (c := (c : ℤ)) (by omega) (n : ℤ)

/-- Natural-number nested-floor form of Equation (2). -/
theorem natFloor_mul_ratLinear_eq_natFloor_div {β : ℝ} (hβ : 0 ≤ β) (a b : ℕ) {c : ℕ}
    (hc : 1 ≤ c) (n : ℕ) :
    ⌊(n : ℝ) * (((a : ℝ) + (b : ℝ) * β) / (c : ℝ))⌋₊ =
      ⌊((⌊(b * n : ℝ) * β⌋₊ : ℝ) + (a : ℝ) * (n : ℝ)) / (c : ℝ)⌋₊ := by
  apply Nat.cast_injective (R := ℤ)
  rw [Int.natCast_floor_eq_floor (by positivity), Int.natCast_floor_eq_floor (by positivity),
    show (⌊(b * n : ℝ) * β⌋₊ : ℝ) = (⌊(b * n : ℝ) * β⌋ : ℝ) by
      exact_mod_cast Int.natCast_floor_eq_floor (by positivity)]
  simpa using floor_mul_ratLinear_eq_floor_div β (a : ℤ) (b : ℤ) (c := (c : ℤ)) (by omega) (n : ℤ)

end Papers.arxiv_2405_02727
