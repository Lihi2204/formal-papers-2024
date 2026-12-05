module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Éric Angelini, Michael S. Branicky,
   Giovanni Resta, N. J. A. Sloane, and David W. Wilson, "The Comma Sequence: A Simple Sequence
   With Bizarre Properties", arXiv:2401.14346, https://arxiv.org/abs/2401.14346. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/, legalcode:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2401_14346.Basic

/-!
# Base-3 Comma-Numbers and Proof of Conjecture 9.2

This module formalizes the closed-form specification and unconditional proof of Conjecture 9.2
(`\label{ConjB3.1}`, Table 1 `\label{Tab1}`, `\eqref{EqB3.2}`, `\eqref{ttt}`) from Section 9 of
É. Angelini, M. S. Branicky, G. Resta, N. J. A. Sloane, and D. W. Wilson,
*The Comma Sequence: A Simple Sequence With Bizarre Properties* (`arXiv:2401.14346`), under
standard Lean axioms.

## Main declarations

- `baseThreeCommaNumberSpec`: computable closed-form specification of base-`3` comma-numbers
  encoding the six exception families of Table 1 and the default `(d_m d_1)_3`
  rule.
- `commaNumber?_three_eq_spec`, `commaSuccessor?_three_eq_spec`, `commaSeq?_three_succ`:
  unconditional proof of Conjecture 9.2 (`\label{ConjB3.1}`, `\eqref{EqB3.2}`) for all `n ≥ 1`,
  together with the `1 ≤ n ≤ 12` prefix table `\eqref{ttt}` (`commaNumberInt_three_prefix`).
- `commaNumber?_three_of_one_band_interior`, `commaNumber?_three_of_two_band_interior`,
  `commaNumber?_three_two_mul_pow_sub`, `commaNumber?_three_pow_succ_sub`: interior and boundary
  base-`3` comma-number evaluation lemmas.
-/

@[expose] public section

namespace Papers.arxiv_2401_14346

open Finset

/-! ### Table 1 specification and unconditional proof of Conjecture 9.2 -/

/-- Closed-form specification of the base-`3` comma-number `cn(n)` for `n ≥ 1`, encoding the six
exception rows of Table 1 and the default `(d_m d_1)_3 = commaPair 3 n n`. -/
noncomputable def baseThreeCommaNumberSpec (n : ℕ) : Option ℕ := by
  classical
  exact
    if ∃ i ∈ Finset.range (n + 1), n = 3 ^ (i + 2) - 5 then none
    else if ∃ i ∈ Finset.range (n + 1), 1 ≤ i ∧ n = 2 * 3 ^ (i + 1) - 2 then some 5
    else if ∃ i ∈ Finset.range (n + 1), ∃ j ∈ Finset.range 3,
        n = 2 * 3 ^ (i + 2) - 7 + 3 * j then some 8
    else if n = 2 ∨ n = 8 then some 7
    else if ∃ i ∈ Finset.range (n + 1), n = 3 ^ (i + 1) - 2 then some 4
    else if ∃ i ∈ Finset.range (n + 1), ∃ j ∈ Finset.range 3,
        ((1 ≤ i ∧ j ≤ 2) ∨ (i = 0 ∧ (j = 1 ∨ j = 2))) ∧
        n = 3 ^ (i + 2) - 7 + 3 * j then some 7
    else some (commaPair 3 n n)

/-- Definitional unfolding of `baseThreeCommaNumberSpec`. -/
theorem baseThreeCommaNumberSpec_def (n : ℕ) :
    baseThreeCommaNumberSpec n =
      let := Classical.propDecidable
      if ∃ i ∈ Finset.range (n + 1), n = 3 ^ (i + 2) - 5 then none
      else if ∃ i ∈ Finset.range (n + 1), 1 ≤ i ∧ n = 2 * 3 ^ (i + 1) - 2 then some 5
      else if ∃ i ∈ Finset.range (n + 1), ∃ j ∈ Finset.range 3,
          n = 2 * 3 ^ (i + 2) - 7 + 3 * j then some 8
      else if n = 2 ∨ n = 8 then some 7
      else if ∃ i ∈ Finset.range (n + 1), n = 3 ^ (i + 1) - 2 then some 4
      else if ∃ i ∈ Finset.range (n + 1), ∃ j ∈ Finset.range 3,
          ((1 ≤ i ∧ j ≤ 2) ∨ (i = 0 ∧ (j = 1 ∨ j = 2))) ∧
          n = 3 ^ (i + 2) - 7 + 3 * j then some 7
      else some (commaPair 3 n n) := by
  classical
  unfold baseThreeCommaNumberSpec
  congr!

/-- Computable evaluator for `baseThreeCommaNumberSpec`. -/
def baseThreeCommaNumberSpecAux (n : ℕ) : Option ℕ :=
  if (List.range (n + 1)).any fun i ↦ n == 3 ^ (i + 2) - 5 then none
  else if (List.range (n + 1)).any fun i ↦ decide (1 ≤ i) && (n == 2 * 3 ^ (i + 1) - 2) then
    some 5
  else if (List.range (n + 1)).any fun i ↦
      (List.range 3).any fun j ↦ n == 2 * 3 ^ (i + 2) - 7 + 3 * j then some 8
  else if (n == 2) || (n == 8) then some 7
  else if (List.range (n + 1)).any fun i ↦ n == 3 ^ (i + 1) - 2 then some 4
  else if (List.range (n + 1)).any fun i ↦
      (List.range 3).any fun j ↦
        decide ((1 ≤ i ∧ j ≤ 2) ∨ (i = 0 ∧ (j = 1 ∨ j = 2))) &&
          (n == 3 ^ (i + 2) - 7 + 3 * j) then some 7
  else some (commaPair 3 n n)

/-- Equivalence between `baseThreeCommaNumberSpec` and its computable evaluator
`baseThreeCommaNumberSpecAux`. -/
theorem baseThreeCommaNumberSpec_eq_aux (n : ℕ) :
    baseThreeCommaNumberSpec n = baseThreeCommaNumberSpecAux n := by
  classical
  simp only [baseThreeCommaNumberSpec, baseThreeCommaNumberSpecAux, List.any_eq_true,
    Finset.mem_range, List.mem_range, beq_iff_eq, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq]

private lemma lt_three_pow_add_one (i : ℕ) : i + 1 < 3 ^ (i + 1) := by
  induction i with
  | zero => decide
  | succ i ih => rw [pow_succ]; omega

private lemma add_seven_lt_three_pow_add_two (i : ℕ) : i + 7 < 3 ^ (i + 2) := by
  rcases i with _ | i
  · decide
  · have hlt : i + 2 < 3 ^ (i + 2) := by
      simpa [Nat.add_assoc] using lt_three_pow_add_one (i + 1)
    have h3 : 3 ^ (i + 1 + 2) = 3 * 3 ^ (i + 2) := by ring
    omega

/-- Lower bound `27 ≤ 3 ^ k` for `k ≥ 3`. -/
theorem three_pow_ge_twenty_seven {k : ℕ} (hk : 3 ≤ k) : 27 ≤ 3 ^ k :=
  (show 27 = 3 ^ 3 by decide) ▸ Nat.pow_le_pow_right (by omega) hk

/-- Lower bound `9 ≤ 3 ^ k` for `k ≥ 2`. -/
theorem three_pow_ge_nine {k : ℕ} (hk : 2 ≤ k) : 9 ≤ 3 ^ k :=
  (show 9 = 3 ^ 2 by decide) ▸ Nat.pow_le_pow_right (by omega) hk

/-- Divisibility `3 ^ k % 3 = 0` for `k ≥ 1`. -/
theorem three_pow_mod_three {k : ℕ} (hk : 1 ≤ k) : 3 ^ k % 3 = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm, pow_succ]
  exact Nat.mul_mod_left _ 3

/-- Any `x ∈ [3 ^ k, 2 * 3 ^ k)` has leading base-`3` digit `1`. -/
theorem leadingDigit_three_of_one_band {k x : ℕ} (hlo : 3 ^ k ≤ x) (hhi : x < 2 * 3 ^ k) :
    leadingDigit 3 x = 1 :=
  leadingDigit_eq_of_le_of_lt (by omega) le_rfl (by omega) (by simpa using hlo) hhi

/-- Any `x ∈ [2 * 3 ^ k, 3 ^ (k + 1))` has leading base-`3` digit `2`. -/
theorem leadingDigit_three_of_two_band {k x : ℕ} (hlo : 2 * 3 ^ k ≤ x)
    (hhi : x < 3 ^ (k + 1)) : leadingDigit 3 x = 2 :=
  leadingDigit_eq_of_le_of_lt (by omega) (by omega) (by omega) hlo (by simpa [pow_succ'] using hhi)

/-- Minimal witness characterization for `commaSuccessor? 3 x = some (x + c)`. -/
theorem commaSuccessor?_three_eq_some_of_witness {x c : ℕ} (hx : 1 ≤ x) (hc1 : 1 ≤ c)
    (hc8 : c ≤ 8) (hcp : commaPair 3 x (x + c) = c)
    (hmin : ∀ d, 1 ≤ d → d < c → commaPair 3 x (x + d) ≠ d) :
    commaSuccessor? 3 x = some (x + c) := by
  rw [commaSuccessor?_eq_some_iff, isCommaSuccessor_iff]
  refine ⟨⟨hx, by omega, by rw [hcp]⟩, fun m hm ↦ ?_⟩
  have h1 : 1 ≤ commaPair 3 x m := one_le_commaPair (by omega) hm.2.1 x
  have h8 : commaPair 3 x m ≤ 8 := commaPair_le_sq_sub_one (by omega) x m
  have hm_eq : m = x + commaPair 3 x m := hm.2.2
  by_contra hlt
  exact hmin (commaPair 3 x m) h1 (by omega) (by rw [← hm_eq])

/-- Minimal witness characterization for `commaNumber? 3 x = some c`. -/
theorem commaNumber?_three_eq_some_of_witness {x c : ℕ} (hx : 1 ≤ x) (hc1 : 1 ≤ c)
    (hc8 : c ≤ 8) (hcp : commaPair 3 x (x + c) = c)
    (hmin : ∀ d, 1 ≤ d → d < c → commaPair 3 x (x + d) ≠ d) :
    commaNumber? 3 x = some c :=
  commaNumber?_eq_some_iff.mpr
    ⟨x + c, commaSuccessor?_three_eq_some_of_witness hx hc1 hc8 hcp hmin, by omega⟩

/-- Absence of valid comma-number shifts `1 ≤ d ≤ 8` implies `commaNumber? 3 x = none`. -/
theorem commaNumber?_three_eq_none_of_no_witness {x : ℕ}
    (hno : ∀ d, 1 ≤ d → d ≤ 8 → commaPair 3 x (x + d) ≠ d) :
    commaNumber? 3 x = none := by
  rw [commaNumber?_eq_none_iff, commaSuccessor?_eq_none_iff]
  intro y hy
  exact hno (commaPair 3 x y) (one_le_commaPair (by omega) hy.2.1 x)
    (commaPair_le_sq_sub_one (by omega) x y) (by rw [← hy.2.2])

/-- Interior formula `commaNumber? 3 x = some (commaPair 3 x x)` in the leading-digit-`1` band
`3 ^ k ≤ x` and `x + 8 < 2 * 3 ^ k`. -/
theorem commaNumber?_three_of_one_band_interior {k x : ℕ} (hlo : 3 ^ k ≤ x)
    (hhi : x + 8 < 2 * 3 ^ k) : commaNumber? 3 x = some (commaPair 3 x x) := by
  have hkpos : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by omega)
  have hld : ∀ d ≤ 8, leadingDigit 3 (x + d) = 1 := fun d hd ↦
    leadingDigit_three_of_one_band (k := k) (by omega) (by omega)
  have hcp : commaPair 3 x x = (x % 3) * 3 + 1 := by
    rw [commaPair_def]; simpa using congrArg ((x % 3) * 3 + ·) (hld 0 (by omega))
  have hmod : x % 3 ≤ 2 := by have := Nat.mod_lt x (by omega : 0 < 3); omega
  refine commaNumber?_three_eq_some_of_witness (by omega) (by omega) (by omega) ?_ ?_
  · rw [commaPair_def, hld _ (by omega), ← hcp]
  · intro d _ hdlt; rw [commaPair_def, hld _ (by omega)]; omega

/-- Interior formula `commaNumber? 3 x = some (commaPair 3 x x)` in the leading-digit-`2` band
`2 * 3 ^ k ≤ x` and `x + 8 < 3 ^ (k + 1)`. -/
theorem commaNumber?_three_of_two_band_interior {k x : ℕ} (hlo : 2 * 3 ^ k ≤ x)
    (hhi : x + 8 < 3 ^ (k + 1)) : commaNumber? 3 x = some (commaPair 3 x x) := by
  have hkpos : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by omega)
  have hld : ∀ d ≤ 8, leadingDigit 3 (x + d) = 2 := fun d hd ↦
    leadingDigit_three_of_two_band (k := k) (by omega) (by omega)
  have hcp : commaPair 3 x x = (x % 3) * 3 + 2 := by
    rw [commaPair_def]; simpa using congrArg ((x % 3) * 3 + ·) (hld 0 (by omega))
  have hmod : x % 3 ≤ 2 := by have := Nat.mod_lt x (by omega : 0 < 3); omega
  refine commaNumber?_three_eq_some_of_witness (by omega) (by omega) (by omega) ?_ ?_
  · rw [commaPair_def, hld _ (by omega), ← hcp]
  · intro d _ hdlt; rw [commaPair_def, hld _ (by omega)]; omega

/-- Base-`3` comma-pair evaluation at `2 * 3 ^ k - r` (`1 ≤ r ≤ 8`, `k ≥ 3`). -/
theorem commaPair_three_two_mul_pow_sub {k r d : ℕ} (hk : 3 ≤ k) (hr1 : 1 ≤ r) (hr8 : r ≤ 8)
    (hd1 : 1 ≤ d) (hd8 : d ≤ 8) :
    commaPair 3 (2 * 3 ^ k - r) ((2 * 3 ^ k - r) + d) =
      ((2 * 3 ^ k - r) % 3) * 3 + (if d < r then 1 else 2) := by
  have h27 : 27 ≤ 3 ^ k := three_pow_ge_twenty_seven hk
  have h31 : 3 ^ (k + 1) = 3 * 3 ^ k := by ring
  rw [commaPair_def]; congr 1
  split_ifs with hdr
  · exact leadingDigit_three_of_one_band (k := k) (by omega) (by omega)
  · exact leadingDigit_three_of_two_band (k := k) (by omega) (by omega)

/-- Base-`3` comma-pair evaluation at `3 ^ (k + 1) - r` (`1 ≤ r ≤ 8`, `k ≥ 3`). -/
theorem commaPair_three_pow_succ_sub {k r d : ℕ} (hk : 3 ≤ k) (hr1 : 1 ≤ r) (hr8 : r ≤ 8)
    (hd1 : 1 ≤ d) (hd8 : d ≤ 8) :
    commaPair 3 (3 ^ (k + 1) - r) ((3 ^ (k + 1) - r) + d) =
      ((3 ^ (k + 1) - r) % 3) * 3 + (if d < r then 2 else 1) := by
  have h27 : 27 ≤ 3 ^ k := three_pow_ge_twenty_seven hk
  have h31 : 3 ^ (k + 1) = 3 * 3 ^ k := by ring
  have h32 : 3 ^ (k + 2) = 9 * 3 ^ k := by ring
  rw [commaPair_def]; congr 1
  split_ifs with hdr
  · exact leadingDigit_three_of_two_band (k := k) (by omega) (by omega)
  · exact leadingDigit_three_of_one_band (k := k + 1) (by omega) (by omega)

/-- Exact base-`3` comma-number at `2 * 3 ^ k - r` for `1 ≤ r ≤ 8` and `k ≥ 3`. -/
theorem commaNumber?_three_two_mul_pow_sub {k r : ℕ} (hk : 3 ≤ k) (hr1 : 1 ≤ r) (hr8 : r ≤ 8) :
    commaNumber? 3 (2 * 3 ^ k - r) =
      some (match r with
        | 1 => 8 | 2 => 5 | 3 => 1 | 4 => 8 | 5 => 4 | 6 => 1 | 7 => 8 | _ => 4) := by
  have h27 : 27 ≤ 3 ^ k := three_pow_ge_twenty_seven hk
  have hmod : 3 ^ k % 3 = 0 := three_pow_mod_three (by omega)
  rcases show r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 by omega with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only
     refine commaNumber?_three_eq_some_of_witness (by omega) (by omega) (by omega) ?_
       (fun d hd1 hdlt ↦ ?_)
     · rw [commaPair_three_two_mul_pow_sub hk (by omega) (by omega) (by omega) (by omega)]
       split_ifs <;> omega
     · rw [commaPair_three_two_mul_pow_sub hk (by omega) (by omega) (by omega) (by omega)]
       split_ifs <;> omega)

/-- Exact base-`3` comma-number at `3 ^ (k + 1) - r` for `1 ≤ r ≤ 8` and `k ≥ 3`. -/
theorem commaNumber?_three_pow_succ_sub {k r : ℕ} (hk : 3 ≤ k) (hr1 : 1 ≤ r) (hr8 : r ≤ 8) :
    commaNumber? 3 (3 ^ (k + 1) - r) =
      match r with
      | 1 => some 7 | 2 => some 4 | 3 => some 2 | 4 => some 7
      | 5 => none | 6 => some 2 | 7 => some 7 | _ => some 5 := by
  have h27 : 27 ≤ 3 ^ k := three_pow_ge_twenty_seven hk
  have h31 : 3 ^ (k + 1) = 3 * 3 ^ k := by ring
  have hmod : (3 * 3 ^ k) % 3 = 0 := Nat.mul_mod_right 3 _
  rcases show r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 by omega with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only; first
    | (refine commaNumber?_three_eq_none_of_no_witness fun d hd1 hd8 ↦ ?_
       rw [commaPair_three_pow_succ_sub hk (by omega) (by omega) hd1 hd8]; split_ifs <;> omega)
    | (refine commaNumber?_three_eq_some_of_witness (by omega) (by omega) (by omega) ?_
         (fun d hd1 hdlt ↦ ?_)
       · rw [commaPair_three_pow_succ_sub hk (by omega) (by omega) (by omega) (by omega)]
         split_ifs <;> omega
       · rw [commaPair_three_pow_succ_sub hk (by omega) (by omega) (by omega) (by omega)]
         split_ifs <;> omega)

/-- Table 1 Row 6: base-`3` landmines `2^i 11_3 = 3 ^ (i + 2) - 5` (`i ≥ 0`) have no
comma-number. -/
theorem baseThreeCommaNumberSpec_landmine (i : ℕ) :
    baseThreeCommaNumberSpec (3 ^ (i + 2) - 5) = none := by
  have hi : i ∈ Finset.range (3 ^ (i + 2) - 5 + 1) := by
    rw [Finset.mem_range]
    have hlt := add_seven_lt_three_pow_add_two i
    have h9 : 9 ≤ 3 ^ (i + 2) := three_pow_ge_nine (by omega)
    omega
  rw [baseThreeCommaNumberSpec, ite_eq_left]
  exact ⟨i, hi, rfl⟩

private lemma not_landmine_of_mod_three_ne_one {n : ℕ} (hmod : n % 3 ≠ 1) :
    ¬ ∃ i ∈ Finset.range (n + 1), n = 3 ^ (i + 2) - 5 := by
  rintro ⟨i, _, rfl⟩
  have := three_pow_ge_nine (show 2 ≤ i + 2 by omega)
  have := three_pow_mod_three (show 1 ≤ i + 2 by omega); omega

private lemma not_row1_of_mod_three_ne_one {n : ℕ} (hmod : n % 3 ≠ 1) :
    ¬ ∃ i ∈ Finset.range (n + 1), 1 ≤ i ∧ n = 2 * 3 ^ (i + 1) - 2 := by
  rintro ⟨i, _, _, rfl⟩
  have := three_pow_ge_nine (show 2 ≤ i + 1 by omega)
  have := three_pow_mod_three (show 1 ≤ i + 1 by omega); omega

private lemma not_row4_of_mod_three_ne_one {n : ℕ} (hmod : n % 3 ≠ 1) :
    ¬ ∃ i ∈ Finset.range (n + 1), n = 3 ^ (i + 1) - 2 := by
  rintro ⟨i, _, rfl⟩
  have : 3 ≤ 3 ^ (i + 1) :=
    (show 3 = 3 ^ 1 by decide) ▸ Nat.pow_le_pow_right (by omega) (by omega)
  have := three_pow_mod_three (show 1 ≤ i + 1 by omega); omega

private lemma not_row2_of_mod_three_ne_two {n : ℕ} (hmod : n % 3 ≠ 2) :
    ¬ ∃ i ∈ Finset.range (n + 1), ∃ j ∈ Finset.range 3, n = 2 * 3 ^ (i + 2) - 7 + 3 * j := by
  rintro ⟨i, _, j, hj, rfl⟩
  rw [Finset.mem_range] at hj
  have := three_pow_ge_nine (show 2 ≤ i + 2 by omega)
  have := three_pow_mod_three (show 1 ≤ i + 2 by omega); omega

private lemma not_eq_three_pow_sub_of_one_band {k n : ℕ} (hk : 2 ≤ k) (hlo : 3 ^ k ≤ n)
    (hhi : n < 2 * 3 ^ k) {m : ℕ} (hm : 2 ≤ m) {c : ℕ} (hc1 : 1 ≤ c) (hc7 : c ≤ 7) :
    n ≠ 3 ^ m - c := by
  intro heq
  have h9 : 9 ≤ 3 ^ m := three_pow_ge_nine hm
  have hk9 : 9 ≤ 3 ^ k := three_pow_ge_nine hk
  rcases lt_trichotomy m k with hlt | rfl | hgt
  · have : 3 ^ (m + 1) ≤ 3 ^ k := Nat.pow_le_pow_right (by omega) (by omega : m + 1 ≤ k)
    have : 3 ^ (m + 1) = 3 * 3 ^ m := by ring
    omega
  · omega
  · have hstep : 3 ^ (k + 1) ≤ 3 ^ m := Nat.pow_le_pow_right (by omega) (by omega : k + 1 ≤ m)
    have h31 : 3 ^ (k + 1) = 3 * 3 ^ k := by ring
    omega

private lemma not_eq_two_mul_three_pow_sub_of_two_band {k n : ℕ} (hlo : 2 * 3 ^ k ≤ n)
    (hhi : n < 3 ^ (k + 1)) {m : ℕ} (hm : 2 ≤ m) {c : ℕ} (hc1 : 1 ≤ c) (hc7 : c ≤ 7) :
    n ≠ 2 * 3 ^ m - c := by
  intro heq
  have h9 : 9 ≤ 3 ^ m := three_pow_ge_nine hm
  have h31 : 3 ^ (k + 1) = 3 * 3 ^ k := by ring
  rcases lt_trichotomy m (k + 1) with hlt | rfl | hgt
  · have : 3 ^ m ≤ 3 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  · omega
  · have : 3 ^ (k + 2) ≤ 3 ^ m := Nat.pow_le_pow_right (by omega) (by omega : k + 2 ≤ m)
    have : 3 ^ (k + 2) = 9 * 3 ^ k := by ring
    omega

/-- Table 1 Row 1: `1 2^i 1_3 = 2 * 3 ^ (i + 1) - 2` (`i ≥ 1`) has specification `some 5`. -/
theorem baseThreeCommaNumberSpec_one_twos_one {i : ℕ} (hi : 1 ≤ i) :
    baseThreeCommaNumberSpec (2 * 3 ^ (i + 1) - 2) = some 5 := by
  have h9 : 9 ≤ 3 ^ (i + 1) := three_pow_ge_nine (by omega)
  have hlo : 3 ^ (i + 1) ≤ 2 * 3 ^ (i + 1) - 2 := by omega
  have hhi : 2 * 3 ^ (i + 1) - 2 < 2 * 3 ^ (i + 1) := by omega
  have hmem : i ∈ Finset.range (2 * 3 ^ (i + 1) - 2 + 1) := by
    rw [Finset.mem_range]; have := lt_three_pow_add_one i; omega
  rw [baseThreeCommaNumberSpec, ite_eq_right, ite_eq_left]
  · exact ⟨i, hmem, hi, rfl⟩
  · rintro ⟨j, _, hj⟩
    exact not_eq_three_pow_sub_of_one_band (by omega) hlo hhi (by omega) (by omega) (by omega) hj

/-- Table 1 Row 2: `1 2^i j 2_3 = 2 * 3 ^ (i + 2) - 7 + 3 * j` (`i ≥ 0`, `j ≤ 2`) has
specification `some 8`. -/
theorem baseThreeCommaNumberSpec_one_twos_digit_two (i : ℕ) {j : ℕ} (hj : j ≤ 2) :
    baseThreeCommaNumberSpec (2 * 3 ^ (i + 2) - 7 + 3 * j) = some 8 := by
  have h9 : 9 ≤ 3 ^ (i + 2) := three_pow_ge_nine (by omega)
  have hmod : (2 * 3 ^ (i + 2) - 7 + 3 * j) % 3 = 2 := by
    have := three_pow_mod_three (show 1 ≤ i + 2 by omega); omega
  have hne1 : (2 * 3 ^ (i + 2) - 7 + 3 * j) % 3 ≠ 1 := by omega
  have hmem : i ∈ Finset.range (2 * 3 ^ (i + 2) - 7 + 3 * j + 1) := by
    rw [Finset.mem_range]; have hlt := add_seven_lt_three_pow_add_two i; omega
  rw [baseThreeCommaNumberSpec,
    ite_eq_right (not_landmine_of_mod_three_ne_one hne1),
    ite_eq_right (not_row1_of_mod_three_ne_one hne1),
    ite_eq_left]
  exact ⟨i, hmem, j, Finset.mem_range.mpr (by omega), rfl⟩

/-- Table 1 Row 3 (`n = 2`): `baseThreeCommaNumberSpec 2 = some 7`. -/
theorem baseThreeCommaNumberSpec_two : baseThreeCommaNumberSpec 2 = some 7 := by
  rw [baseThreeCommaNumberSpec_eq_aux]; decide

/-- Table 1 Row 3 (`n = 8 = 22_3`): `baseThreeCommaNumberSpec 8 = some 7`. -/
theorem baseThreeCommaNumberSpec_eight : baseThreeCommaNumberSpec 8 = some 7 := by
  rw [baseThreeCommaNumberSpec_eq_aux]; decide

/-- Table 1 Row 4: `2^i 1_3 = 3 ^ (i + 1) - 2` (`i ≥ 0`) has specification `some 4`. -/
theorem baseThreeCommaNumberSpec_twos_one (i : ℕ) :
    baseThreeCommaNumberSpec (3 ^ (i + 1) - 2) = some 4 := by
  have h3 : 3 ≤ 3 ^ (i + 1) :=
    (show 3 = 3 ^ 1 by decide) ▸ Nat.pow_le_pow_right (by omega) (by omega)
  have hmod : (3 ^ (i + 1) - 2) % 3 = 1 := by
    have := three_pow_mod_three (show 1 ≤ i + 1 by omega); omega
  have hne2 : (3 ^ (i + 1) - 2) % 3 ≠ 2 := by omega
  have hmem : i ∈ Finset.range (3 ^ (i + 1) - 2 + 1) := by
    rw [Finset.mem_range]; have := lt_three_pow_add_one i; omega
  rw [baseThreeCommaNumberSpec, ite_eq_right, ite_eq_right,
    ite_eq_right (not_row2_of_mod_three_ne_two hne2),
    ite_eq_right (by omega),
    ite_eq_left]
  · exact ⟨i, hmem, rfl⟩
  · rintro ⟨m, _, _, hm⟩
    have hm9 : 9 ≤ 3 ^ (m + 1) := three_pow_ge_nine (by omega)
    rcases lt_trichotomy (i + 1) (m + 1) with hlt | heq | hgt
    · have : 3 ^ (i + 2) ≤ 3 ^ (m + 1) :=
        Nat.pow_le_pow_right (by omega) (by omega : i + 2 ≤ m + 1)
      have : 3 ^ (i + 2) = 3 * 3 ^ (i + 1) := by ring
      omega
    · rw [heq] at hm; omega
    · have : 3 ^ (m + 2) ≤ 3 ^ (i + 1) :=
        Nat.pow_le_pow_right (by omega) (by omega : m + 2 ≤ i + 1)
      have : 3 ^ (m + 2) = 3 * 3 ^ (m + 1) := by ring
      omega
  · rintro ⟨m, _, hm⟩
    have hm9 : 9 ≤ 3 ^ (m + 2) := three_pow_ge_nine (by omega)
    rcases lt_trichotomy (i + 1) (m + 2) with hlt | heq | hgt
    · have : 3 ^ (i + 2) ≤ 3 ^ (m + 2) :=
        Nat.pow_le_pow_right (by omega) (by omega : i + 2 ≤ m + 2)
      have : 3 ^ (i + 2) = 3 * 3 ^ (i + 1) := by ring
      omega
    · rw [heq] at hm; omega
    · have : 3 ^ (m + 3) ≤ 3 ^ (i + 1) :=
        Nat.pow_le_pow_right (by omega) (by omega : m + 3 ≤ i + 1)
      have : 3 ^ (m + 3) = 3 * 3 ^ (m + 2) := by ring
      omega

/-- Table 1 Row 5: `2^i j 2_3 = 3 ^ (i + 2) - 7 + 3 * j` (`i ≥ 1, j ≤ 2` or
`i = 0, j ∈ {1, 2}`) has specification `some 7`. -/
theorem baseThreeCommaNumberSpec_twos_digit_two {i j : ℕ}
    (hij : (1 ≤ i ∧ j ≤ 2) ∨ (i = 0 ∧ (j = 1 ∨ j = 2))) :
    baseThreeCommaNumberSpec (3 ^ (i + 2) - 7 + 3 * j) = some 7 := by
  have hj : j ≤ 2 := by omega
  have h9 : 9 ≤ 3 ^ (i + 2) := three_pow_ge_nine (by omega)
  have hmod : (3 ^ (i + 2) - 7 + 3 * j) % 3 = 2 := by
    have := three_pow_mod_three (show 1 ≤ i + 2 by omega); omega
  have hne1 : (3 ^ (i + 2) - 7 + 3 * j) % 3 ≠ 1 := by omega
  have hmem : i ∈ Finset.range (3 ^ (i + 2) - 7 + 3 * j + 1) := by
    rw [Finset.mem_range]; have hlt := add_seven_lt_three_pow_add_two i; omega
  rw [baseThreeCommaNumberSpec,
    ite_eq_right (not_landmine_of_mod_three_ne_one hne1),
    ite_eq_right (not_row1_of_mod_three_ne_one hne1),
    ite_eq_right]
  · split_ifs with h28 hrow4 hrow5
    · rfl
    · exact absurd hrow4 (not_row4_of_mod_three_ne_one hne1)
    · rfl
    · exact absurd ⟨i, hmem, j, Finset.mem_range.mpr (by omega), hij, rfl⟩ hrow5
  · rintro ⟨m, _, r, hr, hm⟩
    rw [Finset.mem_range] at hr
    have hm9 : 9 ≤ 3 ^ (m + 2) := three_pow_ge_nine (by omega)
    rcases hij with ⟨hi1, _⟩ | ⟨rfl, hj12⟩
    · have h32 : 3 ^ (i + 2) = 3 * 3 ^ (i + 1) := by ring
      have h9i : 9 ≤ 3 ^ (i + 1) := three_pow_ge_nine (show 2 ≤ i + 1 by omega)
      have hrew : 2 * 3 ^ (m + 2) - 7 + 3 * r = 2 * 3 ^ (m + 2) - (7 - 3 * r) := by omega
      rw [hrew] at hm
      exact not_eq_two_mul_three_pow_sub_of_two_band (k := i + 1) (by omega) (by omega) (by omega)
        (by omega) (by omega) hm
    · rcases hj12 with rfl | rfl <;> omega

private lemma baseThreeCommaNumberSpec_of_one_band_interior {k x : ℕ} (hk : 3 ≤ k)
    (hlo : 3 ^ k ≤ x) (hhi : x < 2 * 3 ^ k) (hne1 : x ≠ 2 * 3 ^ k - 1)
    (hne2 : x ≠ 2 * 3 ^ k - 2) (hne4 : x ≠ 2 * 3 ^ k - 4) (hne7 : x ≠ 2 * 3 ^ k - 7) :
    baseThreeCommaNumberSpec x = some (commaPair 3 x x) := by
  have h27 : 27 ≤ 3 ^ k := three_pow_ge_twenty_seven hk
  rw [baseThreeCommaNumberSpec, ite_eq_right, ite_eq_right, ite_eq_right,
    ite_eq_right (by omega), ite_eq_right, ite_eq_right]
  · rintro ⟨i, _, j, hj, _, rfl⟩
    rw [Finset.mem_range] at hj
    have hrew : 3 ^ (i + 2) - 7 + 3 * j = 3 ^ (i + 2) - (7 - 3 * j) := by
      have := three_pow_ge_nine (show 2 ≤ i + 2 by omega); omega
    rw [hrew] at hlo hhi
    exact not_eq_three_pow_sub_of_one_band (by omega) hlo (by omega) (by omega) (by omega)
      (by omega) rfl
  · rintro ⟨i, _, rfl⟩
    rcases i with _ | i
    · simp at hlo; omega
    · exact not_eq_three_pow_sub_of_one_band (by omega) hlo (by omega) (by omega) (by omega)
        (by omega) rfl
  · rintro ⟨i, _, j, hj, rfl⟩
    rw [Finset.mem_range] at hj
    have hm9 : 9 ≤ 3 ^ (i + 2) := three_pow_ge_nine (by omega)
    rcases lt_trichotomy k (i + 2) with hlt | heq | hgt
    · have : 3 ^ (k + 1) ≤ 3 ^ (i + 2) := Nat.pow_le_pow_right (by omega) (by omega : k + 1 ≤ i + 2)
      have : 3 ^ (k + 1) = 3 * 3 ^ k := by ring
      omega
    · rw [← heq] at hne1 hne4 hne7; omega
    · have : 3 ^ (i + 3) ≤ 3 ^ k := Nat.pow_le_pow_right (by omega) (by omega : i + 3 ≤ k)
      have : 3 ^ (i + 3) = 3 * 3 ^ (i + 2) := by ring
      omega
  · rintro ⟨i, _, _, rfl⟩
    have hm9 : 9 ≤ 3 ^ (i + 1) := three_pow_ge_nine (by omega)
    rcases lt_trichotomy k (i + 1) with hlt | heq | hgt
    · have : 3 ^ (k + 1) ≤ 3 ^ (i + 1) := Nat.pow_le_pow_right (by omega) (by omega : k + 1 ≤ i + 1)
      have : 3 ^ (k + 1) = 3 * 3 ^ k := by ring
      omega
    · rw [← heq] at hne2; omega
    · have : 3 ^ (i + 2) ≤ 3 ^ k := Nat.pow_le_pow_right (by omega) (by omega : i + 2 ≤ k)
      have : 3 ^ (i + 2) = 3 * 3 ^ (i + 1) := by ring
      omega
  · rintro ⟨i, _, rfl⟩
    exact not_eq_three_pow_sub_of_one_band (by omega) hlo (by omega) (by omega) (by omega)
      (by omega) rfl

private lemma baseThreeCommaNumberSpec_of_two_band_interior {k x : ℕ} (hk : 3 ≤ k)
    (hlo : 2 * 3 ^ k ≤ x) (hhi : x < 3 ^ (k + 1)) (hne1 : x ≠ 3 ^ (k + 1) - 1)
    (hne2 : x ≠ 3 ^ (k + 1) - 2) (hne4 : x ≠ 3 ^ (k + 1) - 4) (hne5 : x ≠ 3 ^ (k + 1) - 5)
    (hne7 : x ≠ 3 ^ (k + 1) - 7) :
    baseThreeCommaNumberSpec x = some (commaPair 3 x x) := by
  have h27 : 27 ≤ 3 ^ k := three_pow_ge_twenty_seven hk
  have h31 : 3 ^ (k + 1) = 3 * 3 ^ k := by ring
  rw [baseThreeCommaNumberSpec, ite_eq_right, ite_eq_right, ite_eq_right,
    ite_eq_right (by omega), ite_eq_right, ite_eq_right]
  · rintro ⟨i, _, j, hj, _, rfl⟩
    rw [Finset.mem_range] at hj
    have hm9 : 9 ≤ 3 ^ (i + 2) := three_pow_ge_nine (by omega)
    rcases lt_trichotomy (k + 1) (i + 2) with hlt | heq | hgt
    · have : 3 ^ (k + 2) ≤ 3 ^ (i + 2) :=
        Nat.pow_le_pow_right (by omega) (by omega : k + 2 ≤ i + 2)
      have : 3 ^ (k + 2) = 3 * 3 ^ (k + 1) := by ring
      omega
    · rw [← heq] at hne1 hne4 hne7; omega
    · have : 3 ^ (i + 3) ≤ 3 ^ (k + 1) :=
        Nat.pow_le_pow_right (by omega) (by omega : i + 3 ≤ k + 1)
      have : 3 ^ (i + 3) = 3 * 3 ^ (i + 2) := by ring
      omega
  · rintro ⟨i, _, rfl⟩
    rcases i with _ | i
    · simp at hlo; omega
    · have hm9 : 9 ≤ 3 ^ (i + 2) := three_pow_ge_nine (by omega)
      rw [show i + 1 + 1 = i + 2 by ring] at hlo hhi
      rcases lt_trichotomy (k + 1) (i + 2) with hlt | heq | hgt
      · have : 3 ^ (k + 2) ≤ 3 ^ (i + 2) :=
          Nat.pow_le_pow_right (by omega) (by omega : k + 2 ≤ i + 2)
        have : 3 ^ (k + 2) = 3 * 3 ^ (k + 1) := by ring
        omega
      · rw [← heq] at hne2; omega
      · have : 3 ^ (i + 3) ≤ 3 ^ (k + 1) :=
          Nat.pow_le_pow_right (by omega) (by omega : i + 3 ≤ k + 1)
        have : 3 ^ (i + 3) = 3 * 3 ^ (i + 2) := by ring
        omega
  · rintro ⟨i, _, j, hj, rfl⟩
    rw [Finset.mem_range] at hj
    have hrew : 2 * 3 ^ (i + 2) - 7 + 3 * j = 2 * 3 ^ (i + 2) - (7 - 3 * j) := by
      have := three_pow_ge_nine (show 2 ≤ i + 2 by omega); omega
    rw [hrew] at hlo hhi
    exact not_eq_two_mul_three_pow_sub_of_two_band (k := k) hlo (by omega) (by omega)
      (by omega) (by omega) rfl
  · rintro ⟨i, _, _, rfl⟩
    exact not_eq_two_mul_three_pow_sub_of_two_band (k := k) hlo (by omega) (by omega)
      (by omega) (by omega) rfl
  · rintro ⟨i, _, rfl⟩
    have hm9 : 9 ≤ 3 ^ (i + 2) := three_pow_ge_nine (by omega)
    rcases lt_trichotomy (k + 1) (i + 2) with hlt | heq | hgt
    · have : 3 ^ (k + 2) ≤ 3 ^ (i + 2) :=
        Nat.pow_le_pow_right (by omega) (by omega : k + 2 ≤ i + 2)
      have : 3 ^ (k + 2) = 3 * 3 ^ (k + 1) := by ring
      omega
    · rw [← heq] at hne5; omega
    · have : 3 ^ (i + 3) ≤ 3 ^ (k + 1) :=
        Nat.pow_le_pow_right (by omega) (by omega : i + 3 ≤ k + 1)
      have : 3 ^ (i + 3) = 3 * 3 ^ (i + 2) := by ring
      omega

private lemma commaNumber?_three_eq_spec_two_mul_pow_sub {k r : ℕ} (hk : 3 ≤ k) (hr1 : 1 ≤ r)
    (hr8 : r ≤ 8) :
    commaNumber? 3 (2 * 3 ^ k - r) = baseThreeCommaNumberSpec (2 * 3 ^ k - r) := by
  have h27 : 27 ≤ 3 ^ k := three_pow_ge_twenty_seven hk
  have hmod : 3 ^ k % 3 = 0 := three_pow_mod_three (by omega)
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 2 := ⟨k - 2, by omega⟩
  have h9 : 9 ≤ 3 ^ (i + 2) := three_pow_ge_nine (by omega)
  rw [commaNumber?_three_two_mul_pow_sub hk hr1 hr8]
  rcases show r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 by omega with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only
  · rw [show 2 * 3 ^ (i + 2) - 1 = 2 * 3 ^ (i + 2) - 7 + 3 * 2 by omega]
    exact (baseThreeCommaNumberSpec_one_twos_digit_two i (j := 2) (by omega)).symm
  · exact (baseThreeCommaNumberSpec_one_twos_one (i := i + 1) (by omega)).symm
  · have hlo : 3 ^ (i + 2) ≤ 2 * 3 ^ (i + 2) - 3 := by omega
    have hhi : 2 * 3 ^ (i + 2) - 3 < 2 * 3 ^ (i + 2) := by omega
    obtain ⟨q, hq⟩ : ∃ q, 2 * 3 ^ (i + 2) = 3 * q := ⟨2 * (3 ^ (i + 2) / 3), by omega⟩
    have hm0 : (2 * 3 ^ (i + 2) - 3) % 3 = 0 := by
      rw [hq, show 3 * q - 3 = 3 * (q - 1) by omega]; exact Nat.mul_mod_right 3 _
    have hcp : commaPair 3 (2 * 3 ^ (i + 2) - 3) (2 * 3 ^ (i + 2) - 3) = 1 := by
      rw [commaPair_def, leadingDigit_three_of_one_band hlo hhi, hm0]
    have hspec := baseThreeCommaNumberSpec_of_one_band_interior (k := i + 2) hk hlo hhi
      (by omega) (by omega) (by omega) (by omega)
    rw [hcp] at hspec; exact hspec.symm
  · rw [show 2 * 3 ^ (i + 2) - 4 = 2 * 3 ^ (i + 2) - 7 + 3 * 1 by omega]
    exact (baseThreeCommaNumberSpec_one_twos_digit_two i (j := 1) (by omega)).symm
  · have hlo : 3 ^ (i + 2) ≤ 2 * 3 ^ (i + 2) - 5 := by omega
    have hhi : 2 * 3 ^ (i + 2) - 5 < 2 * 3 ^ (i + 2) := by omega
    obtain ⟨q, hq⟩ : ∃ q, 2 * 3 ^ (i + 2) = 3 * q := ⟨2 * (3 ^ (i + 2) / 3), by omega⟩
    have hm1 : (2 * 3 ^ (i + 2) - 5) % 3 = 1 := by
      rw [hq, show 3 * q - 5 = 3 * (q - 2) + 1 by omega]; omega
    have hcp : commaPair 3 (2 * 3 ^ (i + 2) - 5) (2 * 3 ^ (i + 2) - 5) = 4 := by
      rw [commaPair_def, leadingDigit_three_of_one_band hlo hhi, hm1]
    have hspec := baseThreeCommaNumberSpec_of_one_band_interior (k := i + 2) hk hlo hhi
      (by omega) (by omega) (by omega) (by omega)
    rw [hcp] at hspec; exact hspec.symm
  · have hlo : 3 ^ (i + 2) ≤ 2 * 3 ^ (i + 2) - 6 := by omega
    have hhi : 2 * 3 ^ (i + 2) - 6 < 2 * 3 ^ (i + 2) := by omega
    obtain ⟨q, hq⟩ : ∃ q, 2 * 3 ^ (i + 2) = 3 * q := ⟨2 * (3 ^ (i + 2) / 3), by omega⟩
    have hm0 : (2 * 3 ^ (i + 2) - 6) % 3 = 0 := by
      rw [hq, show 3 * q - 6 = 3 * (q - 2) by omega]; exact Nat.mul_mod_right 3 _
    have hcp : commaPair 3 (2 * 3 ^ (i + 2) - 6) (2 * 3 ^ (i + 2) - 6) = 1 := by
      rw [commaPair_def, leadingDigit_three_of_one_band hlo hhi, hm0]
    have hspec := baseThreeCommaNumberSpec_of_one_band_interior (k := i + 2) hk hlo hhi
      (by omega) (by omega) (by omega) (by omega)
    rw [hcp] at hspec; exact hspec.symm
  · exact (baseThreeCommaNumberSpec_one_twos_digit_two i (j := 0) (by omega)).symm
  · have hlo : 3 ^ (i + 2) ≤ 2 * 3 ^ (i + 2) - 8 := by omega
    have hhi : 2 * 3 ^ (i + 2) - 8 < 2 * 3 ^ (i + 2) := by omega
    obtain ⟨q, hq⟩ : ∃ q, 2 * 3 ^ (i + 2) = 3 * q := ⟨2 * (3 ^ (i + 2) / 3), by omega⟩
    have hm1 : (2 * 3 ^ (i + 2) - 8) % 3 = 1 := by
      rw [hq, show 3 * q - 8 = 3 * (q - 3) + 1 by omega]; omega
    have hcp : commaPair 3 (2 * 3 ^ (i + 2) - 8) (2 * 3 ^ (i + 2) - 8) = 4 := by
      rw [commaPair_def, leadingDigit_three_of_one_band hlo hhi, hm1]
    have hspec := baseThreeCommaNumberSpec_of_one_band_interior (k := i + 2) hk hlo hhi
      (by omega) (by omega) (by omega) (by omega)
    rw [hcp] at hspec; exact hspec.symm

private lemma commaNumber?_three_eq_spec_pow_succ_sub {k r : ℕ} (hk : 3 ≤ k) (hr1 : 1 ≤ r)
    (hr8 : r ≤ 8) :
    commaNumber? 3 (3 ^ (k + 1) - r) = baseThreeCommaNumberSpec (3 ^ (k + 1) - r) := by
  have h27 : 27 ≤ 3 ^ k := three_pow_ge_twenty_seven hk
  have h31 : 3 ^ (k + 1) = 3 * 3 ^ k := by ring
  have hmod : (3 * 3 ^ k) % 3 = 0 := Nat.mul_mod_right 3 _
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 2 := ⟨k - 2, by omega⟩
  have h9 : 9 ≤ 3 ^ (i + 2) := three_pow_ge_nine (by omega)
  rw [commaNumber?_three_pow_succ_sub hk hr1 hr8]
  rcases show r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 by omega with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only
  · have hrew : 3 ^ (i + 2 + 1) - 1 = 3 ^ ((i + 1) + 2) - 7 + 3 * 2 := by
      have : 9 ≤ 3 ^ ((i + 1) + 2) := three_pow_ge_nine (by omega)
      have : i + 2 + 1 = (i + 1) + 2 := by omega
      rw [this]; omega
    rw [hrew]; exact (baseThreeCommaNumberSpec_twos_digit_two (Or.inl ⟨by omega, by omega⟩)).symm
  · have hrew : 3 ^ (i + 2 + 1) - 2 = 3 ^ ((i + 2) + 1) - 2 := by
      have : i + 2 + 1 = (i + 2) + 1 := by omega
      rw [this]
    rw [hrew]; exact (baseThreeCommaNumberSpec_twos_one (i + 2)).symm
  · have hlo : 2 * 3 ^ (i + 2) ≤ 3 ^ (i + 2 + 1) - 3 := by omega
    have hhi : 3 ^ (i + 2 + 1) - 3 < 3 ^ (i + 2 + 1) := by omega
    obtain ⟨q, hq⟩ : ∃ q, 3 ^ (i + 2 + 1) = 3 * q := ⟨3 ^ (i + 2), by rw [h31]⟩
    have hm0 : (3 ^ (i + 2 + 1) - 3) % 3 = 0 := by
      rw [hq, show 3 * q - 3 = 3 * (q - 1) by omega]; exact Nat.mul_mod_right 3 _
    have hcp : commaPair 3 (3 ^ (i + 2 + 1) - 3) (3 ^ (i + 2 + 1) - 3) = 2 := by
      rw [commaPair_def, leadingDigit_three_of_two_band hlo hhi, hm0]
    have hspec := baseThreeCommaNumberSpec_of_two_band_interior (k := i + 2) hk hlo hhi
      (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [hcp] at hspec; exact hspec.symm
  · have hrew : 3 ^ (i + 2 + 1) - 4 = 3 ^ ((i + 1) + 2) - 7 + 3 * 1 := by
      have : 9 ≤ 3 ^ ((i + 1) + 2) := three_pow_ge_nine (by omega)
      have : i + 2 + 1 = (i + 1) + 2 := by omega
      rw [this]; omega
    rw [hrew]; exact (baseThreeCommaNumberSpec_twos_digit_two (Or.inl ⟨by omega, by omega⟩)).symm
  · have hrew : 3 ^ (i + 2 + 1) - 5 = 3 ^ ((i + 1) + 2) - 5 := by
      have : i + 2 + 1 = (i + 1) + 2 := by omega
      rw [this]
    rw [hrew]; exact (baseThreeCommaNumberSpec_landmine (i + 1)).symm
  · have hlo : 2 * 3 ^ (i + 2) ≤ 3 ^ (i + 2 + 1) - 6 := by omega
    have hhi : 3 ^ (i + 2 + 1) - 6 < 3 ^ (i + 2 + 1) := by omega
    obtain ⟨q, hq⟩ : ∃ q, 3 ^ (i + 2 + 1) = 3 * q := ⟨3 ^ (i + 2), by rw [h31]⟩
    have hm0 : (3 ^ (i + 2 + 1) - 6) % 3 = 0 := by
      rw [hq, show 3 * q - 6 = 3 * (q - 2) by omega]; exact Nat.mul_mod_right 3 _
    have hcp : commaPair 3 (3 ^ (i + 2 + 1) - 6) (3 ^ (i + 2 + 1) - 6) = 2 := by
      rw [commaPair_def, leadingDigit_three_of_two_band hlo hhi, hm0]
    have hspec := baseThreeCommaNumberSpec_of_two_band_interior (k := i + 2) hk hlo hhi
      (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [hcp] at hspec; exact hspec.symm
  · have hrew : 3 ^ (i + 2 + 1) - 7 = 3 ^ ((i + 1) + 2) - 7 + 3 * 0 := by
      have : 9 ≤ 3 ^ ((i + 1) + 2) := three_pow_ge_nine (by omega)
      have : i + 2 + 1 = (i + 1) + 2 := by omega
      rw [this]; omega
    rw [hrew]; exact (baseThreeCommaNumberSpec_twos_digit_two (Or.inl ⟨by omega, by omega⟩)).symm
  · have hlo : 2 * 3 ^ (i + 2) ≤ 3 ^ (i + 2 + 1) - 8 := by omega
    have hhi : 3 ^ (i + 2 + 1) - 8 < 3 ^ (i + 2 + 1) := by omega
    obtain ⟨q, hq⟩ : ∃ q, 3 ^ (i + 2 + 1) = 3 * q := ⟨3 ^ (i + 2), by rw [h31]⟩
    have hm1 : (3 ^ (i + 2 + 1) - 8) % 3 = 1 := by
      rw [hq, show 3 * q - 8 = 3 * (q - 3) + 1 by omega]; omega
    have hcp : commaPair 3 (3 ^ (i + 2 + 1) - 8) (3 ^ (i + 2 + 1) - 8) = 5 := by
      rw [commaPair_def, leadingDigit_three_of_two_band hlo hhi, hm1]
    have hspec := baseThreeCommaNumberSpec_of_two_band_interior (k := i + 2) hk hlo hhi
      (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [hcp] at hspec; exact hspec.symm

private lemma commaNumber?_three_eq_spec_lt_twenty_seven :
    ∀ n ∈ Finset.Ico 1 27, commaNumber? 3 n = baseThreeCommaNumberSpec n := by
  simp only [baseThreeCommaNumberSpec_eq_aux]; decide

/-- **Unconditional proof of Conjecture 9.2 (`\label{ConjB3.1}`, Table 1 `\label{Tab1}`)**:
for every positive integer `n ≥ 1`, `commaNumber? 3 n` equals `baseThreeCommaNumberSpec n`. -/
theorem commaNumber?_three_eq_spec :
    ∀ n ≥ 1, commaNumber? 3 n = baseThreeCommaNumberSpec n := by
  intro n hn
  rcases lt_or_ge n 27 with hlt | hge
  · exact commaNumber?_three_eq_spec_lt_twenty_seven n (Finset.mem_Ico.mpr ⟨hn, hlt⟩)
  · set k := Nat.log 3 n
    have hk : 3 ≤ k := (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr (by simpa using hge)
    have hlo : 3 ^ k ≤ n := Nat.pow_log_le_self 3 (by omega)
    have hhi : n < 3 ^ (k + 1) := (Nat.log_lt_iff_lt_pow (by omega) (by omega)).mp (lt_add_one k)
    rcases lt_or_ge n (2 * 3 ^ k) with h1 | h2
    · rcases le_or_gt (n + 9) (2 * 3 ^ k) with hin | _
      · rw [commaNumber?_three_of_one_band_interior hlo (by omega),
          baseThreeCommaNumberSpec_of_one_band_interior hk hlo (by omega)
            (by omega) (by omega) (by omega) (by omega)]
      · set r := 2 * 3 ^ k - n
        have hneq : n = 2 * 3 ^ k - r := by omega
        rw [hneq]
        exact commaNumber?_three_eq_spec_two_mul_pow_sub hk (by omega) (by omega)
    · rcases le_or_gt (n + 9) (3 ^ (k + 1)) with hin | _
      · rw [commaNumber?_three_of_two_band_interior h2 (by omega),
          baseThreeCommaNumberSpec_of_two_band_interior hk h2 (by omega)
            (by omega) (by omega) (by omega) (by omega) (by omega)]
      · set r := 3 ^ (k + 1) - n
        have hneq : n = 3 ^ (k + 1) - r := by omega
        rw [hneq]
        exact commaNumber?_three_eq_spec_pow_succ_sub hk (by omega) (by omega)

/-- Explicit base-`3` comma-successor formula for all `n ≥ 1`. -/
theorem commaSuccessor?_three_eq_spec :
    ∀ n ≥ 1, commaSuccessor? 3 n = (baseThreeCommaNumberSpec n).map (n + ·) := by
  intro n hn
  rw [← commaNumber?_three_eq_spec n hn]
  rcases h : commaSuccessor? 3 n with _ | k'
  · rw [commaNumber?_eq_none_iff.mpr h, Option.map_none]
  · have hchild : IsCommaChild 3 n k' := (commaSuccessor?_eq_some_iff.mp h).isCommaChild
    have hlt : n < k' := lt_of_isCommaChild (by omega) hchild
    have hcn : commaNumber? 3 n = some (k' - n) := commaNumber?_eq_some_iff.mpr ⟨k', h, rfl⟩
    rw [hcn, Option.map_some]
    exact congrArg some (by omega)

/-- Explicit base-`3` comma-sequence recurrence `\eqref{EqB3.2}` for all `s ≥ 1`. -/
theorem commaSeq?_three_succ :
    ∀ s ≥ 1, ∀ m, commaSeq? 3 s (m + 1) =
      (commaSeq? 3 s m).bind (fun a ↦ (baseThreeCommaNumberSpec a).map (a + ·)) := by
  intro s hs m
  rw [commaSeq?_succ]
  rcases h : commaSeq? 3 s m with _ | a
  · rfl
  · simp only [Option.bind_some]
    exact commaSuccessor?_three_eq_spec a (one_le_of_commaSeq?_eq_some hs h)

/-- Prefix table `\eqref{ttt}` (`OEIS A367609`) of integer-encoded base-`3` comma-numbers for
`1 ≤ n ≤ 12` (in decimal: `4, 7, 1, -1, 7, 2, 4, 7, 1, 4, 8, 1`, corresponding in ternary to
`11, 21, 1, -1, 21, 2, 11, 21, 1, 11, 22, 1`). -/
theorem commaNumberInt_three_prefix :
    (List.range' 1 12).map (commaNumberInt 3) = [4, 7, 1, -1, 7, 2, 4, 7, 1, 4, 8, 1] := by
  decide

end Papers.arxiv_2401_14346
