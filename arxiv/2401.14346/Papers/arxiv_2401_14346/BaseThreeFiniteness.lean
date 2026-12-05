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

public import Papers.arxiv_2401_14346.BaseThreeCommaNumbers

/-!
# Finiteness of Base-3 Comma Sequences

This module formalizes the second half of Section 9 of É. Angelini,
M. S. Branicky, G. Resta, N. J. A. Sloane, and D. W. Wilson, *The Comma Sequence: A Simple Sequence
With Bizarre Properties* (`arXiv:2401.14346`), proving Theorem 9.1: every base-`3`
comma sequence terminates and `commaSuccessorGraph 3` contains no infinite directed path.

## Main declarations

- `commaSeq?_three_step_of_commaNumber?`, `commaSeq?_three_stop_of_commaNumber?`: single-step
  advancement and termination lemmas for base-`3` comma sequences.
- `commaSeq?_three_mul_three_of_leadingDigit_one`,
  `commaSeq?_three_mul_three_of_leadingDigit_two`: periodic three-step `+12` and `+15` laws inside
  constant-leading-digit regimes.
- `commaSeq?_three_boundary_entry`: entry theorem showing that every comma sequence starting in
  `[3 ^ (k - 1), 3 ^ k)` (`k ≥ 3`) either terminates at `3 ^ k - 5` or visits `3 ^ k + u` with
  `u ∈ {0, 2, 3, 6}`.
- `commaSeq?_three_trans_mod0_zero` through `commaSeq?_three_trans_mod3_six`: all `16` block
  transitions of Figure 2 across powers of `3`.
- `commaSeq?_three_three_pow_thirteen_add_three_trajectory`: Section 9 example trajectory from
  `3 ^ 13 + 3` through `3 ^ 14 + 2`, `3 ^ 15 + 6`, `3 ^ 16 + 6`, `3 ^ 17 + 6`, and `3 ^ 18` to
  termination at `3 ^ 19 - 5`.
- `forall_exists_commaSeq?_three_eq_none`,
  `not_exists_infinitePath_commaSuccessorGraph_three`: Theorem 9.1, proving
  universal termination of base-`3` comma sequences and absence of infinite paths in
  `commaSuccessorGraph 3`.

## Source correspondence

- `\label{Fig2}`: `commaSeq?_three_boundary_entry`, `commaSeq?_three_trans_mod0_zero`–
  `commaSeq?_three_trans_mod3_six`, `commaSeq?_three_three_pow_thirteen_add_three_trajectory`.
- `\label{ThGR}`: `commaSeq?_three_boundary_state_terminates`,
  `commaSeq?_three_lt_twenty_seven_terminates`, `forall_exists_commaSeq?_three_eq_none`,
  `not_exists_infinitePath_commaSuccessorGraph_three`.
-/

@[expose] public section

namespace Papers.arxiv_2401_14346

open Finset

/-! ### Period-3 comma-number patterns and boundary entry -/

/-- If `commaSeq? 3 s n = some x` (`x ≥ 1`) and `commaNumber? 3 x = some c`, then
`commaSeq? 3 s (n + 1) = some (x + c)`. -/
theorem commaSeq?_three_step_of_commaNumber? {s n x c : ℕ} (hx : 1 ≤ x)
    (hseq : commaSeq? 3 s n = some x) (hcn : commaNumber? 3 x = some c) :
    commaSeq? 3 s (n + 1) = some (x + c) := by
  have hsucc : commaSuccessor? 3 x = some (x + c) := by
    rw [commaSuccessor?_three_eq_spec x hx, ← commaNumber?_three_eq_spec x hx, hcn, Option.map_some]
  rw [commaSeq?_succ, hseq]; exact hsucc

/-- If `commaSeq? 3 s n = some x` (`x ≥ 1`) and `commaNumber? 3 x = none`, then
`commaSeq? 3 s (n + 1) = none`. -/
theorem commaSeq?_three_stop_of_commaNumber? {s n x : ℕ} (hx : 1 ≤ x)
    (hseq : commaSeq? 3 s n = some x) (hcn : commaNumber? 3 x = none) :
    commaSeq? 3 s (n + 1) = none := by
  have hsucc : commaSuccessor? 3 x = none := by
    rw [commaSuccessor?_three_eq_spec x hx, ← commaNumber?_three_eq_spec x hx, hcn, Option.map_none]
  rw [commaSeq?_succ, hseq]; exact hsucc

/-- Single interior step in the leading-digit-`1` band `[3 ^ k, 2 * 3 ^ k - 9]`. -/
theorem step_one_int {s n k x : ℕ} (c : ℕ) (hlo : 3 ^ k ≤ x) (hhi : x + 8 < 2 * 3 ^ k)
    (hc : (x % 3) * 3 + 1 = c) (hseq : commaSeq? 3 s n = some x) :
    commaSeq? 3 s (n + 1) = some (x + c) := by
  have hkpos : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by omega)
  refine commaSeq?_three_step_of_commaNumber? (by omega) hseq ?_
  rw [commaNumber?_three_of_one_band_interior hlo hhi, commaPair_def,
    leadingDigit_three_of_one_band hlo (by omega), hc]

/-- Single interior step in the leading-digit-`2` band `[2 * 3 ^ k, 3 ^ (k + 1) - 9]`. -/
theorem step_two_int {s n k x : ℕ} (c : ℕ) (hlo : 2 * 3 ^ k ≤ x) (hhi : x + 8 < 3 ^ (k + 1))
    (hc : (x % 3) * 3 + 2 = c) (hseq : commaSeq? 3 s n = some x) :
    commaSeq? 3 s (n + 1) = some (x + c) := by
  have hkpos : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by omega)
  refine commaSeq?_three_step_of_commaNumber? (by omega) hseq ?_
  rw [commaNumber?_three_of_two_band_interior hlo hhi, commaPair_def,
    leadingDigit_three_of_two_band hlo (by omega), hc]

/-- Single step at a top-of-one-band point `2 * 3 ^ k - r` (`1 ≤ r ≤ 8`, `k ≥ 3`). -/
theorem step_two_mul_sub {s n k r c : ℕ} (hk : 3 ≤ k) (hr1 : 1 ≤ r) (hr8 : r ≤ 8)
    (hcn : commaNumber? 3 (2 * 3 ^ k - r) = some c)
    (hseq : commaSeq? 3 s n = some (2 * 3 ^ k - r)) :
    commaSeq? 3 s (n + 1) = some (2 * 3 ^ k - r + c) := by
  have h27 : 27 ≤ 3 ^ k := three_pow_ge_twenty_seven hk
  exact commaSeq?_three_step_of_commaNumber? (by omega) hseq hcn

/-- Single step at a top-of-two-band point `3 ^ (k + 1) - r` (`1 ≤ r ≤ 8`, `k ≥ 3`). -/
theorem step_pow_sub {s n k r c : ℕ} (hk : 3 ≤ k) (hr1 : 1 ≤ r) (hr8 : r ≤ 8)
    (hcn : commaNumber? 3 (3 ^ (k + 1) - r) = some c)
    (hseq : commaSeq? 3 s n = some (3 ^ (k + 1) - r)) :
    commaSeq? 3 s (n + 1) = some (3 ^ (k + 1) - r + c) := by
  have h27 : 27 ≤ 3 ^ k := three_pow_ge_twenty_seven hk
  have h31 : 3 ^ (k + 1) = 3 * 3 ^ k := by ring
  exact commaSeq?_three_step_of_commaNumber? (by omega) hseq hcn

/-- In the leading-digit-`1` interior `3 ^ k ≤ x` and `x + 12 ≤ 2 * 3 ^ k - 9`, three steps of
`commaSeq? 3` advance by `1 + 4 + 7 = 12`. -/
theorem commaSeq?_three_step_three_of_leadingDigit_one {k x : ℕ} (hlo : 3 ^ k ≤ x)
    (hhi : x + 12 ≤ 2 * 3 ^ k - 9) : commaSeq? 3 x 3 = some (x + 12) := by
  have hkpos : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by omega)
  have hmod : x % 3 < 3 := Nat.mod_lt x (by omega)
  interval_cases hxm : x % 3
  · have h1 := step_one_int (k := k) 1 hlo (by omega) (by omega) (commaSeq?_zero 3 x)
    have h2 := step_one_int (k := k) 4 (by omega) (by omega) (by omega) h1
    have h3 := step_one_int (k := k) 7 (by omega) (by omega) (by omega) h2
    simpa [add_assoc] using h3
  · have h1 := step_one_int (k := k) 4 hlo (by omega) (by omega) (commaSeq?_zero 3 x)
    have h2 := step_one_int (k := k) 7 (by omega) (by omega) (by omega) h1
    have h3 := step_one_int (k := k) 1 (by omega) (by omega) (by omega) h2
    simpa [add_assoc] using h3
  · have h1 := step_one_int (k := k) 7 hlo (by omega) (by omega) (commaSeq?_zero 3 x)
    have h2 := step_one_int (k := k) 1 (by omega) (by omega) (by omega) h1
    have h3 := step_one_int (k := k) 4 (by omega) (by omega) (by omega) h2
    simpa [add_assoc] using h3

/-- Iterated leading-digit-`1` jump: `3 * m` steps add `12 * m` while staying `≤ 2 * 3 ^ k - 9`. -/
theorem commaSeq?_three_mul_three_of_leadingDigit_one {k x : ℕ} (m : ℕ) (hlo : 3 ^ k ≤ x)
    (hhi : x + 12 * m ≤ 2 * 3 ^ k - 9) : commaSeq? 3 x (3 * m) = some (x + 12 * m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hprev := ih (by omega)
    rw [show 3 * (m + 1) = 3 * m + 3 by ring, commaSeq?_add hprev 3]
    have hstep := commaSeq?_three_step_three_of_leadingDigit_one (k := k) (x := x + 12 * m)
      (by omega) (by omega)
    simpa [show x + 12 * m + 12 = x + 12 * (m + 1) by ring] using hstep

/-- In the leading-digit-`2` interior `2 * 3 ^ k ≤ x` and `x + 15 ≤ 3 ^ (k + 1) - 9`, three steps of
`commaSeq? 3` advance by `2 + 8 + 5 = 15`. -/
theorem commaSeq?_three_step_three_of_leadingDigit_two {k x : ℕ} (hlo : 2 * 3 ^ k ≤ x)
    (hhi : x + 15 ≤ 3 ^ (k + 1) - 9) : commaSeq? 3 x 3 = some (x + 15) := by
  have hkpos : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by omega)
  have hmod : x % 3 < 3 := Nat.mod_lt x (by omega)
  interval_cases hxm : x % 3
  · have h1 := step_two_int (k := k) 2 hlo (by omega) (by omega) (commaSeq?_zero 3 x)
    have h2 := step_two_int (k := k) 8 (by omega) (by omega) (by omega) h1
    have h3 := step_two_int (k := k) 5 (by omega) (by omega) (by omega) h2
    simpa [add_assoc] using h3
  · have h1 := step_two_int (k := k) 5 hlo (by omega) (by omega) (commaSeq?_zero 3 x)
    have h2 := step_two_int (k := k) 2 (by omega) (by omega) (by omega) h1
    have h3 := step_two_int (k := k) 8 (by omega) (by omega) (by omega) h2
    simpa [add_assoc] using h3
  · have h1 := step_two_int (k := k) 8 hlo (by omega) (by omega) (commaSeq?_zero 3 x)
    have h2 := step_two_int (k := k) 5 (by omega) (by omega) (by omega) h1
    have h3 := step_two_int (k := k) 2 (by omega) (by omega) (by omega) h2
    simpa [add_assoc] using h3

/-- Iterated leading-digit-`2` jump: `3 * m` steps add `15 * m` while staying
`≤ 3 ^ (k + 1) - 9`. -/
theorem commaSeq?_three_mul_three_of_leadingDigit_two {k x : ℕ} (m : ℕ) (hlo : 2 * 3 ^ k ≤ x)
    (hhi : x + 15 * m ≤ 3 ^ (k + 1) - 9) : commaSeq? 3 x (3 * m) = some (x + 15 * m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hprev := ih (by omega)
    rw [show 3 * (m + 1) = 3 * m + 3 by ring, commaSeq?_add hprev 3]
    have hstep := commaSeq?_three_step_three_of_leadingDigit_two (k := k) (x := x + 15 * m)
      (by omega) (by omega)
    simpa [show x + 15 * m + 15 = x + 15 * (m + 1) by ring] using hstep

private lemma add_le_of_commaSeq?_eq_some {s n y : ℕ} (hy : commaSeq? 3 s n = some y) :
    s + n ≤ y := by
  induction n generalizing y with
  | zero =>
    simp only [commaSeq?_zero, Option.some.injEq] at hy
    omega
  | succ n ih =>
    rw [commaSeq?_succ] at hy
    rcases hprev : commaSeq? 3 s n with _ | x
    · rw [hprev] at hy; simp at hy
    · rw [hprev, Option.bind_some] at hy
      have hchild : IsCommaChild 3 x y := (commaSuccessor?_eq_some_iff.mp hy).isCommaChild
      have hlt : x < y := lt_of_isCommaChild (by omega) hchild
      have hle := ih hprev
      omega

/-- **Boundary-entry lemma**: for every `k ≥ 3` and every `x` with `3 ^ (k - 1) ≤ x < 3 ^ k`,
the base-`3` comma sequence starting at `x` either terminates at the landmine `3 ^ k - 5` or enters
`3 ^ k + u` for some `u ∈ ({0, 2, 3, 6} : Finset ℕ)`. -/
theorem commaSeq?_three_boundary_entry {k x : ℕ} (hk : 3 ≤ k) (hlo : 3 ^ (k - 1) ≤ x)
    (hhi : x < 3 ^ k) :
    (∃ n, commaSeq? 3 x n = some (3 ^ k - 5) ∧ commaSeq? 3 x (n + 1) = none) ∨
      (∃ n, ∃ u ∈ ({0, 2, 3, 6} : Finset ℕ), commaSeq? 3 x n = some (3 ^ k + u)) := by
  classical
  have hx1 : 1 ≤ x := (Nat.one_le_pow (k - 1) 3 (by omega)).trans hlo
  have hex : ∃ n, ¬ ∃ y < 3 ^ k, commaSeq? 3 x n = some y := by
    refine ⟨3 ^ k, ?_⟩
    rintro ⟨y, hyk, hy⟩
    have hle := add_le_of_commaSeq?_eq_some hy
    omega
  let n := Nat.find hex
  have hn_spec : ¬ ∃ y < 3 ^ k, commaSeq? 3 x n = some y := Nat.find_spec hex
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    rw [hn0] at hn_spec
    exact hn_spec ⟨x, hhi, rfl⟩
  obtain ⟨m, hm_eq⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm_ex : ∃ y < 3 ^ k, commaSeq? 3 x m = some y := by
    by_contra hno
    exact Nat.find_min hex (by omega : m < n) hno
  obtain ⟨y, hyk, hy_seq⟩ := hm_ex
  have hxy : x ≤ y := by
    have := add_le_of_commaSeq?_eq_some hy_seq; omega
  have hy1 : 1 ≤ y := hx1.trans hxy
  rcases hsucc : commaSuccessor? 3 y with _ | z
  · left
    have hnext_none : commaSeq? 3 x (m + 1) = none := by rw [commaSeq?_succ, hy_seq]; exact hsucc
    have hcn_none : commaNumber? 3 y = none := commaNumber?_eq_none_iff.mpr hsucc
    rw [commaNumber?_three_eq_spec y hy1, baseThreeCommaNumberSpec_def] at hcn_none
    split_ifs at hcn_none with hmine
    rcases hmine with ⟨i, _, rfl⟩
    have hmine_lo : 3 ^ (k - 1) ≤ 3 ^ (i + 2) - 5 := hlo.trans hxy
    have hi2_eq : i + 2 = k := by
      rcases lt_trichotomy (i + 2) k with hlt | heq | hgt
      · have hprev : 3 ^ (i + 2) ≤ 3 ^ (k - 1) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have := three_pow_ge_nine (show 2 ≤ i + 2 by omega); omega
      · exact heq
      · have hstep : 3 ^ (k + 1) ≤ 3 ^ (i + 2) := Nat.pow_le_pow_right (by omega) hgt
        have h31 : 3 ^ (k + 1) = 3 * 3 ^ k := by ring
        have := three_pow_ge_twenty_seven hk; omega
    rw [hi2_eq] at hy_seq
    exact ⟨m, hy_seq, hnext_none⟩
  · right
    have hnext_some : commaSeq? 3 x (m + 1) = some z := by
      rw [commaSeq?_succ, hy_seq]; exact hsucc
    have hzk : 3 ^ k ≤ z := by
      by_contra hlt; apply hn_spec; rw [hm_eq]; exact ⟨z, by omega, hnext_some⟩
    have hchild : IsCommaChild 3 y z := (commaSuccessor?_eq_some_iff.mp hsucc).isCommaChild
    have hcp1 : 1 ≤ commaPair 3 y z := one_le_commaPair (by omega) hchild.2.1 y
    have hcp8 : commaPair 3 y z ≤ 8 := commaPair_le_sq_sub_one (by omega) y z
    have hzy : z = y + commaPair 3 y z := hchild.2.2
    obtain ⟨r, hr1, hr8, hy_eq⟩ : ∃ r, 1 ≤ r ∧ r ≤ 8 ∧ y = 3 ^ k - r :=
      ⟨3 ^ k - y, by omega, by omega, by omega⟩
    have hcn : commaNumber? 3 y = some (z - y) := commaNumber?_eq_some_iff.mpr ⟨z, hsucc, rfl⟩
    rcases eq_or_lt_of_le hk with rfl | hk4
    · interval_cases r
      · have hval : commaNumber? 3 y = some 7 := by rw [hy_eq]; decide
        rw [hval, Option.some.injEq] at hcn
        exact ⟨m + 1, 6, by simp, by rw [hnext_some]; congr 1; omega⟩
      · have hval : commaNumber? 3 y = some 4 := by rw [hy_eq]; decide
        rw [hval, Option.some.injEq] at hcn
        exact ⟨m + 1, 2, by simp, by rw [hnext_some]; congr 1; omega⟩
      · have hval : commaNumber? 3 y = some 2 := by rw [hy_eq]; decide
        rw [hval, Option.some.injEq] at hcn; omega
      · have hval : commaNumber? 3 y = some 7 := by rw [hy_eq]; decide
        rw [hval, Option.some.injEq] at hcn
        exact ⟨m + 1, 3, by simp, by rw [hnext_some]; congr 1; omega⟩
      · have hval : commaNumber? 3 y = none := by rw [hy_eq]; decide
        rw [hval] at hcn; simp at hcn
      · have hval : commaNumber? 3 y = some 2 := by rw [hy_eq]; decide
        rw [hval, Option.some.injEq] at hcn; omega
      · have hval : commaNumber? 3 y = some 7 := by rw [hy_eq]; decide
        rw [hval, Option.some.injEq] at hcn
        exact ⟨m + 1, 0, by simp, by rw [hnext_some]; congr 1; omega⟩
      · have hval : commaNumber? 3 y = some 5 := by rw [hy_eq]; decide
        rw [hval, Option.some.injEq] at hcn; omega
    · obtain ⟨km, rfl⟩ : ∃ km, k = km + 1 := ⟨k - 1, by omega⟩
      have hkm3 : 3 ≤ km := by omega
      have h27 : 27 ≤ 3 ^ km := three_pow_ge_twenty_seven hkm3
      have h31 : 3 ^ (km + 1) = 3 * 3 ^ km := by ring
      have hval := commaNumber?_three_pow_succ_sub hkm3 hr1 hr8
      rw [← hy_eq] at hval
      rw [hval] at hcn
      interval_cases r <;> simp only [Option.some.injEq] at hcn <;> try omega
      · exact ⟨m + 1, 6, by simp, by rw [hnext_some]; congr 1; omega⟩
      · exact ⟨m + 1, 2, by simp, by rw [hnext_some]; congr 1; omega⟩
      · exact ⟨m + 1, 3, by simp, by rw [hnext_some]; congr 1; omega⟩
      · simp at hcn
      · exact ⟨m + 1, 0, by simp, by rw [hnext_some]; congr 1; omega⟩

/-! ### All 16 transition rules of Figure 2 -/

private lemma three_pow_four_mul_add_three_mod_sixty (h : ℕ) :
    3 ^ (4 * h + 3) % 60 = 27 := by
  induction h with
  | zero => decide
  | succ h ih =>
    have hrew : 3 ^ (4 * (h + 1) + 3) = 81 * 3 ^ (4 * h + 3) := by
      rw [show 4 * (h + 1) + 3 = (4 * h + 3) + 4 by ring, pow_add]; ring
    rw [hrew, Nat.mul_mod, ih]

private lemma three_pow_four_mul_mod_sixty {h : ℕ} (hh : 1 ≤ h) :
    3 ^ (4 * h) % 60 = 21 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hh
  have hrew : 3 ^ (4 * (1 + m)) = 3 * 3 ^ (4 * m + 3) := by
    rw [show 4 * (1 + m) = (4 * m + 3) + 1 by ring, pow_succ']
  rw [hrew, Nat.mul_mod, three_pow_four_mul_add_three_mod_sixty]

private lemma three_pow_four_mul_add_one_mod_sixty {h : ℕ} (hh : 1 ≤ h) :
    3 ^ (4 * h + 1) % 60 = 3 := by
  have hrew : 3 ^ (4 * h + 1) = 3 * 3 ^ (4 * h) := by rw [pow_succ']
  rw [hrew, Nat.mul_mod, three_pow_four_mul_mod_sixty hh]

private lemma three_pow_four_mul_add_two_mod_sixty {h : ℕ} (hh : 1 ≤ h) :
    3 ^ (4 * h + 2) % 60 = 9 := by
  have hrew : 3 ^ (4 * h + 2) = 3 * 3 ^ (4 * h + 1) := by rw [pow_succ']
  rw [hrew, Nat.mul_mod, three_pow_four_mul_add_one_mod_sixty hh]

private lemma phase1_even_zero {k : ℕ} (hk : 3 ≤ k) (hmod : 3 ^ k % 12 = 9) :
    ∃ n, commaSeq? 3 (3 ^ k) n = some (2 * 3 ^ k + 4) := by
  have h27 : 27 ≤ 3 ^ k := three_pow_ge_twenty_seven hk
  obtain ⟨q, hq⟩ : ∃ q, 12 * q + 9 = 3 ^ k := ⟨3 ^ k / 12, by omega⟩
  have hrun := commaSeq?_three_mul_three_of_leadingDigit_one (k := k) (x := 3 ^ k) q
    le_rfl (by omega)
  rw [show 3 ^ k + 12 * q = 2 * 3 ^ k - 9 by omega] at hrun
  have hm0 : (2 * 3 ^ k - 9) % 3 = 0 := by
    rw [← hq, show 2 * (12 * q + 9) - 9 = 3 * (8 * q + 3) by omega]
    exact Nat.mul_mod_right 3 _
  have h1 := step_one_int (k := k) 1 (by omega) (by omega) (by simp [hm0]) hrun
  rw [show 2 * 3 ^ k - 9 + 1 = 2 * 3 ^ k - 8 by omega] at h1
  have h2 := step_two_mul_sub hk (by omega) (by omega)
    (commaNumber?_three_two_mul_pow_sub (r := 8) hk (by omega) (by omega)) h1
  simp only at h2
  rw [show 2 * 3 ^ k - 8 + 4 = 2 * 3 ^ k - 4 by omega] at h2
  have h3 := step_two_mul_sub hk (by omega) (by omega)
    (commaNumber?_three_two_mul_pow_sub (r := 4) hk (by omega) (by omega)) h2
  exact ⟨3 * q + 3, by simpa [show 2 * 3 ^ k - 4 + 8 = 2 * 3 ^ k + 4 by omega] using h3⟩

/-- Phase-1 crossing from `3 ^ k + 2` to `2 * 3 ^ k + 1` when `3 ^ k ≡ 9 (mod 12)` (`k ≥ 3`). -/
theorem phase1_even_two {k : ℕ} (hk : 3 ≤ k) (hmod : 3 ^ k % 12 = 9) :
    ∃ n, commaSeq? 3 (3 ^ k + 2) n = some (2 * 3 ^ k + 1) := by
  have h27 : 27 ≤ 3 ^ k := three_pow_ge_twenty_seven hk
  obtain ⟨q, hq⟩ : ∃ q, 12 * q + 9 = 3 ^ k := ⟨3 ^ k / 12, by omega⟩
  have hrun := commaSeq?_three_mul_three_of_leadingDigit_one (k := k) (x := 3 ^ k + 2) (q - 1)
    (by omega) (by omega)
  rw [show 3 ^ k + 2 + 12 * (q - 1) = 2 * 3 ^ k - 19 by omega] at hrun
  have hm2 : (2 * 3 ^ k - 19) % 3 = 2 := by
    rw [← hq, show 2 * (12 * q + 9) - 19 = 3 * (8 * q - 1) + 2 by omega]; omega
  have h1 := step_one_int (k := k) 7 (by omega) (by omega) (by simp [hm2]) hrun
  have h2 := step_one_int (k := k) 1 (by omega) (by omega) (by simp [Nat.add_mod, hm2]) h1
  have h3 := step_one_int (k := k) 4 (by omega) (by omega) (by simp [Nat.add_mod, hm2]) h2
  rw [show 2 * 3 ^ k - 19 + 7 + 1 + 4 = 2 * 3 ^ k - 7 by omega] at h3
  have h4 := step_two_mul_sub hk (by omega) (by omega)
    (commaNumber?_three_two_mul_pow_sub (r := 7) hk (by omega) (by omega)) h3
  exact ⟨3 * (q - 1) + 4, by simpa [show 2 * 3 ^ k - 7 + 8 = 2 * 3 ^ k + 1 by omega] using h4⟩

/-- Phase-1 crossing from `3 ^ k + 3` to `2 * 3 ^ k + 7` when `3 ^ k ≡ 9 (mod 12)` (`k ≥ 3`). -/
theorem phase1_even_three {k : ℕ} (hk : 3 ≤ k) (hmod : 3 ^ k % 12 = 9) :
    ∃ n, commaSeq? 3 (3 ^ k + 3) n = some (2 * 3 ^ k + 7) := by
  have h27 : 27 ≤ 3 ^ k := three_pow_ge_twenty_seven hk
  obtain ⟨q, hq⟩ : ∃ q, 12 * q + 9 = 3 ^ k := ⟨3 ^ k / 12, by omega⟩
  have hrun := commaSeq?_three_mul_three_of_leadingDigit_one (k := k) (x := 3 ^ k + 3) (q - 1)
    (by omega) (by omega)
  rw [show 3 ^ k + 3 + 12 * (q - 1) = 2 * 3 ^ k - 18 by omega] at hrun
  have hm0 : (2 * 3 ^ k - 18) % 3 = 0 := by
    rw [← hq, show 2 * (12 * q + 9) - 18 = 3 * (8 * q) by omega]
    exact Nat.mul_mod_right 3 _
  have h1 := step_one_int (k := k) 1 (by omega) (by omega) (by simp [hm0]) hrun
  have h2 := step_one_int (k := k) 4 (by omega) (by omega) (by simp [Nat.add_mod, hm0]) h1
  have h3 := step_one_int (k := k) 7 (by omega) (by omega) (by simp [Nat.add_mod, hm0]) h2
  rw [show 2 * 3 ^ k - 18 + 1 + 4 + 7 = 2 * 3 ^ k - 6 by omega] at h3
  have h4 := step_two_mul_sub hk (by omega) (by omega)
    (commaNumber?_three_two_mul_pow_sub (r := 6) hk (by omega) (by omega)) h3
  simp only at h4
  rw [show 2 * 3 ^ k - 6 + 1 = 2 * 3 ^ k - 5 by omega] at h4
  have h5 := step_two_mul_sub hk (by omega) (by omega)
    (commaNumber?_three_two_mul_pow_sub (r := 5) hk (by omega) (by omega)) h4
  simp only at h5
  rw [show 2 * 3 ^ k - 5 + 4 = 2 * 3 ^ k - 1 by omega] at h5
  have h6 := step_two_mul_sub hk (by omega) (by omega)
    (commaNumber?_three_two_mul_pow_sub (r := 1) hk (by omega) (by omega)) h5
  exact ⟨3 * (q - 1) + 6, by simpa [show 2 * 3 ^ k - 1 + 8 = 2 * 3 ^ k + 7 by omega] using h6⟩

private lemma phase1_even_six {k : ℕ} (hk : 3 ≤ k) (hmod : 3 ^ k % 12 = 9) :
    ∃ n, commaSeq? 3 (3 ^ k + 6) n = some (2 * 3 ^ k + 3) := by
  have h27 : 27 ≤ 3 ^ k := three_pow_ge_twenty_seven hk
  obtain ⟨q, hq⟩ : ∃ q, 12 * q + 9 = 3 ^ k := ⟨3 ^ k / 12, by omega⟩
  have hrun := commaSeq?_three_mul_three_of_leadingDigit_one (k := k) (x := 3 ^ k + 6) (q - 1)
    (by omega) (by omega)
  rw [show 3 ^ k + 6 + 12 * (q - 1) = 2 * 3 ^ k - 15 by omega] at hrun
  have hm0 : (2 * 3 ^ k - 15) % 3 = 0 := by
    rw [← hq, show 2 * (12 * q + 9) - 15 = 3 * (8 * q + 1) by omega]
    exact Nat.mul_mod_right 3 _
  have h1 := step_one_int (k := k) 1 (by omega) (by omega) (by simp [hm0]) hrun
  have h2 := step_one_int (k := k) 4 (by omega) (by omega) (by simp [Nat.add_mod, hm0]) h1
  have h3 := step_one_int (k := k) 7 (by omega) (by omega) (by simp [Nat.add_mod, hm0]) h2
  rw [show 2 * 3 ^ k - 15 + 1 + 4 + 7 = 2 * 3 ^ k - 3 by omega] at h3
  have h4 := step_two_mul_sub hk (by omega) (by omega)
    (commaNumber?_three_two_mul_pow_sub (r := 3) hk (by omega) (by omega)) h3
  simp only at h4
  rw [show 2 * 3 ^ k - 3 + 1 = 2 * 3 ^ k - 2 by omega] at h4
  have h5 := step_two_mul_sub hk (by omega) (by omega)
    (commaNumber?_three_two_mul_pow_sub (r := 2) hk (by omega) (by omega)) h4
  exact ⟨3 * (q - 1) + 5, by simpa [show 2 * 3 ^ k - 2 + 5 = 2 * 3 ^ k + 3 by omega] using h5⟩

private lemma phase1_odd_zero {k : ℕ} (hk : 3 ≤ k) (hmod : 3 ^ k % 12 = 3) :
    ∃ n, commaSeq? 3 (3 ^ k) n = some (2 * 3 ^ k + 3) := by
  have h27 : 27 ≤ 3 ^ k := three_pow_ge_twenty_seven hk
  obtain ⟨q, hq⟩ : ∃ q, 12 * q + 3 = 3 ^ k := ⟨3 ^ k / 12, by omega⟩
  have hrun := commaSeq?_three_mul_three_of_leadingDigit_one (k := k) (x := 3 ^ k) (q - 1)
    le_rfl (by omega)
  rw [show 3 ^ k + 12 * (q - 1) = 2 * 3 ^ k - 15 by omega] at hrun
  have hm0 : (2 * 3 ^ k - 15) % 3 = 0 := by
    rw [← hq, show 2 * (12 * q + 3) - 15 = 3 * (8 * q - 3) by omega]
    exact Nat.mul_mod_right 3 _
  have h1 := step_one_int (k := k) 1 (by omega) (by omega) (by simp [hm0]) hrun
  have h2 := step_one_int (k := k) 4 (by omega) (by omega) (by simp [Nat.add_mod, hm0]) h1
  have h3 := step_one_int (k := k) 7 (by omega) (by omega) (by simp [Nat.add_mod, hm0]) h2
  rw [show 2 * 3 ^ k - 15 + 1 + 4 + 7 = 2 * 3 ^ k - 3 by omega] at h3
  have h4 := step_two_mul_sub hk (by omega) (by omega)
    (commaNumber?_three_two_mul_pow_sub (r := 3) hk (by omega) (by omega)) h3
  simp only at h4
  rw [show 2 * 3 ^ k - 3 + 1 = 2 * 3 ^ k - 2 by omega] at h4
  have h5 := step_two_mul_sub hk (by omega) (by omega)
    (commaNumber?_three_two_mul_pow_sub (r := 2) hk (by omega) (by omega)) h4
  exact ⟨3 * (q - 1) + 5, by simpa [show 2 * 3 ^ k - 2 + 5 = 2 * 3 ^ k + 3 by omega] using h5⟩

/-- Phase-1 crossing from `3 ^ k + 2` to `2 * 3 ^ k + 7` when `3 ^ k ≡ 3 (mod 12)` (`k ≥ 3`). -/
theorem phase1_odd_two {k : ℕ} (hk : 3 ≤ k) (hmod : 3 ^ k % 12 = 3) :
    ∃ n, commaSeq? 3 (3 ^ k + 2) n = some (2 * 3 ^ k + 7) := by
  have h27 : 27 ≤ 3 ^ k := three_pow_ge_twenty_seven hk
  obtain ⟨q, hq⟩ : ∃ q, 12 * q + 3 = 3 ^ k := ⟨3 ^ k / 12, by omega⟩
  have hrun := commaSeq?_three_mul_three_of_leadingDigit_one (k := k) (x := 3 ^ k + 2) (q - 1)
    (by omega) (by omega)
  rw [show 3 ^ k + 2 + 12 * (q - 1) = 2 * 3 ^ k - 13 by omega] at hrun
  have hm2 : (2 * 3 ^ k - 13) % 3 = 2 := by
    rw [← hq, show 2 * (12 * q + 3) - 13 = 3 * (8 * q - 3) + 2 by omega]; omega
  have h1 := step_one_int (k := k) 7 (by omega) (by omega) (by simp [hm2]) hrun
  rw [show 2 * 3 ^ k - 13 + 7 = 2 * 3 ^ k - 6 by omega] at h1
  have h2 := step_two_mul_sub hk (by omega) (by omega)
    (commaNumber?_three_two_mul_pow_sub (r := 6) hk (by omega) (by omega)) h1
  simp only at h2
  rw [show 2 * 3 ^ k - 6 + 1 = 2 * 3 ^ k - 5 by omega] at h2
  have h3 := step_two_mul_sub hk (by omega) (by omega)
    (commaNumber?_three_two_mul_pow_sub (r := 5) hk (by omega) (by omega)) h2
  simp only at h3
  rw [show 2 * 3 ^ k - 5 + 4 = 2 * 3 ^ k - 1 by omega] at h3
  have h4 := step_two_mul_sub hk (by omega) (by omega)
    (commaNumber?_three_two_mul_pow_sub (r := 1) hk (by omega) (by omega)) h3
  exact ⟨3 * (q - 1) + 4, by simpa [show 2 * 3 ^ k - 1 + 8 = 2 * 3 ^ k + 7 by omega] using h4⟩

private lemma phase1_odd_three {k : ℕ} (hk : 3 ≤ k) (hmod : 3 ^ k % 12 = 3) :
    ∃ n, commaSeq? 3 (3 ^ k + 3) n = some (2 * 3 ^ k + 1) := by
  have h27 : 27 ≤ 3 ^ k := three_pow_ge_twenty_seven hk
  obtain ⟨q, hq⟩ : ∃ q, 12 * q + 3 = 3 ^ k := ⟨3 ^ k / 12, by omega⟩
  have hrun := commaSeq?_three_mul_three_of_leadingDigit_one (k := k) (x := 3 ^ k + 3) (q - 1)
    (by omega) (by omega)
  rw [show 3 ^ k + 3 + 12 * (q - 1) = 2 * 3 ^ k - 12 by omega] at hrun
  have hm0 : (2 * 3 ^ k - 12) % 3 = 0 := by
    rw [← hq, show 2 * (12 * q + 3) - 12 = 3 * (8 * q - 2) by omega]
    exact Nat.mul_mod_right 3 _
  have h1 := step_one_int (k := k) 1 (by omega) (by omega) (by simp [hm0]) hrun
  have h2 := step_one_int (k := k) 4 (by omega) (by omega) (by simp [Nat.add_mod, hm0]) h1
  rw [show 2 * 3 ^ k - 12 + 1 + 4 = 2 * 3 ^ k - 7 by omega] at h2
  have h3 := step_two_mul_sub hk (by omega) (by omega)
    (commaNumber?_three_two_mul_pow_sub (r := 7) hk (by omega) (by omega)) h2
  exact ⟨3 * (q - 1) + 3, by simpa [show 2 * 3 ^ k - 7 + 8 = 2 * 3 ^ k + 1 by omega] using h3⟩

private lemma phase1_odd_six {k : ℕ} (hk : 3 ≤ k) (hmod : 3 ^ k % 12 = 3) :
    ∃ n, commaSeq? 3 (3 ^ k + 6) n = some (2 * 3 ^ k + 4) := by
  have h27 : 27 ≤ 3 ^ k := three_pow_ge_twenty_seven hk
  obtain ⟨q, hq⟩ : ∃ q, 12 * q + 3 = 3 ^ k := ⟨3 ^ k / 12, by omega⟩
  have hrun := commaSeq?_three_mul_three_of_leadingDigit_one (k := k) (x := 3 ^ k + 6) (q - 1)
    (by omega) (by omega)
  rw [show 3 ^ k + 6 + 12 * (q - 1) = 2 * 3 ^ k - 9 by omega] at hrun
  have hm0 : (2 * 3 ^ k - 9) % 3 = 0 := by
    rw [← hq, show 2 * (12 * q + 3) - 9 = 3 * (8 * q - 1) by omega]
    exact Nat.mul_mod_right 3 _
  have h1 := step_one_int (k := k) 1 (by omega) (by omega) (by simp [hm0]) hrun
  rw [show 2 * 3 ^ k - 9 + 1 = 2 * 3 ^ k - 8 by omega] at h1
  have h2 := step_two_mul_sub hk (by omega) (by omega)
    (commaNumber?_three_two_mul_pow_sub (r := 8) hk (by omega) (by omega)) h1
  simp only at h2
  rw [show 2 * 3 ^ k - 8 + 4 = 2 * 3 ^ k - 4 by omega] at h2
  have h3 := step_two_mul_sub hk (by omega) (by omega)
    (commaNumber?_three_two_mul_pow_sub (r := 4) hk (by omega) (by omega)) h2
  exact ⟨3 * (q - 1) + 3, by simpa [show 2 * 3 ^ k - 4 + 8 = 2 * 3 ^ k + 4 by omega] using h3⟩

/-- Transitivity of reachability along a base-`3` comma sequence. -/
theorem chain_some {s y z : ℕ} (h1 : ∃ n, commaSeq? 3 s n = some y)
    (h2 : ∃ m, commaSeq? 3 y m = some z) : ∃ n, commaSeq? 3 s n = some z := by
  obtain ⟨n, hn⟩ := h1; obtain ⟨m, hm⟩ := h2
  exact ⟨n + m, by rw [commaSeq?_add hn m, hm]⟩

private lemma chain_stop {s y z : ℕ} (h1 : ∃ n, commaSeq? 3 s n = some y)
    (h2 : ∃ m, commaSeq? 3 y m = some z ∧ commaSeq? 3 y (m + 1) = none) :
    ∃ n, commaSeq? 3 s n = some z ∧ commaSeq? 3 s (n + 1) = none := by
  obtain ⟨n, hn⟩ := h1; obtain ⟨m, hm1, hm2⟩ := h2
  refine ⟨n + m, by rw [commaSeq?_add hn m, hm1], ?_⟩
  rw [show n + m + 1 = n + (m + 1) by ring, commaSeq?_add hn (m + 1), hm2]

private lemma phase2_end_of_sub {k r : ℕ} (hk : 3 ≤ k) (hr : r = 20 ∨ r = 15 ∨ r = 5) :
    ∃ n, commaSeq? 3 (3 ^ (k + 1) - r) n = some (3 ^ (k + 1) - 5) ∧
      commaSeq? 3 (3 ^ (k + 1) - r) (n + 1) = none := by
  have h27 : 27 ≤ 3 ^ k := three_pow_ge_twenty_seven hk
  have h31 : 3 ^ (k + 1) = 3 * 3 ^ k := by ring
  have hm3 : (3 * 3 ^ k) % 3 = 0 := Nat.mul_mod_right 3 _
  rcases hr with rfl | rfl | rfl
  · have h1 := step_two_int (k := k) 5 (by omega) (by omega) (by omega)
      (commaSeq?_zero 3 (3 ^ (k + 1) - 20))
    have h2 := step_two_int (k := k) 2 (by omega) (by omega) (by omega) h1
    have h3 := step_two_int (k := k) 8 (by omega) (by omega) (by omega) h2
    rw [show 3 ^ (k + 1) - 20 + 5 + 2 + 8 = 3 ^ (k + 1) - 5 by omega] at h3
    exact ⟨3, h3, commaSeq?_three_stop_of_commaNumber? (by omega) h3
      (commaNumber?_three_pow_succ_sub (r := 5) hk (by omega) (by omega))⟩
  · have h1 := step_two_int (k := k) 2 (by omega) (by omega) (by omega)
      (commaSeq?_zero 3 (3 ^ (k + 1) - 15))
    have h2 := step_two_int (k := k) 8 (by omega) (by omega) (by omega) h1
    rw [show 3 ^ (k + 1) - 15 + 2 + 8 = 3 ^ (k + 1) - 5 by omega] at h2
    exact ⟨2, h2, commaSeq?_three_stop_of_commaNumber? (by omega) h2
      (commaNumber?_three_pow_succ_sub (r := 5) hk (by omega) (by omega))⟩
  · exact ⟨0, rfl, commaSeq?_three_stop_of_commaNumber? (by omega) rfl
      (commaNumber?_three_pow_succ_sub (r := 5) hk (by omega) (by omega))⟩

/-- Exit law from `3 ^ (k + 1) - r` (`r ∈ {18, 17, 14, 12, 11, 9, 8, 6, 2}`) into
`3 ^ (k + 1) + {0, 2, 3, 6}`. -/
theorem phase2_next_of_sub {k r : ℕ} (hk : 3 ≤ k)
    (hr : r ∈ ({18, 17, 14, 12, 11, 9, 8, 6, 2} : Finset ℕ)) :
    ∃ n, commaSeq? 3 (3 ^ (k + 1) - r) n =
      some (3 ^ (k + 1) +
        match r with
        | 18 => 6 | 17 => 2 | 14 => 0 | 12 => 2 | 11 => 3 | 9 => 0 | 8 => 6 | 6 => 3 | _ => 2) := by
  have h27 : 27 ≤ 3 ^ k := three_pow_ge_twenty_seven hk
  have h31 : 3 ^ (k + 1) = 3 * 3 ^ k := by ring
  have hm3 : (3 * 3 ^ k) % 3 = 0 := Nat.mul_mod_right 3 _
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h1 := step_two_int (k := k) 2 (by omega) (by omega) (by omega)
      (commaSeq?_zero 3 (3 ^ (k + 1) - 18))
    have h2 := step_two_int (k := k) 8 (by omega) (by omega) (by omega) h1
    rw [show 3 ^ (k + 1) - 18 + 2 + 8 = 3 ^ (k + 1) - 8 by omega] at h2
    have h3 := step_pow_sub hk (by omega) (by omega)
      (commaNumber?_three_pow_succ_sub (r := 8) hk (by omega) (by omega)) h2
    rw [show 3 ^ (k + 1) - 8 + 5 = 3 ^ (k + 1) - 3 by omega] at h3
    have h4 := step_pow_sub hk (by omega) (by omega)
      (commaNumber?_three_pow_succ_sub (r := 3) hk (by omega) (by omega)) h3
    rw [show 3 ^ (k + 1) - 3 + 2 = 3 ^ (k + 1) - 1 by omega] at h4
    have h5 := step_pow_sub hk (by omega) (by omega)
      (commaNumber?_three_pow_succ_sub (r := 1) hk (by omega) (by omega)) h4
    exact ⟨5, by simpa [show 3 ^ (k + 1) - 1 + 7 = 3 ^ (k + 1) + 6 by omega] using h5⟩
  · have h1 := step_two_int (k := k) 5 (by omega) (by omega) (by omega)
      (commaSeq?_zero 3 (3 ^ (k + 1) - 17))
    have h2 := step_two_int (k := k) 2 (by omega) (by omega) (by omega) h1
    have h3 := step_two_int (k := k) 8 (by omega) (by omega) (by omega) h2
    rw [show 3 ^ (k + 1) - 17 + 5 + 2 + 8 = 3 ^ (k + 1) - 2 by omega] at h3
    have h4 := step_pow_sub hk (by omega) (by omega)
      (commaNumber?_three_pow_succ_sub (r := 2) hk (by omega) (by omega)) h3
    exact ⟨4, by simpa [show 3 ^ (k + 1) - 2 + 4 = 3 ^ (k + 1) + 2 by omega] using h4⟩
  · have h1 := step_two_int (k := k) 5 (by omega) (by omega) (by omega)
      (commaSeq?_zero 3 (3 ^ (k + 1) - 14))
    have h2 := step_two_int (k := k) 2 (by omega) (by omega) (by omega) h1
    rw [show 3 ^ (k + 1) - 14 + 5 + 2 = 3 ^ (k + 1) - 7 by omega] at h2
    have h3 := step_pow_sub hk (by omega) (by omega)
      (commaNumber?_three_pow_succ_sub (r := 7) hk (by omega) (by omega)) h2
    exact ⟨3, by simpa [show 3 ^ (k + 1) - 7 + 7 = 3 ^ (k + 1) + 0 by omega] using h3⟩
  · have h1 := step_two_int (k := k) 2 (by omega) (by omega) (by omega)
      (commaSeq?_zero 3 (3 ^ (k + 1) - 12))
    have h2 := step_two_int (k := k) 8 (by omega) (by omega) (by omega) h1
    rw [show 3 ^ (k + 1) - 12 + 2 + 8 = 3 ^ (k + 1) - 2 by omega] at h2
    have h3 := step_pow_sub hk (by omega) (by omega)
      (commaNumber?_three_pow_succ_sub (r := 2) hk (by omega) (by omega)) h2
    exact ⟨3, by simpa [show 3 ^ (k + 1) - 2 + 4 = 3 ^ (k + 1) + 2 by omega] using h3⟩
  · have h1 := step_two_int (k := k) 5 (by omega) (by omega) (by omega)
      (commaSeq?_zero 3 (3 ^ (k + 1) - 11))
    rw [show 3 ^ (k + 1) - 11 + 5 = 3 ^ (k + 1) - 6 by omega] at h1
    have h2 := step_pow_sub hk (by omega) (by omega)
      (commaNumber?_three_pow_succ_sub (r := 6) hk (by omega) (by omega)) h1
    rw [show 3 ^ (k + 1) - 6 + 2 = 3 ^ (k + 1) - 4 by omega] at h2
    have h3 := step_pow_sub hk (by omega) (by omega)
      (commaNumber?_three_pow_succ_sub (r := 4) hk (by omega) (by omega)) h2
    exact ⟨3, by simpa [show 3 ^ (k + 1) - 4 + 7 = 3 ^ (k + 1) + 3 by omega] using h3⟩
  · have h1 := step_two_int (k := k) 2 (by omega) (by omega) (by omega)
      (commaSeq?_zero 3 (3 ^ (k + 1) - 9))
    rw [show 3 ^ (k + 1) - 9 + 2 = 3 ^ (k + 1) - 7 by omega] at h1
    have h2 := step_pow_sub hk (by omega) (by omega)
      (commaNumber?_three_pow_succ_sub (r := 7) hk (by omega) (by omega)) h1
    exact ⟨2, by simpa [show 3 ^ (k + 1) - 7 + 7 = 3 ^ (k + 1) + 0 by omega] using h2⟩
  · have h1 := step_pow_sub hk (by omega) (by omega)
      (commaNumber?_three_pow_succ_sub (r := 8) hk (by omega) (by omega))
      (commaSeq?_zero 3 (3 ^ (k + 1) - 8))
    rw [show 3 ^ (k + 1) - 8 + 5 = 3 ^ (k + 1) - 3 by omega] at h1
    have h2 := step_pow_sub hk (by omega) (by omega)
      (commaNumber?_three_pow_succ_sub (r := 3) hk (by omega) (by omega)) h1
    rw [show 3 ^ (k + 1) - 3 + 2 = 3 ^ (k + 1) - 1 by omega] at h2
    have h3 := step_pow_sub hk (by omega) (by omega)
      (commaNumber?_three_pow_succ_sub (r := 1) hk (by omega) (by omega)) h2
    exact ⟨3, by simpa [show 3 ^ (k + 1) - 1 + 7 = 3 ^ (k + 1) + 6 by omega] using h3⟩
  · have h1 := step_pow_sub hk (by omega) (by omega)
      (commaNumber?_three_pow_succ_sub (r := 6) hk (by omega) (by omega))
      (commaSeq?_zero 3 (3 ^ (k + 1) - 6))
    rw [show 3 ^ (k + 1) - 6 + 2 = 3 ^ (k + 1) - 4 by omega] at h1
    have h2 := step_pow_sub hk (by omega) (by omega)
      (commaNumber?_three_pow_succ_sub (r := 4) hk (by omega) (by omega)) h1
    exact ⟨2, by simpa [show 3 ^ (k + 1) - 4 + 7 = 3 ^ (k + 1) + 3 by omega] using h2⟩
  · have h1 := step_pow_sub hk (by omega) (by omega)
      (commaNumber?_three_pow_succ_sub (r := 2) hk (by omega) (by omega))
      (commaSeq?_zero 3 (3 ^ (k + 1) - 2))
    exact ⟨1, by simpa [show 3 ^ (k + 1) - 2 + 4 = 3 ^ (k + 1) + 2 by omega] using h1⟩

/-- Phase-2 traversal from `2 * 3 ^ k + w` (`w ≤ 8`) through `3 * m` `+15` steps to
`3 ^ (k + 1) - r` and out to `3 ^ (k + 1) + v`. -/
theorem phase2_run_next {k : ℕ} (w m r v : ℕ) (hk : 3 ≤ k) (hw : w ≤ 8)
    (hv : (match r with
      | 18 => 6 | 17 => 2 | 14 => 0 | 12 => 2 | 11 => 3 | 9 => 0 | 8 => 6 | 6 => 3 | _ => 2) = v)
    (hr : r ∈ ({18, 17, 14, 12, 11, 9, 8, 6, 2} : Finset ℕ))
    (heq : 2 * 3 ^ k + w + 15 * m = 3 ^ (k + 1) - r) :
    ∃ n, commaSeq? 3 (2 * 3 ^ k + w) n = some (3 ^ (k + 1) + v) := by
  have h27 : 27 ≤ 3 ^ k := three_pow_ge_twenty_seven hk
  have h31 : 3 ^ (k + 1) = 3 * 3 ^ k := by ring
  have hm3 : (3 * 3 ^ k) % 3 = 0 := Nat.mul_mod_right 3 _
  have hnext := phase2_next_of_sub hk hr
  rw [hv] at hnext
  refine chain_some ?_ hnext
  by_cases hr9 : 9 ≤ r
  · have hrun := commaSeq?_three_mul_three_of_leadingDigit_two (k := k) (x := 2 * 3 ^ k + w) m
      (by omega) (by omega)
    rw [heq] at hrun
    exact ⟨3 * m, hrun⟩
  · have hrun := commaSeq?_three_mul_three_of_leadingDigit_two (k := k) (x := 2 * 3 ^ k + w) (m - 1)
      (by omega) (by omega)
    rw [show 2 * 3 ^ k + w + 15 * (m - 1) = 3 ^ (k + 1) - (r + 15) by omega] at hrun
    have hr862 : r = 8 ∨ r = 6 ∨ r = 2 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr; omega
    rcases hr862 with rfl | rfl | rfl
    · have h1 := step_two_int (k := k) 5 (by omega) (by omega) (by omega) hrun
      have h2 := step_two_int (k := k) 2 (by omega) (by omega) (by omega) h1
      have h3 := step_two_int (k := k) 8 (by omega) (by omega) (by omega) h2
      exact ⟨3 * (m - 1) + 3, by
        simpa [show 3 ^ (k + 1) - (8 + 15) + 5 + 2 + 8 = 3 ^ (k + 1) - 8 by omega] using h3⟩
    · have h1 := step_two_int (k := k) 2 (by omega) (by omega) (by omega) hrun
      have h2 := step_two_int (k := k) 8 (by omega) (by omega) (by omega) h1
      have h3 := step_two_int (k := k) 5 (by omega) (by omega) (by omega) h2
      exact ⟨3 * (m - 1) + 3, by
        simpa [show 3 ^ (k + 1) - (6 + 15) + 2 + 8 + 5 = 3 ^ (k + 1) - 6 by omega] using h3⟩
    · have h1 := step_two_int (k := k) 5 (by omega) (by omega) (by omega) hrun
      have h2 := step_two_int (k := k) 2 (by omega) (by omega) (by omega) h1
      have h3 := step_two_int (k := k) 8 (by omega) (by omega) (by omega) h2
      exact ⟨3 * (m - 1) + 3, by
        simpa [show 3 ^ (k + 1) - (2 + 15) + 5 + 2 + 8 = 3 ^ (k + 1) - 2 by omega] using h3⟩

private lemma phase2_run_end {k : ℕ} (w m r : ℕ) (hk : 3 ≤ k) (hw : w ≤ 8)
    (hr : r = 20 ∨ r = 15 ∨ r = 5) (heq : 2 * 3 ^ k + w + 15 * m = 3 ^ (k + 1) - r) :
    ∃ n, commaSeq? 3 (2 * 3 ^ k + w) n = some (3 ^ (k + 1) - 5) ∧
      commaSeq? 3 (2 * 3 ^ k + w) (n + 1) = none := by
  have h27 : 27 ≤ 3 ^ k := three_pow_ge_twenty_seven hk
  have h31 : 3 ^ (k + 1) = 3 * 3 ^ k := by ring
  rcases hr with rfl | rfl | rfl
  · have hrun := commaSeq?_three_mul_three_of_leadingDigit_two (k := k) (x := 2 * 3 ^ k + w) m
      (by omega) (by omega)
    rw [heq] at hrun
    exact chain_stop ⟨3 * m, hrun⟩ (phase2_end_of_sub hk (Or.inl rfl))
  · have hrun := commaSeq?_three_mul_three_of_leadingDigit_two (k := k) (x := 2 * 3 ^ k + w) m
      (by omega) (by omega)
    rw [heq] at hrun
    exact chain_stop ⟨3 * m, hrun⟩ (phase2_end_of_sub hk (Or.inr (Or.inl rfl)))
  · have hrun := commaSeq?_three_mul_three_of_leadingDigit_two (k := k) (x := 2 * 3 ^ k + w) (m - 1)
      (by omega) (by omega)
    rw [show 2 * 3 ^ k + w + 15 * (m - 1) = 3 ^ (k + 1) - 20 by omega] at hrun
    exact chain_stop ⟨3 * (m - 1), hrun⟩ (phase2_end_of_sub hk (Or.inl rfl))

private lemma mod0_setup {h : ℕ} (hh : 1 ≤ h) :
    3 ≤ 4 * h ∧ 3 ^ (4 * h) % 60 = 21 ∧ 27 ≤ 3 ^ (4 * h) ∧ 3 ^ (4 * h + 1) = 3 * 3 ^ (4 * h) ∧
      15 * (3 ^ (4 * h) / 15) + 6 = 3 ^ (4 * h) := by
  have hk : 3 ≤ 4 * h := by omega
  have h60 : 3 ^ (4 * h) % 60 = 21 := three_pow_four_mul_mod_sixty hh
  exact ⟨hk, h60, three_pow_ge_twenty_seven hk, by ring, by omega⟩

private lemma mod1_setup {h : ℕ} (hh : 1 ≤ h) :
    3 ≤ 4 * h + 1 ∧ 3 ^ (4 * h + 1) % 60 = 3 ∧ 27 ≤ 3 ^ (4 * h + 1) ∧
      3 ^ (4 * h + 1 + 1) = 3 * 3 ^ (4 * h + 1) ∧
      15 * (3 ^ (4 * h + 1) / 15) + 3 = 3 ^ (4 * h + 1) := by
  have hk : 3 ≤ 4 * h + 1 := by omega
  have h60 : 3 ^ (4 * h + 1) % 60 = 3 := three_pow_four_mul_add_one_mod_sixty hh
  exact ⟨hk, h60, three_pow_ge_twenty_seven hk, by ring, by omega⟩

private lemma mod2_setup {h : ℕ} (hh : 1 ≤ h) :
    3 ≤ 4 * h + 2 ∧ 3 ^ (4 * h + 2) % 60 = 9 ∧ 27 ≤ 3 ^ (4 * h + 2) ∧
      3 ^ (4 * h + 2 + 1) = 3 * 3 ^ (4 * h + 2) ∧
      15 * (3 ^ (4 * h + 2) / 15) + 9 = 3 ^ (4 * h + 2) := by
  have hk : 3 ≤ 4 * h + 2 := by omega
  have h60 : 3 ^ (4 * h + 2) % 60 = 9 := three_pow_four_mul_add_two_mod_sixty hh
  exact ⟨hk, h60, three_pow_ge_twenty_seven hk, by ring, by omega⟩

private lemma mod3_setup (h : ℕ) :
    3 ≤ 4 * h + 3 ∧ 3 ^ (4 * h + 3) % 60 = 27 ∧ 27 ≤ 3 ^ (4 * h + 3) ∧
      3 ^ (4 * h + 3 + 1) = 3 * 3 ^ (4 * h + 3) ∧
      15 * (3 ^ (4 * h + 3) / 15) + 12 = 3 ^ (4 * h + 3) := by
  have hk : 3 ≤ 4 * h + 3 := by omega
  have h60 : 3 ^ (4 * h + 3) % 60 = 27 := three_pow_four_mul_add_three_mod_sixty h
  exact ⟨hk, h60, three_pow_ge_twenty_seven hk, by ring, by omega⟩

/-- Figure 2 transition `(0, 0) → (1, 2)`: `3 ^ (4 * h)` reaches `3 ^ (4 * h + 1) + 2` (`h ≥ 1`).
-/
theorem commaSeq?_three_trans_mod0_zero {h : ℕ} (hh : 1 ≤ h) :
    ∃ n, commaSeq? 3 (3 ^ (4 * h)) n = some (3 ^ (4 * h + 1) + 2) := by
  obtain ⟨hk, h60, h27, h31, hq⟩ := mod0_setup hh
  set k := 4 * h; set q := 3 ^ k / 15
  exact chain_some (phase1_even_zero hk (by omega))
    (phase2_run_next 4 (q - 1) 17 2 hk (by omega) rfl (by simp) (by omega))

/-- Figure 2 transition `(0, 2) → end`: `3 ^ (4 * h) + 2` terminates at `3 ^ (4 * h + 1) - 5`
(`h ≥ 1`). -/
theorem commaSeq?_three_trans_mod0_two {h : ℕ} (hh : 1 ≤ h) :
    ∃ n, commaSeq? 3 (3 ^ (4 * h) + 2) n = some (3 ^ (4 * h + 1) - 5) ∧
      commaSeq? 3 (3 ^ (4 * h) + 2) (n + 1) = none := by
  obtain ⟨hk, h60, h27, h31, hq⟩ := mod0_setup hh
  set k := 4 * h; set q := 3 ^ k / 15
  exact chain_stop (phase1_even_two hk (by omega))
    (phase2_run_end 1 (q - 1) 20 hk (by omega) (Or.inl rfl) (by omega))

/-- Figure 2 transition `(0, 3) → (1, 0)`: `3 ^ (4 * h) + 3` reaches `3 ^ (4 * h + 1)` (`h ≥ 1`).
-/
theorem commaSeq?_three_trans_mod0_three {h : ℕ} (hh : 1 ≤ h) :
    ∃ n, commaSeq? 3 (3 ^ (4 * h) + 3) n = some (3 ^ (4 * h + 1)) := by
  obtain ⟨hk, h60, h27, h31, hq⟩ := mod0_setup hh
  set k := 4 * h; set q := 3 ^ k / 15
  simpa using chain_some (phase1_even_three hk (by omega))
    (phase2_run_next 7 (q - 1) 14 0 hk (by omega) rfl (by simp) (by omega))

/-- Figure 2 transition `(0, 6) → (1, 6)`: `3 ^ (4 * h) + 6` reaches `3 ^ (4 * h + 1) + 6`
(`h ≥ 1`). -/
theorem commaSeq?_three_trans_mod0_six {h : ℕ} (hh : 1 ≤ h) :
    ∃ n, commaSeq? 3 (3 ^ (4 * h) + 6) n = some (3 ^ (4 * h + 1) + 6) := by
  obtain ⟨hk, h60, h27, h31, hq⟩ := mod0_setup hh
  set k := 4 * h; set q := 3 ^ k / 15
  exact chain_some (phase1_even_six hk (by omega))
    (phase2_run_next 3 (q - 1) 18 6 hk (by omega) rfl (by simp) (by omega))

/-- Figure 2 transition `(1, 0) → end`: `3 ^ (4 * h + 1)` terminates at `3 ^ (4 * h + 2) - 5`
(`h ≥ 1`). -/
theorem commaSeq?_three_trans_mod1_zero {h : ℕ} (hh : 1 ≤ h) :
    ∃ n, commaSeq? 3 (3 ^ (4 * h + 1)) n = some (3 ^ (4 * h + 2) - 5) ∧
      commaSeq? 3 (3 ^ (4 * h + 1)) (n + 1) = none := by
  obtain ⟨hk, h60, h27, h31, hq⟩ := mod1_setup hh
  set k := 4 * h + 1; set q := 3 ^ k / 15
  have hres := chain_stop (phase1_odd_zero hk (by omega))
    (phase2_run_end 3 (q - 1) 15 hk (by omega) (Or.inr (Or.inl rfl)) (by omega))
  rwa [show k + 1 = 4 * h + 2 by omega] at hres

/-- Figure 2 transition `(1, 2) → (2, 3)`: `3 ^ (4 * h + 1) + 2` reaches `3 ^ (4 * h + 2) + 3`
(`h ≥ 1`). -/
theorem commaSeq?_three_trans_mod1_two {h : ℕ} (hh : 1 ≤ h) :
    ∃ n, commaSeq? 3 (3 ^ (4 * h + 1) + 2) n = some (3 ^ (4 * h + 2) + 3) := by
  obtain ⟨hk, h60, h27, h31, hq⟩ := mod1_setup hh
  set k := 4 * h + 1; set q := 3 ^ k / 15
  have hres := chain_some (phase1_odd_two hk (by omega))
    (phase2_run_next 7 (q - 1) 11 3 hk (by omega) rfl (by simp) (by omega))
  rwa [show k + 1 = 4 * h + 2 by omega] at hres

/-- Figure 2 transition `(1, 3) → (2, 2)`: `3 ^ (4 * h + 1) + 3` reaches `3 ^ (4 * h + 2) + 2`
(`h ≥ 1`). -/
theorem commaSeq?_three_trans_mod1_three {h : ℕ} (hh : 1 ≤ h) :
    ∃ n, commaSeq? 3 (3 ^ (4 * h + 1) + 3) n = some (3 ^ (4 * h + 2) + 2) := by
  obtain ⟨hk, h60, h27, h31, hq⟩ := mod1_setup hh
  set k := 4 * h + 1; set q := 3 ^ k / 15
  have hres := chain_some (phase1_odd_three hk (by omega))
    (phase2_run_next 1 (q - 1) 17 2 hk (by omega) rfl (by simp) (by omega))
  rwa [show k + 1 = 4 * h + 2 by omega] at hres

/-- Figure 2 transition `(1, 6) → (2, 0)`: `3 ^ (4 * h + 1) + 6` reaches `3 ^ (4 * h + 2)`
(`h ≥ 1`). -/
theorem commaSeq?_three_trans_mod1_six {h : ℕ} (hh : 1 ≤ h) :
    ∃ n, commaSeq? 3 (3 ^ (4 * h + 1) + 6) n = some (3 ^ (4 * h + 2)) := by
  obtain ⟨hk, h60, h27, h31, hq⟩ := mod1_setup hh
  set k := 4 * h + 1; set q := 3 ^ k / 15
  have hres := chain_some (phase1_odd_six hk (by omega))
    (phase2_run_next 4 (q - 1) 14 0 hk (by omega) rfl (by simp) (by omega))
  simpa [show k + 1 = 4 * h + 2 by omega] using hres

/-- Figure 2 transition `(2, 0) → end`: `3 ^ (4 * h + 2)` terminates at `3 ^ (4 * h + 3) - 5`
(`h ≥ 1`). -/
theorem commaSeq?_three_trans_mod2_zero {h : ℕ} (hh : 1 ≤ h) :
    ∃ n, commaSeq? 3 (3 ^ (4 * h + 2)) n = some (3 ^ (4 * h + 3) - 5) ∧
      commaSeq? 3 (3 ^ (4 * h + 2)) (n + 1) = none := by
  obtain ⟨hk, h60, h27, h31, hq⟩ := mod2_setup hh
  set k := 4 * h + 2; set q := 3 ^ k / 15
  have hres := chain_stop (phase1_even_zero hk (by omega))
    (phase2_run_end 4 q 5 hk (by omega) (Or.inr (Or.inr rfl)) (by omega))
  rwa [show k + 1 = 4 * h + 3 by omega] at hres

/-- Figure 2 transition `(2, 2) → (3, 6)`: `3 ^ (4 * h + 2) + 2` reaches `3 ^ (4 * h + 3) + 6`
(`h ≥ 1`). -/
theorem commaSeq?_three_trans_mod2_two {h : ℕ} (hh : 1 ≤ h) :
    ∃ n, commaSeq? 3 (3 ^ (4 * h + 2) + 2) n = some (3 ^ (4 * h + 3) + 6) := by
  obtain ⟨hk, h60, h27, h31, hq⟩ := mod2_setup hh
  set k := 4 * h + 2; set q := 3 ^ k / 15
  have hres := chain_some (phase1_even_two hk (by omega))
    (phase2_run_next 1 q 8 6 hk (by omega) rfl (by simp) (by omega))
  rwa [show k + 1 = 4 * h + 3 by omega] at hres

/-- Figure 2 transition `(2, 3) → (3, 2)`: `3 ^ (4 * h + 2) + 3` reaches `3 ^ (4 * h + 3) + 2`
(`h ≥ 1`). -/
theorem commaSeq?_three_trans_mod2_three {h : ℕ} (hh : 1 ≤ h) :
    ∃ n, commaSeq? 3 (3 ^ (4 * h + 2) + 3) n = some (3 ^ (4 * h + 3) + 2) := by
  obtain ⟨hk, h60, h27, h31, hq⟩ := mod2_setup hh
  set k := 4 * h + 2; set q := 3 ^ k / 15
  have hres := chain_some (phase1_even_three hk (by omega))
    (phase2_run_next 7 q 2 2 hk (by omega) rfl (by simp) (by omega))
  rwa [show k + 1 = 4 * h + 3 by omega] at hres

/-- Figure 2 transition `(2, 6) → (3, 3)`: `3 ^ (4 * h + 2) + 6` reaches `3 ^ (4 * h + 3) + 3`
(`h ≥ 1`). -/
theorem commaSeq?_three_trans_mod2_six {h : ℕ} (hh : 1 ≤ h) :
    ∃ n, commaSeq? 3 (3 ^ (4 * h + 2) + 6) n = some (3 ^ (4 * h + 3) + 3) := by
  obtain ⟨hk, h60, h27, h31, hq⟩ := mod2_setup hh
  set k := 4 * h + 2; set q := 3 ^ k / 15
  have hres := chain_some (phase1_even_six hk (by omega))
    (phase2_run_next 3 q 6 3 hk (by omega) rfl (by simp) (by omega))
  rwa [show k + 1 = 4 * h + 3 by omega] at hres

/-- Figure 2 transition `(3, 0) → (0, 0)`: `3 ^ (4 * h + 3)` reaches `3 ^ (4 * h + 4)` (`h ≥ 0`).
-/
theorem commaSeq?_three_trans_mod3_zero (h : ℕ) :
    ∃ n, commaSeq? 3 (3 ^ (4 * h + 3)) n = some (3 ^ (4 * h + 4)) := by
  obtain ⟨hk, h60, h27, h31, hq⟩ := mod3_setup h
  set k := 4 * h + 3; set q := 3 ^ k / 15
  have hres := chain_some (phase1_odd_zero hk (by omega))
    (phase2_run_next 3 q 9 0 hk (by omega) rfl (by simp) (by omega))
  simpa [show k + 1 = 4 * h + 4 by omega] using hres

/-- Figure 2 transition `(3, 2) → end`: `3 ^ (4 * h + 3) + 2` terminates at `3 ^ (4 * h + 4) - 5`
(`h ≥ 0`). -/
theorem commaSeq?_three_trans_mod3_two (h : ℕ) :
    ∃ n, commaSeq? 3 (3 ^ (4 * h + 3) + 2) n = some (3 ^ (4 * h + 4) - 5) ∧
      commaSeq? 3 (3 ^ (4 * h + 3) + 2) (n + 1) = none := by
  obtain ⟨hk, h60, h27, h31, hq⟩ := mod3_setup h
  set k := 4 * h + 3; set q := 3 ^ k / 15
  have hres := chain_stop (phase1_odd_two hk (by omega))
    (phase2_run_end 7 q 5 hk (by omega) (Or.inr (Or.inr rfl)) (by omega))
  rwa [show k + 1 = 4 * h + 4 by omega] at hres

/-- Figure 2 transition `(3, 3) → (0, 3)`: `3 ^ (4 * h + 3) + 3` reaches `3 ^ (4 * h + 4) + 3`
(`h ≥ 0`). -/
theorem commaSeq?_three_trans_mod3_three (h : ℕ) :
    ∃ n, commaSeq? 3 (3 ^ (4 * h + 3) + 3) n = some (3 ^ (4 * h + 4) + 3) := by
  obtain ⟨hk, h60, h27, h31, hq⟩ := mod3_setup h
  set k := 4 * h + 3; set q := 3 ^ k / 15
  have hres := chain_some (phase1_odd_three hk (by omega))
    (phase2_run_next 1 q 11 3 hk (by omega) rfl (by simp) (by omega))
  rwa [show k + 1 = 4 * h + 4 by omega] at hres

/-- Figure 2 transition `(3, 6) → (0, 6)`: `3 ^ (4 * h + 3) + 6` reaches `3 ^ (4 * h + 4) + 6`
(`h ≥ 0`). -/
theorem commaSeq?_three_trans_mod3_six (h : ℕ) :
    ∃ n, commaSeq? 3 (3 ^ (4 * h + 3) + 6) n = some (3 ^ (4 * h + 4) + 6) := by
  obtain ⟨hk, h60, h27, h31, hq⟩ := mod3_setup h
  set k := 4 * h + 3; set q := 3 ^ k / 15
  have hres := chain_some (phase1_odd_six hk (by omega))
    (phase2_run_next 4 q 8 6 hk (by omega) rfl (by simp) (by omega))
  rwa [show k + 1 = 4 * h + 4 by omega] at hres

/-! ### Section 9 example trajectory -/

/-- Section 9 example trajectory starting at `3 ^ 13 + 3` (`13 = 4 * 3 + 1`): it visits
`3 ^ 14 + 2`, `3 ^ 15 + 6`, `3 ^ 16 + 6`, `3 ^ 17 + 6`, `3 ^ 18`, and terminates at
`3 ^ 19 - 5`. -/
theorem commaSeq?_three_three_pow_thirteen_add_three_trajectory :
    (∃ n₁, commaSeq? 3 (3 ^ 13 + 3) n₁ = some (3 ^ 14 + 2)) ∧
      (∃ n₂, commaSeq? 3 (3 ^ 13 + 3) n₂ = some (3 ^ 15 + 6)) ∧
      (∃ n₃, commaSeq? 3 (3 ^ 13 + 3) n₃ = some (3 ^ 16 + 6)) ∧
      (∃ n₄, commaSeq? 3 (3 ^ 13 + 3) n₄ = some (3 ^ 17 + 6)) ∧
      (∃ n₅, commaSeq? 3 (3 ^ 13 + 3) n₅ = some (3 ^ 18)) ∧
      (∃ n₆, commaSeq? 3 (3 ^ 13 + 3) n₆ = some (3 ^ 19 - 5) ∧
        commaSeq? 3 (3 ^ 13 + 3) (n₆ + 1) = none) := by
  have h14 : ∃ n₁, commaSeq? 3 (3 ^ 13 + 3) n₁ = some (3 ^ 14 + 2) := by
    simpa using commaSeq?_three_trans_mod1_three (h := 3) (by omega)
  have h15 : ∃ n₂, commaSeq? 3 (3 ^ 13 + 3) n₂ = some (3 ^ 15 + 6) :=
    chain_some h14 (by simpa using commaSeq?_three_trans_mod2_two (h := 3) (by omega))
  have h16 : ∃ n₃, commaSeq? 3 (3 ^ 13 + 3) n₃ = some (3 ^ 16 + 6) :=
    chain_some h15 (by simpa using commaSeq?_three_trans_mod3_six (h := 3))
  have h17 : ∃ n₄, commaSeq? 3 (3 ^ 13 + 3) n₄ = some (3 ^ 17 + 6) :=
    chain_some h16 (by simpa using commaSeq?_three_trans_mod0_six (h := 4) (by omega))
  have h18 : ∃ n₅, commaSeq? 3 (3 ^ 13 + 3) n₅ = some (3 ^ 18) :=
    chain_some h17 (by simpa using commaSeq?_three_trans_mod1_six (h := 4) (by omega))
  have h19 : ∃ n₆, commaSeq? 3 (3 ^ 13 + 3) n₆ = some (3 ^ 19 - 5) ∧
      commaSeq? 3 (3 ^ 13 + 3) (n₆ + 1) = none :=
    chain_stop h18 (by simpa using commaSeq?_three_trans_mod2_zero (h := 4) (by omega))
  exact ⟨h14, h15, h16, h17, h18, h19⟩

/-! ### Theorem 9.1: Finiteness of all base-3 comma sequences -/

private def figureTwoPotential (r u : ℕ) : ℕ :=
  match r, u with
  | 0, 2 => 0 | 1, 0 => 0 | 2, 0 => 0 | 3, 2 => 0
  | 0, 3 => 1 | 1, 6 => 1 | 2, 3 => 1
  | 1, 2 => 2 | 3, 3 => 2 | 0, 6 => 2
  | 0, 0 => 3 | 2, 6 => 3 | 3, 6 => 3
  | 3, 0 => 4 | 2, 2 => 4
  | 1, 3 => 5
  | _, _ => 0

private lemma figureTwo_step_or_stop {k u : ℕ} (hk : 3 ≤ k)
    (hu : u ∈ ({0, 2, 3, 6} : Finset ℕ)) :
    (∃ n, commaSeq? 3 (3 ^ k + u) n = none) ∨
      ∃ v ∈ ({0, 2, 3, 6} : Finset ℕ),
        (∃ n, commaSeq? 3 (3 ^ k + u) n = some (3 ^ (k + 1) + v)) ∧
          figureTwoPotential ((k + 1) % 4) v < figureTwoPotential (k % 4) u := by
  have hmod : k % 4 < 4 := Nat.mod_lt k (by omega)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  interval_cases hr : k % 4
  · obtain ⟨h, rfl⟩ : ∃ h, k = 4 * h := ⟨k / 4, by omega⟩
    have hh : 1 ≤ h := by omega
    have hrem : (4 * h + 1) % 4 = 1 := by omega
    rcases hu with rfl | rfl | rfl | rfl
    · right; refine ⟨2, by simp, commaSeq?_three_trans_mod0_zero hh, ?_⟩
      simp [hrem, figureTwoPotential]
    · left; obtain ⟨n, _, hnone⟩ := commaSeq?_three_trans_mod0_two hh; exact ⟨n + 1, hnone⟩
    · right; refine ⟨0, by simp, commaSeq?_three_trans_mod0_three hh, ?_⟩
      simp [hrem, figureTwoPotential]
    · right; refine ⟨6, by simp, commaSeq?_three_trans_mod0_six hh, ?_⟩
      simp [hrem, figureTwoPotential]
  · obtain ⟨h, rfl⟩ : ∃ h, k = 4 * h + 1 := ⟨k / 4, by omega⟩
    have hh : 1 ≤ h := by omega
    have hrem : (4 * h + 1 + 1) % 4 = 2 := by omega
    rcases hu with rfl | rfl | rfl | rfl
    · left; obtain ⟨n, _, hnone⟩ := commaSeq?_three_trans_mod1_zero hh; exact ⟨n + 1, hnone⟩
    · right; refine ⟨3, by simp, ?_, by simp [hrem, figureTwoPotential]⟩
      simpa [show 4 * h + 1 + 1 = 4 * h + 2 by ring] using commaSeq?_three_trans_mod1_two hh
    · right; refine ⟨2, by simp, ?_, by simp [hrem, figureTwoPotential]⟩
      simpa [show 4 * h + 1 + 1 = 4 * h + 2 by ring] using commaSeq?_three_trans_mod1_three hh
    · right; refine ⟨0, by simp, ?_, by simp [hrem, figureTwoPotential]⟩
      simpa [show 4 * h + 1 + 1 = 4 * h + 2 by ring] using commaSeq?_three_trans_mod1_six hh
  · obtain ⟨h, rfl⟩ : ∃ h, k = 4 * h + 2 := ⟨k / 4, by omega⟩
    have hh : 1 ≤ h := by omega
    have hrem : (4 * h + 2 + 1) % 4 = 3 := by omega
    rcases hu with rfl | rfl | rfl | rfl
    · left; obtain ⟨n, _, hnone⟩ := commaSeq?_three_trans_mod2_zero hh; exact ⟨n + 1, hnone⟩
    · right; refine ⟨6, by simp, ?_, by simp [hrem, figureTwoPotential]⟩
      simpa [show 4 * h + 2 + 1 = 4 * h + 3 by ring] using commaSeq?_three_trans_mod2_two hh
    · right; refine ⟨2, by simp, ?_, by simp [hrem, figureTwoPotential]⟩
      simpa [show 4 * h + 2 + 1 = 4 * h + 3 by ring] using commaSeq?_three_trans_mod2_three hh
    · right; refine ⟨3, by simp, ?_, by simp [hrem, figureTwoPotential]⟩
      simpa [show 4 * h + 2 + 1 = 4 * h + 3 by ring] using commaSeq?_three_trans_mod2_six hh
  · obtain ⟨h, rfl⟩ : ∃ h, k = 4 * h + 3 := ⟨k / 4, by omega⟩
    have hrem : (4 * h + 3 + 1) % 4 = 0 := by omega
    rcases hu with rfl | rfl | rfl | rfl
    · right; refine ⟨0, by simp, ?_, by simp [hrem, figureTwoPotential]⟩
      simpa [show 4 * h + 3 + 1 = 4 * h + 4 by ring] using commaSeq?_three_trans_mod3_zero h
    · left; obtain ⟨n, _, hnone⟩ := commaSeq?_three_trans_mod3_two h; exact ⟨n + 1, hnone⟩
    · right; refine ⟨3, by simp, ?_, by simp [hrem, figureTwoPotential]⟩
      simpa [show 4 * h + 3 + 1 = 4 * h + 4 by ring] using commaSeq?_three_trans_mod3_three h
    · right; refine ⟨6, by simp, ?_, by simp [hrem, figureTwoPotential]⟩
      simpa [show 4 * h + 3 + 1 = 4 * h + 4 by ring] using commaSeq?_three_trans_mod3_six h

/-- Every Figure 2 boundary state `3 ^ k + u` (`k ≥ 3`, `u ∈ {0, 2, 3, 6}`) terminates within
at most `6` power-of-`3` blocks. -/
theorem commaSeq?_three_boundary_state_terminates {k u : ℕ} (hk : 3 ≤ k)
    (hu : u ∈ ({0, 2, 3, 6} : Finset ℕ)) :
    ∃ n, commaSeq? 3 (3 ^ k + u) n = none := by
  suffices h : ∀ p k u, 3 ≤ k → u ∈ ({0, 2, 3, 6} : Finset ℕ) →
      figureTwoPotential (k % 4) u = p → ∃ n, commaSeq? 3 (3 ^ k + u) n = none from
    h _ k u hk hu rfl
  intro p
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    intro k u hk hu hp
    rcases figureTwo_step_or_stop hk hu with hstop | ⟨v, hv, ⟨m, hm⟩, hlt⟩
    · exact hstop
    · obtain ⟨n, hn⟩ := ih _ (hp ▸ hlt) (k + 1) v (by omega) hv rfl
      exact ⟨m + n, by rw [commaSeq?_add hm n, hn]⟩

private lemma commaSeq?_three_lt_twenty_seven_step :
    ∀ s ∈ Finset.Ico 1 27,
      (∃ n ≤ 15, commaSeq? 3 s n = none) ∨
        (∃ n ≤ 15, ∃ u ∈ ({0, 2, 3, 6} : Finset ℕ), commaSeq? 3 s n = some (27 + u)) := by
  decide

/-- Computational termination check for all small starting values `1 ≤ s < 27`: each either
terminates within `15` steps or enters `27 + {0, 2, 3, 6}` and then terminates by Figure 2. -/
theorem commaSeq?_three_lt_twenty_seven_terminates :
    ∀ s ∈ Finset.Ico 1 27, ∃ n, commaSeq? 3 s n = none := by
  intro s hs
  rcases commaSeq?_three_lt_twenty_seven_step s hs with ⟨n, _, hn⟩ | ⟨n, _, u, hu, hsome⟩
  · exact ⟨n, hn⟩
  · obtain ⟨r, hr⟩ := commaSeq?_three_boundary_state_terminates (k := 3) le_rfl hu
    rw [show (27 : ℕ) = 3 ^ 3 by decide] at hsome
    exact ⟨n + r, by rw [commaSeq?_add hsome r, hr]⟩

/-- **Theorem 9.1 (`\label{ThGR}`, sequence form)**: every base-`3` comma sequence starting at
any positive integer `s ≥ 1` eventually terminates (`commaSeq? 3 s n = none` for some `n`). -/
theorem forall_exists_commaSeq?_three_eq_none :
    ∀ s ≥ 1, ∃ n, commaSeq? 3 s n = none := by
  intro s hs
  rcases lt_or_ge s 27 with hlt | hge
  · exact commaSeq?_three_lt_twenty_seven_terminates s (Finset.mem_Ico.mpr ⟨hs, hlt⟩)
  · set m := Nat.log 3 s
    have hm : 3 ≤ m := (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr (by simpa using hge)
    have hlo : 3 ^ (m + 1 - 1) ≤ s := by
      simpa using Nat.pow_log_le_self 3 (by omega : s ≠ 0)
    have hhi : s < 3 ^ (m + 1) := (Nat.log_lt_iff_lt_pow (by omega) (by omega)).mp (lt_add_one m)
    rcases commaSeq?_three_boundary_entry (k := m + 1) (by omega) hlo hhi with
      ⟨n, _, hnone⟩ | ⟨n, u, hu, hsome⟩
    · exact ⟨n + 1, hnone⟩
    · obtain ⟨r, hr⟩ := commaSeq?_three_boundary_state_terminates (k := m + 1) (by omega) hu
      exact ⟨n + r, by rw [commaSeq?_add hsome r, hr]⟩

/-- **Theorem 9.1 (`\label{ThGR}`, graph form)**: in base `3`, the comma-successor directed graph
`commaSuccessorGraph 3` contains no infinite directed path. -/
theorem not_exists_infinitePath_commaSuccessorGraph_three :
    ¬ ∃ f : ℕ → ℕ+, ∀ n, (commaSuccessorGraph 3).Adj (f n) (f (n + 1)) :=
  (not_exists_infinitePath_commaSuccessorGraph_iff 3).mpr forall_exists_commaSeq?_three_eq_none

end Papers.arxiv_2401_14346
