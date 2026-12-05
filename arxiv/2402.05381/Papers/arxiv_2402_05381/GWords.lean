module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jamie Simpson, "Palindromic Periodicities",
   arXiv:2402.05381, https://arxiv.org/abs/2402.05381. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05381.Creation

/-!
# Palindromic Periodicities: $g$-Words

This module formalizes the first half of Section 3 of Jamie Simpson's *Palindromic Periodicities*
(`arXiv:2402.05381`): double palindromic periodicity predicates, embedded $g$-words, essential
center localization inside a $g$-word, structural descent of $g$-prefixes, and periodicity of a
$g$-word and its ambient palindromic periodicity.

## Main declarations

- `IsDoublePalindromicPeriodicity`, `IsDoublePalindromicPeriodicityAt`: predicates asserting that
  a word is a palindromic periodicity with respect to two pairs of offset and full-period
  parameters.
- `IsGWord`, `isGWord_def`, `isGWord_iff`, `IsGWord.dvd_length`: predicate for an embedded
  $g$-word `(w.drop i).take n` inside a palindromic periodicity `w` with parameters
  `(twoR, twoH)`, plus its length divisibility by `g`.
- `isGWord_example_line_270`: concrete length-`60` example verifying the length-`48` $12$-word.
- `isGWord_twoR_loc_bounds`, `isGWord_essential_centers_in_closed_interval`,
  `isGWord_essential_centers_halfInt_convention`, `lemma_3_2_boundary_counterexample`,
  `lemma_3_2_shift_counterexample`: localization of essential centers inside a $g$-word and boundary
  and shift witnesses for the half-integer convention.
- `isGWord_eq_g_iff`, `isGWord_case_eq`, `isGWord_descent_prefix`,
  `theorem_3_3_b_case2_erratum_counterexample`, `isGWord_square_of_prefix_length_g`,
  `palindrome_pow_of_prefix_pow`: structural cases, descent to a $g$-prefix of length at least
  `n / 2`, and power-extension corollary.
- `isGWord_eq_pow_palindrome`, `isGWord_hasPeriod_ambient`,
  `isGWord_isPalindromicPeriodicityAt_ambient`: every $g$-word is a power of a length-`g`
  palindrome and its period `g` extends to the entire ambient palindromic periodicity `w`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2402.05381`, Section 3,
compiled lines 252–378):
- Line 254 — `IsDoublePalindromicPeriodicity`, `IsDoublePalindromicPeriodicityAt`.
- Line 261 — `IsGWord`.
- Lines 263–270 — `isGWord_example_line_270`.
- Line 272 (Remark 3.1) — `IsGWord.dvd_length`.
- Lines 277–310 (Lemma 3.2) — `isGWord_twoR_loc_bounds`,
  `isGWord_essential_centers_in_closed_interval`,
  `isGWord_essential_centers_halfInt_convention`, `lemma_3_2_boundary_counterexample`,
  `lemma_3_2_shift_counterexample`.
- Lines 313–363 (Theorem 3.3) — `isGWord_case_eq`, `isGWord_descent_prefix`,
  `theorem_3_3_b_case2_erratum_counterexample`, `isGWord_square_of_prefix_length_g`.
- Lines 365–368 (Corollary 3.4) — `palindrome_pow_of_prefix_pow`.
- Lines 370–378 (Theorem 3.5) — `isGWord_eq_pow_palindrome`,
  `isGWord_hasPeriod_ambient`, `isGWord_isPalindromicPeriodicityAt_ambient`.

## Formalization Notes

- **Lemma 3.2 (`\label{3.2}`, lines 277–310)**:
  (1) Under the half-integer exclusion convention (`w[b + 1/2]` excluded from `w[a..b]`), the
  second essential center `i + r_loc + h` lies at `(i + n) + 1/2` whenever `r_loc + h = n + 1/2`
  (in particular in every case of `2 * (c - r_loc) = h`), so only the closed-interval bound
  `2 * i + 1 ≤ twoC_ess ≤ 2 * (i + n) + 1` holds unconditionally
  (`isGWord_essential_centers_in_closed_interval`), while `FactorContainsCenter` holds iff
  `twoR_loc + twoH ≤ 2 * n` (`isGWord_essential_centers_halfInt_convention`, witnessed by
  `lemma_3_2_boundary_counterexample`).
  (2) For positive shift `i > 0`, the essential centers inside `w[i+1..i+n]` are
  `i + r_loc` and `i + r_loc + h` for the shifted offset `twoR_loc = normalizeOffset (twoR - 2*i)
  twoH`, not `i + r` (`lemma_3_2_shift_counterexample`).
- **Theorem 3.3(b) case 2 (line 358)**: for `2 * (c - r) > h`, the printed relabeling
  `r' = r, c' = 2c - r, r' + c' = c` is inconsistent (`c' > n/2 + 1/2` and `r' + c' ≠ c`); the
  repaired parameters are `r' = r`, `c' = 2c - r - h`, and `h' = c - r` (`r' + h' = c`,
  `n' = 2n + 1 - twoR_loc - twoH`, witnessed by `theorem_3_3_b_case2_erratum_counterexample` and
  proved in `isGWord_descent_prefix`).
- **Theorem 3.5(b) (line 375)**: applying Lemma 1.4 (`hasPeriod_of_infix_dvd`) directly to the
  `g`-word `u` requires `|u| ≥ 2h`, whereas `|u| = 2h - g < 2h`; extending period `g` to `w`
  instead reflects the remaining `g` positions of a period `2h` into `u` around the essential
  centers (`isGWord_hasPeriod_ambient`), and the result also holds without `2 * g ≤ |u|`.
-/

@[expose] public section

namespace Papers.arxiv_2402_05381

section DoubleAndGWordDefs

variable {α : Type*}

/-- Predicate asserting that `w` is a double palindromic periodicity with explicit normalized
parameter pairs `(twoR₁, twoH₁)` and `(twoR₂, twoH₂)`. -/
def IsDoublePalindromicPeriodicity (w : List α) (twoR₁ twoH₁ twoR₂ twoH₂ : ℕ) : Prop :=
  IsPalindromicPeriodicityWith w twoR₁ twoH₁ ∧ IsPalindromicPeriodicityWith w twoR₂ twoH₂

lemma isDoublePalindromicPeriodicity_def (w : List α) (twoR₁ twoH₁ twoR₂ twoH₂ : ℕ) :
    IsDoublePalindromicPeriodicity w twoR₁ twoH₁ twoR₂ twoH₂ =
      (IsPalindromicPeriodicityWith w twoR₁ twoH₁ ∧
        IsPalindromicPeriodicityWith w twoR₂ twoH₂) :=
  rfl

@[simp, grind =] lemma isDoublePalindromicPeriodicity_iff {w : List α}
    {twoR₁ twoH₁ twoR₂ twoH₂ : ℕ} :
    IsDoublePalindromicPeriodicity w twoR₁ twoH₁ twoR₂ twoH₂ ↔
      IsPalindromicPeriodicityWith w twoR₁ twoH₁ ∧
        IsPalindromicPeriodicityWith w twoR₂ twoH₂ :=
  Iff.rfl

/-- Decidable instance for `IsDoublePalindromicPeriodicity`. -/
instance instDecidableIsDoublePalindromicPeriodicity [DecidableEq α] (w : List α)
    (twoR₁ twoH₁ twoR₂ twoH₂ : ℕ) :
    Decidable (IsDoublePalindromicPeriodicity w twoR₁ twoH₁ twoR₂ twoH₂) :=
  decidable_of_iff _ isDoublePalindromicPeriodicity_iff.symm

/-- Predicate asserting that `w` is a double palindromic periodicity with arbitrary integer
doubled offsets `(twoR₁, twoH₁)` and `(twoR₂, twoH₂)` normalized modulo `twoH₁` and `twoH₂`. -/
def IsDoublePalindromicPeriodicityAt (w : List α) (twoR₁ : ℤ) (twoH₁ : ℕ)
    (twoR₂ : ℤ) (twoH₂ : ℕ) : Prop :=
  IsPalindromicPeriodicityAt w twoR₁ twoH₁ ∧ IsPalindromicPeriodicityAt w twoR₂ twoH₂

lemma isDoublePalindromicPeriodicityAt_def (w : List α) (twoR₁ : ℤ) (twoH₁ : ℕ)
    (twoR₂ : ℤ) (twoH₂ : ℕ) :
    IsDoublePalindromicPeriodicityAt w twoR₁ twoH₁ twoR₂ twoH₂ =
      (IsPalindromicPeriodicityAt w twoR₁ twoH₁ ∧ IsPalindromicPeriodicityAt w twoR₂ twoH₂) :=
  rfl

@[simp, grind =] lemma isDoublePalindromicPeriodicityAt_iff {w : List α} {twoR₁ : ℤ} {twoH₁ : ℕ}
    {twoR₂ : ℤ} {twoH₂ : ℕ} :
    IsDoublePalindromicPeriodicityAt w twoR₁ twoH₁ twoR₂ twoH₂ ↔
      IsPalindromicPeriodicityAt w twoR₁ twoH₁ ∧ IsPalindromicPeriodicityAt w twoR₂ twoH₂ :=
  Iff.rfl

/-- Decidable instance for `IsDoublePalindromicPeriodicityAt`. -/
instance instDecidableIsDoublePalindromicPeriodicityAt [DecidableEq α] (w : List α)
    (twoR₁ : ℤ) (twoH₁ : ℕ) (twoR₂ : ℤ) (twoH₂ : ℕ) :
    Decidable (IsDoublePalindromicPeriodicityAt w twoR₁ twoH₁ twoR₂ twoH₂) :=
  decidable_of_iff
    (IsPalindromicPeriodicityWith w (normalizeOffset twoR₁ twoH₁) twoH₁ ∧
      IsPalindromicPeriodicityWith w (normalizeOffset twoR₂ twoH₂) twoH₂)
    (by simp only [isDoublePalindromicPeriodicityAt_iff, isPalindromicPeriodicityAt_iff])

/-- Predicate asserting that the factor `(w.drop i).take n` is a `g`-word embedded in a
palindromic periodicity `w` with parameters `(twoR, twoH)`: `w` satisfies
`IsPalindromicPeriodicityWith w twoR twoH`, `0 < n`, `i + n ≤ w.length`,
`((w.drop i).take n).Palindrome`, and
`n = twoH - Nat.gcd (Int.natAbs (2 * (i : ℤ) + (n : ℤ) + 1 - (twoR : ℤ))) twoH`. -/
def IsGWord (w : List α) (twoR twoH i n : ℕ) : Prop :=
  IsPalindromicPeriodicityWith w twoR twoH ∧ 0 < n ∧ i + n ≤ w.length ∧
    ((w.drop i).take n).Palindrome ∧
    n = twoH - Nat.gcd (Int.natAbs (2 * (i : ℤ) + (n : ℤ) + 1 - (twoR : ℤ))) twoH

lemma isGWord_def (w : List α) (twoR twoH i n : ℕ) :
    IsGWord w twoR twoH i n =
      (IsPalindromicPeriodicityWith w twoR twoH ∧ 0 < n ∧ i + n ≤ w.length ∧
        ((w.drop i).take n).Palindrome ∧
        n = twoH - Nat.gcd (Int.natAbs (2 * (i : ℤ) + (n : ℤ) + 1 - (twoR : ℤ))) twoH) :=
  rfl

@[simp, grind =] lemma isGWord_iff {w : List α} {twoR twoH i n : ℕ} :
    IsGWord w twoR twoH i n ↔
      IsPalindromicPeriodicityWith w twoR twoH ∧ 0 < n ∧ i + n ≤ w.length ∧
        ((w.drop i).take n).Palindrome ∧
        n = twoH - Nat.gcd (Int.natAbs (2 * (i : ℤ) + (n : ℤ) + 1 - (twoR : ℤ))) twoH :=
  Iff.rfl

/-- Decidable instance for `IsGWord`. -/
instance instDecidableIsGWord [DecidableEq α] (w : List α) (twoR twoH i n : ℕ) :
    Decidable (IsGWord w twoR twoH i n) :=
  decidable_of_iff _ isGWord_iff.symm

lemma IsGWord.isPalindromicPeriodicityWith {w : List α} {twoR twoH i n : ℕ}
    (h : IsGWord w twoR twoH i n) : IsPalindromicPeriodicityWith w twoR twoH :=
  h.1

lemma IsGWord.pos {w : List α} {twoR twoH i n : ℕ} (h : IsGWord w twoR twoH i n) : 0 < n :=
  h.2.1

lemma IsGWord.bound {w : List α} {twoR twoH i n : ℕ} (h : IsGWord w twoR twoH i n) :
    i + n ≤ w.length :=
  h.2.2.1

lemma IsGWord.palindrome {w : List α} {twoR twoH i n : ℕ} (h : IsGWord w twoR twoH i n) :
    ((w.drop i).take n).Palindrome :=
  h.2.2.2.1

lemma IsGWord.length_eq {w : List α} {twoR twoH i n : ℕ} (h : IsGWord w twoR twoH i n) :
    n = twoH - Nat.gcd (Int.natAbs (2 * (i : ℤ) + (n : ℤ) + 1 - (twoR : ℤ))) twoH :=
  h.2.2.2.2

/-- Length of a `g`-word is always divisible by `g`. -/
theorem IsGWord.dvd_length {w : List α} {twoR twoH i n : ℕ} (h : IsGWord w twoR twoH i n) :
    Nat.gcd (Int.natAbs (2 * (i : ℤ) + (n : ℤ) + 1 - (twoR : ℤ))) twoH ∣ n := by
  let g := Nat.gcd (Int.natAbs (2 * (i : ℤ) + (n : ℤ) + 1 - (twoR : ℤ))) twoH
  have hdvd : g ∣ twoH := Nat.gcd_dvd_right _ _
  change g ∣ n
  rw [h.length_eq]
  exact Nat.dvd_sub hdvd (dvd_refl g)

/-- Concrete example of a `12`-word of length `48` embedded in a length-`60` palindromic
periodicity with `r = 13 / 2` (`twoR = 13`) and `h = 30` (`twoH = 60`). -/
lemma isGWord_example_line_270 :
    let block : List (Fin 6) := [0, 1, 2, 3, 4, 5, 5, 4, 3, 2, 1, 0]
    let w : List (Fin 6) := (List.replicate 5 block).flatten
    IsGWord w 13 60 0 48 ∧
      Nat.gcd (Int.natAbs (2 * (0 : ℤ) + 48 + 1 - 13)) 60 = 12 := by
  decide

end DoubleAndGWordDefs

section CenterLocalization

variable {α : Type*}

private lemma gcd_natAbs_congr {a b : ℤ} {m : ℕ}
    (hmod : a % (m : ℤ) = b % (m : ℤ)) :
    Nat.gcd a.natAbs m = Nat.gcd b.natAbs m := by
  have hsub : (m : ℤ) ∣ a - b := by
    rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod, hmod, sub_self, Int.zero_emod]
  rcases hsub with ⟨q, hq⟩
  have hdiv : ∀ (q' : ℤ) (x y : ℤ), x = y + (m : ℤ) * q' →
      Nat.gcd y.natAbs m ∣ Nat.gcd x.natAbs m := fun q' x y hxy ↦ by
    refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
    have h1 : (Nat.gcd y.natAbs m : ℤ) ∣ y := Int.natCast_dvd.mpr (Nat.gcd_dvd_left y.natAbs m)
    have h2 : (Nat.gcd y.natAbs m : ℤ) ∣ (m : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right y.natAbs m)
    have h3 : (Nat.gcd y.natAbs m : ℤ) ∣ x := hxy ▸ dvd_add h1 (dvd_mul_of_dvd_left h2 q')
    exact Int.natCast_dvd.mp h3
  exact Nat.dvd_antisymm (hdiv (-q) b a (by linarith)) (hdiv q a b (by linarith))

private lemma g_eq_local {w : List α} {twoR twoH i n : ℕ} (h : IsGWord w twoR twoH i n) :
    Nat.gcd (Int.natAbs (2 * (i : ℤ) + (n : ℤ) + 1 - (twoR : ℤ))) twoH =
      Nat.gcd (Int.natAbs ((n : ℤ) + 1 -
        (normalizeOffset ((twoR : ℤ) - 2 * (i : ℤ)) twoH : ℤ))) twoH := by
  have hpos : 0 < twoH := by
    have := h.isPalindromicPeriodicityWith.one_le_twoR
    have := h.isPalindromicPeriodicityWith.twoR_le_twoH
    omega
  refine gcd_natAbs_congr ?_
  have hmod := normalizeOffset_mod (twoR := (twoR : ℤ) - 2 * (i : ℤ)) hpos
  rw [show 2 * (i : ℤ) + (n : ℤ) + 1 - (twoR : ℤ) =
      (n : ℤ) + 1 - ((twoR : ℤ) - 2 * (i : ℤ)) by omega,
    Int.sub_emod, Int.sub_emod ((n : ℤ) + 1), hmod]

private lemma g_pos_of_isGWord {w : List α} {twoR twoH i n : ℕ} (h : IsGWord w twoR twoH i n) :
    0 < Nat.gcd (Int.natAbs (2 * (i : ℤ) + (n : ℤ) + 1 - (twoR : ℤ))) twoH := by
  have hpos : 0 < twoH := by
    have := h.isPalindromicPeriodicityWith.one_le_twoR
    have := h.isPalindromicPeriodicityWith.twoR_le_twoH
    omega
  exact Nat.gcd_pos_of_pos_right _ hpos

private lemma isGWord_twoR_loc_ineqs {w : List α} {twoR twoH i n : ℕ}
    (h : IsGWord w twoR twoH i n) :
    let twoR_loc := normalizeOffset ((twoR : ℤ) - 2 * (i : ℤ)) twoH
    let g := Nat.gcd (Int.natAbs (2 * (i : ℤ) + (n : ℤ) + 1 - (twoR : ℤ))) twoH
    1 ≤ twoR_loc ∧ twoR_loc < n + 1 ∧ n + 1 < twoR_loc + twoH ∧
      twoR_loc + twoH ≤ 2 * n + 1 ∧ g ≤ twoH ∧ n + g = twoH := by
  intro twoR_loc g
  have hpos : 0 < twoH := by
    have := h.isPalindromicPeriodicityWith.one_le_twoR
    have := h.isPalindromicPeriodicityWith.twoR_le_twoH
    omega
  have h1 : 1 ≤ twoR_loc := normalizeOffset_pos hpos
  have h2 : twoR_loc ≤ twoH := normalizeOffset_le hpos
  have hg_pos : 0 < g := g_pos_of_isGWord h
  have hg_eq : g = Nat.gcd (Int.natAbs ((n : ℤ) + 1 - (twoR_loc : ℤ))) twoH := g_eq_local h
  have hg_le : g ≤ twoH := Nat.gcd_le_right _ hpos
  have hlen : n + g = twoH := by have := h.length_eq; omega
  have hn_pos : 0 < n := h.pos
  have hlt_c : twoR_loc < n + 1 := by
    by_contra hge
    have hle : n + 1 ≤ twoR_loc := by omega
    by_cases heq : twoR_loc = n + 1
    · rw [heq, show (n : ℤ) + 1 - ((n + 1 : ℕ) : ℤ) = 0 by omega,
        Int.natAbs_zero, Nat.gcd_zero_left] at hg_eq
      omega
    · have hpos_diff : 0 < twoR_loc - (n + 1) := by omega
      have hdiff_lt : twoR_loc - (n + 1) < g := by omega
      have hdvd : g ∣ twoR_loc - (n + 1) := by
        have habs : Int.natAbs ((n : ℤ) + 1 - (twoR_loc : ℤ)) = twoR_loc - (n + 1) := by omega
        rw [habs] at hg_eq
        rw [hg_eq]
        exact Nat.gcd_dvd_left _ _
      exact absurd (Nat.le_of_dvd hpos_diff hdvd) (by omega)
  have hc_lt : n + 1 < twoR_loc + twoH := by omega
  have hdvd_diff : g ∣ (n + 1) - twoR_loc := by
    have habs : Int.natAbs ((n : ℤ) + 1 - (twoR_loc : ℤ)) = (n + 1) - twoR_loc := by omega
    rw [habs] at hg_eq
    rw [hg_eq]
    exact Nat.gcd_dvd_left _ _
  have hg_le_diff : g ≤ (n + 1) - twoR_loc := Nat.le_of_dvd (by omega) hdvd_diff
  exact ⟨h1, hlt_c, hc_lt, by omega, hg_le, hlen⟩

/-- Bounds on the shifted normalized local offset `twoR_loc = normalizeOffset (twoR - 2*i) twoH`
for a `g`-word `(w.drop i).take n`: `1 ≤ twoR_loc < n + 1 < twoR_loc + twoH ≤ 2 * n + 1`. -/
theorem isGWord_twoR_loc_bounds {w : List α} {twoR twoH i n : ℕ} (h : IsGWord w twoR twoH i n) :
    let twoR_loc := normalizeOffset ((twoR : ℤ) - 2 * (i : ℤ)) twoH
    1 ≤ twoR_loc ∧ twoR_loc < n + 1 ∧ n + 1 < twoR_loc + twoH ∧
      twoR_loc + twoH ≤ 2 * n + 1 := by
  obtain ⟨h1, h2, h3, h4, _⟩ := isGWord_twoR_loc_ineqs h
  exact ⟨h1, h2, h3, h4⟩

/-- Closed-interval localization of essential centers inside a `g`-word `(w.drop i).take n`:
the essential centers `twoR + k * twoH` (`k : ℤ`) lying in `[2 * i + 1, 2 * (i + n) + 1]` are
precisely `2 * i + twoR_loc` and `2 * i + twoR_loc + twoH`. -/
theorem isGWord_essential_centers_in_closed_interval {w : List α} {twoR twoH i n : ℕ}
    (h : IsGWord w twoR twoH i n) :
    let twoR_loc := normalizeOffset ((twoR : ℤ) - 2 * (i : ℤ)) twoH
    let twoC₁ : ℤ := 2 * (i : ℤ) + (twoR_loc : ℤ)
    let twoC₂ : ℤ := 2 * (i : ℤ) + (twoR_loc : ℤ) + (twoH : ℤ)
    (∃ k₁ k₂ : ℤ, twoC₁ = (twoR : ℤ) + k₁ * (twoH : ℤ) ∧
      twoC₂ = (twoR : ℤ) + k₂ * (twoH : ℤ)) ∧
      (2 * (i : ℤ) + 1 ≤ twoC₁ ∧ twoC₁ ≤ 2 * ((i : ℤ) + (n : ℤ)) + 1) ∧
      (2 * (i : ℤ) + 1 ≤ twoC₂ ∧ twoC₂ ≤ 2 * ((i : ℤ) + (n : ℤ)) + 1) ∧
      ∀ k : ℤ,
        2 * (i : ℤ) + 1 ≤ (twoR : ℤ) + k * (twoH : ℤ) →
        (twoR : ℤ) + k * (twoH : ℤ) ≤ 2 * ((i : ℤ) + (n : ℤ)) + 1 →
        (twoR : ℤ) + k * (twoH : ℤ) = twoC₁ ∨ (twoR : ℤ) + k * (twoH : ℤ) = twoC₂ := by
  intro twoR_loc twoC₁ twoC₂
  obtain ⟨h1, h2, h3, h4, _, hlen⟩ := isGWord_twoR_loc_ineqs h
  have hpos : 0 < twoH := by
    have := h.isPalindromicPeriodicityWith.one_le_twoR
    have := h.isPalindromicPeriodicityWith.twoR_le_twoH
    omega
  have hmod : (twoR_loc : ℤ) % (twoH : ℤ) = ((twoR : ℤ) - 2 * (i : ℤ)) % (twoH : ℤ) :=
    normalizeOffset_mod hpos
  have hdvd : (twoH : ℤ) ∣ twoC₁ - (twoR : ℤ) := by
    rw [Int.dvd_iff_emod_eq_zero]
    have hsub : twoC₁ - (twoR : ℤ) = (twoR_loc : ℤ) - ((twoR : ℤ) - 2 * (i : ℤ)) := by
      dsimp only [twoC₁]; omega
    rw [hsub, Int.sub_emod, hmod, sub_self, Int.zero_emod]
  rcases hdvd with ⟨k₁, hk₁⟩
  refine ⟨⟨k₁, k₁ + 1, by dsimp only [twoC₁] at *; linarith,
      by dsimp only [twoC₂, twoC₁] at *; linarith⟩,
    ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, fun k hk_lo hk_hi ↦ ?_⟩
  have hdiff : (twoR : ℤ) + k * (twoH : ℤ) - twoC₁ = (k - k₁) * (twoH : ℤ) := by
    dsimp only [twoC₁] at *; linarith
  have hk_bd : -((twoH : ℤ)) < (k - k₁) * (twoH : ℤ) ∧
      (k - k₁) * (twoH : ℤ) < 2 * (twoH : ℤ) := by
    constructor <;> [nlinarith; nlinarith]
  have hk_range : -1 < k - k₁ ∧ k - k₁ < 2 := by
    constructor
    · by_contra hle
      have : k - k₁ ≤ -1 := by omega
      nlinarith
    · by_contra hge
      have : 2 ≤ k - k₁ := by omega
      nlinarith
  have hk_cases : k - k₁ = 0 ∨ k - k₁ = 1 := by omega
  rcases hk_cases with hc0 | hc1
  · left; dsimp only [twoC₁] at *; nlinarith
  · right; dsimp only [twoC₂, twoC₁] at *; nlinarith

/-- Half-integer containment characterization for `g`-words: `2 * i + twoR_loc` always satisfies
`FactorContainsCenter (i + 1) (i + n)`, whereas `2 * i + twoR_loc + twoH` satisfies
`FactorContainsCenter (i + 1) (i + n)` iff `twoR_loc + twoH ≤ 2 * n` (i.e. it does not land on
the excluded right endpoint `(i + n) + 1/2`). -/
theorem isGWord_essential_centers_halfInt_convention {w : List α} {twoR twoH i n : ℕ}
    (h : IsGWord w twoR twoH i n) :
    let twoR_loc := normalizeOffset ((twoR : ℤ) - 2 * (i : ℤ)) twoH
    FactorContainsCenter (i + 1) (i + n) (2 * (i : ℤ) + (twoR_loc : ℤ)) ∧
      (FactorContainsCenter (i + 1) (i + n) (2 * (i : ℤ) + (twoR_loc : ℤ) + (twoH : ℤ)) ↔
        twoR_loc + twoH ≤ 2 * n) := by
  intro twoR_loc
  obtain ⟨h1, h2, h3, h4, _⟩ := isGWord_twoR_loc_ineqs h
  rw [factorContainsCenter_iff, factorContainsCenter_iff]
  refine ⟨⟨by omega, by omega⟩, ⟨fun hfc ↦ by omega, fun hle ↦ ⟨by omega, by omega⟩⟩⟩

/-- Boundary counterexample for the half-integer convention: `w = [0, 1, 0, 0, 1, 0]` (`Fin 2`,
`twoR = 1, twoH = 6`) has `3`-word `w[1..3] = [0, 1, 0]`, whose second essential center
`r + h = 7 / 2 = n + 1 / 2` is excluded by `FactorContainsCenter 1 3`. -/
lemma lemma_3_2_boundary_counterexample :
    let w : List (Fin 2) := [0, 1, 0, 0, 1, 0]
    IsGWord w 1 6 0 3 ∧ ¬ FactorContainsCenter 1 3 (2 * (0 : ℤ) + 1 + 6) := by
  simp only [factorContainsCenter_iff]
  decide

/-- Positive-shift counterexample: on `w = List.replicate 16 (0 : Fin 2)` (`twoR = 3, twoH = 8`,
`i = 1, n = 6`), the unshifted expressions `2 * i + twoR = 5` and `2 * i + twoR + twoH = 13` are
not essential centers `3 + 8 * k` of `w`, whereas the shifted centers `2 * i + twoR_loc = 3` and
`2 * i + twoR_loc + twoH = 11` are. -/
lemma lemma_3_2_shift_counterexample :
    let w : List (Fin 2) := List.replicate 16 0
    IsGWord w 3 8 1 6 ∧
      (∀ k : ℤ, 2 * (1 : ℤ) + 3 ≠ 3 + k * 8) ∧
      (∀ k : ℤ, 2 * (1 : ℤ) + 3 + 8 ≠ 3 + k * 8) ∧
      normalizeOffset ((3 : ℤ) - 2 * 1) 8 = 1 ∧
      FactorContainsCenter 2 7 (2 * (1 : ℤ) + 1) ∧
      FactorContainsCenter 2 7 (2 * (1 : ℤ) + 1 + 8) := by
  simp only [factorContainsCenter_iff]
  refine ⟨by decide, fun k ↦ by omega, fun k ↦ by omega, by decide, by decide, by decide⟩

end CenterLocalization

section StructuralDescent

variable {α : Type*}

private lemma isGWord_slice_reflection {w : List α} {twoR twoH i n j k : ℕ}
    (h : IsGWord w twoR twoH i n) (hj : j < n) (hk : k < n)
    (hmod : ((j : ℤ) + (k : ℤ)) % (twoH : ℤ) =
      ((normalizeOffset ((twoR : ℤ) - 2 * (i : ℤ)) twoH : ℤ) - 2) % (twoH : ℤ)) :
    ((w.drop i).take n)[j]'(by
        simp only [List.length_take, List.length_drop]; have := h.bound; omega) =
      ((w.drop i).take n)[k]'(by
        simp only [List.length_take, List.length_drop]; have := h.bound; omega) := by
  have hbd := h.bound
  have hpos : 0 < twoH := by
    have := h.isPalindromicPeriodicityWith.one_le_twoR
    have := h.isPalindromicPeriodicityWith.twoR_le_twoH
    omega
  simp only [List.getElem_take, List.getElem_drop]
  refine getElem_eq_of_isPalindromicPeriodicityWith_sum_mod h.isPalindromicPeriodicityWith
    (by omega) (by omega) ?_
  have hloc := normalizeOffset_mod (twoR := (twoR : ℤ) - 2 * (i : ℤ)) hpos
  have heq_sub : (((normalizeOffset ((twoR : ℤ) - 2 * (i : ℤ)) twoH : ℤ) - 2) % (twoH : ℤ)) =
      (((twoR : ℤ) - 2 * (i : ℤ) - 2) % (twoH : ℤ)) := by
    rw [Int.sub_emod, hloc, ← Int.sub_emod]
  rw [heq_sub] at hmod
  have hsum : ((i + j : ℕ) : ℤ) + ((i + k : ℕ) : ℤ) =
      ((j : ℤ) + (k : ℤ)) + 2 * (i : ℤ) := by omega
  rw [hsum, Int.add_emod, hmod, ← Int.add_emod]
  congr 1
  omega

/-- Equivalence between `2 * (c - r_loc) = h` and `n = g` for a `g`-word. -/
theorem isGWord_eq_g_iff {w : List α} {twoR twoH i n : ℕ} (h : IsGWord w twoR twoH i n) :
    let twoR_loc := normalizeOffset ((twoR : ℤ) - 2 * (i : ℤ)) twoH
    let g := Nat.gcd (Int.natAbs (2 * (i : ℤ) + (n : ℤ) + 1 - (twoR : ℤ))) twoH
    2 * (n + 1 - twoR_loc) = twoH ↔ n = g := by
  intro twoR_loc g
  obtain ⟨_, h2, _, _, _, hlen⟩ := isGWord_twoR_loc_ineqs h
  have hg_eq : g = Nat.gcd (Int.natAbs ((n : ℤ) + 1 - (twoR_loc : ℤ))) twoH := g_eq_local h
  have habs : Int.natAbs ((n : ℤ) + 1 - (twoR_loc : ℤ)) = n + 1 - twoR_loc := by omega
  rw [habs] at hg_eq
  constructor
  · intro heq
    have hg_div : g = n + 1 - twoR_loc := by
      rw [hg_eq, ← heq]
      exact Nat.gcd_eq_left ⟨2, by omega⟩
    omega
  · intro hng
    have hg_pos : 0 < g := g_pos_of_isGWord h
    have h2h : twoH = 2 * g := by omega
    have hdvd : g ∣ n + 1 - twoR_loc := hg_eq ▸ Nat.gcd_dvd_left _ _
    have hle : n + 1 - twoR_loc ≤ g := by omega
    have hge : g ≤ n + 1 - twoR_loc := Nat.le_of_dvd (by omega) hdvd
    omega

/-- Equal-parameter base case: if `2 * (n + 1 - twoR_loc) = twoH`, then `g = twoH / 2`,
`n = g`, and the `g`-word `(w.drop i).take n` is a palindrome of length `g`. -/
theorem isGWord_case_eq {w : List α} {twoR twoH i n : ℕ} (h : IsGWord w twoR twoH i n)
    (heq : 2 * (n + 1 - normalizeOffset ((twoR : ℤ) - 2 * (i : ℤ)) twoH) = twoH) :
    let g := Nat.gcd (Int.natAbs (2 * (i : ℤ) + (n : ℤ) + 1 - (twoR : ℤ))) twoH
    g = twoH / 2 ∧ n = g ∧ ((w.drop i).take n).Palindrome ∧
      ((w.drop i).take n).length = g := by
  intro g
  have hng : n = g := (isGWord_eq_g_iff h).mp heq
  have hbd := h.bound
  have hlen : ((w.drop i).take n).length = n := by
    simp only [List.length_take, List.length_drop]; omega
  obtain ⟨_, _, _, _, _, hsum⟩ := isGWord_twoR_loc_ineqs h
  refine ⟨by omega, hng, h.palindrome, hlen.trans hng⟩

private lemma palindrome_centered_take {u : List α} (hu : u.Palindrome) {a b : ℕ}
    (hab : a + b = u.length) : ((u.drop a).take (b - a)).Palindrome := by
  rw [List.palindrome_iff_forall_getElem]
  have hlen : ((u.drop a).take (b - a)).length = b - a := by
    simp only [List.length_take, List.length_drop]; omega
  intro m hm
  rw [hlen] at hm
  simp only [hlen, List.getElem_take, List.getElem_drop]
  convert hu.getElem_eq_sub (i := a + m) (by omega) using 2
  omega

private lemma gcd_two_mul_sub_eq (x y : ℕ) :
    Nat.gcd (Int.natAbs (2 * (x : ℤ) - (y : ℤ))) x = Nat.gcd y x := by
  refine Nat.dvd_antisymm (Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _))
    (Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _))
  · rw [← Int.natCast_dvd_natCast]
    have hd1 : (Nat.gcd (Int.natAbs (2 * (x : ℤ) - (y : ℤ))) x : ℤ) ∣ 2 * (x : ℤ) - (y : ℤ) :=
      Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
    have hd2 : (Nat.gcd (Int.natAbs (2 * (x : ℤ) - (y : ℤ))) x : ℤ) ∣ (x : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
    have hsub := dvd_sub (dvd_mul_of_dvd_right hd2 2) hd1
    simpa only [show 2 * (x : ℤ) - (2 * (x : ℤ) - (y : ℤ)) = (y : ℤ) by omega] using hsub
  · rw [← Int.natCast_dvd]
    have hd1 : (Nat.gcd y x : ℤ) ∣ (y : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
    have hd2 : (Nat.gcd y x : ℤ) ∣ (x : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
    exact dvd_sub (dvd_mul_of_dvd_right hd2 2) hd1

private lemma gcd_sub_right_eq {a b : ℕ} (h : a ≤ b) : Nat.gcd b (b - a) = Nat.gcd a b := by
  refine Nat.dvd_antisymm (Nat.dvd_gcd ?_ (Nat.gcd_dvd_left _ _))
    (Nat.dvd_gcd (Nat.gcd_dvd_right _ _) ?_)
  · have hsub := Nat.dvd_sub (Nat.gcd_dvd_left b (b - a)) (Nat.gcd_dvd_right b (b - a))
    rwa [Nat.sub_sub_self h] at hsub
  · exact Nat.dvd_sub (Nat.gcd_dvd_right a b) (Nat.gcd_dvd_left a b)

/-- Structural descent across both non-equal cases: if `2 * (n + 1 - twoR_loc) ≠ twoH`, then
`u = (w.drop i).take n` has a strict prefix `u.take n'` with `n ≤ 2 * n'` and `n' < n` that is
itself a `g`-word embedded in `u` with parameter `g' = g`. -/
theorem isGWord_descent_prefix {w : List α} {twoR twoH i n : ℕ} (h : IsGWord w twoR twoH i n)
    (hne : 2 * (n + 1 - normalizeOffset ((twoR : ℤ) - 2 * (i : ℤ)) twoH) ≠ twoH) :
    let u := (w.drop i).take n
    let g := Nat.gcd (Int.natAbs (2 * (i : ℤ) + (n : ℤ) + 1 - (twoR : ℤ))) twoH
    ∃ twoR' twoH' n' : ℕ, n ≤ 2 * n' ∧ n' < n ∧ IsGWord u twoR' twoH' 0 n' ∧
      Nat.gcd (Int.natAbs ((n' : ℤ) + 1 - (twoR' : ℤ))) twoH' = g := by
  intro u g
  let twoR_loc := normalizeOffset ((twoR : ℤ) - 2 * (i : ℤ)) twoH
  obtain ⟨h1, h2, h3, h4, hg_le, hsum⟩ := isGWord_twoR_loc_ineqs h
  have hg_pos : 0 < g := g_pos_of_isGWord h
  have hg_eq : g = Nat.gcd (n + 1 - twoR_loc) twoH := by
    have hg0 : g = Nat.gcd (Int.natAbs ((n : ℤ) + 1 - (twoR_loc : ℤ))) twoH := g_eq_local h
    have habs : Int.natAbs ((n : ℤ) + 1 - (twoR_loc : ℤ)) = n + 1 - twoR_loc := by omega
    rwa [habs] at hg0
  have hbd := h.bound
  have hu_len : u.length = n := by simp only [u, List.length_take, List.length_drop]; omega
  have hu_pal : u.Palindrome := h.palindrome
  have hpos_twoH : 0 < twoH := by omega
  have htake_pal : (u.take (twoR_loc - 1)).Palindrome := by
    rw [List.palindrome_iff_forall_getElem]
    have hplen : (u.take (twoR_loc - 1)).length = twoR_loc - 1 := by
      rw [List.length_take, hu_len]; omega
    intro m hm
    rw [hplen] at hm
    simp only [hplen, List.getElem_take]
    refine isGWord_slice_reflection h (j := m) (k := twoR_loc - 2 - m) (by omega) (by omega) ?_
    rw [show (m : ℤ) + ((twoR_loc - 2 - m : ℕ) : ℤ) = (twoR_loc : ℤ) - 2 by omega]
  have hdvd_diff : g ∣ (n + 1) - twoR_loc := hg_eq ▸ Nat.gcd_dvd_left _ _
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · let twoR' := 2 * (n + 1) - twoR_loc - twoH
    let twoH' := twoR_loc + twoH - (n + 1)
    let n' := twoR_loc - 1
    have htwoR_ge2 : 2 ≤ twoR_loc := by
      by_contra hlt2
      have hr1 : twoR_loc = 1 := by omega
      rw [hr1, Nat.add_sub_cancel] at hdvd_diff
      have hgn : g ≤ n := Nat.le_of_dvd h.pos hdvd_diff
      omega
    have htwoR'_1 : 1 ≤ twoR' := by dsimp only [twoR']; omega
    have htwoR'_lt : twoR' < twoH' := by dsimp only [twoR', twoH']; omega
    have htwoH'_le : twoH' ≤ u.length := by rw [hu_len]; dsimp only [twoH']; omega
    have hdrop_pal : (u.drop twoH').Palindrome := by
      rw [List.palindrome_iff_forall_getElem]
      have hdlen : (u.drop twoH').length = n - twoH' := by rw [List.length_drop, hu_len]
      intro m hm
      rw [hdlen] at hm
      simp only [hdlen, List.getElem_drop]
      refine isGWord_slice_reflection h (j := twoH' + m)
        (k := twoH' + (n - twoH' - 1 - m)) (by omega) (by omega) ?_
      rw [show ((twoH' + m : ℕ) : ℤ) + ((twoH' + (n - twoH' - 1 - m) : ℕ) : ℤ) =
          ((twoR_loc : ℤ) - 2) + 1 * (twoH : ℤ) by dsimp only [twoH']; omega,
        Int.add_mul_emod_self_right]
    have hpref'_pal : (u.take (twoR' - 1)).Palindrome := by
      have heq_rev : u.take (twoR' - 1) = (u.drop twoH').reverse := by
        have hl1 : (u.take (twoR' - 1)).length = twoR' - 1 := by
          rw [List.length_take, hu_len]; omega
        have hl2 : (u.drop twoH').reverse.length = twoR' - 1 := by
          rw [List.length_reverse, List.length_drop, hu_len]; omega
        refine List.ext_getElem (hl1.trans hl2.symm) fun m hm₁ hm₂ ↦ ?_
        have hm : m < twoR' - 1 := by simpa only [hl1] using hm₁
        rw [List.getElem_take, List.getElem_reverse, List.getElem_drop]
        have hlen_d : (u.drop twoH').length = n - twoH' := by rw [List.length_drop, hu_len]
        simp only [hlen_d]
        convert hu_pal.getElem_eq_sub (i := m) (by rw [hu_len]; omega) using 2
        rw [hu_len]; dsimp only [twoR', twoH']; omega
      rw [heq_rev, hdrop_pal.reverse_eq]
      exact hdrop_pal
    have hinfix'_pal : ((u.drop (twoR' - 1)).take (twoH' - (twoR' - 1))).Palindrome := by
      refine palindrome_centered_take hu_pal ?_
      rw [hu_len]
      dsimp only [twoR', twoH']
      omega
    have hper_u : List.HasBoundedPeriod u twoH' := by
      refine List.hasBoundedPeriod_iff_getElem.mpr
        ⟨by omega, htwoH'_le, fun m hm ↦ ?_⟩
      have hm_n : m + twoH' < n := by rwa [← hu_len]
      have h1_pal := hu_pal.getElem_eq_sub (i := m) (by omega)
      have hdlen : (u.drop twoH').length = n - twoH' := by rw [List.length_drop, hu_len]
      have h2_pal := hdrop_pal.getElem_eq_sub (i := m) (by rw [hdlen]; omega)
      simp only [hdlen, List.getElem_drop] at h2_pal
      have h1_pal' : u[m] = u[n - 1 - m]'(by rw [hu_len]; omega) :=
        h1_pal.trans (by congr 1; omega)
      have h2_pal' : u[n - 1 - m]'(by rw [hu_len]; omega) =
          u[m + twoH']'(by rw [hu_len]; omega) :=
        (by congr 1; dsimp only [twoH']; omega :
          u[n - 1 - m]'(by rw [hu_len]; omega) =
            u[twoH' + (n - twoH' - 1 - m)]'(by rw [hu_len]; omega)).trans
          (h2_pal.symm.trans (by congr 1; omega))
      exact h1_pal'.trans h2_pal'
    have hpp_u : IsPalindromicPeriodicityWith u twoR' twoH' :=
      ⟨htwoR'_1, htwoR'_lt.le, htwoH'_le, hpref'_pal, hinfix'_pal, hper_u⟩
    have hprefix_pal : (u.take n').Palindrome := htake_pal
    have hg'_eq : Nat.gcd (Int.natAbs ((n' : ℤ) + 1 - (twoR' : ℤ))) twoH' = g := by
      have ha : (n' : ℤ) + 1 - (twoR' : ℤ) = 2 * (twoH' : ℤ) - (twoH : ℤ) := by
        dsimp only [n', twoR', twoH']; omega
      have hth : twoH' = twoH - (n + 1 - twoR_loc) := by dsimp only [twoH']; omega
      rw [ha, gcd_two_mul_sub_eq, hth, gcd_sub_right_eq (by omega), ← hg_eq]
    have hn'_len_eq : n' = twoH' - Nat.gcd (Int.natAbs (2 * (0 : ℤ) + (n' : ℤ) + 1 -
        (twoR' : ℤ))) twoH' := by
      rw [show 2 * (0 : ℤ) + (n' : ℤ) + 1 - (twoR' : ℤ) = (n' : ℤ) + 1 - (twoR' : ℤ) by omega,
        hg'_eq]
      dsimp only [n', twoH']
      omega
    have hg_dvd_n' : g ∣ n' := by
      have hd_th : g ∣ twoH' := hg'_eq ▸ Nat.gcd_dvd_right _ _
      rw [hn'_len_eq,
        show 2 * (0 : ℤ) + (n' : ℤ) + 1 - (twoR' : ℤ) = (n' : ℤ) + 1 - (twoR' : ℤ) by omega,
        hg'_eq]
      exact Nat.dvd_sub hd_th (dvd_refl g)
    have h2n'_gt : n < 2 * n' + g := by dsimp only [n']; omega
    have hn_le_2n' : n ≤ 2 * n' := by
      by_contra hlt_n
      have hdvd_sub := Nat.dvd_sub h.dvd_length (dvd_mul_of_dvd_right hg_dvd_n' 2)
      have hle := Nat.le_of_dvd (by omega) hdvd_sub
      omega
    refine ⟨twoR', twoH', n', hn_le_2n', by dsimp only [n']; omega,
      ⟨hpp_u, by dsimp only [n']; omega, by rw [hu_len]; dsimp only [n']; omega,
        by simpa only [List.drop_zero] using hprefix_pal, hn'_len_eq⟩, ?_⟩
    simpa only [zero_mul, zero_add] using hg'_eq
  · let twoR' := twoR_loc
    let twoH' := n + 1 - twoR_loc
    let n' := 2 * n + 1 - twoR_loc - twoH
    have hg_lt_diff : g < n + 1 - twoR_loc := by
      have hge := Nat.le_of_dvd (by omega) hdvd_diff
      rcases Nat.eq_or_lt_of_le hge with heq_g | hlt_g
      · omega
      · exact hlt_g
    have hn'_pos : 0 < n' := by dsimp only [n']; omega
    have h2r_le_n : 2 * twoR_loc ≤ n := by omega
    have htwoR'_1 : 1 ≤ twoR' := h1
    have htwoR'_le : twoR' ≤ twoH' := by dsimp only [twoR', twoH']; omega
    have htwoH'_le : twoH' ≤ u.length := by rw [hu_len]; dsimp only [twoH']; omega
    have hdrop_center : ((u.drop (twoR' - 1)).take (twoH' - (twoR' - 1))).Palindrome := by
      refine palindrome_centered_take hu_pal ?_
      rw [hu_len]; dsimp only [twoR', twoH']; omega
    have hper_u : List.HasBoundedPeriod u twoH' := by
      refine List.hasBoundedPeriod_iff_getElem.mpr
        ⟨by omega, htwoH'_le, fun m hm ↦ ?_⟩
      have hm_n : m + twoH' < n := by rwa [← hu_len]
      have hm_lt : m < twoR_loc - 1 := by dsimp only [twoH'] at hm_n; omega
      have href1 := isGWord_slice_reflection h (j := m) (k := twoR_loc - 2 - m)
        (by omega) (by omega) ?_
      · have href2 := hu_pal.getElem_eq_sub (i := twoR_loc - 2 - m) (by rw [hu_len]; omega)
        have href2' : u[twoR_loc - 2 - m]'(by rw [hu_len]; omega) =
            u[n - 1 - (twoR_loc - 2 - m)]'(by rw [hu_len]; omega) :=
          href2.trans (by congr 1; omega)
        have h1_u : u[m]'(by rw [hu_len]; omega) =
            u[twoR_loc - 2 - m]'(by rw [hu_len]; omega) := href1
        exact h1_u.trans (href2'.trans (by congr 1; dsimp only [twoH']; omega))
      · rw [show (m : ℤ) + ((twoR_loc - 2 - m : ℕ) : ℤ) = (twoR_loc : ℤ) - 2 by omega]
    have hpp_u : IsPalindromicPeriodicityWith u twoR' twoH' :=
      ⟨htwoR'_1, htwoR'_le, htwoH'_le, htake_pal, hdrop_center, hper_u⟩
    have hprefix_pal : (u.take n').Palindrome := by
      rw [List.palindrome_iff_forall_getElem]
      have hplen : (u.take n').length = n' := by
        rw [List.length_take, hu_len]; dsimp only [n']; omega
      intro m hm
      rw [hplen] at hm
      simp only [hplen, List.getElem_take]
      have h1_pal := hu_pal.getElem_eq_sub (i := m) (by rw [hu_len]; dsimp only [n'] at *; omega)
      have h2_pal := hu_pal.getElem_eq_sub (i := n' - 1 - m)
        (by rw [hu_len]; dsimp only [n'] at *; omega)
      have h1_pal' : u[m]'(by rw [hu_len]; dsimp only [n'] at *; omega) =
          u[n - 1 - m]'(by rw [hu_len]; dsimp only [n'] at *; omega) :=
        h1_pal.trans (by congr 1; omega)
      have h2_pal' : u[n' - 1 - m]'(by rw [hu_len]; dsimp only [n'] at *; omega) =
          u[n - 1 - (n' - 1 - m)]'(by rw [hu_len]; dsimp only [n'] at *; omega) :=
        h2_pal.trans (by congr 1; omega)
      have href := isGWord_slice_reflection h (j := n - 1 - m) (k := n - 1 - (n' - 1 - m))
        (by dsimp only [n'] at *; omega) (by dsimp only [n'] at *; omega) ?_
      · exact h1_pal'.trans (href.trans h2_pal'.symm)
      · rw [show ((n - 1 - m : ℕ) : ℤ) + ((n - 1 - (n' - 1 - m) : ℕ) : ℤ) =
            ((twoR_loc : ℤ) - 2) + 1 * (twoH : ℤ) by dsimp only [n'] at *; omega,
          Int.add_mul_emod_self_right]
    have hg'_eq : Nat.gcd (Int.natAbs ((n' : ℤ) + 1 - (twoR' : ℤ))) twoH' = g := by
      have ha : (n' : ℤ) + 1 - (twoR' : ℤ) = 2 * (twoH' : ℤ) - (twoH : ℤ) := by
        dsimp only [n', twoR', twoH']; omega
      rw [ha, gcd_two_mul_sub_eq, Nat.gcd_comm, ← hg_eq]
    have hn'_len_eq : n' = twoH' - Nat.gcd (Int.natAbs (2 * (0 : ℤ) + (n' : ℤ) + 1 -
        (twoR' : ℤ))) twoH' := by
      rw [show 2 * (0 : ℤ) + (n' : ℤ) + 1 - (twoR' : ℤ) = (n' : ℤ) + 1 - (twoR' : ℤ) by omega,
        hg'_eq]
      dsimp only [n', twoH']
      omega
    have hg_dvd_n' : g ∣ n' := by
      have hd_th : g ∣ twoH' := hg'_eq ▸ Nat.gcd_dvd_right _ _
      rw [hn'_len_eq,
        show 2 * (0 : ℤ) + (n' : ℤ) + 1 - (twoR' : ℤ) = (n' : ℤ) + 1 - (twoR' : ℤ) by omega,
        hg'_eq]
      exact Nat.dvd_sub hd_th (dvd_refl g)
    have h2n'_gt : n < 2 * n' + g := by dsimp only [n']; omega
    have hn_le_2n' : n ≤ 2 * n' := by
      by_contra hlt_n
      have hdvd_sub := Nat.dvd_sub h.dvd_length (dvd_mul_of_dvd_right hg_dvd_n' 2)
      have hle := Nat.le_of_dvd (by omega) hdvd_sub
      omega
    refine ⟨twoR', twoH', n', hn_le_2n', by dsimp only [n']; omega,
      ⟨hpp_u, hn'_pos, by rw [hu_len]; dsimp only [n']; omega,
        by simpa only [List.drop_zero] using hprefix_pal, hn'_len_eq⟩, ?_⟩
    simpa only [zero_mul, zero_add] using hg'_eq

/-- Counterexample showing the parameter discrepancy in the `2 * (c - r) > h` descent branch:
for `w = [0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0]` (`twoR = 1, twoH = 12, i = 0, n = 8, g = 4`),
the candidate parameters `twoR' = twoR = 1` and `twoC' = 2 * twoC - twoR = 17` violate both
`r' + c' = c` (`1 + 17 ≠ 9`) and `2 * c' - 1 ≤ n` (`16 > 8`), whereas the repaired parameters
`twoR' = 1`, `twoH' = 8`, `n' = 4` produce a valid `4`-word prefix. -/
lemma theorem_3_3_b_case2_erratum_counterexample :
    let w : List (Fin 2) := [0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0]
    let twoC := 2 * 0 + 8 + 1
    IsGWord w 1 12 0 8 ∧ 12 < 2 * (8 + 1 - 1) ∧
      (1 + (2 * twoC - 1) ≠ twoC) ∧ (8 < 2 * twoC - 1 - 1) ∧
      IsGWord (w.take 8) 1 8 0 4 := by
  decide

/-- Terminal square step: if a `g`-word `u = (w.drop i).take n` has a palindromic prefix
`u.take n'` with `n' < n`, `n ≤ 2 * n'`, and `n' = g`, then `n = 2 * g` and `u` is the square
`(u.take g) ++ (u.take g)`. -/
theorem isGWord_square_of_prefix_length_g {w : List α} {twoR twoH i n n' : ℕ}
    (h : IsGWord w twoR twoH i n)
    (hlt : n' < n) (hle : n ≤ 2 * n')
    (hng : n' = Nat.gcd (Int.natAbs (2 * (i : ℤ) + (n : ℤ) + 1 - (twoR : ℤ))) twoH)
    (hpref_pal : (((w.drop i).take n).take n').Palindrome) :
    let u := (w.drop i).take n
    let g := Nat.gcd (Int.natAbs (2 * (i : ℤ) + (n : ℤ) + 1 - (twoR : ℤ))) twoH
    n = 2 * g ∧ u = u.take g ++ u.take g := by
  intro u g
  have hbd := h.bound
  have hg_pos : 0 < g := g_pos_of_isGWord h
  have hdvd : g ∣ n := h.dvd_length
  rcases hdvd with ⟨k, hk⟩
  have hng' : n' = g := hng
  have hk_eq : k = 2 := by
    have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · have := h.pos; omega
      · exact hk_pos
    have hlt' : g < g * k := by rw [← hk, ← hng']; exact hlt
    have hle' : g * k ≤ 2 * g := by rw [← hk, ← hng']; exact hle
    nlinarith
  have hn_2g : n = 2 * g := by rw [hk, hk_eq, Nat.mul_comm]
  refine ⟨hn_2g, ?_⟩
  have hu_len : u.length = 2 * g := by simp only [u, List.length_take, List.length_drop]; omega
  have hpref_g : (u.take g).Palindrome := hng' ▸ hpref_pal
  have hdrop_eq : u.drop g = u.take g := by
    have hl1 : (u.drop g).length = g := by rw [List.length_drop, hu_len]; omega
    have hl2 : (u.take g).length = g := List.length_take_of_le (by omega)
    refine List.ext_getElem (hl1.trans hl2.symm) fun m hm₁ hm₂ ↦ ?_
    have hm : m < g := by simpa only [hl2] using hm₂
    rw [List.getElem_drop]
    have h1 := h.palindrome.getElem_eq_sub (i := g + m) (by rw [hu_len]; omega)
    have h2 := hpref_g.getElem_eq_sub (i := g - 1 - m) (by rw [hl2]; omega)
    have h1' : u[g + m]'(by rw [hu_len]; omega) =
        u[g - 1 - m]'(by rw [hu_len]; omega) :=
      h1.trans (by congr 1; rw [hu_len]; omega)
    have htake : (u.take g)[g - 1 - m]'(by rw [hl2]; omega) =
        u[g - 1 - m]'(by rw [hu_len]; omega) := List.getElem_take
    have h2' : (u.take g)[g - 1 - m]'(by rw [hl2]; omega) =
        (u.take g)[m]'(by rw [hl2]; omega) :=
      h2.trans (by congr 1; rw [hl2]; omega)
    exact h1'.trans (htake.symm.trans h2')
  have hsp : u = u.take g ++ u.drop g := (List.take_append_drop g u).symm
  rwa [hdrop_eq] at hsp

private lemma length_replicate_flatten {q : List α} (k : ℕ) :
    (List.replicate k q).flatten.length = k * q.length := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih, Nat.succ_mul, Nat.add_comm]

private lemma getElem_replicate_flatten {q : List α} (hq : 0 < q.length) (k i : ℕ)
    (hi : i < (List.replicate k q).flatten.length) :
    (List.replicate k q).flatten[i] = q[i % q.length]'(Nat.mod_lt i hq) := by
  induction k generalizing i with
  | zero => simp at hi
  | succ k ih =>
    have heq : (List.replicate (k + 1) q).flatten = q ++ (List.replicate k q).flatten := by
      rw [List.replicate_succ, List.flatten_cons]
    have hi_len : i < q.length + (List.replicate k q).flatten.length := by
      rw [← List.length_append, ← heq]; exact hi
    simp only [heq]
    by_cases hlt : i < q.length
    · rw [List.getElem_append_left hlt]
      congr 1
      exact (Nat.mod_eq_of_lt hlt).symm
    · have hi' : i - q.length < (List.replicate k q).flatten.length := by omega
      rw [List.getElem_append_right (by omega), ih (i - q.length) hi']
      congr 1
      have hsub : i = (i - q.length) + q.length := by omega
      conv_rhs => rw [hsub, Nat.add_mod_right]

private lemma hasPeriod_replicate_flatten {q : List α} (hq : 0 < q.length) {k : ℕ}
    (hk : 1 ≤ k) : List.HasBoundedPeriod (List.replicate k q).flatten q.length := by
  have hlen : (List.replicate k q).flatten.length = k * q.length := length_replicate_flatten k
  refine List.hasBoundedPeriod_iff_getElem.mpr
    ⟨hq, by rw [hlen]; exact Nat.le_mul_of_pos_left q.length hk, fun i hi ↦ ?_⟩
  rw [getElem_replicate_flatten hq k i (by omega), getElem_replicate_flatten hq k (i + q.length) hi]
  congr 1
  rw [Nat.add_mod_right]

private lemma palindrome_replicate_flatten {q : List α} (hq : q.Palindrome) (k : ℕ) :
    (List.replicate k q).flatten.Palindrome := by
  refine List.Palindrome.of_reverse_eq ?_
  simp only [List.reverse_flatten, List.map_replicate, List.reverse_replicate, hq.reverse_eq]

private lemma eq_replicate_flatten_of_hasPeriod {u q : List α} {g : ℕ}
    (hper : List.HasBoundedPeriod u g) (hdvd : g ∣ u.length) (hq : q = u.take g) :
    u = (List.replicate (u.length / g) q).flatten := by
  have hq_len : q.length = g := by rw [hq, List.length_take_of_le hper.le_length]
  have hq_pos : 0 < q.length := by rw [hq_len]; exact hper.pos
  have hu_len : u.length = (u.length / g) * g := by
    rw [Nat.mul_comm, Nat.mul_div_cancel' hdvd]
  have hrep_len : (List.replicate (u.length / g) q).flatten.length = u.length := by
    rw [length_replicate_flatten, hq_len, ← hu_len]
  refine List.ext_getElem hrep_len.symm fun i hi₁ hi₂ ↦ ?_
  rw [getElem_replicate_flatten hq_pos _ i hi₂]
  have hmod_lt : i % g < g := Nat.mod_lt i hper.pos
  have hper_eq := hper.getElem_eq_mod i hi₁
  have hget_q : q[i % q.length]'(Nat.mod_lt i hq_pos) =
      u[i % g]'(hmod_lt.trans_le hper.le_length) := by
    have hidx : i % q.length = i % g := by rw [hq_len]
    have hq_take : (u.take g).length = g := List.length_take_of_le hper.le_length
    have h1 : q[i % q.length]'(Nat.mod_lt i hq_pos) =
        (u.take g)[i % g]'(by rw [hq_take]; exact hmod_lt) := by
      simp only [hq, hq_take]
    exact h1.trans List.getElem_take
  exact hper_eq.trans hget_q.symm

/-- Palindromic-power extension: if a palindrome `u` of length `n` satisfies `0 < g`, `g ∣ n`,
and has a prefix `u.take n'` (`n' < n`, `n ≤ 2 * n'`) equal to `(List.replicate k q).flatten`
for a length-`g` palindrome `q` with `1 ≤ k`, then `u` has period `g` and equals
`(List.replicate (n / g) q).flatten`. -/
theorem palindrome_pow_of_prefix_pow {u q : List α} {n' k g : ℕ}
    (hu_pal : u.Palindrome) (hq_pal : q.Palindrome) (hq_len : q.length = g)
    (hg_pos : 0 < g) (hdvd_u : g ∣ u.length)
    (hlt : n' < u.length) (hle : u.length ≤ 2 * n') (hk_pos : 1 ≤ k)
    (hpref : u.take n' = (List.replicate k q).flatten) :
    List.HasBoundedPeriod u g ∧ u = (List.replicate (u.length / g) q).flatten := by
  have hn'_len : n' = k * g := by
    have hl1 : (u.take n').length = n' := List.length_take_of_le hlt.le
    have hl2 : (List.replicate k q).flatten.length = k * g := by
      rw [length_replicate_flatten, hq_len]
    rw [← hl1, hpref, hl2]
  have hlen_p : (u.take n').length = n' := List.length_take_of_le hlt.le
  have hdvd_n' : g ∣ n' := ⟨k, by rw [hn'_len, Nat.mul_comm]⟩
  have hpref_pal : (u.take n').Palindrome := by
    rw [hpref]; exact palindrome_replicate_flatten hq_pal k
  have hpref_per : List.HasBoundedPeriod (u.take n') g := by
    rw [hpref, ← hq_len]; exact hasPeriod_replicate_flatten (by omega) hk_pos
  have hsuf_eq : u.drop (u.length - n') = u.take n' := by
    have hl1 : (u.drop (u.length - n')).length = n' := by rw [List.length_drop]; omega
    refine List.ext_getElem (hl1.trans hlen_p.symm) fun m hm₁ hm₂ ↦ ?_
    have hm : m < n' := by simpa only [hlen_p] using hm₂
    rw [List.getElem_drop, List.getElem_take]
    have h1 := hu_pal.getElem_eq_sub (i := u.length - n' + m) (by omega)
    have h2 := hpref_pal.getElem_eq_sub (i := n' - 1 - m) (by rw [hlen_p]; omega)
    have h1' : u[u.length - n' + m]'(by omega) = u[n' - 1 - m]'(by omega) :=
      h1.trans (by congr 1; omega)
    have ha : u[n' - 1 - m]'(by omega) =
        (u.take n')[n' - 1 - m]'(by rw [hlen_p]; omega) := List.getElem_take.symm
    have h2' : (u.take n')[n' - 1 - m]'(by rw [hlen_p]; omega) =
        (u.take n')[m]'(by rw [hlen_p]; omega) :=
      h2.trans (by congr 1; rw [hlen_p]; omega)
    have hb : (u.take n')[m]'(by rw [hlen_p]; omega) = u[m]'(by omega) := List.getElem_take
    exact h1'.trans (ha.trans (h2'.trans hb))
  have hper_u : List.HasBoundedPeriod u g := by
    by_cases heq_2n : u.length = 2 * n'
    · have hu_split : u = u.take n' ++ u.drop (u.length - n') := by
        rw [show u.length - n' = n' by omega, List.take_append_drop]
      rw [hu_split, hsuf_eq]
      have hg_le_n' : g ≤ n' := by rw [hn'_len]; exact Nat.le_mul_of_pos_left g hk_pos
      refine List.hasBoundedPeriod_iff_getElem.mpr
        ⟨hg_pos, by rw [List.length_append, hlen_p]; omega, fun m hm ↦ ?_⟩
      rw [List.length_append, hlen_p] at hm
      by_cases hm1 : m + g < n'
      · rw [List.getElem_append_left (by rw [hlen_p]; omega),
          List.getElem_append_left (by rw [hlen_p]; omega)]
        exact hpref_per.getElem_eq_add (by rw [hlen_p]; exact hm1)
      · by_cases hm2 : n' ≤ m
        · rw [List.getElem_append_right (by rw [hlen_p]; omega),
            List.getElem_append_right (by rw [hlen_p]; omega)]
          have hstep := hpref_per.getElem_eq_add (i := m - n') (by rw [hlen_p]; omega)
          have h1_idx : (u.take n')[m - (u.take n').length]'(by rw [hlen_p]; omega) =
              (u.take n')[m - n']'(by rw [hlen_p]; omega) := by congr 1; rw [hlen_p]
          have h2_idx : (u.take n')[m - n' + g]'(by rw [hlen_p]; omega) =
              (u.take n')[m + g - (u.take n').length]'(by rw [hlen_p]; omega) := by
            congr 1; rw [hlen_p]; omega
          exact h1_idx.trans (hstep.trans h2_idx)
        · rw [List.getElem_append_left (by rw [hlen_p]; omega),
            List.getElem_append_right (by rw [hlen_p]; omega)]
          have hmod : m % g = (m + g - n') % g := by
            rcases hdvd_n' with ⟨c, hc⟩
            have hc1 : 1 ≤ c := by
              rcases Nat.eq_zero_or_pos c with rfl | hcpos
              · simp only [Nat.mul_zero] at hc; omega
              · exact hcpos
            have hcg : g ≤ c * g := Nat.le_mul_of_pos_left g hc1
            have hcn' : c * g = n' := by rw [Nat.mul_comm, ← hc]
            have h1 : m + g - n' + c * g = m + g := by omega
            rw [← Nat.add_mul_mod_self_right (m + g - n') c g, h1, Nat.add_mod_right]
          have heq := hpref_per.getElem_eq_of_mod_eq (by rw [hlen_p]; omega) (by rw [hlen_p]; omega)
            hmod
          exact heq.trans (by congr 1; rw [hlen_p])
    · have hgt_g : g ≤ 2 * n' - u.length := by
        by_contra hlt_g
        have hdvd_sub := Nat.dvd_sub (dvd_mul_of_dvd_right hdvd_n' 2) hdvd_u
        have hle_g := Nat.le_of_dvd (by omega) hdvd_sub
        omega
      let u₁ := u.take (u.length - n')
      let v := (u.drop (u.length - n')).take (2 * n' - u.length)
      let u₂ := u.drop n'
      have hu₁v : u₁ ++ v = u.take n' := by
        dsimp only [u₁, v]
        rw [← List.take_add, show u.length - n' + (2 * n' - u.length) = n' by omega]
      have hvu₂ : v ++ u₂ = u.drop (u.length - n') := by
        dsimp only [v, u₂]
        have heq_drop : u.drop n' = (u.drop (u.length - n')).drop (2 * n' - u.length) := by
          rw [List.drop_drop, show u.length - n' + (2 * n' - u.length) = n' by omega]
        rw [heq_drop, List.take_append_drop]
      have hu_eq : u = u₁ ++ v ++ u₂ := by
        rw [List.append_assoc, hvu₂, show u₁ = u.take (u.length - n') from rfl,
          List.take_append_drop]
      have hv_len : g ≤ v.length := by
        simp only [v, List.length_take, List.length_drop]; omega
      rw [hu_eq]
      refine hasPeriod_append_append_of_overlap ?_ ?_ hv_len
      · rwa [hu₁v]
      · rwa [hvu₂, hsuf_eq]
  have htake_q : q = u.take g := by
    have hq_le_n' : g ≤ n' := by rw [hn'_len]; exact Nat.le_mul_of_pos_left g hk_pos
    have ht := congrArg (List.take g) hpref
    rw [List.take_take, Nat.min_eq_left hq_le_n'] at ht
    have hk_eq : k = 1 + (k - 1) := by omega
    rw [hk_eq, Nat.add_comm 1 (k - 1), List.replicate_succ, List.flatten_cons,
      List.take_left' hq_len] at ht
    exact ht.symm
  exact ⟨hper_u, eq_replicate_flatten_of_hasPeriod hper_u hdvd_u htake_q⟩

/-- Periodicity of every `g`-word (unconditional, covering both `n = g` and `2 * g ≤ n`): every
`g`-word `u = (w.drop i).take n` is a positive power of a length-`g` palindrome and therefore has
period `g` and is a palindromic periodicity of period `g`. -/
theorem isGWord_eq_pow_palindrome {w : List α} {twoR twoH i n : ℕ}
    (h : IsGWord w twoR twoH i n) :
    let u := (w.drop i).take n
    let g := Nat.gcd (Int.natAbs (2 * (i : ℤ) + (n : ℤ) + 1 - (twoR : ℤ))) twoH
    (∃ q : List α, q.Palindrome ∧ q.length = g ∧ 1 ≤ n / g ∧
        u = (List.replicate (n / g) q).flatten) ∧
      List.HasBoundedPeriod u g ∧ IsPalindromicPeriodicityOfPeriod u g := by
  classical
  suffices hmain : ∀ m : ℕ, ∀ {w' : List α} {twoR' twoH' i' n' : ℕ},
      n' ≤ m → IsGWord w' twoR' twoH' i' n' →
      let u' := (w'.drop i').take n'
      let g' := Nat.gcd (Int.natAbs (2 * (i' : ℤ) + (n' : ℤ) + 1 - (twoR' : ℤ))) twoH'
      (∃ q : List α, q.Palindrome ∧ q.length = g' ∧ 1 ≤ n' / g' ∧
          u' = (List.replicate (n' / g') q).flatten) ∧
        List.HasBoundedPeriod u' g' ∧ IsPalindromicPeriodicityOfPeriod u' g' by
    exact hmain n le_rfl h
  intro m
  induction m with
  | zero =>
    intro w' twoR' twoH' i' n' hle h'
    exfalso; have := h'.pos; omega
  | succ m ih =>
    intro w' twoR' twoH' i' n' hle h' u' g'
    have hbd' := h'.bound
    have hg'_pos : 0 < g' := g_pos_of_isGWord h'
    have hu'_len : u'.length = n' := by
      simp only [u', List.length_take, List.length_drop]; omega
    by_cases hcase :
        2 * (n' + 1 - normalizeOffset ((twoR' : ℤ) - 2 * (i' : ℤ)) twoH') = twoH'
    · obtain ⟨_, hn_g, hu_pal, hu_g⟩ := isGWord_case_eq h' hcase
      have hdiv1 : n' / g' = 1 := by rw [hn_g, Nat.div_self hg'_pos]
      have hper : List.HasBoundedPeriod u' g' := by
        have h0 : List.HasBoundedPeriod u' u'.length :=
          List.hasBoundedPeriod_length (by rw [hu_g]; exact hg'_pos)
        rwa [hu_g] at h0
      have hpp : IsPalindromicPeriodicityOfPeriod u' g' :=
        isPalindromicPeriodicityOfPeriod_of_palindrome_hasPeriod hu_pal hper
      refine ⟨⟨u', hu_pal, hu_g, by omega, ?_⟩, hper, hpp⟩
      rw [hdiv1, List.replicate_one, List.flatten_singleton]
    · obtain ⟨twoR'', twoH'', n'', hn_2n'', hn''_lt, hgword'', hg''_eq⟩ :=
        isGWord_descent_prefix h' hcase
      have hrec := ih (by omega : n'' ≤ m) hgword''
      simp only [List.drop_zero] at hrec
      have hg''_eq' : Nat.gcd (Int.natAbs (2 * ((0 : ℕ) : ℤ) + (n'' : ℤ) + 1 - (twoR'' : ℤ)))
          twoH'' = g' := by
        simpa only [Nat.cast_zero, mul_zero, zero_add] using hg''_eq
      simp only [hg''_eq'] at hrec
      rcases hrec with ⟨⟨q, hq_pal, hq_len, hk_pos, hu''_rep⟩, _, _⟩
      have hper_and_rep := palindrome_pow_of_prefix_pow (u := u') (q := q)
        (n' := n'') (k := n'' / g') (g := g')
        h'.palindrome hq_pal hq_len hg'_pos (by rw [hu'_len]; exact h'.dvd_length)
        (by rw [hu'_len]; exact hn''_lt) (by rw [hu'_len]; exact hn_2n'') hk_pos hu''_rep
      rw [hu'_len] at hper_and_rep
      have hk'_pos : 1 ≤ n' / g' := Nat.div_pos (Nat.le_of_dvd h'.pos h'.dvd_length) hg'_pos
      have hpp : IsPalindromicPeriodicityOfPeriod u' g' :=
        isPalindromicPeriodicityOfPeriod_of_palindrome_hasPeriod h'.palindrome hper_and_rep.1
      exact ⟨⟨q, hq_pal, hq_len, hk'_pos, hper_and_rep.2⟩, hper_and_rep.1, hpp⟩

/-- Period-division transfer for palindromic periodicities: if `w` is a palindromic periodicity
with `(twoR, twoH)`, `w` has period `g`, and `g ∣ twoH`, then `w` satisfies
`IsPalindromicPeriodicityAt w (twoR : ℤ) g`. -/
theorem isPalindromicPeriodicityAt_of_dvd_hasPeriod {w : List α} {twoR twoH g : ℕ}
    (hpp : IsPalindromicPeriodicityWith w twoR twoH) (hg : List.HasBoundedPeriod w g)
    (hdvd : g ∣ twoH) :
    IsPalindromicPeriodicityAt w (twoR : ℤ) g := by
  have hg_pos := hg.pos
  have hg_le := hg.le_length
  have htwoH_pos : 0 < twoH := by
    have := hpp.one_le_twoR; have := hpp.twoR_le_twoH; omega
  have htwoH_le := hpp.twoH_le_length
  let twoR_g := normalizeOffset (twoR : ℤ) g
  have hr1 : 1 ≤ twoR_g := normalizeOffset_pos hg_pos
  have hr2 : twoR_g ≤ g := normalizeOffset_le hg_pos
  have hsym : ∀ (a b : ℕ) (ha : a < g) (hb : b < g),
      ((a : ℤ) + (b : ℤ)) % (g : ℤ) = ((twoR_g : ℤ) - 2) % (g : ℤ) →
      w[a]'(ha.trans_le hg_le) = w[b]'(hb.trans_le hg_le) := by
    intro a b ha hb hmod
    have hmod_r : ((twoR_g : ℤ) - 2) % (g : ℤ) = ((twoR : ℤ) - 2) % (g : ℤ) := by
      rw [Int.sub_emod, normalizeOffset_mod hg_pos, ← Int.sub_emod]
    rw [hmod_r] at hmod
    have hdvd_diff : (g : ℤ) ∣ (a : ℤ) + (b : ℤ) - ((twoR : ℤ) - 2) := by
      rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod, hmod, sub_self, Int.zero_emod]
    rcases hdvd_diff with ⟨q, hq⟩
    let a' := Int.toNat (((a : ℤ) - (g : ℤ) * q) % (twoH : ℤ))
    have ha'_lt : a' < twoH := by
      have hnn := Int.emod_nonneg ((a : ℤ) - (g : ℤ) * q) (Int.natCast_ne_zero.mpr htwoH_pos.ne')
      have hlt := Int.emod_lt_of_pos ((a : ℤ) - (g : ℤ) * q) (Int.natCast_pos.mpr htwoH_pos)
      omega
    have ha'_w : a' < w.length := ha'_lt.trans_le htwoH_le
    have ha'_cast : (a' : ℤ) = ((a : ℤ) - (g : ℤ) * q) % (twoH : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.mpr htwoH_pos.ne'))
    have ha'_mod_g : a' % g = a % g := by
      have hdvd_z : (g : ℤ) ∣ (twoH : ℤ) := Int.natCast_dvd_natCast.mpr hdvd
      have h1 : (a' : ℤ) % (g : ℤ) = (((a : ℤ) - (g : ℤ) * q) % (twoH : ℤ)) % (g : ℤ) :=
        congrArg (· % (g : ℤ)) ha'_cast
      rw [Int.emod_emod_of_dvd _ hdvd_z, Int.sub_emod, Int.mul_emod_right, sub_zero,
        Int.emod_emod] at h1
      exact_mod_cast h1
    have hsum_twoH : ((a' : ℤ) + (b : ℤ)) % (twoH : ℤ) = ((twoR : ℤ) - 2) % (twoH : ℤ) := by
      rw [Int.add_emod, ha'_cast, Int.emod_emod, ← Int.add_emod]
      congr 1
      omega
    have hw_a : w[a]'(ha.trans_le hg_le) = w[a']'ha'_w :=
      hg.getElem_eq_of_mod_eq (ha.trans_le hg_le) ha'_w ha'_mod_g.symm
    have hw_b : w[a']'ha'_w = w[b]'(hb.trans_le hg_le) :=
      getElem_eq_of_isPalindromicPeriodicityWith_sum_mod hpp ha'_w (hb.trans_le hg_le) hsum_twoH
    exact hw_a.trans hw_b
  rw [isPalindromicPeriodicityAt_iff]
  change IsPalindromicPeriodicityWith w twoR_g g
  rw [isPalindromicPeriodicityWith_iff]
  refine ⟨hr1, hr2, hg_le, ?_, ?_, hg⟩
  · rw [List.palindrome_iff_forall_getElem]
    have hplen : (w.take (twoR_g - 1)).length = twoR_g - 1 := List.length_take_of_le (by omega)
    intro i hi
    rw [hplen] at hi
    simp only [hplen, List.getElem_take]
    refine hsym i (twoR_g - 2 - i) (by omega) (by omega) ?_
    rw [show (i : ℤ) + ((twoR_g - 2 - i : ℕ) : ℤ) = (twoR_g : ℤ) - 2 by omega]
  · rw [List.palindrome_iff_forall_getElem]
    have hslen : ((w.drop (twoR_g - 1)).take (g - (twoR_g - 1))).length = g - (twoR_g - 1) := by
      simp only [List.length_take, List.length_drop]; omega
    intro i hi
    rw [hslen] at hi
    simp only [hslen, List.getElem_take, List.getElem_drop]
    have heq := hsym (twoR_g - 1 + i) (g - 1 - i) (by omega) (by omega) ?_
    · convert heq using 2; omega
    · rw [show ((twoR_g - 1 + i : ℕ) : ℤ) + ((g - 1 - i : ℕ) : ℤ) =
          ((twoR_g : ℤ) - 2) + 1 * (g : ℤ) by omega, Int.add_mul_emod_self_right]

/-- Ambient period extension from an embedded `g`-word (unconditional without requiring
`2 * g ≤ n`): if `(w.drop i).take n` is a `g`-word in a palindromic periodicity `w` with
parameters `(twoR, twoH)`, then `w` itself has period `g`. -/
theorem isGWord_hasPeriod_ambient {w : List α} {twoR twoH i n : ℕ}
    (h : IsGWord w twoR twoH i n) :
    List.HasBoundedPeriod w
      (Nat.gcd (Int.natAbs (2 * (i : ℤ) + (n : ℤ) + 1 - (twoR : ℤ))) twoH) := by
  let g := Nat.gcd (Int.natAbs (2 * (i : ℤ) + (n : ℤ) + 1 - (twoR : ℤ))) twoH
  let twoR_loc := normalizeOffset ((twoR : ℤ) - 2 * (i : ℤ)) twoH
  let u := (w.drop i).take n
  have hpp := h.isPalindromicPeriodicityWith
  have hbd := h.bound
  have hu_len : u.length = n := by simp only [u, List.length_take, List.length_drop]; omega
  obtain ⟨_, h2_loc, h3_loc, h4_loc, hg_le_twoH, hsum⟩ := isGWord_twoR_loc_ineqs h
  have hg_pos : 0 < g := g_pos_of_isGWord h
  have hdvd_twoH : g ∣ twoH := Nat.gcd_dvd_right _ _
  have hdvd_n : g ∣ n := h.dvd_length
  have hg_le_n : g ≤ n := Nat.le_of_dvd h.pos hdvd_n
  have hg_le_w : g ≤ w.length := hg_le_twoH.trans hpp.twoH_le_length
  have htwoH_pos : 0 < twoH := by omega
  have hg_eq_loc : g = Nat.gcd (n + 1 - twoR_loc) twoH := by
    have hg0 : g = Nat.gcd (Int.natAbs ((n : ℤ) + 1 - (twoR_loc : ℤ))) twoH := g_eq_local h
    have habs : Int.natAbs ((n : ℤ) + 1 - (twoR_loc : ℤ)) = n + 1 - twoR_loc := by omega
    rwa [habs] at hg0
  have hdvd_diff : g ∣ (n + 1) - twoR_loc := hg_eq_loc ▸ Nat.gcd_dvd_left _ _
  have hu_per : List.HasBoundedPeriod u g := (isGWord_eq_pow_palindrome h).2.1
  have hval : ∀ (m : ℕ) (hm : m < w.length),
      let k := Int.toNat (((m : ℤ) - (i : ℤ)) % (twoH : ℤ))
      w[m]'hm = u[k % g]'((Nat.mod_lt k hg_pos).trans_le (by rw [hu_len]; exact hg_le_n)) := by
    intro m hm k
    have hk_lt : k < twoH := by
      have hlt := Int.emod_lt_of_pos ((m : ℤ) - (i : ℤ)) (Int.natCast_pos.mpr htwoH_pos)
      have hnn := Int.emod_nonneg ((m : ℤ) - (i : ℤ)) (Int.natCast_ne_zero.mpr htwoH_pos.ne')
      omega
    have hk_cast : (k : ℤ) = ((m : ℤ) - (i : ℤ)) % (twoH : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.mpr htwoH_pos.ne'))
    have hmod_ik : (i + k) % twoH = m % twoH := by
      have h1 : ((i + k : ℕ) : ℤ) % (twoH : ℤ) = (m : ℤ) % (twoH : ℤ) := by
        rw [Nat.cast_add, Int.add_emod, hk_cast, Int.emod_emod, ← Int.add_emod,
          show (i : ℤ) + ((m : ℤ) - (i : ℤ)) = (m : ℤ) by omega]
      exact_mod_cast h1
    by_cases hk_n : k < n
    · have hik_lt : i + k < w.length := by omega
      have hw_eq : w[m]'hm = w[i + k]'hik_lt :=
        hpp.hasPeriod.getElem_eq_of_mod_eq hm hik_lt hmod_ik.symm
      have hu_eq : w[i + k]'hik_lt = u[k]'(by rw [hu_len]; exact hk_n) := by
        simp only [u, List.getElem_take, List.getElem_drop]
      have hper_eq := hu_per.getElem_eq_mod k (by rw [hu_len]; exact hk_n)
      exact hw_eq.trans (hu_eq.trans hper_eq)
    · let j := twoR_loc + twoH - 2 - k
      have hj_lt : j < n := by dsimp only [j]; omega
      have hij_lt : i + j < w.length := by omega
      let m₀ := m % twoH
      have hm₀_lt : m₀ < twoH := Nat.mod_lt m htwoH_pos
      have hm₀_w : m₀ < w.length := hm₀_lt.trans_le hpp.twoH_le_length
      have hw_m₀ : w[m]'hm = w[m₀]'hm₀_w := hpp.hasPeriod.getElem_eq_mod m hm
      have hsum_twoH : ((m₀ : ℤ) + ((i + j : ℕ) : ℤ)) % (twoH : ℤ) =
          ((twoR : ℤ) - 2) % (twoH : ℤ) := by
        have hm₀_mod : (m₀ : ℤ) % (twoH : ℤ) = ((i : ℤ) + (k : ℤ)) % (twoH : ℤ) := by
          have : m₀ % twoH = (i + k) % twoH := (Nat.mod_mod m twoH).trans hmod_ik.symm
          exact_mod_cast this
        have hloc_mod : (twoR_loc : ℤ) % (twoH : ℤ) = ((twoR : ℤ) - 2 * (i : ℤ)) % (twoH : ℤ) :=
          normalizeOffset_mod htwoH_pos
        rw [Int.add_emod, hm₀_mod, ← Int.add_emod,
          show (i : ℤ) + (k : ℤ) + ((i + j : ℕ) : ℤ) =
            2 * (i : ℤ) + (twoR_loc : ℤ) - 2 + 1 * (twoH : ℤ) by dsimp only [j]; omega,
          Int.add_mul_emod_self_right, Int.sub_emod, Int.add_emod, hloc_mod, ← Int.add_emod,
          ← Int.sub_emod]
        congr 1
        omega
      have hw_ref : w[m₀]'hm₀_w = w[i + j]'hij_lt :=
        getElem_eq_of_isPalindromicPeriodicityWith_sum_mod hpp hm₀_w hij_lt hsum_twoH
      have hu_j : w[i + j]'hij_lt = u[j]'(by rw [hu_len]; exact hj_lt) := by
        simp only [u, List.getElem_take, List.getElem_drop]
      have hu_pal := h.palindrome.getElem_eq_sub (i := j) (by rw [hu_len]; exact hj_lt)
      have hu_pal' : u[j]'(by rw [hu_len]; exact hj_lt) =
          u[n - 1 - j]'(by rw [hu_len]; omega) :=
        hu_pal.trans (by congr 1; rw [hu_len])
      have hmod_mir : (n - 1 - j) % g = k % g := by
        have hle_loc : twoR_loc ≤ n + 1 := h2_loc.le
        have hdvd_diff_z : (g : ℤ) ∣ (n : ℤ) + 1 - (twoR_loc : ℤ) := by
          have := Int.natCast_dvd_natCast.mpr hdvd_diff
          rwa [Nat.cast_sub hle_loc, Nat.cast_add, Nat.cast_one] at this
        have hdvd_twoH_z : (g : ℤ) ∣ (twoH : ℤ) := Int.natCast_dvd_natCast.mpr hdvd_twoH
        have hsub_z : (g : ℤ) ∣ ((n - 1 - j : ℕ) : ℤ) - (k : ℤ) := by
          have heq_diff : ((n - 1 - j : ℕ) : ℤ) - (k : ℤ) =
              ((n : ℤ) + 1 - (twoR_loc : ℤ)) - (twoH : ℤ) := by
            dsimp only [j]; omega
          rw [heq_diff]
          exact dvd_sub hdvd_diff_z hdvd_twoH_z
        have hmod_z : ((n - 1 - j : ℕ) : ℤ) % (g : ℤ) = (k : ℤ) % (g : ℤ) := by
          rw [Int.dvd_iff_emod_eq_zero] at hsub_z
          rw [← Int.sub_add_cancel ((n - 1 - j : ℕ) : ℤ) (k : ℤ), Int.add_emod, hsub_z,
            zero_add, Int.emod_emod]
        exact_mod_cast hmod_z
      have hu_per_eq := hu_per.getElem_eq_of_mod_eq
        (i := n - 1 - j) (j := k % g) (by rw [hu_len]; omega)
        ((Nat.mod_lt k hg_pos).trans_le (by rw [hu_len]; exact hg_le_n))
        (by rw [hmod_mir, Nat.mod_mod])
      exact hw_m₀.trans (hw_ref.trans (hu_j.trans (hu_pal'.trans hu_per_eq)))
  refine List.hasBoundedPeriod_iff_getElem.mpr ⟨hg_pos, hg_le_w, fun m hm ↦ ?_⟩
  have h1 := hval m (by omega)
  have h2 := hval (m + g) hm
  have hk_mod : Int.toNat (((m : ℤ) - (i : ℤ)) % (twoH : ℤ)) % g =
      Int.toNat ((((m + g : ℕ) : ℤ) - (i : ℤ)) % (twoH : ℤ)) % g := by
    have hnn₁ := Int.emod_nonneg ((m : ℤ) - (i : ℤ)) (Int.natCast_ne_zero.mpr htwoH_pos.ne')
    have hnn₂ := Int.emod_nonneg (((m + g : ℕ) : ℤ) - (i : ℤ))
      (Int.natCast_ne_zero.mpr htwoH_pos.ne')
    have hdvd_z : (g : ℤ) ∣ (twoH : ℤ) := Int.natCast_dvd_natCast.mpr hdvd_twoH
    have hz : ((Int.toNat (((m : ℤ) - (i : ℤ)) % (twoH : ℤ)) : ℕ) : ℤ) % (g : ℤ) =
        ((Int.toNat ((((m + g : ℕ) : ℤ) - (i : ℤ)) % (twoH : ℤ)) : ℕ) : ℤ) % (g : ℤ) := by
      rw [Int.toNat_of_nonneg hnn₁, Int.toNat_of_nonneg hnn₂, Int.emod_emod_of_dvd _ hdvd_z,
        Int.emod_emod_of_dvd _ hdvd_z,
        show (((m + g : ℕ) : ℤ) - (i : ℤ)) = ((m : ℤ) - (i : ℤ)) + 1 * (g : ℤ) by omega,
        Int.add_mul_emod_self_right]
    exact_mod_cast hz
  rw [h1, h2]
  congr 1

/-- Ambient palindromic-periodicity extension: an ambient palindromic periodicity `w` containing
a `g`-word is itself a palindromic periodicity with period `g` at offset `twoR`. -/
theorem isGWord_isPalindromicPeriodicityAt_ambient {w : List α} {twoR twoH i n : ℕ}
    (h : IsGWord w twoR twoH i n) :
    IsPalindromicPeriodicityAt w (twoR : ℤ)
        (Nat.gcd (Int.natAbs (2 * (i : ℤ) + (n : ℤ) + 1 - (twoR : ℤ))) twoH) ∧
      IsPalindromicPeriodicityOfPeriod w
        (Nat.gcd (Int.natAbs (2 * (i : ℤ) + (n : ℤ) + 1 - (twoR : ℤ))) twoH) := by
  have hat := isPalindromicPeriodicityAt_of_dvd_hasPeriod h.isPalindromicPeriodicityWith
    (isGWord_hasPeriod_ambient h) (Nat.gcd_dvd_right _ _)
  exact ⟨hat, isPalindromicPeriodicityOfPeriod_iff_exists_isPalindromicPeriodicityWith.mpr
    ⟨_, isPalindromicPeriodicityAt_iff.mp hat⟩⟩

end StructuralDescent

end Papers.arxiv_2402_05381
