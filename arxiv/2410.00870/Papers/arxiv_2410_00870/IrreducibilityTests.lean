module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malcolm Hoong Wai Chen, "Elementary
   characterization of the Galois groups of $x^{12}+ax^6+b$", arXiv:2410.00870,
   https://arxiv.org/abs/2410.00870. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Int.Interval
public import Papers.arxiv_2410_00870.QuarticSextic

import PaperLib.FieldTheory.GaloisGroups.CompositionNorm
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Dodecic Irreducibility Criterion, Square-Extension Formulation, and Concrete Irreducibility

This module establishes rational square, cube, and depressed-cubic irreducibility tests over `ℚ`,
proves the equivalence between the field-extension `√b` formulation and the purely rational
square-root formulation of the simple-extension squareness condition, exhibits a concrete
reducible-biquadratic counterexample over `ℝ` when irreducibility of `x⁴ + a x² + b` is omitted,
proves the complete coefficient criterion for irreducibility of `x¹² + a x⁶ + b ∈ ℚ[x]` via
Schinzel--Capelli composition over `AdjoinRoot (x² + a x + b)`, and proves irreducibility of all
seventeen example dodecics together with the irreducibility or reducibility of their Cavallo cubic
resolvents.

## Main declarations

- `not_isSquare_rat_of_neg`, `not_isSquare_intCast_of_between`, `not_isCube_intCast_of_between`,
  `irreducible_cubic_of_no_int_root`: arithmetic non-square, non-cube, and depressed-cubic
  irreducibility criteria over `ℚ`.
- `exists_rat_sq_mul_neg_add_two_sqrt_iff`: equivalence between the `ℚ`-algebra `√b` squareness
  condition and the rational witness condition `∃ s : ℚ, s ^ 2 = b ∧ ...`.
- `quarticBiquad_reducible_counterexample`: genuine-carrier counterexample `x⁴ - 5 x² + 6` with
  root `θ = √2 ∈ ℝ` and `r = 2` when irreducibility of `quarticBiquad a b` is omitted.
- `irreducible_X_pow_six_sub_C_iff`, `irreducible_dodecicTrinomial_iff`: general irreducibility
  criteria for `X ^ 6 - C α` over an arbitrary field and `dodecicTrinomial a b` over `ℚ`.
- `irreducible_cavalloCubic_of_irreducible_dodecic_of_isCube`: automatic irreducibility of
  `cavalloCubic a b` whenever `dodecicTrinomial a b` is irreducible and `b` is a rational cube.
- `irreducible_dodecicTrinomial_*` and `(not_)irreducible_cavalloCubic_*`: verified irreducibility
  and Cavallo cubic status for all seventeen parameter pairs `(a, b)`.

## Source correspondence

Corresponds to `dodecics-v2.tex` (`arXiv:2410.00870v2`):

- Proposition `\label{capelli}` (specialized to `X ^ 6` and `dodecicTrinomial a b`):
  `irreducible_X_pow_six_sub_C_iff`, `irreducible_dodecicTrinomial_iff`.
- Lemma `\label{squarelem}` and Proposition `\label{prop2}` (`√b` formulation equivalence):
  `exists_rat_sq_mul_neg_add_two_sqrt_iff`.
- Proposition `\label{dodecicgal}` and Table `\label{tabley2}` (all 17 numerical witnesses):
  `irreducible_dodecicTrinomial_8_8` through `irreducible_dodecicTrinomial_1_2` and companion
  `cavalloCubic` theorems.

## Formalization Notes

In `dodecics-v2.tex` (`arXiv:2410.00870v2`), the printed statement
of Lemma `\label{squarelem}` (line 170) omits the standing hypothesis that
`f(x) = x⁴ + a x² + b ∈ ℚ[x]` is irreducible over `ℚ` (used immediately in its proof via transitive
Galois action on the roots). `quarticBiquad_reducible_counterexample` demonstrates on
`f(x) = x⁴ - 5 x² + 6 = (x² - 2)(x² - 3)`, `θ = √2 ∈ ℝ`, and `r = 2` that the forward implication
fails without irreducibility.
-/

public section

namespace Papers.arxiv_2410_00870

open Polynomial
open scoped IntermediateField

/-! ### 1. Arithmetic tests for squares, cubes, and depressed cubics over `ℚ` -/

/-- A strictly negative rational number is not a square in `ℚ`. -/
theorem not_isSquare_rat_of_neg {q : ℚ} (hq : q < 0) : ¬ IsSquare q := by
  rintro ⟨u, rfl⟩
  linarith [mul_self_nonneg u]

/-- If `u : ℚ` satisfies `u ^ d = (n : ℚ)` for `n : ℤ` and `d ≠ 0`, then `u.num ^ d = n`. -/
private lemma rat_num_pow_eq_of_pow_eq_intCast {u : ℚ} {n : ℤ} {d : ℕ} (hd : d ≠ 0)
    (hu : u ^ d = (n : ℚ)) : u.num ^ d = n := by
  have hden_ne : (u.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr u.den_nz
  have hdiv : ((u.num : ℚ) / (u.den : ℚ)) ^ d = (n : ℚ) := by
    rwa [Rat.num_div_den]
  rw [div_pow, div_eq_iff (pow_ne_zero d hden_ne)] at hdiv
  have hint : u.num ^ d = n * (u.den : ℤ) ^ d := by
    exact_mod_cast hdiv
  have hnat : u.num.natAbs ^ d = n.natAbs * u.den ^ d := by
    have h1 := congr_arg Int.natAbs hint
    rwa [Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at h1
  have hdvd : u.den ∣ u.num.natAbs ^ d := by
    rw [hnat]
    exact dvd_mul_of_dvd_right (dvd_pow_self u.den hd) n.natAbs
  have hcop : Nat.Coprime (u.num.natAbs ^ d) u.den := u.reduced.pow_left d
  have hg : u.den ∣ Nat.gcd (u.num.natAbs ^ d) u.den := Nat.dvd_gcd hdvd (dvd_refl u.den)
  rw [hcop.gcd_eq_one] at hg
  have hden1 : u.den = 1 := Nat.eq_one_of_dvd_one hg
  rw [hden1, Nat.cast_one, one_pow, mul_one] at hint
  exact hint

/-- An integer `n` strictly between consecutive non-negative integer squares `k²` and `(k + 1)²`
is not a square in `ℚ`. -/
theorem not_isSquare_intCast_of_between {n k : ℤ} (hk : 0 ≤ k)
    (h1 : k ^ 2 < n) (h2 : n < (k + 1) ^ 2) : ¬ IsSquare (n : ℚ) := by
  rintro ⟨u, hu⟩
  have hm : u.num ^ 2 = n :=
    rat_num_pow_eq_of_pow_eq_intCast (by decide) (by linear_combination -hu)
  have habs_sq : |u.num| ^ 2 = n := by rw [sq_abs, hm]
  have habs_nn : 0 ≤ |u.num| := abs_nonneg u.num
  by_cases hle : |u.num| ≤ k
  · nlinarith
  · have hge : k + 1 ≤ |u.num| := by omega
    nlinarith

/-- An integer `n` strictly between consecutive integer cubes `k³` and `(k + 1)³` is not a cube in
`ℚ`. -/
theorem not_isCube_intCast_of_between {n k : ℤ}
    (h1 : k ^ 3 < n) (h2 : n < (k + 1) ^ 3) : ¬ IsCube (n : ℚ) := by
  rw [isCube_iff]
  rintro ⟨u, hu⟩
  have hm : u.num ^ 3 = n := rat_num_pow_eq_of_pow_eq_intCast (by decide) hu.symm
  set m : ℤ := u.num
  by_cases hle : m ≤ k
  · have hdiff : 0 ≤ 4 * (k ^ 3 - m ^ 3) := by
      have hid : 4 * (k ^ 3 - m ^ 3) = (k - m) * ((2 * k + m) ^ 2 + 3 * m ^ 2) := by ring
      rw [hid]
      exact mul_nonneg (by omega) (by positivity)
    omega
  · have hge : k + 1 ≤ m := by omega
    have hdiff : 0 ≤ 4 * (m ^ 3 - (k + 1) ^ 3) := by
      have hid : 4 * (m ^ 3 - (k + 1) ^ 3) =
          (m - (k + 1)) * ((2 * m + (k + 1)) ^ 2 + 3 * (k + 1) ^ 2) := by ring
      rw [hid]
      exact mul_nonneg (by omega) (by positivity)
    omega

/-- A monic depressed cubic `X³ + p X + q` with integer coefficients and `q ≠ 0` is irreducible
over `ℚ` whenever `m³ + p m + q ≠ 0` for every integer `m ∈ [-|q|, |q|]`. -/
theorem irreducible_cubic_of_no_int_root {p q : ℤ} (hq : q ≠ 0)
    (h : ∀ m ∈ Finset.Icc (-|q|) |q|, m ^ 3 + p * m + q ≠ 0) :
    Irreducible (X ^ 3 + C (p : ℚ) * X + C (q : ℚ)) := by
  set f : ℚ[X] := X ^ 3 + C (p : ℚ) * X + C (q : ℚ)
  have hf_deg : f.natDegree = 3 := by
    dsimp [f]
    compute_degree!
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by simp [hf_deg]) ?_
  intro t ht
  have heval : t ^ 3 + (p : ℚ) * t + (q : ℚ) = 0 := by
    simpa [f, IsRoot.def] using ht
  have hden_ne : (t.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr t.den_nz
  have hdiv :
      ((t.num : ℚ) / (t.den : ℚ)) ^ 3 + (p : ℚ) * ((t.num : ℚ) / (t.den : ℚ)) + (q : ℚ) = 0 := by
    rwa [Rat.num_div_den]
  have hrat :
      (t.num : ℚ) ^ 3 + (p : ℚ) * (t.num : ℚ) * (t.den : ℚ) ^ 2 +
        (q : ℚ) * (t.den : ℚ) ^ 3 = 0 := by
    field_simp [hden_ne] at hdiv
    linear_combination hdiv
  have hint : t.num ^ 3 + p * t.num * (t.den : ℤ) ^ 2 + q * (t.den : ℤ) ^ 3 = 0 := by
    exact_mod_cast hrat
  have hdvd_int : (t.den : ℤ) ∣ t.num ^ 3 :=
    ⟨-(p * t.num * (t.den : ℤ) + q * (t.den : ℤ) ^ 2), by linear_combination hint⟩
  have hdvd_nat : t.den ∣ t.num.natAbs ^ 3 := by
    rw [← Int.natAbs_pow, ← Int.ofNat_dvd_left]
    exact hdvd_int
  have hcop : Nat.Coprime (t.num.natAbs ^ 3) t.den := t.reduced.pow_left 3
  have hg : t.den ∣ Nat.gcd (t.num.natAbs ^ 3) t.den := Nat.dvd_gcd hdvd_nat (dvd_refl t.den)
  rw [hcop.gcd_eq_one] at hg
  have hden1 : t.den = 1 := Nat.eq_one_of_dvd_one hg
  have hint1 : t.num ^ 3 + p * t.num + q = 0 := by
    rw [hden1] at hint
    linear_combination hint
  have hm_dvd : t.num ∣ q := ⟨-(t.num ^ 2 + p), by linear_combination hint1⟩
  have hle_nat : t.num.natAbs ≤ q.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hq) (Int.natAbs_dvd_natAbs.mpr hm_dvd)
  have hle_abs : |t.num| ≤ |q| := by
    have h1 : (t.num.natAbs : ℤ) ≤ (q.natAbs : ℤ) := Int.ofNat_le.mpr hle_nat
    rwa [Int.natCast_natAbs, Int.natCast_natAbs] at h1
  exact h t.num (Finset.mem_Icc.mpr (abs_le.mp hle_abs)) hint1

/-! ### 2. Field-extension `√b` formulation equivalence and reducible counterexample -/

/-- For any nonzero `r : ℚ` and any element `sb` of a `ℚ`-field extension `F` satisfying
`sb² = b`, `r (-a + 2 sb)` or `r (-a - 2 sb)` is the image of a rational square `q²` in `F` if and
only if `b = s²` for some rational `s : ℚ` such that `r (-a + 2 s)` or `r (-a - 2 s)` is a square
in `ℚ`. -/
theorem exists_rat_sq_mul_neg_add_two_sqrt_iff {a b r : ℚ} (hr : r ≠ 0)
    {F : Type*} [Field F] [Algebra ℚ F] {sb : F} (hsb : sb ^ 2 = algebraMap ℚ F b) :
    ((∃ q : ℚ, algebraMap ℚ F r * (algebraMap ℚ F (-a) + 2 * sb) = algebraMap ℚ F (q ^ 2)) ∨
      (∃ q : ℚ, algebraMap ℚ F r * (algebraMap ℚ F (-a) - 2 * sb) = algebraMap ℚ F (q ^ 2))) ↔
      ∃ s : ℚ, s ^ 2 = b ∧ (IsSquare (r * (-a + 2 * s)) ∨ IsSquare (r * (-a - 2 * s))) := by
  have hinj : Function.Injective (algebraMap ℚ F) := (algebraMap ℚ F).injective
  have h2r_ne : algebraMap ℚ F (2 * r) ≠ 0 := by
    rw [← map_zero (algebraMap ℚ F)]
    exact hinj.ne (mul_ne_zero two_ne_zero hr)
  constructor
  · rintro (⟨q, hq⟩ | ⟨q, hq⟩)
    · set s : ℚ := (q ^ 2 / r + a) / 2
      have hrs : r * (-a + 2 * s) = q ^ 2 := by
        dsimp [s]
        field_simp [hr]
        ring
      have hrsF :
          algebraMap ℚ F r * (algebraMap ℚ F (-a) + 2 * algebraMap ℚ F s) =
            algebraMap ℚ F (q ^ 2) := by
        have hmap := congr_arg (algebraMap ℚ F) hrs
        simpa only [map_mul, map_add, map_neg, map_ofNat] using hmap
      have hdiff : algebraMap ℚ F (2 * r) * (sb - algebraMap ℚ F s) = 0 := by
        rw [map_mul, map_ofNat]
        linear_combination hq - hrsF
      have hsb_eq : sb = algebraMap ℚ F s :=
        sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left h2r_ne)
      have hs2 : s ^ 2 = b := hinj (by rw [map_pow, ← hsb_eq, hsb])
      exact ⟨s, hs2, Or.inl ⟨q, by linear_combination hrs⟩⟩
    · set s : ℚ := -(q ^ 2 / r + a) / 2
      have hrs : r * (-a - 2 * s) = q ^ 2 := by
        dsimp [s]
        field_simp [hr]
        ring
      have hrsF :
          algebraMap ℚ F r * (algebraMap ℚ F (-a) - 2 * algebraMap ℚ F s) =
            algebraMap ℚ F (q ^ 2) := by
        have hmap := congr_arg (algebraMap ℚ F) hrs
        simpa only [map_mul, map_sub, map_neg, map_ofNat] using hmap
      have hdiff : algebraMap ℚ F (2 * r) * (algebraMap ℚ F s - sb) = 0 := by
        rw [map_mul, map_ofNat]
        linear_combination hq - hrsF
      have hsb_eq : sb = algebraMap ℚ F s :=
        (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left h2r_ne)).symm
      have hs2 : s ^ 2 = b := hinj (by rw [map_pow, ← hsb_eq, hsb])
      exact ⟨s, hs2, Or.inr ⟨q, by linear_combination hrs⟩⟩
  · rintro ⟨s, hs2, hsq⟩
    have hsb_sq : (sb - algebraMap ℚ F s) * (sb + algebraMap ℚ F s) = 0 := by
      have hsF : (algebraMap ℚ F s) ^ 2 = algebraMap ℚ F b := by rw [← map_pow, hs2]
      linear_combination hsb - hsF
    rcases mul_eq_zero.mp hsb_sq with hsub | hadd
    · have hsb_eq : sb = algebraMap ℚ F s := sub_eq_zero.mp hsub
      rcases hsq with ⟨q, hq⟩ | ⟨q, hq⟩
      · refine Or.inl ⟨q, ?_⟩
        rw [hsb_eq]
        have hmap := congr_arg (algebraMap ℚ F) (show r * (-a + 2 * s) = q ^ 2 by
          linear_combination hq)
        simpa only [map_mul, map_add, map_neg, map_ofNat] using hmap
      · refine Or.inr ⟨q, ?_⟩
        rw [hsb_eq]
        have hmap := congr_arg (algebraMap ℚ F) (show r * (-a - 2 * s) = q ^ 2 by
          linear_combination hq)
        simpa only [map_mul, map_sub, map_neg, map_ofNat] using hmap
    · have hsb_eq : sb = -algebraMap ℚ F s := eq_neg_of_add_eq_zero_left hadd
      rcases hsq with ⟨q, hq⟩ | ⟨q, hq⟩
      · refine Or.inr ⟨q, ?_⟩
        rw [hsb_eq, show algebraMap ℚ F (-a) - 2 * -algebraMap ℚ F s =
          algebraMap ℚ F (-a) + 2 * algebraMap ℚ F s by ring]
        have hmap := congr_arg (algebraMap ℚ F) (show r * (-a + 2 * s) = q ^ 2 by
          linear_combination hq)
        simpa only [map_mul, map_add, map_neg, map_ofNat] using hmap
      · refine Or.inl ⟨q, ?_⟩
        rw [hsb_eq, show algebraMap ℚ F (-a) + 2 * -algebraMap ℚ F s =
          algebraMap ℚ F (-a) - 2 * algebraMap ℚ F s by ring]
        have hmap := congr_arg (algebraMap ℚ F) (show r * (-a - 2 * s) = q ^ 2 by
          linear_combination hq)
        simpa only [map_mul, map_sub, map_neg, map_ofNat] using hmap

/-- Reducible biquadratic counterexample `quarticBiquad (-5) 6 = (X² - 2)(X² - 3)` with root
`θ = √2 ∈ ℝ` and non-square `r = 2 ∈ ℚ`: `quarticBiquad (-5) 6` is separable of degree `4`, `2`
becomes a square in `ℚ⟮√2⟯`, yet `2 (a² - 4 b) = 2` is not a rational square, `6` has no rational
square root, and neither `2 (5 + 2 √6)` nor `2 (5 - 2 √6)` is the square of a rational number in
`ℝ`. -/
theorem quarticBiquad_reducible_counterexample :
    (quarticBiquad (-5) 6).Separable ∧
      (quarticBiquad (-5) 6).natDegree = 4 ∧
      ¬ Irreducible (quarticBiquad (-5) 6) ∧
      aeval (Real.sqrt 2) (quarticBiquad (-5) 6) = 0 ∧
      ¬ IsSquare (2 : ℚ) ∧
      (∃ y : ℚ⟮Real.sqrt 2⟯, y ^ 2 = algebraMap ℚ ℚ⟮Real.sqrt 2⟯ 2) ∧
      ¬ IsSquare ((2 : ℚ) * ((-5 : ℚ) ^ 2 - 4 * 6)) ∧
      (¬ ∃ s : ℚ, s ^ 2 = 6) ∧
      (∀ q : ℚ, (2 : ℝ) * (5 + 2 * Real.sqrt 6) ≠ (q : ℝ) ^ 2 ∧
        (2 : ℝ) * (5 - 2 * Real.sqrt 6) ≠ (q : ℝ) ^ 2) := by
  have hsep : (quarticBiquad (-5) 6).Separable := by
    rw [← (monic_quarticBiquad (-5) 6).discr_ne_zero_iff, quarticBiquad_discr_eq]
    norm_num
  have hred : ¬ Irreducible (quarticBiquad (-5) 6) := by
    intro hirr
    have hfac : quarticBiquad (-5) 6 = (X ^ 2 - C 2) * (X ^ 2 - C 3) := by
      rw [quarticBiquad_def]
      simp only [map_neg, map_ofNat]
      ring
    rcases hirr.isUnit_or_isUnit hfac with hu | hu
    · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      have h2 : (X ^ 2 - C 2 : ℚ[X]).natDegree = 2 := by compute_degree!
      omega
    · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      have h2 : (X ^ 2 - C 3 : ℚ[X]).natDegree = 2 := by compute_degree!
      omega
  have hroot : aeval (Real.sqrt 2) (quarticBiquad (-5) 6) = 0 := by
    rw [quarticBiquad_def]
    simp only [map_add, map_mul, map_pow, map_neg, map_ofNat, aeval_X]
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    linear_combination (Real.sqrt 2 ^ 2 - 3) * hsq2
  have hnot_sq2 : ¬ IsSquare (2 : ℚ) := by
    simpa using (not_isSquare_intCast_of_between (n := 2) (k := 1)
      (by norm_num) (by norm_num) (by norm_num))
  have hadj : ∃ y : ℚ⟮Real.sqrt 2⟯, y ^ 2 = algebraMap ℚ ℚ⟮Real.sqrt 2⟯ 2 := by
    refine ⟨⟨Real.sqrt 2, IntermediateField.mem_adjoin_simple_self ℚ (Real.sqrt 2)⟩, ?_⟩
    ext
    push_cast
    exact Real.sq_sqrt (by norm_num)
  have hnot_disc : ¬ IsSquare ((2 : ℚ) * ((-5 : ℚ) ^ 2 - 4 * 6)) := by
    have h2eq : ((2 : ℚ) * ((-5 : ℚ) ^ 2 - 4 * 6)) = 2 := by norm_num
    rwa [h2eq]
  have hnot_s6 : ¬ ∃ s : ℚ, s ^ 2 = 6 := by
    rintro ⟨s, hs⟩
    have h6 : ¬ IsSquare (6 : ℚ) := by
      simpa using (not_isSquare_intCast_of_between (n := 6) (k := 2)
        (by norm_num) (by norm_num) (by norm_num))
    exact h6 ⟨s, by linear_combination -hs⟩
  have hnot_real : ∀ q : ℚ,
      (2 : ℝ) * (5 + 2 * Real.sqrt 6) ≠ (q : ℝ) ^ 2 ∧
        (2 : ℝ) * (5 - 2 * Real.sqrt 6) ≠ (q : ℝ) ^ 2 := by
    have hsb6 : (Real.sqrt 6) ^ 2 = algebraMap ℚ ℝ 6 := by simp
    have hiff := exists_rat_sq_mul_neg_add_two_sqrt_iff (a := -5) (b := 6) (r := 2)
      (by norm_num) hsb6
    intro q
    constructor <;> intro hq
    · obtain ⟨s, hs2, -⟩ := hiff.mp (Or.inl ⟨q, by simpa using hq⟩)
      exact hnot_s6 ⟨s, hs2⟩
    · obtain ⟨s, hs2, -⟩ := hiff.mp (Or.inr ⟨q, by simpa using hq⟩)
      exact hnot_s6 ⟨s, hs2⟩
  exact ⟨hsep, natDegree_quarticBiquad (-5) 6, hred, hroot, hnot_sq2, hadj, hnot_disc, hnot_s6,
    hnot_real⟩

/-! ### 3. General irreducibility criterion for `dodecicTrinomial a b` -/

/-- Coordinate representation and linear independence in `AdjoinRoot f` for a monic quadratic
polynomial `f : K[X]`. -/
private lemma adjoinRoot_quadratic_coords {K : Type*} [Field K] {f : K[X]}
    (hf_mon : f.Monic) (hf_deg : f.natDegree = 2) :
    (∀ z : AdjoinRoot f,
      ∃ x y : K, z = algebraMap K (AdjoinRoot f) x +
        algebraMap K (AdjoinRoot f) y * AdjoinRoot.root f) ∧
      (∀ d₀ d₁ : K,
        algebraMap K (AdjoinRoot f) d₀ +
          algebraMap K (AdjoinRoot f) d₁ * AdjoinRoot.root f = 0 →
        d₀ = 0 ∧ d₁ = 0) := by
  let pb := AdjoinRoot.powerBasis' hf_mon
  have hpb_gen : pb.gen = AdjoinRoot.root f := AdjoinRoot.powerBasis'_gen hf_mon
  have hpb_dim : pb.dim = 2 := (AdjoinRoot.powerBasis'_dim hf_mon).trans hf_deg
  let e : Fin 2 ≃ Fin pb.dim := finCongr hpb_dim.symm
  refine ⟨fun z ↦ ⟨pb.basis.repr z (e 0), pb.basis.repr z (e 1), ?_⟩, fun d₀ d₁ hd ↦ ?_⟩
  · conv_lhs => rw [← pb.basis.sum_repr z]
    rw [← Equiv.sum_comp e, Fin.sum_univ_two]
    simp only [Algebra.smul_def, PowerBasis.basis_eq_pow, hpb_gen]
    dsimp [e]
    simp only [pow_zero, mul_one, pow_one]
  · let g : Fin pb.dim → K := fun i ↦ ![d₀, d₁] (e.symm i)
    have hsum : ∑ i : Fin pb.dim, g i • pb.basis i = 0 := by
      rw [← Equiv.sum_comp e, Fin.sum_univ_two]
      simp only [Algebra.smul_def, PowerBasis.basis_eq_pow, hpb_gen, g]
      rw [e.symm_apply_apply 0, e.symm_apply_apply 1]
      dsimp [e]
      simp only [pow_zero, mul_one, pow_one]
      exact hd
    have hall := Fintype.linearIndependent_iff.mp pb.basis.linearIndependent g hsum
    exact ⟨by simpa [g] using hall (e 0), by simpa [g] using hall (e 1)⟩

/-- Over any field `K`, `X⁶ - C α` is irreducible in `K[X]` if and only if `α` is neither a square
nor a cube in `K`. -/
theorem irreducible_X_pow_six_sub_C_iff {K : Type*} [Field K] (α : K) :
    Irreducible (X ^ 6 - C α : K[X]) ↔
      (¬ ∃ u : K, u ^ 2 = α) ∧ (¬ ∃ v : K, v ^ 3 = α) := by
  constructor
  · intro hirr
    refine ⟨?_, ?_⟩
    · rintro ⟨u, rfl⟩
      have hfac : (X ^ 6 - C (u ^ 2) : K[X]) = (X ^ 3 - C u) * (X ^ 3 + C u) := by
        rw [C_pow]
        ring
      rcases hirr.isUnit_or_isUnit hfac with hu | hu
      · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
        have h3 : (X ^ 3 - C u : K[X]).natDegree = 3 := by compute_degree!
        omega
      · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
        have h3 : (X ^ 3 + C u : K[X]).natDegree = 3 := by compute_degree!
        omega
    · rintro ⟨v, rfl⟩
      have hfac : (X ^ 6 - C (v ^ 3) : K[X]) =
          (X ^ 2 - C v) * (X ^ 4 + C v * X ^ 2 + C (v ^ 2)) := by
        simp only [C_pow]
        ring
      rcases hirr.isUnit_or_isUnit hfac with hu | hu
      · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
        have h2 : (X ^ 2 - C v : K[X]).natDegree = 2 := by compute_degree!
        omega
      · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
        have h4 : (X ^ 4 + C v * X ^ 2 + C (v ^ 2) : K[X]).natDegree = 4 := by compute_degree!
        omega
  · rintro ⟨hnsq, hncube⟩
    set f₂ : K[X] := X ^ 2 - C α
    have hf₂_mon : f₂.Monic := by dsimp [f₂]; monicity!
    have hf₂_deg : f₂.natDegree = 2 := by dsimp [f₂]; compute_degree!
    have hf₂_irr : Irreducible f₂ := by
      rw [hf₂_mon.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
        roots_eq_zero_iff_not_isRoot hf₂_mon.ne_zero]
      intro u hu
      have hu2 : u ^ 2 - α = 0 := by simpa [f₂, IsRoot.def] using hu
      exact hnsq ⟨u, sub_eq_zero.mp hu2⟩
    have hcomp : (X ^ 6 - C α : K[X]) = f₂.comp (X ^ 3) := by
      dsimp [f₂]
      simp only [sub_comp, pow_comp, C_comp, X_comp, ← pow_mul]
    rw [hcomp, Polynomial.irreducible_comp_iff_irreducible_map_sub_root hf₂_irr]
    have : Fact (Irreducible f₂) := ⟨hf₂_irr⟩
    obtain ⟨hcoords, hindep⟩ := adjoinRoot_quadratic_coords hf₂_mon hf₂_deg
    set β : AdjoinRoot f₂ := AdjoinRoot.root f₂
    have hmap : (X ^ 3 : K[X]).map (AdjoinRoot.of f₂) - C β =
        (X ^ 3 - C β : (AdjoinRoot f₂)[X]) := by simp
    rw [hmap]
    have h₃_mon : (X ^ 3 - C β : (AdjoinRoot f₂)[X]).Monic := by monicity!
    have h₃_deg : (X ^ 3 - C β : (AdjoinRoot f₂)[X]).natDegree = 3 := by compute_degree!
    rw [h₃_mon.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
      roots_eq_zero_iff_not_isRoot h₃_mon.ne_zero]
    intro γ hγ
    have hγ3 : γ ^ 3 = β := sub_eq_zero.mp (by simpa [IsRoot.def] using hγ)
    have hβ2 : β ^ 2 = algebraMap K (AdjoinRoot f₂) α := by
      have h0 : aeval β f₂ = 0 := (AdjoinRoot.aeval_eq f₂).trans AdjoinRoot.mk_self
      have h1 : β ^ 2 - algebraMap K (AdjoinRoot f₂) α = 0 := by simpa [f₂] using h0
      exact sub_eq_zero.mp h1
    obtain ⟨x, y, hxy⟩ := hcoords γ
    have hxy3 :
        (algebraMap K (AdjoinRoot f₂) x + algebraMap K (AdjoinRoot f₂) y * β) ^ 3 = β := by
      rwa [← hxy]
    have hexp :
        algebraMap K (AdjoinRoot f₂) (x ^ 3 + 3 * α * x * y ^ 2) +
          algebraMap K (AdjoinRoot f₂) (3 * x ^ 2 * y + α * y ^ 3 - 1) * β = 0 := by
      simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one]
      have hβ3 : β ^ 3 = algebraMap K (AdjoinRoot f₂) α * β := by linear_combination β * hβ2
      linear_combination hxy3 - (algebraMap K (AdjoinRoot f₂) y) ^ 3 * hβ3 -
        3 * algebraMap K (AdjoinRoot f₂) x * (algebraMap K (AdjoinRoot f₂) y) ^ 2 * hβ2
    obtain ⟨heq1, heq2⟩ := hindep _ _ hexp
    have hcube_of_mul_eq_one : ∀ z : K, z ^ 3 * α = 1 → False := by
      intro z hz
      have hz_ne : z ≠ 0 := by
        rintro rfl
        norm_num at hz
      refine hncube ⟨z⁻¹, mul_left_cancel₀ (pow_ne_zero 3 hz_ne) ?_⟩
      rw [← mul_pow, mul_inv_cancel₀ hz_ne, one_pow, hz]
    have hxfac : x * (x ^ 2 + 3 * α * y ^ 2) = 0 := by linear_combination heq1
    rcases mul_eq_zero.mp hxfac with rfl | hx2
    · exact hcube_of_mul_eq_one y (by linear_combination heq2)
    · exact hcube_of_mul_eq_one (-2 * y) (by linear_combination heq2 - 3 * y * hx2)

/-- Irreducibility of a monic rational quadratic `X² + a X + b` is equivalent to `a² - 4 b` not
being a square in `ℚ`. -/
private lemma irreducible_quad_iff_not_isSquare {a b : ℚ} :
    Irreducible (X ^ 2 + C a * X + C b : ℚ[X]) ↔ ¬ IsSquare (a ^ 2 - 4 * b) := by
  set q : ℚ[X] := X ^ 2 + C a * X + C b
  have hq_mon : q.Monic := by dsimp [q]; monicity!
  have hq_deg : q.natDegree = 2 := by dsimp [q]; compute_degree!
  rw [hq_mon.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
    roots_eq_zero_iff_not_isRoot hq_mon.ne_zero]
  constructor
  · rintro hnot ⟨c, hc⟩
    refine hnot ((-a + c) / 2) ?_
    rw [IsRoot.def]
    dsimp [q]
    simp only [eval_add, eval_pow, eval_mul, eval_X, eval_C]
    linear_combination -hc / 4
  · intro hnsq r hr
    have hr0 : r ^ 2 + a * r + b = 0 := by simpa [q, IsRoot.def] using hr
    exact hnsq ⟨2 * r + a, by linear_combination -4 * hr0⟩

/-- Complete coefficient characterization of irreducibility of `dodecicTrinomial a b` over `ℚ`:
`x¹² + a x⁶ + b` is irreducible in `ℚ[x]` if and only if `a² - 4 b` is not a rational square,
there is no `s ∈ ℚ` with `s² = b` and `-a + 2 s ∈ ℚ²` or `-a - 2 s ∈ ℚ²`, and there are no
`c, t ∈ ℚ` with `c³ = b` and `t³ - 3 c t + a = 0`. -/
theorem irreducible_dodecicTrinomial_iff (a b : ℚ) :
    Irreducible (dodecicTrinomial a b) ↔
      ¬ IsSquare (a ^ 2 - 4 * b) ∧
        (¬ ∃ s : ℚ, s ^ 2 = b ∧ (IsSquare (-a + 2 * s) ∨ IsSquare (-a - 2 * s))) ∧
        (¬ ∃ c t : ℚ, c ^ 3 = b ∧ t ^ 3 - 3 * c * t + a = 0) := by
  set q : ℚ[X] := X ^ 2 + C a * X + C b
  by_cases hdisc : IsSquare (a ^ 2 - 4 * b)
  · refine iff_of_false ?_ (fun h ↦ h.1 hdisc)
    intro hirr
    exact not_isSquare_disc_quad_of_irreducible_dodecic hirr hdisc
  · have hq_irr : Irreducible q := irreducible_quad_iff_not_isSquare.mpr hdisc
    have hq_mon : q.Monic := by dsimp [q]; monicity!
    have hq_deg : q.natDegree = 2 := by dsimp [q]; compute_degree!
    obtain ⟨hcoords, hindep⟩ := adjoinRoot_quadratic_coords hq_mon hq_deg
    set α : AdjoinRoot q := AdjoinRoot.root q
    have hα_rel :
        α ^ 2 + algebraMap ℚ (AdjoinRoot q) a * α + algebraMap ℚ (AdjoinRoot q) b = 0 := by
      have h0 : aeval α q = 0 := (AdjoinRoot.aeval_eq q).trans AdjoinRoot.mk_self
      simpa [q] using h0
    have hα2 : α ^ 2 = -algebraMap ℚ (AdjoinRoot q) a * α - algebraMap ℚ (AdjoinRoot q) b := by
      linear_combination hα_rel
    have hsq_iff :
        (∃ u : AdjoinRoot q, u ^ 2 = α) ↔
          ∃ s : ℚ, s ^ 2 = b ∧ (IsSquare (-a + 2 * s) ∨ IsSquare (-a - 2 * s)) := by
      constructor
      · rintro ⟨u, hu⟩
        obtain ⟨x, y, rfl⟩ := hcoords u
        have hexp :
            algebraMap ℚ (AdjoinRoot q) (x ^ 2 - b * y ^ 2) +
              algebraMap ℚ (AdjoinRoot q) (2 * x * y - a * y ^ 2 - 1) * α = 0 := by
          simp only [map_sub, map_mul, map_pow, map_ofNat, map_one]
          linear_combination hu - (algebraMap ℚ (AdjoinRoot q) y) ^ 2 * hα2
        obtain ⟨heq1, heq2⟩ := hindep _ _ hexp
        have hy_ne : y ≠ 0 := by
          rintro rfl
          norm_num at heq2
        set s : ℚ := x / y
        have hs2 : s ^ 2 = b := by
          dsimp [s]
          field_simp [hy_ne]
          linear_combination heq1
        have hsq_s : -a + 2 * s = y⁻¹ * y⁻¹ := by
          dsimp [s]
          field_simp [hy_ne]
          linear_combination heq2
        exact ⟨s, hs2, Or.inl ⟨y⁻¹, hsq_s⟩⟩
      · rintro ⟨s, hs2, hsq⟩
        have hpos : ∃ s' w : ℚ, s' ^ 2 = b ∧ -a + 2 * s' = w * w := by
          rcases hsq with ⟨w, hw⟩ | ⟨w, hw⟩
          · exact ⟨s, w, hs2, hw⟩
          · exact ⟨-s, w, by linear_combination hs2, by linear_combination hw⟩
        obtain ⟨s', w, hs'2, hw⟩ := hpos
        have hw_ne : w ≠ 0 := by
          rintro rfl
          apply hdisc
          refine ⟨0, ?_⟩
          linear_combination 4 * hs'2 - (a + 2 * s') * hw
        refine ⟨algebraMap ℚ (AdjoinRoot q) s' * algebraMap ℚ (AdjoinRoot q) w⁻¹ +
          algebraMap ℚ (AdjoinRoot q) w⁻¹ * α, ?_⟩
        have hc0 : (s' * w⁻¹) ^ 2 - b * (w⁻¹) ^ 2 = 0 := by
          field_simp [hw_ne]
          linear_combination hs'2
        have hc1 : 2 * (s' * w⁻¹) * w⁻¹ - a * (w⁻¹) ^ 2 = 1 := by
          field_simp [hw_ne]
          linear_combination hw
        have hc0K := congr_arg (algebraMap ℚ (AdjoinRoot q)) hc0
        have hc1K := congr_arg (algebraMap ℚ (AdjoinRoot q)) hc1
        simp only [map_sub, map_mul, map_pow, map_ofNat, map_zero, map_one] at hc0K hc1K
        linear_combination hc0K + hc1K * α + (algebraMap ℚ (AdjoinRoot q) w⁻¹) ^ 2 * hα2
    have hcube_iff :
        (∃ v : AdjoinRoot q, v ^ 3 = α) ↔
          ∃ c t : ℚ, c ^ 3 = b ∧ t ^ 3 - 3 * c * t + a = 0 := by
      constructor
      · rintro ⟨v, hv⟩
        obtain ⟨x, y, rfl⟩ := hcoords v
        have hα3 :
            α ^ 3 = algebraMap ℚ (AdjoinRoot q) a * algebraMap ℚ (AdjoinRoot q) b +
              (algebraMap ℚ (AdjoinRoot q) a ^ 2 - algebraMap ℚ (AdjoinRoot q) b) * α := by
          linear_combination (α - algebraMap ℚ (AdjoinRoot q) a) * hα2
        have hexp :
            algebraMap ℚ (AdjoinRoot q) (x ^ 3 - 3 * b * x * y ^ 2 + a * b * y ^ 3) +
              algebraMap ℚ (AdjoinRoot q)
                (3 * x ^ 2 * y - 3 * a * x * y ^ 2 + (a ^ 2 - b) * y ^ 3 - 1) * α = 0 := by
          simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one]
          linear_combination hv - (algebraMap ℚ (AdjoinRoot q) y) ^ 3 * hα3 -
            3 * algebraMap ℚ (AdjoinRoot q) x * (algebraMap ℚ (AdjoinRoot q) y) ^ 2 * hα2
        obtain ⟨hp, hq_eq⟩ := hindep _ _ hexp
        set c : ℚ := x ^ 2 - a * x * y + b * y ^ 2
        set t : ℚ := 2 * x - a * y
        have hc3 : c ^ 3 = b := by
          dsimp [c]
          linear_combination
            (x ^ 3 - 3 * b * x * y ^ 2 + a * b * y ^ 3 -
              a * (3 * x ^ 2 * y - 3 * a * x * y ^ 2 + (a ^ 2 - b) * y ^ 3)) * hp +
            b * (3 * x ^ 2 * y - 3 * a * x * y ^ 2 + (a ^ 2 - b) * y ^ 3 + 1) * hq_eq
        have ht3 : t ^ 3 - 3 * c * t + a = 0 := by
          dsimp [c, t]
          linear_combination 2 * hp - a * hq_eq
        exact ⟨c, t, hc3, ht3⟩
      · rintro ⟨c, t, hc3, ht3⟩
        set d : ℚ := t ^ 2 - c
        have hd_ne : d ≠ 0 := by
          intro hd0
          apply hdisc
          refine ⟨0, ?_⟩
          linear_combination
            -(t ^ 3 - 3 * c * t - a) * ht3 + 4 * hc3 +
              (t ^ 2 - c) * (t ^ 2 - 4 * c) * hd0
        have hnum :
            (algebraMap ℚ (AdjoinRoot q) (c * t) + α) ^ 3 =
              algebraMap ℚ (AdjoinRoot q) (d ^ 3) * α := by
          have haK : algebraMap ℚ (AdjoinRoot q) a =
              algebraMap ℚ (AdjoinRoot q) (3 * c * t - t ^ 3) :=
            congr_arg (algebraMap ℚ (AdjoinRoot q)) (by linear_combination ht3)
          have hbK : algebraMap ℚ (AdjoinRoot q) b = algebraMap ℚ (AdjoinRoot q) (c ^ 3) :=
            congr_arg (algebraMap ℚ (AdjoinRoot q)) hc3.symm
          have hrel' : α ^ 2 + (3 * algebraMap ℚ (AdjoinRoot q) c *
              algebraMap ℚ (AdjoinRoot q) t - (algebraMap ℚ (AdjoinRoot q) t) ^ 3) * α +
              (algebraMap ℚ (AdjoinRoot q) c) ^ 3 = 0 := by
            have h1 := hα_rel
            rw [haK, hbK] at h1
            simpa only [map_sub, map_mul, map_pow, map_ofNat] using h1
          rw [show d = t ^ 2 - c from rfl]
          simp only [map_sub, map_mul, map_pow]
          linear_combination ((algebraMap ℚ (AdjoinRoot q) t) ^ 3 + α) * hrel'
        refine ⟨algebraMap ℚ (AdjoinRoot q) d⁻¹ * (algebraMap ℚ (AdjoinRoot q) (c * t) + α), ?_⟩
        have hd1 : d⁻¹ ^ 3 * d ^ 3 = 1 := by
          rw [← mul_pow, inv_mul_cancel₀ hd_ne, one_pow]
        rw [mul_pow, hnum, ← mul_assoc, ← map_pow, ← map_mul, hd1, map_one, one_mul]
    have : Fact (Irreducible q) := ⟨hq_irr⟩
    rw [dodecicTrinomial_eq_quad_comp,
      Polynomial.irreducible_comp_iff_irreducible_map_sub_root hq_irr]
    have hmap : (X ^ 6 : ℚ[X]).map (AdjoinRoot.of q) - C α =
        (X ^ 6 - C α : (AdjoinRoot q)[X]) := by simp
    rw [hmap, irreducible_X_pow_six_sub_C_iff, hsq_iff, hcube_iff]
    exact ⟨fun h ↦ ⟨hdisc, h.1, h.2⟩, fun h ↦ ⟨h.2.1, h.2.2⟩⟩

/-- When `dodecicTrinomial a b` is irreducible over `ℚ` and `b` is a cube in `ℚ`, the Cavallo
cubic resolvent `cavalloCubic a b = X³ - 3 b X + a b` is automatically irreducible over `ℚ`. -/
theorem irreducible_cavalloCubic_of_irreducible_dodecic_of_isCube {a b : ℚ}
    (hirr : Irreducible (dodecicTrinomial a b)) (hb : IsCube b) :
    Irreducible (cavalloCubic a b) := by
  obtain ⟨-, -, hncube⟩ := (irreducible_dodecicTrinomial_iff a b).mp hirr
  have hb_ne : b ≠ 0 := (ne_zero_of_irreducible_dodecic hirr).1
  rw [isCube_iff] at hb
  obtain ⟨c, rfl⟩ := hb
  have hc_ne : c ≠ 0 := by
    rintro rfl
    exact hb_ne (by norm_num)
  have hmon : (cavalloCubic a (c ^ 3)).Monic := monic_cavalloCubic a (c ^ 3)
  have hdeg : (cavalloCubic a (c ^ 3)).natDegree = 3 := natDegree_cavalloCubic a (c ^ 3)
  rw [hmon.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
    roots_eq_zero_iff_not_isRoot hmon.ne_zero]
  intro r hr
  have hr0 : r ^ 3 - 3 * c ^ 3 * r + a * c ^ 3 = 0 := by
    rw [IsRoot.def, cavalloCubic_def] at hr
    simpa using hr
  refine hncube ⟨c, r / c, rfl, ?_⟩
  field_simp [hc_ne]
  linear_combination hr0

/-! ### 4. Concrete irreducibility of all 17 dodecics and Cavallo cubics -/

private lemma not_isSquare_of_between {q : ℚ} (n k : ℤ)
    (h : q = (n : ℚ) ∧ 0 ≤ k ∧ k ^ 2 < n ∧ n < (k + 1) ^ 2) : ¬ IsSquare q :=
  h.1 ▸ not_isSquare_intCast_of_between h.2.1 h.2.2.1 h.2.2.2

private lemma not_isCube_of_between {q : ℚ} (n k : ℤ)
    (h : q = (n : ℚ) ∧ k ^ 3 < n ∧ n < (k + 1) ^ 3) : ¬ IsCube q :=
  h.1 ▸ not_isCube_intCast_of_between h.2.1 h.2.2

private lemma irreducible_cubic_rat {c a : ℚ} (p q : ℤ)
    (h1 : c = (p : ℚ) ∧ a = (q : ℚ) ∧ q ≠ 0)
    (h2 : ∀ m ∈ Finset.Icc (-|q|) |q|, m ^ 3 + p * m + q ≠ 0) :
    Irreducible (X ^ 3 + C c * X + C a : ℚ[X]) := by
  rw [h1.1, h1.2.1]
  exact irreducible_cubic_of_no_int_root h1.2.2 h2

/-- Sufficient criterion for `Irreducible (dodecicTrinomial a b)` when `b` is neither a square nor
a cube in `ℚ`. -/
private lemma irreducible_dodecic_of_not_sq_not_cube (a b : ℚ)
    (hd : ¬ IsSquare (a ^ 2 - 4 * b)) (hbs : ¬ IsSquare b) (hbc : ¬ IsCube b) :
    Irreducible (dodecicTrinomial a b) := by
  rw [irreducible_dodecicTrinomial_iff]
  refine ⟨hd, ?_, ?_⟩
  · rintro ⟨s, hs, -⟩
    exact hbs ⟨s, by linear_combination -hs⟩
  · rintro ⟨c, -, hc, -⟩
    rw [isCube_iff] at hbc
    exact hbc ⟨c, hc.symm⟩

/-- Sufficient criterion for `Irreducible (dodecicTrinomial a b)` when `b = s₀²` is a square and
not a cube in `ℚ`. -/
private lemma irreducible_dodecic_of_sq_not_cube (a b s₀ : ℚ) (hbs : s₀ ^ 2 = b)
    (hd : ¬ IsSquare (a ^ 2 - 4 * b)) (hp : ¬ IsSquare (-a + 2 * s₀))
    (hm : ¬ IsSquare (-a - 2 * s₀)) (hbc : ¬ IsCube b) :
    Irreducible (dodecicTrinomial a b) := by
  rw [irreducible_dodecicTrinomial_iff]
  refine ⟨hd, ?_, ?_⟩
  · rintro ⟨s, hs, hsq⟩
    have hprod : (s - s₀) * (s + s₀) = 0 := by linear_combination hs - hbs
    rcases mul_eq_zero.mp hprod with h1 | h1
    · rw [sub_eq_zero.mp h1] at hsq
      exact hsq.elim hp hm
    · rw [eq_neg_of_add_eq_zero_left h1,
        show -a + 2 * -s₀ = -a - 2 * s₀ by ring,
        show -a - 2 * -s₀ = -a + 2 * s₀ by ring] at hsq
      exact hsq.elim hm hp
  · rintro ⟨c, -, hc, -⟩
    rw [isCube_iff] at hbc
    exact hbc ⟨c, hc.symm⟩

/-- Uniqueness of rational cube roots in `ℚ`. -/
private lemma eq_of_pow_three_eq {c c₀ : ℚ} (h : c ^ 3 = c₀ ^ 3) : c = c₀ := by
  by_cases hc₀ : c₀ = 0
  · subst hc₀
    simpa using h
  · have hfac : (c - c₀) * ((2 * c + c₀) ^ 2 + 3 * c₀ ^ 2) = 0 := by linear_combination 4 * h
    have hpos : 0 < (2 * c + c₀) ^ 2 + 3 * c₀ ^ 2 := by
      have hc₀2 : 0 < c₀ ^ 2 := sq_pos_of_ne_zero hc₀
      nlinarith [sq_nonneg (2 * c + c₀)]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right (ne_of_gt hpos))

/-- Sufficient criterion for `Irreducible (dodecicTrinomial a b)` when `b = c₀³` is a cube and not
a square in `ℚ`. -/
private lemma irreducible_dodecic_of_cube_not_sq (a b c₀ : ℚ) (hbc : c₀ ^ 3 = b)
    (hd : ¬ IsSquare (a ^ 2 - 4 * b)) (hbs : ¬ IsSquare b)
    (hcub : Irreducible (X ^ 3 + C (-3 * c₀) * X + C a : ℚ[X])) :
    Irreducible (dodecicTrinomial a b) := by
  rw [irreducible_dodecicTrinomial_iff]
  refine ⟨hd, ?_, ?_⟩
  · rintro ⟨s, hs, -⟩
    exact hbs ⟨s, by linear_combination -hs⟩
  · rintro ⟨c, t, hc, ht⟩
    have hcc : c = c₀ := eq_of_pow_three_eq (hc.trans hbc.symm)
    subst hcc
    have hmon : (X ^ 3 + C (-3 * c) * X + C a : ℚ[X]).Monic := by monicity!
    have hdeg : (X ^ 3 + C (-3 * c) * X + C a : ℚ[X]).natDegree = 3 := by compute_degree!
    rw [hmon.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
      roots_eq_zero_iff_not_isRoot hmon.ne_zero] at hcub
    refine hcub t ?_
    rw [IsRoot.def]
    simp only [eval_add, eval_pow, eval_mul, eval_X, eval_C]
    linear_combination ht

/-- Sufficient criterion for `Irreducible (dodecicTrinomial a 1)`. -/
private lemma irreducible_dodecic_one (a : ℚ)
    (hd : ¬ IsSquare (a ^ 2 - 4 * 1)) (hp : ¬ IsSquare (-a + 2 * 1))
    (hm : ¬ IsSquare (-a - 2 * 1))
    (hcub : Irreducible (X ^ 3 + C (-3 : ℚ) * X + C a : ℚ[X])) :
    Irreducible (dodecicTrinomial a 1) := by
  rw [irreducible_dodecicTrinomial_iff]
  refine ⟨hd, ?_, ?_⟩
  · rintro ⟨s, hs, hsq⟩
    have hprod : (s - 1) * (s + 1) = 0 := by linear_combination hs
    rcases mul_eq_zero.mp hprod with h1 | h1
    · rw [sub_eq_zero.mp h1] at hsq
      exact hsq.elim hp hm
    · rw [eq_neg_of_add_eq_zero_left h1,
        show -a + 2 * (-1 : ℚ) = -a - 2 * 1 by ring,
        show -a - 2 * (-1 : ℚ) = -a + 2 * 1 by ring] at hsq
      exact hsq.elim hm hp
  · rintro ⟨c, t, hc, ht⟩
    have hc1 : c = 1 := eq_of_pow_three_eq (by linear_combination hc)
    subst hc1
    have hmon : (X ^ 3 + C (-3 : ℚ) * X + C a : ℚ[X]).Monic := by monicity!
    have hdeg : (X ^ 3 + C (-3 : ℚ) * X + C a : ℚ[X]).natDegree = 3 := by compute_degree!
    rw [hmon.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
      roots_eq_zero_iff_not_isRoot hmon.ne_zero] at hcub
    refine hcub t ?_
    rw [IsRoot.def]
    simp only [eval_add, eval_pow, eval_mul, eval_X, eval_C]
    linear_combination ht

/-- Any rational root `r` of `X³ - 3 b X + a b` witnesses reducibility of `cavalloCubic a b`. -/
private lemma not_irreducible_cavalloCubic_of_root {a b r : ℚ}
    (hr : r ^ 3 - 3 * b * r + a * b = 0) : ¬ Irreducible (cavalloCubic a b) := by
  intro hirr
  have hmon : (cavalloCubic a b).Monic := monic_cavalloCubic a b
  have hdeg : (cavalloCubic a b).natDegree = 3 := natDegree_cavalloCubic a b
  rw [hmon.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
    roots_eq_zero_iff_not_isRoot hmon.ne_zero] at hirr
  refine hirr r ?_
  rw [IsRoot.def, cavalloCubic_def]
  simp only [eval_add, eval_sub, eval_pow, eval_mul, eval_X, eval_C]
  exact hr

/-- Irreducibility of `cavalloCubic a b` from integer-root absence. -/
private lemma irreducible_cavalloCubic_rat (a b : ℚ) (ai bi : ℤ)
    (h1 : a = (ai : ℚ) ∧ b = (bi : ℚ) ∧ ai * bi ≠ 0)
    (h2 : ∀ m ∈ Finset.Icc (-|ai * bi|) |ai * bi|, m ^ 3 + (-3 * bi) * m + ai * bi ≠ 0) :
    Irreducible (cavalloCubic a b) := by
  rw [h1.1, h1.2.1]
  have hirr := irreducible_cubic_of_no_int_root h1.2.2 h2
  have heq : (X ^ 3 + C ((-3 * bi : ℤ) : ℚ) * X + C ((ai * bi : ℤ) : ℚ)) =
      cavalloCubic (ai : ℚ) (bi : ℚ) := by
    rw [cavalloCubic_def]
    push_cast
    simp only [C_neg, C_mul, C_ofNat]
    ring
  rwa [heq] at hirr

/-- `x¹² + 8 x⁶ + 8` is irreducible over `ℚ`. -/
theorem irreducible_dodecicTrinomial_8_8 : Irreducible (dodecicTrinomial 8 8) :=
  irreducible_dodecic_of_cube_not_sq 8 8 2 (by norm_num)
    (not_isSquare_of_between 32 5 (by norm_num)) (not_isSquare_of_between 8 2 (by norm_num))
    (irreducible_cubic_rat (-6) 8 (by norm_num) (by decide))

/-- `cavalloCubic 8 8` is irreducible over `ℚ`. -/
theorem irreducible_cavalloCubic_8_8 : Irreducible (cavalloCubic 8 8) :=
  irreducible_cavalloCubic_of_irreducible_dodecic_of_isCube irreducible_dodecicTrinomial_8_8
    ⟨2, by norm_num⟩

/-- `x¹² + 4 x⁶ + 2` is irreducible over `ℚ`. -/
theorem irreducible_dodecicTrinomial_4_2 : Irreducible (dodecicTrinomial 4 2) :=
  irreducible_dodecic_of_not_sq_not_cube 4 2 (not_isSquare_of_between 8 2 (by norm_num))
    (not_isSquare_of_between 2 1 (by norm_num)) (not_isCube_of_between 2 1 (by norm_num))

/-- `cavalloCubic 4 2` is irreducible over `ℚ`. -/
theorem irreducible_cavalloCubic_4_2 : Irreducible (cavalloCubic 4 2) :=
  irreducible_cavalloCubic_rat 4 2 4 2 (by norm_num) (by decide)

/-- `x¹² - x⁶ + 1` is irreducible over `ℚ`. -/
theorem irreducible_dodecicTrinomial_neg1_1 : Irreducible (dodecicTrinomial (-1) 1) :=
  irreducible_dodecic_one (-1) (not_isSquare_rat_of_neg (by norm_num))
    (not_isSquare_of_between 3 1 (by norm_num)) (not_isSquare_rat_of_neg (by norm_num))
    (irreducible_cubic_rat (-3) (-1) (by norm_num) (by decide))

/-- `cavalloCubic (-1) 1` is irreducible over `ℚ`. -/
theorem irreducible_cavalloCubic_neg1_1 : Irreducible (cavalloCubic (-1) 1) :=
  irreducible_cavalloCubic_of_irreducible_dodecic_of_isCube irreducible_dodecicTrinomial_neg1_1
    ⟨1, by norm_num⟩

/-- `x¹² + 572 x⁶ + 470596` is irreducible over `ℚ`. -/
theorem irreducible_dodecicTrinomial_572_470596 :
    Irreducible (dodecicTrinomial 572 470596) :=
  irreducible_dodecic_of_sq_not_cube 572 470596 686 (by norm_num)
    (not_isSquare_rat_of_neg (by norm_num)) (not_isSquare_of_between 800 28 (by norm_num))
    (not_isSquare_rat_of_neg (by norm_num)) (not_isCube_of_between 470596 77 (by norm_num))

/-- `cavalloCubic 572 470596` is reducible over `ℚ` (with rational root `196`). -/
theorem not_irreducible_cavalloCubic_572_470596 :
    ¬ Irreducible (cavalloCubic 572 470596) :=
  not_irreducible_cavalloCubic_of_root (r := 196) (by norm_num)

/-- `x¹² + 2 x⁶ + 4` is irreducible over `ℚ`. -/
theorem irreducible_dodecicTrinomial_2_4 : Irreducible (dodecicTrinomial 2 4) :=
  irreducible_dodecic_of_sq_not_cube 2 4 2 (by norm_num) (not_isSquare_rat_of_neg (by norm_num))
    (not_isSquare_of_between 2 1 (by norm_num)) (not_isSquare_rat_of_neg (by norm_num))
    (not_isCube_of_between 4 1 (by norm_num))

/-- `cavalloCubic 2 4` is irreducible over `ℚ`. -/
theorem irreducible_cavalloCubic_2_4 : Irreducible (cavalloCubic 2 4) :=
  irreducible_cavalloCubic_rat 2 4 2 4 (by norm_num) (by decide)

/-- `x¹² + 5 x⁶ + 1` is irreducible over `ℚ`. -/
theorem irreducible_dodecicTrinomial_5_1 : Irreducible (dodecicTrinomial 5 1) :=
  irreducible_dodecic_one 5 (not_isSquare_of_between 21 4 (by norm_num))
    (not_isSquare_rat_of_neg (by norm_num)) (not_isSquare_rat_of_neg (by norm_num))
    (irreducible_cubic_rat (-3) 5 (by norm_num) (by decide))

/-- `cavalloCubic 5 1` is irreducible over `ℚ`. -/
theorem irreducible_cavalloCubic_5_1 : Irreducible (cavalloCubic 5 1) :=
  irreducible_cavalloCubic_of_irreducible_dodecic_of_isCube irreducible_dodecicTrinomial_5_1
    ⟨1, by norm_num⟩

/-- `x¹² + 3 x⁶ + 1` is irreducible over `ℚ`. -/
theorem irreducible_dodecicTrinomial_3_1 : Irreducible (dodecicTrinomial 3 1) :=
  irreducible_dodecic_one 3 (not_isSquare_of_between 5 2 (by norm_num))
    (not_isSquare_rat_of_neg (by norm_num)) (not_isSquare_rat_of_neg (by norm_num))
    (irreducible_cubic_rat (-3) 3 (by norm_num) (by decide))

/-- `cavalloCubic 3 1` is irreducible over `ℚ`. -/
theorem irreducible_cavalloCubic_3_1 : Irreducible (cavalloCubic 3 1) :=
  irreducible_cavalloCubic_of_irreducible_dodecic_of_isCube irreducible_dodecicTrinomial_3_1
    ⟨1, by norm_num⟩

/-- `x¹² - x⁶ + 4` is irreducible over `ℚ`. -/
theorem irreducible_dodecicTrinomial_neg1_4 : Irreducible (dodecicTrinomial (-1) 4) :=
  irreducible_dodecic_of_sq_not_cube (-1) 4 2 (by norm_num) (not_isSquare_rat_of_neg (by norm_num))
    (not_isSquare_of_between 5 2 (by norm_num)) (not_isSquare_rat_of_neg (by norm_num))
    (not_isCube_of_between 4 1 (by norm_num))

/-- `cavalloCubic (-1) 4` is irreducible over `ℚ`. -/
theorem irreducible_cavalloCubic_neg1_4 : Irreducible (cavalloCubic (-1) 4) :=
  irreducible_cavalloCubic_rat (-1) 4 (-1) 4 (by norm_num) (by decide)

/-- `x¹² + x⁶ + 4` is irreducible over `ℚ`. -/
theorem irreducible_dodecicTrinomial_1_4 : Irreducible (dodecicTrinomial 1 4) :=
  irreducible_dodecic_of_sq_not_cube 1 4 2 (by norm_num) (not_isSquare_rat_of_neg (by norm_num))
    (not_isSquare_of_between 3 1 (by norm_num)) (not_isSquare_rat_of_neg (by norm_num))
    (not_isCube_of_between 4 1 (by norm_num))

/-- `cavalloCubic 1 4` is irreducible over `ℚ`. -/
theorem irreducible_cavalloCubic_1_4 : Irreducible (cavalloCubic 1 4) :=
  irreducible_cavalloCubic_rat 1 4 1 4 (by norm_num) (by decide)

/-- `x¹² + 9 x⁶ + 27` is irreducible over `ℚ`. -/
theorem irreducible_dodecicTrinomial_9_27 : Irreducible (dodecicTrinomial 9 27) :=
  irreducible_dodecic_of_cube_not_sq 9 27 3 (by norm_num) (not_isSquare_rat_of_neg (by norm_num))
    (not_isSquare_of_between 27 5 (by norm_num))
    (irreducible_cubic_rat (-9) 9 (by norm_num) (by decide))

/-- `cavalloCubic 9 27` is irreducible over `ℚ`. -/
theorem irreducible_cavalloCubic_9_27 : Irreducible (cavalloCubic 9 27) :=
  irreducible_cavalloCubic_of_irreducible_dodecic_of_isCube irreducible_dodecicTrinomial_9_27
    ⟨3, by norm_num⟩

/-- `x¹² + 3` is irreducible over `ℚ`. -/
theorem irreducible_dodecicTrinomial_0_3 : Irreducible (dodecicTrinomial 0 3) :=
  irreducible_dodecic_of_not_sq_not_cube 0 3 (not_isSquare_rat_of_neg (by norm_num))
    (not_isSquare_of_between 3 1 (by norm_num)) (not_isCube_of_between 3 1 (by norm_num))

/-- `cavalloCubic 0 3` is reducible over `ℚ`. -/
theorem not_irreducible_cavalloCubic_0_3 : ¬ Irreducible (cavalloCubic 0 3) :=
  not_irreducible_cavalloCubic_of_root (r := 0) (by norm_num)

/-- `x¹² + x⁶ + 7` is irreducible over `ℚ`. -/
theorem irreducible_dodecicTrinomial_1_7 : Irreducible (dodecicTrinomial 1 7) :=
  irreducible_dodecic_of_not_sq_not_cube 1 7 (not_isSquare_rat_of_neg (by norm_num))
    (not_isSquare_of_between 7 2 (by norm_num)) (not_isCube_of_between 7 1 (by norm_num))

/-- `cavalloCubic 1 7` is irreducible over `ℚ`. -/
theorem irreducible_cavalloCubic_1_7 : Irreducible (cavalloCubic 1 7) :=
  irreducible_cavalloCubic_rat 1 7 1 7 (by norm_num) (by decide)

/-- `x¹² + x⁶ - 27` is irreducible over `ℚ`. -/
theorem irreducible_dodecicTrinomial_1_neg27 : Irreducible (dodecicTrinomial 1 (-27)) :=
  irreducible_dodecic_of_cube_not_sq 1 (-27) (-3) (by norm_num)
    (not_isSquare_of_between 109 10 (by norm_num)) (not_isSquare_rat_of_neg (by norm_num))
    (irreducible_cubic_rat 9 1 (by norm_num) (by decide))

/-- `cavalloCubic 1 (-27)` is irreducible over `ℚ`. -/
theorem irreducible_cavalloCubic_1_neg27 : Irreducible (cavalloCubic 1 (-27)) :=
  irreducible_cavalloCubic_of_irreducible_dodecic_of_isCube irreducible_dodecicTrinomial_1_neg27
    ⟨-3, by norm_num⟩

/-- `x¹² - 3` is irreducible over `ℚ`. -/
theorem irreducible_dodecicTrinomial_0_neg3 : Irreducible (dodecicTrinomial 0 (-3)) :=
  irreducible_dodecic_of_not_sq_not_cube 0 (-3) (not_isSquare_of_between 12 3 (by norm_num))
    (not_isSquare_rat_of_neg (by norm_num)) (not_isCube_of_between (-3) (-2) (by norm_num))

/-- `cavalloCubic 0 (-3)` is reducible over `ℚ`. -/
theorem not_irreducible_cavalloCubic_0_neg3 : ¬ Irreducible (cavalloCubic 0 (-3)) :=
  not_irreducible_cavalloCubic_of_root (r := 0) (by norm_num)

/-- `x¹² + 2` is irreducible over `ℚ`. -/
theorem irreducible_dodecicTrinomial_0_2 : Irreducible (dodecicTrinomial 0 2) :=
  irreducible_dodecic_of_not_sq_not_cube 0 2 (not_isSquare_rat_of_neg (by norm_num))
    (not_isSquare_of_between 2 1 (by norm_num)) (not_isCube_of_between 2 1 (by norm_num))

/-- `cavalloCubic 0 2` is reducible over `ℚ`. -/
theorem not_irreducible_cavalloCubic_0_2 : ¬ Irreducible (cavalloCubic 0 2) :=
  not_irreducible_cavalloCubic_of_root (r := 0) (by norm_num)

/-- `x¹² + 4 x⁶ - 2` is irreducible over `ℚ`. -/
theorem irreducible_dodecicTrinomial_4_neg2 : Irreducible (dodecicTrinomial 4 (-2)) :=
  irreducible_dodecic_of_not_sq_not_cube 4 (-2) (not_isSquare_of_between 24 4 (by norm_num))
    (not_isSquare_rat_of_neg (by norm_num)) (not_isCube_of_between (-2) (-2) (by norm_num))

/-- `cavalloCubic 4 (-2)` is irreducible over `ℚ`. -/
theorem irreducible_cavalloCubic_4_neg2 : Irreducible (cavalloCubic 4 (-2)) :=
  irreducible_cavalloCubic_rat 4 (-2) 4 (-2) (by norm_num) (by decide)

/-- `x¹² + x⁶ + 2` is irreducible over `ℚ`. -/
theorem irreducible_dodecicTrinomial_1_2 : Irreducible (dodecicTrinomial 1 2) :=
  irreducible_dodecic_of_not_sq_not_cube 1 2 (not_isSquare_rat_of_neg (by norm_num))
    (not_isSquare_of_between 2 1 (by norm_num)) (not_isCube_of_between 2 1 (by norm_num))

/-- `cavalloCubic 1 2` is irreducible over `ℚ`. -/
theorem irreducible_cavalloCubic_1_2 : Irreducible (cavalloCubic 1 2) :=
  irreducible_cavalloCubic_rat 1 2 1 2 (by norm_num) (by decide)

end Papers.arxiv_2410_00870

end
