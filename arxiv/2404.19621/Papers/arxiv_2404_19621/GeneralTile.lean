module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiying Dong, "Fibonacci and Lucas
   Sequences in Aperiodic Monotile Supertiles", arXiv:2404.19621,
   https://arxiv.org/abs/2404.19621. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_19621.Defs
public import Papers.arxiv_2404_19621.HiddenSequence
public import Papers.arxiv_2404_19621.SupertileRecurrence

import Mathlib.Tactic.FinCases

/-!
# General Aperiodic Monotile Supertiles `Tile(a, b)` and Scaling Limits

Formalization of the parameter domain, parallel alignment case `β = 0`, closed-form Fibonacci and
Lucas supervector expressions, repaired incremental step-angle formula, total rotation limit, and
fractal scaling limits for general `Tile(a, b)` monotiles from Shiying Dong, *Fibonacci and Lucas
Sequences in Aperiodic Monotile Supertiles* (`arXiv:2404.19621`).

## Main declarations

* `tileS_div_tileT_bounds`, `tileS_div_tileT_ne_of_ne`, `tileBeta_mem_union_Ioo`: admissible range
  `β ∈ (-π / 6, π / 12) ∪ (π / 12, π / 3)` for an aperiodic pair `(a, b)` (`a, b > 0`, `a ≠ b`).
* `tileBeta_eq_zero_iff`, `tileS_eq_zero_iff`, `supervec_parallel_of_tileS_eq_zero`,
  `superAngle_eq_zero_of_tileBeta_eq_zero`: characterization and parallel alignment when `β = 0`.
* `superComplex_eq_fib_lucas`, `superComplex_eq_binet`, `supervec_eq_fib_lucas`,
  `superAngle_eq`, `superAngle_eq_tan_beta`: closed forms `vₙ = F_{2n} s + L_{2n} t i` and
  `Vₙ = (F_{2n} s, L_{2n} t)`.
* `tendsto_superAngle`, `tendsto_superAngle_tan_beta`: total rotation limit
  `θₙ → arctan (s / (√5 t)) = arctan (tan β / √5)`.
* `superAngle_succ_sub`, `superAngle_sub_prev`, `superAngle_sub_prev_tan_beta`,
  `superAngle_sub_prev_eq_paper_iff`, `general_tile_proposition`: repaired incremental rotation
  step for Proposition 4 and exact characterization of when it matches `arctan (s / (Gₙ t))`.
* `tendsto_supervec_norm_ratio`, `tendsto_superAngle_tan_step_ratio`: asymptotic scaling ratios
  `‖V_{n+1}‖ / ‖Vₙ‖ → φ^2` and `tan (θ_{n+2} - θ_{n+1}) / tan (θ_{n+1} - θₙ) → φ^{-4}`.

## Source correspondence

* `rotatinghat.tex`: Sections *General Aperiodic Monotiles*
  (Proposition 4) and *Conclusions*.
-/

namespace Papers.arxiv_2404_19621

public section

/-! ### Parameter domain for `IsAperiodicPair a b` and the parallel case `β = 0` -/

/-- Exact evaluation `arctan ((√3 - 1) / (√3 + 1)) = π / 12`. -/
theorem arctan_sqrt_three_sub_one_div_add_one :
    Real.arctan ((Real.sqrt 3 - 1) / (Real.sqrt 3 + 1)) = Real.pi / 12 := by
  have h3pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hprod : (1 : ℝ) * -(Real.sqrt 3)⁻¹ < 1 := by
    have hinv : 0 < (Real.sqrt 3)⁻¹ := inv_pos.mpr h3pos
    linarith
  have hadd := Real.arctan_add hprod
  rw [Real.arctan_neg, Real.arctan_one, Real.arctan_inv_sqrt_three] at hadd
  have h3p1 : Real.sqrt 3 + 1 ≠ 0 := by positivity
  have harg :
      (1 + -(Real.sqrt 3)⁻¹) / (1 - 1 * -(Real.sqrt 3)⁻¹) =
        (Real.sqrt 3 - 1) / (Real.sqrt 3 + 1) := by
    field_simp [h3pos.ne', h3p1]
    ring
  rw [harg] at hadd
  linarith

/-- For `a > 0` and `b > 0`, the ratio `s / t` lies strictly in `(-1 / √3, √3)`. -/
theorem tileS_div_tileT_bounds {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    -(1 / Real.sqrt 3) < tileS a b / tileT a b ∧ tileS a b / tileT a b < Real.sqrt 3 := by
  have ht : 0 < tileT a b := tileT_pos ha hb
  have h3pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [show -(1 / Real.sqrt 3) = (-1) / Real.sqrt 3 by ring, div_lt_div_iff₀ h3pos ht,
      tileS_def, tileT_def]
    nlinarith [sq_nonneg (Real.sqrt 3)]
  · rw [div_lt_iff₀ ht, tileS_def, tileT_def]
    nlinarith [sq_nonneg (Real.sqrt 3)]

/-- For `IsAperiodicPair a b` (`a > 0`, `b > 0`, `a ≠ b`), `s / t ≠ (√3 - 1) / (√3 + 1)`. -/
theorem tileS_div_tileT_ne_of_ne {a b : ℝ} (hab : IsAperiodicPair a b) :
    tileS a b / tileT a b ≠ (Real.sqrt 3 - 1) / (Real.sqrt 3 + 1) := by
  rcases isAperiodicPair_iff.mp hab with ⟨ha, hb, hne⟩
  have ht : tileT a b ≠ 0 := tileT_ne_zero ha hb
  have h3p1 : Real.sqrt 3 + 1 ≠ 0 := by positivity
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  intro heq
  rw [div_eq_div_iff ht h3p1, tileS_def, tileT_def] at heq
  apply hne
  linear_combination -(1 / 2 : ℝ) * heq + ((b - a) / 4) * h3sq

/-- For `IsAperiodicPair a b`, the tilt angle `β = arctan (s / t)` lies in
`(-π / 6, π / 12) ∪ (π / 12, π / 3)`. -/
theorem tileBeta_mem_union_Ioo {a b : ℝ} (hab : IsAperiodicPair a b) :
    tileBeta a b ∈ Set.Ioo (-(Real.pi / 6)) (Real.pi / 12) ∪
      Set.Ioo (Real.pi / 12) (Real.pi / 3) := by
  rcases isAperiodicPair_iff.mp hab with ⟨ha, hb, _⟩
  obtain ⟨hlo, hhi⟩ := tileS_div_tileT_bounds ha hb
  have hne := tileS_div_tileT_ne_of_ne hab
  rw [tileBeta_def]
  have hlo_ang : -(Real.pi / 6) < Real.arctan (tileS a b / tileT a b) := by
    rw [← Real.arctan_inv_sqrt_three, ← Real.arctan_neg, Real.arctan_lt_arctan_iff]
    simpa [one_div] using hlo
  have hhi_ang : Real.arctan (tileS a b / tileT a b) < Real.pi / 3 := by
    rw [← Real.arctan_sqrt_three, Real.arctan_lt_arctan_iff]
    exact hhi
  have hne12 : Real.arctan (tileS a b / tileT a b) ≠ Real.pi / 12 := by
    rw [← arctan_sqrt_three_sub_one_div_add_one, ne_eq, Real.arctan_inj]
    exact hne
  rcases lt_or_gt_of_ne hne12 with hlt | hgt
  · exact Or.inl ⟨hlo_ang, hlt⟩
  · exact Or.inr ⟨hgt, hhi_ang⟩

/-- For `a > 0` and `b > 0`, `β = 0` if and only if `s = 0`. -/
theorem tileBeta_eq_zero_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    tileBeta a b = 0 ↔ tileS a b = 0 := by
  rw [tileBeta_def, Real.arctan_eq_zero_iff, div_eq_zero_iff]
  simp [tileT_ne_zero ha hb]

/-- Characterization `s = 0 ↔ a = √3 * b`. -/
theorem tileS_eq_zero_iff (a b : ℝ) : tileS a b = 0 ↔ a = Real.sqrt 3 * b := by
  rw [tileS_def]
  constructor <;> intro h <;> linarith

/-! ### Closed-form Fibonacci/Lucas supervectors and parallel alignment -/

/-- Closed-form complex supervector `vₙ = F_{2n} s + L_{2n} t i` for `Tile(a, b)`. -/
theorem superComplex_eq_fib_lucas (a b : ℝ) (n : ℕ) :
    superComplex a b n =
      (Nat.fib (2 * n) : ℝ) * tileS a b + ((Nat.lucas (2 * n) : ℝ) * tileT a b) * Complex.I := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [superComplex_zero]
    simp
  | one =>
    rw [superComplex_one]
    simp
  | more k ih0 ih1 =>
    rw [superComplex_add_two_recurrence, ih0, ih1,
      fib_two_mul_cast_recurrence (R := ℝ) k, lucas_two_mul_cast_recurrence (R := ℝ) k]
    push_cast
    ring

/-- Complex Binet expansion of `vₙ` for general `Tile(a, b)`. -/
theorem superComplex_eq_binet (a b : ℝ) (n : ℕ) :
    superComplex a b n =
      ((tileS a b : ℂ) / Real.sqrt 5 + tileT a b * Complex.I) * (Real.goldenRatio : ℂ) ^ (2 * n) +
        (-(tileS a b / Real.sqrt 5) + tileT a b * Complex.I) *
          (Real.goldenRatio : ℂ) ^ (-(2 * n : ℤ)) := by
  rw [superComplex_eq_fib_lucas, ← binet_complex_eq]

/-- Closed-form planar supervector `Vₙ = (F_{2n} s, L_{2n} t)` for `Tile(a, b)`. -/
theorem supervec_eq_fib_lucas (a b : ℝ) (n : ℕ) :
    supervec a b n =
      !₂[(Nat.fib (2 * n) : ℝ) * tileS a b, (Nat.lucas (2 * n) : ℝ) * tileT a b] := by
  ext i
  fin_cases i
  · simp [superComplex_eq_fib_lucas]
  · simp [superComplex_eq_fib_lucas]

/-- When `s = 0`, every supervector `Vₙ` is a scalar multiple `(L_{2n} / 2) • V₀` of `V₀`. -/
theorem supervec_parallel_of_tileS_eq_zero {a b : ℝ} (hs : tileS a b = 0) (n : ℕ) :
    supervec a b n = ((Nat.lucas (2 * n) : ℝ) / 2) • supervec a b 0 := by
  ext i
  fin_cases i
  · simp [supervec_eq_fib_lucas, hs]
  · simp [supervec_eq_fib_lucas]
    ring

/-- When `a > 0`, `b > 0`, and `β = 0`, every supervector `Vₙ` is a scalar multiple
`(L_{2n} / 2) • V₀` of `V₀`. -/
theorem supervec_parallel_of_tileBeta_eq_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hbeta : tileBeta a b = 0) (n : ℕ) :
    supervec a b n = ((Nat.lucas (2 * n) : ℝ) / 2) • supervec a b 0 :=
  supervec_parallel_of_tileS_eq_zero ((tileBeta_eq_zero_iff ha hb).mp hbeta) n

/-- Closed-form clockwise rotation angle `θₙ = arctan (F_{2n} s / (L_{2n} t))` for
`Tile(a, b)`. -/
theorem superAngle_eq (a b : ℝ) (n : ℕ) :
    superAngle a b n =
      Real.arctan
        ((Nat.fib (2 * n) : ℝ) * tileS a b / ((Nat.lucas (2 * n) : ℝ) * tileT a b)) := by
  rw [superAngle_def, supervec_eq_fib_lucas]
  simp

/-- Tilt-angle form `θₙ = arctan (F_{2n} tan β / L_{2n})` for `Tile(a, b)` with `a > 0`,
`b > 0`. -/
theorem superAngle_eq_tan_beta {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    superAngle a b n =
      Real.arctan ((Nat.fib (2 * n) : ℝ) * Real.tan (tileBeta a b) / Nat.lucas (2 * n)) := by
  have ht : tileT a b ≠ 0 := tileT_ne_zero ha hb
  rw [superAngle_eq, tileBeta_def, Real.tan_arctan]
  congr 1
  field_simp [ht]

/-- When `a > 0`, `b > 0`, and `β = 0`, the rotation angle vanishes at every generation:
`θₙ = 0`. -/
theorem superAngle_eq_zero_of_tileBeta_eq_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hbeta : tileBeta a b = 0) (n : ℕ) : superAngle a b n = 0 := by
  have hs : tileS a b = 0 := (tileBeta_eq_zero_iff ha hb).mp hbeta
  simp [superAngle_eq, hs]

/-! ### Total rotation limit and repaired incremental step angle (Proposition 4) -/

/-- Total rotation limit `θₙ → arctan (s / (√5 t))` as `n → ∞` for `Tile(a, b)`. -/
theorem tendsto_superAngle (a b : ℝ) :
    Filter.Tendsto (superAngle a b) Filter.atTop
      (nhds (Real.arctan (tileS a b / (Real.sqrt 5 * tileT a b)))) := by
  refine (tendsto_arctan_scaled_fib_div_lucas (tileS a b) (tileT a b)).congr fun n ↦ ?_
  exact (superAngle_eq a b n).symm

/-- Total rotation limit `θₙ → arctan (tan β / √5)` as `n → ∞` for `Tile(a, b)`. -/
theorem tendsto_superAngle_tan_beta {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Filter.Tendsto (superAngle a b) Filter.atTop
      (nhds (Real.arctan (Real.tan (tileBeta a b) / Real.sqrt 5))) := by
  have ht : tileT a b ≠ 0 := tileT_ne_zero ha hb
  have hlim := tendsto_superAngle a b
  rw [tileBeta_def, Real.tan_arctan]
  have heq :
      tileS a b / (Real.sqrt 5 * tileT a b) =
        (tileS a b / tileT a b) / Real.sqrt 5 := by
    field_simp [ht]
  rwa [heq] at hlim

/-- Exact incremental rotation step `θ_{n+1} - θₙ` for `Tile(a, b)` with `a > 0`, `b > 0`. -/
theorem superAngle_succ_sub {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    superAngle a b (n + 1) - superAngle a b n =
      Real.arctan
        ((10 * tileS a b * tileT a b) /
          ((5 * tileT a b ^ 2 + tileS a b ^ 2) * Nat.lucas (4 * n + 2) +
            3 * (5 * tileT a b ^ 2 - tileS a b ^ 2))) := by
  have ht : tileT a b ≠ 0 := tileT_ne_zero ha hb
  rw [superAngle_eq, superAngle_eq]
  exact arctan_scaled_fib_div_lucas_sub ht n

/-- Exact incremental rotation step `θₙ - θ_{n-1}` for `Tile(a, b)` (`n ≥ 1`, `a > 0`,
`b > 0`). -/
theorem superAngle_sub_prev {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {n : ℕ} (hn : 1 ≤ n) :
    superAngle a b n - superAngle a b (n - 1) =
      Real.arctan
        ((10 * tileS a b * tileT a b) /
          ((5 * tileT a b ^ 2 + tileS a b ^ 2) * Nat.lucas (4 * n - 2) +
            3 * (5 * tileT a b ^ 2 - tileS a b ^ 2))) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa [show 4 * (k + 1) - 2 = 4 * k + 2 by omega] using
    superAngle_succ_sub ha hb k

/-- Tilt-angle form of the exact incremental rotation step `θₙ - θ_{n-1}` for `Tile(a, b)`. -/
theorem superAngle_sub_prev_tan_beta {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {n : ℕ} (hn : 1 ≤ n) :
    superAngle a b n - superAngle a b (n - 1) =
      Real.arctan
        ((10 * Real.tan (tileBeta a b)) /
          ((5 + Real.tan (tileBeta a b) ^ 2) * Nat.lucas (4 * n - 2) +
            3 * (5 - Real.tan (tileBeta a b) ^ 2))) := by
  have ht : tileT a b ≠ 0 := tileT_ne_zero ha hb
  rw [superAngle_sub_prev ha hb hn, tileBeta_def, Real.tan_arctan]
  congr 1
  field_simp [ht]

private theorem lucas_four_mul_add_two_ge_three (k : ℕ) : 3 ≤ Nat.lucas (4 * k + 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : Nat.lucas (4 * k + 4) = Nat.lucas (4 * k + 2) + Nat.lucas (4 * k + 3) := by
      rw [show 4 * k + 4 = 4 * k + 2 + 2 by omega]
      exact Nat.lucas_add_two (4 * k + 2)
    have h2 : Nat.lucas (4 * (k + 1) + 2) = Nat.lucas (4 * k + 4) + Nat.lucas (4 * k + 5) := by
      rw [show 4 * (k + 1) + 2 = 4 * k + 4 + 2 by omega]
      exact Nat.lucas_add_two (4 * k + 4)
    omega

private theorem lucas_four_mul_sub_two_eq_three_iff {n : ℕ} (hn : 1 ≤ n) :
    Nat.lucas (4 * n - 2) = 3 ↔ n = 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show 4 * (k + 1) - 2 = 4 * k + 2 by omega]
  cases k with
  | zero => simp
  | succ k =>
    have hge := lucas_four_mul_add_two_ge_three k
    have h1 : Nat.lucas (4 * k + 4) = Nat.lucas (4 * k + 2) + Nat.lucas (4 * k + 3) := by
      rw [show 4 * k + 4 = 4 * k + 2 + 2 by omega]
      exact Nat.lucas_add_two (4 * k + 2)
    have h2 : Nat.lucas (4 * (k + 1) + 2) = Nat.lucas (4 * k + 4) + Nat.lucas (4 * k + 5) := by
      rw [show 4 * (k + 1) + 2 = 4 * k + 4 + 2 by omega]
      exact Nat.lucas_add_two (4 * k + 4)
    have hpos : 0 < Nat.lucas (4 * k + 3) := Nat.lucas_pos _
    constructor <;> intro h <;> omega

/-- Exact characterization of when the incremental step angle `θₙ - θ_{n-1}` equals the formula
`arctan (s / (Gₙ t))`: it holds if and only if `n = 1`, `s = 0` (`a = √3 b`), or
`s^2 = t^2 / 3` (which includes the hat family `b = √3 a`). -/
theorem superAngle_sub_prev_eq_paper_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {n : ℕ} (hn : 1 ≤ n) :
    superAngle a b n - superAngle a b (n - 1) =
        Real.arctan (tileS a b / (hiddenSeq n * tileT a b)) ↔
      n = 1 ∨ tileS a b = 0 ∨ tileS a b ^ 2 = tileT a b ^ 2 / 3 := by
  have ht : tileT a b ≠ 0 := tileT_ne_zero ha hb
  have hGpos : (0 : ℝ) < hiddenSeq n := Nat.cast_pos.mpr (hiddenSeq_pos hn)
  have hG15 : (15 : ℝ) * hiddenSeq n = 8 * (Nat.lucas (4 * n - 2) : ℝ) + 21 := by
    exact_mod_cast fifteen_mul_hiddenSeq hn
  have hLge3 : (3 : ℝ) ≤ (Nat.lucas (4 * n - 2) : ℝ) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [show 4 * (k + 1) - 2 = 4 * k + 2 by omega]
    exact_mod_cast lucas_four_mul_add_two_ge_three k
  set s : ℝ := tileS a b
  set t : ℝ := tileT a b
  set L : ℝ := (Nat.lucas (4 * n - 2) : ℝ)
  set G : ℝ := (hiddenSeq n : ℝ)
  set D : ℝ := (5 * t ^ 2 + s ^ 2) * L + 3 * (5 * t ^ 2 - s ^ 2)
  have hDpos : 0 < D := by
    have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero ht
    have hs2 : 0 ≤ s ^ 2 := sq_nonneg s
    dsimp only [D]
    nlinarith
  rw [superAngle_sub_prev ha hb hn, Real.arctan_inj,
    div_eq_div_iff hDpos.ne' (mul_ne_zero hGpos.ne' ht)]
  have hpoly :
      3 * ((10 * s * t) * (G * t) - s * D) =
        s * (L - 3) * (t ^ 2 - 3 * s ^ 2) := by
    dsimp only [D]
    linear_combination 2 * s * t ^ 2 * hG15
  have hzero_iff : (10 * s * t) * (G * t) = s * D ↔
      s * (L - 3) * (t ^ 2 - 3 * s ^ 2) = 0 := by
    constructor
    · intro h
      rw [← hpoly, h, sub_self, mul_zero]
    · intro h
      rw [← hpoly] at h
      linarith
  rw [hzero_iff, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  have hL3_iff : L = 3 ↔ n = 1 := by
    dsimp only [L]
    exact_mod_cast lucas_four_mul_sub_two_eq_three_iff hn
  have hst_iff : t ^ 2 = 3 * s ^ 2 ↔ s ^ 2 = t ^ 2 / 3 := by
    constructor <;> intro h <;> linarith
  rw [hL3_iff, hst_iff]
  tauto

/-- Closed-form supervectors `Vₙ = (F_{2n} s, L_{2n} t)`, exact incremental rotation step
`θₙ - θ_{n-1}`, and total rotation limit `θₙ → arctan (s / (√5 t)) = arctan (tan β / √5)` for
any admissible aperiodic parameter pair `(a, b)`. -/
theorem general_tile_proposition {a b : ℝ} (hab : IsAperiodicPair a b) :
    (∀ n : ℕ,
      supervec a b n =
        !₂[(Nat.fib (2 * n) : ℝ) * tileS a b, (Nat.lucas (2 * n) : ℝ) * tileT a b]) ∧
    (∀ n : ℕ, 1 ≤ n →
      superAngle a b n - superAngle a b (n - 1) =
        Real.arctan
          ((10 * tileS a b * tileT a b) /
            ((5 * tileT a b ^ 2 + tileS a b ^ 2) * Nat.lucas (4 * n - 2) +
              3 * (5 * tileT a b ^ 2 - tileS a b ^ 2))) ∧
      superAngle a b n - superAngle a b (n - 1) =
        Real.arctan
          ((10 * Real.tan (tileBeta a b)) /
            ((5 + Real.tan (tileBeta a b) ^ 2) * Nat.lucas (4 * n - 2) +
              3 * (5 - Real.tan (tileBeta a b) ^ 2)))) ∧
    (Filter.Tendsto (superAngle a b) Filter.atTop
        (nhds (Real.arctan (tileS a b / (Real.sqrt 5 * tileT a b)))) ∧
      Filter.Tendsto (superAngle a b) Filter.atTop
        (nhds (Real.arctan (Real.tan (tileBeta a b) / Real.sqrt 5)))) := by
  rcases isAperiodicPair_iff.mp hab with ⟨ha, hb, _⟩
  refine
    ⟨supervec_eq_fib_lucas a b, ?_, tendsto_superAngle a b, tendsto_superAngle_tan_beta ha hb⟩
  intro n hn
  exact ⟨superAngle_sub_prev ha hb hn, superAngle_sub_prev_tan_beta ha hb hn⟩

/-! ### Fractal scaling limits in the Conclusions section -/

private theorem supervec_norm_sq (a b : ℝ) (n : ℕ) :
    ‖supervec a b n‖ ^ 2 =
      ((Nat.fib (2 * n) : ℝ) * tileS a b) ^ 2 + ((Nat.lucas (2 * n) : ℝ) * tileT a b) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, supervec_eq_fib_lucas]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  exact Real.sq_sqrt (by positivity)

private theorem tendsto_goldenRatio_neg_four_mul :
    Filter.Tendsto (fun n : ℕ ↦ Real.goldenRatio ^ (-(4 * n : ℤ))) Filter.atTop (nhds 0) := by
  have hidx : Filter.Tendsto (fun n : ℕ ↦ 2 * n) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun M ↦ ⟨M, fun n hn ↦ by omega⟩
  refine (tendsto_goldenRatio_neg_two_mul.comp hidx).congr (fun n ↦ ?_)
  dsimp only [Function.comp_apply]
  congr 1
  push_cast
  ring

private theorem tendsto_supervec_norm_sq_div_goldenRatio_four_mul (a b : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ ‖supervec a b n‖ ^ 2 / Real.goldenRatio ^ (4 * n))
      Filter.atTop (nhds (tileS a b ^ 2 / 5 + tileT a b ^ 2)) := by
  have hrewrite :
      (fun n : ℕ ↦ ‖supervec a b n‖ ^ 2 / Real.goldenRatio ^ (4 * n)) =
        fun n : ℕ ↦
          (((1 - Real.goldenRatio ^ (-(4 * n : ℤ))) / Real.sqrt 5) * tileS a b) ^ 2 +
            ((1 + Real.goldenRatio ^ (-(4 * n : ℤ))) * tileT a b) ^ 2 := by
    ext n
    rw [supervec_norm_sq]
    have hpne : Real.goldenRatio ≠ 0 := Real.goldenRatio_ne_zero
    have hp2ne : Real.goldenRatio ^ (2 * n) ≠ 0 := pow_ne_zero _ hpne
    have hpow :
        Real.goldenRatio ^ (-(2 * n : ℤ)) / Real.goldenRatio ^ (2 * n) =
          Real.goldenRatio ^ (-(4 * n : ℤ)) := by
      rw [← zpow_natCast Real.goldenRatio (2 * n), ← zpow_sub₀ hpne]
      congr 1
      omega
    have hF :
        (Nat.fib (2 * n) : ℝ) / Real.goldenRatio ^ (2 * n) =
          (1 - Real.goldenRatio ^ (-(4 * n : ℤ))) / Real.sqrt 5 := by
      rw [coe_fib_two_mul_eq_goldenRatio, ← hpow]
      field_simp [hp2ne]
    have hL :
        (Nat.lucas (2 * n) : ℝ) / Real.goldenRatio ^ (2 * n) =
          1 + Real.goldenRatio ^ (-(4 * n : ℤ)) := by
      rw [coe_lucas_two_mul_eq_goldenRatio, ← hpow]
      field_simp [hp2ne]
    have hp4 : Real.goldenRatio ^ (4 * n) = (Real.goldenRatio ^ (2 * n)) ^ 2 := by ring
    rw [hp4, ← hF, ← hL]
    field_simp [hp2ne]
  rw [hrewrite]
  have h4 := tendsto_goldenRatio_neg_four_mul
  have h1 :
      Filter.Tendsto
          (fun n : ℕ ↦ (((1 - Real.goldenRatio ^ (-(4 * n : ℤ))) / Real.sqrt 5) * tileS a b) ^ 2)
        Filter.atTop (nhds ((((1 - 0) / Real.sqrt 5) * tileS a b) ^ 2)) :=
    ((((tendsto_const_nhds (x := (1 : ℝ))).sub h4).div_const (Real.sqrt 5)).mul_const
      (tileS a b)).pow 2
  have h2 :
      Filter.Tendsto (fun n : ℕ ↦ ((1 + Real.goldenRatio ^ (-(4 * n : ℤ))) * tileT a b) ^ 2)
        Filter.atTop (nhds (((1 + 0) * tileT a b) ^ 2)) :=
    (((tendsto_const_nhds (x := (1 : ℝ))).add h4).mul_const (tileT a b)).pow 2
  have hsum := h1.add h2
  have h5sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hlim_eq :
      (((1 - 0) / Real.sqrt 5) * tileS a b) ^ 2 + ((1 + 0) * tileT a b) ^ 2 =
        tileS a b ^ 2 / 5 + tileT a b ^ 2 := by
    calc
      (((1 - 0) / Real.sqrt 5) * tileS a b) ^ 2 + ((1 + 0) * tileT a b) ^ 2
        = tileS a b ^ 2 / Real.sqrt 5 ^ 2 + tileT a b ^ 2 := by ring
      _ = tileS a b ^ 2 / 5 + tileT a b ^ 2 := by rw [h5sq]
  rwa [hlim_eq] at hsum

private theorem supervec_norm_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    0 < ‖supervec a b n‖ := by
  have ht : 0 < tileT a b := tileT_pos ha hb
  have hL : (0 : ℝ) < Nat.lucas (2 * n) := Nat.cast_pos.mpr (Nat.lucas_pos _)
  have hsq : 0 < ‖supervec a b n‖ ^ 2 := by
    rw [supervec_norm_sq]
    positivity
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith)

/-- Supervector length scaling limit `‖V_{n+1}‖ / ‖Vₙ‖ → φ^2` as `n → ∞` for `Tile(a, b)`. -/
theorem tendsto_supervec_norm_ratio {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Filter.Tendsto (fun n : ℕ ↦ ‖supervec a b (n + 1)‖ / ‖supervec a b n‖)
      Filter.atTop (nhds (Real.goldenRatio ^ 2)) := by
  have ht : 0 < tileT a b := tileT_pos ha hb
  have hlim_pos : 0 < tileS a b ^ 2 / 5 + tileT a b ^ 2 := by positivity
  have hbase := tendsto_supervec_norm_sq_div_goldenRatio_four_mul a b
  have hsucc :
      Filter.Tendsto
          (fun n : ℕ ↦ ‖supervec a b (n + 1)‖ ^ 2 / Real.goldenRatio ^ (4 * (n + 1)))
          Filter.atTop (nhds (tileS a b ^ 2 / 5 + tileT a b ^ 2)) :=
    hbase.comp (Filter.tendsto_add_atTop_nat 1)
  have hratio_sq :
      Filter.Tendsto
          (fun n : ℕ ↦
            (‖supervec a b (n + 1)‖ ^ 2 / Real.goldenRatio ^ (4 * (n + 1))) /
              (‖supervec a b n‖ ^ 2 / Real.goldenRatio ^ (4 * n)))
          Filter.atTop (nhds 1) := by
    have hdiv := hsucc.div hbase hlim_pos.ne'
    rw [div_self hlim_pos.ne'] at hdiv
    exact hdiv.congr (fun _ ↦ rfl)
  have hrewrite :
      (fun n : ℕ ↦ ‖supervec a b (n + 1)‖ / ‖supervec a b n‖) =
        fun n : ℕ ↦
          Real.goldenRatio ^ 2 *
            Real.sqrt
              ((‖supervec a b (n + 1)‖ ^ 2 / Real.goldenRatio ^ (4 * (n + 1))) /
                (‖supervec a b n‖ ^ 2 / Real.goldenRatio ^ (4 * n))) := by
    ext n
    have hn0 : ‖supervec a b n‖ ≠ 0 := (supervec_norm_pos ha hb n).ne'
    have hpne : Real.goldenRatio ≠ 0 := Real.goldenRatio_ne_zero
    have hnonneg :
        0 ≤ (‖supervec a b (n + 1)‖ ^ 2 / Real.goldenRatio ^ (4 * (n + 1))) /
          (‖supervec a b n‖ ^ 2 / Real.goldenRatio ^ (4 * n)) := by
      positivity [Real.goldenRatio_pos]
    apply sq_eq_sq₀ (by positivity) (by positivity [Real.goldenRatio_pos]) |>.mp
    rw [mul_pow, Real.sq_sqrt hnonneg,
      show Real.goldenRatio ^ (4 * (n + 1)) =
        Real.goldenRatio ^ 4 * Real.goldenRatio ^ (4 * n) by ring]
    field_simp [hn0, hpne]
  rw [hrewrite]
  have hlim :=
    (tendsto_const_nhds (x := Real.goldenRatio ^ 2)).mul
      ((Real.continuous_sqrt.tendsto 1).comp hratio_sq)
  simpa using hlim

private theorem coe_lucas_two_mul_zpow (m : ℕ) :
    (Nat.lucas (2 * m) : ℝ) =
      Real.goldenRatio ^ (2 * (m : ℤ)) + Real.goldenRatio ^ (-(2 * (m : ℤ))) := by
  rw [coe_lucas_two_mul_eq_goldenRatio, ← zpow_natCast]
  simp only [Nat.cast_mul, Nat.cast_ofNat]

/-- Incremental step-angle tangent scaling limit
`tan (θ_{n+2} - θ_{n+1}) / tan (θ_{n+1} - θₙ) → φ^{-4}` as `n → ∞` for `Tile(a, b)`
with `s ≠ 0` (`β ≠ 0`). -/
theorem tendsto_superAngle_tan_step_ratio {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hs : tileS a b ≠ 0) :
    Filter.Tendsto
        (fun n : ℕ ↦
          Real.tan (superAngle a b (n + 2) - superAngle a b (n + 1)) /
            Real.tan (superAngle a b (n + 1) - superAngle a b n))
        Filter.atTop (nhds (Real.goldenRatio ^ (-4 : ℤ))) := by
  have ht : 0 < tileT a b := tileT_pos ha hb
  set s : ℝ := tileS a b
  set t : ℝ := tileT a b
  set A : ℝ := 5 * t ^ 2 + s ^ 2
  set B : ℝ := 3 * (5 * t ^ 2 - s ^ 2)
  have hApos : 0 < A := by dsimp only [A]; positivity
  have hden_pos : ∀ m : ℕ, 0 < A * (Nat.lucas (4 * m + 2) : ℝ) + B := by
    intro m
    have hL : (3 : ℝ) ≤ (Nat.lucas (4 * m + 2) : ℝ) := by
      exact_mod_cast lucas_four_mul_add_two_ge_three m
    have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero ht.ne'
    have hs2 : 0 ≤ s ^ 2 := sq_nonneg s
    dsimp only [A, B]
    nlinarith
  have hrewrite :
      (fun n : ℕ ↦
          Real.tan (superAngle a b (n + 2) - superAngle a b (n + 1)) /
            Real.tan (superAngle a b (n + 1) - superAngle a b n)) =
        fun n : ℕ ↦
          (A * Real.goldenRatio ^ (-4 : ℤ) + A * Real.goldenRatio ^ (-(8 * n + 8 : ℤ)) +
              B * Real.goldenRatio ^ (-(4 * n + 6 : ℤ))) /
            (A + A * Real.goldenRatio ^ (-(8 * n + 12 : ℤ)) +
              B * Real.goldenRatio ^ (-(4 * n + 6 : ℤ))) := by
    ext n
    rw [superAngle_succ_sub ha hb (n + 1), superAngle_succ_sub ha hb n,
      Real.tan_arctan, Real.tan_arctan]
    have hd1 : A * (Nat.lucas (4 * (n + 1) + 2) : ℝ) + B ≠ 0 := (hden_pos (n + 1)).ne'
    have hd0 : A * (Nat.lucas (4 * n + 2) : ℝ) + B ≠ 0 := (hden_pos n).ne'
    have hcancel :
        ((10 * s * t) / (A * (Nat.lucas (4 * (n + 1) + 2) : ℝ) + B)) /
            ((10 * s * t) / (A * (Nat.lucas (4 * n + 2) : ℝ) + B)) =
          (A * (Nat.lucas (4 * n + 2) : ℝ) + B) /
            (A * (Nat.lucas (4 * (n + 1) + 2) : ℝ) + B) := by
      field_simp [hs, ht.ne', hd1, hd0]
    rw [hcancel]
    have hL0 := coe_lucas_two_mul_zpow (2 * n + 1)
    have hL1 := coe_lucas_two_mul_zpow (2 * n + 3)
    rw [show 2 * (2 * n + 1) = 4 * n + 2 by omega] at hL0
    rw [show 2 * (2 * n + 3) = 4 * (n + 1) + 2 by omega] at hL1
    have hpne : Real.goldenRatio ≠ 0 := Real.goldenRatio_ne_zero
    have hpow_ne : Real.goldenRatio ^ (4 * n + 6 : ℤ) ≠ 0 := zpow_ne_zero _ hpne
    rw [hL0, hL1]
    rw [show 2 * ((2 * n + 1 : ℕ) : ℤ) = (4 * n + 2 : ℤ) by push_cast; ring,
      show 2 * ((2 * n + 3 : ℕ) : ℤ) = (4 * n + 6 : ℤ) by push_cast; ring]
    have ha0 :
        Real.goldenRatio ^ (4 * n + 2 : ℤ) / Real.goldenRatio ^ (4 * n + 6 : ℤ) =
          Real.goldenRatio ^ (-4 : ℤ) := by
      rw [← zpow_sub₀ hpne]; congr 1; omega
    have hb0 :
        Real.goldenRatio ^ (-(4 * n + 2 : ℤ)) / Real.goldenRatio ^ (4 * n + 6 : ℤ) =
          Real.goldenRatio ^ (-(8 * n + 8 : ℤ)) := by
      rw [← zpow_sub₀ hpne]; congr 1; omega
    have hc0 :
        Real.goldenRatio ^ (-(4 * n + 6 : ℤ)) / Real.goldenRatio ^ (4 * n + 6 : ℤ) =
          Real.goldenRatio ^ (-(8 * n + 12 : ℤ)) := by
      rw [← zpow_sub₀ hpne]; congr 1; omega
    have hd0' :
        (1 : ℝ) / Real.goldenRatio ^ (4 * n + 6 : ℤ) =
          Real.goldenRatio ^ (-(4 * n + 6 : ℤ)) := by
      rw [one_div, ← zpow_neg]
    calc
      (A * (Real.goldenRatio ^ (4 * n + 2 : ℤ) + Real.goldenRatio ^ (-(4 * n + 2 : ℤ))) + B) /
          (A * (Real.goldenRatio ^ (4 * n + 6 : ℤ) + Real.goldenRatio ^ (-(4 * n + 6 : ℤ))) + B)
        = (A * (Real.goldenRatio ^ (4 * n + 2 : ℤ) / Real.goldenRatio ^ (4 * n + 6 : ℤ)) +
              A * (Real.goldenRatio ^ (-(4 * n + 2 : ℤ)) / Real.goldenRatio ^ (4 * n + 6 : ℤ)) +
              B * ((1 : ℝ) / Real.goldenRatio ^ (4 * n + 6 : ℤ))) /
            (A * (Real.goldenRatio ^ (4 * n + 6 : ℤ) / Real.goldenRatio ^ (4 * n + 6 : ℤ)) +
              A * (Real.goldenRatio ^ (-(4 * n + 6 : ℤ)) / Real.goldenRatio ^ (4 * n + 6 : ℤ)) +
              B * ((1 : ℝ) / Real.goldenRatio ^ (4 * n + 6 : ℤ))) := by field_simp [hpow_ne]
      _ = _ := by rw [ha0, hb0, hc0, hd0', div_self hpow_ne, mul_one]
  rw [hrewrite]
  have hidx1 : Filter.Tendsto (fun n : ℕ ↦ 4 * n + 4) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun M ↦ ⟨M, fun n hn ↦ by omega⟩
  have hidx2 : Filter.Tendsto (fun n : ℕ ↦ 2 * n + 3) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun M ↦ ⟨M, fun n hn ↦ by omega⟩
  have hidx3 : Filter.Tendsto (fun n : ℕ ↦ 4 * n + 6) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun M ↦ ⟨M, fun n hn ↦ by omega⟩
  have h1 :
      Filter.Tendsto (fun n : ℕ ↦ Real.goldenRatio ^ (-(8 * n + 8 : ℤ)))
        Filter.atTop (nhds 0) := by
    refine (tendsto_goldenRatio_neg_two_mul.comp hidx1).congr fun n ↦ ?_
    dsimp only [Function.comp_apply]
    congr 1; push_cast; ring
  have h2 :
      Filter.Tendsto (fun n : ℕ ↦ Real.goldenRatio ^ (-(4 * n + 6 : ℤ)))
        Filter.atTop (nhds 0) := by
    refine (tendsto_goldenRatio_neg_two_mul.comp hidx2).congr fun n ↦ ?_
    dsimp only [Function.comp_apply]
    congr 1; push_cast; ring
  have h3 :
      Filter.Tendsto (fun n : ℕ ↦ Real.goldenRatio ^ (-(8 * n + 12 : ℤ)))
        Filter.atTop (nhds 0) := by
    refine (tendsto_goldenRatio_neg_two_mul.comp hidx3).congr fun n ↦ ?_
    dsimp only [Function.comp_apply]
    congr 1; push_cast; ring
  have hden_lim_ne : A + A * 0 + B * 0 ≠ 0 := by
    simp [hApos.ne']
  have hdiv :=
    (((tendsto_const_nhds (x := A * Real.goldenRatio ^ (-4 : ℤ))).add (h1.const_mul A)).add
      (h2.const_mul B)).div
      (((tendsto_const_nhds (x := A)).add (h3.const_mul A)).add (h2.const_mul B))
      hden_lim_ne
  have hlim_eq :
      (A * Real.goldenRatio ^ (-4 : ℤ) + A * 0 + B * 0) / (A + A * 0 + B * 0) =
        Real.goldenRatio ^ (-4 : ℤ) := by
    field_simp [hApos.ne']
    ring
  rwa [hlim_eq] at hdiv

end

end Papers.arxiv_2404_19621
