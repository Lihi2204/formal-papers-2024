module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Hilgart, Volker Ziegler, "On the
   unique solvability of the simultaneous Pell equations $x^2-ay^2 = 1$ and $z^2-bx^2 = 1$",
   arXiv:2406.06191 (v1), https://arxiv.org/abs/2406.06191v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2406_06191.MainTheoremProof

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Real.GoldenRatio
import TauCeti.NumberTheory.Height.NumberField

/-!
# Implementation Procedure and Reduction Bounds (`Section 4`)

This module formalizes Section 4 of Hilgart and Ziegler
(`arXiv:2406.06191v1`):
1. Parameterization of all positive solutions to `z^2 - b x^2 = 1` by powers of the fundamental unit
   `ε = Pell.quadraticFundamentalUnit b > 1` of the quadratic number field `ℚ[√b]`, together with
   irrationality of `cfMu b = log √b / log ε` for nonsquare `b ≥ 2`.
2. Continued-fraction upper bound `c_{n₁}`.
3. Squarefree part `Π` of `x_n^2 - 1`, a counterexample (`(a, b, x, y, z) = (14, 3, 15, 4, 26)`)
   to the literal `c_l` denominator `2 √Π` on line 408 of `main.tex`, and the repaired bound
   `c_l = ⌊log γ_n / log(2 √Π)⌋` from Algorithm line 556.
4. Baker–Davenport reduction of `\label{eq:linearform_gamma}` to `c_{n₂}` and the rational square
   criterion `((x_{n'}^2 - 1) / (x_n^2 - 1)) = (y' / y)^2`.
5. Implementation remarks (Remark 4.2: `m < c log m → m < 2 c log c` and `Φ^{k-1} ≤ q_k`) and
   elimination of the square-`b` and diagonal (`a = b`) boundary cases for Theorem 1.3.
-/

@[expose] public section

open Real GenContFract IntermediateField

namespace Papers.arxiv_2406_06191

/-! ### Quadratic Field Fundamental Unit `ε` of `ℚ[√b]` -/

/-- Fundamental unit `ε > 1` of the quadratic number field `ℚ[√b]`, defined via the minimal
positive solution `(minPellFourM b, minPellFourN b)` to `M^2 - b N^2 = ±4`. -/
noncomputable def quadFieldUnit (b : ℕ) : ℝ := Pell.quadraticFundamentalUnit b

/-- Definitional formula for `quadFieldUnit`. -/
@[simp, grind =]
lemma quadFieldUnit_def (b : ℕ) : quadFieldUnit b = Pell.quadraticFundamentalUnit b := rfl

private lemma not_isSquare_nat_of_int {b : ℕ} (hsq : ¬ IsSquare (b : ℤ)) : ¬ IsSquare b :=
  mt (fun ⟨k, hk⟩ ↦ ⟨(k : ℤ), by exact_mod_cast hk⟩) hsq

/-- For nonsquare `b ≥ 2`, `(3 / 2 : ℝ) < quadFieldUnit b`. -/
lemma three_halves_lt_quadFieldUnit {b : ℕ} (hb : 2 ≤ b) (hsq : ¬ IsSquare (b : ℤ)) :
    (3 / 2 : ℝ) < quadFieldUnit b := by
  have hsqN : ¬ IsSquare b := not_isSquare_nat_of_int hsq
  have hmin := Pell.isPellFourSol_minPellFour_of_not_isSquare hsqN
  set M₀ := Pell.minPellFourM b
  set N₀ := Pell.minPellFourN b
  have hM₀ : 1 ≤ M₀ := hmin.one_le_left
  have hN₀ : 1 ≤ N₀ := hmin.one_le_right
  have hM₀R : (1 : ℝ) ≤ M₀ := by exact_mod_cast hM₀
  have hN₀R : (1 : ℝ) ≤ N₀ := by exact_mod_cast hN₀
  rw [quadFieldUnit_def, Pell.quadraticFundamentalUnit_def]
  rcases le_or_gt 5 b with hb5 | hb_lt5
  · have hs2 : (2 : ℝ) < Real.sqrt b := by
      rw [Real.lt_sqrt (by norm_num)]
      have : (5 : ℝ) ≤ b := by exact_mod_cast hb5
      linarith
    nlinarith
  · have hM₀_ge2 : 2 ≤ M₀ := by
      by_contra! hM1
      have hM_eq : M₀ = 1 := by omega
      rcases hmin with ⟨_, _, h⟩ | ⟨_, _, h⟩
      · rw [hM_eq] at h; omega
      · rw [hM_eq] at h
        interval_cases b
        · have : 2 * N₀ ^ 2 = 5 := by omega
          omega
        · have : 3 * N₀ ^ 2 = 5 := by omega
          omega
        · exact hsq ⟨2, by norm_num⟩
    have hM2R : (2 : ℝ) ≤ M₀ := by exact_mod_cast hM₀_ge2
    have hs1 : (1 : ℝ) < Real.sqrt b := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by exact_mod_cast hb)
    nlinarith

/-- For nonsquare `b ≥ 2`, `1 < quadFieldUnit b`. -/
lemma one_lt_quadFieldUnit {b : ℕ} (hb : 2 ≤ b) (hsq : ¬ IsSquare (b : ℤ)) :
    1 < quadFieldUnit b :=
  (by norm_num : (1 : ℝ) < 3 / 2).trans (three_halves_lt_quadFieldUnit hb hsq)

/-- Positivity of `quadFieldUnit b` for nonsquare `b ≥ 2`. -/
lemma quadFieldUnit_pos {b : ℕ} (hb : 2 ≤ b) (hsq : ¬ IsSquare (b : ℤ)) :
    0 < quadFieldUnit b :=
  zero_lt_one.trans (one_lt_quadFieldUnit hb hsq)

private lemma even_of_sq_sub_sq_even {x y : ℤ} (h : Even (x ^ 2 - y ^ 2)) : Even (x - y) := by
  rcases h with ⟨k, hk⟩
  have hprod : (x - y) * (x + y) = 2 * k := by
    linarith [show (x - y) * (x + y) = x ^ 2 - y ^ 2 by ring]
  have hmod : ((x - y) * (x + y)) % 2 = 0 := by omega
  rw [Int.mul_emod] at hmod
  have hdiff : (x + y) % 2 = (x - y) % 2 := by omega
  rw [hdiff] at hmod
  have h0 : 0 ≤ (x - y) % 2 := Int.emod_nonneg _ (by decide)
  have h2 : (x - y) % 2 < 2 := Int.emod_lt_of_pos _ (by decide)
  have hd : (x - y) % 2 = 0 := by
    interval_cases hrem : (x - y) % 2 <;> simp_all
  exact Int.even_iff.mpr hd

private lemma pell_four_strictMono_of_lt {b M₀ N₀ M N : ℕ} (hb : 2 ≤ b)
    (hM₀ : 1 ≤ M₀) (hN : 1 ≤ N)
    (h0 : (M₀ : ℤ) ^ 2 - (b : ℤ) * (N₀ : ℤ) ^ 2 = 4 ∨
      (M₀ : ℤ) ^ 2 - (b : ℤ) * (N₀ : ℤ) ^ 2 = -4)
    (h1 : (M : ℤ) ^ 2 - (b : ℤ) * (N : ℤ) ^ 2 = 4 ∨
      (M : ℤ) ^ 2 - (b : ℤ) * (N : ℤ) ^ 2 = -4)
    (hM : M₀ < M) :
    (M₀ : ℝ) + (N₀ : ℝ) * Real.sqrt b < (M : ℝ) + (N : ℝ) * Real.sqrt b := by
  have hs_pos : 0 < Real.sqrt b := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < b))
  by_contra! hle
  have hN_lt : N + 1 ≤ N₀ := by
    by_contra! hN_ge
    have hM_R : (M₀ : ℝ) < (M : ℝ) := by exact_mod_cast hM
    have hN_R : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : N₀ ≤ N)
    nlinarith
  have hM_ge : (M₀ : ℤ) + 1 ≤ (M : ℤ) := by exact_mod_cast Nat.succ_le_of_lt hM
  have hN_geZ : (N : ℤ) + 1 ≤ (N₀ : ℤ) := by exact_mod_cast hN_lt
  have hbZ : (2 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb
  have hM0_ge1 : (1 : ℤ) ≤ (M₀ : ℤ) := by exact_mod_cast hM₀
  have hN_ge1 : (1 : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN
  have hM_sq_diff : (3 : ℤ) ≤ (M : ℤ) ^ 2 - (M₀ : ℤ) ^ 2 := by
    have : (1 : ℤ) ≤ (M : ℤ) - (M₀ : ℤ) := by omega
    have : (3 : ℤ) ≤ (M : ℤ) + (M₀ : ℤ) := by omega
    nlinarith
  have hN_sq_diff : (3 : ℤ) ≤ (N₀ : ℤ) ^ 2 - (N : ℤ) ^ 2 := by
    have : (1 : ℤ) ≤ (N₀ : ℤ) - (N : ℤ) := by omega
    have : (3 : ℤ) ≤ (N₀ : ℤ) + (N : ℤ) := by omega
    nlinarith
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> nlinarith

private lemma pell_four_step_int {b M₀ N₀ M N : ℕ}
    (h0 : (M₀ : ℤ) ^ 2 - (b : ℤ) * (N₀ : ℤ) ^ 2 = 4 ∨
      (M₀ : ℤ) ^ 2 - (b : ℤ) * (N₀ : ℤ) ^ 2 = -4)
    (h1 : (M : ℤ) ^ 2 - (b : ℤ) * (N : ℤ) ^ 2 = 4 ∨
      (M : ℤ) ^ 2 - (b : ℤ) * (N : ℤ) ^ 2 = -4) :
    ∃ MZ NZ : ℤ,
      (MZ ^ 2 - (b : ℤ) * NZ ^ 2 = 4 ∨ MZ ^ 2 - (b : ℤ) * NZ ^ 2 = -4) ∧
      (((MZ : ℝ) + (NZ : ℝ) * Real.sqrt b) / 2) *
        (((M₀ : ℝ) + (N₀ : ℝ) * Real.sqrt b) / 2) =
        ((M : ℝ) + (N : ℝ) * Real.sqrt b) / 2 := by
  let s₀ : ℤ := if (M₀ : ℤ) ^ 2 - (b : ℤ) * (N₀ : ℤ) ^ 2 = 4 then 1 else -1
  let s : ℤ := if (M : ℤ) ^ 2 - (b : ℤ) * (N : ℤ) ^ 2 = 4 then 1 else -1
  have hs₀_eq : (M₀ : ℤ) ^ 2 - (b : ℤ) * (N₀ : ℤ) ^ 2 = 4 * s₀ := by
    dsimp [s₀]; split_ifs with h <;> simp_all
  have hs_eq : (M : ℤ) ^ 2 - (b : ℤ) * (N : ℤ) ^ 2 = 4 * s := by
    dsimp [s]; split_ifs with h <;> simp_all
  have hs₀_sq : s₀ ^ 2 = 1 := by dsimp [s₀]; split_ifs <;> norm_num
  have hs_sq : s ^ 2 = 1 := by dsimp [s]; split_ifs <;> norm_num
  have hss : s * s₀ = 1 ∨ s * s₀ = -1 := by dsimp [s, s₀]; split_ifs <;> decide
  have hevA : Even ((M : ℤ) * (M₀ : ℤ) - (b : ℤ) * (N : ℤ) * (N₀ : ℤ)) := by
    refine even_of_sq_sub_sq_even ⟨2 * (s * (M₀ : ℤ) ^ 2 + s₀ * (b : ℤ) * (N : ℤ) ^ 2), ?_⟩
    linear_combination (M₀ : ℤ) ^ 2 * hs_eq + (b : ℤ) * (N : ℤ) ^ 2 * hs₀_eq
  have hevB : Even ((N : ℤ) * (M₀ : ℤ) - (M : ℤ) * (N₀ : ℤ)) := by
    refine even_of_sq_sub_sq_even ⟨2 * (s₀ * (N : ℤ) ^ 2 - s * (N₀ : ℤ) ^ 2), ?_⟩
    linear_combination (N : ℤ) ^ 2 * hs₀_eq - (N₀ : ℤ) ^ 2 * hs_eq
  obtain ⟨a₀, ha₀⟩ := hevA
  obtain ⟨b₀, hb₀⟩ := hevB
  let MZ : ℤ := s₀ * a₀
  let NZ : ℤ := s₀ * b₀
  have h2MZ : 2 * MZ = s₀ * ((M : ℤ) * (M₀ : ℤ) - (b : ℤ) * (N : ℤ) * (N₀ : ℤ)) := by
    dsimp [MZ]; rw [ha₀]; ring
  have h2NZ : 2 * NZ = s₀ * ((N : ℤ) * (M₀ : ℤ) - (M : ℤ) * (N₀ : ℤ)) := by
    dsimp [NZ]; rw [hb₀]; ring
  have hnorm : MZ ^ 2 - (b : ℤ) * NZ ^ 2 = 4 * (s * s₀) := by
    have h4 : 4 * (MZ ^ 2 - (b : ℤ) * NZ ^ 2) = 4 * (4 * (s * s₀)) := by
      have hid : (2 * MZ) ^ 2 - (b : ℤ) * (2 * NZ) ^ 2 =
          s₀ ^ 2 * (((M : ℤ) ^ 2 - (b : ℤ) * (N : ℤ) ^ 2) *
            ((M₀ : ℤ) ^ 2 - (b : ℤ) * (N₀ : ℤ) ^ 2)) := by
        rw [h2MZ, h2NZ]; ring
      rw [hs₀_sq, hs_eq, hs₀_eq] at hid
      linarith only [hid]
    linarith only [h4]
  have hb_nn : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hprod_R :
      (((MZ : ℝ) + (NZ : ℝ) * Real.sqrt b) / 2) *
        (((M₀ : ℝ) + (N₀ : ℝ) * Real.sqrt b) / 2) =
        ((M : ℝ) + (N : ℝ) * Real.sqrt b) / 2 := by
    have h2M_R : 2 * (MZ : ℝ) = (s₀ : ℝ) * ((M : ℝ) * (M₀ : ℝ) - (b : ℝ) * (N : ℝ) * (N₀ : ℝ)) := by
      exact_mod_cast h2MZ
    have h2N_R : 2 * (NZ : ℝ) = (s₀ : ℝ) * ((N : ℝ) * (M₀ : ℝ) - (M : ℝ) * (N₀ : ℝ)) := by
      exact_mod_cast h2NZ
    have hs₀_R : (s₀ : ℝ) ^ 2 = 1 := by exact_mod_cast hs₀_sq
    have hs₀_eqR : (M₀ : ℝ) ^ 2 - (b : ℝ) * (N₀ : ℝ) ^ 2 = 4 * (s₀ : ℝ) := by exact_mod_cast hs₀_eq
    have hsqb : Real.sqrt b ^ 2 = (b : ℝ) := Real.sq_sqrt hb_nn
    calc (((MZ : ℝ) + (NZ : ℝ) * Real.sqrt b) / 2) *
            (((M₀ : ℝ) + (N₀ : ℝ) * Real.sqrt b) / 2)
        = ((2 * (MZ : ℝ)) * (M₀ : ℝ) + (2 * (NZ : ℝ)) * (N₀ : ℝ) * Real.sqrt b ^ 2 +
            ((2 * (MZ : ℝ)) * (N₀ : ℝ) + (2 * (NZ : ℝ)) * (M₀ : ℝ)) * Real.sqrt b) / 8 := by
          ring
      _ = ((s₀ : ℝ) * ((M₀ : ℝ) ^ 2 - (b : ℝ) * (N₀ : ℝ) ^ 2) *
            ((M : ℝ) + (N : ℝ) * Real.sqrt b)) / 8 := by
          rw [h2M_R, h2N_R, hsqb]; ring
      _ = ((M : ℝ) + (N : ℝ) * Real.sqrt b) / 2 := by
          rw [hs₀_eqR]
          linear_combination (((M : ℝ) + (N : ℝ) * Real.sqrt b) / 2) * hs₀_R
  refine ⟨MZ, NZ, ?_, hprod_R⟩
  rcases hss with h | h <;> rw [h] at hnorm <;> [left; right] <;> linarith only [hnorm]

private lemma pell_four_step_pos {b M₀ N₀ M N : ℕ} (hb : 2 ≤ b)
    (hM₀ : 1 ≤ M₀) (hN₀ : 1 ≤ N₀) (hN : 1 ≤ N)
    (h0 : (M₀ : ℤ) ^ 2 - (b : ℤ) * (N₀ : ℤ) ^ 2 = 4 ∨
      (M₀ : ℤ) ^ 2 - (b : ℤ) * (N₀ : ℤ) ^ 2 = -4)
    (h1 : (M : ℤ) ^ 2 - (b : ℤ) * (N : ℤ) ^ 2 = 4 ∨
      (M : ℤ) ^ 2 - (b : ℤ) * (N : ℤ) ^ 2 = -4)
    (hM_lt : M₀ < M) :
    ∃ M' N' : ℕ, 1 ≤ M' ∧ 1 ≤ N' ∧
      ((M' : ℤ) ^ 2 - (b : ℤ) * (N' : ℤ) ^ 2 = 4 ∨
        (M' : ℤ) ^ 2 - (b : ℤ) * (N' : ℤ) ^ 2 = -4) ∧
      (((M' : ℝ) + (N' : ℝ) * Real.sqrt b) / 2) *
        (((M₀ : ℝ) + (N₀ : ℝ) * Real.sqrt b) / 2) =
        ((M : ℝ) + (N : ℝ) * Real.sqrt b) / 2 := by
  obtain ⟨MZ, NZ, hnorm_or, hprod_R⟩ := pell_four_step_int h0 h1
  have hb_nn : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hs_pos : 0 < Real.sqrt b := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < b))
  have hgt_unit :
      ((M₀ : ℝ) + (N₀ : ℝ) * Real.sqrt b) / 2 < ((M : ℝ) + (N : ℝ) * Real.sqrt b) / 2 := by
    have h := pell_four_strictMono_of_lt hb hM₀ hN h0 h1 hM_lt
    linarith
  have hunit_gt1 : 1 < ((M₀ : ℝ) + (N₀ : ℝ) * Real.sqrt b) / 2 := by
    have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
    have h1 : (1 : ℝ) < Real.sqrt b := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    have hM0R : (1 : ℝ) ≤ M₀ := by exact_mod_cast hM₀
    have hN0R : (1 : ℝ) ≤ N₀ := by exact_mod_cast hN₀
    nlinarith
  have hquot_gt1 : 1 < ((MZ : ℝ) + (NZ : ℝ) * Real.sqrt b) / 2 := by
    by_contra! hle1
    have hpos_unit : 0 < ((M₀ : ℝ) + (N₀ : ℝ) * Real.sqrt b) / 2 := zero_lt_one.trans hunit_gt1
    have hmul := mul_le_mul_of_nonneg_right hle1 hpos_unit.le
    rw [one_mul, hprod_R] at hmul
    linarith
  have hconj : ((MZ : ℝ) + (NZ : ℝ) * Real.sqrt b) * ((MZ : ℝ) - (NZ : ℝ) * Real.sqrt b) ≤ 4 := by
    have hsqb : Real.sqrt b ^ 2 = (b : ℝ) := Real.sq_sqrt hb_nn
    rcases hnorm_or with hnorm | hnorm
    · have hnormR : (MZ : ℝ) ^ 2 - (b : ℝ) * (NZ : ℝ) ^ 2 = 4 := by exact_mod_cast hnorm
      linarith [show ((MZ : ℝ) + (NZ : ℝ) * Real.sqrt b) * ((MZ : ℝ) - (NZ : ℝ) * Real.sqrt b) =
        (MZ : ℝ) ^ 2 - (b : ℝ) * (NZ : ℝ) ^ 2 by linear_combination -(NZ : ℝ) ^ 2 * hsqb]
    · have hnormR : (MZ : ℝ) ^ 2 - (b : ℝ) * (NZ : ℝ) ^ 2 = -4 := by exact_mod_cast hnorm
      linarith [show ((MZ : ℝ) + (NZ : ℝ) * Real.sqrt b) * ((MZ : ℝ) - (NZ : ℝ) * Real.sqrt b) =
        (MZ : ℝ) ^ 2 - (b : ℝ) * (NZ : ℝ) ^ 2 by linear_combination -(NZ : ℝ) ^ 2 * hsqb]
  have hsb_gt : (1.4 : ℝ) < Real.sqrt b := by
    have : (1.96 : ℝ) < b := by linarith [show (2 : ℝ) ≤ b by exact_mod_cast hb]
    rw [Real.lt_sqrt (by norm_num)]; linarith
  have hMZ_pos : 1 ≤ MZ := by
    by_contra! hMZ_le0
    have hMZR : (MZ : ℝ) ≤ 0 := by exact_mod_cast (by omega : MZ ≤ 0)
    have hlt_sq : 2 - (MZ : ℝ) < (NZ : ℝ) * Real.sqrt b := by linarith
    have hsq_lt : (2 - (MZ : ℝ)) ^ 2 < ((NZ : ℝ) * Real.sqrt b) ^ 2 := by nlinarith
    have hsqb : Real.sqrt b ^ 2 = (b : ℝ) := Real.sq_sqrt hb_nn
    have hnormR : (MZ : ℝ) ^ 2 - (b : ℝ) * (NZ : ℝ) ^ 2 < -4 := by
      have : ((NZ : ℝ) * Real.sqrt b) ^ 2 = (b : ℝ) * (NZ : ℝ) ^ 2 := by
        linear_combination (NZ : ℝ) ^ 2 * hsqb
      nlinarith
    have hnormZ : MZ ^ 2 - (b : ℤ) * NZ ^ 2 < -4 := by exact_mod_cast hnormR
    rcases hnorm_or with h | h <;> linarith only [h, hnormZ]
  have hNZ_pos : 1 ≤ NZ := by
    by_contra! hNZ_le0
    rcases le_or_gt NZ (-1) with hNZ_neg | hNZ_zero
    · have hNZR : (NZ : ℝ) ≤ -1 := by exact_mod_cast hNZ_neg
      have hMZR : (1 : ℝ) ≤ MZ := by exact_mod_cast hMZ_pos
      have hdiff_gt : (2.4 : ℝ) < (MZ : ℝ) - (NZ : ℝ) * Real.sqrt b := by nlinarith
      have hsum_gt2 : (2 : ℝ) < (MZ : ℝ) + (NZ : ℝ) * Real.sqrt b := by linarith
      nlinarith
    · have hNZ0 : NZ = 0 := by omega
      have hMZ_gt2 : (3 : ℤ) ≤ MZ := by
        have h1 : (2 : ℝ) < (MZ : ℝ) := by
          have := hquot_gt1
          rw [hNZ0] at this
          push_cast at this
          linarith
        have h2 : (2 : ℤ) < MZ := by exact_mod_cast h1
        omega
      rw [hNZ0] at hnorm_or
      rcases hnorm_or with hnorm | hnorm <;> nlinarith [sq_nonneg MZ, hMZ_gt2]
  have hM'_eq : (MZ.toNat : ℤ) = MZ := Int.toNat_of_nonneg (by omega)
  have hN'_eq : (NZ.toNat : ℤ) = NZ := Int.toNat_of_nonneg (by omega)
  refine ⟨MZ.toNat, NZ.toNat, by omega, by omega, ?_, ?_⟩
  · rw [hM'_eq, hN'_eq]; exact hnorm_or
  · have hM'_R : ((MZ.toNat : ℕ) : ℝ) = (MZ : ℝ) := by exact_mod_cast hM'_eq
    have hN'_R : ((NZ.toNat : ℕ) : ℝ) = (NZ : ℝ) := by exact_mod_cast hN'_eq
    rw [hM'_R, hN'_R]
    exact hprod_R

private lemma pell_four_step {b M₀ N₀ M N : ℕ} (hb : 2 ≤ b)
    (hM₀ : 1 ≤ M₀) (hN₀ : 1 ≤ N₀) (hM : 1 ≤ M) (hN : 1 ≤ N)
    (h0 : (M₀ : ℤ) ^ 2 - (b : ℤ) * (N₀ : ℤ) ^ 2 = 4 ∨
      (M₀ : ℤ) ^ 2 - (b : ℤ) * (N₀ : ℤ) ^ 2 = -4)
    (h1 : (M : ℤ) ^ 2 - (b : ℤ) * (N : ℤ) ^ 2 = 4 ∨
      (M : ℤ) ^ 2 - (b : ℤ) * (N : ℤ) ^ 2 = -4)
    (hM_lt : M₀ < M) :
    ∃ M' N' : ℕ, 1 ≤ M' ∧ M' < M ∧ 1 ≤ N' ∧
      ((M' : ℤ) ^ 2 - (b : ℤ) * (N' : ℤ) ^ 2 = 4 ∨
        (M' : ℤ) ^ 2 - (b : ℤ) * (N' : ℤ) ^ 2 = -4) ∧
      (((M' : ℝ) + (N' : ℝ) * Real.sqrt b) / 2) *
        (((M₀ : ℝ) + (N₀ : ℝ) * Real.sqrt b) / 2) =
        ((M : ℝ) + (N : ℝ) * Real.sqrt b) / 2 := by
  obtain ⟨M', N', hM', hN', hfour', hprod⟩ :=
    pell_four_step_pos hb hM₀ hN₀ hN h0 h1 hM_lt
  refine ⟨M', N', hM', ?_, hN', hfour', hprod⟩
  by_contra! hM_le
  have hs_pos : 0 < Real.sqrt b := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < b))
  have hunit_gt1 : 1 < ((M₀ : ℝ) + (N₀ : ℝ) * Real.sqrt b) / 2 := by
    have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
    have h1 : (1 : ℝ) < Real.sqrt b := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    have hM0R : (1 : ℝ) ≤ M₀ := by exact_mod_cast hM₀
    have hN0R : (1 : ℝ) ≤ N₀ := by exact_mod_cast hN₀
    nlinarith only [h1, hM0R, hN0R]
  have hlt_R : ((M' : ℝ) + (N' : ℝ) * Real.sqrt b) < ((M : ℝ) + (N : ℝ) * Real.sqrt b) := by
    have hpos1 : 0 < ((M' : ℝ) + (N' : ℝ) * Real.sqrt b) / 2 := by
      have : (1 : ℝ) ≤ M' := by exact_mod_cast hM'
      have : (1 : ℝ) ≤ N' := by exact_mod_cast hN'
      nlinarith only [this, ‹(1 : ℝ) ≤ M'›, hs_pos]
    have hmul : ((M' : ℝ) + (N' : ℝ) * Real.sqrt b) / 2 <
        ((M : ℝ) + (N : ℝ) * Real.sqrt b) / 2 := by
      rw [← hprod]
      exact lt_mul_of_one_lt_right hpos1 hunit_gt1
    linarith only [hmul]
  have hN_gt_N' : N' + 1 ≤ N := by
    by_contra! hN_le
    have hM_R : (M : ℝ) ≤ (M' : ℝ) := by exact_mod_cast hM_le
    have hN_R : (N : ℝ) ≤ (N' : ℝ) := by exact_mod_cast (by omega : N ≤ N')
    have hN_nn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    nlinarith only [hM_R, hN_R, hs_pos, hN_nn, hlt_R]
  have hbZ : (2 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb
  have hM'_ge : (M : ℤ) ≤ (M' : ℤ) := by exact_mod_cast hM_le
  have hM_lo : (1 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM
  have hN'_lo : (1 : ℤ) ≤ (N' : ℤ) := by exact_mod_cast hN'
  have hN_diff : (1 : ℤ) ≤ (N : ℤ) - (N' : ℤ) := by omega
  have hN_sum : (3 : ℤ) ≤ (N : ℤ) + (N' : ℤ) := by omega
  have hsq_diff : (3 : ℤ) ≤ (N : ℤ) ^ 2 - (N' : ℤ) ^ 2 := by nlinarith only [hN_diff, hN_sum]
  have hb_mul : 2 * ((N : ℤ) ^ 2 - (N' : ℤ) ^ 2) ≤ (b : ℤ) * ((N : ℤ) ^ 2 - (N' : ℤ) ^ 2) :=
    mul_le_mul_of_nonneg_right hbZ (by linarith only [hsq_diff])
  have hM_sq : (M : ℤ) ^ 2 ≤ (M' : ℤ) ^ 2 := by nlinarith only [hM_lo, hM'_ge]
  have hsub_eq :
      (b : ℤ) * ((N : ℤ) ^ 2 - (N' : ℤ) ^ 2) =
        ((M' : ℤ) ^ 2 - (b : ℤ) * (N' : ℤ) ^ 2) - ((M : ℤ) ^ 2 - (b : ℤ) * (N : ℤ) ^ 2) +
          ((M : ℤ) ^ 2 - (M' : ℤ) ^ 2) := by ring
  rcases hfour' with h4' | h4' <;> rcases h1 with h1 | h1
  · linarith only [h4', h1, hb_mul, hsq_diff, hsub_eq, hM_sq]
  · have hb_le2 : (b : ℤ) ≤ 2 := by
      nlinarith only [h4', h1, hbZ, hsq_diff, hsub_eq, hM_sq]
    have hb_eq2 : (b : ℤ) = 2 := by omega
    rw [hb_eq2] at hsub_eq h4' h1
    have h4_eq : ((N : ℤ) - (N' : ℤ)) * ((N : ℤ) + (N' : ℤ)) = 4 := by
      have hM_eq : (M : ℤ) = (M' : ℤ) := by
        by_contra! hne
        have hM_lt' : (M : ℤ) + 1 ≤ (M' : ℤ) := by omega
        have hM_diff3 : (3 : ℤ) ≤ (M' : ℤ) ^ 2 - (M : ℤ) ^ 2 := by nlinarith only [hM_lo, hM_lt']
        linarith only [h4', h1, hsub_eq, hsq_diff, hM_diff3]
      have : (N : ℤ) ^ 2 - (N' : ℤ) ^ 2 = 4 := by
        have hsq0 : (M : ℤ) ^ 2 - (M' : ℤ) ^ 2 = 0 := by rw [hM_eq]; ring
        linarith only [h4', h1, hsub_eq, hsq0]
      linarith [show ((N : ℤ) - (N' : ℤ)) * ((N : ℤ) + (N' : ℤ)) =
        (N : ℤ) ^ 2 - (N' : ℤ) ^ 2 by ring]
    have hdiff_le1 : (N : ℤ) - (N' : ℤ) ≤ 1 := by nlinarith only [h4_eq, hN_diff, hN_sum]
    have hdiff_eq1 : (N : ℤ) - (N' : ℤ) = 1 := by omega
    have hsum_eq4 : (N : ℤ) + (N' : ℤ) = 4 := by nlinarith only [h4_eq, hdiff_eq1]
    omega
  · linarith only [h4', h1, hb_mul, hsq_diff, hsub_eq, hM_sq]
  · linarith only [h4', h1, hb_mul, hsq_diff, hsub_eq, hM_sq]

/-- Every positive integer solution `(M, N)` to `M^2 - b N^2 = ±4` for nonsquare `b ≥ 2` is a
positive integer power of `quadFieldUnit b`. -/
theorem exists_quadFieldUnit_power_of_pell_four {b M N : ℕ} (hb : 2 ≤ b)
    (hsq : ¬ IsSquare (b : ℤ)) (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hfour : (M : ℤ) ^ 2 - (b : ℤ) * (N : ℤ) ^ 2 = 4 ∨
      (M : ℤ) ^ 2 - (b : ℤ) * (N : ℤ) ^ 2 = -4) :
    ∃ n : ℕ, 1 ≤ n ∧ ((M : ℝ) + (N : ℝ) * Real.sqrt b) / 2 = (quadFieldUnit b) ^ n := by
  induction M using Nat.strong_induction_on generalizing N with
  | ind M ih =>
    have hsqN : ¬ IsSquare b := not_isSquare_nat_of_int hsq
    have hmin := Pell.isPellFourSol_minPellFour_of_not_isSquare hsqN
    set M₀ := Pell.minPellFourM b
    set N₀ := Pell.minPellFourN b
    have hM₀_ge1 : 1 ≤ M₀ := hmin.one_le_left
    have hN₀_ge1 : 1 ≤ N₀ := hmin.one_le_right
    have h0 : (M₀ : ℤ) ^ 2 - (b : ℤ) * (N₀ : ℤ) ^ 2 = 4 ∨
        (M₀ : ℤ) ^ 2 - (b : ℤ) * (N₀ : ℤ) ^ 2 = -4 := by
      rcases hmin with ⟨_, _, h⟩ | ⟨_, _, h⟩
      · left
        have h' : ((M₀ ^ 2 : ℕ) : ℤ) = ((b * N₀ ^ 2 + 4 : ℕ) : ℤ) := by exact_mod_cast h
        push_cast at h'; linarith
      · right
        have h' : ((M₀ ^ 2 + 4 : ℕ) : ℤ) = ((b * N₀ ^ 2 : ℕ) : ℤ) := by exact_mod_cast h
        push_cast at h'; linarith
    have hM₀_le : M₀ ≤ M := by
      have hsol : Pell.IsPellFourSol b M N := by
        rcases hfour with h | h
        · exact Or.inl ⟨hM, hN, by exact_mod_cast (by omega : (M : ℤ) ^ 2 = (b : ℤ) * N ^ 2 + 4)⟩
        · exact Or.inr ⟨hM, hN, by exact_mod_cast (by omega : (M : ℤ) ^ 2 + 4 = (b : ℤ) * N ^ 2)⟩
      exact Nat.sInf_le ⟨N, hsol⟩
    rcases eq_or_lt_of_le hM₀_le with rfl | hM_lt
    · have hN_eq : N = N₀ := by
        by_contra hN_ne
        have hbZ : (2 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb
        rcases lt_or_gt_of_ne hN_ne with hlt | hgt
        · have hN_ge : (N : ℤ) + 1 ≤ (N₀ : ℤ) := by exact_mod_cast Nat.succ_le_of_lt hlt
          have hN_ge1 : (1 : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN
          have hN_diff : (1 : ℤ) ≤ (N₀ : ℤ) - (N : ℤ) := by omega
          have hN_sum : (3 : ℤ) ≤ (N₀ : ℤ) + (N : ℤ) := by omega
          have hsq_diff : (3 : ℤ) ≤ (N₀ : ℤ) ^ 2 - (N : ℤ) ^ 2 := by nlinarith
          have hsub_eq :
              (b : ℤ) * ((N₀ : ℤ) ^ 2 - (N : ℤ) ^ 2) =
                ((M₀ : ℤ) ^ 2 - (b : ℤ) * (N : ℤ) ^ 2) -
                  ((M₀ : ℤ) ^ 2 - (b : ℤ) * (N₀ : ℤ) ^ 2) := by ring
          rcases h0 with h0 | h0 <;> rcases hfour with h1 | h1
          · nlinarith
          · nlinarith
          · have hb_le2 : (b : ℤ) ≤ 2 := by nlinarith
            have hb_eq2 : (b : ℤ) = 2 := by omega
            have h4_eq : ((N₀ : ℤ) - (N : ℤ)) * ((N₀ : ℤ) + (N : ℤ)) = 4 := by
              nlinarith
            have hdiff_le1 : (N₀ : ℤ) - (N : ℤ) ≤ 1 := by nlinarith
            have hdiff_eq1 : (N₀ : ℤ) - (N : ℤ) = 1 := by omega
            have hsum_eq4 : (N₀ : ℤ) + (N : ℤ) = 4 := by nlinarith
            omega
          · nlinarith
        · have hN_ge : (N₀ : ℤ) + 1 ≤ (N : ℤ) := by exact_mod_cast Nat.succ_le_of_lt hgt
          have hN0_ge1 : (1 : ℤ) ≤ (N₀ : ℤ) := by exact_mod_cast hN₀_ge1
          have hN_diff : (1 : ℤ) ≤ (N : ℤ) - (N₀ : ℤ) := by omega
          have hN_sum : (3 : ℤ) ≤ (N : ℤ) + (N₀ : ℤ) := by omega
          have hsq_diff : (3 : ℤ) ≤ (N : ℤ) ^ 2 - (N₀ : ℤ) ^ 2 := by nlinarith
          have hsub_eq :
              (b : ℤ) * ((N : ℤ) ^ 2 - (N₀ : ℤ) ^ 2) =
                ((M₀ : ℤ) ^ 2 - (b : ℤ) * (N₀ : ℤ) ^ 2) -
                  ((M₀ : ℤ) ^ 2 - (b : ℤ) * (N : ℤ) ^ 2) := by ring
          rcases h0 with h0 | h0 <;> rcases hfour with h1 | h1
          · nlinarith
          · have hb_le2 : (b : ℤ) ≤ 2 := by nlinarith
            have hb_eq2 : (b : ℤ) = 2 := by omega
            have h4_eq : ((N : ℤ) - (N₀ : ℤ)) * ((N : ℤ) + (N₀ : ℤ)) = 4 := by
              nlinarith
            have hdiff_le1 : (N : ℤ) - (N₀ : ℤ) ≤ 1 := by nlinarith
            have hdiff_eq1 : (N : ℤ) - (N₀ : ℤ) = 1 := by omega
            have hsum_eq4 : (N : ℤ) + (N₀ : ℤ) = 4 := by nlinarith
            omega
          · nlinarith
          · nlinarith
      subst hN_eq
      refine ⟨1, le_rfl, ?_⟩
      rw [pow_one, quadFieldUnit_def, Pell.quadraticFundamentalUnit_def]
    · obtain ⟨M', N', hM', hM'_lt, hN', hfour', hprod⟩ :=
        pell_four_step hb hM₀_ge1 hN₀_ge1 hM hN h0 hfour hM_lt
      obtain ⟨k, hk, hpow⟩ := ih M' hM'_lt hM' hN' hfour'
      refine ⟨k + 1, by omega, ?_⟩
      rw [← hprod, hpow, pow_succ, quadFieldUnit_def, Pell.quadraticFundamentalUnit_def]

/-- **Section 4 parameterization via the quadratic field fundamental unit `ε`**:
every positive integer solution `(z, x)` to `z^2 - b x^2 = 1` (`b ≥ 2`) satisfies
`z + x √b = ε^n` and `x = (ε^n - ε^{-n}) / (2 √b)` for some `n ≥ 1`, where `ε = quadFieldUnit b`. -/
theorem exists_quadFieldUnit_power_of_pell_one {b z x : ℕ} (hb : 2 ≤ b)
    (hz : 1 ≤ z) (hx : 1 ≤ x) (hsol : (z : ℤ) ^ 2 - (b : ℤ) * (x : ℤ) ^ 2 = 1) :
    ∃ n : ℕ, 1 ≤ n ∧
      (z : ℝ) + (x : ℝ) * Real.sqrt b = (quadFieldUnit b) ^ n ∧
      (x : ℝ) = ((quadFieldUnit b) ^ n - (quadFieldUnit b) ^ (-(n : ℤ))) / (2 * Real.sqrt b) := by
  have hsq : ¬ IsSquare (b : ℤ) := not_isSquare_of_pell_one (by omega) hz hx hsol
  have hfour : ((2 * z : ℕ) : ℤ) ^ 2 - (b : ℤ) * ((2 * x : ℕ) : ℤ) ^ 2 = 4 := by
    push_cast; linarith
  obtain ⟨n, hn, hpow⟩ :=
    exists_quadFieldUnit_power_of_pell_four hb hsq (by omega) (by omega) (Or.inl hfour)
  have hadd : (z : ℝ) + (x : ℝ) * Real.sqrt b = (quadFieldUnit b) ^ n := by
    have h2 : (((2 * z : ℕ) : ℝ) + ((2 * x : ℕ) : ℝ) * Real.sqrt b) / 2 =
        (z : ℝ) + (x : ℝ) * Real.sqrt b := by push_cast; ring
    linarith
  have hb_nn : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hs_pos : 0 < Real.sqrt b := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < b))
  have hε_pos : 0 < quadFieldUnit b := quadFieldUnit_pos hb hsq
  have hmul_conj : ((z : ℝ) + (x : ℝ) * Real.sqrt b) * ((z : ℝ) - (x : ℝ) * Real.sqrt b) = 1 := by
    have hsolR : (z : ℝ) ^ 2 - (b : ℝ) * (x : ℝ) ^ 2 = 1 := by exact_mod_cast hsol
    have hsqb : Real.sqrt b ^ 2 = (b : ℝ) := Real.sq_sqrt hb_nn
    linear_combination hsolR - (x : ℝ) ^ 2 * hsqb
  have hsub : (z : ℝ) - (x : ℝ) * Real.sqrt b = (quadFieldUnit b) ^ (-(n : ℤ)) := by
    rw [hadd] at hmul_conj
    rw [zpow_neg, zpow_natCast]
    exact eq_inv_of_mul_eq_one_right hmul_conj
  refine ⟨n, hn, hadd, ?_⟩
  have hdiff : 2 * (x : ℝ) * Real.sqrt b =
      (quadFieldUnit b) ^ n - (quadFieldUnit b) ^ (-(n : ℤ)) := by linarith
  field_simp [hs_pos.ne']
  linarith

/-! ### Continued-Fraction Upper Bound `c_{n₁}` -/

/-- Constant `c₀ = c_m (c₁^2 b + c₁) / log ε` in `\label{eq:linearform_CF}`. -/
noncomputable def cfConstC0 (b : ℕ) (Cm : ℝ) : ℝ :=
  Cm * (cOne b (quadFieldUnit b) ^ 2 * (b : ℝ) + cOne b (quadFieldUnit b)) /
    Real.log (quadFieldUnit b)

lemma cfConstC0_def (b : ℕ) (Cm : ℝ) :
    cfConstC0 b Cm =
      Cm * (cOne b (quadFieldUnit b) ^ 2 * (b : ℝ) + cOne b (quadFieldUnit b)) /
        Real.log (quadFieldUnit b) := rfl

/-- Continued-fraction target `μ = log √b / log ε` in Section 4. -/
noncomputable def cfMu (b : ℕ) : ℝ :=
  Real.log (Real.sqrt b) / Real.log (quadFieldUnit b)

lemma cfMu_def (b : ℕ) :
    cfMu b = Real.log (Real.sqrt b) / Real.log (quadFieldUnit b) := rfl

private lemma quadFieldUnit_quad_eq {b : ℕ} (hsq : ¬ IsSquare (b : ℤ)) :
    ∃ (t s : ℤ), t = Pell.minPellFourM b ∧ (s = 1 ∨ s = -1) ∧
      (quadFieldUnit b) ^ 2 - (t : ℝ) * (quadFieldUnit b) + (s : ℝ) = 0 := by
  have hsqN : ¬ IsSquare b := not_isSquare_nat_of_int hsq
  have hmin := Pell.isPellFourSol_minPellFour_of_not_isSquare hsqN
  set M₀ := Pell.minPellFourM b
  set N₀ := Pell.minPellFourN b
  have hb_nn : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hsqb : Real.sqrt b ^ 2 = (b : ℝ) := Real.sq_sqrt hb_nn
  rcases hmin with ⟨_, _, h⟩ | ⟨_, _, h⟩
  · refine ⟨M₀, 1, rfl, Or.inl rfl, ?_⟩
    have hR : (M₀ : ℝ) ^ 2 = (b : ℝ) * (N₀ : ℝ) ^ 2 + 4 := by exact_mod_cast h
    rw [quadFieldUnit_def, Pell.quadraticFundamentalUnit_def]
    push_cast
    linear_combination ((N₀ : ℝ) ^ 2 * hsqb - hR) / 4
  · refine ⟨M₀, -1, rfl, Or.inr rfl, ?_⟩
    have hR : (M₀ : ℝ) ^ 2 + 4 = (b : ℝ) * (N₀ : ℝ) ^ 2 := by exact_mod_cast h
    rw [quadFieldUnit_def, Pell.quadraticFundamentalUnit_def]
    push_cast
    linear_combination ((N₀ : ℝ) ^ 2 * hsqb - hR) / 4

/-- `quadFieldUnit b` is integral over `ℤ` for nonsquare `b ≥ 2`. -/
lemma isIntegral_int_quadFieldUnit {b : ℕ} (_hb : 2 ≤ b) (hsq : ¬ IsSquare (b : ℤ)) :
    IsIntegral ℤ (quadFieldUnit b) := by
  obtain ⟨t, s, _, _, hpoly⟩ := quadFieldUnit_quad_eq hsq
  exact Pell.isIntegral_int_of_quadratic_unit hpoly

/-- Algebraic unit, quadratic degree `2`, irrationality, and canonical Weil height
`Real.log (quadFieldUnit b) / 2` for `quadFieldUnit b` when `b ≥ 2` is nonsquare. -/
lemma quadFieldUnit_quadratic_props {b : ℕ} (hb : 2 ≤ b) (hsq : ¬ IsSquare (b : ℤ)) :
    Irrational (quadFieldUnit b) ∧
      Module.finrank ℚ ℚ⟮quadFieldUnit b⟯ = 2 ∧
      IsUnit (⟨quadFieldUnit b, isIntegral_int_quadFieldUnit hb hsq⟩ : integralClosure ℤ ℝ) ∧
      NumberField.absLogHeight₁ (quadFieldUnit b) = Real.log (quadFieldUnit b) / 2 := by
  have hsqN : ¬ IsSquare b := not_isSquare_nat_of_int hsq
  have hN₀_ge1 : 1 ≤ Pell.minPellFourN b := Pell.one_le_minPellFourN_of_not_isSquare hsqN
  have hirr_b : Irrational (Real.sqrt b) := by
    have h := (irrational_sqrt_intCast_iff_of_nonneg (by positivity : (0 : ℤ) ≤ b)).mpr hsq
    simpa using h
  have hirr : Irrational (quadFieldUnit b) := by
    have hq_ne : ((Pell.minPellFourN b : ℚ) / 2) ≠ 0 := by
      have : (Pell.minPellFourN b : ℚ) ≠ 0 := by exact_mod_cast (by omega : Pell.minPellFourN b ≠ 0)
      exact div_ne_zero this two_ne_zero
    have hrew : quadFieldUnit b =
        (((Pell.minPellFourM b : ℚ) / 2 : ℚ) : ℝ) +
          (((Pell.minPellFourN b : ℚ) / 2 : ℚ) : ℝ) * Real.sqrt b := by
      rw [quadFieldUnit_def, Pell.quadraticFundamentalUnit_def]
      push_cast
      ring
    rw [hrew]
    exact (hirr_b.ratCast_mul hq_ne).ratCast_add _
  obtain ⟨t, s, _, hs, hpoly⟩ := quadFieldUnit_quad_eq hsq
  have hgt1 : 1 < quadFieldUnit b := one_lt_quadFieldUnit hb hsq
  have hunit := Pell.isUnit_integralClosure_of_quadratic_unit hs hpoly
  have hsub : (⟨quadFieldUnit b, isIntegral_int_quadFieldUnit hb hsq⟩ : integralClosure ℤ ℝ) =
      ⟨quadFieldUnit b, Pell.isIntegral_int_of_quadratic_unit hpoly⟩ := rfl
  exact ⟨hirr, Pell.finrank_adjoin_of_quadratic_unit hpoly hirr, hsub ▸ hunit,
    Pell.absLogHeight₁_of_quadratic_unit hgt1 hs hpoly hirr⟩

/-- `Real.sqrt b` lies in `ℚ⟮quadFieldUnit b⟯` for any nonsquare `b ≥ 2`. -/
lemma sqrt_mem_adjoin_quadFieldUnit {b : ℕ} (_hb : 2 ≤ b) (hsq : ¬ IsSquare (b : ℤ)) :
    Real.sqrt b ∈ ℚ⟮quadFieldUnit b⟯ := by
  have hsqN : ¬ IsSquare b := not_isSquare_nat_of_int hsq
  have hN₀ : 1 ≤ Pell.minPellFourN b := Pell.one_le_minPellFourN_of_not_isSquare hsqN
  have hN_ne : (Pell.minPellFourN b : ℝ) ≠ 0 := by
    exact_mod_cast (by omega : Pell.minPellFourN b ≠ 0)
  have heq : Real.sqrt b =
      (2 * quadFieldUnit b - (Pell.minPellFourM b : ℝ)) / (Pell.minPellFourN b : ℝ) := by
    rw [quadFieldUnit_def, Pell.quadraticFundamentalUnit_def]
    field_simp [hN_ne]
    ring
  rw [heq]
  exact div_mem
    (sub_mem (mul_mem (ofNat_mem _ 2) (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)))
      (IntermediateField.natCast_mem _ _))
    (IntermediateField.natCast_mem _ _)

private lemma not_isIntegral_int_sqrt_neg_even {b k : ℕ} (hb : 2 ≤ b) (hk : 1 ≤ k) :
    ¬ IsIntegral ℤ ((Real.sqrt b) ^ (-((2 * k : ℕ) : ℤ))) := by
  intro hint
  have hb_nn : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hpow : (Real.sqrt b) ^ (-((2 * k : ℕ) : ℤ)) = ((b : ℚ) ^ (-(k : ℤ)) : ℚ) := by
    rw [zpow_neg, zpow_natCast, pow_mul, Real.sq_sqrt hb_nn]
    push_cast
    rw [zpow_neg, zpow_natCast]
  rw [hpow,
    show (((b : ℚ) ^ (-(k : ℤ)) : ℚ) : ℝ) = algebraMap ℚ ℝ ((b : ℚ) ^ (-(k : ℤ))) by simp]
    at hint
  have hq : IsIntegral ℤ ((b : ℚ) ^ (-(k : ℤ))) :=
    (isIntegral_algHom_iff (Rat.castHom ℝ).toIntAlgHom Rat.cast_injective).mp hint
  obtain ⟨z, hz⟩ := (isIntegrallyClosed_iff ℚ).mp inferInstance hq
  have hm' : (z : ℚ) = ((b : ℚ) ^ k)⁻¹ := by simpa [zpow_neg, zpow_natCast] using hz
  have hmulQ : (z : ℚ) * (b : ℚ) ^ k = 1 := by
    rw [hm', inv_mul_cancel₀ (pow_ne_zero k (by exact_mod_cast (by omega : b ≠ 0)))]
  have hmulZ : z * (b : ℤ) ^ k = 1 := by exact_mod_cast hmulQ
  have hble : (2 : ℤ) ≤ (b : ℤ) ^ k := by
    have hb2 : (2 : ℤ) ≤ b := by exact_mod_cast hb
    exact hb2.trans (le_self_pow₀ (by omega) (by omega))
  rcases le_or_gt z 0 with hz0 | hz_pos
  · have : z * (b : ℤ) ^ k ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hz0 (by positivity)
    omega
  · have : (2 : ℤ) ≤ z * (b : ℤ) ^ k := by nlinarith
    omega

/-- Multiplicative independence of `quadFieldUnit b` and `Real.sqrt b` for nonsquare `b ≥ 2`. -/
theorem isMulIndepPair_quadFieldUnit_sqrt {b : ℕ} (hb : 2 ≤ b) (hsq : ¬ IsSquare (b : ℤ)) :
    PaperLib.Real.IsMulIndepPair (quadFieldUnit b) (Real.sqrt b) := by
  have hε1 : 1 < quadFieldUnit b := one_lt_quadFieldUnit hb hsq
  have hε_pos : 0 < quadFieldUnit b := zero_lt_one.trans hε1
  have hs_pos : 0 < Real.sqrt b := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < b))
  obtain ⟨t, s, _, hs_or, hpoly⟩ := quadFieldUnit_quad_eq hsq
  have hint_pos : IsIntegral ℤ (quadFieldUnit b) := Pell.isIntegral_int_of_quadratic_unit hpoly
  have hint_inv : IsIntegral ℤ (quadFieldUnit b)⁻¹ :=
    Pell.isIntegral_int_inv_of_quadratic_unit hs_or hpoly
  have hzpow_int : ∀ k : ℤ, IsIntegral ℤ ((quadFieldUnit b) ^ k) := by
    intro k
    rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
    · rw [zpow_natCast]; exact hint_pos.pow m
    · rw [zpow_neg, zpow_natCast, ← inv_pow]; exact hint_inv.pow m
  rw [PaperLib.Real.isMulIndepPair_iff]
  refine ⟨hε_pos.ne', hs_pos.ne', fun k₁ k₂ hmul ↦ ?_⟩
  have hk₂ : k₂ = 0 := by
    by_contra hk₂_ne
    have hpow_eq : (Real.sqrt b) ^ (-k₂) = (quadFieldUnit b) ^ k₁ := by
      rw [zpow_neg]
      have hmul' : (Real.sqrt b) ^ k₂ * (quadFieldUnit b) ^ k₁ = 1 := by linarith
      exact (eq_inv_of_mul_eq_one_right hmul').symm
    have h2pow : (Real.sqrt b) ^ (-2 * k₂) = (quadFieldUnit b) ^ (2 * k₁) := by
      rw [show (-2 * k₂ : ℤ) = (-k₂) * 2 by ring, show (2 * k₁ : ℤ) = k₁ * 2 by ring,
        zpow_mul, zpow_mul, hpow_eq]
    rcases lt_or_gt_of_ne hk₂_ne with hk₂_neg | hk₂_pos
    · have hk_pos : 1 ≤ (-k₂).toNat := by omega
      have hsub : -((2 * (-k₂).toNat : ℕ) : ℤ) = -(-2 * k₂) := by
        push_cast; rw [Int.toNat_of_nonneg (by omega)]; ring
      have hint : IsIntegral ℤ ((Real.sqrt b) ^ (-((2 * (-k₂).toNat : ℕ) : ℤ))) := by
        rw [hsub, zpow_neg, h2pow, ← zpow_neg]
        exact hzpow_int (-(2 * k₁))
      exact not_isIntegral_int_sqrt_neg_even hb hk_pos hint
    · have hk_pos : 1 ≤ k₂.toNat := by omega
      have hsub : -((2 * k₂.toNat : ℕ) : ℤ) = -2 * k₂ := by
        push_cast; rw [Int.toNat_of_nonneg (by omega)]; ring
      have hint : IsIntegral ℤ ((Real.sqrt b) ^ (-((2 * k₂.toNat : ℕ) : ℤ))) := by
        rw [hsub, h2pow]
        exact hzpow_int (2 * k₁)
      exact not_isIntegral_int_sqrt_neg_even hb hk_pos hint
  subst hk₂
  rw [zpow_zero, mul_one] at hmul
  refine ⟨?_, rfl⟩
  by_contra hk₁_ne
  have hlog := congrArg Real.log hmul
  rw [Real.log_zpow, Real.log_one] at hlog
  exact hk₁_ne (Int.cast_eq_zero.mp ((mul_eq_zero.mp hlog).resolve_right (Real.log_pos hε1).ne'))

/-- **Irrationality of `cfMu b = log √b / log ε`** for nonsquare `b ≥ 2`. -/
theorem irrational_cfMu {b : ℕ} (hb : 2 ≤ b) (hsq : ¬ IsSquare (b : ℤ)) :
    Irrational (cfMu b) := by
  rw [irrational_iff_ne_rational]
  intro p q hq0 heq
  have hε1 : 1 < quadFieldUnit b := one_lt_quadFieldUnit hb hsq
  have hε_pos : 0 < quadFieldUnit b := zero_lt_one.trans hε1
  have hlogε_pos : 0 < Real.log (quadFieldUnit b) := Real.log_pos hε1
  have hs_pos : 0 < Real.sqrt b := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < b))
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq0
  have hlin :
      ((-p : ℤ) : ℝ) * Real.log (quadFieldUnit b) + (q : ℝ) * Real.log (Real.sqrt b) = 0 := by
    rw [cfMu, div_eq_div_iff hlogε_pos.ne' hqR] at heq
    push_cast
    linarith
  have hexp := congrArg Real.exp hlin
  rw [Real.exp_add, Real.exp_zero,
    mul_comm ((-p : ℤ) : ℝ), Real.exp_mul, Real.exp_log hε_pos, Real.rpow_intCast,
    mul_comm (q : ℝ), Real.exp_mul, Real.exp_log hs_pos, Real.rpow_intCast] at hexp
  have hind := (PaperLib.Real.isMulIndepPair_iff.mp (isMulIndepPair_quadFieldUnit_sqrt hb hsq)).2.2
    (-p) q hexp
  exact hq0 hind.2

/-- Continued-fraction bound `c_{n₁}` on the smaller exponent `n₁` (Algorithm line 536). -/
noncomputable def cfBoundN1 (b : ℕ) (Cm : ℝ) (k : ℕ) : ℕ :=
  Nat.floor
    ((Real.log (((cfMu b).convergent k).den : ℝ) + Real.log (cfConstC0 b Cm) +
      Real.log (2 + ((Finset.Ico 0 k).sup fun j ↦ (cfMu b).partialQuotient j : ℕ) : ℝ)) /
      (2 * Real.log (quadFieldUnit b)))

/-- **Continued-fraction bound for `n₁`** (`\label{eq:linearform_CF}` -> `n₁ ≤ cfBoundN1 b Cm k`):
when `q_k > m₂ - m₁ ≥ 1` (`k ≥ 1`), combining `\label{eq:linearform_CF}` with
`irrational_cfMu` and `one_div_add_two_mul_lt_abs_sub_mul_of_lt` bounds `n₁ ≤ cfBoundN1 b Cm k`. -/
theorem smaller_exp_le_cfBoundN1 {b k m₁ n₁ m₂ n₂ : ℕ} {Cm : ℝ}
    (hb : 2 ≤ b) (hsq : ¬ IsSquare (b : ℤ))
    (hk : 1 ≤ k) (hCm : 0 < Cm) (hm_lt : m₁ < m₂)
    (hq_lt : m₂ - m₁ < ((cfMu b).convergent k).den)
    (hcf : |((m₂ : ℤ) * (n₁ : ℤ) - (m₁ : ℤ) * (n₂ : ℤ) : ℝ) -
        ((m₂ - m₁ : ℕ) : ℝ) * cfMu b| <
      cfConstC0 b Cm * (quadFieldUnit b) ^ (-2 * (n₁ : ℤ))) :
    n₁ ≤ cfBoundN1 b Cm k := by
  have hμ_irr : Irrational (cfMu b) := irrational_cfMu hb hsq
  have hε1 : 1 < quadFieldUnit b := one_lt_quadFieldUnit hb hsq
  have hε_pos : 0 < quadFieldUnit b := zero_lt_one.trans hε1
  have hlogε_pos : 0 < Real.log (quadFieldUnit b) := Real.log_pos hε1
  have hc1_pos : 0 < cOne b (quadFieldUnit b) := zero_lt_one.trans (one_lt_cOne (by omega) hε_pos)
  have hb_pos : (0 : ℝ) < (b : ℕ) := Nat.cast_pos.mpr (by omega)
  have hc0_pos : 0 < cfConstC0 b Cm := by
    have hnum :
        0 < Cm * (cOne b (quadFieldUnit b) ^ 2 * ((b : ℕ) : ℝ) + cOne b (quadFieldUnit b)) := by
      positivity
    dsimp [cfConstC0]
    exact div_pos hnum hlogε_pos
  set A : ℕ := (Finset.Ico 0 k).sup fun j ↦ (cfMu b).partialQuotient j
  set qk : ℕ := ((cfMu b).convergent k).den
  have hqk_pos : (0 : ℝ) < qk := by exact_mod_cast ((cfMu b).convergent k).pos
  have hA_nn : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have h2A_pos : (0 : ℝ) < (2 + (A : ℝ)) * (qk : ℝ) := by positivity
  have hlow := one_div_add_two_mul_lt_abs_sub_mul_of_lt hμ_irr hk
    (p := (m₂ : ℤ) * (n₁ : ℤ) - (m₁ : ℤ) * (n₂ : ℤ)) (q := m₂ - m₁) (by omega) hq_lt
  push_cast at hlow
  have hlt : 1 / ((2 + (A : ℝ)) * (qk : ℝ)) <
      cfConstC0 b Cm * (quadFieldUnit b) ^ (-2 * (n₁ : ℤ)) := hlow.trans hcf
  have hpow_eq :
      (quadFieldUnit b) ^ (-2 * (n₁ : ℤ)) = (((quadFieldUnit b) ^ n₁) ^ 2)⁻¹ := by
    rw [neg_mul, zpow_neg, show (2 * (n₁ : ℤ) : ℤ) = ((n₁ * 2 : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast, pow_mul]
  rw [hpow_eq] at hlt
  have hpow_pos : 0 < ((quadFieldUnit b) ^ n₁) ^ 2 := by positivity
  have hmul : ((quadFieldUnit b) ^ n₁) ^ 2 <
      (qk : ℝ) * cfConstC0 b Cm * (2 + (A : ℝ)) := by
    have h1 := mul_lt_mul_of_pos_right hlt (mul_pos h2A_pos hpow_pos)
    have hl : (1 / ((2 + (A : ℝ)) * (qk : ℝ))) * (((2 + (A : ℝ)) * (qk : ℝ)) *
        ((quadFieldUnit b) ^ n₁) ^ 2) = ((quadFieldUnit b) ^ n₁) ^ 2 := by
      field_simp [h2A_pos.ne']
    have hr : cfConstC0 b Cm * (((quadFieldUnit b) ^ n₁) ^ 2)⁻¹ *
        (((2 + (A : ℝ)) * (qk : ℝ)) * ((quadFieldUnit b) ^ n₁) ^ 2) =
        (qk : ℝ) * cfConstC0 b Cm * (2 + (A : ℝ)) := by
      field_simp [hpow_pos.ne']
    linarith only [h1, hl, hr]
  have hlog := Real.log_lt_log hpow_pos hmul
  rw [Real.log_pow, Real.log_pow, Real.log_mul (by positivity) (by positivity),
    Real.log_mul hqk_pos.ne' hc0_pos.ne'] at hlog
  push_cast at hlog
  have hdiv : (n₁ : ℝ) <
      (Real.log (qk : ℝ) + Real.log (cfConstC0 b Cm) + Real.log (2 + (A : ℝ))) /
        (2 * Real.log (quadFieldUnit b)) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith only [hlog]
  exact Nat.le_floor hdiv.le

/-! ### Squarefree Part `Π` and `c_l` Upper Bound (`main.tex:408` Erratum & Repair) -/

/-- Squarefree part `Π = ∏_{α_i odd} p_i` of `N = ∏ p_i^{α_i}` (`main.tex` line 403). -/
def squarefreePart (N : ℕ) : ℕ :=
  ∏ p ∈ N.primeFactors.filter (fun p ↦ Odd (N.factorization p)), p

/-- Positivity of `squarefreePart N`. -/
lemma squarefreePart_pos (N : ℕ) : 0 < squarefreePart N := by
  rw [squarefreePart]
  exact Finset.prod_pos fun p hp ↦
    (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_filter p hp)).pos

/-- Every nonzero natural number `N` decomposes as `N = squarefreePart N * k ^ 2` for some `k ≥ 1`.
-/
lemma exists_sq_mul_squarefreePart {N : ℕ} (hN : N ≠ 0) :
    ∃ k : ℕ, 1 ≤ k ∧ N = squarefreePart N * k ^ 2 := by
  let k : ℕ := ∏ p ∈ N.primeFactors, p ^ (N.factorization p / 2)
  have hk_pos : 1 ≤ k :=
    Finset.prod_pos fun p hp ↦ pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  refine ⟨k, hk_pos, ?_⟩
  have hself : N = ∏ p ∈ N.primeFactors, p ^ (N.factorization p) := by
    rw [← Nat.support_factorization]
    exact (Nat.prod_factorization_pow_eq_self hN).symm
  have hsplit_prod :
      (∏ p ∈ N.primeFactors, p ^ (N.factorization p)) =
        (∏ p ∈ N.primeFactors, (if Odd (N.factorization p) then p else 1)) *
          (∏ p ∈ N.primeFactors, p ^ (N.factorization p / 2)) ^ 2 := by
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rcases Nat.even_or_odd (N.factorization p) with ⟨r, hr⟩ | ⟨r, hr⟩
    · have hnot : ¬ Odd (N.factorization p) := by
        rw [hr]; rintro ⟨k, hk⟩; omega
      simp only [hnot, ↓reduceIte, one_mul, ← pow_mul]
      congr 1
      omega
    · have hodd : Odd (N.factorization p) := ⟨r, hr⟩
      simp only [hodd, ↓reduceIte, ← pow_mul, ← pow_succ']
      congr 1
      omega
  have hfilt :
      (∏ p ∈ N.primeFactors, (if Odd (N.factorization p) then p else 1)) = squarefreePart N := by
    rw [squarefreePart, ← Finset.prod_filter]
  conv_lhs => rw [hself, hsplit_prod, hfilt]

private lemma prod_primes_dvd {S : Finset ℕ} {a : ℕ}
    (hS : ∀ p ∈ S, Nat.Prime p ∧ p ∣ a) : (∏ p ∈ S, p) ∣ a := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    rw [Finset.prod_insert hp]
    have hp_info := hS p (Finset.mem_insert_self p S)
    have hS_dvd : (∏ q ∈ S, q) ∣ a := ih fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ S, q) := by
      refine Nat.Coprime.prod_right fun q hq ↦ ?_
      have hq_info := hS q (Finset.mem_insert_of_mem hq)
      refine (hp_info.1.coprime_iff_not_dvd).mpr fun hdvd ↦ hp ?_
      have heq := (Nat.prime_dvd_prime_iff_eq hp_info.1 hq_info.1).mp hdvd
      rwa [heq]
    exact hcop.mul_dvd_of_dvd_of_dvd hp_info.2 hS_dvd

/-- Lower bound `Π ≤ a` whenever `x^2 - 1 = a * y^2` (`x ≥ 2`, `a, y ≥ 1`, `main.tex:401`). -/
lemma squarefreePart_le_of_eq_mul_sq {x a y : ℕ} (_hx : 2 ≤ x) (ha : 1 ≤ a) (hy : 1 ≤ y)
    (heq : x ^ 2 - 1 = a * y ^ 2) : squarefreePart (x ^ 2 - 1) ≤ a := by
  have ha0 : a ≠ 0 := by omega
  have hy0 : y ≠ 0 := by omega
  have hdvd : squarefreePart (x ^ 2 - 1) ∣ a := by
    rw [squarefreePart]
    refine prod_primes_dvd fun p hp ↦ ?_
    rw [Finset.mem_filter] at hp
    have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp.1
    have hodd : Odd ((x ^ 2 - 1).factorization p) := hp.2
    rw [heq, Nat.factorization_mul ha0 (pow_ne_zero 2 hy0), Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hodd
    have hfa0 : a.factorization p ≠ 0 := by
      rcases hodd with ⟨r, hr⟩
      omega
    exact ⟨hp_prime, Nat.dvd_of_factorization_pos hfa0⟩
  exact Nat.le_of_dvd ha hdvd

/-- Whenever `x ≥ 2`, `2 ≤ squarefreePart (x ^ 2 - 1)` because `x ^ 2 - 1` cannot be a square. -/
lemma two_le_squarefreePart_sq_sub_one {x : ℕ} (hx : 2 ≤ x) :
    2 ≤ squarefreePart (x ^ 2 - 1) := by
  have hpos := squarefreePart_pos (x ^ 2 - 1)
  have hx2 : 4 ≤ x ^ 2 := by nlinarith
  have hne0 : x ^ 2 - 1 ≠ 0 := by omega
  by_contra! hlt
  have heq1 : squarefreePart (x ^ 2 - 1) = 1 := by omega
  obtain ⟨k, hk1, hk_eq⟩ := exists_sq_mul_squarefreePart hne0
  rw [heq1, one_mul] at hk_eq
  have hsub : x ^ 2 = k ^ 2 + 1 := by omega
  have hkx : k + 1 ≤ x := by nlinarith
  nlinarith

/-- **Counterexample to the literal `c_l` bound on line 408 of `main.tex`**:
at `(a, b, x, y, z) = (14, 3, 15, 4, 26)`, `(15, 4, 26)` is a simultaneous solution with
`x + y √a = δ_a ^ 1` (`l = 1`) and `Π = squarefreePart 224 = 14`, yet
`⌊log(15 + √224) / (2 √14)⌋ = 0 < 1 = l`. -/
theorem exists_not_line408_cl_bound :
    ∃ a b x y z l : ℕ,
      2 ≤ b ∧ b < a ∧ IsSimultaneousSol a b x y z ∧ 1 ≤ l ∧
      (x : ℝ) + (y : ℝ) * Real.sqrt a = (pellOneUnit a) ^ l ∧
      ¬ (l ≤ Nat.floor
        (Real.log ((x : ℝ) + Real.sqrt ((x : ℝ) ^ 2 - 1)) /
          (2 * Real.sqrt (squarefreePart (x ^ 2 - 1))))) := by
  refine ⟨14, 3, 15, 4, 26, 1, by decide, by decide, by decide, le_rfl, ?_, ?_⟩
  · have ha2 : (2 : ℤ) ≤ (14 : ℤ) := by decide
    have hsq14 : ¬ IsSquare (14 : ℤ) := not_isSquare_of_pell_one (by decide)
      (by decide : 1 ≤ 15) (by decide : 1 ≤ 4) (by decide : (15 : ℤ) ^ 2 - 14 * 4 ^ 2 = 1)
    obtain ⟨m, hm1, hm_eq, _⟩ := exists_pos_pellOne_power ha2
      (by decide : (1 : ℤ) ≤ 15) (by decide : (1 : ℤ) ≤ 4)
      (by decide : (15 : ℤ) ^ 2 - 14 * 4 ^ 2 = 1)
    push_cast at hm_eq
    have h14_eq : ((14 : ℤ) : ℝ) = (14 : ℝ) := by norm_num
    have hm_le1 : m ≤ 1 := by
      by_contra! hm2
      have hδ_gt : 2 * Real.sqrt (14 : ℝ) < pellOneUnit (14 : ℤ) := by
        simpa [h14_eq] using two_mul_sqrt_lt_pellOneUnit ha2 hsq14
      have hs14 : (3.7 : ℝ) < Real.sqrt (14 : ℝ) := by
        rw [Real.lt_sqrt (by norm_num)]; norm_num
      have hδ_gt7 : (7.4 : ℝ) < pellOneUnit (14 : ℤ) := by linarith
      have hpow_ge : (pellOneUnit (14 : ℤ)) ^ 2 ≤ (pellOneUnit (14 : ℤ)) ^ m :=
        pow_le_pow_right₀ (one_lt_pellOneUnit ha2 hsq14).le hm2
      have hsq_gt : (54 : ℝ) < (pellOneUnit (14 : ℤ)) ^ 2 := by nlinarith
      have h14_lt : Real.sqrt (14 : ℝ) < 4 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      nlinarith
    have hm_eq1 : m = 1 := by omega
    rw [hm_eq1] at hm_eq
    simpa [h14_eq] using hm_eq
  · rw [not_le]
    have hPi_ge6 : 6 ≤ squarefreePart (15 ^ 2 - 1) := by
      obtain ⟨k, _, hk⟩ := exists_sq_mul_squarefreePart (by decide : 15 ^ 2 - 1 ≠ 0)
      have hk224 : squarefreePart (15 ^ 2 - 1) * k ^ 2 = 224 := by omega
      have hk_le : k ≤ 15 := by
        have : 1 ≤ squarefreePart (15 ^ 2 - 1) := squarefreePart_pos _
        have : k ^ 2 ≤ 224 := by nlinarith
        nlinarith
      by_contra! hlt
      interval_cases hPi : squarefreePart (15 ^ 2 - 1) <;>
        interval_cases k <;> omega
    have h4_lt_den : (4 : ℝ) < 2 * Real.sqrt (squarefreePart (15 ^ 2 - 1)) := by
      have hs6 : (2 : ℝ) < Real.sqrt (squarefreePart (15 ^ 2 - 1)) := by
        rw [Real.lt_sqrt (by norm_num)]
        have : (6 : ℝ) ≤ (squarefreePart (15 ^ 2 - 1) : ℝ) := by exact_mod_cast hPi_ge6
        linarith
      linarith
    have harg_lt : ((15 : ℝ) + Real.sqrt ((15 : ℝ) ^ 2 - 1)) < Real.exp 4 := by
      have hs224 : Real.sqrt ((15 : ℝ) ^ 2 - 1) < 15 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have hexp4 : (32 : ℝ) < Real.exp 4 := by
        have hsum := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 3
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
          Nat.factorial, Nat.cast_one, pow_zero, pow_one, pow_two] at hsum
        norm_num at hsum
        have h2 : (25 / 4 : ℝ) ≤ Real.exp 2 := by
          rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
          nlinarith
        have h4 : Real.exp 4 = Real.exp 2 ^ 2 := by
          rw [show (4 : ℝ) = 2 + 2 by norm_num, Real.exp_add, sq]
        nlinarith
      linarith
    have hlog_lt : Real.log ((15 : ℝ) + Real.sqrt ((15 : ℝ) ^ 2 - 1)) < 4 := by
      have h := Real.log_lt_log (by positivity) harg_lt
      rwa [Real.log_exp] at h
    have hdiv_lt1 :
        Real.log ((15 : ℝ) + Real.sqrt ((15 : ℝ) ^ 2 - 1)) /
          (2 * Real.sqrt (squarefreePart (15 ^ 2 - 1))) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    have hfl0 :
        Nat.floor (Real.log ((15 : ℝ) + Real.sqrt ((15 : ℝ) ^ 2 - 1)) /
          (2 * Real.sqrt (squarefreePart (15 ^ 2 - 1)))) = 0 :=
      Nat.floor_eq_zero.mpr hdiv_lt1
    have hfl0' :
        Nat.floor (Real.log (((15 : ℕ) : ℝ) + Real.sqrt (((15 : ℕ) : ℝ) ^ 2 - 1)) /
          (2 * Real.sqrt (squarefreePart (15 ^ 2 - 1)))) = 0 := by
      simpa using hfl0
    rw [hfl0']
    decide

/-- **Repaired `c_l` upper bound (`Algorithm` line 556)**:
`l ≤ ⌊log γ_n / log(2 √Π)⌋` where `γ_n = x + √(x^2 - 1)` and `Π = squarefreePart (x^2 - 1)`. -/
theorem exp_le_floor_log_gamma_div_log_two_sqrt_squarefreePart {x a y l : ℕ}
    (hx : 2 ≤ x) (ha : 1 ≤ a) (hy : 1 ≤ y) (heq : x ^ 2 - 1 = a * y ^ 2)
    (hl : 1 ≤ l) (hγ : (x : ℝ) + (y : ℝ) * Real.sqrt a = (pellOneUnit a) ^ l) :
    l ≤ Nat.floor
      (Real.log ((x : ℝ) + Real.sqrt ((x : ℝ) ^ 2 - 1)) /
        Real.log (2 * Real.sqrt (squarefreePart (x ^ 2 - 1)))) := by
  have ha2 : (2 : ℤ) ≤ (a : ℤ) := by
    have : x ^ 2 ≥ 4 := by nlinarith
    have : a * y ^ 2 ≥ 3 := by omega
    by_contra! ha_lt1
    have ha1 : a = 1 := by omega
    rw [ha1, one_mul] at heq
    have : x ^ 2 = y ^ 2 + 1 := by omega
    have hyx : y + 1 ≤ x := by nlinarith
    nlinarith
  have hsolZ : (x : ℤ) ^ 2 - (a : ℤ) * (y : ℤ) ^ 2 = 1 := by
    have h1 : ((x ^ 2 - 1 : ℕ) : ℤ) = ((a * y ^ 2 : ℕ) : ℤ) := by exact_mod_cast heq
    have hx1 : 1 ≤ x ^ 2 := by nlinarith
    rw [Nat.cast_sub hx1] at h1
    push_cast at h1
    linarith
  have hsq_a : ¬ IsSquare (a : ℤ) :=
    not_isSquare_of_pell_one (by omega) (by omega) hy hsolZ
  have hPi_ge2 : 2 ≤ squarefreePart (x ^ 2 - 1) := two_le_squarefreePart_sq_sub_one hx
  have hPi_le : squarefreePart (x ^ 2 - 1) ≤ a := squarefreePart_le_of_eq_mul_sq hx ha hy heq
  have h2sPi_gt1 : 1 < 2 * Real.sqrt (squarefreePart (x ^ 2 - 1)) := by
    have : (1 : ℝ) < Real.sqrt (squarefreePart (x ^ 2 - 1)) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by exact_mod_cast hPi_ge2)
    linarith
  have hlogPi_pos : 0 < Real.log (2 * Real.sqrt (squarefreePart (x ^ 2 - 1))) :=
    Real.log_pos h2sPi_gt1
  have h2sPi_lt_δ : 2 * Real.sqrt (squarefreePart (x ^ 2 - 1)) < pellOneUnit a := by
    have hs_le : Real.sqrt (squarefreePart (x ^ 2 - 1)) ≤ Real.sqrt ((a : ℤ) : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast hPi_le)
    linarith [two_mul_sqrt_lt_pellOneUnit ha2 hsq_a]
  have hγ_eq : (x : ℝ) + Real.sqrt ((x : ℝ) ^ 2 - 1) = (pellOneUnit a) ^ l := by
    have heqR : (x : ℝ) ^ 2 - 1 = (a : ℝ) * (y : ℝ) ^ 2 := by
      exact_mod_cast (by linarith [hsolZ] : (x : ℤ) ^ 2 - 1 = (a : ℤ) * (y : ℤ) ^ 2)
    have hsqrt_eq : Real.sqrt ((x : ℝ) ^ 2 - 1) = (y : ℝ) * Real.sqrt a := by
      rw [heqR, Real.sqrt_mul (Nat.cast_nonneg a), Real.sqrt_sq (Nat.cast_nonneg y), mul_comm]
    linarith
  have hpow_gt : (2 * Real.sqrt (squarefreePart (x ^ 2 - 1))) ^ l <
      (x : ℝ) + Real.sqrt ((x : ℝ) ^ 2 - 1) := by
    rw [hγ_eq]
    exact pow_lt_pow_left₀ h2sPi_lt_δ (by positivity) (by omega)
  have hlog := Real.log_lt_log (by positivity) hpow_gt
  rw [Real.log_pow] at hlog
  have hdiv : (l : ℝ) <
      Real.log ((x : ℝ) + Real.sqrt ((x : ℝ) ^ 2 - 1)) /
        Real.log (2 * Real.sqrt (squarefreePart (x ^ 2 - 1))) := by
    rw [lt_div_iff₀ hlogPi_pos]; exact hlog
  exact Nat.le_floor hdiv.le

/-! ### Baker–Davenport Reduction & Square-Ratio Criterion -/

/-- **Linear form `\label{eq:linearform_gamma}`**: substituting `δ_a = γ_n^{1/l}` into the second
solution's linear form `\label{eq:linearformbyeps}` yields
`0 < -m₂ log γ_n + (l n₂) log ε - l log √b < l (c₁^2 b + c₁) ε^{-2 n₂}`. -/
theorem linearForm_gamma_of_second_sol {b l m₂ n₂ : ℕ} {δ γ ε : ℝ}
    (hl : 1 ≤ l) (hγ_eq : γ = δ ^ l)
    (hlow : 0 < -(m₂ : ℝ) * Real.log δ + (n₂ : ℝ) * Real.log ε - Real.log (Real.sqrt b))
    (hup : -(m₂ : ℝ) * Real.log δ + (n₂ : ℝ) * Real.log ε - Real.log (Real.sqrt b) <
      (cOne b ε ^ 2 * (b : ℝ) + cOne b ε) * ε ^ (-2 * (n₂ : ℤ))) :
    0 < -(m₂ : ℝ) * Real.log γ + ((l * n₂ : ℕ) : ℝ) * Real.log ε -
        (l : ℝ) * Real.log (Real.sqrt b) ∧
      -(m₂ : ℝ) * Real.log γ + ((l * n₂ : ℕ) : ℝ) * Real.log ε -
        (l : ℝ) * Real.log (Real.sqrt b) <
        (l : ℝ) * (cOne b ε ^ 2 * (b : ℝ) + cOne b ε) * ε ^ (-2 * (n₂ : ℤ)) := by
  have hl_pos : (0 : ℝ) < l := by exact_mod_cast hl
  have hlogγ : Real.log γ = (l : ℝ) * Real.log δ := by rw [hγ_eq, Real.log_pow]
  have hid :
      -(m₂ : ℝ) * Real.log γ + ((l * n₂ : ℕ) : ℝ) * Real.log ε -
        (l : ℝ) * Real.log (Real.sqrt b) =
      (l : ℝ) * (-(m₂ : ℝ) * Real.log δ + (n₂ : ℝ) * Real.log ε - Real.log (Real.sqrt b)) := by
    rw [hlogγ]; push_cast; ring
  rw [hid]
  refine ⟨mul_pos hl_pos hlow, ?_⟩
  have hmul := mul_lt_mul_of_pos_left hup hl_pos
  linarith [show (l : ℝ) * ((cOne b ε ^ 2 * (b : ℝ) + cOne b ε) * ε ^ (-2 * (n₂ : ℤ))) =
    (l : ℝ) * (cOne b ε ^ 2 * (b : ℝ) + cOne b ε) * ε ^ (-2 * (n₂ : ℤ)) by ring]

/-- **Baker–Davenport reduced bound for `n₂`** (Algorithm line 580):
applying `bakerDavenportReduction` to `\label{eq:linearform_gamma}` yields
`n₂ ≤ ⌊log(2 κ q c₂(l)) / (l c₃(l))⌋`. -/
theorem second_exp_le_bd_reduced_bound {b l m₂ n₂ N q : ℕ} {γ ε κ : ℝ}
    (hb : 2 ≤ b) (hl : 1 ≤ l) (hγ : 1 < γ) (hε : 1 < ε)
    (hq : 1 ≤ q) (hN : ((l * n₂ : ℕ) : ℝ) < (N : ℝ)) (hκ : 1 < κ)
    (hdistμ : distInt ((q : ℝ) * (Real.log ε / Real.log γ)) < 1 / (2 * κ * (N : ℝ)))
    (hdistτ : 1 / κ < distInt ((q : ℝ) * (-(l : ℝ) * Real.log (Real.sqrt b) / Real.log γ)))
    (hlow : 0 < -(m₂ : ℝ) * Real.log γ + ((l * n₂ : ℕ) : ℝ) * Real.log ε -
      (l : ℝ) * Real.log (Real.sqrt b))
    (hup : -(m₂ : ℝ) * Real.log γ + ((l * n₂ : ℕ) : ℝ) * Real.log ε -
      (l : ℝ) * Real.log (Real.sqrt b) <
      (l : ℝ) * (cOne b ε ^ 2 * (b : ℝ) + cOne b ε) * ε ^ (-2 * (n₂ : ℤ))) :
    n₂ ≤ Nat.floor
      (Real.log (2 * κ * (q : ℝ) *
          ((l : ℝ) * (cOne b ε ^ 2 * (b : ℝ) + cOne b ε) / Real.log γ)) /
        ((l : ℝ) * (2 * Real.log ε / (l : ℝ)))) := by
  have hl_pos : (0 : ℝ) < l := by exact_mod_cast hl
  have hε_pos : 0 < ε := zero_lt_one.trans hε
  have hlogγ_pos : 0 < Real.log γ := Real.log_pos hγ
  have hlogε_pos : 0 < Real.log ε := Real.log_pos hε
  have hc1_pos : 0 < cOne b ε := zero_lt_one.trans (one_lt_cOne (by omega) hε_pos)
  have hb_pos : (0 : ℝ) < (b : ℕ) := Nat.cast_pos.mpr (by omega)
  set c2 : ℝ := (l : ℝ) * (cOne b ε ^ 2 * ((b : ℕ) : ℝ) + cOne b ε) / Real.log γ
  set c3 : ℝ := 2 * Real.log ε / (l : ℝ)
  have hc2_pos : 0 < c2 := by dsimp [c2]; positivity
  have hc3_pos : 0 < c3 := by dsimp [c3]; positivity
  have hdiv_up :
      |((l * n₂ : ℕ) : ℝ) * (Real.log ε / Real.log γ) +
          (-(l : ℝ) * Real.log (Real.sqrt b) / Real.log γ) - ((m₂ : ℤ) : ℝ)| <
        c2 * Real.exp (-c3 * ((l * n₂ : ℕ) : ℝ)) := by
    have heq_lhs :
        ((l * n₂ : ℕ) : ℝ) * (Real.log ε / Real.log γ) +
          (-(l : ℝ) * Real.log (Real.sqrt b) / Real.log γ) - ((m₂ : ℤ) : ℝ) =
        (-(m₂ : ℝ) * Real.log γ + ((l * n₂ : ℕ) : ℝ) * Real.log ε -
          (l : ℝ) * Real.log (Real.sqrt b)) / Real.log γ := by
      push_cast; field_simp [hlogγ_pos.ne']; ring
    have heq_rhs :
        c2 * Real.exp (-c3 * ((l * n₂ : ℕ) : ℝ)) =
          ((l : ℝ) * (cOne b ε ^ 2 * (b : ℝ) + cOne b ε) * ε ^ (-2 * (n₂ : ℤ))) / Real.log γ := by
      have hexp : Real.exp (-c3 * ((l * n₂ : ℕ) : ℝ)) = ε ^ (-2 * (n₂ : ℤ)) := by
        have harg : -c3 * ((l * n₂ : ℕ) : ℝ) = (-2 * (n₂ : ℤ) : ℝ) * Real.log ε := by
          dsimp [c3]; push_cast; field_simp [hl_pos.ne']
        rw [harg, mul_comm, Real.exp_mul, Real.exp_log hε_pos, ← Real.rpow_intCast]
        congr 1
        push_cast
        ring
      dsimp [c2]; rw [hexp]; ring
    rw [heq_lhs, abs_of_pos (div_pos hlow hlogγ_pos), heq_rhs]
    exact div_lt_div_of_pos_right hup hlogγ_pos
  have hbd := bakerDavenportReduction hc2_pos hc3_pos hq hN hκ hdistμ hdistτ hdiv_up
  have hn2_le : (n₂ : ℝ) ≤ Real.log (2 * κ * (q : ℝ) * c2) / ((l : ℝ) * c3) := by
    rw [le_div_iff₀ (mul_pos hl_pos hc3_pos)]
    have hbd' : ((l * n₂ : ℕ) : ℝ) * c3 ≤ Real.log (2 * κ * (q : ℝ) * c2) :=
      (le_div_iff₀ hc3_pos).mp hbd
    have heq_mul : (n₂ : ℝ) * ((l : ℝ) * c3) = ((l * n₂ : ℕ) : ℝ) * c3 := by
      push_cast; ring
    linarith only [hbd', heq_mul]
  exact Nat.le_floor hn2_le

/-- **Square-ratio identity (`main.tex:441`)**: if `(x₁, y₁, z₁)` and `(x₂, y₂, z₂)` both solve
`IsSimultaneousSol a b` with `2 ≤ x₁`, then `((x₂ : ℚ)^2 - 1) / ((x₁ : ℚ)^2 - 1) = (y₂ / y₁)^2`.
-/
theorem isSquare_rat_sub_one_div_iff {a b x₁ y₁ z₁ x₂ y₂ z₂ : ℕ}
    (ha : 1 ≤ a) (_hx₁ : 2 ≤ x₁)
    (h₁ : IsSimultaneousSol a b x₁ y₁ z₁) (h₂ : IsSimultaneousSol a b x₂ y₂ z₂) :
    ((x₂ : ℚ) ^ 2 - 1) / ((x₁ : ℚ) ^ 2 - 1) = ((y₂ : ℚ) / (y₁ : ℚ)) ^ 2 ∧
      IsSquare (((x₂ : ℚ) ^ 2 - 1) / ((x₁ : ℚ) ^ 2 - 1)) := by
  rcases isSimultaneousSol_iff.mp h₁ with ⟨_, hy₁, _, ha₁, _⟩
  rcases isSimultaneousSol_iff.mp h₂ with ⟨_, hy₂, _, ha₂, _⟩
  have h1Q : (x₁ : ℚ) ^ 2 - 1 = (a : ℚ) * (y₁ : ℚ) ^ 2 := by
    exact_mod_cast (by omega : (x₁ : ℤ) ^ 2 - 1 = (a : ℤ) * (y₁ : ℤ) ^ 2)
  have h2Q : (x₂ : ℚ) ^ 2 - 1 = (a : ℚ) * (y₂ : ℚ) ^ 2 := by
    exact_mod_cast (by omega : (x₂ : ℤ) ^ 2 - 1 = (a : ℤ) * (y₂ : ℤ) ^ 2)
  have ha0 : (a : ℚ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
  have hy10 : (y₁ : ℚ) ≠ 0 := by exact_mod_cast (by omega : y₁ ≠ 0)
  have hden0 : (x₁ : ℚ) ^ 2 - 1 ≠ 0 := by
    rw [h1Q]; exact mul_ne_zero ha0 (pow_ne_zero 2 hy10)
  have heq : ((x₂ : ℚ) ^ 2 - 1) / ((x₁ : ℚ) ^ 2 - 1) = ((y₂ : ℚ) / (y₁ : ℚ)) ^ 2 := by
    rw [h1Q, h2Q, div_pow]
    field_simp [ha0, hy10]
  exact ⟨heq, ⟨(y₂ : ℚ) / (y₁ : ℚ), by rw [heq, sq]⟩⟩

/-- **Soundness of the Section 4 candidate elimination**: if `b ≥ 2` and no pair of distinct
positive solutions `(x₁, y₁, z₁)` and `(x₂, y₂, z₂)` (`x₁ < x₂`) has `((x₂ : ℚ)^2 - 1) /
((x₁ : ℚ)^2 - 1)` equal to a rational square, then `AtMostOneSolution a b` holds. -/
theorem atMostOneSolution_of_no_square_ratio {a b : ℕ} (ha : 1 ≤ a)
    (hno : ∀ x₁ y₁ z₁ x₂ y₂ z₂ : ℕ,
      IsSimultaneousSol a b x₁ y₁ z₁ → IsSimultaneousSol a b x₂ y₂ z₂ →
      x₁ < x₂ → ¬ IsSquare (((x₂ : ℚ) ^ 2 - 1) / ((x₁ : ℚ) ^ 2 - 1))) :
    AtMostOneSolution a b := by
  intro x₁ y₁ z₁ x₂ y₂ z₂ h₁ h₂
  have hx1_ge2 : 2 ≤ x₁ := by
    rcases isSimultaneousSol_iff.mp h₁ with ⟨_, hy₁, _, ha₁, _⟩
    have : (a : ℤ) * (y₁ : ℤ) ^ 2 ≥ 1 := by nlinarith
    have : (x₁ : ℤ) ^ 2 ≥ 2 := by omega
    nlinarith
  have hx2_ge2 : 2 ≤ x₂ := by
    rcases isSimultaneousSol_iff.mp h₂ with ⟨_, hy₂, _, ha₂, _⟩
    have : (a : ℤ) * (y₂ : ℤ) ^ 2 ≥ 1 := by nlinarith
    have : (x₂ : ℤ) ^ 2 ≥ 2 := by omega
    nlinarith
  have hx_eq : x₁ = x₂ := by
    by_contra hx_ne
    rcases lt_or_gt_of_ne hx_ne with hlt | hgt
    · exact hno x₁ y₁ z₁ x₂ y₂ z₂ h₁ h₂ hlt (isSquare_rat_sub_one_div_iff ha hx1_ge2 h₁ h₂).2
    · exact hno x₂ y₂ z₂ x₁ y₁ z₁ h₂ h₁ hgt (isSquare_rat_sub_one_div_iff ha hx2_ge2 h₂ h₁).2
  subst hx_eq
  obtain ⟨hy_eq, hz_eq⟩ := eq_of_x_eq_of_isSimultaneousSol ha h₁ h₂
  exact ⟨rfl, hy_eq, hz_eq⟩

/-! ### Section 4 Remarks and Boundary Cases for Theorem 1.3 -/

private lemma log_le_half_of_pos {u : ℝ} (hu : 0 < u) : Real.log u ≤ u / 2 := by
  have hs_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
  have h1 : Real.log u = 2 * Real.log (Real.sqrt u) := by
    have h2 : (2 : ℝ) * Real.log (Real.sqrt u) = ((2 : ℕ) : ℝ) * Real.log (Real.sqrt u) := rfl
    rw [h2, ← Real.log_pow, Real.sq_sqrt hu.le]
  have h2 : Real.log (Real.sqrt u) ≤ Real.sqrt u - 1 := Real.log_le_sub_one_of_pos hs_pos
  have hsq : 0 ≤ (Real.sqrt u - 2) ^ 2 := sq_nonneg _
  have hsq_exp : (Real.sqrt u - 2) ^ 2 = u - 4 * Real.sqrt u + 4 := by
    rw [sub_sq, Real.sq_sqrt hu.le]; ring
  linarith

/-- **Section 4 Remark 4.2 (`main.tex:734`)**: for `c ≥ e` and `m ≥ 1`, `m < c log m` implies
`m < 2 c log c`. -/
theorem lt_two_mul_mul_log_of_lt_mul_log {c m : ℝ} (hc : Real.exp 1 ≤ c) (hm : 1 ≤ m)
    (hlt : m < c * Real.log m) : m < 2 * c * Real.log c := by
  have hc_pos : 0 < c := (Real.exp_pos 1).trans_le hc
  have hm_pos : 0 < m := zero_lt_one.trans_le hm
  by_contra! hge
  have hsplit : Real.log m = Real.log c + Real.log (m / c) := by
    rw [← Real.log_mul hc_pos.ne' (div_ne_zero hm_pos.ne' hc_pos.ne'),
      mul_div_cancel₀ _ hc_pos.ne']
  have hlog_div := log_le_half_of_pos (div_pos hm_pos hc_pos)
  have hmul_div : c * Real.log (m / c) ≤ m / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hlog_div hc_pos.le
    have h2 : c * (m / c / 2) = m / 2 := by field_simp [hc_pos.ne']
    linarith
  have hbound : c * Real.log m ≤ c * Real.log c + m / 2 := by
    rw [hsplit]; nlinarith
  linarith

private lemma goldenRatio_pow_le_fib_add_two :
    ∀ n : ℕ, Real.goldenRatio ^ n ≤ (Nat.fib (n + 2) : ℝ)
  | 0 => by simp
  | 1 => by
    rw [pow_one, show Nat.fib 3 = 2 by decide]
    exact Real.goldenRatio_lt_two.le
  | n + 2 => by
    have ih0 := goldenRatio_pow_le_fib_add_two n
    have ih1 := goldenRatio_pow_le_fib_add_two (n + 1)
    have hpow : Real.goldenRatio ^ (n + 2) =
        Real.goldenRatio ^ (n + 1) + Real.goldenRatio ^ n := by
      rw [show n + 2 = 2 + n by omega, pow_add, Real.goldenRatio_sq]; ring
    have hfib : (Nat.fib (n + 4) : ℝ) = (Nat.fib (n + 2) : ℝ) + (Nat.fib (n + 3) : ℝ) := by
      exact_mod_cast Nat.fib_add_two (n := n + 2)
    linarith

/-- **Section 4 Remark 4.2 (`main.tex:736`)**: for any irrational `μ` and `k ≥ 1`, the `k`-th
convergent denominator satisfies `Φ^{k-1} ≤ q_k`, so `⌊log c_m / log Φ⌋ + 1` convergents suffice
to reach `q_k ≥ c_m`. -/
theorem goldenRatio_pow_sub_one_le_den_convergent {μ : ℝ} (hμ : Irrational μ)
    {k : ℕ} (hk : 1 ≤ k) :
    Real.goldenRatio ^ (k - 1) ≤ ((μ.convergent k).den : ℝ) := by
  have h1 := goldenRatio_pow_le_fib_add_two (k - 1)
  have hk_eq : k - 1 + 2 = k + 1 := by omega
  rw [hk_eq] at h1
  have h2 : (Nat.fib (k + 1) : ℝ) ≤ ((μ.convergent k).den : ℝ) := by
    exact_mod_cast Real.fib_succ_le_den_convergent hμ k
  exact h1.trans h2

/-- When `b` is a square (including `b = 1`), `z^2 - b x^2 = 1` has no positive solutions. -/
theorem not_isSimultaneousSol_of_isSquare_right {a b x y z : ℕ} (hb : 1 ≤ b)
    (hsq : IsSquare (b : ℤ)) : ¬ IsSimultaneousSol a b x y z := by
  intro hsol
  rcases isSimultaneousSol_iff.mp hsol with ⟨hx, _, hz, _, hb_eq⟩
  exact not_isSquare_of_pell_one hb hz hx hb_eq hsq

/-- Diagonal case `a = b`: for any `b ≥ 1`, the simultaneous system `x^2 - b y^2 = 1` and
`z^2 - b x^2 = 1` has no positive integer solutions. -/
theorem not_isSimultaneousSol_self {b x y z : ℕ} (hb : 1 ≤ b) :
    ¬ IsSimultaneousSol b b x y z := by
  intro hsol
  rcases isSimultaneousSol_iff.mp hsol with ⟨hx, hy, hz, ha_eq, hb_eq⟩
  have hsq : ¬ IsSquare (b : ℤ) := not_isSquare_of_pell_one hb hx hy ha_eq
  have hb2 : (2 : ℤ) ≤ (b : ℤ) := by
    by_contra! hlt
    have hb1 : (b : ℤ) = 1 := by omega
    rw [hb1] at hsq
    exact hsq ⟨1, by norm_num⟩
  obtain ⟨m, hm, _, hx_a⟩ := exists_pos_pellOne_power hb2
    (by exact_mod_cast hx) (by exact_mod_cast hy) ha_eq
  obtain ⟨n, hn, hz_b, _⟩ := exists_pos_pellOne_power hb2
    (by exact_mod_cast hz) (by exact_mod_cast hx) hb_eq
  push_cast at hx_a hz_b
  have hb_nn : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hs_pos : 0 < Real.sqrt b := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < b))
  have hs_gt1 : (1 : ℝ) < Real.sqrt b := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by exact_mod_cast hb2)
  have hε1 : 1 < pellOneUnit b := one_lt_pellOneUnit hb2 hsq
  have hε_pos : 0 < pellOneUnit b := zero_lt_one.trans hε1
  have hconj : (z : ℝ) - (x : ℝ) * Real.sqrt b = (pellOneUnit b) ^ (-(n : ℤ)) := by
    have hmul : ((z : ℝ) + (x : ℝ) * Real.sqrt b) * ((z : ℝ) - (x : ℝ) * Real.sqrt b) = 1 := by
      have hR : (z : ℝ) ^ 2 - (b : ℝ) * (x : ℝ) ^ 2 = 1 := by exact_mod_cast hb_eq
      linear_combination hR - (x : ℝ) ^ 2 * Real.sq_sqrt hb_nn
    rw [hz_b] at hmul
    rw [zpow_neg, zpow_natCast]
    exact eq_inv_of_mul_eq_one_right hmul
  have hx_b : (x : ℝ) = ((pellOneUnit b) ^ n - (pellOneUnit b) ^ (-(n : ℤ))) /
      (2 * Real.sqrt b) := by
    have h2 : 2 * (x : ℝ) * Real.sqrt b =
        (pellOneUnit b) ^ n - (pellOneUnit b) ^ (-(n : ℤ)) := by linarith
    field_simp [hs_pos.ne']
    linarith
  have heq_powers :
      Real.sqrt b * ((pellOneUnit b) ^ m + (pellOneUnit b) ^ (-(m : ℤ))) =
        (pellOneUnit b) ^ n - (pellOneUnit b) ^ (-(n : ℤ)) := by
    have h1 : ((pellOneUnit b) ^ m + (pellOneUnit b) ^ (-(m : ℤ))) / 2 =
        ((pellOneUnit b) ^ n - (pellOneUnit b) ^ (-(n : ℤ))) / (2 * Real.sqrt b) := by
      linarith [hx_a, hx_b]
    have h2 := congrArg (fun t ↦ (2 * Real.sqrt b) * t) h1
    field_simp [hs_pos.ne'] at h2
    linarith
  rcases le_or_gt n m with hnm | hmn
  · have hpow_le : (pellOneUnit b) ^ n ≤ (pellOneUnit b) ^ m := pow_le_pow_right₀ hε1.le hnm
    have hneg_m : 0 < (pellOneUnit b) ^ (-(m : ℤ)) := zpow_pos hε_pos _
    have hneg_n : 0 < (pellOneUnit b) ^ (-(n : ℤ)) := zpow_pos hε_pos _
    have hleft_gt : (pellOneUnit b) ^ m <
        Real.sqrt b * ((pellOneUnit b) ^ m + (pellOneUnit b) ^ (-(m : ℤ))) := by
      nlinarith [pow_pos hε_pos m]
    linarith
  · have h2sb : 2 * Real.sqrt b < pellOneUnit b := two_mul_sqrt_lt_pellOneUnit hb2 hsq
    have hε_gt2 : 2 < pellOneUnit b := by linarith
    have hpow_ge : (pellOneUnit b) ^ (m + 1) ≤ (pellOneUnit b) ^ n :=
      pow_le_pow_right₀ hε1.le (Nat.succ_le_of_lt hmn)
    have hpow_m_pos : 0 < (pellOneUnit b) ^ m := pow_pos hε_pos m
    have hpow_m1_gt4 : 4 < (pellOneUnit b) ^ (m + 1) := by
      have h2m : 2 ≤ m + 1 := by omega
      calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ < (pellOneUnit b) ^ 2 := by nlinarith
        _ ≤ (pellOneUnit b) ^ (m + 1) := pow_le_pow_right₀ hε1.le h2m
    have hneg_m_le_inv : (pellOneUnit b) ^ (-(m : ℤ)) ≤ (pellOneUnit b)⁻¹ := by
      rw [zpow_neg, zpow_natCast]
      exact inv_anti₀ hε_pos (le_self_pow₀ hε1.le (by omega))
    have hneg_n_lt1 : (pellOneUnit b) ^ (-(n : ℤ)) < 1 := by
      rw [zpow_neg, zpow_natCast]
      exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ hε1 (by omega))
    have hterm1 : Real.sqrt b * (pellOneUnit b) ^ m < (pellOneUnit b) ^ (m + 1) / 2 := by
      rw [pow_succ']
      nlinarith
    have hterm2 : Real.sqrt b * (pellOneUnit b) ^ (-(m : ℤ)) < 1 / 2 := by
      calc Real.sqrt b * (pellOneUnit b) ^ (-(m : ℤ))
          ≤ Real.sqrt b * (pellOneUnit b)⁻¹ :=
            mul_le_mul_of_nonneg_left hneg_m_le_inv hs_pos.le
        _ < (pellOneUnit b / 2) * (pellOneUnit b)⁻¹ :=
            mul_lt_mul_of_pos_right (by linarith) (inv_pos.mpr hε_pos)
        _ = 1 / 2 := by field_simp [hε_pos.ne']
    have hlhs_lt :
        Real.sqrt b * ((pellOneUnit b) ^ m + (pellOneUnit b) ^ (-(m : ℤ))) <
          (pellOneUnit b) ^ (m + 1) / 2 + 1 / 2 := by
      nlinarith
    linarith

end Papers.arxiv_2406_06191
