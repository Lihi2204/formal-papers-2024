module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mitchell Tong Harris, "The structure of
   Gram matrices of sum of squares polynomials with restricted harmonic support",
   arXiv:2407.20200, https://arxiv.org/abs/2407.20200v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_20200.TransvectantKernel

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Gram Matrix Structure of Binary SOS Forms with Restricted Harmonic Support

This module formalizes Section 4 of Mitchell Tong Harris,
*The structure of Gram matrices of sum of squares polynomials with restricted harmonic support*
(`arXiv:2407.20200`):

1. **Powers of the Euclidean norm squared as sums of powers of linear forms**:
   `normSq_pow_isSumEvenPowers` proves that `(X₀² + X₁²)^m` is a sum of `(2m)`-th powers of
   `2m + 1` real linear forms (`output.tex:243`, citing Reznick 1992).
2. **Nonnegative binary forms as sums of squares**: `binaryForm_nonneg_isHomogeneousSOS` proves
   that every globally nonnegative binary form `q ∈ F(2, 2m)` is a sum of squares of degree-`m`
   binary forms (`output.tex:319`).
3. **Main Structure Theorem (Theorem 1, `thm_main_gram_structure`)**: if `p = q₁ * q₂`
   is a sum of squares where `q₁ ∈ F(2, 2d₁)` is a sum of `(2d₁)`-th powers of real linear forms
   and `q₂ ∈ F(2, 2d₂)`, then there exists a positive semidefinite Gram matrix `Q` of `p`
   (`homGramPoly Q = p`) satisfying `𝒯^{d₂ + 1}(Q) = 0`, so `Q` is supported only on the `d₂ + 1`
   components `F(2, 2(d₁ + d₂)) ⊕ F(2, 2(d₁ + d₂) - 4) ⊕ ⋯ ⊕ F(2, 2(d₁ - d₂))` (truncated at
   `F(2, 0)` or `F(2, 2)` when `d₂ > d₁`).
4. **Main Harmonic-Support Corollary (Corollary 1,
   `cor_main_harmonic_support_gram_structure`)**: if `p ∈ ⨁_{j ≤ k} H_{2, 2j} ‖x‖^{2(d - j)}`
   (`k ≤ d`) is a sum of squares, then there exists a positive semidefinite Gram matrix `Q` of `p`
   satisfying `𝒯^{k + 1}(Q) = 0`, so `Q` is supported only on the `k + 1` components
   `F(2, 2d) ⊕ F(2, 2d - 4) ⊕ ⋯ ⊕ F(2, 2d - 4k)` (truncated at `F(2, 0)` or `F(2, 2)` when
   `2k > d`).

## Main declarations

- `Papers.arxiv_2407_20200.normSq_pow_isSumEvenPowers`
- `Papers.arxiv_2407_20200.binaryForm_nonneg_isHomogeneousSOS`
- `Papers.arxiv_2407_20200.thm_main_gram_structure`
- `Papers.arxiv_2407_20200.cor_main_harmonic_support_gram_structure`

## Source correspondence

Corresponds to `output.tex`, Section 4:
- Theorem 1 (`output.tex:238-241`): `thm_main_gram_structure`.
- Corollary 1 (`output.tex:244-247`): `cor_main_harmonic_support_gram_structure`.
- Worked Example 2 and the `k = 2` / `d₂ = 2` sharpness counterexamples
  are formalized in `Papers.arxiv_2407_20200.Examples`.

## Formalization Notes

In `output.tex:238-246` (Theorem 1 and Corollary 1), the number of `SL(2)`
irreducible components is stated as `⌈d₂/2⌉ + 1` (resp. `⌈k/2⌉ + 1`) down to
`F(2, 2d₁ - (2d₂ mod 4))` (resp. `F(2, 2d - 2k - (2k mod 4))`), whereas Lemma 3
(`output.tex:298-302`) proves `𝒯^{d₂ + 1}(G[q₁] \tot M) = 0`, which gives
`d₂ + 1` (resp. `k + 1`) components down to `F(2, 2(d₁ - d₂))` (resp. `F(2, 2d - 4k)`).
Furthermore, Theorem 1 assumes `q₁` is a sum of powers of linear forms while the proof
(`output.tex:319-323`) reverses the labels `q₁` and `q₂`. Both statements are formalized in their
sharp form and the `k = 2` / `d₂ = 2` counterexamples are proved in
`Papers.arxiv_2407_20200.Examples.erratum_counterexample_k_two` and
`Papers.arxiv_2407_20200.Examples.erratum_counterexample_thm1`.
-/

public section

open MvPolynomial Matrix Filter
open scoped BigOperators Topology

namespace Papers.arxiv_2407_20200

/-! ### 1. Powers of `‖x‖²` as Sums of Even Powers of Linear Forms -/

section NormSqPowers

private lemma normSq_finTwo_eq :
    normSq (Fin 2) ℝ = X 0 ^ 2 + X 1 ^ 2 := by
  simp [normSq_def, Fin.sum_univ_two]

private lemma sum_roots_unity_binomial (m : ℕ) (x₀ x₁ : ℝ) :
    ((4 : ℝ) ^ m) *
        ∑ j : Fin (2 * m + 1),
          (Real.cos (2 * Real.pi * (j.1 : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) * x₀ +
            Real.sin (2 * Real.pi * (j.1 : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) * x₁) ^ (2 * m) =
      ((2 * m + 1 : ℕ) : ℝ) * (((2 * m).choose m : ℕ) : ℝ) * (x₀ ^ 2 + x₁ ^ 2) ^ m := by
  set N : ℕ := 2 * m + 1
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let z : ℂ := ⟨x₀, x₁⟩
  let θ (j : Fin N) : ℝ := 2 * Real.pi * (j.1 : ℝ) / (N : ℝ)
  let ω (j : Fin N) : ℂ := Complex.exp ((θ j : ℂ) * Complex.I)
  have hω_conj (j : Fin N) : starRingEnd ℂ (ω j) = Complex.exp (-((θ j : ℂ) * Complex.I)) := by
    simp only [ω, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  have hlin_c (j : Fin N) :
      ((2 : ℝ) : ℂ) *
          ((Real.cos (θ j) * x₀ + Real.sin (θ j) * x₁ : ℝ) : ℂ) =
        z * starRingEnd ℂ (ω j) + starRingEnd ℂ z * ω j := by
    have hω_re_im : ω j = ⟨Real.cos (θ j), Real.sin (θ j)⟩ := by
      simp only [ω, Complex.exp_mul_I]
      apply Complex.ext <;>
        simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im, Complex.cos_ofReal_im,
          Complex.sin_ofReal_re]
    apply Complex.ext <;>
      simp [z, hω_re_im, Complex.cos_ofReal_re, Complex.sin_ofReal_re] <;>
      ring
  have hpow_c (j : Fin N) :
      (((4 : ℝ) ^ m * (Real.cos (θ j) * x₀ + Real.sin (θ j) * x₁) ^ (2 * m) : ℝ) : ℂ) =
        ∑ r ∈ Finset.range (2 * m + 1),
          (z ^ r * starRingEnd ℂ z ^ (2 * m - r) * (((2 * m).choose r : ℕ) : ℂ)) *
            (starRingEnd ℂ (ω j) ^ r * ω j ^ (2 * m - r)) := by
    have h4 : (((4 : ℝ) ^ m * (Real.cos (θ j) * x₀ + Real.sin (θ j) * x₁) ^ (2 * m) : ℝ) : ℂ) =
        (((2 : ℝ) : ℂ) * ((Real.cos (θ j) * x₀ + Real.sin (θ j) * x₁ : ℝ) : ℂ)) ^ (2 * m) := by
      push_cast
      rw [mul_pow, pow_mul, pow_mul]
      norm_num
    rw [h4, hlin_c j, add_pow]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [mul_pow, mul_pow]
    ring
  let ζ (r : ℕ) : ℂ :=
    Complex.exp ((((2 * m : ℤ) - 2 * (r : ℤ) : ℤ) : ℂ) *
      (2 * (Real.pi : ℂ) * Complex.I / (N : ℂ)))
  have hω_pow (j : Fin N) (r : ℕ) (hr : r < 2 * m + 1) :
      starRingEnd ℂ (ω j) ^ r * ω j ^ (2 * m - r) = ζ r ^ j.1 := by
    rw [hω_conj, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add,
      ← Complex.exp_nat_mul]
    congr 1
    have hr_le : r ≤ 2 * m := by omega
    simp only [θ, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_natCast, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast,
      Nat.cast_sub hr_le, Nat.cast_mul, Nat.cast_ofNat]
    field_simp
    ring
  have hgeom (r : ℕ) (hr : r < 2 * m + 1) :
      ∑ j : Fin N, ζ r ^ j.1 = if r = m then (N : ℂ) else 0 := by
    split_ifs with hrm
    · subst hrm
      have hζm : ζ r = 1 := by
        simp [ζ]
      simp [hζm]
    · rw [Fin.sum_univ_eq_sum_range]
      have hζ_pow_N : ζ r ^ N = 1 := by
        rw [← Complex.exp_nat_mul]
        have hexp : (N : ℂ) * ((((2 * m : ℤ) - 2 * (r : ℤ) : ℤ) : ℂ) *
            (2 * (Real.pi : ℂ) * Complex.I / (N : ℂ))) =
            (((2 * m : ℤ) - 2 * (r : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          field_simp
        rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
      have hζ_ne : ζ r ≠ 1 := by
        intro h1
        rw [Complex.exp_eq_one_iff] at h1
        obtain ⟨k, hk⟩ := h1
        have hpiI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have hmul_N :
            (((2 * m : ℤ) - 2 * (r : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
              ((k * (N : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
          have hk' := congrArg (fun w : ℂ ↦ w * (N : ℂ)) hk
          have hleft :
              (((2 * m : ℤ) - 2 * (r : ℤ) : ℤ) : ℂ) *
                (2 * (Real.pi : ℂ) * Complex.I / (N : ℂ)) * (N : ℂ) =
              (((2 * m : ℤ) - 2 * (r : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
            field_simp
          rw [hleft] at hk'
          rw [hk', Int.cast_mul, Int.cast_natCast]
          ring
        have hint_c : (((2 * m : ℤ) - 2 * (r : ℤ) : ℤ) : ℂ) = ((k * (N : ℤ) : ℤ) : ℂ) :=
          mul_right_cancel₀ hpiI hmul_N
        have hint : (2 * m : ℤ) - 2 * (r : ℤ) = k * (N : ℤ) := Int.cast_injective hint_c
        have hN_int : (N : ℤ) = 2 * (m : ℤ) + 1 := by simp [N]
        rw [hN_int] at hint
        rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
        · nlinarith [show (r : ℤ) ≤ 2 * (m : ℤ) from by exact_mod_cast (show r ≤ 2 * m by omega)]
        · simp at hint
          omega
        · nlinarith [show (0 : ℤ) ≤ (r : ℤ) from Int.natCast_nonneg r]
      rw [geom_sum_eq hζ_ne, hζ_pow_N, sub_self, zero_div]
  have hsum_c :
      (((4 : ℝ) ^ m * ∑ j : Fin N, (Real.cos (θ j) * x₀ + Real.sin (θ j) * x₁) ^ (2 * m) : ℝ) : ℂ) =
        ((N : ℂ) * (((2 * m).choose m : ℕ) : ℂ)) * (((x₀ ^ 2 + x₁ ^ 2 : ℝ) : ℂ) ^ m) := by
    rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
    simp_rw [← Complex.ofReal_mul, hpow_c]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single m]
    · have hm_lt : m < 2 * m + 1 := by omega
      simp_rw [hω_pow _ m hm_lt, ← Finset.mul_sum, hgeom m hm_lt]
      simp only [↓reduceIte, show 2 * m - m = m by omega]
      have hzz : z ^ m * starRingEnd ℂ z ^ m = ((x₀ ^ 2 + x₁ ^ 2 : ℝ) : ℂ) ^ m := by
        rw [← mul_pow]
        congr 1
        apply Complex.ext <;> simp [z, sq]
        ring
      rw [hzz]
      ring
    · intro r hr hrm
      simp only [Finset.mem_range] at hr
      simp_rw [hω_pow _ r hr, ← Finset.mul_sum, hgeom r hr]
      simp [hrm]
    · intro hnot
      exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
  have hre := congrArg Complex.re hsum_c
  simp only [← Complex.ofReal_pow, Complex.ofReal_re, Complex.mul_re, Complex.natCast_re,
    Complex.natCast_im, mul_zero, sub_zero] at hre
  simpa [N, θ] using hre

/-- **Reznick-type representation of `‖x‖^{2m}` (`output.tex:243`)**: for every `m : ℕ`,
`(X₀² + X₁²)^m` is a sum of `(2m)`-th powers of `2m + 1` real linear forms. -/
theorem normSq_pow_isSumEvenPowers (m : ℕ) :
    IsSumEvenPowers 2 m (normSq (Fin 2) ℝ ^ m) := by
  cases m with
  | zero =>
    refine ⟨1, fun _ ↦ 1, fun _ ↦ ![1, 0], fun _ ↦ zero_le_one, ?_⟩
    simp
  | succ m' =>
    set m : ℕ := m' + 1
    set N : ℕ := 2 * m + 1
    have hnum_pos : (0 : ℝ) < (4 : ℝ) ^ m := by positivity
    have hden_pos : (0 : ℝ) < (N : ℝ) * (((2 * m).choose m : ℕ) : ℝ) := by
      have hc : 0 < (2 * m).choose m := Nat.choose_pos (by omega)
      positivity
    let scale : ℝ :=
      ((4 : ℝ) ^ m / ((N : ℝ) * (((2 * m).choose m : ℕ) : ℝ))) ^ ((1 : ℝ) / ((2 * m : ℕ) : ℝ))
    have hscale_pow :
        scale ^ (2 * m) = (4 : ℝ) ^ m / ((N : ℝ) * (((2 * m).choose m : ℕ) : ℝ)) := by
      have h2m_ne : ((2 * m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div_mul_cancel h2m_ne,
        Real.rpow_one]
    let c : Fin N → Fin 2 → ℝ := fun j ↦
      ![scale * Real.cos (2 * Real.pi * (j.1 : ℝ) / (N : ℝ)),
        scale * Real.sin (2 * Real.pi * (j.1 : ℝ) / (N : ℝ))]
    refine ⟨N, fun _ ↦ 1, c, fun _ ↦ zero_le_one, MvPolynomial.funext_iff.mpr fun x ↦ ?_⟩
    simp only [map_sum, map_pow, map_mul, eval_C, eval_X, one_mul, Fin.sum_univ_two, c,
      Matrix.cons_val_zero, Matrix.cons_val_one, normSq_finTwo_eq, map_add]
    have hlin (j : Fin N) :
        (scale * Real.cos (2 * Real.pi * (j.1 : ℝ) / (N : ℝ)) * x 0 +
          scale * Real.sin (2 * Real.pi * (j.1 : ℝ) / (N : ℝ)) * x 1) ^ (2 * m) =
        scale ^ (2 * m) *
          (Real.cos (2 * Real.pi * (j.1 : ℝ) / (N : ℝ)) * x 0 +
            Real.sin (2 * Real.pi * (j.1 : ℝ) / (N : ℝ)) * x 1) ^ (2 * m) := by
      rw [← mul_pow]
      congr 1
      ring
    simp_rw [hlin, ← Finset.mul_sum, hscale_pow]
    have hsum := sum_roots_unity_binomial m (x 0) (x 1)
    have hden_ne : (N : ℝ) * (((2 * m).choose m : ℕ) : ℝ) ≠ 0 := hden_pos.ne'
    calc (x 0 ^ 2 + x 1 ^ 2) ^ m
        = ((N : ℝ) * (((2 * m).choose m : ℕ) : ℝ) * (x 0 ^ 2 + x 1 ^ 2) ^ m) /
            ((N : ℝ) * (((2 * m).choose m : ℕ) : ℝ)) := by
          rw [mul_comm _ ((x 0 ^ 2 + x 1 ^ 2) ^ m), mul_div_cancel_right₀ _ hden_ne]
      _ = ((4 : ℝ) ^ m *
            ∑ j : Fin N,
              (Real.cos (2 * Real.pi * (j.1 : ℝ) / (N : ℝ)) * x 0 +
                Real.sin (2 * Real.pi * (j.1 : ℝ) / (N : ℝ)) * x 1) ^ (2 * m)) /
            ((N : ℝ) * (((2 * m).choose m : ℕ) : ℝ)) := by
          rw [hsum]
      _ = (4 : ℝ) ^ m / ((N : ℝ) * (((2 * m).choose m : ℕ) : ℝ)) *
            ∑ j : Fin N,
              (Real.cos (2 * Real.pi * (j.1 : ℝ) / (N : ℝ)) * x 0 +
                Real.sin (2 * Real.pi * (j.1 : ℝ) / (N : ℝ)) * x 1) ^ (2 * m) := by
          ring

end NormSqPowers

/-! ### 2. Nonnegative Binary Forms as Sums of Squares -/

section NonnegBinarySOS

private def IsPolySumTwoSq (P : Polynomial ℝ) : Prop :=
  ∃ g₁ g₂ : Polynomial ℝ, P = g₁ ^ 2 + g₂ ^ 2

private lemma IsPolySumTwoSq.mul {P Q : Polynomial ℝ}
    (hP : IsPolySumTwoSq P) (hQ : IsPolySumTwoSq Q) :
    IsPolySumTwoSq (P * Q) := by
  obtain ⟨g₁, g₂, rfl⟩ := hP
  obtain ⟨h₁, h₂, rfl⟩ := hQ
  refine ⟨g₁ * h₁ - g₂ * h₂, g₁ * h₂ + g₂ * h₁, ?_⟩
  ring

private lemma coeff_sq_two_mul_of_natDegree_le {g : Polynomial ℝ} {d : ℕ}
    (hg : g.natDegree ≤ d) :
    (g ^ 2).coeff (2 * d) = (g.coeff d) ^ 2 := by
  rw [sq, Polynomial.coeff_mul, Finset.sum_eq_single (d, d)]
  · ring
  · rintro ⟨a, b⟩ hab hne
    rw [Finset.mem_antidiagonal] at hab
    have hor : d < a ∨ d < b := by
      by_contra hnot
      push Not at hnot
      have ha : a = d := by omega
      have hb : b = d := by omega
      exact hne (Prod.ext ha hb)
    rcases hor with ha | hb
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hg.trans_lt ha), zero_mul]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hg.trans_lt hb), mul_zero]
  · intro hnot
    exact False.elim (hnot (Finset.mem_antidiagonal.mpr (two_mul d).symm))

private lemma natDegree_le_of_sq_add_sq {g₁ g₂ : Polynomial ℝ} {m : ℕ}
    (hdeg : (g₁ ^ 2 + g₂ ^ 2).natDegree ≤ 2 * m) :
    g₁.natDegree ≤ m ∧ g₂.natDegree ≤ m := by
  set d := max g₁.natDegree g₂.natDegree
  by_contra hnot
  have hmd : m < d := by
    simp only [d, not_and_or, not_le, lt_max_iff] at hnot ⊢
    exact hnot
  have hcoeff0 : (g₁ ^ 2 + g₂ ^ 2).coeff (2 * d) = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt (by omega))
  rw [Polynomial.coeff_add, coeff_sq_two_mul_of_natDegree_le (le_max_left _ _),
    coeff_sq_two_mul_of_natDegree_le (le_max_right _ _)] at hcoeff0
  have hg1_zero : g₁.coeff d = 0 := by nlinarith [sq_nonneg (g₁.coeff d), sq_nonneg (g₂.coeff d)]
  have hg2_zero : g₂.coeff d = 0 := by nlinarith [sq_nonneg (g₁.coeff d), sq_nonneg (g₂.coeff d)]
  rcases le_total g₁.natDegree g₂.natDegree with h12 | h21
  · have hd2 : d = g₂.natDegree := max_eq_right h12
    by_cases hg2 : g₂ = 0
    · rw [hg2, Polynomial.natDegree_zero] at hd2
      rw [hd2] at hmd
      omega
    · rw [hd2] at hg2_zero
      exact Polynomial.leadingCoeff_ne_zero.mpr hg2 hg2_zero
  · have hd1 : d = g₁.natDegree := max_eq_left h21
    by_cases hg1 : g₁ = 0
    · rw [hg1, Polynomial.natDegree_zero] at hd1
      rw [hd1] at hmd
      omega
    · rw [hd1] at hg1_zero
      exact Polynomial.leadingCoeff_ne_zero.mpr hg1 hg1_zero

private lemma nonneg_poly_isPolySumTwoSq :
    ∀ (n : ℕ) (P : Polynomial ℝ), P.natDegree ≤ n → (∀ t : ℝ, 0 ≤ P.eval t) →
      IsPolySumTwoSq P := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro P hdeg hnonneg
  by_cases hP0 : P = 0
  · exact ⟨0, 0, by simp [hP0]⟩
  by_cases hdeg0 : P.natDegree = 0
  · have hc0 : 0 ≤ P.coeff 0 := by
      have h0 := hnonneg 0
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, Polynomial.eval_C] at h0
      exact h0
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
    refine ⟨Polynomial.C (Real.sqrt (P.coeff 0)), 0, ?_⟩
    rw [sq, ← Polynomial.C_mul, Real.mul_self_sqrt hc0, sq, zero_mul, add_zero]
  have hdeg_pos : 1 ≤ P.natDegree := by omega
  let Pc : Polynomial ℂ := P.map (algebraMap ℝ ℂ)
  have hPc_deg : 1 ≤ Pc.natDegree := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective]
    exact hdeg_pos
  have hPc_ne_zero : Pc ≠ 0 := by
    intro h0
    rw [h0] at hPc_deg
    simp at hPc_deg
  have hPc_deg_ne_zero : Pc.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree hPc_ne_zero]
    exact_mod_cast (by omega : Pc.natDegree ≠ 0)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root Pc hPc_deg_ne_zero
  rw [Polynomial.IsRoot.def, Polynomial.eval_map] at hz
  by_cases hzim : z.im = 0
  · -- Real root `a = z.re`: factor out `(X - C a)^2` by sign-change argument
    let a : ℝ := z.re
    have hza : z = algebraMap ℝ ℂ a := Complex.ext rfl hzim
    have hPa : P.eval a = 0 := by
      rw [hza, ← Polynomial.aeval_def, Polynomial.aeval_algebraMap_apply] at hz
      exact Complex.ofReal_eq_zero.mp hz
    obtain ⟨Q₁, hPQ₁⟩ := Polynomial.dvd_iff_isRoot.mpr hPa
    have hQ₁a : Q₁.eval a = 0 := by
      by_contra hne
      have hcont : ContinuousAt (fun t : ℝ ↦ Q₁.eval t) a := Q₁.continuous.continuousAt
      rw [Metric.continuousAt_iff] at hcont
      obtain ⟨δ, hδ_pos, hδ⟩ := hcont (|Q₁.eval a| / 2) (by positivity)
      rcases lt_trichotomy (Q₁.eval a) 0 with hlt | heq | hgt
      · have hdist : dist (a + δ / 2) a < δ := by
          rw [Real.dist_eq, show a + δ / 2 - a = δ / 2 by ring, abs_of_pos (by positivity)]
          linarith
        have hQ_neg : Q₁.eval (a + δ / 2) < 0 := by
          have := hδ hdist
          rw [Real.dist_eq, abs_of_neg hlt] at this
          linarith [(abs_lt.mp this).2]
        have hP_neg : P.eval (a + δ / 2) < 0 := by
          rw [hPQ₁, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
            Polynomial.eval_C]
          nlinarith
        linarith [hnonneg (a + δ / 2)]
      · exact hne heq
      · have hdist : dist (a - δ / 2) a < δ := by
          rw [Real.dist_eq, show a - δ / 2 - a = -(δ / 2) by ring, abs_neg,
            abs_of_pos (by positivity)]
          linarith
        have hQ_pos : 0 < Q₁.eval (a - δ / 2) := by
          have := hδ hdist
          rw [Real.dist_eq, abs_of_pos hgt] at this
          linarith [(abs_lt.mp this).1]
        have hP_neg : P.eval (a - δ / 2) < 0 := by
          rw [hPQ₁, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
            Polynomial.eval_C]
          nlinarith
        linarith [hnonneg (a - δ / 2)]
    obtain ⟨Q₂, hQ₁Q₂⟩ := Polynomial.dvd_iff_isRoot.mpr hQ₁a
    have hPQ₂ : P = (Polynomial.X - Polynomial.C a) ^ 2 * Q₂ := by
      rw [hPQ₁, hQ₁Q₂, sq]
      ring
    have hQ₂_ne : Q₂ ≠ 0 := by
      rintro rfl
      simp [hPQ₂] at hP0
    have hQ₂_deg : Q₂.natDegree + 2 = P.natDegree := by
      rw [hPQ₂, Polynomial.natDegree_mul (pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero a))
        hQ₂_ne, Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C]
      omega
    have hQ₂_nonneg : ∀ t : ℝ, 0 ≤ Q₂.eval t := by
      intro t
      by_cases hta : t = a
      · rw [hta]
        let u : ℕ → ℝ := fun k ↦ a + 1 / ((k : ℝ) + 1)
        have hu_tendsto : Tendsto u atTop (𝓝 a) := by
          simpa [u] using
            (tendsto_const_nhds (x := a)).add tendsto_one_div_add_atTop_nhds_zero_nat
        have hQu : Tendsto (fun k ↦ Q₂.eval (u k)) atTop (𝓝 (Q₂.eval a)) :=
          Q₂.continuous.continuousAt.tendsto.comp hu_tendsto
        refine ge_of_tendsto' hQu fun k ↦ ?_
        have hne_a : u k ≠ a := by
          simp only [u, ne_eq, add_eq_left, one_div, inv_eq_zero]
          positivity
        have hsq_pos : 0 < (u k - a) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne_a)
        have hPk := hnonneg (u k)
        rw [hPQ₂, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C] at hPk
        exact nonneg_of_mul_nonneg_right hPk hsq_pos
      · have hsq_pos : 0 < (t - a) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hta)
        have hPt := hnonneg t
        rw [hPQ₂, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C] at hPt
        exact nonneg_of_mul_nonneg_right hPt hsq_pos
    have hlin_sq : IsPolySumTwoSq ((Polynomial.X - Polynomial.C a) ^ 2) :=
      ⟨Polynomial.X - Polynomial.C a, 0, by simp⟩
    rw [hPQ₂]
    exact hlin_sq.mul (ih Q₂.natDegree (by omega) Q₂ le_rfl hQ₂_nonneg)
  · -- Complex conjugate root pair `z, conj z`: divide by `q = (X - re z)^2 + (im z)^2`
    let q : Polynomial ℝ := (Polynomial.X - Polynomial.C z.re) ^ 2 + Polynomial.C (z.im ^ 2)
    have hq_exp :
        q = Polynomial.X ^ 2 + (Polynomial.C (-2 * z.re) * Polynomial.X +
          Polynomial.C (z.re ^ 2 + z.im ^ 2)) := by
      simp only [q, sq, sub_mul, mul_sub, Polynomial.C_mul, Polynomial.C_add, Polynomial.C_neg,
        Polynomial.C_ofNat]
      ring
    have hq_deg : q.natDegree = 2 := by
      rw [hq_exp]
      compute_degree!
    have hq_monic : q.Monic := by
      rw [hq_exp]
      refine Polynomial.monic_X_pow_add ?_
      compute_degree!
    have hq_ne_one : q ≠ 1 := by
      intro h1
      rw [h1, Polynomial.natDegree_one] at hq_deg
      omega
    let Q₂ := P /ₘ q
    let R := P %ₘ q
    have hdiv : R + q * Q₂ = P := Polynomial.modByMonic_add_div P q
    have hR_lt : R.natDegree < 2 :=
      hq_deg ▸ Polynomial.natDegree_modByMonic_lt P hq_monic hq_ne_one
    have hR_form : R = Polynomial.C (R.coeff 0) + Polynomial.C (R.coeff 1) * Polynomial.X := by
      ext k
      rcases k with _ | _ | k
      · simp
      · simp
      · have hgt : R.natDegree < k + 2 := by omega
        simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
    have hR_zero : R = 0 := by
      have heval_c := congrArg (Polynomial.eval₂ (algebraMap ℝ ℂ) z) hdiv
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul] at heval_c
      have hqz : Polynomial.eval₂ (algebraMap ℝ ℂ) z q = 0 := by
        simp only [q, Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_sub,
          Polynomial.eval₂_X, Polynomial.eval₂_C]
        apply Complex.ext <;> simp [sq]
      rw [hz, hqz, zero_mul, add_zero, hR_form] at heval_c
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X,
        Polynomial.eval₂_C, Complex.coe_algebraMap] at heval_c
      have him := congrArg Complex.im heval_c
      have hre := congrArg Complex.re heval_c
      simp only [Complex.zero_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, zero_add, zero_mul, add_zero] at him
      have hr1 : R.coeff 1 = 0 := (mul_eq_zero.mp him).resolve_right hzim
      simp only [hr1, Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_re,
        Complex.zero_re] at hre
      rw [hR_form, hre, hr1]
      simp
    have hPQ₂ : P = q * Q₂ := by
      simpa [R, hR_zero] using hdiv.symm
    have hQ₂_ne : Q₂ ≠ 0 := by
      intro hQ₂0
      simp [hPQ₂, hQ₂0] at hP0
    have hQ₂_deg : Q₂.natDegree + 2 = P.natDegree := by
      rw [hPQ₂, Polynomial.natDegree_mul hq_monic.ne_zero hQ₂_ne, hq_deg]
      omega
    have hQ₂_nonneg : ∀ t : ℝ, 0 ≤ Q₂.eval t := by
      intro t
      have hqt_pos : 0 < q.eval t := by
        simp only [q, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C]
        nlinarith [sq_nonneg (t - z.re), sq_pos_of_ne_zero hzim]
      have hPt := hnonneg t
      rw [hPQ₂, Polynomial.eval_mul] at hPt
      exact nonneg_of_mul_nonneg_right hPt hqt_pos
    have hq_sos : IsPolySumTwoSq q :=
      ⟨Polynomial.X - Polynomial.C z.re, Polynomial.C z.im, by simp [q, Polynomial.C_pow]⟩
    rw [hPQ₂]
    exact hq_sos.mul (ih Q₂.natDegree (by omega) Q₂ le_rfl hQ₂_nonneg)

private noncomputable def homogBinary (m : ℕ) (g : Polynomial ℝ) : MvPolynomial (Fin 2) ℝ :=
  ∑ r : Fin (m + 1), C (g.coeff r.1) * monomial (binIndex m r).1 1

private lemma homogBinary_isHomogeneous (m : ℕ) (g : Polynomial ℝ) :
    (homogBinary m g).IsHomogeneous m := by
  refine IsHomogeneous.sum _ _ _ fun r _ ↦ ?_
  simpa only [C_mul_monomial, mul_one] using isHomogeneous_monomial (g.coeff r.1) (binIndex m r).2

private lemma binIndex_add_eq {d₁ d₂ : ℕ} (r₁ : Fin (d₁ + 1)) (r₂ : Fin (d₂ + 1)) :
    (binIndex d₁ r₁).1 + (binIndex d₂ r₂).1 =
      (binIndex (d₁ + d₂) ⟨r₁.1 + r₂.1, by omega⟩).1 := by
  ext i
  fin_cases i
  · simp only [Finsupp.coe_add, Pi.add_apply, show (⟨0, by omega⟩ : Fin 2) = 0 from rfl,
      binIndex_apply_zero]
    omega
  · simp only [Finsupp.coe_add, Pi.add_apply, show (⟨1, by omega⟩ : Fin 2) = 1 from rfl,
      binIndex_apply_one]

private lemma homogBinary_sq_coeff (m : ℕ) {g : Polynomial ℝ} (hg : g.natDegree ≤ m)
    (r : Fin (2 * m + 1)) :
    ((homogBinary m g) ^ 2).coeff (binIndex (2 * m) r).1 = (g ^ 2).coeff r.1 := by
  rw [sq, homogBinary, Finset.sum_mul]
  simp_rw [Finset.mul_sum, coeff_sum]
  have hterm (a b : Fin (m + 1)) :
      ((C (g.coeff a.1) * monomial (binIndex m a).1 1) *
        (C (g.coeff b.1) * monomial (binIndex m b).1 1)).coeff (binIndex (2 * m) r).1 =
      if a.1 + b.1 = r.1 then g.coeff a.1 * g.coeff b.1 else 0 := by
    have hmul :
        (C (g.coeff a.1) * monomial (binIndex m a).1 1) *
          (C (g.coeff b.1) * monomial (binIndex m b).1 1) =
        C (g.coeff a.1 * g.coeff b.1) * monomial ((binIndex m a).1 + (binIndex m b).1) 1 := by
      calc (C (g.coeff a.1) * monomial (binIndex m a).1 1) *
            (C (g.coeff b.1) * monomial (binIndex m b).1 1)
          = (C (g.coeff a.1) * C (g.coeff b.1)) *
              (monomial (binIndex m a).1 1 * monomial (binIndex m b).1 1) := by ring
        _ = C (g.coeff a.1 * g.coeff b.1) *
              monomial ((binIndex m a).1 + (binIndex m b).1) 1 := by
            rw [map_mul, monomial_mul_monomial, mul_one]
    rw [hmul, coeff_C_mul, coeff_monomial]
    have hidx : (binIndex m a).1 + (binIndex m b).1 = (binIndex (2 * m) r).1 ↔ a.1 + b.1 = r.1 := by
      rw [binIndex_add_eq]
      constructor
      · intro h
        have h' := DFunLike.congr_fun h 1
        simp only [binIndex_apply_one] at h'
        exact h'
      · intro h
        ext i
        fin_cases i
        · simp only [show (⟨0, by omega⟩ : Fin 2) = 0 from rfl, binIndex_apply_zero]
          omega
        · simp only [show (⟨1, by omega⟩ : Fin 2) = 1 from rfl, binIndex_apply_one]
          exact h
    by_cases hab : a.1 + b.1 = r.1
    · have h' := hidx.mpr hab
      simp [hab, h']
    · have h' : ¬ ((binIndex m a).1 + (binIndex m b).1 = (binIndex (2 * m) r).1) :=
        fun h'' ↦ hab (hidx.mp h'')
      simp [hab, h']
  simp_rw [hterm]
  rw [sq, Polynomial.coeff_mul]
  let S := (Finset.antidiagonal r.1).filter (fun p : ℕ × ℕ ↦ p.1 ≤ m ∧ p.2 ≤ m)
  have hfilter :
      ∑ p ∈ Finset.antidiagonal r.1, g.coeff p.1 * g.coeff p.2 =
        ∑ p ∈ S, g.coeff p.1 * g.coeff p.2 := by
    refine (Finset.sum_filter_of_ne fun p _ hnot ↦ ?_).symm
    refine ⟨?_, ?_⟩
    · by_contra ha
      push Not at ha
      exact hnot (by rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hg.trans_lt ha), zero_mul])
    · by_contra hb
      push Not at hb
      exact hnot (by rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hg.trans_lt hb), mul_zero])
  rw [hfilter, ← Finset.sum_coe_sort S]
  let e : {p : ℕ × ℕ // p ∈ S} ≃
      {p : Fin (m + 1) × Fin (m + 1) // p.1.1 + p.2.1 = r.1} :=
    { toFun := fun ⟨⟨a, b⟩, hp⟩ ↦ by
        simp only [S, Finset.mem_filter, Finset.mem_antidiagonal] at hp
        exact ⟨⟨⟨a, Nat.lt_succ_of_le hp.2.1⟩, ⟨b, Nat.lt_succ_of_le hp.2.2⟩⟩, hp.1⟩
      invFun := fun ⟨⟨a, b⟩, hab⟩ ↦ ⟨⟨a.1, b.1⟩, by
        simp only [S, Finset.mem_filter, Finset.mem_antidiagonal]
        exact ⟨hab, Nat.le_of_lt_succ a.2, Nat.le_of_lt_succ b.2⟩⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  have hsum_lhs :
      ∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
        (if a.1 + b.1 = r.1 then g.coeff a.1 * g.coeff b.1 else 0) =
      ∑ p : {p : Fin (m + 1) × Fin (m + 1) // p.1.1 + p.2.1 = r.1},
        g.coeff p.1.1.val * g.coeff p.1.2.val := by
    rw [← Fintype.sum_prod_type (f := fun p : Fin (m + 1) × Fin (m + 1) ↦
      if p.1.1 + p.2.1 = r.1 then g.coeff p.1.val * g.coeff p.2.val else 0),
      ← Finset.sum_filter]
    exact Finset.sum_subtype
      (Finset.univ.filter (fun p : Fin (m + 1) × Fin (m + 1) ↦ p.1.1 + p.2.1 = r.1))
      (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))
      (fun p : Fin (m + 1) × Fin (m + 1) ↦ g.coeff p.1.val * g.coeff p.2.val)
  rw [hsum_lhs]
  exact (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm

/-- **Nonnegative Binary Forms Are Sums of Squares (`output.tex:319`)**: every globally
nonnegative binary form `q ∈ F(2, 2m)` is a homogeneous sum of squares of degree-`m` binary
forms. -/
theorem binaryForm_nonneg_isHomogeneousSOS {m : ℕ} {q : MvPolynomial (Fin 2) ℝ}
    (hq : q.IsHomogeneous (2 * m)) (hnonneg : ∀ x : Fin 2 → ℝ, 0 ≤ eval x q) :
    IsHomogeneousSOS 2 m q := by
  let P : Polynomial ℝ :=
    ∑ r : Fin (2 * m + 1), Polynomial.monomial r.1 (q.coeff (binIndex (2 * m) r).1)
  have hP_deg : P.natDegree ≤ 2 * m := by
    refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun r _ ↦ ?_⟩
    exact le_trans (Polynomial.natDegree_monomial_le _) (by omega)
  have hP_nonneg : ∀ t : ℝ, 0 ≤ P.eval t := by
    intro t
    have hev : P.eval t = eval ![1, t] q := by
      have hq_exp : q = ∑ r : Fin (2 * m + 1),
          C (q.coeff (binIndex (2 * m) r).1) * monomial (binIndex (2 * m) r).1 1 := by
        ext γ
        rw [coeff_sum]
        simp_rw [coeff_C_mul, coeff_monomial, mul_ite, mul_one, mul_zero]
        by_cases hγ : γ.degree = 2 * m
        · let γ' : HomIndex 2 (2 * m) := ⟨γ, hγ⟩
          let r₀ : Fin (2 * m + 1) := (binIndexEquiv (2 * m)).symm γ'
          have hr₀ : (binIndex (2 * m) r₀).1 = γ :=
            congrArg Subtype.val ((binIndexEquiv (2 * m)).apply_symm_apply γ')
          rw [Finset.sum_eq_single r₀]
          · simp [hr₀]
          · intro r _ hne
            have hne' : (binIndex (2 * m) r).1 ≠ γ := fun h ↦ by
              apply hne
              rw [← hr₀] at h
              exact (binIndexEquiv (2 * m)).injective (Subtype.ext h)
            simp [hne']
          · intro h; exact False.elim (h (Finset.mem_univ r₀))
        · have hq0 : q.coeff γ = 0 := by
            by_contra hne
            rw [Finsupp.degree_eq_weight_one] at hγ
            exact hγ (hq hne)
          rw [hq0]
          refine (Finset.sum_eq_zero fun r _ ↦ ?_).symm
          have hne : (binIndex (2 * m) r).1 ≠ γ := fun h ↦ hγ (h ▸ (binIndex (2 * m) r).2)
          simp [hne]
      conv_rhs => rw [hq_exp]
      change Polynomial.evalRingHom t P = _
      simp only [P, map_sum, Polynomial.coe_evalRingHom, Polynomial.eval_monomial, map_mul,
        eval_C, eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two,
        binIndex_apply_zero, binIndex_apply_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        one_pow, mul_one, mul_comm]
    rw [hev]
    exact hnonneg ![1, t]
  obtain ⟨g₁, g₂, hP_eq⟩ := nonneg_poly_isPolySumTwoSq (2 * m) P hP_deg hP_nonneg
  have hg_deg := natDegree_le_of_sq_add_sq (hP_eq ▸ hP_deg)
  refine ⟨2, ![homogBinary m g₁, homogBinary m g₂], fun j ↦ ?_, ?_⟩
  · fin_cases j <;> exact homogBinary_isHomogeneous m _
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ext γ
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    by_cases hγ : γ.degree = 2 * m
    · let γ' : HomIndex 2 (2 * m) := ⟨γ, hγ⟩
      let r : Fin (2 * m + 1) := (binIndexEquiv (2 * m)).symm γ'
      have hr : (binIndex (2 * m) r).1 = γ :=
        congrArg Subtype.val ((binIndexEquiv (2 * m)).apply_symm_apply γ')
      rw [← hr, homogBinary_sq_coeff m hg_deg.1 r, homogBinary_sq_coeff m hg_deg.2 r,
        ← Polynomial.coeff_add, ← hP_eq]
      dsimp only [P]
      rw [← Polynomial.lcoeff_apply, map_sum]
      simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
      rw [Finset.sum_eq_single r]
      · simp
      · intro s _ hne
        have hs : s.1 ≠ r.1 := Fin.val_ne_of_ne hne
        simp [hs]
      · intro h; exact False.elim (h (Finset.mem_univ r))
    · have hq0 : q.coeff γ = 0 := by
        by_contra hne
        rw [Finsupp.degree_eq_weight_one] at hγ
        exact hγ (hq hne)
      have hh1 : ((homogBinary m g₁) ^ 2).IsHomogeneous (2 * m) := by
        simpa [mul_comm m 2] using (homogBinary_isHomogeneous m g₁).pow 2
      have hh2 : ((homogBinary m g₂) ^ 2).IsHomogeneous (2 * m) := by
        simpa [mul_comm m 2] using (homogBinary_isHomogeneous m g₂).pow 2
      have hc1 : ((homogBinary m g₁) ^ 2).coeff γ = 0 := by
        by_contra hne
        rw [Finsupp.degree_eq_weight_one] at hγ
        exact hγ (hh1 hne)
      have hc2 : ((homogBinary m g₂) ^ 2).coeff γ = 0 := by
        by_contra hne
        rw [Finsupp.degree_eq_weight_one] at hγ
        exact hγ (hh2 hne)
      rw [hq0, hc1, hc2, add_zero]

end NonnegBinarySOS

/-! ### 3. Main Theorem and Harmonic-Support Corollary -/

section MainTheorems

private lemma eval_nonneg_of_isSumSq {f : MvPolynomial (Fin 2) ℝ} (hf : IsSumSq f)
    (y : Fin 2 → ℝ) : 0 ≤ eval y f := by
  induction hf with
  | zero => simp
  | sq_add a b ih =>
    rw [map_add, map_mul, ← sq]
    exact add_nonneg (sq_nonneg _) ih

private lemma nonneg_right_factor_of_isSumSq {q₁ q₂ : MvPolynomial (Fin 2) ℝ}
    (hq₁_ne : q₁ ≠ 0) (hq₁_nonneg : ∀ x : Fin 2 → ℝ, 0 ≤ eval x q₁)
    (hsq : IsSumSq (q₁ * q₂)) :
    ∀ x : Fin 2 → ℝ, 0 ≤ eval x q₂ := by
  have hp_nonneg : ∀ y : Fin 2 → ℝ, 0 ≤ eval y (q₁ * q₂) := eval_nonneg_of_isSumSq hsq
  have hex₀ : ∃ x₀ : Fin 2 → ℝ, 0 < eval x₀ q₁ := by
    by_contra hnot
    push Not at hnot
    exact hq₁_ne (MvPolynomial.funext_iff.mpr fun y ↦ le_antisymm (hnot y) (hq₁_nonneg y))
  obtain ⟨x₀, hx₀⟩ := hex₀
  intro x
  let lineMap : MvPolynomial (Fin 2) ℝ →+* Polynomial ℝ :=
    MvPolynomial.eval₂Hom Polynomial.C fun i : Fin 2 ↦
      Polynomial.C (x i) + Polynomial.C (x₀ i - x i) * Polynomial.X
  let P₁ : Polynomial ℝ := lineMap q₁
  let P₂ : Polynomial ℝ := lineMap q₂
  have hline_eval (f : MvPolynomial (Fin 2) ℝ) (t : ℝ) :
      (lineMap f).eval t = eval (fun i ↦ x i + t * (x₀ i - x i)) f := by
    induction f using MvPolynomial.induction_on' with
    | monomial γ c =>
      simp only [lineMap, eval₂Hom_monomial, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
        eval_monomial, Finsupp.prod, mul_comm t]
    | add f g ihf ihg =>
      simp only [map_add, Polynomial.eval_add, ihf, ihg]
  have hP₁_ne : P₁ ≠ 0 := by
    intro h0
    have h1' := hline_eval q₁ 1
    simp [P₁, h0] at h1'
    linarith
  let u : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hu_inj : Function.Injective u := by
    intro a b hab
    simp only [u, one_div, _root_.inv_inj] at hab
    exact Nat.cast_injective (add_right_cancel hab)
  have hfin : Set.Finite {k : ℕ | P₁.eval (u k) = 0} := by
    refine (P₁.roots.toFinset.finite_toSet.preimage hu_inj.injOn).subset fun k hk ↦ ?_
    have hk' : P₁.eval (u k) = 0 := hk
    simp only [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP₁_ne,
      Polynomial.IsRoot.def]
    exact hk'
  obtain ⟨N, hN⟩ := hfin.bddAbove
  have hu_tendsto : Tendsto u atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hP₂_tendsto : Tendsto (fun k ↦ P₂.eval (u k)) atTop (𝓝 (P₂.eval 0)) :=
    P₂.continuous.continuousAt.tendsto.comp hu_tendsto
  have hP₂_0 : 0 ≤ P₂.eval 0 := by
    refine ge_of_tendsto hP₂_tendsto ?_
    rw [eventually_atTop]
    refine ⟨N + 1, fun k hk ↦ ?_⟩
    have hne : P₁.eval (u k) ≠ 0 := fun h0 ↦ by
      have hle := hN h0
      omega
    have hpos : 0 < P₁.eval (u k) :=
      lt_of_le_of_ne (by rw [hline_eval]; exact hq₁_nonneg _) hne.symm
    have hprod : 0 ≤ P₁.eval (u k) * P₂.eval (u k) := by
      rw [hline_eval, hline_eval, ← map_mul]
      exact hp_nonneg _
    exact nonneg_of_mul_nonneg_right hprod hpos
  have h0_eval := hline_eval q₂ 0
  change P₂.eval 0 = eval (fun i ↦ x i + 0 * (x₀ i - x i)) q₂ at h0_eval
  simp only [zero_mul, add_zero] at h0_eval
  linarith

private lemma IsSumEvenPowers.nonneg {n d : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : IsSumEvenPowers n d p) (x : Fin n → ℝ) :
    0 ≤ eval x p := by
  obtain ⟨_, w, c, hw, rfl⟩ := hp
  simp only [map_sum, map_mul, map_pow, eval_C]
  refine Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw k) ?_
  rw [two_mul, pow_add, ← sq]
  exact sq_nonneg _

/-- **Main Structure Theorem (Theorem 1, `output.tex:238-241`)**: let `p = q₁ * q₂` be a
sum of squares where `q₁ ∈ F(2, 2d₁)` is a sum of `(2d₁)`-th powers of real linear forms and
`q₂ ∈ F(2, 2d₂)`. Then there exists a positive semidefinite Gram matrix `Q` of `p`
(`homGramPoly Q = p`) satisfying `𝒯_{d₁ + d₂}^{d₂ + 1}(Q) = 0`, so `Q` is supported only on the
`d₂ + 1` irreducible `SL(2)` components
`F(2, 2(d₁ + d₂)) ⊕ F(2, 2(d₁ + d₂) - 4) ⊕ ⋯ ⊕ F(2, 2(d₁ - d₂))` (truncated at `F(2, 0)` or
`F(2, 2)` when `d₂ > d₁`). -/
theorem thm_main_gram_structure {d₁ d₂ : ℕ} {q₁ q₂ : MvPolynomial (Fin 2) ℝ}
    (hq₁ : IsSumEvenPowers 2 d₁ q₁) (hq₂ : q₂.IsHomogeneous (2 * d₂))
    (hsq : IsSumSq (q₁ * q₂)) :
    ∃ Q : Matrix (HomIndex 2 (d₁ + d₂)) (HomIndex 2 (d₁ + d₂)) ℝ,
      Q.PosSemidef ∧
      homGramPoly Q = q₁ * q₂ ∧
      iterMatrixTransvectant (d₁ + d₂) (d₂ + 1) Q = 0 := by
  by_cases hq₁_zero : q₁ = 0
  · subst hq₁_zero
    refine ⟨0, PosSemidef.zero, by simp, map_zero _⟩
  · have hq₂_nonneg : ∀ x : Fin 2 → ℝ, 0 ≤ eval x q₂ :=
      nonneg_right_factor_of_isSumSq hq₁_zero hq₁.nonneg hsq
    have hq₂_sos : IsHomogeneousSOS 2 d₂ q₂ :=
      binaryForm_nonneg_isHomogeneousSOS hq₂ hq₂_nonneg
    obtain ⟨M, hM_psd, hM_gram⟩ := isHomogeneousSOS_iff_exists_posSemidef.mp hq₂_sos
    have hM_symm : M.IsSymm := by
      ext i j
      have := congrFun (congrFun hM_psd.isHermitian i) j
      simpa only [transpose_apply, conjTranspose_apply, star_trivial] using this
    let G₁ := canonicalGramUnscaled 2 d₁ q₁
    have hG₁_psd : G₁.PosSemidef := posSemidef_canonicalGramUnscaled_of_isSumEvenPowers hq₁
    have hG₁_gram : homGramPoly G₁ = q₁ := homGramPoly_canonicalGramUnscaled hq₁.isHomogeneous
    refine ⟨symTensorProd G₁ M, posSemidef_symTensorProd hG₁_psd hM_psd, ?_, ?_⟩
    · rw [homGramPoly_symTensorProd, hG₁_gram, hM_gram]
    · exact iterMatrixTransvectant_canonicalGram_symTensorProd hq₁.isHomogeneous hM_symm

private lemma mem_iSup_harmonicComponentSpace_factor {d k : ℕ} (hk : k ≤ d)
    {p : MvPolynomial (Fin 2) ℝ}
    (hp : p ∈ ⨆ j ≤ k, harmonicComponentSpace 2 d j) :
    ∃ q₂ : MvPolynomial (Fin 2) ℝ,
      q₂.IsHomogeneous (2 * k) ∧ p = normSq (Fin 2) ℝ ^ (d - k) * q₂ := by
  let W : Submodule ℝ (MvPolynomial (Fin 2) ℝ) :=
    { carrier := {f | ∃ q₂ : MvPolynomial (Fin 2) ℝ,
        q₂.IsHomogeneous (2 * k) ∧ f = normSq (Fin 2) ℝ ^ (d - k) * q₂}
      zero_mem' := ⟨0, isHomogeneous_zero (Fin 2) ℝ (2 * k), by simp⟩
      add_mem' := by
        rintro _ _ ⟨q_a, hqa, rfl⟩ ⟨q_b, hqb, rfl⟩
        exact ⟨q_a + q_b, hqa.add hqb, by ring⟩
      smul_mem' := by
        rintro c _ ⟨q_a, hqa, rfl⟩
        refine ⟨c • q_a, ?_, ?_⟩
        · rw [Algebra.smul_def, ← C_eq_algebraMap, ← zero_add (2 * k)]
          exact (isHomogeneous_C (Fin 2) c).mul hqa
        · rw [Algebra.smul_def, Algebra.smul_def]
          ring }
  have hle : (⨆ j ≤ k, harmonicComponentSpace 2 d j) ≤ W := by
    refine iSup₂_le fun j hjk ↦ ?_
    rintro _ ⟨h, hh, rfl⟩
    simp only [LinearMap.mulLeft_apply, W, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
    have hh_hom : h.IsHomogeneous (2 * j) := (mem_harmonicSubmodule_iff.mp hh).1
    have hnsq_hom : (normSq (Fin 2) ℝ ^ (k - j)).IsHomogeneous (2 * (k - j)) := by
      simpa [two_mul] using (isHomogeneous_normSq (Fin 2) ℝ).pow (k - j)
    refine ⟨h * normSq (Fin 2) ℝ ^ (k - j), ?_, ?_⟩
    · have hdeg : 2 * j + 2 * (k - j) = 2 * k := by omega
      rw [← hdeg]
      exact hh_hom.mul hnsq_hom
    · have hexp : d - j = (d - k) + (k - j) := by omega
      rw [hexp, pow_add]
      ring
  exact hle hp

/-- **Main Harmonic-Support Corollary (Corollary 1, `output.tex:244-247`)**: suppose
`p ∈ H_{2, 0} ‖x‖^{2d} ⊕ H_{2, 2} ‖x‖^{2d - 2} ⊕ ⋯ ⊕ H_{2, 2k} ‖x‖^{2(d - k)} ⊆ F(2, 2d)`
(`k ≤ d`) is a sum of squares. Then there exists a positive semidefinite Gram matrix `Q` of `p`
(`homGramPoly Q = p`) satisfying `𝒯_d^{k + 1}(Q) = 0`, so `Q` is supported only on the `k + 1`
components `F(2, 2d) ⊕ F(2, 2d - 4) ⊕ ⋯ ⊕ F(2, 2d - 4k)` (truncated at `F(2, 0)` or `F(2, 2)`
when `2k > d`). -/
theorem cor_main_harmonic_support_gram_structure {d k : ℕ} (hk : k ≤ d)
    {p : MvPolynomial (Fin 2) ℝ}
    (hp : p ∈ ⨆ j ≤ k, harmonicComponentSpace 2 d j)
    (hsq : IsSumSq p) :
    ∃ Q : Matrix (HomIndex 2 d) (HomIndex 2 d) ℝ,
      Q.PosSemidef ∧
      homGramPoly Q = p ∧
      iterMatrixTransvectant d (k + 1) Q = 0 := by
  obtain ⟨q₂, hq₂, hp_fac⟩ := mem_iSup_harmonicComponentSpace_factor hk hp
  rw [hp_fac] at hsq
  obtain ⟨Q', hQ'_psd, hQ'_gram, hQ'_trans⟩ :=
    thm_main_gram_structure (normSq_pow_isSumEvenPowers (d - k)) hq₂ hsq
  have hdk : d - k + k = d := Nat.sub_add_cancel hk
  rw [← hdk]
  exact ⟨Q', hQ'_psd, hp_fac ▸ hQ'_gram, hQ'_trans⟩

end MainTheorems

end Papers.arxiv_2407_20200
