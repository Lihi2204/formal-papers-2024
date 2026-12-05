module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. N. Makarov, K. A. Makarova, "Linearly
   coupled quantum harmonic oscillators and their quantum entanglement", arXiv:2402.00806 (v1),
   https://arxiv.org/abs/2402.00806. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_00806.JacobiSU2
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import PaperLib.Analysis.SpecialFunctions.Racah
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import PaperLib.Analysis.SpecialFunctions.CentralBinom

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hypergeometric Representations, Extremal Bounds, and Asymptotics of Schmidt Parameters

Formalizes Section 3 Eqs. (8)-(10) of Makarov and Makarova (`arXiv:2402.00806` v1) under standard
Lean axioms:

1. **Eq. (8) `₂F₁` formula and symmetries**: exact binomial-sum and Gaussian hypergeometric `₂F₁`
   formulas for `K(|s⟩, |0⟩)` and `K(|0⟩, |s⟩)`, together with swap and reflection symmetries.
2. **Global maximum at `R = 1 / 2` and Eq. (9)**: discrete Fourier Parseval identity over
   `(s + 1)`-th roots of unity proving `K(|s⟩, |0⟩)(R) ≤ K(|s⟩, |0⟩)(1 / 2)` for all `R ∈ [0, 1]`,
   exact evaluation `2 ^ (2 * s) * (s!)^2 / (2 * s)! = (centralBinomHalf s)⁻¹`, Stirling
   asymptotic `K_max ~ √(π * s)`, and divergence to `+∞`.
3. **Eq. (10) Holland–Burnett `(s, s)` at `R = 1 / 2`, `Θ(s / ln s)` bounds, and erratum**:
   exact `₄F₃(1)` formula valid for all `s : ℕ`, explicit two-sided bounds
   `s / (2 + ln s) ≤ K(|s⟩, |s⟩)(1 / 2) ≤ 8 * s / ln s` for `s ≥ 2`, divergence to `+∞`, and
   refutation of the claimed large-`s` asymptotic `K ~ s ^ 0.897`.
-/

public section
noncomputable section
namespace Papers.arxiv_2402_00806

open Filter Finset
open scoped Asymptotics Topology Nat

/-! ## 1. Symmetries, Positivity, and Eq. (8) Hypergeometric Formula -/

private lemma sum_schmidtMode_sq_pos (s₁ s₂ : ℕ) {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R ≤ 1) :
    0 < ∑ n ∈ range (s₁ + s₂ + 1), schmidtMode s₁ s₂ n R ^ 2 := by
  have hsum : ∑ n ∈ range (s₁ + s₂ + 1), schmidtMode s₁ s₂ n R = 1 :=
    sum_schmidtMode_eq_one s₁ s₂ hR0 hR1
  have hnonneg : ∀ n ∈ range (s₁ + s₂ + 1), 0 ≤ schmidtMode s₁ s₂ n R ^ 2 := fun n _ ↦ sq_nonneg _
  refine lt_of_le_of_ne (sum_nonneg hnonneg) fun hzero ↦ ?_
  have hzero' := (sum_eq_zero_iff_of_nonneg hnonneg).mp hzero.symm
  have hall : ∑ n ∈ range (s₁ + s₂ + 1), schmidtMode s₁ s₂ n R = 0 :=
    sum_eq_zero fun n hn ↦ sq_eq_zero_iff.mp (hzero' n hn)
  linarith

/-- The Schmidt parameter `K(R)` is strictly positive for all `R ∈ [0, 1]`. -/
theorem schmidtParam_pos (s₁ s₂ : ℕ) {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R ≤ 1) :
    0 < schmidtParam s₁ s₂ R := by
  rw [schmidtParam_apply]
  exact inv_pos.mpr (sum_schmidtMode_sq_pos s₁ s₂ hR0 hR1)

/-- Special case of occupation swap: `K(|0⟩, |s⟩) = K(|s⟩, |0⟩)` for all `R`. -/
theorem schmidtParam_zero_s_eq_s_zero (s : ℕ) (R : ℝ) :
    schmidtParam 0 s R = schmidtParam s 0 R := by
  rw [schmidtParam_apply, schmidtParam_apply, zero_add, add_zero]; congr 1
  rw [← sum_range_reflect (fun n ↦ schmidtMode 0 s n R ^ 2) (s + 1)]
  refine sum_congr rfl fun n hn ↦ ?_
  have hle : n ≤ 0 + s := by rw [zero_add]; exact Nat.lt_succ_iff.mp (mem_range.mp hn)
  rw [show s + 1 - 1 - n = 0 + s - n by omega, schmidtMode_swap 0 s hle R]

private lemma sum_schmidtMode_s_zero_sq (s : ℕ) {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R ≤ 1) :
    ∑ n ∈ range (s + 1), schmidtMode s 0 n R ^ 2 =
      ∑ n ∈ range (s + 1), (s.choose n : ℝ) ^ 2 * (1 - R) ^ (2 * n) * R ^ (2 * (s - n)) := by
  refine sum_congr rfl fun n hn ↦ ?_
  have hns : n ≤ s := Nat.lt_succ_iff.mp (mem_range.mp hn)
  rw [schmidtMode_s_zero s hns hR0 hR1, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm n 2,
    mul_comm (s - n) 2]

/-- Pole-free binomial sum formula for `K(|s⟩, |0⟩)` valid on `[0, 1]`. -/
theorem schmidtParam_s_zero_eq_sum (s : ℕ) {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R ≤ 1) :
    schmidtParam s 0 R =
      (∑ k ∈ range (s + 1), (s.choose k : ℝ) ^ 2 * R ^ (2 * k) * (1 - R) ^ (2 * (s - k)))⁻¹ := by
  rw [schmidtParam_apply, add_zero, sum_schmidtMode_s_zero_sq s hR0 hR1]
  rw [← sum_range_reflect
    (fun k ↦ (s.choose k : ℝ) ^ 2 * R ^ (2 * k) * (1 - R) ^ (2 * (s - k))) (s + 1)]
  congr 1; refine sum_congr rfl fun n hn ↦ ?_
  have hns : n ≤ s := Nat.lt_succ_iff.mp (mem_range.mp hn)
  rw [show s + 1 - 1 - n = s - n by omega, Nat.choose_symm hns, Nat.sub_sub_self hns]
  ring

/-- Eq. (8): Gaussian hypergeometric `₂F₁` formula for `K(|s⟩, |0⟩)` on `R ∈ [0, 1)`. -/
theorem schmidtParam_s_zero_eq_hypergeometric (s : ℕ) {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) :
    schmidtParam s 0 R =
      ((1 - R) ^ (2 * s) *
        ordinaryHypergeometric (-(s : ℝ)) (-(s : ℝ)) (1 : ℝ) ((R / (1 - R)) ^ 2))⁻¹ := by
  rw [schmidtParam_s_zero_eq_sum s hR0 hR1.le, ordinaryHypergeometric_eq_tsum]; dsimp only
  have htail : ∀ k : ℕ, k ∉ range (s + 1) →
      ((k !⁻¹ : ℝ) * (ascPochhammer ℝ k).eval (-(s : ℝ)) *
        (ascPochhammer ℝ k).eval (-(s : ℝ)) * ((ascPochhammer ℝ k).eval (1 : ℝ))⁻¹) •
          ((R / (1 - R)) ^ 2) ^ k = 0 := fun k hk ↦ by
    have hlt : s < k := Nat.lt_of_not_ge fun hle ↦ hk (mem_range.mpr (Nat.lt_succ_of_le hle))
    rw [(ascPochhammer_eval_eq_zero_iff k (-(s : ℝ))).mpr ⟨s, hlt, by rw [neg_neg]⟩]
    simp only [mul_zero, zero_mul, zero_smul]
  rw [tsum_eq_sum htail, mul_sum]
  have h1R : 1 - R ≠ 0 := sub_ne_zero.mpr hR1.ne'
  congr 1; refine sum_congr rfl fun k hk ↦ ?_
  have hks : k ≤ s := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [smul_eq_mul, ascPochhammer_eval_one, ← pow_mul, div_pow]
  have hpoch : (k !⁻¹ : ℝ) * (ascPochhammer ℝ k).eval (-(s : ℝ)) *
      (ascPochhammer ℝ k).eval (-(s : ℝ)) * (k ! : ℝ)⁻¹ = (s.choose k : ℝ) ^ 2 := by
    have h := Hypergeometric.ascPochhammer_eval_neg_natCast_div_factorial (K := ℝ) s k
    calc (k !⁻¹ : ℝ) * (ascPochhammer ℝ k).eval (-(s : ℝ)) *
          (ascPochhammer ℝ k).eval (-(s : ℝ)) * (k ! : ℝ)⁻¹
        = ((ascPochhammer ℝ k).eval (-(s : ℝ)) / (k ! : ℝ)) ^ 2 := by ring
      _ = ((-1 : ℝ) ^ k * (s.choose k : ℝ)) ^ 2 := by rw [h]
      _ = (s.choose k : ℝ) ^ 2 := by
        rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [← mul_assoc _ _ (R ^ (2 * k) / (1 - R) ^ (2 * k)), hpoch]
  rw [show 2 * s = 2 * (s - k) + 2 * k by omega, pow_add]
  field_simp [pow_ne_zero (2 * k) h1R]

/-- Eq. (8) for the swapped initial state `(|0⟩, |s⟩)` on `R ∈ [0, 1)`. -/
theorem schmidtParam_zero_s_eq_hypergeometric (s : ℕ) {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) :
    schmidtParam 0 s R =
      ((1 - R) ^ (2 * s) *
        ordinaryHypergeometric (-(s : ℝ)) (-(s : ℝ)) (1 : ℝ) ((R / (1 - R)) ^ 2))⁻¹ := by
  rw [schmidtParam_zero_s_eq_s_zero, schmidtParam_s_zero_eq_hypergeometric s hR0 hR1]

/-! ## 2. Discrete Fourier Parseval Identity, Global Maximum at `R = 1 / 2`, and Eq. (9) -/

private lemma normSq_add_mul_cexp (R θ : ℝ) :
    ‖(R : ℂ) + ((1 - R : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 =
      1 - 4 * R * (1 - R) * Real.sin (θ / 2) ^ 2 := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hsplit : (R : ℂ) + ((1 - R : ℝ) : ℂ) * ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) =
      ((R + (1 - R) * Real.cos θ : ℝ) : ℂ) + (((1 - R) * Real.sin θ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hsplit, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    conv_lhs => rw [show θ = 2 * (θ / 2) by ring, Real.cos_two_mul]
    linear_combination 2 * Real.sin_sq_add_cos_sq (θ / 2)
  linear_combination (1 - R) ^ 2 * Real.sin_sq_add_cos_sq θ + 2 * R * (1 - R) * hcos

private lemma rootOfUnity_orthog (N : ℕ) {n k : ℕ} (hn : n < N) (hk : k < N) :
    ∑ m ∈ range N,
      (Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / (N : ℂ)) *
        (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ)))⁻¹) ^ m =
      if n = k then (N : ℂ) else 0 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let r : ℂ := Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / (N : ℂ)) *
    (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ)))⁻¹
  change ∑ m ∈ range N, r ^ m = _
  have hr_eq : r = Complex.exp ((((2 * Real.pi * ((n : ℝ) - (k : ℝ)) / (N : ℝ)) : ℝ) : ℂ) *
      Complex.I) := by
    dsimp [r]; rw [← Complex.exp_neg, ← Complex.exp_add]; congr 1
    push_cast; field_simp [hNC]; ring
  by_cases hnk : n = k
  · subst hnk
    have hr1 : r = 1 := by rw [hr_eq, sub_self, mul_zero, zero_div, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    simp only [hr1, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnk]
    have hrN : r ^ N = 1 := by
      rw [hr_eq, ← Complex.exp_nat_mul]
      have harg : (N : ℂ) * ((((2 * Real.pi * ((n : ℝ) - (k : ℝ)) / (N : ℝ)) : ℝ) : ℂ) *
          Complex.I) = (((n : ℤ) - (k : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hNC]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have hcos : Real.cos (2 * Real.pi * ((n : ℝ) - (k : ℝ)) / (N : ℝ)) ≠ 1 := by
      have h1 : -(2 * Real.pi) < 2 * Real.pi * ((n : ℝ) - (k : ℝ)) / (N : ℝ) := by
        rw [lt_div_iff₀ (by positivity)]
        have hlt : -((N : ℝ)) < (n : ℝ) - (k : ℝ) := by
          have : (k : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hk
          have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          linarith
        nlinarith [Real.pi_pos]
      have h2 : 2 * Real.pi * ((n : ℝ) - (k : ℝ)) / (N : ℝ) < 2 * Real.pi := by
        rw [div_lt_iff₀ (by positivity)]
        have hlt : (n : ℝ) - (k : ℝ) < (N : ℝ) := by
          have : (n : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hn
          have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          linarith
        nlinarith [Real.pi_pos]
      intro hc
      have hz := (Real.cos_eq_one_iff_of_lt_of_lt h1 h2).mp hc
      have hnkR : (n : ℝ) - (k : ℝ) = 0 := by
        have hnum := (div_eq_zero_iff.mp hz).resolve_right hN
        rcases mul_eq_zero.mp hnum with hpi | hdiff
        · exact absurd hpi (by positivity)
        · exact hdiff
      exact hnk (Nat.cast_injective (sub_eq_zero.mp hnkR))
    have hr_ne : r ≠ 1 := by
      intro hr1
      have hre := congrArg Complex.re (hr_eq.symm.trans hr1)
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at hre
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero,
        Complex.one_re] at hre
      exact hcos hre
    have hmul := geom_sum_mul r N
    rw [hrN, sub_self] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hr_ne)

/-- Discrete Fourier Parseval identity over `(s + 1)`-th roots of unity for the squared binomial
distribution `(C(s, n) (1 - R)^n R^(s - n))^2`. -/
theorem sum_choose_sq_mul_pow_eq_trig (s : ℕ) (R : ℝ) :
    ∑ n ∈ range (s + 1), (s.choose n : ℝ) ^ 2 * (1 - R) ^ (2 * n) * R ^ (2 * (s - n)) =
      ((s + 1 : ℝ)⁻¹) *
        ∑ m ∈ range (s + 1),
          (1 - 4 * R * (1 - R) * Real.sin (Real.pi * m / (s + 1)) ^ 2) ^ s := by
  let N := s + 1
  have hN_pos : (0 : ℝ) < N := by positivity
  let ζ : ℕ → ℂ := fun m ↦ Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (N : ℂ))
  let a : ℕ → ℝ := fun n ↦ (s.choose n : ℝ) * (1 - R) ^ n * R ^ (s - n)
  have hLHS_eq : ((N : ℝ) * ∑ n ∈ range N, a n ^ 2 : ℝ) =
      ∑ m ∈ range N, (1 - 4 * R * (1 - R) * Real.sin (Real.pi * m / (s + 1)) ^ 2) ^ s := by
    have hC : (((N : ℝ) * ∑ n ∈ range N, a n ^ 2 : ℝ) : ℂ) =
        ((∑ m ∈ range N,
          (1 - 4 * R * (1 - R) * Real.sin (Real.pi * m / (s + 1)) ^ 2) ^ s : ℝ) : ℂ) := by
      have hterm : ∀ m ∈ range N,
          (((1 - 4 * R * (1 - R) * Real.sin (Real.pi * m / (s + 1)) ^ 2) ^ s : ℝ) : ℂ) =
            (‖∑ n ∈ range N, (a n : ℂ) * ζ m ^ n‖ ^ 2 : ℂ) := fun m _ ↦ by
        have hbinom : (((1 - R : ℝ) : ℂ) * ζ m + (R : ℂ)) ^ s =
            ∑ n ∈ range N, (a n : ℂ) * ζ m ^ n := by
          rw [add_pow]
          refine sum_congr rfl fun n _ ↦ ?_
          dsimp [a]; rw [mul_pow]; push_cast; ring
        have hnorm : (1 - 4 * R * (1 - R) * Real.sin (Real.pi * m / (s + 1)) ^ 2) ^ s =
            ‖(((1 - R : ℝ) : ℂ) * ζ m + (R : ℂ)) ^ s‖ ^ 2 := by
          rw [norm_pow, ← pow_mul, mul_comm s 2, pow_mul]; congr 1
          have hexp : ζ m =
              Complex.exp (((2 * Real.pi * (m : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) := by
            dsimp [ζ]; congr 1; push_cast; ring
          have hadd : ((1 - R : ℝ) : ℂ) * ζ m + (R : ℂ) =
              (R : ℂ) + ((1 - R : ℝ) : ℂ) *
                Complex.exp (((2 * Real.pi * (m : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) := by
            rw [hexp, add_comm]
          rw [hadd, normSq_add_mul_cexp,
            show 2 * Real.pi * (m : ℝ) / (N : ℝ) / 2 = Real.pi * (m : ℝ) / (s + 1 : ℝ) by
              dsimp [N]; push_cast; ring]
        rw [hnorm, hbinom, Complex.ofReal_pow]
      rw [Complex.ofReal_sum, sum_congr rfl hterm]
      have hstar : ∀ n m : ℕ, star (ζ m ^ n) =
          ((Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / (N : ℂ)))⁻¹) ^ m := fun n m ↦ by
        rw [Complex.star_def, map_pow]; dsimp [ζ]
        rw [← Complex.exp_conj, ← Complex.exp_nat_mul, ← Complex.exp_neg, ← Complex.exp_nat_mul]
        congr 1
        simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
          Complex.conj_natCast]
        ring
      have hζpow : ∀ n m : ℕ, ζ m ^ n =
          Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / (N : ℂ)) ^ m := fun n m ↦ by
        dsimp [ζ]; rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]; congr 1; ring
      have hsum_m : ∀ m ∈ range N, (‖∑ n ∈ range N, (a n : ℂ) * ζ m ^ n‖ ^ 2 : ℂ) =
          ∑ n ∈ range N, ∑ k ∈ range N, ((a n * a k : ℝ) : ℂ) *
            (Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / (N : ℂ)) *
              (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ)))⁻¹) ^ m := fun m _ ↦ by
        rw [← Complex.mul_conj', ← Complex.star_def, star_sum]
        simp_rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, hstar,
          hζpow, sum_mul, mul_sum]
        refine sum_congr rfl fun n _ ↦ sum_congr rfl fun k _ ↦ ?_
        rw [mul_pow, Complex.ofReal_mul (a n) (a k)]; ring
      rw [sum_congr rfl hsum_m, sum_comm]
      have hswap : ∀ n : ℕ,
          (∑ m ∈ range N, ∑ k ∈ range N, ((a n * a k : ℝ) : ℂ) *
            (Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / (N : ℂ)) *
              (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ)))⁻¹) ^ m) =
          ∑ k ∈ range N, ((a n * a k : ℝ) : ℂ) * ∑ m ∈ range N,
            (Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / (N : ℂ)) *
              (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ)))⁻¹) ^ m := fun n ↦ by
        rw [sum_comm]; refine sum_congr rfl fun k _ ↦ ?_; rw [mul_sum]
      simp_rw [hswap]
      push_cast; rw [mul_sum]; refine sum_congr rfl fun n hn ↦ ?_
      have hn' := mem_range.mp hn
      rw [sum_eq_single n (fun k hk hkn ↦ by
          rw [rootOfUnity_orthog N hn' (mem_range.mp hk),
            ite_eq_right_iff.mpr fun h ↦ absurd h.symm hkn, mul_zero])
        (fun h ↦ absurd hn h), rootOfUnity_orthog N hn' hn',
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      ring
    exact Complex.ofReal_injective hC
  have ha_sq : ∑ n ∈ range (s + 1), a n ^ 2 =
      ∑ n ∈ range (s + 1), (s.choose n : ℝ) ^ 2 * (1 - R) ^ (2 * n) * R ^ (2 * (s - n)) := by
    refine sum_congr rfl fun n _ ↦ ?_
    dsimp [a]; rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm n 2, mul_comm (s - n) 2]
  rw [← ha_sq, ← hLHS_eq, show (N : ℝ) = (s + 1 : ℝ) by dsimp [N]; push_cast; ring,
    inv_mul_cancel_left₀ (by positivity)]

/-- Global maximum of `K(|s⟩, |0⟩)` over `R ∈ [0, 1]` is attained at `R = 1 / 2`. -/
theorem schmidtParam_s_zero_le_half (s : ℕ) {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R ≤ 1) :
    schmidtParam s 0 R ≤ schmidtParam s 0 (1 / 2) := by
  rw [schmidtParam_apply, schmidtParam_apply]; simp_rw [add_zero]
  rw [sum_schmidtMode_s_zero_sq s (R := (1 / 2 : ℝ)) (by norm_num) (by norm_num),
    sum_schmidtMode_s_zero_sq s hR0 hR1, sum_choose_sq_mul_pow_eq_trig,
    sum_choose_sq_mul_pow_eq_trig]
  have hpos_half : 0 < ((s + 1 : ℝ)⁻¹) * ∑ m ∈ range (s + 1),
      (1 - 4 * (1 / 2 : ℝ) * (1 - 1 / 2) * Real.sin (Real.pi * m / (s + 1)) ^ 2) ^ s := by
    rw [← sum_choose_sq_mul_pow_eq_trig,
      ← sum_schmidtMode_s_zero_sq s (R := (1 / 2 : ℝ)) (by norm_num) (by norm_num)]
    simpa [add_zero] using
      sum_schmidtMode_sq_pos s 0 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  refine inv_anti₀ hpos_half (mul_le_mul_of_nonneg_left (sum_le_sum fun m _ ↦ ?_) (by positivity))
  have h4R : 4 * R * (1 - R) ≤ 4 * (1 / 2 : ℝ) * (1 - 1 / 2) := by
    nlinarith [sq_nonneg (1 - 2 * R)]
  have hsin_sq : 0 ≤ Real.sin (Real.pi * m / (s + 1)) ^ 2 := sq_nonneg _
  have hsin_le : Real.sin (Real.pi * m / (s + 1)) ^ 2 ≤ 1 := Real.sin_sq_le_one _
  have hbase_nonneg :
      0 ≤ 1 - 4 * (1 / 2 : ℝ) * (1 - 1 / 2) * Real.sin (Real.pi * m / (s + 1)) ^ 2 := by
    nlinarith
  refine pow_le_pow_left₀ hbase_nonneg ?_ s
  nlinarith

/-- Global maximum of `K(|0⟩, |s⟩)` over `R ∈ [0, 1]` is attained at `R = 1 / 2`. -/
theorem schmidtParam_zero_s_le_half (s : ℕ) {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R ≤ 1) :
    schmidtParam 0 s R ≤ schmidtParam 0 s (1 / 2) := by
  rw [schmidtParam_zero_s_eq_s_zero, schmidtParam_zero_s_eq_s_zero]
  exact schmidtParam_s_zero_le_half s hR0 hR1

/-- Exact central-binomial expression `K(|s⟩, |0⟩)(1 / 2) = (centralBinomHalf s)⁻¹`. -/
theorem schmidtParam_s_zero_half_eq_centralBinomHalf (s : ℕ) :
    schmidtParam s 0 (1 / 2) = (Real.centralBinomHalf s)⁻¹ := by
  rw [schmidtParam_s_zero_eq_sum s (by norm_num) (by norm_num)]
  congr 1
  have hterm : ∀ k ∈ range (s + 1),
      (s.choose k : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (2 * k) * (1 - 1 / 2 : ℝ) ^ (2 * (s - k)) =
        ((s.choose k ^ 2 : ℕ) : ℝ) / 4 ^ s := fun k hk ↦ by
    have hks : k ≤ s := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, mul_assoc, ← pow_add,
      show 2 * k + 2 * (s - k) = 2 * s by omega, one_div, inv_pow,
      show (2 : ℝ) ^ (2 * s) = 4 ^ s by rw [pow_mul]; norm_num, Nat.cast_pow, div_eq_mul_inv]
  rw [sum_congr rfl hterm, ← sum_div, ← Nat.cast_sum, Nat.sum_range_choose_sq,
    ← Nat.centralBinom_eq_two_mul_choose, Real.centralBinomHalf_def]

/-- Eq. (9): `K(|s⟩, |0⟩)(1 / 2) = 2 ^ (2 * s) * (s!) ^ 2 / (2 * s)!`. -/
theorem schmidtParam_s_zero_half_eq (s : ℕ) :
    schmidtParam s 0 (1 / 2) =
      2 ^ (2 * s) * ((s.factorial : ℝ) ^ 2) / ((2 * s).factorial : ℝ) := by
  rw [schmidtParam_s_zero_half_eq_centralBinomHalf, Real.centralBinomHalf_def, inv_div,
    Nat.centralBinom_eq_two_mul_choose]
  have hch := congrArg (Nat.cast : ℕ → ℝ)
    (Nat.choose_mul_factorial_mul_factorial (show s ≤ 2 * s by omega))
  rw [show 2 * s - s = s by omega] at hch
  push_cast at hch
  rw [← hch, show (4 : ℝ) ^ s = 2 ^ (2 * s) by rw [pow_mul]; norm_num]
  have hfac : ((2 * s).choose s : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  field_simp [(by positivity : (s.factorial : ℝ) ≠ 0), hfac]

/-- Eq. (9) for `(|0⟩, |s⟩)` at `R = 1 / 2`. -/
theorem schmidtParam_zero_s_half_eq (s : ℕ) :
    schmidtParam 0 s (1 / 2) =
      2 ^ (2 * s) * ((s.factorial : ℝ) ^ 2) / ((2 * s).factorial : ℝ) := by
  rw [schmidtParam_zero_s_eq_s_zero, schmidtParam_s_zero_half_eq]

/-- Large-`s` Stirling asymptotic `K(|s⟩, |0⟩)(1 / 2) ~ √(π * s)` as `s → ∞`. -/
theorem schmidtParam_s_zero_half_isEquivalent_sqrt_pi :
    (fun s : ℕ ↦ schmidtParam s 0 (1 / 2)) ~[atTop]
      fun s : ℕ ↦ Real.sqrt (Real.pi * (s : ℝ)) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have h1 : Tendsto Stirling.stirlingSeq atTop (𝓝 √Real.pi) :=
    Stirling.tendsto_stirlingSeq_sqrt_pi
  have h2 : Tendsto (fun s : ℕ ↦ Stirling.stirlingSeq (2 * s)) atTop (𝓝 √Real.pi) :=
    h1.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩)
  have hlim : Tendsto
      (fun s : ℕ ↦ (Stirling.stirlingSeq s) ^ 2 / (Stirling.stirlingSeq (2 * s) * √Real.pi))
      atTop (𝓝 ((√Real.pi) ^ 2 / (√Real.pi * √Real.pi))) :=
    (h1.pow 2).div (h2.mul tendsto_const_nhds) (by positivity)
  have hsimp : (√Real.pi) ^ 2 / (√Real.pi * √Real.pi) = 1 := by
    rw [sq, div_self (by positivity)]
  rw [hsimp] at hlim
  refine hlim.congr' (eventually_ge_atTop 1 |>.mono fun s hs ↦ ?_)
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hpi : 0 < Real.pi := Real.pi_pos
  have hfac1 : (s.factorial : ℝ) =
      Stirling.stirlingSeq s * √(2 * (s : ℝ)) * ((s : ℝ) / Real.exp 1) ^ s := by
    rw [Stirling.stirlingSeq, mul_assoc, div_mul_cancel₀ _ (by positivity)]
  have hfac2 : ((2 * s).factorial : ℝ) =
      Stirling.stirlingSeq (2 * s) * √(2 * ((2 * s : ℕ) : ℝ)) *
        (((2 * s : ℕ) : ℝ) / Real.exp 1) ^ (2 * s) := by
    rw [Stirling.stirlingSeq, mul_assoc, div_mul_cancel₀ _ (by positivity)]
  dsimp only [Pi.div_apply]
  rw [schmidtParam_s_zero_half_eq, hfac1, hfac2]
  have hsqrt4 : √(2 * ((2 * s : ℕ) : ℝ)) = 2 * √(s : ℝ) := by
    push_cast
    rw [show 2 * (2 * (s : ℝ)) = 2 ^ 2 * (s : ℝ) by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq zero_le_two]
  have hsqrt_pi : √(Real.pi * (s : ℝ)) = √Real.pi * √(s : ℝ) := Real.sqrt_mul hpi.le _
  have hsqrt2 : (√(2 * (s : ℝ))) ^ 2 = 2 * (s : ℝ) := Real.sq_sqrt (by positivity)
  have hexp_eq : (((s : ℝ) / Real.exp 1) ^ s) ^ 2 * 2 ^ (2 * s) =
      (((2 * s : ℕ) : ℝ) / Real.exp 1) ^ (2 * s) := by
    rw [← pow_mul, mul_comm s 2, ← mul_pow, Nat.cast_mul, Nat.cast_ofNat]; congr 1; ring
  have hst_ne : Stirling.stirlingSeq (2 * s) ≠ 0 := by
    rw [Stirling.stirlingSeq]; positivity
  have hexp_ne : (((2 * s : ℕ) : ℝ) / Real.exp 1) ^ (2 * s) ≠ 0 := by positivity
  rw [hsqrt4, hsqrt_pi]
  have hrhs : 2 ^ (2 * s) * (Stirling.stirlingSeq s * √(2 * (s : ℝ)) *
          ((s : ℝ) / Real.exp 1) ^ s) ^ 2 /
        (Stirling.stirlingSeq (2 * s) * (2 * √(s : ℝ)) *
          (((2 * s : ℕ) : ℝ) / Real.exp 1) ^ (2 * s)) / (√Real.pi * √(s : ℝ)) =
      ((Stirling.stirlingSeq s) ^ 2 * (2 * (s : ℝ)) *
          (((2 * s : ℕ) : ℝ) / Real.exp 1) ^ (2 * s)) /
        (Stirling.stirlingSeq (2 * s) * (2 * (√(s : ℝ) * √(s : ℝ))) * √Real.pi *
          (((2 * s : ℕ) : ℝ) / Real.exp 1) ^ (2 * s)) := by
    rw [mul_pow, mul_pow, hsqrt2]
    have hnum : 2 ^ (2 * s) * ((Stirling.stirlingSeq s) ^ 2 * (2 * (s : ℝ)) *
        (((s : ℝ) / Real.exp 1) ^ s) ^ 2) =
      (Stirling.stirlingSeq s) ^ 2 * (2 * (s : ℝ)) *
        (((2 * s : ℕ) : ℝ) / Real.exp 1) ^ (2 * s) := by
      rw [← hexp_eq]; ring
    rw [hnum, div_div]; congr 1; ring
  rw [hrhs, Real.mul_self_sqrt hs_pos.le]
  field_simp [hst_ne, (by positivity : √Real.pi ≠ 0), hexp_ne]

/-- Unboundedness of maximal entanglement for `(|s⟩, |0⟩)`: `K(|s⟩, |0⟩)(1 / 2) → ∞`. -/
theorem tendsto_schmidtParam_s_zero_half_atTop :
    Tendsto (fun s : ℕ ↦ schmidtParam s 0 (1 / 2)) atTop atTop := by
  have hlim : Tendsto (fun s : ℕ ↦ Real.sqrt (Real.pi * (s : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop Real.pi_pos)
  exact (schmidtParam_s_zero_half_isEquivalent_sqrt_pi.tendsto_atTop_iff).mpr hlim

/-! ## 3. Holland–Burnett `(s, s)` at `R = 1 / 2`, `Θ(s / ln s)` Bounds, and Erratum Witness -/

private lemma sum_range_two_mul_succ_even {f : ℕ → ℝ} (hf : ∀ n, Odd n → f n = 0) (s : ℕ) :
    ∑ n ∈ range (2 * s + 1), f n = ∑ m ∈ range (s + 1), f (2 * m) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [show 2 * (s + 1) + 1 = (2 * s + 1) + 2 by ring, sum_range_succ, sum_range_succ, ih,
      hf (2 * s + 1) ⟨s, rfl⟩, add_zero]
    conv_rhs => rw [sum_range_succ, show 2 * (s + 1) = 2 * s + 2 by ring]

/-- Explicit central-binomial convolution form of `∑ λ_n ^ 2` for `(s, s)` at `R = 1 / 2`. -/
theorem sum_schmidtMode_self_half_sq (s : ℕ) :
    ∑ n ∈ range (2 * s + 1), schmidtMode s s n (1 / 2) ^ 2 =
      ∑ m ∈ range (s + 1), (Real.centralBinomHalf m * Real.centralBinomHalf (s - m)) ^ 2 := by
  rw [sum_range_two_mul_succ_even (fun n hn ↦ by
    by_cases hle : n ≤ 2 * s
    · rw [schmidtMode_self_half s hle, ite_eq_right_iff.mpr fun h ↦
        absurd h (Nat.not_even_iff_odd.mpr hn), zero_pow two_ne_zero]
    · have hlt : s + s < n := by omega
      rw [schmidtMode_apply, sum_eq_zero fun j hj ↦ by
        rw [mem_range, Nat.lt_succ_iff, Nat.le_min] at hj
        rw [Nat.choose_eq_zero_of_lt (by omega : s < n - j)]
        simp only [Nat.cast_zero, mul_zero, zero_mul], zero_pow two_ne_zero, mul_zero,
        zero_pow two_ne_zero])]
  refine sum_congr rfl fun m hm ↦ ?_
  have hms : m ≤ s := Nat.lt_succ_iff.mp (mem_range.mp hm)
  rw [schmidtMode_self_half s (by omega),
    ite_eq_left_iff.mpr fun h ↦ absurd (even_two_mul m) h,
    show 2 * m / 2 = m by omega, show 2 * s - 2 * m = 2 * (s - m) by omega,
    Real.centralBinomHalf_def, Real.centralBinomHalf_def, Nat.centralBinom_eq_two_mul_choose,
    Nat.centralBinom_eq_two_mul_choose]
  congr 1
  rw [div_mul_div_comm, ← pow_add, show m + (s - m) = s by omega, Nat.cast_mul]

/-- Exact central-binomial convolution inverse formula for `K(|s⟩, |s⟩)(1 / 2)`. -/
theorem schmidtParam_self_half_eq_sum_centralBinomHalf (s : ℕ) :
    schmidtParam s s (1 / 2) =
      (∑ m ∈ range (s + 1),
        (Real.centralBinomHalf m * Real.centralBinomHalf (s - m)) ^ 2)⁻¹ := by
  rw [schmidtParam_apply, show s + s + 1 = 2 * s + 1 by omega, sum_schmidtMode_self_half_sq]

private lemma ascPochhammer_one_half_sub_nat (s m : ℕ) (hms : m ≤ s) :
    (ascPochhammer ℝ m).eval (1 / 2 - (s : ℝ)) =
      (-1 : ℝ) ^ m * ((s.factorial : ℝ) * Real.centralBinomHalf s) /
        (((s - m).factorial : ℝ) * Real.centralBinomHalf (s - m)) := by
  have harg : (1 / 2 - (s : ℝ)) = 1 - (1 / 2 + ((s - m : ℕ) : ℝ)) - (m : ℝ) := by
    rw [Nat.cast_sub hms]; ring
  rw [harg, Hypergeometric.ascPochhammer_eval_one_sub_sub_nat]
  have hadd := Hypergeometric.ascPochhammer_eval_add (R := ℝ) (s - m) m (1 / 2)
  rw [Nat.sub_add_cancel hms] at hadd
  have h1 : (ascPochhammer ℝ s).eval (1 / 2 : ℝ) =
      (s.factorial : ℝ) * Real.centralBinomHalf s := by
    rw [Real.centralBinomHalf_eq_ascPochhammer_div_factorial,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr s.factorial_ne_zero)]
  have h2 : (ascPochhammer ℝ (s - m)).eval (1 / 2 : ℝ) =
      ((s - m).factorial : ℝ) * Real.centralBinomHalf (s - m) := by
    rw [Real.centralBinomHalf_eq_ascPochhammer_div_factorial,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (s - m).factorial_ne_zero)]
  have hne : ((s - m).factorial : ℝ) * Real.centralBinomHalf (s - m) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (s - m).factorial_ne_zero)
      (Real.centralBinomHalf_pos (s - m)).ne'
  rw [eq_div_iff hne, mul_assoc, ← h1, hadd, ← h2]
  ring

/-- Eq. (10): exact `₄F₃(1)` formula for `K(|s⟩, |s⟩)(1 / 2)`, valid for all `s : ℕ`. -/
theorem schmidtParam_self_half_eq_generalized (s : ℕ) :
    schmidtParam s s (1 / 2) =
      Real.pi * ((s.factorial : ℝ) ^ 2) /
        (Real.Gamma ((s : ℝ) + 1 / 2) ^ 2 *
          Hypergeometric.generalized ![(1 / 2 : ℝ), 1 / 2, -(s : ℝ), -(s : ℝ)]
            ![(1 : ℝ), 1 / 2 - (s : ℝ), 1 / 2 - (s : ℝ)] (1 : ℝ)) := by
  rw [schmidtParam_self_half_eq_sum_centralBinomHalf]
  have hterm : Hypergeometric.generalized ![(1 / 2 : ℝ), 1 / 2, -(s : ℝ), -(s : ℝ)]
      ![(1 : ℝ), 1 / 2 - (s : ℝ), 1 / 2 - (s : ℝ)] (1 : ℝ) =
      Hypergeometric.terminatingGeneralized s ![(1 / 2 : ℝ), 1 / 2, -(s : ℝ), -(s : ℝ)]
        ![(1 : ℝ), 1 / 2 - (s : ℝ), 1 / 2 - (s : ℝ)] (1 : ℝ) :=
    (Hypergeometric.terminatingGeneralized_eq_generalized (i₀ := 2) _ 1 rfl).symm
  have hsum : Hypergeometric.terminatingGeneralized s ![(1 / 2 : ℝ), 1 / 2, -(s : ℝ), -(s : ℝ)]
      ![(1 : ℝ), 1 / 2 - (s : ℝ), 1 / 2 - (s : ℝ)] (1 : ℝ) =
      ∑ m ∈ range (s + 1),
        (Real.centralBinomHalf m * Real.centralBinomHalf (s - m) /
          Real.centralBinomHalf s) ^ 2 := by
    rw [Hypergeometric.terminatingGeneralized_def]
    refine sum_congr rfl fun m hm ↦ ?_
    have hms : m ≤ s := Nat.lt_succ_iff.mp (mem_range.mp hm)
    rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_four, Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, one_pow, mul_one,
      ascPochhammer_eval_one]
    have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hsm_ne : ((s - m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (s - m).factorial_ne_zero
    have h12m : (ascPochhammer ℝ m).eval (1 / 2 : ℝ) =
        (m.factorial : ℝ) * Real.centralBinomHalf m := by
      rw [Real.centralBinomHalf_eq_ascPochhammer_div_factorial, mul_div_cancel₀ _ hm_ne]
    have hneg_s : (ascPochhammer ℝ m).eval (-(s : ℝ)) =
        (-1 : ℝ) ^ m * (s.factorial : ℝ) / ((s - m).factorial : ℝ) := by
      have h := Hypergeometric.ascPochhammer_eval_neg_natCast_div_factorial (K := ℝ) s m
      have hc := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_mul_factorial_mul_factorial hms)
      push_cast at hc
      rw [div_eq_iff hm_ne] at h
      rw [eq_div_iff hsm_ne, h]
      linear_combination (-1 : ℝ) ^ m * hc
    have hden := ascPochhammer_one_half_sub_nat s m hms
    have hc_s : Real.centralBinomHalf s ≠ 0 := (Real.centralBinomHalf_pos s).ne'
    have hc_sm : Real.centralBinomHalf (s - m) ≠ 0 := (Real.centralBinomHalf_pos (s - m)).ne'
    have hden_ne : (ascPochhammer ℝ m).eval (1 / 2 - (s : ℝ)) ≠ 0 := by
      rw [hden]; refine div_ne_zero ?_ (mul_ne_zero hsm_ne hc_sm)
      exact mul_ne_zero (pow_ne_zero m (by norm_num))
        (mul_ne_zero (Nat.cast_ne_zero.mpr s.factorial_ne_zero) hc_s)
    rw [h12m, hneg_s, hden]
    have hsign : ((-1 : ℝ) ^ m) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm m 2, pow_mul, neg_one_sq, one_pow]
    field_simp [hm_ne, hsm_ne, hc_s, hc_sm, hden_ne]
  have hGamma : Real.Gamma ((s : ℝ) + 1 / 2) ^ 2 =
      Real.pi * ((s.factorial : ℝ) ^ 2) * (Real.centralBinomHalf s) ^ 2 := by
    rw [Real.Gamma_nat_add_half_eq_factorial, Real.centralBinomHalf_def,
      Nat.centralBinom_eq_two_mul_choose]
    have hc := congrArg (Nat.cast : ℕ → ℝ)
      (Nat.choose_mul_factorial_mul_factorial (show s ≤ 2 * s by omega))
    rw [show 2 * s - s = s by omega] at hc
    push_cast at hc
    have hfac2 : ((2 * s).factorial : ℝ) = ((2 * s).choose s : ℝ) * (s.factorial : ℝ) ^ 2 := by
      rw [← hc]; ring
    rw [hfac2, div_pow, mul_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le, mul_pow, ← pow_mul]
    field_simp [(by positivity : (s.factorial : ℝ) ≠ 0), (by positivity : (4 : ℝ) ^ s ≠ 0)]
  have hprod : ∀ m ∈ range (s + 1),
      Real.centralBinomHalf s ^ 2 *
        (Real.centralBinomHalf m * Real.centralBinomHalf (s - m) / Real.centralBinomHalf s) ^ 2 =
      (Real.centralBinomHalf m * Real.centralBinomHalf (s - m)) ^ 2 := fun m _ ↦ by
    rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 (Real.centralBinomHalf_pos s).ne')]
  have hden_eq : Real.Gamma ((s : ℝ) + 1 / 2) ^ 2 *
      Hypergeometric.generalized ![(1 / 2 : ℝ), 1 / 2, -(s : ℝ), -(s : ℝ)]
        ![(1 : ℝ), 1 / 2 - (s : ℝ), 1 / 2 - (s : ℝ)] (1 : ℝ) =
      Real.pi * ((s.factorial : ℝ) ^ 2) *
        ∑ m ∈ range (s + 1), (Real.centralBinomHalf m * Real.centralBinomHalf (s - m)) ^ 2 := by
    rw [hterm, hsum, hGamma, mul_assoc, mul_sum, sum_congr rfl hprod]
  rw [hden_eq, div_eq_mul_inv, mul_inv, ← mul_assoc,
    mul_inv_cancel₀ (mul_ne_zero Real.pi_pos.ne'
      (pow_ne_zero 2 (Nat.cast_ne_zero.mpr s.factorial_ne_zero))), one_mul]

private lemma log_le_sum_Ico_inv {s : ℕ} (hs : 1 ≤ s) :
    Real.log (s : ℝ) ≤ ∑ m ∈ Ico 1 s, (m : ℝ)⁻¹ := by
  induction s, hs using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [sum_Ico_succ_top hk]
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hlog : Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) ≤ (k : ℝ)⁻¹ := by
      rw [← Real.log_div (by positivity) hk_pos.ne']
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans_eq ?_
      push_cast; field_simp [hk_pos.ne']; ring
    linarith

private lemma sum_Ico_inv_le_one_add_log {s : ℕ} (hs : 1 ≤ s) :
    ∑ m ∈ Ico 1 s, (m : ℝ)⁻¹ ≤ 1 + Real.log (s : ℝ) := by
  rcases eq_or_lt_of_le hs with rfl | hs2
  · simp
  · have h2 : 2 ≤ s := hs2
    have hsplit : ∑ m ∈ Ico 1 s, (m : ℝ)⁻¹ = 1 + ∑ m ∈ Ico 2 s, (m : ℝ)⁻¹ := by
      rw [sum_eq_sum_Ico_succ_bot hs2]; norm_num
    have hrest : ∀ k : ℕ, 2 ≤ k → ∑ m ∈ Ico 2 k, (m : ℝ)⁻¹ ≤ Real.log ((k - 1 : ℕ) : ℝ) := by
      intro k hk2
      induction k, hk2 using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        rw [sum_Ico_succ_top hk, Nat.add_sub_cancel]
        have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hk_pos : (0 : ℝ) < k := by positivity
        have hstep : (k : ℝ)⁻¹ ≤ Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ) := by
          have hle := Real.log_le_sub_one_of_pos
            (div_pos hk1_pos hk_pos : 0 < ((k - 1 : ℕ) : ℝ) / (k : ℝ))
          rw [Real.log_div hk1_pos.ne' hk_pos.ne', Nat.cast_sub (by omega), Nat.cast_one] at hle
          have hle' : Real.log ((k : ℝ) - 1) - Real.log (k : ℝ) ≤ -(k : ℝ)⁻¹ := by
            refine hle.trans_eq ?_; field_simp [hk_pos.ne']; ring
          rw [Nat.cast_sub (by omega), Nat.cast_one]
          linarith
        linarith
    have hlog_mono : Real.log ((s - 1 : ℕ) : ℝ) ≤ Real.log (s : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr (by omega))
    linarith [hrest s h2]

private lemma sum_Ico_inv_mul_sub (s : ℕ) :
    ∑ m ∈ Ico 1 s, ((m : ℝ) * ((s - m : ℕ) : ℝ))⁻¹ =
      2 / (s : ℝ) * ∑ m ∈ Ico 1 s, (m : ℝ)⁻¹ := by
  by_cases hs : s = 0
  · subst hs; simp
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs)
  have hpart : ∀ m ∈ Ico 1 s, ((m : ℝ) * ((s - m : ℕ) : ℝ))⁻¹ =
      (s : ℝ)⁻¹ * ((m : ℝ)⁻¹ + ((s - m : ℕ) : ℝ)⁻¹) := fun m hm ↦ by
    have hm1 : 1 ≤ m := (mem_Ico.mp hm).1
    have hms : m < s := (mem_Ico.mp hm).2
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsm_ne : ((s - m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_sub hms.le] at hsm_ne ⊢
    field_simp [hs_pos.ne', hm_ne, hsm_ne]; ring
  rw [sum_congr rfl hpart, ← mul_sum, sum_add_distrib]
  have hrefl : ∑ m ∈ Ico 1 s, ((s - m : ℕ) : ℝ)⁻¹ = ∑ m ∈ Ico 1 s, (m : ℝ)⁻¹ := by
    refine sum_bij (fun m _ ↦ s - m) (fun m hm ↦ by
        have := mem_Ico.mp hm; exact mem_Ico.mpr ⟨by omega, by omega⟩)
      (fun a ha b hb hab ↦ by
        have := mem_Ico.mp ha; have := mem_Ico.mp hb; omega)
      (fun m hm ↦ ⟨s - m, by have := mem_Ico.mp hm; exact mem_Ico.mpr ⟨by omega, by omega⟩, by
        have := mem_Ico.mp hm; omega⟩)
      (fun _ _ ↦ rfl)
  rw [hrefl]; ring

/-- Explicit two-sided `Θ(s / ln s)` bounds on the Holland–Burnett Schmidt parameter
`K(|s⟩, |s⟩)(1 / 2)` for all `s ≥ 2`. -/
theorem schmidtParam_self_half_bounds {s : ℕ} (hs : 2 ≤ s) :
    (s : ℝ) / (2 + Real.log s) ≤ schmidtParam s s (1 / 2) ∧
      schmidtParam s s (1 / 2) ≤ 8 * (s : ℝ) / Real.log s := by
  rw [schmidtParam_self_half_eq_sum_centralBinomHalf]
  let S := ∑ m ∈ range (s + 1), (Real.centralBinomHalf m * Real.centralBinomHalf (s - m)) ^ 2
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (s : ℝ) := Real.log_pos (by exact_mod_cast hs)
  have hsplit : S = (Real.centralBinomHalf 0 * Real.centralBinomHalf s) ^ 2 +
      (∑ m ∈ Ico 1 s, (Real.centralBinomHalf m * Real.centralBinomHalf (s - m)) ^ 2) +
      (Real.centralBinomHalf s * Real.centralBinomHalf 0) ^ 2 := by
    dsimp [S]
    rw [sum_range_succ, ← Nat.Ico_zero_eq_range, sum_eq_sum_Ico_succ_bot (by omega : 0 < s),
      Nat.sub_zero, Nat.sub_self]
  have hS_pos : 0 < S := by
    rw [hsplit]
    have h0 : 0 < (Real.centralBinomHalf 0 * Real.centralBinomHalf s) ^ 2 :=
      sq_pos_of_pos (mul_pos (Real.centralBinomHalf_pos 0) (Real.centralBinomHalf_pos s))
    have hmid : 0 ≤
        ∑ m ∈ Ico 1 s, (Real.centralBinomHalf m * Real.centralBinomHalf (s - m)) ^ 2 :=
      sum_nonneg fun _ _ ↦ sq_nonneg _
    positivity
  have hS_upper : S ≤ (2 + Real.log (s : ℝ)) / (s : ℝ) := by
    have h0 : (Real.centralBinomHalf 0 * Real.centralBinomHalf s) ^ 2 ≤ 1 / (2 * (s : ℝ)) := by
      rw [Real.centralBinomHalf_zero, one_mul]
      have hcb := Real.centralBinomHalf_le_inv_sqrt s
      have hsq : Real.centralBinomHalf s ^ 2 ≤ 1 / (2 * (s : ℝ) + 1) := by
        calc Real.centralBinomHalf s ^ 2
            ≤ (1 / Real.sqrt (2 * (s : ℝ) + 1)) ^ 2 :=
              pow_le_pow_left₀ (Real.centralBinomHalf_pos s).le hcb 2
          _ = 1 / (2 * (s : ℝ) + 1) := by
              rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
      exact hsq.trans (one_div_le_one_div_of_le (by positivity) (by linarith))
    have hmid : ∑ m ∈ Ico 1 s, (Real.centralBinomHalf m * Real.centralBinomHalf (s - m)) ^ 2 ≤
        (1 + Real.log (s : ℝ)) / (2 * (s : ℝ)) := by
      have hterm : ∀ m ∈ Ico 1 s,
          (Real.centralBinomHalf m * Real.centralBinomHalf (s - m)) ^ 2 ≤
            (4 : ℝ)⁻¹ * ((m : ℝ) * ((s - m : ℕ) : ℝ))⁻¹ := fun m hm ↦ by
        have hm1 : 1 ≤ m := (mem_Ico.mp hm).1
        have hms : m < s := (mem_Ico.mp hm).2
        have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
        have hsm_pos : (0 : ℝ) < ((s - m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have h1 : Real.centralBinomHalf m ^ 2 ≤ 1 / (2 * (m : ℝ)) := by
          have hcb := Real.centralBinomHalf_le_inv_sqrt m
          have hsq : Real.centralBinomHalf m ^ 2 ≤ 1 / (2 * (m : ℝ) + 1) := by
            calc Real.centralBinomHalf m ^ 2
                ≤ (1 / Real.sqrt (2 * (m : ℝ) + 1)) ^ 2 :=
                  pow_le_pow_left₀ (Real.centralBinomHalf_pos m).le hcb 2
              _ = 1 / (2 * (m : ℝ) + 1) := by
                  rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
          exact hsq.trans (one_div_le_one_div_of_le (by positivity) (by linarith))
        have h2 : Real.centralBinomHalf (s - m) ^ 2 ≤ 1 / (2 * ((s - m : ℕ) : ℝ)) := by
          have hcb := Real.centralBinomHalf_le_inv_sqrt (s - m)
          have hsq : Real.centralBinomHalf (s - m) ^ 2 ≤ 1 / (2 * ((s - m : ℕ) : ℝ) + 1) := by
            calc Real.centralBinomHalf (s - m) ^ 2
                ≤ (1 / Real.sqrt (2 * ((s - m : ℕ) : ℝ) + 1)) ^ 2 :=
                  pow_le_pow_left₀ (Real.centralBinomHalf_pos (s - m)).le hcb 2
              _ = 1 / (2 * ((s - m : ℕ) : ℝ) + 1) := by
                  rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
          exact hsq.trans (one_div_le_one_div_of_le (by positivity) (by linarith))
        calc (Real.centralBinomHalf m * Real.centralBinomHalf (s - m)) ^ 2
            = Real.centralBinomHalf m ^ 2 * Real.centralBinomHalf (s - m) ^ 2 := by ring
          _ ≤ (1 / (2 * (m : ℝ))) * (1 / (2 * ((s - m : ℕ) : ℝ))) :=
              mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
          _ = (4 : ℝ)⁻¹ * ((m : ℝ) * ((s - m : ℕ) : ℝ))⁻¹ := by ring
      calc ∑ m ∈ Ico 1 s, (Real.centralBinomHalf m * Real.centralBinomHalf (s - m)) ^ 2
          ≤ ∑ m ∈ Ico 1 s, (4 : ℝ)⁻¹ * ((m : ℝ) * ((s - m : ℕ) : ℝ))⁻¹ := sum_le_sum hterm
        _ = (4 : ℝ)⁻¹ * (2 / (s : ℝ) * ∑ m ∈ Ico 1 s, (m : ℝ)⁻¹) := by
            rw [← mul_sum, sum_Ico_inv_mul_sub]
        _ ≤ (4 : ℝ)⁻¹ * (2 / (s : ℝ) * (1 + Real.log (s : ℝ))) := by
            gcongr; exact sum_Ico_inv_le_one_add_log (by omega)
        _ = (1 + Real.log (s : ℝ)) / (2 * (s : ℝ)) := by ring
    have h0_rev : (Real.centralBinomHalf s * Real.centralBinomHalf 0) ^ 2 ≤
        1 / (2 * (s : ℝ)) := by
      simpa only [mul_comm] using h0
    have hsum_le : S ≤ 1 / (2 * (s : ℝ)) + (1 + Real.log (s : ℝ)) / (2 * (s : ℝ)) +
        1 / (2 * (s : ℝ)) := by
      rw [hsplit]; linarith
    have hdiff : (2 + Real.log (s : ℝ)) / (s : ℝ) -
        (1 / (2 * (s : ℝ)) + (1 + Real.log (s : ℝ)) / (2 * (s : ℝ)) + 1 / (2 * (s : ℝ))) =
        (1 + Real.log (s : ℝ)) / (2 * (s : ℝ)) := by
      field_simp [hs_pos.ne']; ring
    have hdiff_nonneg : 0 ≤ (1 + Real.log (s : ℝ)) / (2 * (s : ℝ)) := by positivity
    linarith
  have hS_lower : Real.log (s : ℝ) / (8 * (s : ℝ)) ≤ S := by
    have h0 : 0 ≤ (Real.centralBinomHalf 0 * Real.centralBinomHalf s) ^ 2 := sq_nonneg _
    have hterm : ∀ m ∈ Ico 1 s, (16 : ℝ)⁻¹ * ((m : ℝ) * ((s - m : ℕ) : ℝ))⁻¹ ≤
        (Real.centralBinomHalf m * Real.centralBinomHalf (s - m)) ^ 2 := fun m hm ↦ by
      have hm1 : 1 ≤ m := (mem_Ico.mp hm).1
      have hms : m < s := (mem_Ico.mp hm).2
      have h1 : 1 / (4 * (m : ℝ)) ≤ Real.centralBinomHalf m ^ 2 := by
        have hcb := Real.inv_two_mul_sqrt_le_centralBinomHalf hm1
        calc 1 / (4 * (m : ℝ))
            = (1 / (2 * Real.sqrt (m : ℝ))) ^ 2 := by
              rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
          _ ≤ Real.centralBinomHalf m ^ 2 := pow_le_pow_left₀ (by positivity) hcb 2
      have h2 : 1 / (4 * ((s - m : ℕ) : ℝ)) ≤ Real.centralBinomHalf (s - m) ^ 2 := by
        have hcb := Real.inv_two_mul_sqrt_le_centralBinomHalf (show 1 ≤ s - m by omega)
        calc 1 / (4 * ((s - m : ℕ) : ℝ))
            = (1 / (2 * Real.sqrt ((s - m : ℕ) : ℝ))) ^ 2 := by
              rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
          _ ≤ Real.centralBinomHalf (s - m) ^ 2 := pow_le_pow_left₀ (by positivity) hcb 2
      calc (16 : ℝ)⁻¹ * ((m : ℝ) * ((s - m : ℕ) : ℝ))⁻¹
          = (1 / (4 * (m : ℝ))) * (1 / (4 * ((s - m : ℕ) : ℝ))) := by ring
        _ ≤ Real.centralBinomHalf m ^ 2 * Real.centralBinomHalf (s - m) ^ 2 :=
            mul_le_mul h1 h2 (by positivity) (sq_nonneg _)
        _ = (Real.centralBinomHalf m * Real.centralBinomHalf (s - m)) ^ 2 := by ring
    calc Real.log (s : ℝ) / (8 * (s : ℝ))
        = (16 : ℝ)⁻¹ * (2 / (s : ℝ) * Real.log (s : ℝ)) := by ring
      _ ≤ (16 : ℝ)⁻¹ * (2 / (s : ℝ) * ∑ m ∈ Ico 1 s, (m : ℝ)⁻¹) := by
          gcongr; exact log_le_sum_Ico_inv (by omega)
      _ = ∑ m ∈ Ico 1 s, (16 : ℝ)⁻¹ * ((m : ℝ) * ((s - m : ℕ) : ℝ))⁻¹ := by
          rw [← sum_Ico_inv_mul_sub, mul_sum]
      _ ≤ ∑ m ∈ Ico 1 s, (Real.centralBinomHalf m * Real.centralBinomHalf (s - m)) ^ 2 :=
          sum_le_sum hterm
      _ ≤ S := by rw [hsplit]; linarith
  refine ⟨?_, ?_⟩
  · calc (s : ℝ) / (2 + Real.log (s : ℝ))
        = ((2 + Real.log (s : ℝ)) / (s : ℝ))⁻¹ := by rw [inv_div]
      _ ≤ S⁻¹ := inv_anti₀ hS_pos hS_upper
  · calc S⁻¹
        ≤ (Real.log (s : ℝ) / (8 * (s : ℝ)))⁻¹ := inv_anti₀ (by positivity) hS_lower
      _ = 8 * (s : ℝ) / Real.log (s : ℝ) := by rw [inv_div]

/-- Unboundedness of Holland–Burnett entanglement: `K(|s⟩, |s⟩)(1 / 2) → ∞` as `s → ∞`. -/
theorem tendsto_schmidtParam_self_half_atTop :
    Tendsto (fun s : ℕ ↦ schmidtParam s s (1 / 2)) atTop atTop := by
  have hsqrt : Tendsto (fun s : ℕ ↦ Real.sqrt (s : ℝ) / 4) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num)
  refine tendsto_atTop_mono' atTop ?_ hsqrt
  filter_upwards [eventually_ge_atTop 2] with s hs
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  have h1 : (1 : ℝ) ≤ Real.sqrt (s : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ s))
  have hlog : Real.log (s : ℝ) ≤ 2 * Real.sqrt (s : ℝ) := by
    have h := Real.log_le_rpow_div (Nat.cast_nonneg s) (by norm_num : (0 : ℝ) < 1 / 2)
    rw [← Real.sqrt_eq_rpow] at h; linarith
  have hden : 2 + Real.log (s : ℝ) ≤ 4 * Real.sqrt (s : ℝ) := by linarith
  have hlow := (schmidtParam_self_half_bounds hs).1
  have hdiv : Real.sqrt (s : ℝ) / 4 ≤ (s : ℝ) / (2 + Real.log (s : ℝ)) := by
    have hlog_pos : 0 < 2 + Real.log (s : ℝ) := by
      linarith [Real.log_pos (by exact_mod_cast hs : (1 : ℝ) < s)]
    rw [div_le_div_iff₀ (by norm_num) hlog_pos]
    calc Real.sqrt (s : ℝ) * (2 + Real.log (s : ℝ))
        ≤ Real.sqrt (s : ℝ) * (4 * Real.sqrt (s : ℝ)) := by gcongr
      _ = 4 * (Real.sqrt (s : ℝ) ^ 2) := by ring
      _ = 4 * (s : ℝ) := by rw [Real.sq_sqrt hs_pos.le]
      _ = (s : ℝ) * 4 := by ring
  exact hdiv.trans hlow

/-- Ratio limit showing the empirical power law `s ^ 0.897` vanishes relative to
`K(|s⟩, |s⟩)(1 / 2)` as `s → ∞`. -/
theorem hollandBurnett_powerLaw_ratio_tendsto_zero :
    Tendsto (fun s : ℕ ↦ (s : ℝ) ^ (0.897 : ℝ) / schmidtParam s s (1 / 2)) atTop (𝓝 0) := by
  have hpow : Tendsto (fun s : ℕ ↦ 22 * (s : ℝ) ^ (-(0.053 : ℝ))) atTop (𝓝 0) := by
    simpa [Function.comp_def, mul_zero] using tendsto_const_nhds.mul
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 0.053)).comp tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with s _
    have hk_pos : 0 < schmidtParam s s (1 / 2) :=
      schmidtParam_pos s s (by norm_num) (by norm_num)
    exact div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg s) _) hk_pos.le
  · filter_upwards [eventually_ge_atTop 2] with s hs
    have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < 2 + Real.log (s : ℝ) := by
      linarith [Real.log_pos (by exact_mod_cast hs : (1 : ℝ) < s)]
    have hk_low : (s : ℝ) / (2 + Real.log (s : ℝ)) ≤ schmidtParam s s (1 / 2) :=
      (schmidtParam_self_half_bounds hs).1
    have h1 : 1 ≤ (s : ℝ) ^ (0.05 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ s)) (by norm_num)
    have hlog : Real.log (s : ℝ) ≤ (s : ℝ) ^ (0.05 : ℝ) / 0.05 :=
      Real.log_le_rpow_div (Nat.cast_nonneg s) (by norm_num)
    have h20 : (0.05 : ℝ)⁻¹ = 20 := by norm_num
    rw [div_eq_mul_inv, h20] at hlog
    have h2log : 2 + Real.log (s : ℝ) ≤ 22 * (s : ℝ) ^ (0.05 : ℝ) := by linarith
    have hk_inv : (schmidtParam s s (1 / 2))⁻¹ ≤ (2 + Real.log (s : ℝ)) / (s : ℝ) := by
      calc (schmidtParam s s (1 / 2))⁻¹
          ≤ ((s : ℝ) / (2 + Real.log (s : ℝ)))⁻¹ := inv_anti₀ (div_pos hs_pos hlog_pos) hk_low
        _ = (2 + Real.log (s : ℝ)) / (s : ℝ) := inv_div _ _
    calc (s : ℝ) ^ (0.897 : ℝ) / schmidtParam s s (1 / 2)
        = (s : ℝ) ^ (0.897 : ℝ) * (schmidtParam s s (1 / 2))⁻¹ := div_eq_mul_inv _ _
      _ ≤ (s : ℝ) ^ (0.897 : ℝ) * ((2 + Real.log (s : ℝ)) / (s : ℝ)) := by gcongr
      _ ≤ (s : ℝ) ^ (0.897 : ℝ) * (22 * (s : ℝ) ^ (0.05 : ℝ) / (s : ℝ)) := by gcongr
      _ = 22 * ((s : ℝ) ^ (0.897 : ℝ) * (s : ℝ) ^ (0.05 : ℝ) * (s : ℝ) ^ (-1 : ℝ)) := by
          rw [Real.rpow_neg_one]; ring
      _ = 22 * (s : ℝ) ^ (-(0.053 : ℝ)) := by
          rw [← Real.rpow_add hs_pos, ← Real.rpow_add hs_pos]
          congr 2; norm_num

/-- Erratum witness: the empirical power law `s ^ 0.897` is not asymptotically equivalent to the
Holland–Burnett Schmidt parameter `K(|s⟩, |s⟩)(1 / 2)`, since their ratio tends to `0`. -/
theorem hollandBurnett_powerLaw_asymptotic_false :
    Tendsto (fun s : ℕ ↦ (s : ℝ) ^ (0.897 : ℝ) / schmidtParam s s (1 / 2)) atTop (𝓝 0) ∧
      ¬ (fun s : ℕ ↦ schmidtParam s s (1 / 2)) ~[atTop] fun s : ℕ ↦ (s : ℝ) ^ (0.897 : ℝ) := by
  refine ⟨hollandBurnett_powerLaw_ratio_tendsto_zero, fun heq ↦ ?_⟩
  have hne : ∀ᶠ s : ℕ in atTop, schmidtParam s s (1 / 2) ≠ 0 :=
    Eventually.of_forall fun s ↦ (schmidtParam_pos s s (by norm_num) (by norm_num)).ne'
  have hone : Tendsto
      (fun s : ℕ ↦ (s : ℝ) ^ (0.897 : ℝ) / schmidtParam s s (1 / 2)) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hne).mp heq.symm
  exact zero_ne_one (tendsto_nhds_unique hollandBurnett_powerLaw_ratio_tendsto_zero hone)

end Papers.arxiv_2402_00806
