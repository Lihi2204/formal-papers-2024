module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sourav Chakraborty, Chandrima Kayal, Rajat
   Mittal, Manaswi Paraashar, Nitin Saurabh, "Approximate Degree Composition for Recursive
   Functions", arXiv:2407.08385, https://arxiv.org/abs/2407.08385. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_08385.DualityAndErrorReduction
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Data.Nat.Log
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sherstov's robustification and composition upper bound (Theorems 2.6 and 2.8)

This module proves Sherstov's robustification theorem (Theorem 2.8 / `thm:robustification`) and
the approximate degree composition upper bound `adeg(f ∘ g) = O(adeg(f) · adeg(g))` (Theorem 2.6 /
`thm:robust-comp`) unconditionally under standard Lean axioms, using a completely elementary
algebraic argument:

1. Discrete Chebyshev interpolation at the `2(d + 1)` roots of unity bounds complex evaluations of
   univariate degree-`≤ d` polynomials bounded on `[-1, 1]`.
2. Applying this twice bounds complex evaluations of any multilinear degree-`≤ d` polynomial
   bounded by `1` on `{0,1}^n` at points of `ℓ∞`-norm at most `3`.
3. Substituting the Bernstein error-reduction telescoping series `A_0(X_i) + ∑ t^j Δ_j(X_i)` into
   `p` yields a formal polynomial in `t` whose `k`-th coefficient has total degree
   `≤ D₀(δ) * (k + d)`.
4. Discrete Cauchy extraction over roots of unity bounds the `k`-th coefficient by `C^d / 2^k`,
   so truncating at `K = O(d + log(1/ε))` yields a `(δ, ε)`-robust polynomial of degree
   `O_δ(d + log(1/ε))`.

## Main results

* `Papers.arxiv_2407_08385.theorem_2_8_sherstov_robustification`: every degree-`d` polynomial
  bounded by `1` on `{0,1}^n` admits a `(δ, ε)`-robust polynomial of degree `O_δ(d + log(1/ε))`.
* `Papers.arxiv_2407_08385.theorem_2_6_robust_comp`:
  `adeg_{1/3}(f ∘ g) ≤ C * adeg_{1/3}(f) * adeg_{1/3}(g)` for a universal constant `C`.
-/

public section

namespace Papers.arxiv_2407_08385

open Finset Polynomial Cslib Cslib.BitString Cslib.QueryComplexity
open scoped NNReal

/-! ### Step 1: Discrete Chebyshev complex bound for univariate polynomials -/

private theorem chebyshev_T_deg_lc :
    ∀ k : ℕ, 1 ≤ k →
      (Chebyshev.T ℂ k).natDegree = k ∧ (Chebyshev.T ℂ k).leadingCoeff = (2 : ℂ) ^ (k - 1) := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => omega
    | 1 => simp
    | 2 =>
      have h2 : Chebyshev.T ℂ 2 = 2 * X ^ 2 - 1 := by
        have := Chebyshev.T_add_two ℂ 0
        norm_num at this
        simpa [pow_two, mul_assoc] using this
      rw [Nat.cast_ofNat, h2]
      have h2x : (2 * X ^ 2 : ℂ[X]).natDegree = 2 := by
        rw [show (2 : ℂ[X]) = C 2 from (map_ofNat C 2).symm,
          natDegree_C_mul_X_pow 2 2 (by norm_num)]
      have hdeg : (2 * X ^ 2 - 1 : ℂ[X]).natDegree = 2 := by
        rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [h2x]; simp), h2x]
      refine ⟨hdeg, ?_⟩
      rw [leadingCoeff, hdeg, coeff_sub, coeff_ofNat_mul, coeff_X_pow_self, coeff_one]
      norm_num
    | k + 3 =>
      have h1 : (Chebyshev.T ℂ ((k : ℤ) + 2)).natDegree = k + 2 ∧
          (Chebyshev.T ℂ ((k : ℤ) + 2)).leadingCoeff = (2 : ℂ) ^ (k + 1) := by
        simpa [Nat.cast_add] using ih (k + 2) (by omega) (by omega)
      have h0 : (Chebyshev.T ℂ ((k : ℤ) + 1)).natDegree = k + 1 ∧
          (Chebyshev.T ℂ ((k : ℤ) + 1)).leadingCoeff = (2 : ℂ) ^ k := by
        simpa [Nat.cast_add] using ih (k + 1) (by omega) (by omega)
      have hrec : Chebyshev.T ℂ ((k : ℤ) + 3) =
          2 * X * Chebyshev.T ℂ ((k : ℤ) + 2) - Chebyshev.T ℂ ((k : ℤ) + 1) := by
        simpa [add_assoc] using Chebyshev.T_add_two ℂ ((k : ℤ) + 1)
      have hne2 : (2 * X : ℂ[X]) ≠ 0 := by
        intro h0'; have := congrArg (fun p : ℂ[X] => p.coeff 1) h0'; simp at this
      have hneT : Chebyshev.T ℂ ((k : ℤ) + 2) ≠ 0 := by
        intro h0'; have := h1.2; rw [h0', leadingCoeff_zero] at this
        exact pow_ne_zero _ (by norm_num : (2 : ℂ) ≠ 0) this.symm
      have hdeg2X : (2 * X : ℂ[X]).natDegree = 1 := by simp
      have hmul_deg : (2 * X * Chebyshev.T ℂ ((k : ℤ) + 2)).natDegree = k + 3 := by
        rw [natDegree_mul hne2 hneT, hdeg2X, h1.1]; omega
      have hdeg : (Chebyshev.T ℂ ((k : ℤ) + 3)).natDegree = k + 3 := by
        rw [hrec, natDegree_sub_eq_left_of_natDegree_lt (by rw [hmul_deg, h0.1]; omega), hmul_deg]
      simp only [Nat.cast_add, Nat.cast_ofNat]
      refine ⟨hdeg, ?_⟩
      rw [leadingCoeff, hdeg, hrec, coeff_sub,
        coeff_eq_zero_of_natDegree_lt (p := Chebyshev.T ℂ ((k : ℤ) + 1)) (by rw [h0.1]; omega),
        sub_zero]
      have hlc2X : (2 * X : ℂ[X]).leadingCoeff = 2 := by
        rw [leadingCoeff, hdeg2X, coeff_ofNat_mul, coeff_X_one, mul_one]
      have hlc_mul : (2 * X * Chebyshev.T ℂ ((k : ℤ) + 2)).coeff (k + 3) =
          (2 * X * Chebyshev.T ℂ ((k : ℤ) + 2)).leadingCoeff := by rw [← hmul_deg]; rfl
      rw [hlc_mul, leadingCoeff_mul, hlc2X, h1.2, ← pow_succ']
      rfl

/-- Every complex polynomial of degree at most `d` is a linear combination of Chebyshev polynomials
`T ℂ 0, ..., T ℂ d`. -/
private theorem exists_chebyshev_expansion {d : ℕ} (h : ℂ[X]) (hd : h.natDegree ≤ d) :
    ∃ b : Fin (d + 1) → ℂ, h = ∑ k : Fin (d + 1), C (b k) * Chebyshev.T ℂ k.1 := by
  induction d generalizing h with
  | zero =>
    refine ⟨fun _ => h.coeff 0, ?_⟩
    rw [Fin.sum_univ_one]
    simp only [Fin.val_zero, Nat.cast_zero, Chebyshev.T_zero, mul_one]
    exact eq_C_of_natDegree_eq_zero (Nat.le_zero.1 hd)
  | succ d ih =>
    by_cases hlt : h.natDegree ≤ d
    · obtain ⟨b, hb⟩ := ih h hlt
      refine ⟨fun k => if hk : k.1 ≤ d then b ⟨k.1, Nat.lt_succ_of_le hk⟩ else 0, ?_⟩
      rw [Fin.sum_univ_castSucc, hb]
      simp only [Fin.val_castSucc, Fin.val_last, not_le.2 (Nat.lt_succ_self d), ↓reduceDIte,
        map_zero, zero_mul, add_zero]
      refine sum_congr rfl fun k _ => ?_
      have hk : k.1 ≤ d := Nat.le_of_lt_succ k.2
      simp [hk]
    · have heq : h.natDegree = d + 1 := by omega
      have hT := chebyshev_T_deg_lc (d + 1) (Nat.succ_pos d)
      have hT_deg : (Chebyshev.T ℂ (d + 1)).natDegree = d + 1 := by simpa using hT.1
      have hT_lc : (Chebyshev.T ℂ (d + 1)).leadingCoeff = (2 : ℂ) ^ d := by simpa using hT.2
      have hlc_ne : (2 : ℂ) ^ d ≠ 0 := pow_ne_zero d (by norm_num)
      set c : ℂ := h.leadingCoeff / (2 : ℂ) ^ d
      set h' : ℂ[X] := h - C c * Chebyshev.T ℂ (d + 1)
      have hh'_deg : h'.natDegree ≤ d := by
        refine natDegree_le_iff_coeff_eq_zero.2 fun k hk => ?_
        have hgt : d + 1 ≤ k := by omega
        rcases hgt.eq_or_lt with rfl | hstrict
        · simp only [h', coeff_sub, coeff_C_mul]
          have h1 : h.coeff (d + 1) = h.leadingCoeff := by rw [← heq]; rfl
          have h2 : (Chebyshev.T ℂ (d + 1)).coeff (d + 1) = (2 : ℂ) ^ d := by
            rw [← hT_deg, ← hT_lc]; rfl
          rw [h1, h2]
          dsimp only [c]
          rw [div_mul_cancel₀ _ hlc_ne, sub_self]
        · simp only [h', coeff_sub, coeff_C_mul,
            coeff_eq_zero_of_natDegree_lt (by omega : h.natDegree < k),
            coeff_eq_zero_of_natDegree_lt (by omega : (Chebyshev.T ℂ (d + 1)).natDegree < k),
            mul_zero, sub_self]
      obtain ⟨b, hb⟩ := ih h' hh'_deg
      refine ⟨Fin.snoc b c, ?_⟩
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
      rw [← hb]
      simp [h']

/-- Growth bound for Chebyshev polynomials on `ℂ`: `‖(T ℂ k).eval z‖ ≤ (2 * ‖z‖ + 1) ^ k`. -/
private theorem norm_eval_T_complex_le (k : ℕ) (z : ℂ) :
    ‖(Chebyshev.T ℂ k).eval z‖ ≤ (2 * ‖z‖ + 1) ^ k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simp
    | 1 =>
      simp only [Nat.cast_one, Chebyshev.T_one, eval_X, pow_one]
      linarith [norm_nonneg z]
    | k + 2 =>
      rw [show ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 by push_cast; rfl]
      have hrec : (Chebyshev.T ℂ ((k : ℤ) + 2)).eval z =
          2 * z * (Chebyshev.T ℂ ((k : ℤ) + 1)).eval z - (Chebyshev.T ℂ k).eval z := by
        simp only [Chebyshev.T_add_two, eval_sub, eval_mul, eval_ofNat, eval_X]
      rw [hrec]
      have h1 : ‖(Chebyshev.T ℂ ((k : ℤ) + 1)).eval z‖ ≤ (2 * ‖z‖ + 1) ^ (k + 1) := by
        simpa [Nat.cast_add] using ih (k + 1) (by omega)
      have h2 := ih k (by omega)
      have hbase : 1 ≤ 2 * ‖z‖ + 1 := by linarith [norm_nonneg z]
      calc ‖2 * z * (Chebyshev.T ℂ ((k : ℤ) + 1)).eval z - (Chebyshev.T ℂ k).eval z‖
          ≤ ‖2 * z * (Chebyshev.T ℂ ((k : ℤ) + 1)).eval z‖ + ‖(Chebyshev.T ℂ k).eval z‖ :=
            norm_sub_le _ _
        _ = 2 * ‖z‖ * ‖(Chebyshev.T ℂ ((k : ℤ) + 1)).eval z‖ + ‖(Chebyshev.T ℂ k).eval z‖ := by
            simp
        _ ≤ 2 * ‖z‖ * (2 * ‖z‖ + 1) ^ (k + 1) + (2 * ‖z‖ + 1) ^ k := by gcongr
        _ ≤ 2 * ‖z‖ * (2 * ‖z‖ + 1) ^ (k + 1) + (2 * ‖z‖ + 1) ^ (k + 1) := by
            have : (2 * ‖z‖ + 1) ^ k ≤ (2 * ‖z‖ + 1) ^ (k + 1) :=
              pow_le_pow_right₀ hbase (Nat.le_succ k)
            linarith
        _ = (2 * ‖z‖ + 1) ^ (k + 2) := by rw [pow_succ]; ring

/-- Discrete root-of-unity sum: for `M ≥ 1` and `r : ℤ`, `∑_{m=0}^{M-1} exp(2 π i r m / M)` equals
`M` when `M ∣ r` and `0` otherwise. -/
private theorem sum_exp_root_of_unity {M : ℕ} (hM : 0 < M) (r : ℤ) :
    ∑ m ∈ range M, Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (m : ℂ) / (M : ℂ)) =
      if (M : ℤ) ∣ r then (M : ℂ) else 0 := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) / (M : ℂ))
  have hpow (m : ℕ) : Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (m : ℂ) / (M : ℂ)) =
      ζ ^ m := by
    rw [← Complex.exp_nat_mul]
    congr 1; ring
  simp_rw [hpow]
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  by_cases hdvd : (M : ℤ) ∣ r
  · simp only [hdvd, ↓reduceIte]
    obtain ⟨q, rfl⟩ := hdvd
    have hζ1 : ζ = 1 := by
      dsimp only [ζ]
      rw [Int.cast_mul, Int.cast_natCast]
      have : 2 * Real.pi * Complex.I * ((M : ℂ) * (q : ℂ)) / (M : ℂ) =
          (q : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hM0]
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    simp [hζ1]
  · simp only [hdvd, ↓reduceIte]
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨q, hq⟩ := h1
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hdiv : (r : ℂ) / (M : ℂ) = (q : ℂ) := by
        have hmul : (r : ℂ) / (M : ℂ) * (2 * Real.pi * Complex.I) =
            (q : ℂ) * (2 * Real.pi * Complex.I) := by
          calc (r : ℂ) / (M : ℂ) * (2 * Real.pi * Complex.I)
              = 2 * Real.pi * Complex.I * (r : ℂ) / (M : ℂ) := by ring
            _ = (q : ℂ) * (2 * Real.pi * Complex.I) := hq
        exact mul_right_cancel₀ hpi hmul
      have hrq : (r : ℂ) = (M : ℂ) * (q : ℂ) := by
        rw [div_eq_iff hM0] at hdiv; linear_combination hdiv
      have hrqZ : r = (M : ℤ) * q := by exact_mod_cast hrq
      exact hdvd ⟨q, hrqZ⟩
    have hζM : ζ ^ M = 1 := by
      dsimp only [ζ]
      rw [← Complex.exp_nat_mul]
      have : (M : ℂ) * (2 * Real.pi * Complex.I * (r : ℂ) / (M : ℂ)) =
          (r : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hM0]
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    rw [geom_sum_eq hζ_ne, hζM, sub_self, zero_div]

/-- Discrete cosine orthogonality on `2N` equally spaced angles `m π / N` (`m < 2N`) for
`0 ≤ j, k < N`. -/
private theorem sum_cos_mul_cos_grid {N j k : ℕ} (hj : j < N) (hk : k < N) :
    ∑ m ∈ range (2 * N),
      (Real.cos ((j : ℝ) * ((m : ℝ) * Real.pi / N)) : ℂ) *
        (Real.cos ((k : ℝ) * ((m : ℝ) * Real.pi / N)) : ℂ) =
      if j = k then (if j = 0 then (2 * N : ℂ) else (N : ℂ)) else 0 := by
  have hN : 0 < N := by omega
  have h2N : 0 < 2 * N := by omega
  have hcos (a m : ℕ) : (Real.cos ((a : ℝ) * ((m : ℝ) * Real.pi / N)) : ℂ) =
      (Complex.exp (2 * Real.pi * Complex.I * ((a : ℤ) : ℂ) * (m : ℂ) / ((2 * N : ℕ) : ℂ)) +
       Complex.exp (2 * Real.pi * Complex.I * ((-(a : ℤ) : ℤ) : ℂ) *
         (m : ℂ) / ((2 * N : ℕ) : ℂ))) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos]
    have harg : (((a : ℝ) * ((m : ℝ) * Real.pi / N) : ℝ) : ℂ) * Complex.I =
        2 * Real.pi * Complex.I * ((a : ℤ) : ℂ) * (m : ℂ) / ((2 * N : ℕ) : ℂ) := by
      push_cast
      have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
      field_simp [hN0]
    have harg_neg : (-(((a : ℝ) * ((m : ℝ) * Real.pi / N) : ℝ) : ℂ)) * Complex.I =
        2 * Real.pi * Complex.I * ((-(a : ℤ) : ℤ) : ℂ) * (m : ℂ) / ((2 * N : ℕ) : ℂ) := by
      rw [neg_mul, harg]; push_cast; ring
    rw [harg, harg_neg]
  simp_rw [hcos]
  have hexp_mul (r₁ r₂ : ℤ) (m : ℕ) :
      Complex.exp (2 * Real.pi * Complex.I * (r₁ : ℂ) * (m : ℂ) / ((2 * N : ℕ) : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (r₂ : ℂ) * (m : ℂ) / ((2 * N : ℕ) : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * ((r₁ +
        r₂ : ℤ) : ℂ) * (m : ℂ) / ((2 * N : ℕ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  have hrew (m : ℕ) :
      ((Complex.exp (2 * Real.pi * Complex.I * ((j : ℤ) : ℂ) * (m : ℂ) / ((2 * N : ℕ) : ℂ)) +
        Complex.exp (2 * Real.pi * Complex.I * ((-(j : ℤ) : ℤ) : ℂ) *
          (m : ℂ) / ((2 * N : ℕ) : ℂ))) / 2) *
      ((Complex.exp (2 * Real.pi * Complex.I * ((k : ℤ) : ℂ) * (m : ℂ) / ((2 * N : ℕ) : ℂ)) +
        Complex.exp (2 * Real.pi * Complex.I * ((-(k : ℤ) : ℤ) : ℂ) *
          (m : ℂ) / ((2 * N : ℕ) : ℂ))) / 2) =
      (Complex.exp (2 * Real.pi * Complex.I * (((j : ℤ) +
        k : ℤ) : ℂ) * (m : ℂ) / ((2 * N : ℕ) : ℂ)) +
       Complex.exp (2 * Real.pi * Complex.I * (((j : ℤ) -
         k : ℤ) : ℂ) * (m : ℂ) / ((2 * N : ℕ) : ℂ)) +
       Complex.exp (2 * Real.pi * Complex.I * ((-(j : ℤ) +
         k : ℤ) : ℂ) * (m : ℂ) / ((2 * N : ℕ) : ℂ)) +
       Complex.exp (2 * Real.pi * Complex.I * ((-(j : ℤ) -
         k : ℤ) : ℂ) * (m : ℂ) / ((2 * N : ℕ) : ℂ))) / 4 := by
    have h1 := hexp_mul (j : ℤ) (k : ℤ) m
    have h2 := hexp_mul (j : ℤ) (-(k : ℤ)) m
    have h3 := hexp_mul (-(j : ℤ)) (k : ℤ) m
    have h4 := hexp_mul (-(j : ℤ)) (-(k : ℤ)) m
    have heq2 : (j : ℤ) + -(k : ℤ) = (j : ℤ) - k := by ring
    have heq4 : -(j : ℤ) + -(k : ℤ) = -(j : ℤ) - k := by ring
    rw [heq2] at h2
    rw [heq4] at h4
    linear_combination (h1 + h2 + h3 + h4) / 4
  simp_rw [hrew, ← sum_div, sum_add_distrib, sum_exp_root_of_unity h2N]
  have hdvd_iff (a : ℤ) (ha1 : -(2 * (N : ℤ)) < a) (ha2 : a < 2 * (N : ℤ)) :
      ((2 * N : ℕ) : ℤ) ∣ a ↔ a = 0 := by
    constructor
    · rintro ⟨q, rfl⟩
      have : q = 0 := by push_cast at ha1 ha2; nlinarith
      simp [this]
    · rintro rfl; exact dvd_zero _
  have h1 : ((2 * N : ℕ) : ℤ) ∣ ((j : ℤ) + k) ↔ j = 0 ∧ k = 0 := by
    rw [hdvd_iff _ (by omega) (by omega)]; omega
  have h2 : ((2 * N : ℕ) : ℤ) ∣ ((j : ℤ) - k) ↔ j = k := by
    rw [hdvd_iff _ (by omega) (by omega)]; omega
  have h3 : ((2 * N : ℕ) : ℤ) ∣ (-(j : ℤ) + k) ↔ j = k := by
    rw [hdvd_iff _ (by omega) (by omega)]; omega
  have h4 : ((2 * N : ℕ) : ℤ) ∣ (-(j : ℤ) - k) ↔ j = 0 ∧ k = 0 := by
    rw [hdvd_iff _ (by omega) (by omega)]; omega
  simp only [h1, h2, h3, h4]
  by_cases hjk : j = k
  · subst hjk
    by_cases hj0 : j = 0
    · subst hj0; simp; ring
    · simp [hj0]; ring
  · have hne0 : ¬(j = 0 ∧ k = 0) := fun ⟨h1, h2⟩ => hjk (h1.trans h2.symm)
    simp [hjk, hne0]

/-- Univariate complex polynomial bound from its real `[-1, 1]` supremum:
if `h : ℂ[X]` has `natDegree ≤ d` and `‖h.eval (u : ℂ)‖ ≤ M` for all `u ∈ [-1, 1]`, then
`‖h.eval z‖ ≤ 2 * (d + 1) * M * (2 * ‖z‖ + 1) ^ d` for every `z : ℂ`. -/
private theorem norm_eval_complex_le_of_Icc {d : ℕ} {h : ℂ[X]} (hd : h.natDegree ≤ d) {M : ℝ}
    (hM : ∀ u ∈ Set.Icc (-1 : ℝ) 1, ‖h.eval (u : ℂ)‖ ≤ M) (z : ℂ) :
    ‖h.eval z‖ ≤ 2 * (d + 1 : ℝ) * M * (2 * ‖z‖ + 1) ^ d := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨by norm_num, by norm_num⟩)
  let N : ℕ := d + 1
  obtain ⟨b, hb⟩ := exists_chebyshev_expansion h hd
  have hN_pos : 0 < N := Nat.succ_pos d
  have hNR_pos : (0 : ℝ) < N := by positivity
  -- Extract Chebyshev coefficient bounds `‖b j‖ ≤ 2 * M` using discrete orthogonality on `2N`
  -- nodes.
  have hb_bound (j : Fin N) : ‖b j‖ ≤ 2 * M := by
    have heval (m : ℕ) :
        h.eval ((Real.cos ((m : ℝ) * Real.pi / N) : ℝ) : ℂ) =
          ∑ k : Fin N, b k * (Real.cos ((k.1 : ℝ) * ((m : ℝ) * Real.pi / N)) : ℂ) := by
      rw [hb, eval_finsetSum]
      refine sum_congr rfl fun k _ => ?_
      simp only [eval_mul, eval_C]
      congr 1
      have hTreal := Chebyshev.T_real_cos ((m : ℝ) * Real.pi / N) (k.1 : ℤ)
      have hmap : (Chebyshev.T ℂ k.1).eval ((Real.cos ((m : ℝ) * Real.pi / N) : ℝ) : ℂ) =
          (((Chebyshev.T ℝ k.1).eval (Real.cos ((m : ℝ) * Real.pi / N)) : ℝ) : ℂ) := by
        rw [← Chebyshev.map_T (f := Complex.ofRealHom)]
        exact Polynomial.eval_map_apply (f := Complex.ofRealHom) (p := Chebyshev.T ℝ k.1)
          (x := Real.cos ((m : ℝ) * Real.pi / N))
      rw [hmap]
      simp [hTreal]
    have hcoeff_eq :
        ∑ m ∈ range (2 * N),
          h.eval ((Real.cos ((m : ℝ) * Real.pi / N) : ℝ) : ℂ) *
            (Real.cos ((j.1 : ℝ) * ((m : ℝ) * Real.pi / N)) : ℂ) =
        b j * (if j.1 = 0 then (2 * N : ℂ) else (N : ℂ)) := by
      simp_rw [heval, sum_mul]
      rw [sum_comm]
      have hinner (k : Fin N) :
          ∑ m ∈ range (2 * N),
            b k * (Real.cos ((k.1 : ℝ) * ((m : ℝ) * Real.pi / N)) : ℂ) *
              (Real.cos ((j.1 : ℝ) * ((m : ℝ) * Real.pi / N)) : ℂ) =
          b k * (if k.1 = j.1 then (if k.1 = 0 then (2 * N : ℂ) else (N : ℂ)) else 0) := by
        simp_rw [mul_assoc, ← mul_sum]
        rw [sum_cos_mul_cos_grid k.2 j.2]
      simp_rw [hinner]
      rw [sum_eq_single j]
      · simp
      · intro k _ hkj
        have hne : k.1 ≠ j.1 := fun h => hkj (Fin.ext h)
        simp [hne]
      · simp
    have hsum_norm : ‖∑ m ∈ range (2 * N),
        h.eval ((Real.cos ((m : ℝ) * Real.pi / N) : ℝ) : ℂ) *
          (Real.cos ((j.1 : ℝ) * ((m : ℝ) * Real.pi / N)) : ℂ)‖ ≤ 2 * (N : ℝ) * M := by
      calc _ ≤ ∑ m ∈ range (2 * N),
            ‖h.eval ((Real.cos ((m : ℝ) * Real.pi / N) : ℝ) : ℂ) *
              (Real.cos ((j.1 : ℝ) * ((m : ℝ) * Real.pi / N)) : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ _m ∈ range (2 * N), M := by
            refine sum_le_sum fun m _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have h1 := hM (Real.cos ((m : ℝ) * Real.pi / N))
              ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
            have h2 : |Real.cos ((j.1 : ℝ) * ((m : ℝ) * Real.pi / N))| ≤ 1 :=
              Real.abs_cos_le_one _
            nlinarith [norm_nonneg (h.eval ((Real.cos ((m : ℝ) * Real.pi / N) : ℝ) : ℂ))]
        _ = 2 * (N : ℝ) * M := by simp
    rw [hcoeff_eq, norm_mul] at hsum_norm
    by_cases hj0 : j.1 = 0
    · simp only [hj0, ↓reduceIte] at hsum_norm
      have hnorm2N : ‖(2 * (N : ℂ))‖ = 2 * (N : ℝ) := by
        rw [norm_mul, Complex.norm_ofNat, Complex.norm_natCast]
      rw [hnorm2N] at hsum_norm
      nlinarith
    · simp only [hj0, ↓reduceIte] at hsum_norm
      rw [Complex.norm_natCast] at hsum_norm
      nlinarith
  -- Sum the Chebyshev expansion at `z`.
  rw [hb, eval_finsetSum]
  have hbase : 1 ≤ 2 * ‖z‖ + 1 := by linarith [norm_nonneg z]
  calc ‖∑ k : Fin N, (C (b k) * Chebyshev.T ℂ k.1).eval z‖
      ≤ ∑ k : Fin N, ‖(C (b k) * Chebyshev.T ℂ k.1).eval z‖ := norm_sum_le _ _
    _ ≤ ∑ _k : Fin N, (2 * M * (2 * ‖z‖ + 1) ^ d) := by
        refine sum_le_sum fun k _ => ?_
        simp only [eval_mul, eval_C, norm_mul]
        have h1 : ‖b k‖ ≤ 2 * M := hb_bound k
        have h2 : ‖(Chebyshev.T ℂ k.1).eval z‖ ≤ (2 * ‖z‖ + 1) ^ d :=
          (norm_eval_T_complex_le k.1 z).trans (pow_le_pow_right₀ hbase (Nat.le_of_lt_succ k.2))
        exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = 2 * (d + 1 : ℝ) * M * (2 * ‖z‖ + 1) ^ d := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, N]
        push_cast; ring

/-! ### Step 2: Multilinear lift of `lowDegree` and complex cube bound -/

/-- Every `p ∈ lowDegree ℝ (Fin n) d` is represented by an explicit multilinear polynomial
`P = ∑_{#S ≤ d} c_S ∏_{i ∈ S} X i` of total degree at most `d`. -/
private theorem exists_multilinear_rep {n d : ℕ} {p : BitString n → ℝ}
    (hp : p ∈ lowDegree ℝ (Fin n) d) :
    ∃ c : Finset (Fin n) → ℝ,
      (∀ S, d < #S → c S = 0) ∧
      ∀ x : BitString n,
        ∑ S : Finset (Fin n), c S * (∏ i ∈ S, bitVal ℝ (x i)) = p x := by
  classical
  induction hp using Submodule.span_induction with
  | zero => exact ⟨0, fun _ _ => rfl, fun _ => by simp⟩
  | mem _ h =>
    obtain ⟨S₀, hS₀, rfl⟩ := h
    have hS0_le : #S₀ ≤ d := hS₀
    refine ⟨fun S => if S = S₀ then 1 else 0, fun S hS => by
      have : S ≠ S₀ := fun h => by subst h; omega
      simp [this], fun x => ?_⟩
    rw [sum_eq_single S₀]
    · simp [BitString.monomial]
    · intro S _ hne; simp [hne]
    · simp
  | add p₁ p₂ _ _ ih₁ ih₂ =>
    obtain ⟨c₁, hd₁, h₁⟩ := ih₁
    obtain ⟨c₂, hd₂, h₂⟩ := ih₂
    refine ⟨fun S => c₁ S + c₂ S, fun S hS => by simp [hd₁ S hS, hd₂ S hS], fun x => ?_⟩
    simp only [add_mul, sum_add_distrib, h₁ x, h₂ x, Pi.add_apply]
  | smul a p _ ih =>
    obtain ⟨c, hd, h⟩ := ih
    refine ⟨fun S => a * c S, fun S hS => by simp [hd S hS], fun x => ?_⟩
    simp only [mul_assoc, ← mul_sum, h x, Pi.smul_apply, smul_eq_mul]

/-- The multilinear polynomial `∑_S c_S ∏_{i ∈ S} X i` evaluated at `w : Fin n → ℝ` equals the
Bernoulli expectation of its values on `{0,1}^n`. -/
private theorem eval_multilinear_eq_bernoulli {n : ℕ} (c : Finset (Fin n) → ℝ) (w : Fin n → ℝ) :
    ∑ S : Finset (Fin n), c S * (∏ i ∈ S, w i) =
      ∑ x : BitString n,
        (∏ i : Fin n, if x i then w i else 1 - w i) *
          (∑ S : Finset (Fin n), c S * (∏ i ∈ S, bitVal ℝ (x i))) := by
  classical
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  have hmon : ∑ x : BitString n,
      (∏ i : Fin n, if x i then w i else 1 - w i) * (c S * ∏ i ∈ S, bitVal ℝ (x i)) =
      c S * ∑ x : BitString n,
        ∏ i : Fin n, (if x i then w i else 1 - w i) * (if i ∈ S then bitVal ℝ (x i) else 1) := by
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [prod_mul_distrib, prod_ite_mem, univ_inter]
    ring
  rw [hmon]
  congr 1
  rw [← Fintype.prod_sum (fun (i : Fin n) (b : Bool) =>
    (if b then w i else 1 - w i) * (if i ∈ S then bitVal ℝ b else 1))]
  have hfac (i : Fin n) :
      (∑ b : Bool, (if b then w i else 1 - w i) * (if i ∈ S then bitVal ℝ b else 1)) =
        if i ∈ S then w i else 1 := by
    by_cases hi : i ∈ S <;> simp [hi]
  simp_rw [hfac, prod_ite_mem, univ_inter]

/-- Multilinear complex bound: if `P = ∑_{#S ≤ d} c_S ∏_{i ∈ S} X i` is bounded by `1` on
`{0,1}^n`, then at every `z : Fin n → ℂ` with `‖z i‖ ≤ 3`,
`‖∑ S, (c S : ℂ) * ∏ i ∈ S, z i‖ ≤ 4 * (d + 1)^2 * 165^d`. -/
private theorem norm_multilinear_complex_le {n d : ℕ} (c : Finset (Fin n) → ℝ)
    (hdeg : ∀ S, d < #S → c S = 0)
    (hbool : ∀ x : BitString n, |∑ S : Finset (Fin n), c S * (∏ i ∈ S, bitVal ℝ (x i))| ≤ 1)
    (z : Fin n → ℂ) (hz : ∀ i, ‖z i‖ ≤ 3) :
    ‖∑ S : Finset (Fin n), (c S : ℂ) * (∏ i ∈ S, z i)‖ ≤ 4 * (d + 1 : ℝ) ^ 2 * 165 ^ d := by
  classical
  -- First bound real inputs `w : Fin n → ℝ` with `|w i| ≤ 6`:
  -- `h₁(s) = P(1/2 + (w - 1/2) * s / 13)` lies in `[-1, 1]` on `s ∈ [-1, 1]`.
  have hreal_bound (w : Fin n → ℝ) (hw : ∀ i, |w i| ≤ 6) :
      |∑ S : Finset (Fin n), c S * (∏ i ∈ S, w i)| ≤ 2 * (d + 1 : ℝ) * 27 ^ d := by
    let q : ℂ[X] := ∑ S : Finset (Fin n),
      C (c S : ℂ) * ∏ i ∈ S, (C (1 / 2 : ℂ) + C (((w i - 1 / 2) / 13 : ℝ) : ℂ) * X)
    have hq_deg : q.natDegree ≤ d := by
      refine (natDegree_sum_le _ _).trans ((Finset.fold_max_le d).2 ⟨Nat.zero_le _, fun S _ => ?_⟩)
      by_cases hS : d < #S
      · simp [hdeg S hS]
      · refine (natDegree_C_mul_le _ _).trans ?_
        refine (natDegree_prod_le _ _).trans ?_
        have hsum : ∑ i ∈ S, (C (1 / 2 : ℂ) + C (((w i - 1 / 2) / 13 : ℝ) : ℂ) * X).natDegree ≤
            ∑ _i ∈ S, 1 := sum_le_sum fun i _ =>
          (natDegree_add_le _ _).trans (max_le (by simp)
            ((natDegree_C_mul_le _ _).trans natDegree_X_le))
        exact hsum.trans (by simp; omega)
    have hq_Icc (u : ℝ) (hu : u ∈ Set.Icc (-1 : ℝ) 1) : ‖q.eval (u : ℂ)‖ ≤ 1 := by
      set v : Fin n → ℝ := fun i => 1 / 2 + (w i - 1 / 2) / 13 * u
      have hv_Icc (i : Fin n) : 0 ≤ v i ∧ v i ≤ 1 := by
        have hwi := abs_le.1 (hw i)
        have hu1 := hu.1
        have hu2 := hu.2
        have habs : |(w i - 1 / 2) / 13 * u| ≤ 1 / 2 := by
          rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 13)]
          have h1 : |w i - 1 / 2| ≤ 13 / 2 := by rw [abs_le]; constructor <;> linarith
          have h2 : |u| ≤ 1 := abs_le.2 hu
          nlinarith [abs_nonneg (w i - 1 / 2), abs_nonneg u]
        have := abs_le.1 habs
        constructor <;> dsimp only [v] <;> linarith
      have hqe : q.eval (u : ℂ) = ((∑ S : Finset (Fin n), c S * (∏ i ∈ S, v i) : ℝ) : ℂ) := by
        simp only [q, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_add, eval_X,
          Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_prod]
        refine sum_congr rfl fun S _ => congrArg ((c S : ℂ) * ·) (prod_congr rfl fun i _ => ?_)
        simp only [v]; push_cast; ring
      rw [hqe, Complex.norm_real, Real.norm_eq_abs, eval_multilinear_eq_bernoulli]
      calc |∑ x : BitString n, (∏ i : Fin n, if x i then v i else 1 - v i) *
              (∑ S : Finset (Fin n), c S * ∏ i ∈ S, bitVal ℝ (x i))|
          ≤ ∑ x : BitString n, |(∏ i : Fin n, if x i then v i else 1 - v i) *
              (∑ S : Finset (Fin n), c S * ∏ i ∈ S, bitVal ℝ (x i))| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ x : BitString n, (∏ i : Fin n, if x i then v i else 1 - v i) * 1 := by
            refine sum_le_sum fun x _ => ?_
            have hw_nn : 0 ≤ ∏ i : Fin n, if x i then v i else 1 - v i :=
              prod_nonneg fun i _ => by cases x i <;> simp [(hv_Icc i).1, sub_nonneg.2 (hv_Icc i).2]
            rw [abs_mul, abs_of_nonneg hw_nn]
            exact mul_le_mul_of_nonneg_left (hbool x) hw_nn
        _ = 1 := by simp [sum_bernoulliWeight]
    have h13 := norm_eval_complex_le_of_Icc hq_deg hq_Icc (13 : ℂ)
    have hq13 : q.eval (13 : ℂ) = ((∑ S : Finset (Fin n), c S * (∏ i ∈ S, w i) : ℝ) : ℂ) := by
      simp only [q, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_add, eval_X,
        Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_prod]
      refine sum_congr rfl fun S _ => congrArg ((c S : ℂ) * ·) (prod_congr rfl fun i _ => ?_)
      push_cast; ring
    rw [hq13, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat] at h13
    norm_num at h13
    exact h13
  -- Second, for complex `z i = (z i).re + I * (z i).im`, apply univariate bound to
  -- `h₂(s) = P(re z + s * im z)` at `s = I` (since `|re z_i + u * im z_i| ≤ 6` for `u ∈ [-1, 1]`).
  let q₂ : ℂ[X] := ∑ S : Finset (Fin n),
    C (c S : ℂ) * ∏ i ∈ S, (C ((z i).re : ℂ) + C ((z i).im : ℂ) * X)
  have hq₂_deg : q₂.natDegree ≤ d := by
    refine (natDegree_sum_le _ _).trans ((Finset.fold_max_le d).2 ⟨Nat.zero_le _, fun S _ => ?_⟩)
    by_cases hS : d < #S
    · simp [hdeg S hS]
    · refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
      have hsum : ∑ i ∈ S, (C ((z i).re : ℂ) + C ((z i).im : ℂ) * X).natDegree ≤
          ∑ _i ∈ S, 1 := sum_le_sum fun i _ =>
        (natDegree_add_le _ _).trans (max_le (by simp)
          ((natDegree_C_mul_le _ _).trans natDegree_X_le))
      exact hsum.trans (by simp; omega)
  have hq₂_Icc (u : ℝ) (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
      ‖q₂.eval (u : ℂ)‖ ≤ 2 * (d + 1 : ℝ) * 27 ^ d := by
    set w : Fin n → ℝ := fun i => (z i).re + (z i).im * u
    have hw (i : Fin n) : |w i| ≤ 6 := by
      have hre : |(z i).re| ≤ 3 := (Complex.abs_re_le_norm (z i)).trans (hz i)
      have him : |(z i).im| ≤ 3 := (Complex.abs_im_le_norm (z i)).trans (hz i)
      have hu1 : |u| ≤ 1 := abs_le.2 hu
      calc |(z i).re + (z i).im * u| ≤ |(z i).re| + |(z i).im * u| := abs_add_le _ _
        _ = |(z i).re| + |(z i).im| * |u| := by rw [abs_mul]
        _ ≤ 3 + 3 * 1 := by nlinarith [abs_nonneg (z i).im]
        _ = 6 := by norm_num
    have hqe : q₂.eval (u : ℂ) = ((∑ S : Finset (Fin n), c S * (∏ i ∈ S, w i) : ℝ) : ℂ) := by
      simp only [q₂, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_add, eval_X,
        Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_prod]
      refine sum_congr rfl fun S _ => congrArg ((c S : ℂ) * ·) (prod_congr rfl fun i _ => ?_)
      simp only [w]; push_cast; ring
    rw [hqe, Complex.norm_real, Real.norm_eq_abs]
    exact hreal_bound w hw
  have hI := norm_eval_complex_le_of_Icc hq₂_deg hq₂_Icc Complex.I
  have hq₂_I : q₂.eval Complex.I = ∑ S : Finset (Fin n), (c S : ℂ) * (∏ i ∈ S, z i) := by
    simp only [q₂, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_add, eval_X]
    refine sum_congr rfl fun S _ => congrArg ((c S : ℂ) * ·) (prod_congr rfl fun i _ => ?_)
    exact Complex.re_add_im (z i)
  rw [hq₂_I, Complex.norm_I] at hI
  have h81 : (2 * (1 : ℝ) + 1) ^ d * 27 ^ d = 81 ^ d := by
    rw [← mul_pow]; norm_num
  have hle81 : (81 : ℝ) ^ d ≤ 165 ^ d := pow_le_pow_left₀ (by norm_num) (by norm_num) d
  calc ‖∑ S : Finset (Fin n), (c S : ℂ) * ∏ i ∈ S, z i‖
      ≤ 2 * (d + 1 : ℝ) * (2 * (d + 1 : ℝ) * 27 ^ d) * (2 * 1 + 1) ^ d := hI
    _ = 4 * (d + 1 : ℝ) ^ 2 * ((2 * 1 + 1) ^ d * 27 ^ d) := by ring
    _ = 4 * (d + 1 : ℝ) ^ 2 * 81 ^ d := by rw [h81]
    _ ≤ 4 * (d + 1 : ℝ) ^ 2 * 165 ^ d := by gcongr

/-! ### Step 3: Weighted-degree formal polynomial & discrete Cauchy truncation -/

/-- Weighted degree predicate on `(MvPolynomial (Fin n) ℝ)[X]`: the `k`-th coefficient has total
degree at most `D₀ * (k + r)`. -/
private def HasWeightedDeg {n : ℕ} (D₀ : ℕ) (Q : (MvPolynomial (Fin n) ℝ)[X]) (r : ℕ) : Prop :=
  ∀ k : ℕ, (Q.coeff k).totalDegree ≤ D₀ * (k + r)

private theorem hasWeightedDeg_zero {n : ℕ} (D₀ r : ℕ) :
    HasWeightedDeg (n := n) D₀ 0 r := by
  intro k; simp

private theorem hasWeightedDeg_add {n D₀ r : ℕ} {Q₁ Q₂ : (MvPolynomial (Fin n) ℝ)[X]}
    (h₁ : HasWeightedDeg D₀ Q₁ r) (h₂ : HasWeightedDeg D₀ Q₂ r) :
    HasWeightedDeg D₀ (Q₁ + Q₂) r := fun k => by
  rw [coeff_add]
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le (h₁ k) (h₂ k))

private theorem hasWeightedDeg_sum {ι : Type*} {n D₀ r : ℕ} (s : Finset ι)
    (F : ι → (MvPolynomial (Fin n) ℝ)[X]) (h : ∀ i ∈ s, HasWeightedDeg D₀ (F i) r) :
    HasWeightedDeg D₀ (∑ i ∈ s, F i) r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasWeightedDeg_zero (n := n) D₀ r
  | insert i s hi ih =>
    rw [sum_insert hi]
    exact hasWeightedDeg_add (h i (mem_insert_self i s))
      (ih fun j hj => h j (mem_insert_of_mem hj))

private theorem hasWeightedDeg_smul_C {n D₀ r : ℕ} (a : ℝ) {Q : (MvPolynomial (Fin n) ℝ)[X]}
    (h : HasWeightedDeg D₀ Q r) : HasWeightedDeg D₀ (C (MvPolynomial.C a) * Q) r := fun k => by
  rw [coeff_C_mul]
  exact (MvPolynomial.totalDegree_mul _ _).trans (by simp [h k])

private theorem mvTotalDegree_sum_le {ι σ : Type*} (s : Finset ι)
    (f : ι → MvPolynomial σ ℝ) {B : ℕ} (h : ∀ i ∈ s, (f i).totalDegree ≤ B) :
    (∑ i ∈ s, f i).totalDegree ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (h i (mem_insert_self i s)) (ih fun j hj => h j (mem_insert_of_mem hj)))

private theorem hasWeightedDeg_mul {n D₀ r₁ r₂ : ℕ} {Q₁ Q₂ : (MvPolynomial (Fin n) ℝ)[X]}
    (h₁ : HasWeightedDeg D₀ Q₁ r₁) (h₂ : HasWeightedDeg D₀ Q₂ r₂) :
    HasWeightedDeg D₀ (Q₁ * Q₂) (r₁ + r₂) := fun k => by
  rw [coeff_mul]
  refine mvTotalDegree_sum_le _ _ fun p hp => ?_
  have hpk : p.1 + p.2 = k := Finset.mem_antidiagonal.1 hp
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have := Nat.add_le_add (h₁ p.1) (h₂ p.2)
  calc (Q₁.coeff p.1).totalDegree + (Q₂.coeff p.2).totalDegree
      ≤ D₀ * (p.1 + r₁) + D₀ * (p.2 + r₂) := this
    _ = D₀ * (k + (r₁ + r₂)) := by rw [← hpk]; ring

private theorem hasWeightedDeg_prod {n D₀ : ℕ} (S : Finset (Fin n))
    {Z : Fin n → (MvPolynomial (Fin n) ℝ)[X]} (hZ : ∀ i ∈ S, HasWeightedDeg D₀ (Z i) 1) :
    HasWeightedDeg D₀ (∏ i ∈ S, Z i) (#S) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro k
    rw [prod_empty, coeff_one]
    split_ifs <;> simp
  | insert i S hi ih =>
    rw [prod_insert hi, card_insert_of_notMem hi, Nat.add_comm]
    exact hasWeightedDeg_mul (hZ i (mem_insert_self i S))
      (ih fun j hj => hZ j (mem_insert_of_mem hj))

/-- Total degree of substituting `X i` into a univariate polynomial `q : ℝ[X]` is at most
`q.natDegree`. -/
private theorem totalDegree_aeval_X_le {n : ℕ} (i : Fin n) (q : ℝ[X]) :
    (q.aeval (MvPolynomial.X i : MvPolynomial (Fin n) ℝ)).totalDegree ≤ q.natDegree := by
  rw [aeval_eq_sum_range]
  refine mvTotalDegree_sum_le _ _ fun k hk => ?_
  have hk_le : k ≤ q.natDegree := Nat.lt_succ_iff.1 (mem_range.1 hk)
  refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
  calc ((MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ k).totalDegree
      ≤ k * (MvPolynomial.X i : MvPolynomial (Fin n) ℝ).totalDegree :=
        MvPolynomial.totalDegree_pow _ k
    _ = k := by simp
    _ ≤ q.natDegree := hk_le

/-- Discrete Cauchy coefficient formula: for `F : ℂ[X]` with `F.natDegree < N` (`N ≥ 1`),
`k < N`, and `r > 0`,
`F.coeff k = (1 / (N * r^k)) * ∑_{m=0}^{N-1} exp(-2πi k m / N) * F.eval (r * exp(2πi m / N))`. -/
private theorem coeff_eq_discrete_cauchy {N k : ℕ} (hN : 0 < N) (hk : k < N) {F : ℂ[X]}
    (hF : F.natDegree < N) {r : ℝ} (hr : 0 < r) :
    F.coeff k = ((N : ℂ) * (r : ℂ) ^ k)⁻¹ *
      ∑ m ∈ range N,
        Complex.exp (2 * Real.pi * Complex.I * (-(k : ℤ)) * (m : ℂ) / (N : ℂ)) *
          F.eval ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (N : ℂ))) := by
  have heval (m : ℕ) :
      F.eval ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (N : ℂ))) =
        ∑ j ∈ range N, F.coeff j * (r : ℂ) ^ j *
          Complex.exp (2 * Real.pi * Complex.I * (j : ℤ) * (m : ℂ) / (N : ℂ)) := by
    rw [eval_eq_sum_range' hF]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_pow, ← Complex.exp_nat_mul, ← mul_assoc]
    congr 2; push_cast; ring
  have hinner (j : ℕ) (hj : j ∈ range N) :
      ∑ m ∈ range N,
        Complex.exp (2 * Real.pi * Complex.I * (-(k : ℤ)) * (m : ℂ) / (N : ℂ)) *
          (F.coeff j * (r : ℂ) ^ j *
            Complex.exp (2 * Real.pi * Complex.I * (j : ℤ) * (m : ℂ) / (N : ℂ))) =
      if j = k then F.coeff k * (r : ℂ) ^ k * (N : ℂ) else 0 := by
    have hterm (m : ℕ) :
        Complex.exp (2 * Real.pi * Complex.I * (-(k : ℤ)) * (m : ℂ) / (N : ℂ)) *
          (F.coeff j * (r : ℂ) ^ j *
            Complex.exp (2 * Real.pi * Complex.I * (j : ℤ) * (m : ℂ) / (N : ℂ))) =
        (F.coeff j * (r : ℂ) ^ j) *
          Complex.exp (2 * Real.pi * Complex.I * (((j : ℤ) - k : ℤ) : ℂ) * (m : ℂ) / (N : ℂ)) := by
      have hexp :
          Complex.exp (2 * Real.pi * Complex.I * (-(k : ℤ)) * (m : ℂ) / (N : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * (j : ℤ) * (m : ℂ) / (N : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * (((j : ℤ) - k : ℤ) : ℂ) * (m : ℂ) / (N : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      linear_combination (F.coeff j * (r : ℂ) ^ j) * hexp
    simp_rw [hterm, ← mul_sum, sum_exp_root_of_unity hN]
    have hjN : j < N := mem_range.1 hj
    have hdvd : (N : ℤ) ∣ ((j : ℤ) - k) ↔ j = k := by
      constructor
      · rintro ⟨q, hq⟩
        have hq0 : q = 0 := by nlinarith
        rw [hq0, mul_zero] at hq
        omega
      · rintro rfl; simp
    simp only [hdvd]
    split_ifs with hjk
    · subst hjk; ring
    · simp
  have hsum_eq :
      ∑ m ∈ range N,
        Complex.exp (2 * Real.pi * Complex.I * (-(k : ℤ)) * (m : ℂ) / (N : ℂ)) *
          F.eval ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (N : ℂ))) =
      F.coeff k * (r : ℂ) ^ k * (N : ℂ) := by
    simp_rw [heval, mul_sum]
    rw [sum_comm, sum_congr rfl hinner, sum_ite_eq' (range N) k]
    simp only [mem_range.2 hk, ↓reduceIte]
  rw [hsum_eq]
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hr0 : ((r : ℂ) ^ k) ≠ 0 := pow_ne_zero k (Complex.ofReal_ne_zero.2 hr.ne')
  field_simp [hN0, hr0]

/-- Univariate Bernstein step-function approximators `A j` and increments `Δp j` for `0 < δ < 1/2`:
`A j` maps `[bitVal b - δ, bitVal b + δ]` into `[0, 1]` within `(1/2) * (1/4)^(j+1)` of `bitVal b`,
with degree at most `D₀ * (j + 1)`. -/
private theorem exists_bernstein_step_approx {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∃ (D₀ : ℕ) (A Δp : ℕ → ℝ[X]),
      0 < D₀ ∧
      (∀ j, Δp j = if j = 0 then A 0 else A j - A (j - 1)) ∧
      (∀ j, (Δp j).natDegree ≤ D₀ * (j + 1)) ∧
      (∀ j b y, |y - bitVal ℝ b| ≤ δ →
        |(A j).eval y - bitVal ℝ b| ≤ (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (j + 1) ∧
        0 ≤ (A j).eval y ∧ (A j).eval y ≤ 1) := by
  set α : ℝ := 1 + 2 * δ
  have hα : 0 < α := by positivity
  set γ : ℝ := (1 - 2 * δ) / α
  have hγ0 : 0 < γ := div_pos (by linarith) hα
  have hγ1 : γ ≤ 1 := (div_le_one hα).2 (by linarith)
  set ρ : ℝ := 1 - γ ^ 2
  have hρ0 : 0 ≤ ρ := by nlinarith
  have hρ1 : ρ < 1 := by nlinarith
  obtain ⟨c₀, hc₀_pos, hc₀_le⟩ : ∃ c₀ : ℕ, 0 < c₀ ∧ ρ ^ c₀ ≤ 1 / 4 := by
    have htend : Filter.Tendsto (fun k : ℕ => ρ ^ k) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1
    have hev := (tendsto_order.1 htend).2 (1 / 4) (by norm_num)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨M, hM⟩ := hev
    exact ⟨max M 1, by positivity, (hM (max M 1) (le_max_left _ _)).le⟩
  set D₀ : ℕ := 2 * c₀ + 1
  let lin : ℝ[X] := C α⁻¹ * (X + C δ)
  let A (j : ℕ) : ℝ[X] := (bernsteinMaj (c₀ * (j + 1))).comp lin
  let Δp (j : ℕ) : ℝ[X] := if j = 0 then A 0 else A j - A (j - 1)
  have hlin_deg : lin.natDegree ≤ 1 :=
    (natDegree_C_mul_le _ _).trans ((natDegree_add_le _ _).trans (max_le natDegree_X_le (by simp)))
  have hA_deg (j : ℕ) : (A j).natDegree ≤ D₀ * (j + 1) := by
    refine natDegree_comp_le.trans ?_
    have hb := natDegree_bernsteinMaj_le (c₀ * (j + 1))
    have : (2 * (c₀ * (j + 1)) + 1) * 1 ≤ D₀ * (j + 1) := by
      dsimp only [D₀]; nlinarith
    nlinarith
  have hΔp_deg (j : ℕ) : (Δp j).natDegree ≤ D₀ * (j + 1) := by
    dsimp only [Δp]
    split_ifs with hj
    · subst hj; exact hA_deg 0
    · refine (natDegree_sub_le _ _).trans (max_le (hA_deg j) ((hA_deg (j - 1)).trans ?_))
      exact Nat.mul_le_mul_left D₀ (by omega)
  refine ⟨D₀, A, Δp, by positivity, fun _ => rfl, hΔp_deg, fun j b y hy => ?_⟩
  have hlin_eval : lin.eval y = (y + δ) / α := by
    simp only [lin, eval_mul, eval_C, eval_add, eval_X, div_eq_inv_mul]
  have hA_eval : (A j).eval y = (bernsteinMaj (c₀ * (j + 1))).eval ((y + δ) / α) := by
    simp only [A, eval_comp, hlin_eval]
  rw [hA_eval]
  set u := (y + δ) / α
  have hy' := abs_le.1 hy
  have hpow_le : ρ ^ (c₀ * (j + 1)) ≤ (1 / 4 : ℝ) ^ (j + 1) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg hρ0 c₀) hc₀_le (j + 1)
  cases b
  · rw [bitVal_false, sub_zero] at hy' ⊢
    have hu0 : 0 ≤ u := div_nonneg (by linarith) hα.le
    have hu_hi : u ≤ (1 - γ) / 2 := by
      dsimp only [u, γ]
      rw [show (1 - (1 - 2 * δ) / α) / 2 = 2 * δ / α by field_simp [hα.ne']; ring]
      exact div_le_div_of_nonneg_right (by linarith) hα.le
    have hu_half : u ≤ 1 / 2 := by linarith
    have hnn := eval_bernsteinMaj_nonneg (c₀ * (j + 1)) hu0 (by linarith)
    have hle1 : (bernsteinMaj (c₀ * (j + 1))).eval u ≤ 1 := by
      have := eval_bernsteinMaj_nonneg (c₀ * (j + 1)) (sub_nonneg.2 (by linarith : u ≤
        1)) (by linarith)
      rw [eval_bernsteinMaj_one_sub] at this; linarith
    refine ⟨?_, hnn, hle1⟩
    rw [abs_of_nonneg hnn]
    have hgap : γ ≤ 1 - 2 * u := by linarith
    have hbase : 1 - (1 - 2 * u) ^ 2 ≤ ρ := by dsimp only [ρ]; nlinarith
    have hbase0 : 0 ≤ 1 - (1 - 2 * u) ^ 2 := by nlinarith
    calc (bernsteinMaj (c₀ * (j + 1))).eval u
        ≤ (1 / 2 : ℝ) * (1 - (1 - 2 * u) ^ 2) ^ (c₀ * (j + 1)) :=
          eval_bernsteinMaj_le _ hu0 hu_half
      _ ≤ (1 / 2 : ℝ) * ρ ^ (c₀ * (j + 1)) := by gcongr
      _ ≤ (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (j + 1) := by gcongr
  · rw [bitVal_true] at hy' ⊢
    set t := 1 - u
    have ht0 : 0 ≤ t := by
      dsimp only [t, u]; rw [sub_nonneg, div_le_one hα]; linarith
    have ht_hi : t ≤ (1 - γ) / 2 := by
      dsimp only [t, u, γ]
      rw [show 1 - (y + δ) / α = (1 + δ - y) / α by field_simp [hα.ne']; ring]
      rw [show (1 - (1 - 2 * δ) / α) / 2 = 2 * δ / α by field_simp [hα.ne']; ring]
      exact div_le_div_of_nonneg_right (by linarith) hα.le
    have ht_half : t ≤ 1 / 2 := by linarith
    have hu0 : 0 ≤ u := by linarith
    have hu1 : u ≤ 1 := by linarith
    have hnn := eval_bernsteinMaj_nonneg (c₀ * (j + 1)) hu0 hu1
    have htnn := eval_bernsteinMaj_nonneg (c₀ * (j + 1)) ht0 (by linarith)
    have hsym : (bernsteinMaj (c₀ * (j + 1))).eval u - 1 =
        -(bernsteinMaj (c₀ * (j + 1))).eval t := by
      have := eval_bernsteinMaj_one_sub (c₀ * (j + 1)) t
      simp only [t, sub_sub_cancel] at this; linarith
    refine ⟨?_, hnn, by linarith⟩
    rw [hsym, abs_neg, abs_of_nonneg htnn]
    have hgap : γ ≤ 1 - 2 * t := by linarith
    have hbase : 1 - (1 - 2 * t) ^ 2 ≤ ρ := by dsimp only [ρ]; nlinarith
    have hbase0 : 0 ≤ 1 - (1 - 2 * t) ^ 2 := by nlinarith
    calc (bernsteinMaj (c₀ * (j + 1))).eval t
        ≤ (1 / 2 : ℝ) * (1 - (1 - 2 * t) ^ 2) ^ (c₀ * (j + 1)) :=
          eval_bernsteinMaj_le _ ht0 ht_half
      _ ≤ (1 / 2 : ℝ) * ρ ^ (c₀ * (j + 1)) := by gcongr
      _ ≤ (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (j + 1) := by gcongr

/-- Theorem 2.8 (`thm:robustification`, Sherstov 2013): For every `0 < δ < 1/2`, there exists a
constant `C_δ > 0` such that for any `n`, any `d`, any `p ∈ lowDegree ℝ (Fin n) d` bounded by `1`
on `{0,1}^n`, and any `0 < ε ≤ 1`, there exists a polynomial `P_rob : MvPolynomial (Fin n) ℝ` of
total degree at most `C_δ * (d + ⌈log₂(1 / ε)⌉₊ + 1)` such that
`|p(x) - P_rob(x + Δ)| < ε` for all `x ∈ {0,1}^n` and all `Δ ∈ [-δ, δ]^n`. -/
theorem theorem_2_8_sherstov_robustification {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∃ C : ℕ, 0 < C ∧ ∀ {n d : ℕ} {p : BitString n → ℝ},
      p ∈ lowDegree ℝ (Fin n) d → (∀ x, |p x| ≤ 1) →
      ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
        ∃ P_rob : MvPolynomial (Fin n) ℝ,
          P_rob.totalDegree ≤ C * (d + Nat.clog 2 (Nat.ceil (16 / ε) + 1) + 1) ∧
          ∀ (x : BitString n) (Δ : Fin n → ℝ), (∀ i, |Δ i| ≤ δ) →
            |p x - MvPolynomial.eval (fun i => bitVal ℝ (x i) + Δ i) P_rob| < ε := by
  classical
  obtain ⟨D₀, A, Δp, hD₀_pos, hΔp_eq, hΔp_deg, hA_err⟩ := exists_bernstein_step_approx hδ0 hδ1
  -- Now choose universal constant `C = 11 * D₀`.
  refine ⟨11 * D₀, by positivity, fun {n d p} hp hbound {ε} hε0 _hε1 => ?_⟩
  obtain ⟨c, hc_deg, hc_eval⟩ := exists_multilinear_rep hp
  have hbool : ∀ x : BitString n, |∑ S : Finset (Fin n), c S * (∏ i ∈ S, bitVal ℝ (x i))| ≤ 1 :=
    fun x => by rw [hc_eval x]; exact hbound x
  -- Choose truncation order `K` and series length `M ≥ K`.
  set L : ℕ := Nat.clog 2 (Nat.ceil (16 / ε) + 1)
  set K : ℕ := 10 * d + L + 4
  set M : ℕ := K + n + L + 4
  -- Construct formal polynomial `Z i ∈ (MvPolynomial (Fin n) ℝ)[X]` and `F_formal`.
  let Z (i : Fin n) : (MvPolynomial (Fin n) ℝ)[X] :=
    ∑ j ∈ range (M + 1), C ((Δp j).aeval (MvPolynomial.X i)) * X ^ j
  have hZ_wdeg (i : Fin n) : HasWeightedDeg D₀ (Z i) 1 := by
    intro k
    have hcoeff : (Z i).coeff k =
        if k < M + 1 then (Δp k).aeval (MvPolynomial.X i) else 0 := by
      dsimp only [Z]
      rw [← Polynomial.lcoeff_apply, map_sum]
      simp only [Polynomial.lcoeff_apply, coeff_C_mul_X_pow]
      rw [sum_ite_eq (range (M + 1)) k]
      simp only [mem_range]
    rw [hcoeff]
    split_ifs
    · exact (totalDegree_aeval_X_le i (Δp k)).trans (hΔp_deg k)
    · simp
  let F_formal : (MvPolynomial (Fin n) ℝ)[X] :=
    ∑ S : Finset (Fin n), C (MvPolynomial.C (c S)) * ∏ i ∈ S, Z i
  have hF_wdeg : HasWeightedDeg D₀ F_formal d := by
    refine hasWeightedDeg_sum univ _ fun S _ => ?_
    by_cases hS : d < #S
    · simp [hc_deg S hS, hasWeightedDeg_zero]
    · intro j
      have h1 := hasWeightedDeg_smul_C (c S)
        (hasWeightedDeg_prod S fun i _ => hZ_wdeg i) j
      exact h1.trans (Nat.mul_le_mul_left D₀ (by omega))
  -- Truncate at degree `K` in `t`: `P_rob = ∑_{k ≤ K} F_formal.coeff k`.
  let P_rob : MvPolynomial (Fin n) ℝ := ∑ k ∈ range (K + 1), F_formal.coeff k
  refine ⟨P_rob, ?_, fun x Δ hΔ => ?_⟩
  · -- Degree bound: `P_rob.totalDegree ≤ D₀ * (K + d) ≤ 11 * D₀ * (d + L + 1)`.
    refine mvTotalDegree_sum_le _ _ fun k hk => ?_
    have hk_le : k ≤ K := Nat.lt_succ_iff.1 (mem_range.1 hk)
    calc (F_formal.coeff k).totalDegree ≤ D₀ * (k + d) := hF_wdeg k
      _ ≤ D₀ * (K + d) := Nat.mul_le_mul_left D₀ (by omega)
      _ ≤ 11 * D₀ * (d + L + 1) := by dsimp only [K]; nlinarith
  · -- Error bound at `y = x + Δ`.
    set y : Fin n → ℝ := fun i => bitVal ℝ (x i) + Δ i
    have hy_close (i : Fin n) : |y i - bitVal ℝ (x i)| ≤ δ := by
      simpa [y] using hΔ i
    -- Evaluate `F_formal` at `y` as a complex polynomial `F_y : ℂ[X]`.
    let evalY : MvPolynomial (Fin n) ℝ →+* ℂ :=
      (Complex.ofRealHom).comp (MvPolynomial.eval y)
    let F_y : ℂ[X] := F_formal.map evalY
    have hFy_coeff (k : ℕ) : F_y.coeff k = ((MvPolynomial.eval y (F_formal.coeff k) : ℝ) : ℂ) := by
      simp [F_y, evalY]
    have hFy_deg : F_y.natDegree ≤ d * M := by
      refine natDegree_map_le.trans ?_
      refine (natDegree_sum_le _ _).trans
        ((Finset.fold_max_le (d * M)).2 ⟨Nat.zero_le _, fun S _ => ?_⟩)
      by_cases hS : d < #S
      · simp [hc_deg S hS]
      · refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
        have hZi_deg (i : Fin n) : (Z i).natDegree ≤ M := by
          refine (natDegree_sum_le _ _).trans
            ((Finset.fold_max_le M).2 ⟨Nat.zero_le _, fun j hj => ?_⟩)
          exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le j).trans
            (Nat.lt_succ_iff.1 (mem_range.1 hj)))
        have hsum : ∑ i ∈ S, (Z i).natDegree ≤ ∑ _i ∈ S, M := sum_le_sum fun i _ => hZi_deg i
        exact hsum.trans (by
          simp only [sum_const, smul_eq_mul]
          exact Nat.mul_le_mul_right M (by omega))
    have hZy_eval (i : Fin n) (t : ℂ) :
        ((Z i).map evalY).eval t =
          ∑ j ∈ range (M + 1), (((Δp j).eval (y i) : ℝ) : ℂ) * t ^ j := by
      simp only [Z, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
        Polynomial.map_X, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
      refine sum_congr rfl fun j _ => ?_
      congr 1
      have h1 : MvPolynomial.eval y ((Δp j).aeval (MvPolynomial.X i)) = (Δp j).eval (y i) := by
        rw [aeval_eq_sum_range, map_sum, eval_eq_sum_range]
        refine sum_congr rfl fun r _ => by simp
      simp [evalY, h1]
    have hFy_eval (t : ℂ) :
        F_y.eval t = ∑ S : Finset (Fin n), (c S : ℂ) * ∏ i ∈ S, ((Z i).map evalY).eval t := by
      simp only [F_y, F_formal, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_prod, eval_finsetSum, eval_mul, eval_C, eval_prod]
      refine sum_congr rfl fun S _ => ?_
      simp [evalY]
    -- At `t = 1`, `((Z i).map evalY).eval 1 = (A M).eval (y i)`.
    have hZy_one (i : Fin n) : ((Z i).map evalY).eval 1 = (((A M).eval (y i) : ℝ) : ℂ) := by
      rw [hZy_eval]
      simp only [one_pow, mul_one, ← Complex.ofReal_sum]
      congr 1
      clear hFy_eval hZy_eval hFy_deg hFy_coeff F_y evalY F_formal hF_wdeg P_rob
      induction M with
      | zero => simp [hΔp_eq]
      | succ m ih =>
        rw [sum_range_succ, ih, hΔp_eq]
        simp
    -- Bound `|p x - Re (F_y.eval 1)| ≤ ε / 2`.
    have hpart1 : |p x - (F_y.eval 1).re| < ε / 2 := by
      set w : Fin n → ℝ := fun i => (A M).eval (y i)
      have hw_Icc (i : Fin n) : 0 ≤ w i ∧ w i ≤ 1 :=
        ⟨(hA_err M (x i) (y i) (hy_close i)).2.1, (hA_err M (x i) (y i) (hy_close i)).2.2⟩
      have hw_close (i : Fin n) : |w i - bitVal ℝ (x i)| ≤ (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (M + 1) :=
        (hA_err M (x i) (y i) (hy_close i)).1
      have hFy1 : (F_y.eval 1).re = ∑ S : Finset (Fin n), c S * (∏ i ∈ S, w i) := by
        rw [hFy_eval 1]
        simp only [hZy_one, ← Complex.ofReal_prod, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
          Complex.ofReal_re, w]
      rw [hFy1, eval_multilinear_eq_bernoulli]
      simp_rw [hc_eval]
      set W : BitString n → ℝ := fun z => ∏ i : Fin n, if z i then w i else 1 - w i
      have hW_nn (z : BitString n) : 0 ≤ W z := prod_nonneg fun i _ => by
        cases z i <;> simp [(hw_Icc i).1, sub_nonneg.2 (hw_Icc i).2]
      have hW_sum : ∑ z, W z = 1 := sum_bernoulliWeight w
      have hWx_ge : 1 - (n : ℝ) * ((1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (M + 1)) ≤ W x := by
        have hterm (i : Fin n) : (if x i then w i else 1 - w i) = 1 - |w i - bitVal ℝ (x i)| := by
          cases hxi : x i
          · simp only [Bool.false_eq_true, ↓reduceIte, bitVal_false, sub_zero,
              abs_of_nonneg (hw_Icc i).1]
          · simp only [↓reduceIte, bitVal_true]
            rw [abs_of_nonpos (sub_nonpos.2 (hw_Icc i).2)]; ring
        have hWx_eq : W x = ∏ i : Fin n, (1 - |w i - bitVal ℝ (x i)|) :=
          prod_congr rfl fun i _ => hterm i
        rw [hWx_eq]
        have ha1 : ∀ i ∈ (univ : Finset (Fin n)), |w i - bitVal ℝ (x i)| ≤ 1 := fun i _ => by
          cases x i <;> simp only [bitVal_false, bitVal_true, sub_zero] <;>
            rw [abs_le] <;> constructor <;> linarith [(hw_Icc i).1, (hw_Icc i).2]
        have hprod := one_sub_sum_le_prod_one_sub univ (fun i _ => abs_nonneg _) ha1
        have hsum : ∑ i : Fin n, |w i - bitVal ℝ (x i)| ≤
            (n : ℝ) * ((1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (M + 1)) := by
          calc _ ≤ ∑ _i : Fin n, ((1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (M + 1)) :=
                sum_le_sum fun i _ => hw_close i
            _ = _ := by simp
        linarith
      have hdiff : p x - ∑ z, W z * p z = ∑ z ∈ univ.erase x, W z * (p x - p z) := by
        have h1 : p x = ∑ z, W z * p x := by rw [← sum_mul, hW_sum, one_mul]
        conv_lhs => rw [h1]
        rw [← sum_sub_distrib]
        have h2 := (add_sum_erase univ (fun z => W z * p x - W z * p z) (mem_univ x)).symm
        rw [h2, sub_self, zero_add]
        exact sum_congr rfl fun z _ => (mul_sub _ _ _).symm
      rw [hdiff]
      have hbound_sum : |∑ z ∈ univ.erase x, W z * (p x - p z)| ≤
          (n : ℝ) * (1 / 4 : ℝ) ^ (M + 1) := by
        calc |∑ z ∈ univ.erase x, W z * (p x - p z)|
            ≤ ∑ z ∈ univ.erase x, |W z * (p x - p z)| := abs_sum_le_sum_abs _ _
          _ ≤ ∑ z ∈ univ.erase x, W z * 2 := by
              refine sum_le_sum fun z _ => ?_
              rw [abs_mul, abs_of_nonneg (hW_nn z)]
              have h2 : |p x - p z| ≤ 2 := by
                have := abs_le.1 (hbound x); have := abs_le.1 (hbound z)
                rw [abs_le]; constructor <;> linarith
              exact mul_le_mul_of_nonneg_left h2 (hW_nn z)
          _ = (∑ z ∈ univ.erase x, W z) * 2 := (sum_mul ..).symm
          _ = (1 - W x) * 2 := by
              have := add_sum_erase univ W (mem_univ x); linarith
          _ ≤ (n : ℝ) * (1 / 4 : ℝ) ^ (M + 1) := by linarith
      -- Show `n * (1/4)^(M+1) < ε / 2`: since `M ≥ n + L + 4`, `(1/4)^n ≤ 1/(n+1)` and `(1/4)^L ≤
      -- ε/16`.
      have hn_le : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self.le
      have hL_le : 16 / ε ≤ (2 : ℝ) ^ L := by
        have h1 : (Nat.ceil (16 / ε) + 1 : ℝ) ≤ (2 : ℝ) ^ L := by
          exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (Nat.ceil (16 / ε) + 1)
        have h2 : 16 / ε ≤ (Nat.ceil (16 / ε) : ℝ) := Nat.le_ceil _
        linarith
      have h4M : (1 / 4 : ℝ) ^ (M + 1) ≤ (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ L * (1 / 4 : ℝ) := by
        have hpow : (1 / 4 : ℝ) ^ (M + 1) ≤ (1 / 4 : ℝ) ^ (n + L + 1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        calc (1 / 4 : ℝ) ^ (M + 1) ≤ (1 / 4 : ℝ) ^ (n + L + 1) := hpow
          _ = (1 / 4 : ℝ) ^ n * (1 / 4 : ℝ) ^ L * (1 / 4 : ℝ) := by rw [pow_add, pow_add, pow_one]
          _ ≤ (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ L * (1 / 4 : ℝ) := by
              have h1 : (1 / 4 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ n :=
                pow_le_pow_left₀ (by norm_num) (by norm_num) n
              have h2 : (1 / 4 : ℝ) ^ L ≤ (1 / 2 : ℝ) ^ L :=
                pow_le_pow_left₀ (by norm_num) (by norm_num) L
              gcongr
      have hn_prod : (n : ℝ) * (1 / 2 : ℝ) ^ n ≤ 1 := by
        rw [one_div_pow, mul_one_div, div_le_one (by positivity)]; exact hn_le
      have hL_inv : (1 / 2 : ℝ) ^ L ≤ ε / 16 := by
        rw [one_div_pow, one_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 16)]
        rw [inv_mul_le_iff₀ (by positivity)]
        have := (div_le_iff₀ hε0).1 hL_le
        linarith
      calc |∑ z ∈ univ.erase x, W z * (p x - p z)|
          ≤ (n : ℝ) * (1 / 4 : ℝ) ^ (M + 1) := hbound_sum
        _ ≤ (n : ℝ) * ((1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ L * (1 / 4 : ℝ)) := by gcongr
        _ = ((n : ℝ) * (1 / 2 : ℝ) ^ n) * ((1 / 2 : ℝ) ^ L * (1 / 4 : ℝ)) := by ring
        _ ≤ 1 * ((ε / 16) * (1 / 4 : ℝ)) := by gcongr
        _ < ε / 2 := by linarith
    -- Bound `|Re (F_y.eval 1) - P_rob(y)| ≤ ∑_{k=K+1}^{d*M} |c_k(y)| < ε / 2`.
    set N_c : ℕ := d * M + 1
    have hNc_pos : 0 < N_c := Nat.succ_pos _
    have hFy_lt : F_y.natDegree < N_c := Nat.lt_succ_of_le hFy_deg
    -- On `‖t‖ = 2`, `‖((Z i).map evalY).eval t‖ ≤ 3`.
    have hZy_circle (i : Fin n) (t : ℂ) (ht : ‖t‖ = 2) : ‖((Z i).map evalY).eval t‖ ≤ 3 := by
      rw [hZy_eval]
      calc ‖∑ j ∈ range (M + 1), (((Δp j).eval (y i) : ℝ) : ℂ) * t ^ j‖
          ≤ ∑ j ∈ range (M + 1), ‖(((Δp j).eval (y i) : ℝ) : ℂ) * t ^ j‖ := norm_sum_le _ _
        _ = ∑ j ∈ range (M + 1), |(Δp j).eval (y i)| * 2 ^ j := by
            refine sum_congr rfl fun j _ => by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, ht]
        _ ≤ 1 + ∑ j ∈ Icc 1 M, (1 / 2 : ℝ) ^ j := by
            rw [Finset.sum_range_succ']
            have h0 : |(Δp 0).eval (y i)| * (2 : ℝ) ^ 0 ≤ 1 := by
              simp only [hΔp_eq, ↓reduceIte, pow_zero, mul_one]
              have h := hA_err 0 (x i) (y i) (hy_close i)
              rw [abs_of_nonneg h.2.1]; exact h.2.2
            have hrest : ∑ j ∈ range M, |(Δp (j + 1)).eval (y i)| * (2 : ℝ) ^ (j + 1) ≤
                ∑ j ∈ Icc 1 M, (1 / 2 : ℝ) ^ j := by
              have hshift : ∑ j ∈ Icc 1 M, (1 / 2 : ℝ) ^ j =
                  ∑ j ∈ range M, (1 / 2 : ℝ) ^ (j + 1) := by
                refine sum_nbij (fun j => j - 1) (fun j hj => ?_) (fun a ha b hb hab => ?_)
                  (fun k hk => ?_) (fun j hj => ?_)
                · rw [mem_Icc] at hj; exact mem_range.2 (by omega)
                · simp only [Finset.mem_coe, mem_Icc] at ha hb; dsimp only at hab; omega
                · simp only [Finset.mem_coe, mem_range] at hk
                  exact ⟨k + 1, by simp only [Finset.mem_coe, mem_Icc]; omega, by simp⟩
                · rw [mem_Icc] at hj; congr 1; omega
              rw [hshift]
              refine sum_le_sum fun j _ => ?_
              have hΔ_le : |(Δp (j + 1)).eval (y i)| ≤ (1 / 4 : ℝ) ^ (j + 1) := by
                have hne : j + 1 ≠ 0 := Nat.succ_ne_zero j
                simp only [hΔp_eq, hne, ↓reduceIte, Nat.add_sub_cancel, eval_sub]
                have h1 := (hA_err (j + 1) (x i) (y i) (hy_close i)).1
                have h2 := (hA_err j (x i) (y i) (hy_close i)).1
                calc |(A (j + 1)).eval (y i) - (A j).eval (y i)|
                    = |((A (j + 1)).eval (y i) - bitVal ℝ (x i)) -
                        ((A j).eval (y i) - bitVal ℝ (x i))| := by ring_nf
                  _ ≤ |(A (j + 1)).eval (y i) - bitVal ℝ (x i)| +
                      |(A j).eval (y i) - bitVal ℝ (x i)| := abs_sub _ _
                  _ ≤ (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (j + 2) +
                      (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (j + 1) := add_le_add h1 h2
                  _ ≤ (1 / 4 : ℝ) ^ (j + 1) := by
                      rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) (j + 1)]
              calc |(Δp (j + 1)).eval (y i)| * (2 : ℝ) ^ (j + 1)
                  ≤ (1 / 4 : ℝ) ^ (j + 1) * (2 : ℝ) ^ (j + 1) := by gcongr
                _ = (1 / 2 : ℝ) ^ (j + 1) := by rw [← mul_pow]; norm_num
            linarith
        _ ≤ 3 := by
            have hgeom : ∑ j ∈ Icc 1 M, (1 / 2 : ℝ) ^ j ≤ 1 := by
              have hsub : ∑ j ∈ Icc 1 M, (1 / 2 : ℝ) ^ j ≤
                ∑ j ∈ range (M + 1), (1 / 2 : ℝ) ^ j - 1 := by
                rw [Finset.sum_range_succ']
                have hshift : ∑ j ∈ Icc 1 M, (1 / 2 : ℝ) ^ j =
                  ∑ j ∈ range M, (1 / 2 : ℝ) ^ (j + 1) := by
                  refine sum_nbij (fun j => j - 1) (fun j hj => ?_) (fun a ha b hb hab => ?_)
                    (fun k hk => ?_) (fun j hj => ?_)
                  · rw [mem_Icc] at hj; exact mem_range.2 (by omega)
                  · simp only [Finset.mem_coe, mem_Icc] at ha hb; dsimp only at hab; omega
                  · simp only [Finset.mem_coe, mem_range] at hk
                    exact ⟨k + 1, by simp only [Finset.mem_coe, mem_Icc]; omega, by simp⟩
                  · rw [mem_Icc] at hj; congr 1; omega
                rw [hshift]; norm_num
              have hgs : ∑ j ∈ range (M + 1), (1 / 2 : ℝ) ^ j ≤ 2 := by
                rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
                have hdiv : ((1 / 2 : ℝ) ^ (M + 1) - 1) / (1 / 2 - 1) =
                    2 - 2 * (1 / 2 : ℝ) ^ (M + 1) := by ring
                rw [hdiv]
                linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (M + 1)]
              linarith
            linarith
    -- Discrete Cauchy bound on each coefficient `k < N_c`.
    have hcoeff_bound (k : ℕ) (hk : k < N_c) :
        |MvPolynomial.eval y (F_formal.coeff k)| ≤ 4 * (d + 1 : ℝ) ^ 2 * 165 ^ d / 2 ^ k := by
      have hcauchy := coeff_eq_discrete_cauchy hNc_pos hk hFy_lt (r := 2) two_pos
      simp only [Complex.ofReal_ofNat] at hcauchy
      rw [hFy_coeff k] at hcauchy
      have hnorm : |MvPolynomial.eval y (F_formal.coeff k)| =
          ‖((MvPolynomial.eval y (F_formal.coeff k) : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]
      rw [hnorm, hcauchy, norm_mul, norm_inv, norm_mul, Complex.norm_natCast, norm_pow,
        Complex.norm_ofNat]
      have hsum_le :
          ‖∑ m ∈ range N_c,
            Complex.exp (2 * Real.pi * Complex.I * (-(k : ℤ)) * (m : ℂ) / (N_c : ℂ)) *
              F_y.eval ((2 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (N_c : ℂ)))‖ ≤
            (N_c : ℝ) * (4 * (d + 1 : ℝ) ^ 2 * 165 ^ d) := by
        calc _ ≤ ∑ m ∈ range N_c,
              ‖Complex.exp (2 * Real.pi * Complex.I * (-(k : ℤ)) * (m : ℂ) / (N_c : ℂ)) *
                F_y.eval ((2 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (N_c : ℂ)))‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _m ∈ range N_c, (4 * (d + 1 : ℝ) ^ 2 * 165 ^ d) := by
              refine sum_le_sum fun m _ => ?_
              have hunit1 :
                  ‖Complex.exp (2 * Real.pi * Complex.I * (-(k : ℤ)) *
                    (m : ℂ) / (N_c : ℂ))‖ = 1 := by
                have harg : 2 * Real.pi * Complex.I * (-(k : ℤ)) * (m : ℂ) / (N_c : ℂ) =
                    ((2 * Real.pi * (-(k : ℤ)) * (m : ℝ) / (N_c : ℝ) : ℝ) : ℂ) * Complex.I := by
                  push_cast; ring
                rw [harg, Complex.norm_exp_ofReal_mul_I]
              have hunit2 :
                  ‖(2 : ℂ) *
                    Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (N_c : ℂ))‖ = 2 := by
                have harg : 2 * Real.pi * Complex.I * (m : ℂ) / (N_c : ℂ) =
                    ((2 * Real.pi * (m : ℝ) / (N_c : ℝ) : ℝ) : ℂ) * Complex.I := by
                  push_cast; ring
                rw [norm_mul, Complex.norm_ofNat, harg, Complex.norm_exp_ofReal_mul_I, mul_one]
              rw [norm_mul, hunit1, one_mul, hFy_eval]
              exact norm_multilinear_complex_le c hc_deg hbool _ fun i => hZy_circle i _ hunit2
          _ = (N_c : ℝ) * (4 * (d + 1 : ℝ) ^ 2 * 165 ^ d) := by simp
      calc ((N_c : ℝ) * 2 ^ k)⁻¹ * _
          ≤ ((N_c : ℝ) * 2 ^ k)⁻¹ * ((N_c : ℝ) * (4 * (d + 1 : ℝ) ^ 2 * 165 ^ d)) := by
            gcongr
        _ = 4 * (d + 1 : ℝ) ^ 2 * 165 ^ d / 2 ^ k := by
            have hN0 : (N_c : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hNc_pos.ne'
            field_simp [hN0]
    -- Bound tail `|(F_y.eval 1).re - MvPolynomial.eval y P_rob| < ε / 2`.
    have hpart2 : |(F_y.eval 1).re - MvPolynomial.eval y P_rob| < ε / 2 := by
      have hFy1_sum : (F_y.eval 1).re =
        ∑ k ∈ range N_c, MvPolynomial.eval y (F_formal.coeff k) := by
        rw [eval_eq_sum_range' hFy_lt]
        simp only [one_pow, mul_one, hFy_coeff, ← Complex.ofReal_sum, Complex.ofReal_re]
      have hProb_sum : MvPolynomial.eval y P_rob =
          ∑ k ∈ range (K + 1), MvPolynomial.eval y (F_formal.coeff k) := by
        simp [P_rob, map_sum]
      rw [hFy1_sum, hProb_sum]
      -- Split `range N_c` vs `range (K + 1)`: if `N_c ≤ K + 1` the tail is empty (`= 0`)!
      rcases le_or_gt N_c (K + 1) with hle | hgt
      · have hzero : ∑ k ∈ range N_c, MvPolynomial.eval y (F_formal.coeff k) =
            ∑ k ∈ range (K + 1), MvPolynomial.eval y (F_formal.coeff k) := by
          refine sum_subset (range_mono hle) fun k hk hnot => ?_
          have hge : N_c ≤ k := by rw [mem_range] at hnot; omega
          have hcoeff0 : F_y.coeff k = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
          rw [hFy_coeff] at hcoeff0
          exact Complex.ofReal_eq_zero.1 hcoeff0
        rw [hzero, sub_self, abs_zero]
        linarith
      · have hdiff_sum :
            (∑ k ∈ range N_c, MvPolynomial.eval y (F_formal.coeff k)) -
            (∑ k ∈ range (K + 1), MvPolynomial.eval y (F_formal.coeff k)) =
            ∑ k ∈ Ico (K + 1) N_c, MvPolynomial.eval y (F_formal.coeff k) := by
          have hunion : range N_c = range (K + 1) ∪ Ico (K + 1) N_c := by
            ext k; simp only [mem_range, mem_union, mem_Ico]; omega
          have hdisj : Disjoint (range (K + 1)) (Ico (K + 1) N_c) := by
            rw [disjoint_left]; intro k h1 h2; rw [mem_range] at h1; rw [mem_Ico] at h2; omega
          rw [hunion, sum_union hdisj, add_sub_cancel_left]
        rw [hdiff_sum]
        have htail_geom : ∑ k ∈ Ico (K + 1) N_c, (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ K := by
          have hshift : ∑ k ∈ Ico (K + 1) N_c, (1 / 2 : ℝ) ^ k =
              (1 / 2 : ℝ) ^ (K + 1) * ∑ j ∈ range (N_c - (K + 1)), (1 / 2 : ℝ) ^ j := by
            rw [mul_sum]
            refine sum_nbij (fun k => k - (K + 1)) (fun k hk => ?_) (fun a ha b hb hab => ?_)
              (fun j hj => ?_) (fun k hk => ?_)
            · rw [mem_Ico] at hk; exact mem_range.2 (by omega)
            · simp only [Finset.mem_coe, mem_Ico] at ha hb; dsimp only at hab; omega
            · simp only [Finset.mem_coe, mem_range] at hj
              exact ⟨j + (K + 1), by simp only [Finset.mem_coe, mem_Ico]; omega, by simp⟩
            · rw [mem_Ico] at hk; rw [← pow_add]; congr 1; omega
          rw [hshift]
          have hgs : ∑ j ∈ range (N_c - (K + 1)), (1 / 2 : ℝ) ^ j ≤ 2 := by
            rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
            have hdiv : ((1 / 2 : ℝ) ^ (N_c - (K + 1)) - 1) / (1 / 2 - 1) =
                2 - 2 * (1 / 2 : ℝ) ^ (N_c - (K + 1)) := by ring
            rw [hdiv]
            linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (N_c - (K + 1))]
          have : (1 / 2 : ℝ) ^ (K + 1) * 2 = (1 / 2 : ℝ) ^ K := by rw [pow_succ]; ring
          nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (K + 1)]
        have hstep1 : |∑ k ∈ Ico (K + 1) N_c, MvPolynomial.eval y (F_formal.coeff k)| ≤
            4 * (d + 1 : ℝ) ^ 2 * 165 ^ d * (1 / 2 : ℝ) ^ K := by
          calc |∑ k ∈ Ico (K + 1) N_c, MvPolynomial.eval y (F_formal.coeff k)|
              ≤ ∑ k ∈ Ico (K + 1) N_c, |MvPolynomial.eval y (F_formal.coeff k)| :=
                abs_sum_le_sum_abs _ _
            _ ≤ ∑ k ∈ Ico (K + 1) N_c, (4 * (d + 1 : ℝ) ^ 2 * 165 ^ d) * (1 / 2 : ℝ) ^ k := by
                refine sum_le_sum fun k hk => ?_
                have h := hcoeff_bound k (mem_Ico.1 hk).2
                rwa [div_eq_mul_inv, ← inv_pow, ← one_div] at h
            _ = (4 * (d + 1 : ℝ) ^ 2 * 165 ^ d) * ∑ k ∈ Ico (K + 1) N_c, (1 / 2 : ℝ) ^ k :=
                (mul_sum ..).symm
            _ ≤ 4 * (d + 1 : ℝ) ^ 2 * 165 ^ d * (1 / 2 : ℝ) ^ K := by
                exact mul_le_mul_of_nonneg_left htail_geom (by positivity)
        -- Now `(d + 1)^2 * 165^d ≤ 4^d * 165^d = 660^d ≤ 1024^d = 2^(10 d)`!
        have hd_sq : (d + 1 : ℝ) ^ 2 ≤ (4 : ℝ) ^ d := by
          have h1 : d + 1 ≤ 2 ^ d := Nat.lt_two_pow_self
          have h1R : (d + 1 : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast h1
          calc (d + 1 : ℝ) ^ 2 ≤ ((2 : ℝ) ^ d) ^ 2 := pow_le_pow_left₀ (by positivity) h1R 2
            _ = (4 : ℝ) ^ d := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        have h1024 : (d + 1 : ℝ) ^ 2 * 165 ^ d ≤ (2 : ℝ) ^ (10 * d) := by
          calc (d + 1 : ℝ) ^ 2 * 165 ^ d ≤ 4 ^ d * 165 ^ d := by gcongr
            _ = (660 : ℝ) ^ d := by rw [← mul_pow]; norm_num
            _ ≤ (1024 : ℝ) ^ d := pow_le_pow_left₀ (by norm_num) (by norm_num) d
            _ = (2 : ℝ) ^ (10 * d) := by rw [pow_mul]; norm_num
        have hL_inv : (1 / 2 : ℝ) ^ L ≤ ε / 16 := by
          have hL_le : 16 / ε ≤ (2 : ℝ) ^ L := by
            have h1 : (Nat.ceil (16 / ε) + 1 : ℝ) ≤ (2 : ℝ) ^ L := by
              exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (Nat.ceil (16 / ε) + 1)
            linarith [Nat.le_ceil (16 / ε)]
          rw [one_div_pow, one_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 16),
            inv_mul_le_iff₀ (by positivity)]
          linarith [(div_le_iff₀ hε0).1 hL_le]
        have hK_split : (1 / 2 : ℝ) ^ K =
          (1 / 2 : ℝ) ^ (10 * d) * (1 / 2 : ℝ) ^ L * (1 / 16 : ℝ) := by
          dsimp only [K]; rw [pow_add, pow_add]; norm_num
        have hstep1' : |∑ k ∈ Ico (K + 1) N_c, MvPolynomial.eval y (F_formal.coeff k)| ≤
            4 * ((d + 1 : ℝ) ^ 2 * 165 ^ d) * (1 / 2 : ℝ) ^ K := by
          simpa only [mul_assoc] using hstep1
        have hstep2 : 4 * ((d + 1 : ℝ) ^ 2 * 165 ^ d) * (1 / 2 : ℝ) ^ K ≤
            4 * (2 : ℝ) ^ (10 * d) *
              ((1 / 2 : ℝ) ^ (10 * d) * (1 / 2 : ℝ) ^ L * (1 / 16 : ℝ)) := by
          rw [hK_split]; gcongr
        have hstep3 : 4 * (2 : ℝ) ^ (10 * d) *
              ((1 / 2 : ℝ) ^ (10 * d) * (1 / 2 : ℝ) ^ L * (1 / 16 : ℝ)) =
            (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ L := by
          have hcancel : (2 : ℝ) ^ (10 * d) * (1 / 2 : ℝ) ^ (10 * d) = 1 := by
            rw [← mul_pow]; norm_num
          calc 4 * (2 : ℝ) ^ (10 * d) *
                ((1 / 2 : ℝ) ^ (10 * d) * (1 / 2 : ℝ) ^ L * (1 / 16 : ℝ))
              = (4 * (1 / 16 : ℝ)) * ((2 : ℝ) ^ (10 * d) * (1 / 2 : ℝ) ^ (10 * d)) *
                  (1 / 2 : ℝ) ^ L := by ring
            _ = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ L := by rw [hcancel]; ring
        have hstep4 : (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ L < ε / 2 := by
          have : (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ L ≤ (1 / 4 : ℝ) * (ε / 16) := by gcongr
          linarith
        exact (hstep1'.trans hstep2).trans_lt (hstep3.symm ▸ hstep4)
    calc |p x - MvPolynomial.eval y P_rob|
        = |(p x - (F_y.eval 1).re) + ((F_y.eval 1).re - MvPolynomial.eval y P_rob)| := by ring_nf
      _ ≤ |p x - (F_y.eval 1).re| + |(F_y.eval 1).re - MvPolynomial.eval y P_rob| := abs_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hpart1 hpart2
      _ = ε := by ring

/-- Substituting `n` functions of degree at most `D_g` on disjoint `m`-bit blocks into an
`MvPolynomial (Fin n) ℝ` of total degree at most `D_f` yields a function in
`lowDegree ℝ (Fin (n * m)) (D_f * D_g)`. -/
private theorem eval_mvPolynomial_blocks_mem_lowDegree {n m D_g : ℕ}
    (P : MvPolynomial (Fin n) ℝ) {q : BitString m → ℝ} (hq : q ∈ lowDegree ℝ (Fin m) D_g) :
    (fun x : BitString (n * m) => MvPolynomial.eval (fun i => q (splitBlock x i)) P) ∈
      lowDegree ℝ (Fin (n * m)) (P.totalDegree * D_g) := by
  classical
  have hblk (i : Fin n) : (fun x : BitString (n * m) => q (splitBlock x i)) ∈
      lowDegree ℝ (Fin (n * m)) D_g := by
    induction hq using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨S, hS, rfl⟩ := h
      have hcard : #(S.image fun j => finProdFinEquiv (i, j)) ≤ D_g :=
        card_image_le.trans hS
      convert monomial_mem_lowDegree (R := ℝ) hcard using 1
      funext x
      simp only [BitString.monomial]
      rw [prod_image fun j₁ _ j₂ _ hj => congrArg Prod.snd (finProdFinEquiv.injective hj)]
      rfl
    | zero => exact Submodule.zero_mem _
    | add p₁ p₂ _ _ ih₁ ih₂ => exact Submodule.add_mem _ ih₁ ih₂
    | smul a p _ ih => exact Submodule.smul_mem _ a ih
  have hrew : (fun x : BitString (n * m) => MvPolynomial.eval (fun i => q (splitBlock x i)) P) =
      ∑ s ∈ P.support, P.coeff s •
        ∏ i ∈ s.support, (fun x : BitString (n * m) => q (splitBlock x i)) ^ (s i) := by
    funext x
    conv_lhs => rw [P.as_sum]
    simp only [map_sum, MvPolynomial.eval_monomial, Finsupp.prod, Finset.sum_apply, Pi.smul_apply,
      Finset.prod_apply, Pi.pow_apply, smul_eq_mul]
  rw [hrew]
  refine sum_mem_lowDegree _ fun s hs => Submodule.smul_mem _ _ ?_
  have hs_deg : s.sum (fun _ e => e) ≤ P.totalDegree := MvPolynomial.le_totalDegree hs
  -- Prove product over `s.support` has degree `≤ (∑ i ∈ s.support, s i) * D_g`.
  have hprod_deg : (∏ i ∈ s.support, (fun x : BitString (n * m) => q (splitBlock x i)) ^ (s i)) ∈
      lowDegree ℝ (Fin (n * m)) ((∑ i ∈ s.support, s i) * D_g) := by
    clear hs hs_deg
    induction s.support using Finset.induction_on with
    | empty => simpa using one_mem_lowDegree (R := ℝ) (ι := Fin (n * m)) 0
    | insert i t hi ih =>
      rw [prod_insert hi, sum_insert hi, Nat.add_mul]
      exact mul_mem_lowDegree (pow_mem_lowDegree (hblk i) (s i)) ih
  exact lowDegree_mono (Nat.mul_le_mul_right D_g hs_deg) hprod_deg

/-- Theorem 2.6 (`thm:robust-comp`, Sherstov 2013): There exists a universal constant `C > 0` such
that for all Boolean functions `f : {0,1}^n → {0,1}` and `g : {0,1}^m → {0,1}`,
`adeg_{1/3}(f ∘ g) ≤ C * adeg_{1/3}(f) * adeg_{1/3}(g)`. -/
theorem theorem_2_6_robust_comp :
    ∃ C : ℕ, 0 < C ∧ ∀ {n m : ℕ} (f : BooleanFunction n) (g : BooleanFunction m),
      approxDegree (1 / 3) (boolComp f g) ≤
        C * approxDegree (1 / 3) f * approxDegree (1 / 3) g := by
  obtain ⟨c₁, _, hc₁, _, hred_f⟩ :=
    lemma_2_4_error_reduction (ε := (1 / 6 : ℝ≥0)) (by norm_num) (by norm_num)
  obtain ⟨C_rob, hC_rob, hrob⟩ :=
    theorem_2_8_sherstov_robustification (δ := 1 / 3) (by norm_num) (by norm_num)
  set K₀ : ℕ := Nat.clog 2 (Nat.ceil (16 / (1 / 12 : ℝ)) + 1) + 1
  refine ⟨C_rob * (c₁ + K₀), by positivity, fun {n m} f g => ?_⟩
  -- Handle degenerate `adeg = 0` cases first (constant functions).
  have hconst_of_zero {k : ℕ} {h : BooleanFunction k} (h0 : approxDegree (1 / 3) h = 0) :
      ∃ b : Bool, ∀ x : BitString k, h x = b := by
    obtain ⟨p, hp, hph⟩ := exists_mem_lowDegree_approxDegree (ε := (1 / 3 : ℝ≥0)) (f := h)
    rw [h0] at hp
    have hspan : p ∈ Submodule.span ℝ {(1 : BitString k → ℝ)} := by
      simpa [lowDegree, Set.image_singleton] using hp
    rw [Submodule.mem_span_singleton] at hspan
    obtain ⟨c, rfl⟩ := hspan
    by_cases hc : c ≤ 1 / 2
    · refine ⟨false, fun x => ?_⟩
      by_contra hne
      have ht : h x = true := by cases hx : h x <;> simp_all
      have := (abs_le.1 (hph x)).1
      simp only [ht, bitVal_true, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] at this
      norm_num at this; linarith
    · refine ⟨true, fun x => ?_⟩
      by_contra hne
      have hf : h x = false := by cases hx : h x <;> simp_all
      have := (abs_le.1 (hph x)).2
      simp only [hf, bitVal_false, sub_zero, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
        mul_one] at this
      norm_num at this; linarith
  rcases Nat.eq_zero_or_pos (approxDegree (1 / 3) f) with hf0 | hf_pos
  · obtain ⟨b, hb⟩ := hconst_of_zero hf0
    have hcomp_const : approxDegree (1 / 3) (boolComp f g) = 0 :=
      Nat.le_zero.1 (approxDegree_le_of_mem_lowDegree (const_mem_lowDegree 0 (bitVal ℝ b))
        fun x => by simp [boolComp_apply, hb])
    rw [hcomp_const]
    exact Nat.zero_le _
  rcases Nat.eq_zero_or_pos (approxDegree (1 / 3) g) with hg0 | hg_pos
  · obtain ⟨b, hb⟩ := hconst_of_zero hg0
    have hcomp_const : approxDegree (1 / 3) (boolComp f g) = 0 :=
      Nat.le_zero.1 (approxDegree_le_of_mem_lowDegree
        (const_mem_lowDegree 0 (bitVal ℝ (f fun _ => b)))
        fun x => by simp [boolComp_apply, hb])
    rw [hcomp_const]
    exact Nat.zero_le _
  -- Non-degenerate case: `adeg(f) ≥ 1`, `adeg(g) ≥ 1`.
  obtain ⟨p_f, hp_f, hpf_err⟩ := exists_mem_lowDegree_approxDegree (ε := (1 / 6 : ℝ≥0)) (f := f)
  obtain ⟨p_g, hp_g, hpg_err⟩ := exists_mem_lowDegree_approxDegree (ε := (1 / 3 : ℝ≥0)) (f := g)
  -- Rescale `p_f` by `6/7` so `|(6/7) p_f x| ≤ 1`.
  have hp_scaled_mem : ((6 / 7 : ℝ) • p_f) ∈ lowDegree ℝ (Fin n) (approxDegree (1 / 6) f) :=
    Submodule.smul_mem _ _ hp_f
  have hp_scaled_bd : ∀ z : BitString n, |((6 / 7 : ℝ) • p_f) z| ≤ 1 := fun z => by
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6 / 7)]
    have hz := abs_le.1 (hpf_err z)
    norm_num at hz
    have hpf_le : |p_f z| ≤ 7 / 6 := by
      cases hfz : f z <;> simp [hfz] at hz <;> rw [abs_le] <;> constructor <;> linarith
    linarith
  obtain ⟨P_rob, hProb_deg, hProb_err⟩ :=
    hrob hp_scaled_mem hp_scaled_bd (ε := 1 / 12) (by norm_num) (by norm_num)
  set Q : BitString (n * m) → ℝ := fun x =>
    (7 / 6 : ℝ) * MvPolynomial.eval (fun i => p_g (splitBlock x i)) P_rob
  have hQ_mem : Q ∈ lowDegree ℝ (Fin (n * m)) (P_rob.totalDegree * approxDegree (1 / 3) g) :=
    Submodule.smul_mem _ (7 / 6 : ℝ) (eval_mvPolynomial_blocks_mem_lowDegree P_rob hp_g)
  have hQ_err : ∀ x : BitString (n * m), |Q x - bitVal ℝ (boolComp f g x)| ≤
    ((1 / 3 : ℝ≥0) : ℝ) := by
    intro x
    set z : BitString n := fun i => g (splitBlock x i)
    set Δ : Fin n → ℝ := fun i => p_g (splitBlock x i) - bitVal ℝ (z i)
    have hΔ : ∀ i, |Δ i| ≤ 1 / 3 := fun i => by
      simpa [Δ, z] using hpg_err (splitBlock x i)
    have hrob_x := hProb_err z Δ hΔ
    have harg : (fun i => bitVal ℝ (z i) + Δ i) = fun i => p_g (splitBlock x i) := by
      funext i; dsimp only [Δ]; ring
    rw [harg] at hrob_x
    have h1 : |Q x - p_f z| < 7 / 72 := by
      have hrew : Q x - p_f z =
          -(7 / 6 : ℝ) * (((6 / 7 : ℝ) • p_f) z -
            MvPolynomial.eval (fun i => p_g (splitBlock x i)) P_rob) := by
        simp only [Q, Pi.smul_apply, smul_eq_mul]; ring
      rw [hrew, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 7 / 6)]
      linarith
    have h2 : |p_f z - bitVal ℝ (f z)| ≤ 1 / 6 := by simpa using hpf_err z
    have hcomp : boolComp f g x = f z := rfl
    rw [hcomp]
    norm_num
    calc |Q x - bitVal ℝ (f z)|
        = |(Q x - p_f z) + (p_f z - bitVal ℝ (f z))| := by ring_nf
      _ ≤ |Q x - p_f z| + |p_f z - bitVal ℝ (f z)| := abs_add_le _ _
      _ ≤ 7 / 72 + 1 / 6 := by linarith
      _ ≤ 1 / 3 := by norm_num
  have hdeg_le : approxDegree (1 / 3) (boolComp f g) ≤
      P_rob.totalDegree * approxDegree (1 / 3) g :=
    approxDegree_le_of_mem_lowDegree hQ_mem hQ_err
  have hProb_deg' : P_rob.totalDegree ≤ C_rob * (c₁ + K₀) * approxDegree (1 / 3) f := by
    have hf16 := (hred_f f).1
    calc P_rob.totalDegree ≤ C_rob * (approxDegree (1 / 6) f + K₀) := hProb_deg
      _ ≤ C_rob * (c₁ * approxDegree (1 / 3) f + K₀ * approxDegree (1 / 3) f) := by
          gcongr
          exact Nat.le_mul_of_pos_right K₀ hf_pos
      _ = C_rob * (c₁ + K₀) * approxDegree (1 / 3) f := by ring
  exact hdeg_le.trans (Nat.mul_le_mul_right _ hProb_deg')

end Papers.arxiv_2407_08385
