module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. Novikau, I. Joseph, "Estimating QSVT
   angles for matrix inversion with large condition numbers", arXiv:2408.15453,
   https://arxiv.org/abs/2408.15453, DOI: https://doi.org/10.1016/j.jcp.2025.113767. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15453.Defs

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Tactic.Linarith
import Papers.arxiv_2408_15453.RegInv

/-!
# Chebyshev Expansions and Discrete Fourier–Chebyshev Quadrature (`arXiv:2408.15453`, Sec. 2.2)

Formalizes the Chebyshev polynomial expansion (Eq. (12a) `\label{eq:series-Tk}`), the discrete
Fourier–Chebyshev quadrature formula (Eq. (13) `\label{eq:fourier-ck}`), and the odd-parity
structure of the target inverse approximation (Eq. (14) `\label{eq:Na-Nc}`, `main.tex:286-303`).

## Main results

* `chebyshevFourierCoeff_im_eq_zero`: the discrete quadrature coefficients (Eq. (13)) are real
  for every real-valued function `F : ℝ → ℝ`.
* `chebyshevFourierCoeff_T_eval`: exact discrete orthogonality of the quadrature formula on
  Chebyshev polynomials `T_m` for `0 ≤ k, m < N_q`.
* `chebyshevFourierCoeff_exact`: exact recovery
  `chebyshevFourierCoeff N_q k (chebyshevSeries N_c c) = c k` for all `N_c < N_q` and `k ≤ N_c`
  (with `chebyshevFourierCoeff_T_boundary_doubling` recording the factor-`2` aliasing at
  `k = m = N_q`).
* `chebyshevFourierCoeff_even_eq_zero_of_odd`, `chebyshevFourierCoeff_even_regInv_eq_zero`,
  `chebyshevSeries_odd_of_even_zero`: vanishing of all even Chebyshev coefficients for odd
  functions (in particular `ℱ(s)` and `η_qsvt ℱ(s) / κ_qsvt`), yielding odd degree `N_c` and
  even angle count `N_a = N_c + 1`.
-/

public section

namespace Papers.arxiv_2408_15453

/-- Helper: `((m : ℤ).negOnePow : ℝ) = (-1 : ℝ) ^ m`. -/
private lemma negOnePow_natCast_real (m : ℕ) : (((m : ℤ).negOnePow : ℤ) : ℝ) = (-1 : ℝ) ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, Int.negOnePow_succ, Units.val_neg, Int.cast_neg, ih, pow_succ]
    ring

/-- Root-of-unity discrete orthogonality sum:
`∑_{j=0}^{2 N - 1} exp(i d j π / N) = 2 N` if `2 N ∣ d` and `0` otherwise. -/
private lemma sum_exp_int_mul_pi_div {N : ℕ} (hN : 0 < N) (d : ℤ) :
    ∑ j ∈ Finset.range (2 * N),
      Complex.exp (Complex.I * ((d : ℝ) * (j : ℝ) * Real.pi / (N : ℝ))) =
    if (2 * (N : ℤ)) ∣ d then ((2 * N : ℕ) : ℂ) else 0 := by
  set ω : ℂ := Complex.exp (Complex.I * ((d : ℝ) * Real.pi / (N : ℝ)))
  have hterm : ∀ j : ℕ,
      Complex.exp (Complex.I * ((d : ℝ) * (j : ℝ) * Real.pi / (N : ℝ))) = ω ^ j := by
    intro j
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp_rw [hterm]
  have hω_pow : ω ^ (2 * N) = 1 := by
    rw [← Complex.exp_nat_mul]
    have harg : ((2 * N : ℕ) : ℂ) * (Complex.I * ((d : ℝ) * Real.pi / (N : ℝ))) =
        (d : ℂ) * (2 * Real.pi * Complex.I) := by
      have hN_neC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      push_cast
      field_simp [hN_neC]
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  split_ifs with hd
  · rcases hd with ⟨q, rfl⟩
    have hω1 : ω = 1 := by
      have harg : Complex.I * ((((2 * (N : ℤ) * q : ℤ) : ℝ)) * Real.pi / (N : ℝ)) =
          (q : ℂ) * (2 * Real.pi * Complex.I) := by
        have hN_neC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
        push_cast
        field_simp [hN_neC]
      change Complex.exp _ = 1
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    simp [hω1]
  · have hω_ne : ω ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨q, hq⟩
      have hN_neC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      have hmul : (d : ℂ) = ((2 * (N : ℤ) * q : ℤ) : ℂ) := by
        have hq' : Complex.I * ((d : ℂ) * (Real.pi : ℂ) / (N : ℂ)) =
            (q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
          simpa using hq
        field_simp [hN_neC] at hq'
        push_cast
        linear_combination hq'
      have hd_eq : d = 2 * (N : ℤ) * q := by exact_mod_cast hmul
      exact hd ⟨q, hd_eq⟩
    rw [geom_sum_eq hω_ne, hω_pow, sub_self, zero_div]

/-- Exact discrete orthogonality of the Fourier–Chebyshev quadrature Eq. (13) on Chebyshev
polynomials `T_m` for `0 ≤ k, m < N_q`. -/
theorem chebyshevFourierCoeff_T_eval {N_q k m : ℕ} (hk : k < N_q) (hm : m < N_q) :
    chebyshevFourierCoeff N_q k (fun s ↦ (Polynomial.Chebyshev.T ℝ m).eval s) =
      if k = m then 1 else 0 := by
  have hN : 0 < N_q := lt_of_le_of_lt (Nat.zero_le k) hk
  have hN_neC : (N_q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [chebyshevFourierCoeff_eq]
  have hterm : ∀ j : ℕ,
      (((Polynomial.Chebyshev.T ℝ m).eval
          (-Real.cos ((j : ℝ) * Real.pi / (N_q : ℝ))) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((k : ℝ) * (j : ℝ) * Real.pi / (N_q : ℝ))) =
      ((-1 : ℂ) ^ m / 2) *
        (Complex.exp
            (Complex.I * ((((k : ℤ) + (m : ℤ) : ℤ) : ℝ) * (j : ℝ) * Real.pi / (N_q : ℝ))) +
         Complex.exp
            (Complex.I * ((((k : ℤ) - (m : ℤ) : ℤ) : ℝ) * (j : ℝ) * Real.pi / (N_q : ℝ)))) := by
    intro j
    have hTneg : (Polynomial.Chebyshev.T ℝ m).eval (-Real.cos ((j : ℝ) * Real.pi / (N_q : ℝ))) =
        (-1 : ℝ) ^ m * Real.cos ((m : ℝ) * ((j : ℝ) * Real.pi / (N_q : ℝ))) := by
      rw [Polynomial.Chebyshev.T_eval_neg, Polynomial.Chebyshev.T_real_cos]
      rw [negOnePow_natCast_real]
      simp
    rw [hTneg, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]
    have hcos : (Real.cos ((m : ℝ) * ((j : ℝ) * Real.pi / (N_q : ℝ))) : ℂ) =
        (Complex.exp (Complex.I * ((m : ℂ) * (j : ℂ) * Real.pi / (N_q : ℂ))) +
         Complex.exp (-(Complex.I * ((m : ℂ) * (j : ℂ) * Real.pi / (N_q : ℂ))))) / 2 := by
      rw [Complex.ofReal_cos, Complex.cos]
      congr 1
      · congr 1
        · congr 1; push_cast; ring
        · congr 1; push_cast; ring
    rw [hcos]
    have hexp1 : Complex.exp (Complex.I * ((m : ℂ) * (j : ℂ) * Real.pi / (N_q : ℂ))) *
        Complex.exp (Complex.I * ((k : ℝ) * (j : ℝ) * Real.pi / (N_q : ℝ))) =
        Complex.exp
          (Complex.I * ((((k : ℤ) + (m : ℤ) : ℤ) : ℝ) * (j : ℝ) * Real.pi / (N_q : ℝ))) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hexp2 : Complex.exp (-(Complex.I * ((m : ℂ) * (j : ℂ) * Real.pi / (N_q : ℂ)))) *
        Complex.exp (Complex.I * ((k : ℝ) * (j : ℝ) * Real.pi / (N_q : ℝ))) =
        Complex.exp
          (Complex.I * ((((k : ℤ) - (m : ℤ) : ℤ) : ℝ) * (j : ℝ) * Real.pi / (N_q : ℝ))) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [← hexp1, ← hexp2]
    ring
  simp_rw [hterm]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_exp_int_mul_pi_div hN,
    sum_exp_int_mul_pi_div hN]
  have hd_add : (2 * (N_q : ℤ)) ∣ ((k : ℤ) + (m : ℤ)) ↔ k = 0 ∧ m = 0 := by
    constructor
    · rintro ⟨q, hq⟩
      have hq0 : q = 0 := by nlinarith
      subst hq0
      omega
    · rintro ⟨rfl, rfl⟩
      exact ⟨0, by norm_num⟩
  have hd_sub : (2 * (N_q : ℤ)) ∣ ((k : ℤ) - (m : ℤ)) ↔ k = m := by
    constructor
    · rintro ⟨q, hq⟩
      have hq0 : q = 0 := by nlinarith
      subst hq0
      omega
    · rintro rfl
      exact ⟨0, by ring⟩
  by_cases hkm : k = m
  · subst hkm
    by_cases hk0 : k = 0
    · subst hk0
      simp only [hd_add, hd_sub, and_self, ↓reduceIte, pow_zero, mul_one, Nat.cast_mul,
        Nat.cast_ofNat]
      push_cast
      field_simp [hN_neC]
      ring
    · simp only [hd_add, hd_sub, hk0, and_self, ↓reduceIte, zero_add, Nat.cast_mul,
        Nat.cast_ofNat, sub_zero]
      push_cast
      field_simp [hN_neC]
      have hpow2 : (-1 : ℂ) ^ (k * 2) = 1 := by rw [mul_comm, pow_mul]; norm_num
      rw [← pow_mul, hpow2]
  · have hnot : ¬ (k = 0 ∧ m = 0) := fun h ↦ hkm (by omega)
    simp [hd_add, hd_sub, hkm, hnot]

/-- Boundary aliasing of Eq. (13) at `k = m = N_q > 0`: the formula produces `2` rather than `1`,
showing strict inequality `N_c < N_q` is needed for exactness at the highest mode (clarifying
`main.tex:298`). -/
theorem chebyshevFourierCoeff_T_boundary_doubling {N_q : ℕ} (hN : 0 < N_q) :
    chebyshevFourierCoeff N_q N_q (fun s ↦ (Polynomial.Chebyshev.T ℝ N_q).eval s) = 2 := by
  have hN_neC : (N_q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [chebyshevFourierCoeff_eq]
  have hterm : ∀ j : ℕ,
      (((Polynomial.Chebyshev.T ℝ N_q).eval (-Real.cos ((j : ℝ) * Real.pi / (N_q : ℝ))) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((N_q : ℝ) * (j : ℝ) * Real.pi / (N_q : ℝ))) =
      (-1 : ℂ) ^ N_q := by
    intro j
    have hTneg : (Polynomial.Chebyshev.T ℝ N_q).eval (-Real.cos ((j : ℝ) * Real.pi / (N_q : ℝ))) =
        (-1 : ℝ) ^ N_q * Real.cos ((j : ℝ) * Real.pi) := by
      rw [Polynomial.Chebyshev.T_eval_neg, Polynomial.Chebyshev.T_real_cos,
        negOnePow_natCast_real]
      have harg : (N_q : ℝ) * ((j : ℝ) * Real.pi / (N_q : ℝ)) = (j : ℝ) * Real.pi := by
        field_simp [Nat.cast_ne_zero.mpr hN.ne']
      simp [harg]
    rw [hTneg, Real.cos_nat_mul_pi]
    have hexp : Complex.exp (Complex.I * ((N_q : ℝ) * (j : ℝ) * Real.pi / (N_q : ℝ))) =
        (-1 : ℂ) ^ j := by
      have harg : Complex.I * ((N_q : ℝ) * (j : ℝ) * Real.pi / (N_q : ℝ)) =
          (j : ℕ) * (Real.pi * Complex.I) := by
        push_cast; field_simp [hN_neC]
      rw [harg, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
    rw [hexp]
    push_cast
    have hsq : ((-1 : ℂ) ^ j) * ((-1 : ℂ) ^ j) = 1 := by rw [← mul_pow]; norm_num
    linear_combination (-1 : ℂ) ^ N_q * hsq
  simp_rw [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hN0 : N_q ≠ 0 := hN.ne'
  simp only [hN0, ↓reduceIte, sub_zero]
  have hpow2 : (-1 : ℂ) ^ (N_q * 2) = 1 := by rw [mul_comm, pow_mul]; norm_num
  push_cast
  field_simp [hN_neC]
  rw [← pow_mul, hpow2]

/-- Linearity of `chebyshevFourierCoeff` on finite Chebyshev expansions (Eq. (12a)). -/
theorem chebyshevFourierCoeff_chebyshevSeries (N_q N_c k : ℕ) (c : ℕ → ℝ) :
    chebyshevFourierCoeff N_q k (chebyshevSeries N_c c) =
      ∑ m ∈ Finset.range (N_c + 1),
        (c m : ℂ) *
          chebyshevFourierCoeff N_q k (fun s ↦ (Polynomial.Chebyshev.T ℝ m).eval s) := by
  simp only [chebyshevFourierCoeff_eq, chebyshevSeries_eq, Complex.ofReal_sum, Complex.ofReal_mul]
  have h1 : ∀ j : ℕ,
      (∑ x ∈ Finset.range (N_c + 1),
        (c x : ℂ) *
          (((Polynomial.Chebyshev.T ℝ x).eval
            (-Real.cos ((j : ℝ) * Real.pi / (N_q : ℝ))) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((k : ℝ) * (j : ℝ) * Real.pi / (N_q : ℝ))) =
      ∑ x ∈ Finset.range (N_c + 1),
        (c x : ℂ) *
          ((((Polynomial.Chebyshev.T ℝ x).eval
            (-Real.cos ((j : ℝ) * Real.pi / (N_q : ℝ))) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((k : ℝ) * (j : ℝ) * Real.pi / (N_q : ℝ)))) := by
    intro j
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  simp_rw [h1]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← Finset.mul_sum]
  ring

/-- **Exact Chebyshev Coefficient Recovery Theorem (Sec. 2.2, Eqs. (12a) & (13)):**
If `F̄(s) = ∑_{m=0}^{N_c} c_m T_m(s)` has degree `N_c < N_q`, then the discrete Fourier–Chebyshev
quadrature Eq. (13) recovers `c_k` exactly for every `k ≤ N_c` (and vanishes for
`N_c < k < N_q`). -/
theorem chebyshevFourierCoeff_exact {N_q N_c k : ℕ} (hNc : N_c < N_q) (hk : k < N_q)
    (c : ℕ → ℝ) :
    chebyshevFourierCoeff N_q k (chebyshevSeries N_c c) =
      if k ≤ N_c then (c k : ℂ) else 0 := by
  rw [chebyshevFourierCoeff_chebyshevSeries]
  have hterm : ∀ m ∈ Finset.range (N_c + 1),
      (c m : ℂ) * chebyshevFourierCoeff N_q k (fun s ↦ (Polynomial.Chebyshev.T ℝ m).eval s) =
        if m = k then (c k : ℂ) else 0 := by
    intro m hm
    rw [Finset.mem_range] at hm
    rw [chebyshevFourierCoeff_T_eval hk (by omega)]
    split_ifs with h1 h2
    · subst h1; simp
    · omega
    · omega
    · simp
  rw [Finset.sum_congr rfl hterm]
  rw [Finset.sum_ite_eq' (Finset.range (N_c + 1)) k (fun _ ↦ (c k : ℂ))]
  have hmem : k ∈ Finset.range (N_c + 1) ↔ k ≤ N_c := by
    rw [Finset.mem_range]; omega
  simp [hmem]

/-- The discrete Fourier–Chebyshev coefficients (Eq. (13)) have zero imaginary part for every
real-valued function `F : ℝ → ℝ` and `N_q > 0`. -/
theorem chebyshevFourierCoeff_im_eq_zero {N_q : ℕ} (hN : 0 < N_q) (k : ℕ) (F : ℝ → ℝ) :
    (chebyshevFourierCoeff N_q k F).im = 0 := by
  rw [← Complex.conj_eq_iff_im, chebyshevFourierCoeff_eq]
  rw [map_mul, Complex.conj_ofReal]
  congr 1
  rw [map_sum]
  refine Finset.sum_nbij'
    (fun j ↦ (2 * N_q - j) % (2 * N_q))
    (fun j ↦ (2 * N_q - j) % (2 * N_q))
    ?_ ?_ ?_ ?_ ?_
  · intro j _
    rw [Finset.mem_range]
    exact Nat.mod_lt _ (by omega)
  · intro j _
    rw [Finset.mem_range]
    exact Nat.mod_lt _ (by omega)
  · intro j hj
    rw [Finset.mem_range] at hj
    by_cases hj0 : j = 0
    · subst hj0; simp
    · have h1 : (2 * N_q - j) % (2 * N_q) = 2 * N_q - j := Nat.mod_eq_of_lt (by omega)
      have h2 : (2 * N_q - (2 * N_q - j)) % (2 * N_q) = j := by
        have : 2 * N_q - (2 * N_q - j) = j := by omega
        rw [this, Nat.mod_eq_of_lt hj]
      rw [h1, h2]
  · intro j hj
    rw [Finset.mem_range] at hj
    by_cases hj0 : j = 0
    · subst hj0; simp
    · have h1 : (2 * N_q - j) % (2 * N_q) = 2 * N_q - j := Nat.mod_eq_of_lt (by omega)
      have h2 : (2 * N_q - (2 * N_q - j)) % (2 * N_q) = j := by
        have : 2 * N_q - (2 * N_q - j) = j := by omega
        rw [this, Nat.mod_eq_of_lt hj]
      rw [h1, h2]
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    by_cases hj0 : j = 0
    · subst hj0; simp
    · have hmod : (2 * N_q - j) % (2 * N_q) = 2 * N_q - j := Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      have hN_ne : (N_q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      have hN_neC : (N_q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      have hcos : Real.cos (((2 * N_q - j : ℕ) : ℝ) * Real.pi / (N_q : ℝ)) =
          Real.cos ((j : ℝ) * Real.pi / (N_q : ℝ)) := by
        have hcast : ((2 * N_q - j : ℕ) : ℝ) = 2 * (N_q : ℝ) - (j : ℝ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
        rw [hcast]
        have harg : (2 * (N_q : ℝ) - (j : ℝ)) * Real.pi / (N_q : ℝ) =
            2 * Real.pi - (j : ℝ) * Real.pi / (N_q : ℝ) := by field_simp [hN_ne]
        rw [harg, Real.cos_two_pi_sub]
      rw [hcos]
      congr 1
      have hcastC : ((2 * N_q - j : ℕ) : ℂ) = 2 * (N_q : ℂ) - (j : ℂ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
      have hconj_arg : (starRingEnd ℂ) (Complex.I * ((k : ℝ) * (j : ℝ) * Real.pi / (N_q : ℝ))) =
          -(Complex.I * ((k : ℂ) * (j : ℂ) * Real.pi / (N_q : ℂ))) := by
        simp [map_div₀]
      have hrhs_arg : Complex.I * ((k : ℝ) * ((2 * N_q - j : ℕ) : ℝ) * Real.pi / (N_q : ℝ)) =
          -(Complex.I * ((k : ℂ) * (j : ℂ) * Real.pi / (N_q : ℂ))) +
            (k : ℕ) * (2 * Real.pi * Complex.I) := by
        push_cast [hcastC]
        field_simp [hN_neC]
        ring
      rw [hconj_arg, hrhs_arg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

/-- **Odd-Function Chebyshev Parity Theorem (Sec. 2.2, `main.tex:299-303`):**
For any odd function `F` (`F(-s) = -F(s)`) and `N_q > 0`, every even-index discrete
Fourier–Chebyshev coefficient vanishes: `chebyshevFourierCoeff N_q (2 * r) F = 0`. -/
theorem chebyshevFourierCoeff_even_eq_zero_of_odd {N_q : ℕ} (hN : 0 < N_q) (r : ℕ)
    {F : ℝ → ℝ} (hodd : ∀ s, F (-s) = -F s) :
    chebyshevFourierCoeff N_q (2 * r) F = 0 := by
  rw [chebyshevFourierCoeff_eq]
  set S : ℂ := ∑ j ∈ Finset.range (2 * N_q),
      (F (-Real.cos ((j : ℝ) * Real.pi / (N_q : ℝ))) : ℂ) *
        Complex.exp (Complex.I * (((2 * r : ℕ) : ℝ) * (j : ℝ) * Real.pi / (N_q : ℝ)))
  have hS : S = -S := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij'
      (fun j ↦ (j + N_q) % (2 * N_q))
      (fun j ↦ (j + N_q) % (2 * N_q))
      ?_ ?_ ?_ ?_ ?_
    · intro j _; rw [Finset.mem_range]; exact Nat.mod_lt _ (by omega)
    · intro j _; rw [Finset.mem_range]; exact Nat.mod_lt _ (by omega)
    · intro j hj
      rw [Finset.mem_range] at hj
      have : ((j + N_q) % (2 * N_q) + N_q) % (2 * N_q) = (j + 2 * N_q) % (2 * N_q) := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        congr 1; omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    · intro j hj
      rw [Finset.mem_range] at hj
      have : ((j + N_q) % (2 * N_q) + N_q) % (2 * N_q) = (j + 2 * N_q) % (2 * N_q) := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        congr 1; omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    · intro j hj
      rw [Finset.mem_range] at hj
      have hN_ne : (N_q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      have hN_neC : (N_q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      have hcos : Real.cos ((((j + N_q) % (2 * N_q) : ℕ) : ℝ) * Real.pi / (N_q : ℝ)) =
          -Real.cos ((j : ℝ) * Real.pi / (N_q : ℝ)) := by
        by_cases hlt : j < N_q
        · have hmod : (j + N_q) % (2 * N_q) = j + N_q := Nat.mod_eq_of_lt (by omega)
          rw [hmod, Nat.cast_add]
          have harg : ((j : ℝ) + (N_q : ℝ)) * Real.pi / (N_q : ℝ) =
              (j : ℝ) * Real.pi / (N_q : ℝ) + Real.pi := by field_simp [hN_ne]
          rw [harg, Real.cos_add_pi]
        · have hmod : (j + N_q) % (2 * N_q) = j - N_q := by
            have : j + N_q = (j - N_q) + 2 * N_q := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hmod, Nat.cast_sub (by omega)]
          have harg : ((j : ℝ) - (N_q : ℝ)) * Real.pi / (N_q : ℝ) =
              (j : ℝ) * Real.pi / (N_q : ℝ) - Real.pi := by field_simp [hN_ne]
          rw [harg, Real.cos_sub_pi]
      have hF : F (-Real.cos ((((j + N_q) % (2 * N_q) : ℕ) : ℝ) * Real.pi / (N_q : ℝ))) =
          -F (-Real.cos ((j : ℝ) * Real.pi / (N_q : ℝ))) := by
        rw [hcos, neg_neg]
        have := hodd (Real.cos ((j : ℝ) * Real.pi / (N_q : ℝ)))
        linarith
      have hexp : Complex.exp (Complex.I * (((2 * r : ℕ) : ℝ) *
            (((j + N_q) % (2 * N_q) : ℕ) : ℝ) * Real.pi / (N_q : ℝ))) =
          Complex.exp (Complex.I * (((2 * r : ℕ) : ℝ) * (j : ℝ) * Real.pi / (N_q : ℝ))) := by
        by_cases hlt : j < N_q
        · have hmod : (j + N_q) % (2 * N_q) = j + N_q := Nat.mod_eq_of_lt (by omega)
          rw [hmod]
          have harg : Complex.I * (((2 * r : ℕ) : ℝ) * ((j + N_q : ℕ) : ℝ) * Real.pi / (N_q : ℝ)) =
              Complex.I * (((2 * r : ℕ) : ℝ) * (j : ℝ) * Real.pi / (N_q : ℝ)) +
                (r : ℕ) * (2 * Real.pi * Complex.I) := by
            push_cast; field_simp [hN_neC]
          rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
        · have hmod : (j + N_q) % (2 * N_q) = j - N_q := by
            have : j + N_q = (j - N_q) + 2 * N_q := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hmod]
          have hcastC : ((j - N_q : ℕ) : ℂ) = (j : ℂ) - (N_q : ℂ) := by
            rw [Nat.cast_sub (by omega)]
          have harg : Complex.I * (((2 * r : ℕ) : ℝ) * ((j - N_q : ℕ) : ℝ) * Real.pi / (N_q : ℝ)) =
              Complex.I * (((2 * r : ℕ) : ℝ) * (j : ℝ) * Real.pi / (N_q : ℝ)) +
                ((- (r : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
            push_cast [hcastC]; field_simp [hN_neC]; ring
          rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      rw [hF, hexp, Complex.ofReal_neg, neg_mul, neg_neg]
  have hS0 : S = 0 := by
    have : (2 : ℂ) * S = 0 := by linear_combination hS
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  rw [hS0, mul_zero]

/-- All even Fourier–Chebyshev coefficients of the regularized inverse `ℱ(s)` vanish
(Sec. 2.2, `main.tex:299-303`). -/
theorem chebyshevFourierCoeff_even_regInv_eq_zero {N_q : ℕ} (hN : 0 < N_q) (r : ℕ) (κ : ℝ) :
    chebyshevFourierCoeff N_q (2 * r) (regInv κ) = 0 :=
  chebyshevFourierCoeff_even_eq_zero_of_odd hN r (regInv_neg κ)

/-- All even Fourier–Chebyshev coefficients of the normalized target `η_qsvt ℱ(s) / κ_qsvt`
vanish. -/
theorem chebyshevFourierCoeff_even_normalizedTarget_eq_zero {N_q : ℕ} (hN : 0 < N_q) (r : ℕ)
    (η κ : ℝ) :
    chebyshevFourierCoeff N_q (2 * r) (normalizedTarget η κ) = 0 := by
  apply chebyshevFourierCoeff_even_eq_zero_of_odd hN r
  intro s
  rw [normalizedTarget_eq, normalizedTarget_eq, regInv_neg]
  ring

/-- A Chebyshev series with vanishing even coefficients is an odd function (and when its degree
`N_c` is odd, `N_a = N_c + 1` is even, Eq. (14) `\label{eq:Na-Nc}`). -/
theorem chebyshevSeries_odd_of_even_zero (N_c : ℕ) {c : ℕ → ℝ}
    (heven : ∀ r, c (2 * r) = 0) (s : ℝ) :
    chebyshevSeries N_c c (-s) = -chebyshevSeries N_c c s := by
  rw [chebyshevSeries_eq, chebyshevSeries_eq, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · have h2r : r + r = 2 * r := by omega
    rw [h2r, heven r]; simp
  · rw [Polynomial.Chebyshev.T_eval_neg, negOnePow_natCast_real, Odd.neg_one_pow ⟨r, rfl⟩]
    ring

end Papers.arxiv_2408_15453
