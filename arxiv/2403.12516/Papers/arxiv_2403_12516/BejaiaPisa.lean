module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lejla Smajlović, Zenan Šabanac, Lamija
   Šćeta, "Relations between Chebyshev, Fibonacci and Lucas polynomials via trigonometric sums",
   arXiv:2403.12516, https://arxiv.org/abs/2403.12516. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_12516.Preliminaries

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# Bejaia and Pisa Numbers and Odd-Cycle Resistance Identities

This module formalizes Section 5.4 of Smajlović, Šabanac, and Šćeta, *Relations between Chebyshev,
Fibonacci and Lucas polynomials via trigonometric sums* (`arXiv:2403.12516v1`):

1. **Bejaia and Pisa numbers (`bejaiaNumber`, `pisaNumber`) and odd-cycle constant
   (`oddCycleResistanceConst`)**: Chair's generalizations $\mathcal{B}_\ell(N)$ and
   $\mathcal{P}_\ell(N)$ of bisected Fibonacci and Lucas numbers together with the constant $D_N$.
2. **Corollary 5.7 (equation `(5.13)`)**: evaluation of the finite trigonometric sum
   $$
     \frac{4}{N} \sum_{n=0}^{(N-1)/2} \frac{\sin^2(2n\ell\pi / N)}{N - 4\sin^2(n\pi / N)}
       = \frac{U_{N - 2\ell - 1}(-N/2 + 1) + U_{2\ell - 1}(-N/2 + 1) - U_{N - 1}(-N/2 + 1)}
              {2 T_N(-N/2 + 1) - 2}
   $$
   for odd $N \ge 5$ and $2\ell \le N$ (`sum_sin_sq_div_sub_four_mul_sin_sq_eq_chebyshev`).
3. **Chair's odd-cycle identity (equation `(5.12)`)**: unconditional proof equating the
   trigonometric sum with $\frac{1}{2}\mathcal{B}_{2\ell}(N) - \frac{1}{2}\sqrt{N(N-4)}
   \mathcal{B}_\ell^2(N) D_N$ (`sum_sin_sq_div_sub_four_mul_sin_sq_eq_bejaia`).
4. **Examples 5.8 and 5.9**: specializations at $N = 9$ (`bejaia_nine_fibonacci_identity`) and
   $N = L_{2k} + 2$ with $L_{2k}$ odd (`bejaia_lucas_two_mul_fibonacci_identity`, with repaired
   index $F_{4\ell k}$; see `README.md`).

## Main declarations

* `bejaiaNumber`, `pisaNumber`, `oddCycleResistanceConst`: definitions and `_def` unfolding
  lemmas.
* `sum_sin_sq_div_sub_four_mul_sin_sq_eq_chebyshev`: Corollary 5.7 (equation `(5.13)`).
* `sum_sin_sq_div_sub_four_mul_sin_sq_eq_bejaia`: Chair's odd-cycle identity (equation `(5.12)`).
* `bejaia_nine_fibonacci_identity`: Example 5.8 ($N = 9$).
* `bejaia_lucas_two_mul_fibonacci_identity`: Example 5.9 ($N = L_{2k} + 2$ with repaired index
  $F_{4\ell k}$).

## Source correspondence

* Section 5.4 (`arXiv:2403.12516v1`, lines 813–881):
  * Definitions of $\mathcal{B}_\ell(N)$, $\mathcal{P}_\ell(N)$, and $D_N$ (lines 819–837):
    `bejaiaNumber`, `bejaiaNumber_def`, `pisaNumber`, `pisaNumber_def`,
    `oddCycleResistanceConst`, `oddCycleResistanceConst_def`.
  * Chair's odd-cycle identity (equation `(5.12)`): `sum_sin_sq_div_sub_four_mul_sin_sq_eq_bejaia`.
  * Corollary 5.7 (equation `(5.13)`): `sum_sin_sq_div_sub_four_mul_sin_sq_eq_chebyshev`.
  * Example 5.8 (lines 854–873): `bejaia_nine_fibonacci_identity`.
  * Example 5.9 (lines 875–881): `bejaia_lucas_two_mul_fibonacci_identity` (with repaired index
    $F_{4\ell k}$; see `README.md`).
-/

@[expose] public section

namespace Papers.arxiv_2403_12516

open Polynomial Polynomial.Chebyshev Real

/-! ### Bejaia and Pisa numbers and the odd-cycle resistance constant -/

/-- The Bejaia number `𝓑_ℓ(N)` generalizing the bisected Fibonacci numbers `F_{2ℓ}`. -/
noncomputable def bejaiaNumber (N ℓ : ℕ) : ℝ :=
  (1 / Real.sqrt ((N : ℝ) * ((N : ℝ) - 4))) *
    ((((N : ℝ) - 2 + Real.sqrt ((N : ℝ) * ((N : ℝ) - 4))) / 2) ^ ℓ -
      (((N : ℝ) - 2 - Real.sqrt ((N : ℝ) * ((N : ℝ) - 4))) / 2) ^ ℓ)

/-- Explicit defining formula for `bejaiaNumber`. -/
theorem bejaiaNumber_def (N ℓ : ℕ) :
    bejaiaNumber N ℓ =
      (1 / Real.sqrt ((N : ℝ) * ((N : ℝ) - 4))) *
        ((((N : ℝ) - 2 + Real.sqrt ((N : ℝ) * ((N : ℝ) - 4))) / 2) ^ ℓ -
          (((N : ℝ) - 2 - Real.sqrt ((N : ℝ) * ((N : ℝ) - 4))) / 2) ^ ℓ) :=
  rfl

/-- The Pisa number `𝓟_ℓ(N)` generalizing the bisected Lucas numbers `L_{2ℓ}`. -/
noncomputable def pisaNumber (N ℓ : ℕ) : ℝ :=
  (((N : ℝ) - 2 + Real.sqrt ((N : ℝ) * ((N : ℝ) - 4))) / 2) ^ ℓ +
    (((N : ℝ) - 2 - Real.sqrt ((N : ℝ) * ((N : ℝ) - 4))) / 2) ^ ℓ

/-- Explicit defining formula for `pisaNumber`. -/
theorem pisaNumber_def (N ℓ : ℕ) :
    pisaNumber N ℓ =
      (((N : ℝ) - 2 + Real.sqrt ((N : ℝ) * ((N : ℝ) - 4))) / 2) ^ ℓ +
        (((N : ℝ) - 2 - Real.sqrt ((N : ℝ) * ((N : ℝ) - 4))) / 2) ^ ℓ :=
  rfl

/-- The odd-cycle resistance constant `D_N` appearing in Chair's two-point resistance formula
for the complete graph minus `N` opposite edges (`N` odd). -/
noncomputable def oddCycleResistanceConst (N : ℕ) : ℝ :=
  (1 - (((N : ℝ) - 2 - Real.sqrt ((N : ℝ) * ((N : ℝ) - 4))) / 2) ^ N) *
    (1 + (((N : ℝ) - 2 - Real.sqrt ((N : ℝ) * ((N : ℝ) - 4))) / 2) ^ N)⁻¹

/-- Explicit defining formula for `oddCycleResistanceConst`. -/
theorem oddCycleResistanceConst_def (N : ℕ) :
    oddCycleResistanceConst N =
      (1 - (((N : ℝ) - 2 - Real.sqrt ((N : ℝ) * ((N : ℝ) - 4))) / 2) ^ N) *
        (1 + (((N : ℝ) - 2 - Real.sqrt ((N : ℝ) * ((N : ℝ) - 4))) / 2) ^ N)⁻¹ :=
  rfl

/-! ### Corollary 5.7 (equation `(5.13)`) -/

private lemma coe_int_negOnePow_natCast (n : ℕ) :
    (((n : ℤ).negOnePow : ℤ) : ℝ) = (-1 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, Int.negOnePow_succ, Units.val_neg, Int.cast_neg, ih, pow_succ]
    ring

private lemma four_mul_sin_sq_lt_of_five_le {N : ℕ} (hN : 5 ≤ N) (θ : ℝ) :
    4 * Real.sin θ ^ 2 < (N : ℝ) := by
  have h5 : (5 : ℝ) ≤ N := by exact_mod_cast hN
  have hsin : Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one θ
  linarith

private lemma odd_chebyshevT_ne_one {N : ℕ} (hN_odd : Odd N) (hN : 5 ≤ N) :
    (T ℝ N).eval (-(N : ℝ) / 2 + 1) ≠ 1 := by
  have hN_ge : (5 : ℝ) ≤ N := by exact_mod_cast hN
  have harg : -(N : ℝ) / 2 + 1 = -((N : ℝ) / 2 - 1) := by ring
  rw [harg, T_eval_neg, coe_int_negOnePow_natCast, hN_odd.neg_one_pow]
  have hy : (3 / 2 : ℝ) ≤ (N : ℝ) / 2 - 1 := by linarith
  have hT_ge : 1 < (T ℝ N).eval ((N : ℝ) / 2 - 1) := by
    have hmono : ∀ k : ℕ, 1 ≤ k →
        1 < (T ℝ k).eval ((N : ℝ) / 2 - 1) ∧
          (T ℝ k).eval ((N : ℝ) / 2 - 1) < (T ℝ (k + 1)).eval ((N : ℝ) / 2 - 1) := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base =>
        have hT_one : (T ℝ (1 : ℕ)).eval ((N : ℝ) / 2 - 1) = (N : ℝ) / 2 - 1 := by
          rw [Nat.cast_one, T_one, eval_X]
        have hT2 : (T ℝ ((1 : ℕ) + 1)).eval ((N : ℝ) / 2 - 1) =
            2 * ((N : ℝ) / 2 - 1) ^ 2 - 1 := by
          rw [Nat.cast_one, show ((1 : ℤ) + 1) = 2 by rfl, T_two]
          simp
        rw [hT_one, hT2]
        have hy2 : 1 < ((N : ℝ) / 2 - 1) ^ 2 := by nlinarith
        exact ⟨by linarith, by nlinarith⟩
      | succ d hd ih =>
        obtain ⟨h1, h2⟩ := ih
        norm_cast at h2
        have hstep : (T ℝ ((d + 1 : ℕ) + 1)).eval ((N : ℝ) / 2 - 1) =
            2 * ((N : ℝ) / 2 - 1) * (T ℝ (d + 1 : ℕ)).eval ((N : ℝ) / 2 - 1) -
              (T ℝ d).eval ((N : ℝ) / 2 - 1) := by
          rw [show ((d + 1 : ℕ) : ℤ) + 1 = (d : ℤ) + 2 by push_cast; ring, T_add_two]
          simp only [eval_sub, eval_mul, eval_ofNat, eval_X]
          push_cast
          rfl
        rw [hstep]
        have h2y : 2 < 2 * ((N : ℝ) / 2 - 1) := by linarith
        have hpos : 0 < (T ℝ (d + 1 : ℕ)).eval ((N : ℝ) / 2 - 1) :=
          lt_trans zero_lt_one (lt_trans h1 h2)
        have hprod :
            0 < 2 * ((N : ℝ) / 2 - 1) * (T ℝ (d + 1 : ℕ)).eval ((N : ℝ) / 2 - 1) -
              2 * (T ℝ (d + 1 : ℕ)).eval ((N : ℝ) / 2 - 1) := by
          nlinarith
        exact ⟨by linarith, by linarith⟩
    exact (hmono N (by omega)).1
  linarith

private lemma odd_sum_half_eq_full_sum {N : ℕ} (hN_odd : Odd N) (f : ℕ → ℝ)
    (hf0 : f 0 = 0) (hfsymm : ∀ j : ℕ, 1 ≤ j → j < N → f (N - j) = f j) :
    2 * ∑ n ∈ Finset.range ((N - 1) / 2 + 1), f n = ∑ j ∈ Finset.range N, f j := by
  obtain ⟨k, rfl⟩ := hN_odd
  have hk : (2 * k + 1 - 1) / 2 + 1 = k + 1 := by omega
  rw [hk, Finset.range_eq_Ico (k + 1),
    Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < k + 1), hf0, zero_add]
  have hfull : ∑ j ∈ Finset.Ico 0 (2 * k + 1), f j =
      f 0 + ∑ j ∈ Finset.Ico 1 (2 * k + 1), f j :=
    Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < 2 * k + 1) f
  rw [Finset.range_eq_Ico (2 * k + 1), hfull, hf0, zero_add,
    ← Finset.sum_Ico_consecutive f (by omega : 1 ≤ k + 1) (by omega : k + 1 ≤ 2 * k + 1)]
  have hsymm : ∑ j ∈ Finset.Ico (k + 1) (2 * k + 1), f j = ∑ j ∈ Finset.Ico 1 (k + 1), f j := by
    refine Finset.sum_nbij (fun j ↦ 2 * k + 1 - j) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_Ico] at hj ⊢
      omega
    · intro j₁ hj₁ j₂ hj₂ h
      dsimp only at h
      rw [Finset.mem_coe, Finset.mem_Ico] at hj₁ hj₂
      omega
    · intro r hr
      rw [Finset.mem_coe, Finset.mem_Ico] at hr
      refine ⟨2 * k + 1 - r, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), ?_⟩
      dsimp only
      omega
    · intro j hj
      rw [Finset.mem_Ico] at hj
      exact (hfsymm j (by omega) (by omega)).symm
  rw [hsymm, zero_add, two_mul]

private lemma sum_cos_div_neg_half_N_add_two_sin_sq {N r : ℕ} (hN_odd : Odd N) (hN : 5 ≤ N)
    (hr : r ≤ N) :
    (1 / (N : ℝ)) * ∑ j ∈ Finset.range N,
        Real.cos (2 * (j * r * Real.pi / N)) /
          (-(N : ℝ) / 2 + 2 * Real.sin (Real.pi * j / N) ^ 2) =
      ((U ℝ ((N : ℤ) - r - 1)).eval (-(N : ℝ) / 2 + 1) +
          (U ℝ ((r : ℤ) - 1)).eval (-(N : ℝ) / 2 + 1)) /
        ((T ℝ N).eval (-(N : ℝ) / 2 + 1) - 1) := by
  have hT_real : (T ℝ N).eval (-(N : ℝ) / 2 + 1) ≠ 1 := odd_chebyshevT_ne_one hN_odd hN
  have hT_complex : (T ℂ N).eval (((-(N : ℝ) / 2 : ℝ) : ℂ) + 1) ≠ 1 := by
    rw [show (((-(N : ℝ) / 2 : ℝ) : ℂ) + 1) = ((-(N : ℝ) / 2 + 1 : ℝ) : ℂ) by push_cast; ring,
      ← complex_ofReal_eval_T]
    exact_mod_cast hT_real
  have hres := congrArg Complex.re (sum_circle_resolvent (by omega : 1 ≤ N) hr hT_complex)
  have hlhs : ((1 / (N : ℂ)) * ∑ j ∈ Finset.range N,
      Complex.exp (2 * Real.pi * Complex.I * (j * r : ℝ) / N) /
        (((-(N : ℝ) / 2 : ℝ) : ℂ) + 2 * (Real.sin (Real.pi * j / N) : ℂ) ^ 2)).re =
      (1 / (N : ℝ)) * ∑ j ∈ Finset.range N,
        Real.cos (2 * (j * r * Real.pi / N)) /
          (-(N : ℝ) / 2 + 2 * Real.sin (Real.pi * j / N) ^ 2) := by
    rw [show (1 / (N : ℂ)) = ((1 / (N : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul, Complex.re_sum]
    refine congrArg ((1 / (N : ℝ)) * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
    have hden : (((-(N : ℝ) / 2 : ℝ) : ℂ) + 2 * (Real.sin (Real.pi * j / N) : ℂ) ^ 2) =
        ((-(N : ℝ) / 2 + 2 * Real.sin (Real.pi * j / N) ^ 2 : ℝ) : ℂ) := by push_cast; ring
    have hnum : 2 * (Real.pi : ℂ) * Complex.I * (j * r : ℝ) / N =
        ((2 * (j * r * Real.pi / N) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hden, hnum, Complex.div_ofReal_re, Complex.exp_ofReal_mul_I_re]
  have hrhs : (((U ℂ ((N : ℤ) - r - 1)).eval (((-(N : ℝ) / 2 : ℝ) : ℂ) + 1) +
        (U ℂ ((r : ℤ) - 1)).eval (((-(N : ℝ) / 2 : ℝ) : ℂ) + 1)) /
        ((T ℂ N).eval (((-(N : ℝ) / 2 : ℝ) : ℂ) + 1) - 1)).re =
      ((U ℝ ((N : ℤ) - r - 1)).eval (-(N : ℝ) / 2 + 1) +
          (U ℝ ((r : ℤ) - 1)).eval (-(N : ℝ) / 2 + 1)) /
        ((T ℝ N).eval (-(N : ℝ) / 2 + 1) - 1) := by
    rw [show (((-(N : ℝ) / 2 : ℝ) : ℂ) + 1) = ((-(N : ℝ) / 2 + 1 : ℝ) : ℂ) by push_cast; ring,
      ← complex_ofReal_eval_U, ← complex_ofReal_eval_U, ← complex_ofReal_eval_T]
    norm_cast
  rwa [hlhs, hrhs] at hres

/-- Chebyshev evaluation of the odd-cycle resistance trigonometric sum for odd `N ≥ 5` and
`2 * ℓ ≤ N`:
`(4 / N) * ∑_{n=0}^{(N-1)/2} sin^2(2nℓπ / N) / (N - 4 sin^2(nπ / N)) =
  (U_{N - 2ℓ - 1}(-N/2 + 1) + U_{2ℓ - 1}(-N/2 + 1) - U_{N - 1}(-N/2 + 1)) /
    (2 T_N(-N/2 + 1) - 2)`. -/
theorem sum_sin_sq_div_sub_four_mul_sin_sq_eq_chebyshev {N ℓ : ℕ} (hN_odd : Odd N) (hN : 5 ≤ N)
    (hℓ : 2 * ℓ ≤ N) :
    (4 / (N : ℝ)) * ∑ n ∈ Finset.range ((N - 1) / 2 + 1),
        Real.sin (2 * n * ℓ * Real.pi / N) ^ 2 /
          ((N : ℝ) - 4 * Real.sin (n * Real.pi / N) ^ 2) =
      ((U ℝ ((N : ℤ) - 2 * ℓ - 1)).eval (-(N : ℝ) / 2 + 1) +
          (U ℝ ((2 * ℓ : ℤ) - 1)).eval (-(N : ℝ) / 2 + 1) -
          (U ℝ ((N : ℤ) - 1)).eval (-(N : ℝ) / 2 + 1)) /
        (2 * (T ℝ N).eval (-(N : ℝ) / 2 + 1) - 2) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfold := odd_sum_half_eq_full_sum hN_odd
    (fun j : ℕ ↦ Real.sin (2 * j * ℓ * Real.pi / N) ^ 2 /
      ((N : ℝ) - 4 * Real.sin (j * Real.pi / N) ^ 2))
    (by simp)
    (fun j _ hj ↦ by
      have hsin1 : Real.sin (2 * ((N - j : ℕ) : ℝ) * ℓ * Real.pi / N) ^ 2 =
          Real.sin (2 * j * ℓ * Real.pi / N) ^ 2 := by
        rw [Nat.cast_sub hj.le]
        have hang : 2 * ((N : ℝ) - j) * ℓ * Real.pi / N =
            (ℓ : ℝ) * (2 * Real.pi) - 2 * j * ℓ * Real.pi / N := by
          field_simp [hN0]
        rw [hang, Real.sin_nat_mul_two_pi_sub, neg_sq]
      have hsin2 : Real.sin (((N - j : ℕ) : ℝ) * Real.pi / N) ^ 2 =
          Real.sin (j * Real.pi / N) ^ 2 := by
        rw [Nat.cast_sub hj.le]
        have hang : ((N : ℝ) - j) * Real.pi / N = Real.pi - j * Real.pi / N := by
          field_simp [hN0]
        rw [hang, Real.sin_pi_sub]
      rw [hsin1, hsin2])
  have h1 := sum_cos_div_neg_half_N_add_two_sin_sq hN_odd hN hℓ
  have h0 := sum_cos_div_neg_half_N_add_two_sin_sq hN_odd hN (Nat.zero_le N)
  simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, Real.cos_zero, sub_zero, zero_sub,
    U_neg_one, Polynomial.eval_zero, add_zero] at h0
  have hsub := congrArg₂ (· - ·) h1 h0
  rw [← mul_sub, ← Finset.sum_sub_distrib] at hsub
  simp_rw [← sub_div] at hsub
  have htrig : (1 / (N : ℝ)) * ∑ j ∈ Finset.range N,
        (Real.cos (2 * (j * (2 * ℓ : ℕ) * Real.pi / N)) - 1) /
          (-(N : ℝ) / 2 + 2 * Real.sin (Real.pi * j / N) ^ 2) =
      (4 / (N : ℝ)) * ∑ j ∈ Finset.range N,
        Real.sin (2 * j * ℓ * Real.pi / N) ^ 2 /
          ((N : ℝ) - 4 * Real.sin (j * Real.pi / N) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcos : Real.cos (2 * (j * (2 * ℓ : ℕ) * Real.pi / N)) - 1 =
        -2 * Real.sin (2 * j * ℓ * Real.pi / N) ^ 2 := by
      rw [show 2 * ((j : ℝ) * (2 * ℓ : ℕ) * Real.pi / N) =
        2 * (2 * j * ℓ * Real.pi / N) by push_cast; ring, Real.cos_two_mul']
      have hsq := Real.sin_sq_add_cos_sq (2 * j * ℓ * Real.pi / N)
      linarith
    have hlt := four_mul_sin_sq_lt_of_five_le hN (j * Real.pi / N)
    have hden1 : (N : ℝ) - 4 * Real.sin (j * Real.pi / N) ^ 2 ≠ 0 := by linarith
    have hden2 : -(N : ℝ) / 2 + 2 * Real.sin (Real.pi * j / N) ^ 2 =
        (-1 / 2 : ℝ) * ((N : ℝ) - 4 * Real.sin (j * Real.pi / N) ^ 2) := by
      rw [show Real.pi * (j : ℝ) / N = j * Real.pi / N by ring]
      ring
    rw [hcos, hden2]
    field_simp [hN0, hden1]
    ring
  rw [htrig, ← hfold] at hsub
  have hT_ne : (T ℝ N).eval (-(N : ℝ) / 2 + 1) - 1 ≠ 0 :=
    sub_ne_zero.mpr (odd_chebyshevT_ne_one hN_odd hN)
  have hT_ne2 : 2 * (T ℝ N).eval (-(N : ℝ) / 2 + 1) - 2 ≠ 0 := fun h ↦ hT_ne (by linarith)
  push_cast at hsub ⊢
  calc
    (4 / (N : ℝ)) * ∑ n ∈ Finset.range ((N - 1) / 2 + 1),
        Real.sin (2 * n * ℓ * Real.pi / N) ^ 2 /
          ((N : ℝ) - 4 * Real.sin (n * Real.pi / N) ^ 2)
      = (1 / 2 : ℝ) * ((4 / (N : ℝ)) * (2 * ∑ n ∈ Finset.range ((N - 1) / 2 + 1),
          Real.sin (2 * n * ℓ * Real.pi / N) ^ 2 /
            ((N : ℝ) - 4 * Real.sin (n * Real.pi / N) ^ 2))) := by ring
    _ = (1 / 2 : ℝ) * (((U ℝ ((N : ℤ) - 2 * ℓ - 1)).eval (-(N : ℝ) / 2 + 1) +
          (U ℝ ((2 * ℓ : ℤ) - 1)).eval (-(N : ℝ) / 2 + 1) -
          (U ℝ ((N : ℤ) - 1)).eval (-(N : ℝ) / 2 + 1)) /
        ((T ℝ N).eval (-(N : ℝ) / 2 + 1) - 1)) := by rw [hsub]
    _ = ((U ℝ ((N : ℤ) - 2 * ℓ - 1)).eval (-(N : ℝ) / 2 + 1) +
          (U ℝ ((2 * ℓ : ℤ) - 1)).eval (-(N : ℝ) / 2 + 1) -
          (U ℝ ((N : ℤ) - 1)).eval (-(N : ℝ) / 2 + 1)) /
        (2 * (T ℝ N).eval (-(N : ℝ) / 2 + 1) - 2) := by
        field_simp [hT_ne, hT_ne2]

/-! ### Chair's identity (equation `(5.12)`) -/

private lemma bejaia_chebyshev_algebra {Δ A B u v : ℝ}
    (hAB : A * B = 1) (huv : u * v = 1) (hΔ : Δ ≠ 0) (h1B : 1 + B ≠ 0) (hA1 : A + 1 ≠ 0) :
    ((A * v ^ 2 - B * u ^ 2) / Δ + -(u ^ 2 - v ^ 2) / Δ - (A - B) / Δ) /
        (2 * (-(A + B) / 2) - 2) =
      (1 / 2 : ℝ) * ((u ^ 2 - v ^ 2) / Δ) -
        (Δ / 2) * ((u - v) / Δ) ^ 2 * ((1 - B) * (1 + B)⁻¹) := by
  have hden : 2 * (-(A + B) / 2) - 2 = -((1 + B) * (A + 1)) := by
    calc 2 * (-(A + B) / 2) - 2
        = -((1 + B) * (A + 1)) + (A * B - 1) := by ring
      _ = -((1 + B) * (A + 1)) := by rw [hAB]; ring
  have hnum : (A * v ^ 2 - B * u ^ 2) - (u ^ 2 - v ^ 2) - (A - B) =
      -(A + 1) * (1 - v ^ 2 + B * u ^ 2 - B) := by
    calc (A * v ^ 2 - B * u ^ 2) - (u ^ 2 - v ^ 2) - (A - B)
        = -(A + 1) * (1 - v ^ 2 + B * u ^ 2 - B) + (u ^ 2 - 1) * (A * B - 1) := by ring
      _ = -(A + 1) * (1 - v ^ 2 + B * u ^ 2 - B) := by rw [hAB]; ring
  have hrhs_num : (u ^ 2 - v ^ 2) * (1 + B) - (u - v) ^ 2 * (1 - B) =
      2 * (1 - v ^ 2 + B * u ^ 2 - B) := by
    calc (u ^ 2 - v ^ 2) * (1 + B) - (u - v) ^ 2 * (1 - B)
        = 2 * (1 - v ^ 2 + B * u ^ 2 - B) + (2 - 2 * B) * (u * v - 1) := by ring
      _ = 2 * (1 - v ^ 2 + B * u ^ 2 - B) := by rw [huv]; ring
  have hlhs :
      ((A * v ^ 2 - B * u ^ 2) / Δ + -(u ^ 2 - v ^ 2) / Δ - (A - B) / Δ) /
          (2 * (-(A + B) / 2) - 2) =
        (1 - v ^ 2 + B * u ^ 2 - B) / (Δ * (1 + B)) := by
    have hdiv_num : (A * v ^ 2 - B * u ^ 2) / Δ + -(u ^ 2 - v ^ 2) / Δ - (A - B) / Δ =
        ((A * v ^ 2 - B * u ^ 2) - (u ^ 2 - v ^ 2) - (A - B)) / Δ := by ring
    rw [hdiv_num, hnum, hden]
    field_simp [hΔ, h1B, hA1]
  have hrhs :
      (1 / 2 : ℝ) * ((u ^ 2 - v ^ 2) / Δ) -
          (Δ / 2) * ((u - v) / Δ) ^ 2 * ((1 - B) * (1 + B)⁻¹) =
        (1 - v ^ 2 + B * u ^ 2 - B) / (Δ * (1 + B)) := by
    have hstep :
        (1 / 2 : ℝ) * ((u ^ 2 - v ^ 2) / Δ) -
            (Δ / 2) * ((u - v) / Δ) ^ 2 * ((1 - B) * (1 + B)⁻¹) =
          ((u ^ 2 - v ^ 2) * (1 + B) - (u - v) ^ 2 * (1 - B)) / (2 * Δ * (1 + B)) := by
      field_simp [hΔ, h1B]
    rw [hstep, hrhs_num]
    field_simp [hΔ, h1B]
  rw [hlhs, hrhs]

/-- Chair's odd-cycle resistance identity in terms of Bejaia numbers and `oddCycleResistanceConst`
for odd `N ≥ 5` and `2 * ℓ ≤ N`:
`(4 / N) * ∑_{n=0}^{(N-1)/2} sin^2(2nℓπ / N) / (N - 4 sin^2(nπ / N)) =
  𝓑_{2ℓ}(N) / 2 - (√(N(N - 4)) / 2) * 𝓑_ℓ(N)^2 * D_N`. -/
theorem sum_sin_sq_div_sub_four_mul_sin_sq_eq_bejaia {N ℓ : ℕ} (hN_odd : Odd N) (hN : 5 ≤ N)
    (hℓ : 2 * ℓ ≤ N) :
    (4 / (N : ℝ)) * ∑ n ∈ Finset.range ((N - 1) / 2 + 1),
        Real.sin (2 * n * ℓ * Real.pi / N) ^ 2 /
          ((N : ℝ) - 4 * Real.sin (n * Real.pi / N) ^ 2) =
      bejaiaNumber N (2 * ℓ) / 2 -
        (Real.sqrt ((N : ℝ) * ((N : ℝ) - 4)) / 2) *
          bejaiaNumber N ℓ ^ 2 * oddCycleResistanceConst N := by
  rw [sum_sin_sq_div_sub_four_mul_sin_sq_eq_chebyshev hN_odd hN hℓ,
    bejaiaNumber_def, bejaiaNumber_def, oddCycleResistanceConst_def]
  have hN_ge : (5 : ℝ) ≤ N := by exact_mod_cast hN
  have hdisc_pos : 0 < (N : ℝ) * ((N : ℝ) - 4) := by nlinarith
  set Δ : ℝ := Real.sqrt ((N : ℝ) * ((N : ℝ) - 4))
  have hΔ : Δ ≠ 0 := Real.sqrt_ne_zero'.mpr hdisc_pos
  have hΔ_sq : Δ ^ 2 = (N : ℝ) * ((N : ℝ) - 4) := Real.sq_sqrt hdisc_pos.le
  set α : ℝ := ((N : ℝ) - 2 + Δ) / 2
  set β : ℝ := ((N : ℝ) - 2 - Δ) / 2
  have hαβ : α * β = 1 := by
    dsimp only [α, β]
    linear_combination -hΔ_sq / 4
  have hα_pos : 0 < α := by
    dsimp only [α]
    have hΔ0 : 0 < Δ := Real.sqrt_pos.mpr hdisc_pos
    linarith
  have hα_ne : α ≠ 0 := hα_pos.ne'
  have hβ_eq : β = α⁻¹ := eq_inv_of_mul_eq_one_right hαβ
  have hβ_pos : 0 < β := by rw [hβ_eq]; positivity
  set q : ℝ := -α
  have hq_ne : q ≠ 0 := neg_ne_zero.mpr hα_ne
  have hq_avg : (q + q⁻¹) / 2 = -(N : ℝ) / 2 + 1 := by
    dsimp only [q, α]
    rw [inv_neg, ← hβ_eq]
    dsimp only [β]
    ring
  have hq_diff : q - q⁻¹ = -Δ := by
    dsimp only [q, α]
    rw [inv_neg, ← hβ_eq]
    dsimp only [β]
    ring
  have hT_eval : (T ℝ N).eval (-(N : ℝ) / 2 + 1) = -(α ^ N + β ^ N) / 2 := by
    rw [← hq_avg, T_eval_half_add_inv hq_ne (N : ℤ), zpow_natCast, zpow_neg, zpow_natCast]
    dsimp only [q]
    rw [neg_pow, mul_inv, ← inv_pow, inv_neg, inv_one, hN_odd.neg_one_pow, ← inv_pow, ← hβ_eq]
    ring
  have hU_eval : ∀ m : ℕ, (U ℝ ((m : ℤ) - 1)).eval (-(N : ℝ) / 2 + 1) =
      (-1 : ℝ) ^ (m + 1) * ((α ^ m - β ^ m) / Δ) := by
    intro m
    have h := sub_inv_mul_U_eval_half_add_inv hq_ne ((m : ℤ) - 1)
    rw [hq_avg, hq_diff, show ((m : ℤ) - 1) + 1 = (m : ℤ) by ring,
      zpow_natCast, zpow_neg, zpow_natCast] at h
    dsimp only [q] at h
    rw [neg_pow, mul_inv, ← inv_pow, inv_neg, inv_one, ← inv_pow, ← hβ_eq] at h
    have hmul : (-Δ) * (U ℝ ((m : ℤ) - 1)).eval (-(N : ℝ) / 2 + 1) =
        (-1 : ℝ) ^ m * (α ^ m - β ^ m) := by linear_combination h
    have hdiv := congrArg (· / (-Δ)) hmul
    rw [mul_div_cancel_left₀ _ (neg_ne_zero.mpr hΔ)] at hdiv
    rw [hdiv, pow_succ]
    field_simp [hΔ]
  have hsub_cast : (N : ℤ) - 2 * (ℓ : ℤ) - 1 = (((N - 2 * ℓ : ℕ) : ℤ) - 1) := by
    rw [Nat.cast_sub hℓ]
    push_cast
    ring
  have hsub_odd : Odd (N - 2 * ℓ) := by
    obtain ⟨k, rfl⟩ := hN_odd
    exact ⟨k - ℓ, by omega⟩
  have h2ℓ_even : Even (2 * ℓ) := ⟨ℓ, by ring⟩
  have hU1 : (U ℝ ((N : ℤ) - 2 * ℓ - 1)).eval (-(N : ℝ) / 2 + 1) =
      (α ^ (N - 2 * ℓ) - β ^ (N - 2 * ℓ)) / Δ := by
    rw [hsub_cast, hU_eval (N - 2 * ℓ),
      show N - 2 * ℓ + 1 = (N - 2 * ℓ) + 1 by rfl]
    have he : Even (N - 2 * ℓ + 1) := hsub_odd.add_one
    rw [he.neg_one_pow, one_mul]
  have hU2 : (U ℝ ((2 * ℓ : ℤ) - 1)).eval (-(N : ℝ) / 2 + 1) =
      -((α ^ (2 * ℓ) - β ^ (2 * ℓ)) / Δ) := by
    have h2ℓ_cast : (2 * (ℓ : ℤ) - 1) = (((2 * ℓ : ℕ) : ℤ) - 1) := by push_cast; rfl
    rw [h2ℓ_cast, hU_eval (2 * ℓ)]
    have ho : Odd (2 * ℓ + 1) := h2ℓ_even.add_one
    rw [ho.neg_one_pow, neg_one_mul]
  have hU3 : (U ℝ ((N : ℤ) - 1)).eval (-(N : ℝ) / 2 + 1) =
      (α ^ N - β ^ N) / Δ := by
    rw [hU_eval N]
    have he : Even (N + 1) := hN_odd.add_one
    rw [he.neg_one_pow, one_mul]
  rw [hU1, hU2, hU3, hT_eval]
  set A : ℝ := α ^ N
  set B : ℝ := β ^ N
  set u : ℝ := α ^ ℓ
  set v : ℝ := β ^ ℓ
  have hAB : A * B = 1 := by
    dsimp only [A, B]
    rw [← mul_pow, hαβ, one_pow]
  have huv : u * v = 1 := by
    dsimp only [u, v]
    rw [← mul_pow, hαβ, one_pow]
  have hsub_split : N - 2 * ℓ + 2 * ℓ = N := Nat.sub_add_cancel hℓ
  have hα_sub : α ^ (N - 2 * ℓ) = A * v ^ 2 := by
    dsimp only [A, v]
    rw [← pow_mul, mul_comm ℓ 2, hβ_eq, inv_pow]
    have hpow : α ^ N = α ^ (N - 2 * ℓ) * α ^ (2 * ℓ) := by
      conv_lhs => rw [← hsub_split]
      rw [pow_add]
    have h2ℓ_ne : α ^ (2 * ℓ) ≠ 0 := pow_ne_zero _ hα_ne
    rw [hpow]
    field_simp [h2ℓ_ne]
  have hβ_sub : β ^ (N - 2 * ℓ) = B * u ^ 2 := by
    have hprod1 : α ^ (N - 2 * ℓ) * β ^ (N - 2 * ℓ) = 1 := by
      rw [← mul_pow, hαβ, one_pow]
    have hprod2 : (A * v ^ 2) * (B * u ^ 2) = 1 := by
      calc (A * v ^ 2) * (B * u ^ 2) = (A * B) * (u * v) ^ 2 := by ring
        _ = 1 := by rw [hAB, huv]; norm_num
    rw [hα_sub] at hprod1
    have hAv2_ne : A * v ^ 2 ≠ 0 := by
      rw [← hα_sub]
      exact pow_ne_zero _ hα_ne
    exact mul_left_cancel₀ hAv2_ne (hprod1.trans hprod2.symm)
  have hu2 : α ^ (2 * ℓ) = u ^ 2 := by
    dsimp only [u]; rw [← pow_mul, mul_comm]
  have hv2 : β ^ (2 * ℓ) = v ^ 2 := by
    dsimp only [v]; rw [← pow_mul, mul_comm]
  rw [hα_sub, hβ_sub, hu2, hv2]
  have hA_pos : 0 < A := pow_pos hα_pos N
  have hB_pos : 0 < B := pow_pos hβ_pos N
  have halg := bejaia_chebyshev_algebra hAB huv hΔ (by linarith) (by linarith)
  calc
    ((A * v ^ 2 - B * u ^ 2) / Δ + -((u ^ 2 - v ^ 2) / Δ) - (A - B) / Δ) /
        (2 * (-(A + B) / 2) - 2)
      = ((A * v ^ 2 - B * u ^ 2) / Δ + -(u ^ 2 - v ^ 2) / Δ - (A - B) / Δ) /
          (2 * (-(A + B) / 2) - 2) := by ring
    _ = (1 / 2 : ℝ) * ((u ^ 2 - v ^ 2) / Δ) -
          (Δ / 2) * ((u - v) / Δ) ^ 2 * ((1 - B) * (1 + B)⁻¹) := halg
    _ = 1 / Δ * (u ^ 2 - v ^ 2) / 2 -
          Δ / 2 * (1 / Δ * (u - v)) ^ 2 * ((1 - B) * (1 + B)⁻¹) := by ring

/-! ### Examples 5.8 and 5.9 -/

/-- Fibonacci identity obtained from Bejaia numbers at `N = 9` for `ℓ ≤ 4`:
`2 * (F_{8ℓ} + F_{36} - F_{36 - 8ℓ}) = (3 * 𝓑_{2ℓ}(9) - 9 * √5 * 𝓑_ℓ(9)^2 * D_9) * (L_{36} + 2)`. -/
theorem bejaia_nine_fibonacci_identity {ℓ : ℕ} (hℓ : ℓ ≤ 4) :
    2 * ((Nat.fib (8 * ℓ) : ℝ) + (Nat.fib 36 : ℝ) - (Nat.fib (36 - 8 * ℓ) : ℝ)) =
      (3 * bejaiaNumber 9 (2 * ℓ) -
          9 * Real.sqrt 5 * bejaiaNumber 9 ℓ ^ 2 * oddCycleResistanceConst 9) *
        ((Nat.lucas 36 : ℝ) + 2) := by
  have h1 := sum_sin_sq_div_sub_four_mul_sin_sq_eq_bejaia (N := 9) (ℓ := ℓ)
    ⟨4, rfl⟩ (by omega) (by omega)
  rw [sum_sin_sq_div_sub_four_mul_sin_sq_eq_chebyshev (N := 9) (ℓ := ℓ)
    ⟨4, rfl⟩ (by omega) (by omega)] at h1
  have harg : -((9 : ℕ) : ℝ) / 2 + 1 = -(7 / 2 : ℝ) := by norm_num
  rw [harg] at h1
  have hT9 : (T ℝ ((9 : ℕ) : ℤ)).eval (-(7 / 2 : ℝ)) = -((Nat.lucas 36 : ℝ) / 2) := by
    rw [T_eval_neg, T_eval_seven_halves, coe_int_negOnePow_natCast]
    have ho : Odd (9 : ℕ) := ⟨4, rfl⟩
    rw [ho.neg_one_pow]
    norm_num
  have hU_even : ∀ k : ℕ, (U ℝ ((2 * k : ℤ) - 1)).eval (-(7 / 2 : ℝ)) =
      -((Nat.fib (8 * k) : ℝ) / 3) := by
    intro k
    cases k with
    | zero => simp
    | succ d =>
      have hidx : (2 * ((d + 1 : ℕ) : ℤ) - 1) = ((2 * d + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [hidx, U_eval_neg, U_eval_seven_halves, coe_int_negOnePow_natCast]
      have ho : Odd (2 * d + 1) := ⟨d, rfl⟩
      rw [ho.neg_one_pow, show 4 * (2 * d + 1) + 4 = 8 * (d + 1) by ring]
      ring
  have hU_odd : ∀ k : ℕ, (U ℝ ((2 * k + 1 : ℤ) - 1)).eval (-(7 / 2 : ℝ)) =
      (Nat.fib (8 * k + 4) : ℝ) / 3 := by
    intro k
    have hidx : (2 * (k : ℤ) + 1 - 1) = ((2 * k : ℕ) : ℤ) := by push_cast; ring
    rw [hidx, U_eval_neg, U_eval_seven_halves, coe_int_negOnePow_natCast]
    have he : Even (2 * k) := ⟨k, by ring⟩
    rw [he.neg_one_pow, show 4 * (2 * k) + 4 = 8 * k + 4 by ring, one_mul]
  have hU_sub : (U ℝ ((9 : ℕ) - 2 * (ℓ : ℤ) - 1)).eval (-(7 / 2 : ℝ)) =
      (Nat.fib (36 - 8 * ℓ) : ℝ) / 3 := by
    have hcast : ((9 : ℕ) : ℤ) - 2 * (ℓ : ℤ) - 1 = (2 * ((4 - ℓ : ℕ) : ℤ) + 1 - 1) := by
      rw [Nat.cast_sub hℓ]
      push_cast
      ring
    rw [hcast, hU_odd (4 - ℓ), show 8 * (4 - ℓ) + 4 = 36 - 8 * ℓ by omega]
  have hU_2ℓ : (U ℝ (2 * (ℓ : ℤ) - 1)).eval (-(7 / 2 : ℝ)) = -((Nat.fib (8 * ℓ) : ℝ) / 3) :=
    hU_even ℓ
  have hU_9 : (U ℝ ((9 : ℕ) - 1)).eval (-(7 / 2 : ℝ)) = (Nat.fib 36 : ℝ) / 3 := by
    have h9 : ((9 : ℕ) : ℤ) - 1 = 2 * (4 : ℤ) + 1 - 1 := by norm_num
    rw [h9]
    exact hU_odd 4
  rw [hU_sub, hU_2ℓ, hU_9, hT9] at h1
  have hsqrt : Real.sqrt (((9 : ℕ) : ℝ) * (((9 : ℕ) : ℝ) - 4)) = 3 * Real.sqrt 5 := by
    rw [show ((9 : ℕ) : ℝ) * (((9 : ℕ) : ℝ) - 4) = 3 ^ 2 * 5 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [hsqrt] at h1
  have hL_pos : (0 : ℝ) < Nat.lucas 36 := Nat.cast_pos.mpr (Nat.lucas_pos 36)
  have hden1 : 2 * -((Nat.lucas 36 : ℝ) / 2) - 2 ≠ 0 := by linarith
  have hden2 : (Nat.lucas 36 : ℝ) + 2 ≠ 0 := by linarith
  have h1' := (div_eq_iff hden1).mp h1
  linear_combination -6 * h1'

/-- Fibonacci–Lucas identity obtained from Bejaia numbers at `N = L_{2k} + 2` (`1 ≤ k`, `L_{2k}`
odd, `2 * ℓ ≤ N`):
`(F_{2Nk} + F_{4ℓk} - F_{2(N - 2ℓ)k}) / ((L_{2Nk} + 2) F_{2k}) =
  (1 / 2) * (𝓑_{2ℓ}(N) - √(N(N - 4)) 𝓑_ℓ(N)^2 D_N)`. -/
theorem bejaia_lucas_two_mul_fibonacci_identity {k ℓ : ℕ} (hk : 1 ≤ k)
    (hL_odd : Odd (Nat.lucas (2 * k))) (hℓ : 2 * ℓ ≤ Nat.lucas (2 * k) + 2) :
    let N := Nat.lucas (2 * k) + 2
    ((Nat.fib (2 * N * k) : ℝ) + (Nat.fib (4 * ℓ * k) : ℝ) -
          (Nat.fib (2 * (N - 2 * ℓ) * k) : ℝ)) /
        (((Nat.lucas (2 * N * k) : ℝ) + 2) * (Nat.fib (2 * k) : ℝ)) =
      (1 / 2 : ℝ) * (bejaiaNumber N (2 * ℓ) -
        Real.sqrt ((N : ℝ) * ((N : ℝ) - 4)) *
          bejaiaNumber N ℓ ^ 2 * oddCycleResistanceConst N) := by
  intro N
  have hL_ge : 3 ≤ Nat.lucas (2 * k) := by
    have hmono := Nat.lucas_strictMonoOn.monotoneOn
      (show (1 : ℕ) ≤ 2 by omega) (show (1 : ℕ) ≤ 2 * k by omega) (by omega)
    rwa [Nat.lucas_two] at hmono
  have hN_ge : 5 ≤ N := by dsimp [N]; omega
  have hN_odd : Odd N := by
    obtain ⟨t, ht⟩ := hL_odd
    exact ⟨t + 1, by dsimp [N]; omega⟩
  have h1 := sum_sin_sq_div_sub_four_mul_sin_sq_eq_bejaia hN_odd hN_ge hℓ
  rw [sum_sin_sq_div_sub_four_mul_sin_sq_eq_chebyshev hN_odd hN_ge hℓ] at h1
  have harg : -(N : ℝ) / 2 + 1 = -((Nat.lucas (2 * k) : ℝ) / 2) := by
    dsimp [N]
    push_cast
    ring
  rw [harg] at h1
  have hT_N : (T ℝ N).eval (-((Nat.lucas (2 * k) : ℝ) / 2)) =
      -((Nat.lucas (2 * N * k) : ℝ) / 2) := by
    rw [T_eval_neg, T_eval_half_lucas_two_mul, coe_int_negOnePow_natCast,
      hN_odd.neg_one_pow, show 2 * N * k = 2 * k * N by ring]
    ring
  have hU_odd : ∀ m : ℕ, Odd m →
      (U ℝ ((m : ℤ) - 1)).eval (-((Nat.lucas (2 * k) : ℝ) / 2)) =
        (Nat.fib (2 * m * k) : ℝ) / (Nat.fib (2 * k) : ℝ) := by
    intro m hm_odd
    cases m with
    | zero => obtain ⟨t, ht⟩ := hm_odd; omega
    | succ d =>
      have hd_cast : (d : ℤ) = ((d + 1 : ℕ) : ℤ) - 1 := by push_cast; ring
      rw [Nat.cast_succ, add_sub_cancel_right, U_eval_neg, hd_cast,
        U_eval_half_lucas_two_mul hk (d + 1), ← hd_cast, coe_int_negOnePow_natCast]
      have hd_even : Even d := by obtain ⟨t, ht⟩ := hm_odd; exact ⟨t, by omega⟩
      rw [hd_even.neg_one_pow, show 2 * (d + 1) * k = 2 * k * (d + 1) by ring, one_mul]
  have hU_even : ∀ m : ℕ, Even m →
      (U ℝ ((m : ℤ) - 1)).eval (-((Nat.lucas (2 * k) : ℝ) / 2)) =
        -((Nat.fib (2 * m * k) : ℝ) / (Nat.fib (2 * k) : ℝ)) := by
    intro m hm_even
    cases m with
    | zero => simp
    | succ d =>
      have hd_cast : (d : ℤ) = ((d + 1 : ℕ) : ℤ) - 1 := by push_cast; ring
      rw [Nat.cast_succ, add_sub_cancel_right, U_eval_neg, hd_cast,
        U_eval_half_lucas_two_mul hk (d + 1), ← hd_cast, coe_int_negOnePow_natCast]
      have hd_odd : Odd d := by obtain ⟨t, ht⟩ := hm_even; exact ⟨t - 1, by omega⟩
      rw [hd_odd.neg_one_pow, show 2 * (d + 1) * k = 2 * k * (d + 1) by ring]
      ring
  have hsub_cast : (N : ℤ) - 2 * (ℓ : ℤ) - 1 = (((N - 2 * ℓ : ℕ) : ℤ) - 1) := by
    dsimp only [N]
    rw [Nat.cast_sub hℓ]
    push_cast
    ring
  have hsub_odd : Odd (N - 2 * ℓ) := by
    obtain ⟨t, ht⟩ := hN_odd
    exact ⟨t - ℓ, by omega⟩
  have hU1 : (U ℝ ((N : ℤ) - 2 * ℓ - 1)).eval (-((Nat.lucas (2 * k) : ℝ) / 2)) =
      (Nat.fib (2 * (N - 2 * ℓ) * k) : ℝ) / (Nat.fib (2 * k) : ℝ) := by
    rw [hsub_cast, hU_odd (N - 2 * ℓ) hsub_odd]
  have hU2 : (U ℝ (2 * (ℓ : ℤ) - 1)).eval (-((Nat.lucas (2 * k) : ℝ) / 2)) =
      -((Nat.fib (4 * ℓ * k) : ℝ) / (Nat.fib (2 * k) : ℝ)) := by
    have h2ℓ_cast : 2 * (ℓ : ℤ) - 1 = (((2 * ℓ : ℕ) : ℤ) - 1) := by push_cast; rfl
    rw [h2ℓ_cast, hU_even (2 * ℓ) ⟨ℓ, by ring⟩, show 2 * (2 * ℓ) * k = 4 * ℓ * k by ring]
  have hU3 : (U ℝ ((N : ℤ) - 1)).eval (-((Nat.lucas (2 * k) : ℝ) / 2)) =
      (Nat.fib (2 * N * k) : ℝ) / (Nat.fib (2 * k) : ℝ) :=
    hU_odd N hN_odd
  rw [hU1, hU2, hU3, hT_N] at h1
  have hfib_ne : (Nat.fib (2 * k) : ℝ) ≠ 0 := by
    have hp : 0 < Nat.fib (2 * k) := Nat.fib_pos.mpr (by omega)
    positivity
  have hL_pos : (0 : ℝ) < Nat.lucas (2 * N * k) := Nat.cast_pos.mpr (Nat.lucas_pos _)
  have hden1 : -2 - (Nat.lucas (2 * N * k) : ℝ) ≠ 0 := by linarith
  have hden2 : ((Nat.lucas (2 * N * k) : ℝ) + 2) * (Nat.fib (2 * k) : ℝ) ≠ 0 := by positivity
  have hsimp_den : 2 * -((Nat.lucas (2 * N * k) : ℝ) / 2) - 2 =
      -2 - (Nat.lucas (2 * N * k) : ℝ) := by ring
  have hlhs_eq :
      ((Nat.fib (2 * (N - 2 * ℓ) * k) : ℝ) / (Nat.fib (2 * k) : ℝ) +
          -((Nat.fib (4 * ℓ * k) : ℝ) / (Nat.fib (2 * k) : ℝ)) -
          (Nat.fib (2 * N * k) : ℝ) / (Nat.fib (2 * k) : ℝ)) /
        (2 * -((Nat.lucas (2 * N * k) : ℝ) / 2) - 2) =
      ((Nat.fib (2 * N * k) : ℝ) + (Nat.fib (4 * ℓ * k) : ℝ) -
          (Nat.fib (2 * (N - 2 * ℓ) * k) : ℝ)) /
        (((Nat.lucas (2 * N * k) : ℝ) + 2) * (Nat.fib (2 * k) : ℝ)) := by
    rw [hsimp_den]
    field_simp [hfib_ne, hden1, hden2]
    ring
  rw [hlhs_eq] at h1
  linarith

end Papers.arxiv_2403_12516
