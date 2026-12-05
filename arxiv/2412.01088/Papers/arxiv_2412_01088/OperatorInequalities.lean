module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. A. Rather, Ishfaq Dar, Suhail Gulzar,
   "On the zeros of certain composite polynomials and an operator preserving inequalities",
   arXiv:2412.01088v1, https://arxiv.org/abs/2412.01088v1, DOI:
   https://doi.org/10.1007/s11139-020-00261-2. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Polynomial.BernsteinLax
public import PaperLib.Analysis.Polynomial.Norm
public import Papers.arxiv_2412_01088.Defs

import PaperLib.Analysis.Polynomial.CircleModulus
import Papers.arxiv_2412_01088.CompositeZeros

/-!
# Operator Inequalities for Non-Vanishing and Self-Inversive Polynomials

This module formalizes Lemmas 2.2–2.3, Theorems 3–4, and Remarks 2–3 of Rather, Dar, and Gulzar
(`arXiv:2412.01088`), establishing exterior Lax–Ankeny–Rivlin and O'Hara–Rodriguez type
inequalities for `ratherOperator`, along with sharpness on `C a * X ^ n + C b` and `X ^ n + 1` and
a joint non-vacuity witness.

## Main declarations

* `Papers.«arxiv-2412.01088».ratherOperator_norm_eval_le_conjReverse`: Lemma 2.2 (`\label{lm3}`),
  `|N[P](z)| ≤ |N[P^{*,n}](z)|` for `1 ≤ ‖z‖` when `P` has no zeros in `‖w‖ < 1`.
* `Papers.«arxiv-2412.01088».ratherOperator_norm_eval_add_conjReverse_le`: Lemma 2.3
  (`\label{lm4}`), `|N[P](z)| + |N[P^{*,n}](z)| ≤ (|N[X^n](z)| + |λ₀|) ‖P‖_𝕋` for `1 ≤ ‖z‖`.
* `Papers.«arxiv-2412.01088».ratherOperator_norm_eval_le_half_add_of_ne_zero_ball`: Theorem 3
  (`\label{th3}`), together with sharpness on `C a * X ^ n + C b`
  (`ratherOperator_binomial_sharp`, `ratherOperator_binomial_eq_of_lam_zero`).
* `Papers.«arxiv-2412.01088».norm_eval_iterate_derivative_le_half_of_ne_zero_ball`,
  `Papers.«arxiv-2412.01088».norm_eval_le_ankeny_rivlin_of_ratherOperator`: Remark 2
  (`\label{rm2}`), higher-order Lax and Ankeny–Rivlin bounds.
* `Papers.«arxiv-2412.01088».ratherOperator_norm_eval_le_of_mem_conjReciprocal`,
  `Papers.«arxiv-2412.01088».ratherOperator_norm_eval_le_of_conjReverse_eq_C_mul`: Theorem 4
  (`\label{th4}`) for `TauCeti.conjReciprocalPolynomials n` and general unimodular self-inversive
  polynomials, together with sharpness on `X ^ n + 1` (`ratherOperator_X_pow_add_one_sharp`,
  `ratherOperator_X_pow_add_one_eq_real`).
* `Papers.«arxiv-2412.01088».norm_eval_iterate_derivative_le_half_of_mem_conjReciprocal`:
  Remark 3 (`\label{rm3}`), higher-order O'Hara–Rodriguez bound.
* `Papers.«arxiv-2412.01088».operator_inequalities_nonvacuity_witness`: concrete `n = 2, m = 2`
  joint non-vacuity and sharpness witness with all coefficients `λᵢ ≠ 0`.

## Source correspondence

* `main.tex`: Lemma 2.2 (`\label{lm3}`), Lemma 2.3
  (`\label{lm4}`), Theorem 3 (`\label{th3}`), Remark 2 (`\label{rm2}`), Theorem 4
  (`\label{th4}`), Remark 3 (`\label{rm3}`).
-/

public section

namespace Papers.arxiv_2412_01088

open Polynomial
open scoped Polynomial

private lemma exists_unit_phase_local {w u : ℂ} (hu : ‖u‖ = 1) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧ w = (‖w‖ : ℂ) * ω * u := by
  by_cases hw : w = 0
  · exact ⟨1, norm_one, by simp [hw]⟩
  · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    refine ⟨w / ((‖w‖ : ℂ) * u), ?_, ?_⟩
    · rw [norm_div, norm_mul, Complex.norm_of_nonneg hw_pos.le, hu, mul_one, div_self hw_pos.ne']
    · have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (hu.symm ▸ one_ne_zero)
      field_simp [Complex.ofReal_ne_zero.mpr hw_pos.ne', hu0]

private lemma ratherOperator_X_pow_self_uncond (n m : ℕ) (lam : ℕ → ℂ) :
    ratherOperator n m lam (X ^ n) =
      C ((mardenMultiplierPoly n m lam).eval ((n : ℂ) / 2)) * X ^ n := by
  rw [ratherOperator_apply, eval_mardenMultiplierPoly, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hin : i ≤ n
  · have hfac : (Nat.factorial i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    have hcomb : (Nat.descFactorial n i : ℂ) / (Nat.factorial i : ℂ) = (Nat.choose n i : ℂ) := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_div_cancel_left₀ _ hfac]
    rw [iterate_derivative_X_pow, mul_pow, ← C_pow]
    have hC : C (lam i / (Nat.factorial i : ℂ)) * C (((n : ℂ) / 2) ^ i) *
        C (Nat.descFactorial n i : ℂ) =
        C ((Nat.choose n i : ℂ) * lam i * ((n : ℂ) / 2) ^ i) := by
      rw [← C_mul, ← C_mul, ← hcomb]
      congr 1
      ring
    calc
      C (lam i / (Nat.factorial i : ℂ)) * (C (((n : ℂ) / 2) ^ i) * X ^ i) *
          (C (Nat.descFactorial n i : ℂ) * X ^ (n - i))
          = (C (lam i / (Nat.factorial i : ℂ)) * C (((n : ℂ) / 2) ^ i) *
              C (Nat.descFactorial n i : ℂ)) * (X ^ i * X ^ (n - i)) := by ring
      _ = C ((Nat.choose n i : ℂ) * lam i * ((n : ℂ) / 2) ^ i) * X ^ n := by
            rw [hC, ← pow_add, Nat.add_sub_cancel' hin]
  · have hni : n < i := Nat.lt_of_not_ge hin
    have hdesc : Nat.descFactorial n i = 0 := Nat.descFactorial_of_lt hni
    have hch : Nat.choose n i = 0 := Nat.choose_eq_zero_of_lt hni
    rw [iterate_derivative_X_pow, hdesc, hch]
    simp

private lemma eval_ratherOperator_X_pow_self_ne_zero_uncond {n m : ℕ} (hn : 1 ≤ n)
    {lam : ℕ → ℂ}
    (hφ : ∀ z : ℂ, (mardenMultiplierPoly n m lam).eval z = 0 → ‖z‖ ≤ ‖z - (n : ℂ) / 2‖)
    {z : ℂ} (hz : z ≠ 0) :
    (ratherOperator n m lam (X ^ n)).eval z ≠ 0 := by
  rw [ratherOperator_X_pow_self_uncond, eval_mul, eval_C, eval_pow, eval_X]
  have hhalf_ne : (n : ℂ) / 2 ≠ 0 :=
    div_ne_zero (Nat.cast_ne_zero.mpr (by omega)) two_ne_zero
  have hφ_ne := eval_mardenMultiplierPoly_ne_zero_of_norm_le hhalf_ne (s := 1) (by simpa using hφ)
  exact mul_ne_zero hφ_ne (pow_ne_zero n hz)

/-- **Lemma 2.2** (`arXiv:2412.01088`, `\label{lm3}`): if `P` has degree at most `n` and no
zeros in the open unit disk `{w | ‖w‖ < 1}`, and `mardenMultiplierPoly n m lam` has all zeros in
`‖z‖ ≤ ‖z - n/2‖`, then `‖(ratherOperator n m lam P).eval z‖ ≤
‖(ratherOperator n m lam (P.conjReverse n)).eval z‖` for all `1 ≤ ‖z‖`. -/
theorem ratherOperator_norm_eval_le_conjReverse {n m : ℕ} {lam : ℕ → ℂ}
    (hφ : ∀ z : ℂ, (mardenMultiplierPoly n m lam).eval z = 0 → ‖z‖ ≤ ‖z - (n : ℂ) / 2‖)
    {P : ℂ[X]} (hP_deg : P.degree ≤ (n : WithBot ℕ))
    (hzero : ∀ w : ℂ, ‖w‖ < 1 → P.eval w ≠ 0) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖(ratherOperator n m lam P).eval z‖ ≤
      ‖(ratherOperator n m lam (P.conjReverse n)).eval z‖ := by
  have hP_coeff : ∀ j > n, P.coeff j = 0 :=
    (degree_le_iff_forall_coeff_gt_eq_zero P n).mp hP_deg
  have hP0_ne : P.eval 0 ≠ 0 := hzero 0 (by simp)
  have hf_deg : (P.conjReverse n).degree = (n : WithBot ℕ) := by
    refine le_antisymm (degree_conjReverse_le n P) (le_degree_of_ne_zero ?_)
    rw [coeff_conjReverse, ite_eq_left le_rfl, Nat.sub_self, coeff_zero_eq_eval_zero]
    exact star_ne_zero.mpr hP0_ne
  have hf_roots : ∀ w : ℂ, (P.conjReverse n).eval w = 0 → ‖w‖ ≤ 1 := fun w hw ↦ by
    simpa using norm_le_inv_of_isRoot_conjReverse hP_coeff one_pos hzero hw
  have hle : ∀ w : ℂ, ‖w‖ = 1 → ‖P.eval w‖ ≤ ‖(P.conjReverse n).eval w‖ := fun w hw ↦
    (norm_eval_conjReverse_of_norm_eq_one hP_coeff hw).ge
  exact ratherOperator_norm_eval_le_of_norm_eval_le_sphere hφ hf_deg hf_roots hP_deg hle hz

/-- **Lemma 2.3** (`arXiv:2412.01088`, `\label{lm4}`): if `P` has degree at most `n` and
`mardenMultiplierPoly n m lam` has all zeros in `‖z‖ ≤ ‖z - n/2‖`, then for `1 ≤ ‖z‖`,
`‖(ratherOperator n m lam P).eval z‖ + ‖(ratherOperator n m lam (P.conjReverse n)).eval z‖ ≤
  (‖(ratherOperator n m lam (X ^ n)).eval z‖ + ‖lam 0‖) * P.circleSupNorm`. -/
theorem ratherOperator_norm_eval_add_conjReverse_le {n m : ℕ} {lam : ℕ → ℂ}
    (hφ : ∀ z : ℂ, (mardenMultiplierPoly n m lam).eval z = 0 → ‖z‖ ≤ ‖z - (n : ℂ) / 2‖)
    {P : ℂ[X]} (hP_deg : P.degree ≤ (n : WithBot ℕ)) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖(ratherOperator n m lam P).eval z‖ +
        ‖(ratherOperator n m lam (P.conjReverse n)).eval z‖ ≤
      (‖(ratherOperator n m lam (X ^ n)).eval z‖ + ‖lam 0‖) * P.circleSupNorm := by
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [eq_C_of_degree_le_zero hP_deg, conjReverse_C, monomial_zero_left, pow_zero,
      show (1 : ℂ[X]) = C 1 from C_1.symm]
    simp only [ratherOperator_C, eval_C, circleSupNorm_C, norm_mul, Complex.norm_conj, mul_one]
    linarith
  · have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
    by_cases hP0 : P = 0
    · simp [hP0]
    set M : ℝ := P.circleSupNorm
    have hM_pos : 0 < M := circleSupNorm_pos_iff.mpr hP0
    have hP_coeff : ∀ j > n, P.coeff j = 0 :=
      (degree_le_iff_forall_coeff_gt_eq_zero P n).mp hP_deg
    set Q : ℂ[X] := P.conjReverse n
    have hQ_norm : Q.circleSupNorm = M := circleSupNorm_conjReverse hP_coeff
    set u₀ : ℂ := (ratherOperator n m lam (X ^ n)).eval z
    set A : ℝ := ‖(ratherOperator n m lam Q).eval z‖
    have hA_le : A ≤ ‖u₀‖ * M := by
      rw [← hQ_norm]
      exact ratherOperator_norm_eval_le hφ (degree_conjReverse_le n P) hz
    have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hu₀_ne : u₀ ≠ 0 := eval_ratherOperator_X_pow_self_ne_zero_uncond hn hφ hz0
    have hu₀_pos : 0 < ‖u₀‖ := norm_pos_iff.mpr hu₀_ne
    let η : ℂ := u₀ / (‖u₀‖ : ℂ)
    have hη_norm : ‖η‖ = 1 := by simp [η, div_self hu₀_pos.ne']
    have hu₀_eq : u₀ = (‖u₀‖ : ℂ) * η := by
      dsimp only [η]
      rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hu₀_pos.ne')]
    obtain ⟨ω, hω_norm, hω_eq⟩ := exists_unit_phase_local (w := (ratherOperator n m lam Q).eval z)
      (u := η) hη_norm
    rw [← show A = ‖(ratherOperator n m lam Q).eval z‖ from rfl] at hω_eq
    have hb_pos : 0 < (‖u₀‖ + ‖lam 0‖) * M := mul_pos (by positivity) hM_pos
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set ρ : ℝ := 1 + ε / ((‖u₀‖ + ‖lam 0‖) * M)
    have hρ_gt : 1 < ρ := by
      dsimp only [ρ]
      linarith [div_pos hε hb_pos]
    let c : ℂ := (ρ : ℂ) * starRingEnd ℂ ω * (M : ℂ)
    let G : ℂ[X] := P - C c
    have hG_deg : G.degree ≤ (n : WithBot ℕ) :=
      (degree_sub_le P (C c)).trans
        (max_le hP_deg (degree_C_le.trans (WithBot.coe_le_coe.mpr (Nat.zero_le n))))
    have hG_zero : ∀ w : ℂ, ‖w‖ < 1 → G.eval w ≠ 0 := fun w hw h0 ↦ by
      have hPw_eq : P.eval w = c := sub_eq_zero.mp (by simpa [G] using h0)
      have hPw_le : ‖P.eval w‖ ≤ M := norm_eval_le_circleSupNorm_of_norm_le_one hw.le
      have hc_norm : ‖c‖ = ρ * M := by
        simp [c, hω_norm, abs_of_pos (lt_trans zero_lt_one hρ_gt), abs_of_pos hM_pos, mul_assoc]
      linarith [hPw_eq ▸ hPw_le, lt_mul_of_one_lt_left hM_pos hρ_gt]
    have hext := ratherOperator_norm_eval_le_conjReverse hφ hG_deg hG_zero hz
    have hNG_lhs : ‖(ratherOperator n m lam P).eval z‖ - ρ * ‖lam 0‖ * M ≤
        ‖(ratherOperator n m lam G).eval z‖ := by
      have hmap : ratherOperator n m lam G =
          ratherOperator n m lam P - C (lam 0 * c) := by
        dsimp only [G]
        rw [map_sub, ratherOperator_C]
      rw [hmap, eval_sub, eval_C]
      have htri := norm_sub_norm_le ((ratherOperator n m lam P).eval z) (lam 0 * c)
      have hbc_norm : ‖lam 0 * c‖ = ρ * ‖lam 0‖ * M := by
        simp only [c, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ ρ),
          Complex.norm_conj, hω_norm, mul_one, Real.norm_of_nonneg hM_pos.le]
        ring
      linarith
    have hG_cr : G.conjReverse n = Q - C ((ρ : ℂ) * ω * (M : ℂ)) * X ^ n := by
      dsimp only [G, c]
      rw [conjReverse_sub, conjReverse_C, ← C_mul_X_pow_eq_monomial]
      congr 2
      simp [mul_assoc]
    have hNG_cr_eval : (ratherOperator n m lam (G.conjReverse n)).eval z =
        ((A - ρ * ‖u₀‖ * M : ℝ) : ℂ) * ω * η := by
      calc
        (ratherOperator n m lam (G.conjReverse n)).eval z
            = (ratherOperator n m lam Q).eval z - ((ρ : ℂ) * ω * (M : ℂ)) * u₀ := by
              rw [hG_cr, map_sub, ← smul_eq_C_mul, map_smul, eval_sub, eval_smul, smul_eq_mul]
        _ = (A : ℂ) * ω * η - ((ρ : ℂ) * ω * (M : ℂ)) * ((‖u₀‖ : ℂ) * η) := by
              rw [hω_eq]
              congr 2
        _ = ((A - ρ * ‖u₀‖ * M : ℝ) : ℂ) * ω * η := by
              push_cast
              ring
    have hNG_rhs : ‖(ratherOperator n m lam (G.conjReverse n)).eval z‖ = ρ * ‖u₀‖ * M - A := by
      rw [hNG_cr_eval, norm_mul, norm_mul, hω_norm, mul_one, hη_norm, mul_one, Complex.norm_real,
        Real.norm_eq_abs]
      have h1_le : 1 * (‖u₀‖ * M) ≤ ρ * (‖u₀‖ * M) :=
        mul_le_mul_of_nonneg_right hρ_gt.le (by positivity)
      rw [abs_of_nonpos (by linarith)]
      ring
    have hρ_expand : ρ * ((‖u₀‖ + ‖lam 0‖) * M) = (‖u₀‖ + ‖lam 0‖) * M + ε := by
      dsimp only [ρ]
      field_simp [hb_pos.ne']
    linarith

/-- **Theorem 3** (`arXiv:2412.01088`, `\label{th3}`): if `P` has degree at most `n` and no zeros
in `‖w‖ < 1`, and `mardenMultiplierPoly n m lam` has all zeros in `‖z‖ ≤ ‖z - n/2‖`, then
`‖(ratherOperator n m lam P).eval z‖ ≤
  ((‖(ratherOperator n m lam (X ^ n)).eval z‖ + ‖lam 0‖) / 2) * P.circleSupNorm`
for all `1 ≤ ‖z‖`. -/
theorem ratherOperator_norm_eval_le_half_add_of_ne_zero_ball {n m : ℕ} {lam : ℕ → ℂ}
    (hφ : ∀ z : ℂ, (mardenMultiplierPoly n m lam).eval z = 0 → ‖z‖ ≤ ‖z - (n : ℂ) / 2‖)
    {P : ℂ[X]} (hP_deg : P.degree ≤ (n : WithBot ℕ))
    (hzero : ∀ w : ℂ, ‖w‖ < 1 → P.eval w ≠ 0) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖(ratherOperator n m lam P).eval z‖ ≤
      ((‖(ratherOperator n m lam (X ^ n)).eval z‖ + ‖lam 0‖) / 2) * P.circleSupNorm := by
  linarith [ratherOperator_norm_eval_le_conjReverse hφ hP_deg hzero hz,
    ratherOperator_norm_eval_add_conjReverse_le hφ hP_deg hz]

private lemma degree_C_mul_X_pow_add_C_le (n : ℕ) (a b : ℂ) :
    (C a * X ^ n + C b).degree ≤ (n : WithBot ℕ) :=
  (degree_add_le _ _).trans
    (max_le (by rw [← smul_eq_C_mul]; exact (degree_smul_le _ _).trans (degree_X_pow_le n))
      (degree_C_le.trans (WithBot.coe_le_coe.mpr (Nat.zero_le n))))

private lemma eval_C_mul_X_pow_add_C_ne_zero_of_norm_lt_one {n : ℕ} (hn : 1 ≤ n) {a b : ℂ}
    (ha : a ≠ 0) (hab : ‖a‖ = ‖b‖) {w : ℂ} (hw : ‖w‖ < 1) :
    (C a * X ^ n + C b).eval w ≠ 0 := by
  intro h0
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X] at h0
  have heq : a * w ^ n = -b := eq_neg_of_add_eq_zero_left h0
  have hnorm := congrArg norm heq
  rw [norm_mul, norm_pow, norm_neg, ← hab] at hnorm
  have hw_pow : ‖w‖ ^ n = 1 :=
    mul_left_cancel₀ (norm_ne_zero_iff.mpr ha) (by simpa [mul_one] using hnorm)
  have hlt : ‖w‖ ^ n < 1 := pow_lt_one₀ (norm_nonneg w) hw (by omega)
  linarith

/-- Sharpness of Theorem 3 (`\label{th3}`): for `1 ≤ n` and `‖a‖ = ‖b‖ ≠ 0`, `P = C a * X ^ n + C b`
has degree at most `n`, has no zeros in `‖w‖ < 1`, satisfies `P.circleSupNorm = 2 * ‖a‖`, and
attains equality in Theorem 3 at a point `z` on every circle `‖z‖ = R` (`0 ≤ R`, in particular
`1 ≤ R`). -/
theorem ratherOperator_binomial_sharp {n m : ℕ} (hn : 1 ≤ n) (lam : ℕ → ℂ) {a b : ℂ}
    (ha : a ≠ 0) (hab : ‖a‖ = ‖b‖) {R : ℝ} (hR : 0 ≤ R) :
    let P : ℂ[X] := C a * X ^ n + C b
    P.degree ≤ (n : WithBot ℕ) ∧
      (∀ w : ℂ, ‖w‖ < 1 → P.eval w ≠ 0) ∧
      P.circleSupNorm = 2 * ‖a‖ ∧
      ∃ z : ℂ, ‖z‖ = R ∧
        ‖(ratherOperator n m lam P).eval z‖ =
          ((‖(ratherOperator n m lam (X ^ n)).eval z‖ + ‖lam 0‖) / 2) * P.circleSupNorm := by
  intro P
  have hcircle : P.circleSupNorm = 2 * ‖a‖ := by
    dsimp only [P]
    rw [← circleMaxModulus_one, circleMaxModulus_C_mul_X_pow_add_C hn zero_le_one, one_pow,
      mul_one, ← hab]
    ring
  refine ⟨degree_C_mul_X_pow_add_C_le n a b,
    fun w hw ↦ eval_C_mul_X_pow_add_C_ne_zero_of_norm_lt_one hn ha hab hw, hcircle, ?_⟩
  set φ₀ : ℂ := (mardenMultiplierPoly n m lam).eval ((n : ℂ) / 2)
  have hNP : ratherOperator n m lam P = C (a * φ₀) * X ^ n + C (b * lam 0) := by
    dsimp only [P]
    rw [map_add, ← smul_eq_C_mul, map_smul, ratherOperator_X_pow_self_uncond, smul_eq_C_mul,
      ← mul_assoc, ← C_mul, ratherOperator_C, mul_comm (lam 0) b]
  obtain ⟨z, hz, hz_max⟩ :=
    exists_norm_eq_norm_eval_eq_circleMaxModulus hR (ratherOperator n m lam P)
  refine ⟨z, hz, ?_⟩
  rw [hz_max, hNP, circleMaxModulus_C_mul_X_pow_add_C hn hR, norm_mul, norm_mul, ← hab,
    ratherOperator_X_pow_self_uncond, eval_mul, eval_C, eval_pow, eval_X, norm_mul, norm_pow, hz,
    hcircle]
  ring

/-- When `lam 0 = 0`, equality in Theorem 3 (`\label{th3}`) holds for `P = C a * X ^ n + C b`
(`1 ≤ n`, `‖a‖ = ‖b‖`) at every `z : ℂ`. -/
theorem ratherOperator_binomial_eq_of_lam_zero {n m : ℕ} (hn : 1 ≤ n) {lam : ℕ → ℂ}
    (hlam0 : lam 0 = 0) {a b : ℂ} (hab : ‖a‖ = ‖b‖) (z : ℂ) :
    let P : ℂ[X] := C a * X ^ n + C b
    ‖(ratherOperator n m lam P).eval z‖ =
      ((‖(ratherOperator n m lam (X ^ n)).eval z‖ + ‖lam 0‖) / 2) * P.circleSupNorm := by
  intro P
  have hcircle : P.circleSupNorm = 2 * ‖a‖ := by
    dsimp only [P]
    rw [← circleMaxModulus_one, circleMaxModulus_C_mul_X_pow_add_C hn zero_le_one, one_pow,
      mul_one, ← hab]
    ring
  have hNP : (ratherOperator n m lam P).eval z = a * (ratherOperator n m lam (X ^ n)).eval z := by
    dsimp only [P]
    rw [map_add, ← smul_eq_C_mul, map_smul, ratherOperator_C, hlam0, zero_mul, C_0, add_zero,
      eval_smul, smul_eq_mul]
  rw [hNP, norm_mul, hlam0, norm_zero, add_zero, hcircle]
  ring

/-- **Remark 2 (higher-order Erdős–Lax inequality)** (`arXiv:2412.01088`, `\label{rm2}`): for
`1 ≤ m`, `P.degree ≤ n`, and `P` nonvanishing on `‖w‖ < 1`,
`‖(derivative^[m] P).eval z‖ ≤ (1 / 2 : ℝ) * ‖(derivative^[m] (X ^ n)).eval z‖ * P.circleSupNorm`
for all `1 ≤ ‖z‖`. -/
theorem norm_eval_iterate_derivative_le_half_of_ne_zero_ball {n m : ℕ} (hm : 1 ≤ m) {P : ℂ[X]}
    (hP_deg : P.degree ≤ (n : WithBot ℕ)) (hzero : ∀ w : ℂ, ‖w‖ < 1 → P.eval w ≠ 0) {z : ℂ}
    (hz : 1 ≤ ‖z‖) :
    ‖(derivative^[m] P).eval z‖ ≤
      (1 / 2 : ℝ) * ‖(derivative^[m] (X ^ n : ℂ[X])).eval z‖ * P.circleSupNorm := by
  rcases lt_or_ge n m with hnm | hmn
  · have hPm : derivative^[m] P = 0 := by
      ext k
      rw [coeff_iterate_derivative_eq_descFactorial, coeff_zero]
      have hgt := (degree_le_iff_forall_coeff_gt_eq_zero P n).mp hP_deg (k + m) (by omega)
      rw [hgt, mul_zero]
    rw [hPm, eval_zero, norm_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) (circleSupNorm_nonneg P)
  · let lam : ℕ → ℂ := fun i ↦ if i = m then 1 else 0
    have hφ := eval_mardenMultiplierPoly_single_norm_le hm hmn
    have hthm := ratherOperator_norm_eval_le_half_add_of_ne_zero_ball hφ hP_deg hzero hz
    rw [eval_ratherOperator_single, eval_ratherOperator_single,
      ite_eq_right (by omega : (0 : ℕ) ≠ m), norm_zero, add_zero, norm_mul, norm_mul] at hthm
    have hn_ne : (n : ℂ) / 2 ≠ 0 :=
      div_ne_zero (Nat.cast_ne_zero.mpr (by omega)) two_ne_zero
    have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hfac_pos : 0 < ‖((n : ℂ) / 2 * z) ^ m / (Nat.factorial m : ℂ)‖ := by
      rw [norm_div, norm_pow, Complex.norm_natCast]
      exact div_pos (pow_pos (norm_pos_iff.mpr (mul_ne_zero hn_ne hz0)) m)
        (Nat.cast_pos.mpr (Nat.factorial_pos m))
    have hthm' : ‖((n : ℂ) / 2 * z) ^ m / (Nat.factorial m : ℂ)‖ * ‖(derivative^[m] P).eval z‖ ≤
        ‖((n : ℂ) / 2 * z) ^ m / (Nat.factorial m : ℂ)‖ *
          ((1 / 2 : ℝ) * ‖(derivative^[m] (X ^ n : ℂ[X])).eval z‖ * P.circleSupNorm) := by
      linarith [hthm]
    exact le_of_mul_le_mul_left hthm' hfac_pos

/-- **Remark 2 (Ankeny–Rivlin inequality)** (`arXiv:2412.01088`, `\label{rm2}`): specializing
Theorem 3 to `m = 0`, `lam _ = 1` yields
`‖P.eval z‖ ≤ ((‖z‖ ^ n + 1) / 2) * P.circleSupNorm` for `1 ≤ ‖z‖`. -/
theorem norm_eval_le_ankeny_rivlin_of_ratherOperator {n : ℕ} {P : ℂ[X]}
    (hP_deg : P.degree ≤ (n : WithBot ℕ)) (hzero : ∀ w : ℂ, ‖w‖ < 1 → P.eval w ≠ 0) {z : ℂ}
    (hz : 1 ≤ ‖z‖) :
    ‖P.eval z‖ ≤ ((‖z‖ ^ n + 1) / 2) * P.circleSupNorm := by
  let lam : ℕ → ℂ := fun _ ↦ 1
  have hφ : ∀ w : ℂ, (mardenMultiplierPoly n 0 lam).eval w = 0 →
      ‖w‖ ≤ ‖w - (n : ℂ) / 2‖ := by
    intro w hw
    rw [eval_mardenMultiplierPoly, Finset.sum_range_one] at hw
    simp [lam] at hw
  have hthm := ratherOperator_norm_eval_le_half_add_of_ne_zero_ball hφ hP_deg hzero hz
  have hNP : ∀ q : ℂ[X], ratherOperator n 0 lam q = q := fun q ↦ by
    rw [ratherOperator_apply, Finset.sum_range_one]
    simp [lam]
  simpa [hNP P, hNP (X ^ n), lam] using hthm

/-- **Theorem 4** (`arXiv:2412.01088`, `\label{th4}`): if `P ∈ TauCeti.conjReciprocalPolynomials n`
(i.e. `P` is self-inversive of degree at most `n`) and `mardenMultiplierPoly n m lam` has all zeros
in `‖z‖ ≤ ‖z - n/2‖`, then for all `1 ≤ ‖z‖`,
`‖(ratherOperator n m lam P).eval z‖ ≤
  ((‖(ratherOperator n m lam (X ^ n)).eval z‖ + ‖lam 0‖) / 2) * P.circleSupNorm`. -/
theorem ratherOperator_norm_eval_le_of_mem_conjReciprocal {n m : ℕ} {lam : ℕ → ℂ}
    (hφ : ∀ z : ℂ, (mardenMultiplierPoly n m lam).eval z = 0 → ‖z‖ ≤ ‖z - (n : ℂ) / 2‖)
    {P : ℂ[X]} (hP : P ∈ TauCeti.conjReciprocalPolynomials (n : ℤ)) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖(ratherOperator n m lam P).eval z‖ ≤
      ((‖(ratherOperator n m lam (X ^ n)).eval z‖ + ‖lam 0‖) / 2) * P.circleSupNorm := by
  obtain ⟨hdeg_coeff, hfix⟩ := mem_conjReciprocalPolynomials_iff_conjReverse_eq_self.mp hP
  have hP_deg : P.degree ≤ (n : WithBot ℕ) :=
    (degree_le_iff_forall_coeff_gt_eq_zero P n).mpr hdeg_coeff
  have hsum := ratherOperator_norm_eval_add_conjReverse_le hφ hP_deg hz
  rw [hfix] at hsum
  linarith

/-- Unimodular companion of Theorem 4 (`\label{th4}`): the same inequality holds whenever
`P.degree ≤ n` and `P.conjReverse n = C ω * P` for some `ω : ℂ` with `‖ω‖ = 1`. -/
theorem ratherOperator_norm_eval_le_of_conjReverse_eq_C_mul {n m : ℕ} {lam : ℕ → ℂ}
    (hφ : ∀ z : ℂ, (mardenMultiplierPoly n m lam).eval z = 0 → ‖z‖ ≤ ‖z - (n : ℂ) / 2‖)
    {P : ℂ[X]} (hP_deg : P.degree ≤ (n : WithBot ℕ)) {ω : ℂ} (hω : ‖ω‖ = 1)
    (hself : P.conjReverse n = C ω * P) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖(ratherOperator n m lam P).eval z‖ ≤
      ((‖(ratherOperator n m lam (X ^ n)).eval z‖ + ‖lam 0‖) / 2) * P.circleSupNorm := by
  have hsum := ratherOperator_norm_eval_add_conjReverse_le hφ hP_deg hz
  have hcr_norm : ‖(ratherOperator n m lam (P.conjReverse n)).eval z‖ =
      ‖(ratherOperator n m lam P).eval z‖ := by
    rw [hself, ← smul_eq_C_mul, map_smul, eval_smul, smul_eq_mul, norm_mul, hω, one_mul]
  rw [hcr_norm] at hsum
  linarith

/-- Sharpness of Theorem 4 (`\label{th4}`): `(X ^ n + 1 : ℂ[X])` belongs to
`TauCeti.conjReciprocalPolynomials n`, and for `1 ≤ n` and every radius `R ≥ 0` there exists `z`
with `‖z‖ = R` attaining equality in Theorem 4. -/
theorem ratherOperator_X_pow_add_one_sharp {n m : ℕ} (hn : 1 ≤ n) (lam : ℕ → ℂ) {R : ℝ}
    (hR : 0 ≤ R) :
    (X ^ n + 1 : ℂ[X]) ∈ TauCeti.conjReciprocalPolynomials (n : ℤ) ∧
      ∃ z : ℂ, ‖z‖ = R ∧
        ‖(ratherOperator n m lam (X ^ n + 1)).eval z‖ =
          ((‖(ratherOperator n m lam (X ^ n)).eval z‖ + ‖lam 0‖) / 2) *
            (X ^ n + 1 : ℂ[X]).circleSupNorm := by
  have hmem : (X ^ n + 1 : ℂ[X]) ∈ TauCeti.conjReciprocalPolynomials (n : ℤ) := by
    rw [mem_conjReciprocalPolynomials_iff_conjReverse_eq_self]
    refine ⟨fun k hk ↦ ?_, ?_⟩
    · rw [coeff_add, coeff_X_pow, coeff_one, ite_eq_right (by omega), ite_eq_right (by omega),
        add_zero]
    · rw [conjReverse_add, conjReverse_X_pow le_rfl, conjReverse_one, Nat.sub_self, pow_zero,
        add_comm]
  have hbin := ratherOperator_binomial_sharp hn lam (a := (1 : ℂ)) (b := (1 : ℂ)) one_ne_zero rfl
    (m := m) hR
  obtain ⟨_, _, _, z, hz, heq⟩ := hbin
  refine ⟨hmem, z, hz, ?_⟩
  simpa [C_1, one_mul] using heq

/-- When all multipliers `lam i` are real nonnegative (for `i ≤ m`), equality in Theorem 4
(`\label{th4}`) holds on `X ^ n + 1` along the positive real ray `z = (R : ℂ)` for every
`R ≥ 0` (in particular `R ≥ 1`). -/
theorem ratherOperator_X_pow_add_one_eq_real {n m : ℕ} {lam : ℕ → ℝ}
    (hnonneg : ∀ i ≤ m, 0 ≤ lam i) {R : ℝ} (hR : 0 ≤ R) :
    let lamC : ℕ → ℂ := fun i ↦ (lam i : ℂ)
    ‖(ratherOperator n m lamC (X ^ n + 1)).eval (R : ℂ)‖ =
      ((‖(ratherOperator n m lamC (X ^ n)).eval (R : ℂ)‖ + ‖lamC 0‖) / 2) *
        (X ^ n + 1 : ℂ[X]).circleSupNorm := by
  intro lamC
  have hcircle : (X ^ n + 1 : ℂ[X]).circleSupNorm = 2 := by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp only [pow_zero]
      rw [show (1 + 1 : ℂ[X]) = C 2 by rw [← C_1, ← map_add, one_add_one_eq_two],
        circleSupNorm_C]
      norm_num
    · exact circleSupNorm_X_pow_add_one (Nat.pos_of_ne_zero hn0)
  have hφ_real : ((mardenMultiplierPoly n m lamC).eval ((n : ℂ) / 2)) =
      ((∑ k ∈ Finset.range (m + 1), (Nat.choose n k : ℝ) * lam k * ((n : ℝ) / 2) ^ k : ℝ) :
        ℂ) := by
    rw [eval_mardenMultiplierPoly]
    push_cast
    rfl
  set S : ℝ := ∑ k ∈ Finset.range (m + 1), (Nat.choose n k : ℝ) * lam k * ((n : ℝ) / 2) ^ k
  have hS_nn : 0 ≤ S := by
    refine Finset.sum_nonneg fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hnonneg k hkm)) (by positivity)
  have hlam0_nn : 0 ≤ lam 0 := hnonneg 0 (Nat.zero_le m)
  have heval_lhs : (ratherOperator n m lamC (X ^ n + 1)).eval (R : ℂ) =
      ((S * R ^ n + lam 0 : ℝ) : ℂ) := by
    rw [map_add, eval_add, ratherOperator_X_pow_self_uncond, eval_mul, eval_C, eval_pow, eval_X,
      hφ_real, show (1 : ℂ[X]) = C 1 from rfl, ratherOperator_C, eval_C, mul_one]
    push_cast
    rfl
  have heval_Xn : (ratherOperator n m lamC (X ^ n)).eval (R : ℂ) = ((S * R ^ n : ℝ) : ℂ) := by
    rw [ratherOperator_X_pow_self_uncond, eval_mul, eval_C, eval_pow, eval_X, hφ_real]
    push_cast
    rfl
  rw [heval_lhs, heval_Xn, hcircle, Complex.norm_of_nonneg (by positivity),
    Complex.norm_of_nonneg (by positivity), Complex.norm_of_nonneg hlam0_nn]
  ring

/-- **Remark 3** (`arXiv:2412.01088`, `\label{rm3}`): higher-order O'Hara–Rodriguez inequality,
for `P ∈ TauCeti.conjReciprocalPolynomials n`, `1 ≤ m`, and `1 ≤ ‖z‖`,
`‖(derivative^[m] P).eval z‖ ≤`
`(1 / 2 : ℝ) * ‖(derivative^[m] (X ^ n)).eval z‖ * P.circleSupNorm`. -/
theorem norm_eval_iterate_derivative_le_half_of_mem_conjReciprocal {n m : ℕ} (hm : 1 ≤ m)
    {P : ℂ[X]} (hP : P ∈ TauCeti.conjReciprocalPolynomials (n : ℤ)) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖(derivative^[m] P).eval z‖ ≤
      (1 / 2 : ℝ) * ‖(derivative^[m] (X ^ n : ℂ[X])).eval z‖ * P.circleSupNorm := by
  obtain ⟨hdeg_coeff, _⟩ := mem_conjReciprocalPolynomials_iff_conjReverse_eq_self.mp hP
  have hP_deg : P.degree ≤ (n : WithBot ℕ) :=
    (degree_le_iff_forall_coeff_gt_eq_zero P n).mpr hdeg_coeff
  rcases lt_or_ge n m with hnm | hmn
  · have hPm : derivative^[m] P = 0 := by
      ext k
      rw [coeff_iterate_derivative_eq_descFactorial, coeff_zero, hdeg_coeff (k + m) (by omega),
        mul_zero]
    rw [hPm, eval_zero, norm_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) (circleSupNorm_nonneg P)
  · let lam : ℕ → ℂ := fun i ↦ if i = m then 1 else 0
    have hφ := eval_mardenMultiplierPoly_single_norm_le hm hmn
    have hthm := ratherOperator_norm_eval_le_of_mem_conjReciprocal hφ hP hz
    rw [eval_ratherOperator_single, eval_ratherOperator_single,
      ite_eq_right (by omega : (0 : ℕ) ≠ m), norm_zero, add_zero, norm_mul, norm_mul] at hthm
    have hn_ne : (n : ℂ) / 2 ≠ 0 :=
      div_ne_zero (Nat.cast_ne_zero.mpr (by omega)) two_ne_zero
    have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hfac_pos : 0 < ‖((n : ℂ) / 2 * z) ^ m / (Nat.factorial m : ℂ)‖ := by
      rw [norm_div, norm_pow, Complex.norm_natCast]
      exact div_pos (pow_pos (norm_pos_iff.mpr (mul_ne_zero hn_ne hz0)) m)
        (Nat.cast_pos.mpr (Nat.factorial_pos m))
    have hthm' : ‖((n : ℂ) / 2 * z) ^ m / (Nat.factorial m : ℂ)‖ * ‖(derivative^[m] P).eval z‖ ≤
        ‖((n : ℂ) / 2 * z) ^ m / (Nat.factorial m : ℂ)‖ *
          ((1 / 2 : ℝ) * ‖(derivative^[m] (X ^ n : ℂ[X])).eval z‖ * P.circleSupNorm) := by
      linarith [hthm]
    exact le_of_mul_le_mul_left hthm' hfac_pos

/-- Concrete `n = 2, m = 2` joint non-vacuity and sharpness witness for Theorems 3 and 4 with all
multipliers nonzero (`lam 0 = lam 1 = lam 2 = 1`, `mardenMultiplierPoly 2 2 lam = (X + 1) ^ 2`
having root `-1` in `‖z‖ ≤ ‖z - 1‖`) and `P = X ^ 2 + 1`. -/
theorem operator_inequalities_nonvacuity_witness :
    let lam : ℕ → ℂ := fun _ ↦ 1
    let P : ℂ[X] := X ^ 2 + 1
    P ∈ TauCeti.conjReciprocalPolynomials (2 : ℤ) ∧
      (∀ w : ℂ, ‖w‖ < 1 → P.eval w ≠ 0) ∧
      (∀ z : ℂ, (mardenMultiplierPoly 2 2 lam).eval z = 0 → ‖z‖ ≤ ‖z - (2 : ℂ) / 2‖) ∧
      ∀ R : ℝ, 1 ≤ R →
        ‖(ratherOperator 2 2 lam P).eval (R : ℂ)‖ =
          ((‖(ratherOperator 2 2 lam (X ^ 2)).eval (R : ℂ)‖ + ‖lam 0‖) / 2) *
            P.circleSupNorm := by
  intro lam P
  have hmem : P ∈ TauCeti.conjReciprocalPolynomials (2 : ℤ) :=
    (ratherOperator_X_pow_add_one_sharp (n := 2) (m := 2) (by decide) lam zero_le_one).1
  have hzero : ∀ w : ℂ, ‖w‖ < 1 → P.eval w ≠ 0 := by
    intro w hw h0
    dsimp only [P] at h0
    rw [eval_add, eval_pow, eval_X, eval_one] at h0
    have hsq : w ^ 2 = -1 := eq_neg_of_add_eq_zero_left h0
    have hlt : ‖w ^ 2‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg w) hw (by decide)
    rw [hsq, norm_neg, norm_one] at hlt
    exact lt_irrefl 1 hlt
  have hφ : ∀ z : ℂ, (mardenMultiplierPoly 2 2 lam).eval z = 0 → ‖z‖ ≤ ‖z - (2 : ℂ) / 2‖ := by
    intro z hz
    rw [eval_mardenMultiplierPoly, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one] at hz
    simp only [lam, Nat.choose_zero_right, Nat.cast_one, mul_one, pow_zero, one_mul,
      Nat.choose_one_right, Nat.cast_ofNat, pow_one, Nat.choose_self] at hz
    have hsq : (z + 1) ^ 2 = 0 := by linear_combination hz
    have hz1 : z = -1 := by linear_combination eq_zero_of_pow_eq_zero hsq
    subst hz1
    norm_num
  refine ⟨hmem, hzero, hφ, fun R hR ↦ ?_⟩
  have hlam : (fun _ : ℕ ↦ ((1 : ℝ) : ℂ)) = lam := by
    ext
    simp [lam]
  rw [show P = X ^ 2 + 1 from rfl, ← hlam]
  exact ratherOperator_X_pow_add_one_eq_real (n := 2) (m := 2) (fun _ _ ↦ zero_le_one)
    (zero_le_one.trans hR)

end Papers.arxiv_2412_01088

end
