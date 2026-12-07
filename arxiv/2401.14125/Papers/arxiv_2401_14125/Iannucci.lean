module

/- Source paper attribution (adapted work):
   Adapted from: Hongnan Chen, Fenglin Huang, Sihui Zhang, "On the length of an
   arithmetic progression of the form 3^x+2^y", arXiv:2401.14125v1 (2024-01-25),
   https://arxiv.org/abs/2401.14125v1. Copyright (c) 2024 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legalcode:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization
   adapted from the preprint; no endorsement by the original authors is implied.
-/

public import Mathlib.Data.Set.Card

import PaperLib.NumberTheory.Cyclotomic.LiftingExponent
import PaperLib.NumberTheory.Diophantine.ConsecutivePowers
import PaperLib.NumberTheory.DiophantineApproximation.MatveevLaurent
import TauCeti.NumberTheory.Height.NumberField

/-!
# Duplicate Representations as $3^x + 2^y$ (Iannucci 2019)

Complete Lean 4 formalization (using only standard Lean axioms) of Proposition 1.1 from
Hongnan Chen, Fenglin Huang, and Sihui Zhang, *On the length of an arithmetic progression of the
form $3^x + 2^y$* (`arXiv:2401.14125v1`, citing D. E. Iannucci 2019), classifying all integers with
multiple representations as $3^a + 2^b$ ($a, b \in \mathbb{N}$), together with the cardinality
characterization and the two corollaries needed in Propositions 2.8 and 2.10.

## Main declarations

- `Papers.arxiv_2401_14125.three_pow_add_two_pow_eq_iff_of_lt`: complete classification of solutions
  to $3^a + 2^b = 3^c + 2^d$ in $\mathbb{N}$ with $c < a$.
- `Papers.arxiv_2401_14125.exists_ne_three_pow_add_two_pow_eq_iff`: characterization of natural
  numbers $k$ having at least two distinct representations $3^a + 2^b = k$ as
  $\{5, 11, 17, 35, 259\}$.
- `Papers.arxiv_2401_14125.ncard_three_pow_add_two_pow_eq_two`: every $k \in \{5, 11, 17, 35, 259\}$
  has exact representation count $2$.
- `Papers.arxiv_2401_14125.ncard_three_pow_add_two_pow_le_one`: every
  $k \notin \{5, 11, 17, 35, 259\}$ has representation count at most $1$.
- `Papers.arxiv_2401_14125.three_pow_sub_eq_two_pow_sub_lt`: upper bound $3^x - 3^y < 500$ whenever
  $3^x - 3^y = 2^z - 2^w$ with $y < x$ and $w < z$.
- `Papers.arxiv_2401_14125.two_pow_add_three_pow_one_eq_iff`: classification of
  $2^y + 3^1 = 3^m + 2^1$ in $\mathbb{N}$, yielding $(y, m) \in \{(1, 1), (3, 2)\}$ (and in
  particular $m < 6$).

## Source correspondence

- `On-the-length-of-an-arithmetic-progression.tex`:
  - Proposition 1.1: `Papers.arxiv_2401_14125.three_pow_add_two_pow_eq_iff_of_lt`,
    `Papers.arxiv_2401_14125.exists_ne_three_pow_add_two_pow_eq_iff`,
    `Papers.arxiv_2401_14125.ncard_three_pow_add_two_pow_eq_two`,
    `Papers.arxiv_2401_14125.ncard_three_pow_add_two_pow_le_one`.
  - Difference bound used in Proposition 2.10:
    `Papers.arxiv_2401_14125.three_pow_sub_eq_two_pow_sub_lt`.
  - Eq. (3) bound used in Proposition 2.8:
    `Papers.arxiv_2401_14125.two_pow_add_three_pow_one_eq_iff`.
-/

public section

namespace Papers.arxiv_2401_14125

/-! ### 1. Factoring and $p$-adic Valuation Bounds via Lifting the Exponent -/

private lemma lt_right_of_three_pow_add_two_pow_eq {a b c d : ℕ} (hca : c < a)
    (h : 3 ^ a + 2 ^ b = 3 ^ c + 2 ^ d) : b < d := by
  have h3 : 3 ^ c < 3 ^ a := Nat.pow_lt_pow_right (by decide) hca
  by_contra! hdb
  have h2 : 2 ^ d ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hdb
  omega

private lemma three_pow_mul_sub_eq_two_pow_mul_sub {a b c d : ℕ} (hca : c < a) (hbd : b < d)
    (h : 3 ^ a + 2 ^ b = 3 ^ c + 2 ^ d) :
    3 ^ c * (3 ^ (a - c) - 1) = 2 ^ b * (2 ^ (d - b) - 1) := by
  have ha : 3 ^ a = 3 ^ c * 3 ^ (a - c) := by
    rw [← pow_add, Nat.add_sub_cancel' hca.le]
  have hd : 2 ^ d = 2 ^ b * 2 ^ (d - b) := by
    rw [← pow_add, Nat.add_sub_cancel' hbd.le]
  have h1u : 1 ≤ 3 ^ (a - c) := Nat.one_le_pow _ _ (by decide)
  have h1v : 1 ≤ 2 ^ (d - b) := Nat.one_le_two_pow
  rw [Nat.mul_sub_left_distrib, mul_one, ← ha, Nat.mul_sub_left_distrib, mul_one, ← hd]
  have h3 : 3 ^ c ≤ 3 ^ a := Nat.pow_le_pow_right (by decide) hca.le
  have h2 : 2 ^ b ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hbd.le
  omega

private lemma padicValNat_two_three_pow_sub_one_eq {b c u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (h : 3 ^ c * (3 ^ u - 1) = 2 ^ b * (2 ^ v - 1)) :
    b = padicValNat 2 (3 ^ u - 1) := by
  have hfact2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h3u_ne : 3 ^ u - 1 ≠ 0 :=
    Nat.sub_ne_zero_of_lt (one_lt_pow₀ (by decide : 1 < 3) (by omega))
  have h2v_ne : 2 ^ v - 1 ≠ 0 :=
    Nat.sub_ne_zero_of_lt (one_lt_pow₀ (by decide : 1 < 2) (by omega))
  have hnot2_3 : ¬ 2 ∣ 3 ^ c := fun hdvd ↦ by
    have := Nat.prime_two.dvd_of_dvd_pow hdvd
    omega
  have hv_val : padicValNat 2 (2 ^ v - 1) = 0 :=
    Nat.padicValNat_two_pow_sub_one_of_dvd (by decide) dvd_rfl hv
  have hval := congr_arg (padicValNat 2) h
  simp only [Nat.padicValNat_def] at hval hv_val ⊢
  rw [Nat.multiplicity_mul (pow_ne_zero c (by decide)) h3u_ne,
    Nat.multiplicity_mul (pow_ne_zero b (by decide)) h2v_ne,
    multiplicity_eq_zero_of_not_dvd hnot2_3, zero_add,
    Nat.multiplicity_prime_pow, hv_val, add_zero] at hval
  exact hval.symm

private lemma padicValNat_three_two_pow_sub_one_eq {b c u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (h : 3 ^ c * (3 ^ u - 1) = 2 ^ b * (2 ^ v - 1)) :
    c = padicValNat 3 (2 ^ v - 1) := by
  have hfact3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h3u_ne : 3 ^ u - 1 ≠ 0 :=
    Nat.sub_ne_zero_of_lt (one_lt_pow₀ (by decide : 1 < 3) (by omega))
  have h2v_ne : 2 ^ v - 1 ≠ 0 :=
    Nat.sub_ne_zero_of_lt (one_lt_pow₀ (by decide : 1 < 2) (by omega))
  have hnot3_3u : ¬ 3 ∣ 3 ^ u - 1 := fun hdvd ↦ by
    have h3_dvd : 3 ∣ 3 ^ u := dvd_pow_self 3 (by omega)
    have h1 : 1 ≤ 3 ^ u := Nat.one_le_pow u 3 (by decide)
    have hsub : 3 ∣ 3 ^ u - (3 ^ u - 1) := Nat.dvd_sub h3_dvd hdvd
    rw [show 3 ^ u - (3 ^ u - 1) = 1 by omega] at hsub
    omega
  have hnot3_2b : ¬ 3 ∣ 2 ^ b := fun hdvd ↦ by
    have := Nat.prime_three.dvd_of_dvd_pow hdvd
    omega
  have hval := congr_arg (padicValNat 3) h
  simp only [Nat.padicValNat_def] at hval ⊢
  rw [Nat.multiplicity_mul (pow_ne_zero c (by decide)) h3u_ne,
    Nat.multiplicity_mul (pow_ne_zero b (by decide)) h2v_ne,
    Nat.multiplicity_prime_pow, multiplicity_eq_zero_of_not_dvd hnot3_3u, add_zero,
    multiplicity_eq_zero_of_not_dvd hnot3_2b, zero_add] at hval
  exact hval

private lemma two_pow_le_four_mul_of_eq {b c u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (h : 3 ^ c * (3 ^ u - 1) = 2 ^ b * (2 ^ v - 1)) : 2 ^ b ≤ 4 * u := by
  have hb : b = padicValNat 2 (3 ^ u - 1) := padicValNat_two_three_pow_sub_one_eq hu hv h
  rw [hb]
  rcases Nat.even_or_odd u with hu_even | hu_odd
  · have hval := Nat.padicValNat_two_pow_sub_one_of_mod_four_eq_three_of_even
      (by decide : 3 % 4 = 3) hu hu_even
    have h4 : padicValNat 2 (3 + 1) = 2 := by
      have hfact2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      rw [show (3 + 1 : ℕ) = 2 ^ 2 from rfl, Nat.padicValNat_def, Nat.multiplicity_prime_pow]
    have hdvd : 2 ^ padicValNat 2 u ∣ u := by
      rw [← Nat.ordProj_eq_pow_padicValNat Nat.prime_two]
      exact Nat.ordProj_dvd u 2
    have hle : 2 ^ padicValNat 2 u ≤ u := Nat.le_of_dvd hu hdvd
    rw [hval, h4, pow_add]
    norm_num
    omega
  · have hval := Nat.padicValNat_two_pow_sub_one_of_mod_four_eq_three_of_odd
      (by decide : 3 % 4 = 3) hu_odd
    rw [hval, pow_one]
    omega

private lemma padicValNat_three_two_pow_sub_one_of_odd {v : ℕ} (hv_odd : Odd v) :
    padicValNat 3 (2 ^ v - 1) = 0 := by
  obtain ⟨k, rfl⟩ := hv_odd
  have hmod : 2 ^ (2 * k + 1) % 3 = 2 := by
    rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  have h1 : 1 ≤ 2 ^ (2 * k + 1) := Nat.one_le_two_pow
  have hndvd : ¬ Nat.lteModulus 3 ∣ 2 ^ (2 * k + 1) - 1 := by
    rw [Nat.lteModulus_of_ne_two (by decide)]
    omega
  have hle := Nat.padicValNat_pow_sub_one_le_of_not_lteModulus_dvd Nat.prime_three hndvd
  simp only [show (3 : ℕ) ≠ 2 by decide, ↓reduceIte] at hle
  omega

private lemma three_pow_le_three_mul_of_eq {b c u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (h : 3 ^ c * (3 ^ u - 1) = 2 ^ b * (2 ^ v - 1)) : 3 ^ c ≤ 3 * v := by
  have hc : c = padicValNat 3 (2 ^ v - 1) := padicValNat_three_two_pow_sub_one_eq hu hv h
  rw [hc]
  rcases Nat.even_or_odd v with hv_even | hv_odd
  · have h2v : 2 ∣ v := even_iff_two_dvd.mp hv_even
    have hlte3 : Nat.lteModulus 3 ∣ 2 ^ 2 - 1 := by
      rw [Nat.lteModulus_of_ne_two (by decide)]
      decide
    have hval := Nat.padicValNat_pow_sub_one_of_lteModulus_dvd_pow_sub_one
      Nat.prime_three (by decide : 2 ≤ 2) hv hlte3 h2v
    have h3 : padicValNat 3 (2 ^ 2 - 1) = 1 := by
      have hfact3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      rw [show (2 ^ 2 - 1 : ℕ) = 3 ^ 1 from rfl, Nat.padicValNat_def, Nat.multiplicity_prime_pow]
    have hdvd : 3 ^ padicValNat 3 (v / 2) ∣ v / 2 := by
      rw [← Nat.ordProj_eq_pow_padicValNat Nat.prime_three]
      exact Nat.ordProj_dvd (v / 2) 3
    have hv2_pos : 0 < v / 2 := Nat.div_pos (Nat.le_of_dvd hv h2v) (by decide)
    have hle : 3 ^ padicValNat 3 (v / 2) ≤ v / 2 := Nat.le_of_dvd hv2_pos hdvd
    have hle2 : v / 2 ≤ v := Nat.div_le_self v 2
    rw [hval, h3, pow_add, pow_one]
    omega
  · rw [padicValNat_three_two_pow_sub_one_of_odd hv_odd, pow_zero]
    omega

/-! ### 2. Logarithmic Form Bounds and Laurent–Mignotte–Nesterenko Reduction -/

private lemma four_mul_lt_three_pow_sub_two_pow {n : ℕ} (hn : 3 ≤ n) : 4 * n < 3 ^ n - 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h23 : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by decide) k
    have h3k : 27 ≤ 3 ^ k := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 3) hk
    rw [pow_succ', pow_succ']
    omega

private lemma eight_mul_div_two_pow_antitone {d₁ d₂ : ℕ} (h1 : 1 ≤ d₁) (hle : d₁ ≤ d₂) :
    8 * (d₂ : ℝ) / (2 : ℝ) ^ d₂ ≤ 8 * (d₁ : ℝ) / (2 : ℝ) ^ d₁ := by
  have hmul : d₂ * 2 ^ d₁ ≤ d₁ * 2 ^ d₂ := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
    clear hle
    induction m with
    | zero => simp
    | succ m ih =>
      have hpow : 2 ^ d₁ ≤ 2 ^ (d₁ + m) := Nat.pow_le_pow_right (by decide) (by omega)
      have h1pow : 2 ^ d₁ ≤ d₁ * 2 ^ (d₁ + m) :=
        hpow.trans (Nat.le_mul_of_pos_left _ h1)
      have h2_eq : 2 ^ (d₁ + (m + 1)) = 2 * 2 ^ (d₁ + m) := by
        rw [← add_assoc, pow_succ']
      calc (d₁ + (m + 1)) * 2 ^ d₁ = (d₁ + m) * 2 ^ d₁ + 2 ^ d₁ := by ring
        _ ≤ d₁ * 2 ^ (d₁ + m) + d₁ * 2 ^ (d₁ + m) := Nat.add_le_add ih h1pow
        _ = d₁ * 2 ^ (d₁ + (m + 1)) := by rw [h2_eq]; ring
  have hmulR : (d₂ : ℝ) * (2 : ℝ) ^ d₁ ≤ (d₁ : ℝ) * (2 : ℝ) ^ d₂ := by
    exact_mod_cast hmul
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

private lemma abs_log_le_two_mul_abs_sub_one {x : ℝ} (hx : |x - 1| ≤ 1 / 2) :
    |Real.log x| ≤ 2 * |x - 1| := by
  have hx_bounds := abs_le.mp hx
  have hx_pos : 0 < x := by linarith
  rcases le_or_gt 1 x with hge1 | hlt1
  · have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hge1
    have hlog_le : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx_pos
    rw [abs_of_nonneg hlog_nn, abs_of_nonneg (sub_nonneg.mpr hge1)]
    linarith
  · have hlog_neg : Real.log x < 0 := Real.log_neg hx_pos hlt1
    have hlog_inv : Real.log (x⁻¹) ≤ x⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hx_pos)
    rw [Real.log_inv] at hlog_inv
    rw [abs_of_neg hlog_neg, abs_of_neg (sub_neg.mpr hlt1)]
    have hinv_sub : x⁻¹ - 1 = (1 - x) / x := by
      field_simp [hx_pos.ne']
    have hdiv_le : (1 - x) / x ≤ 2 * (1 - x) := by
      rw [div_le_iff₀ hx_pos]
      nlinarith
    linarith

private lemma abs_linear_form_le {a b c d : ℕ} (hca : c < a) (hd25 : 25 ≤ d)
    (h : 3 ^ a + 2 ^ b = 3 ^ c + 2 ^ d) :
    1 ≤ a ∧ a < d ∧ |((-d : ℤ) : ℝ) * Real.log 2 + (a : ℝ) * Real.log 3| ≤
      8 * (d : ℝ) / (2 : ℝ) ^ d := by
  have hbd : b < d := lt_right_of_three_pow_add_two_pow_eq hca h
  have hu : 1 ≤ a - c := by omega
  have hv : 1 ≤ d - b := by omega
  have heq := three_pow_mul_sub_eq_two_pow_mul_sub hca hbd h
  have hb_le : 2 ^ b ≤ 4 * a :=
    (two_pow_le_four_mul_of_eq hu hv heq).trans (Nat.mul_le_mul_left 4 (Nat.sub_le a c))
  have hc_le : 3 ^ c ≤ 3 * d :=
    (three_pow_le_three_mul_of_eq hu hv heq).trans (Nat.mul_le_mul_left 3 (Nat.sub_le d b))
  have hdiff_abs : |(3 : ℝ) ^ a - (2 : ℝ) ^ d| ≤ max (4 * (a : ℝ)) (3 * (d : ℝ)) := by
    have hR : (3 : ℝ) ^ a + (2 : ℝ) ^ b = (3 : ℝ) ^ c + (2 : ℝ) ^ d := by
      simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] using congr_arg ((↑) : ℕ → ℝ) h
    have hsub : (3 : ℝ) ^ a - (2 : ℝ) ^ d = (3 : ℝ) ^ c - (2 : ℝ) ^ b := by linarith
    have h2bR : (2 : ℝ) ^ b ≤ 4 * (a : ℝ) := by exact_mod_cast hb_le
    have h3cR : (3 : ℝ) ^ c ≤ 3 * (d : ℝ) := by exact_mod_cast hc_le
    have h2b_nn : (0 : ℝ) ≤ (2 : ℝ) ^ b := by positivity
    have h3c_nn : (0 : ℝ) ≤ (3 : ℝ) ^ c := by positivity
    rw [hsub, abs_le]
    constructor <;> [linarith [le_max_left (4 * (a : ℝ)) (3 * (d : ℝ))];
      linarith [le_max_right (4 * (a : ℝ)) (3 * (d : ℝ))]]
  have had : a < d := by
    by_contra! hda
    have ha25 : 25 ≤ a := hd25.trans hda
    have hlt_nat : 4 * a < 3 ^ a - 2 ^ a := four_mul_lt_three_pow_sub_two_pow (by omega)
    have h2da : 2 ^ d ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) hda
    have h2a3a : 2 ^ a ≤ 3 ^ a := Nat.pow_le_pow_left (by decide) a
    have hltR : 4 * (a : ℝ) < (3 : ℝ) ^ a - (2 : ℝ) ^ d := by
      have h1 : 4 * a < 3 ^ a - 2 ^ d := lt_of_lt_of_le hlt_nat (Nat.sub_le_sub_left h2da _)
      have h2 : 2 ^ d ≤ 3 ^ a := h2da.trans h2a3a
      have hnat : 4 * a + 2 ^ d < 3 ^ a := by omega
      have hcast : 4 * (a : ℝ) + (2 : ℝ) ^ d < (3 : ℝ) ^ a := by exact_mod_cast hnat
      linarith
    have h3d_le : 3 * (d : ℝ) ≤ 4 * (a : ℝ) := by
      have : (d : ℝ) ≤ a := by exact_mod_cast hda
      linarith
    have hmax : max (4 * (a : ℝ)) (3 * (d : ℝ)) ≤ 4 * (a : ℝ) := max_le le_rfl h3d_le
    have habs_self : (3 : ℝ) ^ a - (2 : ℝ) ^ d ≤ |(3 : ℝ) ^ a - (2 : ℝ) ^ d| := le_abs_self _
    linarith
  have hadR : (a : ℝ) < (d : ℝ) := by exact_mod_cast had
  have hdiff_le : |(3 : ℝ) ^ a - (2 : ℝ) ^ d| ≤ 4 * (d : ℝ) :=
    hdiff_abs.trans (max_le (by linarith) (by linarith))
  have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  have hratio_sub : |(3 : ℝ) ^ a / (2 : ℝ) ^ d - 1| ≤ 4 * (d : ℝ) / (2 : ℝ) ^ d := by
    rw [show (3 : ℝ) ^ a / (2 : ℝ) ^ d - 1 = ((3 : ℝ) ^ a - (2 : ℝ) ^ d) / (2 : ℝ) ^ d by
      field_simp [h2d_pos.ne']]
    rw [abs_div, abs_of_pos h2d_pos]
    exact div_le_div_of_nonneg_right hdiff_le h2d_pos.le
  have h8d_le : 8 * (d : ℝ) / (2 : ℝ) ^ d ≤ 8 * (25 : ℝ) / (2 : ℝ) ^ 25 :=
    eight_mul_div_two_pow_antitone (by decide) hd25
  have h4d_le : 4 * (d : ℝ) / (2 : ℝ) ^ d ≤ 4 * (25 : ℝ) / (2 : ℝ) ^ 25 := by
    have hA : 8 * (d : ℝ) / (2 : ℝ) ^ d = 2 * (4 * (d : ℝ) / (2 : ℝ) ^ d) := by ring
    have hB : 8 * (25 : ℝ) / (2 : ℝ) ^ 25 = 2 * (4 * (25 : ℝ) / (2 : ℝ) ^ 25) := by ring
    linarith
  have hratio_half : |(3 : ℝ) ^ a / (2 : ℝ) ^ d - 1| ≤ 1 / 2 := by
    have hsmall : (4 * (25 : ℝ) / (2 : ℝ) ^ 25 : ℝ) ≤ 1 / 2 := by norm_num
    linarith
  have hlog_eq : Real.log ((3 : ℝ) ^ a / (2 : ℝ) ^ d) =
      ((-d : ℤ) : ℝ) * Real.log 2 + (a : ℝ) * Real.log 3 := by
    rw [Real.log_div (by positivity) h2d_pos.ne', Real.log_pow, Real.log_pow]
    push_cast
    ring
  refine ⟨by omega, had, ?_⟩
  rw [← hlog_eq]
  have h2eq : 2 * (4 * (d : ℝ) / (2 : ℝ) ^ d) = 8 * (d : ℝ) / (2 : ℝ) ^ d := by ring
  linarith [abs_log_le_two_mul_abs_sub_one hratio_half]

private lemma isMulIndepPair_two_three : PaperLib.Real.IsMulIndepPair 2 3 := by
  rw [PaperLib.Real.isMulIndepPair_iff]
  refine ⟨by norm_num, by norm_num, fun k₁ k₂ hmul ↦ ?_⟩
  have hmulQ : (2 : ℚ) ^ k₁ * (3 : ℚ) ^ k₂ = 1 := by
    apply Rat.cast_injective (α := ℝ)
    simpa using hmul
  have hcop : ∀ m n : ℕ, 2 ^ m = 3 ^ n → m = 0 ∧ n = 0 := by
    intro m n heq
    have hm0 : m = 0 := by
      by_contra hm
      have h2dvd : 2 ∣ 3 ^ n := heq ▸ dvd_pow_self 2 hm
      have := Nat.prime_two.dvd_of_dvd_pow h2dvd
      omega
    subst hm0
    rw [pow_zero] at heq
    have hn0 : n = 0 := by
      by_contra hn
      have h3ge : 3 ≤ 3 ^ n := by
        simpa using Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.one_le_iff_ne_zero.mpr hn)
      omega
    exact ⟨rfl, hn0⟩
  have hmul_one : ∀ m n : ℕ, 2 ^ m * 3 ^ n = 1 → m = 0 ∧ n = 0 := by
    intro m n hnat
    have hm : m = 0 := by
      have h2 := Nat.eq_one_of_mul_eq_one_right hnat
      by_contra hm
      have := dvd_pow_self 2 hm
      omega
    have hn : n = 0 := by
      have h3 := Nat.eq_one_of_mul_eq_one_left hnat
      by_contra hn
      have := dvd_pow_self 3 hn
      omega
    exact ⟨hm, hn⟩
  rcases le_or_gt 0 k₁ with hk₁ | hk₁ <;> rcases le_or_gt 0 k₂ with hk₂ | hk₂
  · lift k₁ to ℕ using hk₁
    lift k₂ to ℕ using hk₂
    obtain ⟨rfl, rfl⟩ := hmul_one k₁ k₂ (by exact_mod_cast hmulQ)
    exact ⟨rfl, rfl⟩
  · lift k₁ to ℕ using hk₁
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, k₂ = -(n : ℤ) := ⟨(-k₂).toNat, by omega⟩
    have hq : (2 : ℚ) ^ k₁ = (3 : ℚ) ^ n := by
      rw [zpow_neg, zpow_natCast, zpow_natCast] at hmulQ
      field_simp at hmulQ
      linarith
    obtain ⟨rfl, rfl⟩ := hcop k₁ n (by exact_mod_cast hq)
    exact ⟨rfl, rfl⟩
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k₁ = -(m : ℤ) := ⟨(-k₁).toNat, by omega⟩
    lift k₂ to ℕ using hk₂
    have hq : (2 : ℚ) ^ m = (3 : ℚ) ^ k₂ := by
      rw [zpow_neg, zpow_natCast, zpow_natCast] at hmulQ
      field_simp at hmulQ
      linarith
    obtain ⟨rfl, rfl⟩ := hcop m k₂ (by exact_mod_cast hq)
    exact ⟨rfl, rfl⟩
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k₁ = -(m : ℤ) := ⟨(-k₁).toNat, by omega⟩
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, k₂ = -(n : ℤ) := ⟨(-k₂).toNat, by omega⟩
    have hq : (2 : ℚ) ^ m * (3 : ℚ) ^ n = 1 := by
      rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast] at hmulQ
      field_simp at hmulQ
      linarith
    obtain ⟨rfl, rfl⟩ := hmul_one m n (by exact_mod_cast hq)
    exact ⟨rfl, rfl⟩

private lemma lmnLogBound_one_two_le :
    PaperLib.Real.lmnLogBound 1 (2 : ℝ) ≤ Real.log (Real.exp 1) := by
  rw [PaperLib.Real.lmnLogBound_def, Real.log_exp]
  have hht : NumberField.absLogHeight₁ ((2 : ℕ) : ℝ) = Real.log 2 :=
    NumberField.absLogHeight₁_natCast 2
  have hlog2_pos : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hlog2_lt : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
  norm_num at hht ⊢
  rw [hht, abs_of_nonneg hlog2_pos]
  exact ⟨hlog2_lt.le, hlog2_lt.le⟩

private lemma lmnLogBound_one_three_le :
    PaperLib.Real.lmnLogBound 1 (3 : ℝ) ≤ Real.log 3 := by
  rw [PaperLib.Real.lmnLogBound_def]
  have hht : NumberField.absLogHeight₁ ((3 : ℕ) : ℝ) = Real.log 3 :=
    NumberField.absLogHeight₁_natCast 3
  have hlog3_gt : 1 < Real.log 3 :=
    (by norm_num : (1 : ℝ) < 1.0986122885).trans Real.log_three_gt_d9
  norm_num at hht ⊢
  rw [hht, abs_of_nonneg (by linarith)]
  exact ⟨le_rfl, le_rfl, hlog3_gt.le⟩

private lemma log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hs_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  have hlog : Real.log x = 2 * Real.log (Real.sqrt x) := by
    calc Real.log x = Real.log (Real.sqrt x ^ 2) := by rw [hsq]
      _ = 2 * Real.log (Real.sqrt x) := by rw [Real.log_pow]; norm_num
  have hsub := Real.log_le_sub_one_of_pos hs_pos
  linarith

private lemma log_add_le_four_fourth_root {x : ℝ} (hx : 0 < x) :
    Real.log x + 0.14 ≤ 4 * Real.sqrt (Real.sqrt x) := by
  have hs1_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hs2_pos : 0 < Real.sqrt (Real.sqrt x) := Real.sqrt_pos.mpr hs1_pos
  have h4 : Real.sqrt (Real.sqrt x) ^ 4 = x := by
    calc Real.sqrt (Real.sqrt x) ^ 4 = (Real.sqrt (Real.sqrt x) ^ 2) ^ 2 := by ring
      _ = Real.sqrt x ^ 2 := by rw [Real.sq_sqrt hs1_pos.le]
      _ = x := Real.sq_sqrt hx.le
  have hlog : Real.log x = 4 * Real.log (Real.sqrt (Real.sqrt x)) := by
    calc Real.log x = Real.log (Real.sqrt (Real.sqrt x) ^ 4) := by rw [h4]
      _ = 4 * Real.log (Real.sqrt (Real.sqrt x)) := by rw [Real.log_pow]; norm_num
  have hsub := Real.log_le_sub_one_of_pos hs2_pos
  linarith

private lemma d_lt_17100 {a b c d : ℕ} (hca : c < a) (h : 3 ^ a + 2 ^ b = 3 ^ c + 2 ^ d) :
    d < 17100 := by
  by_contra! hd17100
  have hd25 : 25 ≤ d := by omega
  obtain ⟨ha1, had, hlin⟩ := abs_linear_form_le hca hd25 h
  let E := (⊥ : IntermediateField ℚ ℝ)
  have hfin : Module.finrank ℚ E = 1 := IntermediateField.finrank_bot
  have hcoe2 : ((2 : E) : ℝ) = 2 := map_ofNat E.val 2
  have hcoe3 : ((3 : E) : ℝ) = 3 := map_ofNat E.val 3
  have hub : |((-d : ℤ) : ℝ) * Real.log ((2 : E) : ℝ) + (a : ℝ) * Real.log ((3 : E) : ℝ)| ≤
      (8 * (d : ℝ)) * (2 : ℝ) ^ (-(d : ℝ)) := by
    rw [hcoe2, hcoe3, Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv]
    exact hlin
  have hlmn := PaperLib.Real.mul_log_sub_log_lt_of_lmn E (γ₁ := (2 : E)) (γ₂ := (3 : E))
    (b₁ := -(d : ℤ)) (b₂ := (a : ℤ)) (B₁ := Real.exp 1) (B₂ := 3)
    (C := 8 * (d : ℝ)) (ρ := 2) (x := (d : ℝ))
    (by rw [hcoe2]; norm_num) (by rw [hcoe3]; norm_num)
    (by rw [hcoe2, hcoe3]; exact isMulIndepPair_two_three)
    (by omega) (by omega)
    (Real.one_lt_exp_iff.mpr zero_lt_one) (by norm_num)
    (by rw [hfin, hcoe2]; exact lmnLogBound_one_two_le)
    (by rw [hfin, hcoe3]; exact lmnLogBound_one_three_le)
    (by positivity) (by norm_num) (by simpa using hub)
  rw [hfin, PaperLib.Real.lmnLowerBoundRHS_def, Real.log_exp] at hlmn
  simp only [Nat.cast_one, one_pow, mul_one, div_one] at hlmn
  rw [show max (21 : ℝ) (1 / 2) = 21 by norm_num] at hlmn
  set b' : ℝ := PaperLib.Real.lmnCoeffBound 1 (Real.exp 1) 3 (-d) a
  have hlog2_gt : (0.693147 : ℝ) < Real.log 2 :=
    (by norm_num : (0.693147 : ℝ) < 0.6931471803).trans Real.log_two_gt_d9
  have hlog2_lt : Real.log 2 < 0.693148 :=
    Real.log_two_lt_d9.trans (by norm_num)
  have hlog3_gt : (1 : ℝ) < Real.log 3 :=
    (by norm_num : (1 : ℝ) < 1.0986122885).trans Real.log_three_gt_d9
  have hlog3_lt : Real.log 3 < 1.098613 :=
    Real.log_three_lt_d9.trans (by norm_num)
  have hb'_pos : 0 < b' := by
    rw [show b' = PaperLib.Real.lmnCoeffBound 1 (Real.exp 1) 3 (-d) a from rfl,
      PaperLib.Real.lmnCoeffBound_def, Real.log_exp]
    positivity
  have hb'_le : b' ≤ 2 * (d : ℝ) := by
    rw [show b' = PaperLib.Real.lmnCoeffBound 1 (Real.exp 1) 3 (-d) a from rfl,
      PaperLib.Real.lmnCoeffBound_def, Real.log_exp]
    have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    have ha_ltR : (a : ℝ) < (d : ℝ) := by exact_mod_cast had
    have hdiv : |((-d : ℤ) : ℝ)| / (1 * Real.log 3) ≤ (d : ℝ) := by
      rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg hd_nn, one_mul,
        div_le_iff₀ (by linarith)]
      nlinarith
    have ha_abs : |((a : ℤ) : ℝ)| / (1 * 1) = (a : ℝ) := by
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg a), mul_one, div_one]
    linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  by_cases hcase : Real.log b' + 0.14 ≤ 21
  · have hmax : max (Real.log b' + 0.14) 21 = 21 := max_eq_right hcase
    rw [hmax] at hlmn
    have hrhs_le : (24.34 : ℝ) * 21 ^ 2 * Real.log 3 < 11793 := by nlinarith
    have h8d_le : Real.log (8 * (d : ℝ)) ≤ Real.log 136800 + (d : ℝ) / 17100 - 1 := by
      have hdiv_pos : 0 < (d : ℝ) / 17100 := by positivity
      have hlog_div : Real.log (8 * (d : ℝ)) = Real.log 136800 + Real.log ((d : ℝ) / 17100) := by
        rw [← Real.log_mul (by norm_num) hdiv_pos.ne']
        congr 1
        ring
      have hsub := Real.log_le_sub_one_of_pos hdiv_pos
      linarith
    have hlog136800 : Real.log 136800 < 18 * Real.log 2 := by
      rw [show (18 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (18 : ℕ)) by
        rw [Real.log_pow]; norm_num]
      exact Real.log_lt_log (by norm_num) (by norm_num)
    have hd17100R : (17100 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd17100
    have hslope : (0 : ℝ) ≤ Real.log 2 - 1 / 17100 := by linarith
    have hprod : (17100 : ℝ) * (Real.log 2 - 1 / 17100) ≤ (d : ℝ) * (Real.log 2 - 1 / 17100) :=
      mul_le_mul_of_nonneg_right hd17100R hslope
    rw [show (d : ℝ) * (Real.log 2 - 1 / 17100) = (d : ℝ) * Real.log 2 - (d : ℝ) / 17100 by ring,
      show (17100 : ℝ) * (Real.log 2 - 1 / 17100) = 17100 * Real.log 2 - 1 by ring] at hprod
    have h1 : (d : ℝ) * Real.log 2 - Real.log (8 * (d : ℝ)) < 11793 := hlmn.trans hrhs_le
    have h2 : Real.log (8 * (d : ℝ)) < 18 * Real.log 2 + (d : ℝ) / 17100 - 1 :=
      h8d_le.trans_lt (sub_lt_sub_right (add_lt_add_left hlog136800 _) 1)
    have h3 : (d : ℝ) * Real.log 2 - (d : ℝ) / 17100 - 18 * Real.log 2 + 1 < 11793 := by
      linarith only [h1, h2]
    have h4 : 17100 * Real.log 2 - 18 * Real.log 2 < 11793 := by linarith only [h3, hprod]
    have hnum : (11793 : ℝ) < 17082 * 0.693147 := by norm_num
    have hmul_log2 : (17082 : ℝ) * 0.693147 < 17100 * Real.log 2 - 18 * Real.log 2 := by
      linarith only [hlog2_gt]
    linarith only [h4, hnum, hmul_log2]
  · push Not at hcase
    have hmax : max (Real.log b' + 0.14) 21 = Real.log b' + 0.14 := max_eq_left hcase.le
    rw [hmax] at hlmn
    have hlog2d : 20.86 < Real.log (2 * (d : ℝ)) := by
      have hmono := Real.log_le_log hb'_pos hb'_le
      linarith
    have hd_ge_pow : (2 ^ 29 : ℝ) ≤ (d : ℝ) := by
      by_contra! hd_lt
      have h2d_lt : 2 * (d : ℝ) < (2 : ℝ) ^ 30 := by linarith
      have hlog_lt : Real.log (2 * (d : ℝ)) < 30 * Real.log 2 := by
        rw [show (30 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (30 : ℕ)) by
          rw [Real.log_pow]; norm_num]
        exact Real.log_lt_log (by positivity) h2d_lt
      linarith
    have hM_nn : 0 ≤ Real.log b' + 0.14 := by linarith
    have hM_le : Real.log b' + 0.14 ≤ 4 * Real.sqrt (Real.sqrt (2 * (d : ℝ))) := by
      have hlog_le : Real.log b' ≤ Real.log (2 * (d : ℝ)) := Real.log_le_log hb'_pos hb'_le
      have hroot := log_add_le_four_fourth_root (mul_pos zero_lt_two hd_pos)
      linarith
    have hM_sq : (Real.log b' + 0.14) ^ 2 ≤ 16 * Real.sqrt (2 * (d : ℝ)) := by
      have h1 := pow_le_pow_left₀ hM_nn hM_le 2
      have hsq : (4 * Real.sqrt (Real.sqrt (2 * (d : ℝ)))) ^ 2 = 16 * Real.sqrt (2 * (d : ℝ)) := by
        rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
        norm_num
      linarith
    have hsqrt2d : Real.sqrt (2 * (d : ℝ)) ≤ 2 * Real.sqrt (d : ℝ) := by
      calc Real.sqrt (2 * (d : ℝ)) ≤ Real.sqrt (4 * (d : ℝ)) :=
            Real.sqrt_le_sqrt (by linarith)
        _ = Real.sqrt (2 ^ 2 * (d : ℝ)) := by norm_num
        _ = 2 * Real.sqrt (d : ℝ) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    have hM_sq' : (Real.log b' + 0.14) ^ 2 ≤ 32 * Real.sqrt (d : ℝ) := by linarith
    have hrhs_bound : (24.34 : ℝ) * (Real.log b' + 0.14) ^ 2 * Real.log 3 ≤
        860 * Real.sqrt (d : ℝ) := by
      have hsqrt_nn : 0 ≤ Real.sqrt (d : ℝ) := Real.sqrt_nonneg _
      have h1 : (24.34 : ℝ) * (Real.log b' + 0.14) ^ 2 ≤ 24.34 * (32 * Real.sqrt (d : ℝ)) :=
        mul_le_mul_of_nonneg_left hM_sq' (by norm_num)
      nlinarith
    have hlog8d : Real.log (8 * (d : ℝ)) ≤ 6 * Real.sqrt (d : ℝ) := by
      have h1 := log_le_two_sqrt (show 0 < 8 * (d : ℝ) by positivity)
      have h2 : Real.sqrt (8 * (d : ℝ)) ≤ 3 * Real.sqrt (d : ℝ) := by
        calc Real.sqrt (8 * (d : ℝ)) ≤ Real.sqrt (9 * (d : ℝ)) :=
              Real.sqrt_le_sqrt (by linarith)
          _ = Real.sqrt (3 ^ 2 * (d : ℝ)) := by norm_num
          _ = 3 * Real.sqrt (d : ℝ) := by
              rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
      linarith
    have hd_sq : (d : ℝ) = Real.sqrt (d : ℝ) ^ 2 := (Real.sq_sqrt hd_pos.le).symm
    have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
    have hlt_sqrt : 0.693147 * Real.sqrt (d : ℝ) ^ 2 < 866 * Real.sqrt (d : ℝ) := by nlinarith
    have hsqrt_lt : Real.sqrt (d : ℝ) < 1260 := by nlinarith
    have hd_lt_sq : (d : ℝ) < 1260 ^ 2 := by
      nlinarith [Real.sq_sqrt hd_pos.le]
    norm_num at hd_ge_pow hd_lt_sq
    linarith

private lemma linear_form_665_1054_bounds :
    (4e-5 : ℝ) < 665 * Real.log 3 - 1054 * Real.log 2 ∧
      665 * Real.log 3 - 1054 * Real.log 2 < 4.5e-5 := by
  have h1Q : (8705581 : ℚ) / 10 ^ 7 < (3 ^ 133 : ℚ) / 2 ^ 211 := by norm_num
  have h2Q : (3 ^ 133 : ℚ) / 2 ^ 211 < 8705582 / 10 ^ 7 := by norm_num
  have h1R : (8705581 : ℝ) / 10 ^ 7 < (3 : ℝ) ^ 133 / (2 : ℝ) ^ 211 := by
    have h := (Rat.cast_lt (K := ℝ)).mpr h1Q; push_cast at h; exact h
  have h2R : (3 : ℝ) ^ 133 / (2 : ℝ) ^ 211 < 8705582 / 10 ^ 7 := by
    have h := (Rat.cast_lt (K := ℝ)).mpr h2Q; push_cast at h; exact h
  have hp5 : (8705581 / 10 ^ 7 : ℝ) ^ 5 < ((3 : ℝ) ^ 133 / (2 : ℝ) ^ 211) ^ 5 :=
    pow_lt_pow_left₀ h1R (by norm_num) (by decide)
  have hq5 : ((3 : ℝ) ^ 133 / (2 : ℝ) ^ 211) ^ 5 < (8705582 / 10 ^ 7 : ℝ) ^ 5 :=
    pow_lt_pow_left₀ h2R (by positivity) (by decide)
  set x : ℝ := 2 * ((3 : ℝ) ^ 133 / (2 : ℝ) ^ 211) ^ 5
  have hlo : (1 + 4.3e-5 : ℝ) < x :=
    lt_trans (by norm_num) (show 2 * (8705581 / 10 ^ 7 : ℝ) ^ 5 < x by dsimp [x]; linarith)
  have hhi : x < 1 + 4.5e-5 :=
    lt_trans (show x < 2 * (8705582 / 10 ^ 7 : ℝ) ^ 5 by dsimp [x]; linarith) (by norm_num)
  have hx_pos : 0 < x := by positivity
  have hlog_eq : Real.log x = 665 * Real.log 3 - 1054 * Real.log 2 := by
    dsimp [x]
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
      Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast; ring
  rw [← hlog_eq]
  have hlog_inv : Real.log (x⁻¹) ≤ x⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hx_pos)
  rw [Real.log_inv] at hlog_inv
  have hinv_lt : x⁻¹ < (1 + 4.3e-5 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) hlo
  have hupper : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx_pos
  have hlo_num : (4e-5 : ℝ) < 1 - (1 + 4.3e-5 : ℝ)⁻¹ := by norm_num
  exact ⟨by linarith only [hlog_inv, hinv_lt, hlo_num],
    hupper.trans_lt (sub_lt_iff_lt_add'.mpr hhi)⟩

private lemma not_ge_25_of_three_pow_add_two_pow_eq {a b c d : ℕ} (hca : c < a)
    (h : 3 ^ a + 2 ^ b = 3 ^ c + 2 ^ d) : d < 25 := by
  by_contra! hd25
  have hd17100 : d < 17100 := d_lt_17100 hca h
  obtain ⟨ha1, _, hlin⟩ := abs_linear_form_le hca hd25 h
  have h25 : 8 * (d : ℝ) / (2 : ℝ) ^ d ≤ 8 * (25 : ℝ) / (2 : ℝ) ^ 25 :=
    eight_mul_div_two_pow_antitone (by decide) hd25
  have herr_small : 8 * (25 : ℝ) / (2 : ℝ) ^ 25 < 1e-5 := by norm_num
  have hlog2_lt : Real.log 2 < 0.69315 := Real.log_two_lt_d9.trans (by norm_num)
  have hlog3_gt : (1.0986 : ℝ) < Real.log 3 :=
    (by norm_num : (1.0986 : ℝ) < 1.0986122885).trans Real.log_three_gt_d9
  have ha_lt_11000 : a < 11000 := by
    have h1 : (a : ℝ) * Real.log 3 - (d : ℝ) * Real.log 2 ≤ 1e-5 := by
      have hle := (abs_le.mp (hlin.trans (h25.trans herr_small.le))).2
      rw [Int.cast_neg, Int.cast_natCast] at hle
      linarith
    have hdR : (d : ℝ) < 17100 := by exact_mod_cast hd17100
    have haR : (a : ℝ) < 11000 := by nlinarith
    exact_mod_cast haR
  obtain ⟨h665_lo, h665_hi⟩ := linear_form_665_1054_bounds
  set N : ℤ := (a : ℤ) * 1054 - (d : ℤ) * 665
  have hN_id : (N : ℝ) * Real.log 2 =
      665 * (((-d : ℤ) : ℝ) * Real.log 2 + (a : ℝ) * Real.log 3) -
        (a : ℝ) * (665 * Real.log 3 - 1054 * Real.log 2) := by
    simp only [N]
    push_cast
    ring
  have hN_abs : |(N : ℝ) * Real.log 2| ≤
      665 * |((-d : ℤ) : ℝ) * Real.log 2 + (a : ℝ) * Real.log 3| +
        (a : ℝ) * |665 * Real.log 3 - 1054 * Real.log 2| := by
    have ha_abs : |(a : ℝ)| = (a : ℝ) := abs_of_nonneg (Nat.cast_nonneg a)
    have h665_pos : |(665 : ℝ)| = 665 := abs_of_nonneg (by norm_num)
    rw [hN_id]
    calc |665 * (((-d : ℤ) : ℝ) * Real.log 2 + (a : ℝ) * Real.log 3) -
          (a : ℝ) * (665 * Real.log 3 - 1054 * Real.log 2)|
        ≤ |665 * (((-d : ℤ) : ℝ) * Real.log 2 + (a : ℝ) * Real.log 3)| +
          |(a : ℝ) * (665 * Real.log 3 - 1054 * Real.log 2)| := abs_sub _ _
      _ = 665 * |((-d : ℤ) : ℝ) * Real.log 2 + (a : ℝ) * Real.log 3| +
          (a : ℝ) * |665 * Real.log 3 - 1054 * Real.log 2| := by
          rw [abs_mul, abs_mul, h665_pos, ha_abs]
  have hlog2_gt : (0.69 : ℝ) < Real.log 2 :=
    (by norm_num : (0.69 : ℝ) < 0.6931471803).trans Real.log_two_gt_d9
  have ha_ltR : (a : ℝ) < 11000 := by exact_mod_cast ha_lt_11000
  have hN_lt_log2 : |(N : ℝ)| * Real.log 2 < Real.log 2 := by
    have hlog2_pos : 0 < Real.log 2 := by linarith
    conv_lhs => rw [← abs_of_pos hlog2_pos, ← abs_mul]
    have h665_abs : |665 * Real.log 3 - 1054 * Real.log 2| < 4.5e-5 := by
      rw [abs_of_pos (by linarith)]
      exact h665_hi
    have hterm1 : 665 * |((-d : ℤ) : ℝ) * Real.log 2 + (a : ℝ) * Real.log 3| ≤ 665 * 1e-5 := by
      linarith
    have hterm2 : (a : ℝ) * |665 * Real.log 3 - 1054 * Real.log 2| ≤ 11000 * 4.5e-5 := by
      nlinarith
    have hsum_lt : (665 : ℝ) * 1e-5 + 11000 * 4.5e-5 < 0.69 := by norm_num
    linarith
  have hN_lt1 : |(N : ℝ)| < 1 := by
    have hlog2_pos : 0 < Real.log 2 := by linarith
    nlinarith
  have hN0 : N = 0 := by
    have hZ : |N| < 1 := by exact_mod_cast hN_lt1
    rcases abs_lt.mp hZ with ⟨hlo, hhi⟩
    omega
  have had_eq : a * 1054 = d * 665 := by
    have : (a : ℤ) * 1054 = (d : ℤ) * 665 := by omega
    exact_mod_cast this
  have h665_dvd : 665 ∣ a :=
    (Nat.Coprime.dvd_of_dvd_mul_right (by decide : Nat.Coprime 665 1054))
      ⟨d, by rw [mul_comm 665 d]; exact had_eq⟩
  obtain ⟨k, rfl⟩ := h665_dvd
  have hk1 : 1 ≤ k := by omega
  have hd_eq : d = 1054 * k := by omega
  have hlin_bound : |((-d : ℤ) : ℝ) * Real.log 2 + (665 * k : ℕ) * Real.log 3| < 1e-5 :=
    hlin.trans_lt (h25.trans_lt herr_small)
  rw [hd_eq] at hlin_bound
  push_cast at hlin_bound
  have hmul_k : |(-(1054 * (k : ℝ)) * Real.log 2 + 665 * (k : ℝ) * Real.log 3)| =
      (k : ℝ) * (665 * Real.log 3 - 1054 * Real.log 2) := by
    rw [show -(1054 * (k : ℝ)) * Real.log 2 + 665 * (k : ℝ) * Real.log 3 =
      (k : ℝ) * (665 * Real.log 3 - 1054 * Real.log 2) by ring,
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg k) (by linarith))]
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hge_4e5 : (4e-5 : ℝ) < (k : ℝ) * (665 * Real.log 3 - 1054 * Real.log 2) := by nlinarith
  have h1e5_4e5 : (1e-5 : ℝ) < 4e-5 := by norm_num
  rw [hmul_k] at hlin_bound
  linarith

/-! ### 3. Bounded Case `d < 25` via Exact Valuations and Small-Domain Check -/

private def twoVal15 (u : ℕ) : ℕ :=
  if u % 8 = 0 then 5
  else if u % 4 = 0 then 4
  else if u % 2 = 0 then 3
  else 1

private def threeVal24 (v : ℕ) : ℕ :=
  if v % 2 = 1 then 0
  else if v % 18 = 0 then 3
  else if v % 6 = 0 then 2
  else 1

private lemma padicValNat_two_eq_twoVal15 {u : ℕ} (hu1 : 1 ≤ u) (hu15 : u ≤ 15) :
    padicValNat 2 (3 ^ u - 1) = twoVal15 u := by
  have hfact2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rcases Nat.even_or_odd u with hu_even | hu_odd
  · have hval := Nat.padicValNat_two_pow_sub_one_of_mod_four_eq_three_of_even
      (by decide : 3 % 4 = 3) hu1 hu_even
    have h4 : padicValNat 2 (3 + 1) = 2 := by
      rw [show (3 + 1 : ℕ) = 2 ^ 2 from rfl, Nat.padicValNat_def, Nat.multiplicity_prime_pow]
    have hu2 : u % 2 = 0 := by obtain ⟨m, rfl⟩ := hu_even; omega
    rw [hval, h4]
    by_cases h8 : u % 8 = 0
    · have hu8 : u = 8 := by omega
      subst hu8
      rw [show (8 : ℕ) = 2 ^ 3 from rfl, Nat.padicValNat_def, Nat.multiplicity_prime_pow]
      decide
    · by_cases h4u : u % 4 = 0
      · obtain ⟨m, rfl⟩ := Nat.dvd_of_mod_eq_zero h4u
        have hm_odd : ¬ 2 ∣ m := by omega
        rw [show (4 : ℕ) = 2 ^ 2 from rfl, Nat.padicValNat_def,
          Nat.multiplicity_mul (by decide) (by omega), Nat.multiplicity_prime_pow,
          multiplicity_eq_zero_of_not_dvd hm_odd]
        simp [twoVal15, h8, h4u]
      · obtain ⟨m, rfl⟩ := Nat.dvd_of_mod_eq_zero hu2
        have hm_odd : ¬ 2 ∣ m := by omega
        rw [Nat.padicValNat_def, Nat.multiplicity_mul (by decide) (by omega),
          multiplicity_self (by decide), multiplicity_eq_zero_of_not_dvd hm_odd]
        simp [twoVal15, h8, h4u, hu2]
  · have hval := Nat.padicValNat_two_pow_sub_one_of_mod_four_eq_three_of_odd
      (by decide : 3 % 4 = 3) hu_odd
    have hu2 : u % 2 = 1 := Nat.odd_iff.mp hu_odd
    have h8 : u % 8 ≠ 0 := by omega
    have h4u : u % 4 ≠ 0 := by omega
    rw [hval]
    simp [twoVal15, h8, h4u, hu2]

private lemma padicValNat_three_eq_threeVal24 {v : ℕ} (hv1 : 1 ≤ v) (hv24 : v ≤ 24) :
    padicValNat 3 (2 ^ v - 1) = threeVal24 v := by
  have hfact3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rcases Nat.even_or_odd v with hv_even | hv_odd
  · have h2v : 2 ∣ v := even_iff_two_dvd.mp hv_even
    have hlte3 : Nat.lteModulus 3 ∣ 2 ^ 2 - 1 := by
      rw [Nat.lteModulus_of_ne_two (by decide)]
      decide
    have hval := Nat.padicValNat_pow_sub_one_of_lteModulus_dvd_pow_sub_one
      Nat.prime_three (by decide : 2 ≤ 2) hv1 hlte3 h2v
    have h3 : padicValNat 3 (2 ^ 2 - 1) = 1 := by
      rw [show (2 ^ 2 - 1 : ℕ) = 3 ^ 1 from rfl, Nat.padicValNat_def, Nat.multiplicity_prime_pow]
    have hv2_ne : v % 2 ≠ 1 := by obtain ⟨m, rfl⟩ := hv_even; omega
    rw [hval, h3]
    by_cases h18 : v % 18 = 0
    · have hv18 : v = 18 := by omega
      subst hv18
      rw [show 18 / 2 = 3 ^ 2 from rfl, Nat.padicValNat_def, Nat.multiplicity_prime_pow]
      decide
    · by_cases h6 : v % 6 = 0
      · have h3_dvd : 3 ∣ v / 2 := by omega
        obtain ⟨m, hm⟩ := h3_dvd
        have hm_not3 : ¬ 3 ∣ m := by omega
        rw [hm, Nat.padicValNat_def, Nat.multiplicity_mul (by decide) (by omega),
          multiplicity_self (by decide), multiplicity_eq_zero_of_not_dvd hm_not3]
        simp [threeVal24, hv2_ne, h18, h6]
      · have hnot3 : ¬ 3 ∣ v / 2 := by omega
        rw [Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd hnot3]
        simp [threeVal24, hv2_ne, h18, h6]
  · have hval := padicValNat_three_two_pow_sub_one_of_odd hv_odd
    have hv2 : v % 2 = 1 := Nat.odd_iff.mp hv_odd
    rw [hval]
    simp [threeVal24, hv2]

private lemma small_search_lo :
    ∀ i : Fin 8, ∀ j : Fin 24,
      let u := i.1 + 1
      let v := j.1 + 1
      3 ^ threeVal24 v * (3 ^ u - 1) = 2 ^ twoVal15 u * (2 ^ v - 1) →
        (u = 1 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
          (u = 2 ∧ v = 2) ∨ (u = 4 ∧ v = 4) := by
  decide

private lemma small_search_hi :
    ∀ i : Fin 7, ∀ j : Fin 24,
      let u := i.1 + 9
      let v := j.1 + 1
      3 ^ threeVal24 v * (3 ^ u - 1) ≠ 2 ^ twoVal15 u * (2 ^ v - 1) := by
  decide

/-! ### 4. Main Proposition 1.1 and Corollaries -/

/-- Complete classification of solutions to $3^a + 2^b = 3^c + 2^d$ in $\mathbb{N}$ with
$c < a$ (after D. E. Iannucci, 2019). -/
theorem three_pow_add_two_pow_eq_iff_of_lt {a b c d : ℕ} (hca : c < a) :
    3 ^ a + 2 ^ b = 3 ^ c + 2 ^ d ↔
      (a = 1 ∧ b = 1 ∧ c = 0 ∧ d = 2) ∨
      (a = 2 ∧ b = 1 ∧ c = 1 ∧ d = 3) ∨
      (a = 2 ∧ b = 3 ∧ c = 0 ∧ d = 4) ∨
      (a = 3 ∧ b = 3 ∧ c = 1 ∧ d = 5) ∨
      (a = 5 ∧ b = 4 ∧ c = 1 ∧ d = 8) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hd25 : d < 25 := not_ge_25_of_three_pow_add_two_pow_eq hca h
    have hbd : b < d := lt_right_of_three_pow_add_two_pow_eq hca h
    set u : ℕ := a - c
    set v : ℕ := d - b
    have hu1 : 1 ≤ u := by omega
    have hv1 : 1 ≤ v := by omega
    have hv24 : v ≤ 24 := by omega
    have heq : 3 ^ c * (3 ^ u - 1) = 2 ^ b * (2 ^ v - 1) :=
      three_pow_mul_sub_eq_two_pow_mul_sub hca hbd h
    have hu15 : u ≤ 15 := by
      have h2b_lt : 2 ^ b * (2 ^ v - 1) < 2 ^ 24 := by
        have h2d : 2 ^ d = 2 ^ b * 2 ^ v := by rw [← pow_add, Nat.add_sub_cancel' hbd.le]
        have h1v : 1 ≤ 2 ^ v := Nat.one_le_two_pow
        have h2b_pos : 1 ≤ 2 ^ b := Nat.one_le_two_pow
        have hpow : 2 ^ d ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide) (by omega)
        rw [Nat.mul_sub_left_distrib, mul_one, ← h2d]
        omega
      have h3c_ge : 1 ≤ 3 ^ c := Nat.one_le_pow c 3 (by decide)
      have h3u_lt : 3 ^ u - 1 < 2 ^ 24 :=
        lt_of_le_of_lt (Nat.le_mul_of_pos_left _ h3c_ge) (heq ▸ h2b_lt)
      have hpow_lt : 2 ^ 24 < 3 ^ 16 := by norm_num
      by_contra! hu16
      have h3_16 : 3 ^ 16 ≤ 3 ^ u := Nat.pow_le_pow_right (by decide) hu16
      omega
    have hb_eq : b = twoVal15 u :=
      (padicValNat_two_three_pow_sub_one_eq hu1 hv1 heq).trans
        (padicValNat_two_eq_twoVal15 hu1 hu15)
    have hc_eq : c = threeVal24 v :=
      (padicValNat_three_two_pow_sub_one_eq hu1 hv1 heq).trans
        (padicValNat_three_eq_threeVal24 hv1 hv24)
    rw [hb_eq, hc_eq] at heq
    have huv : (u = 1 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
        (u = 2 ∧ v = 2) ∨ (u = 4 ∧ v = 4) := by
      let j : Fin 24 := ⟨v - 1, by omega⟩
      have hj : j.1 + 1 = v := by simp [j]; omega
      by_cases hu8 : u ≤ 8
      · let i : Fin 8 := ⟨u - 1, by omega⟩
        have hi : i.1 + 1 = u := by simp [i]; omega
        simpa only [hi, hj] using small_search_lo i j (by simpa only [hi, hj] using heq)
      · let i : Fin 7 := ⟨u - 9, by omega⟩
        have hi : i.1 + 9 = u := by simp [i]; omega
        exact absurd (by simpa only [hi, hj] using heq) (small_search_hi i j)
    have h2v1 : twoVal15 1 = 1 := by decide
    have h2v2 : twoVal15 2 = 3 := by decide
    have h2v4 : twoVal15 4 = 4 := by decide
    have h3v1 : threeVal24 1 = 0 := by decide
    have h3v2 : threeVal24 2 = 1 := by decide
    have h3v4 : threeVal24 4 = 1 := by decide
    have ha_eq : a = c + u := by omega
    have hd_eq : d = b + v := by omega
    rcases huv with ⟨hu_eq, hv_eq⟩ | ⟨hu_eq, hv_eq⟩ | ⟨hu_eq, hv_eq⟩ |
        ⟨hu_eq, hv_eq⟩ | ⟨hu_eq, hv_eq⟩
    · rw [hu_eq, h2v1] at hb_eq; rw [hv_eq, h3v1] at hc_eq
      rw [hc_eq, hu_eq] at ha_eq; rw [hb_eq, hv_eq] at hd_eq
      exact Or.inl ⟨ha_eq, hb_eq, hc_eq, hd_eq⟩
    · rw [hu_eq, h2v1] at hb_eq; rw [hv_eq, h3v2] at hc_eq
      rw [hc_eq, hu_eq] at ha_eq; rw [hb_eq, hv_eq] at hd_eq
      exact Or.inr (Or.inl ⟨ha_eq, hb_eq, hc_eq, hd_eq⟩)
    · rw [hu_eq, h2v2] at hb_eq; rw [hv_eq, h3v1] at hc_eq
      rw [hc_eq, hu_eq] at ha_eq; rw [hb_eq, hv_eq] at hd_eq
      exact Or.inr (Or.inr (Or.inl ⟨ha_eq, hb_eq, hc_eq, hd_eq⟩))
    · rw [hu_eq, h2v2] at hb_eq; rw [hv_eq, h3v2] at hc_eq
      rw [hc_eq, hu_eq] at ha_eq; rw [hb_eq, hv_eq] at hd_eq
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ha_eq, hb_eq, hc_eq, hd_eq⟩)))
    · rw [hu_eq, h2v4] at hb_eq; rw [hv_eq, h3v4] at hc_eq
      rw [hc_eq, hu_eq] at ha_eq; rw [hb_eq, hv_eq] at hd_eq
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨ha_eq, hb_eq, hc_eq, hd_eq⟩)))
  · rintro (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩) <;> norm_num

/-- Characterization of natural numbers admitting at least two distinct representations of the form
$3^a + 2^b$ ($a, b \in \mathbb{N}$): they are precisely $\{5, 11, 17, 35, 259\}$. -/
theorem exists_ne_three_pow_add_two_pow_eq_iff {k : ℕ} :
    (∃ a b c d : ℕ, (a, b) ≠ (c, d) ∧ 3 ^ a + 2 ^ b = k ∧ 3 ^ c + 2 ^ d = k) ↔
      k ∈ ({5, 11, 17, 35, 259} : Finset ℕ) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨a, b, c, d, hne, ha, hc⟩
    rcases lt_trichotomy c a with hca | rfl | hac
    · have hsol := (three_pow_add_two_pow_eq_iff_of_lt hca).mp (ha.trans hc.symm)
      rcases hsol with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
        · norm_num at ha
          simp [← ha]
    · have h2 : 2 ^ b = 2 ^ d := by omega
      have hbd : b = d := Nat.pow_right_injective (by decide : 2 ≤ 2) h2
      exact False.elim (hne (Prod.ext rfl hbd))
    · have hsol := (three_pow_add_two_pow_eq_iff_of_lt hac).mp (hc.trans ha.symm)
      rcases hsol with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
        · norm_num at ha
          simp [← ha]
  · intro hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, 1, 0, 2, by decide, by norm_num, by norm_num⟩
    · exact ⟨2, 1, 1, 3, by decide, by norm_num, by norm_num⟩
    · exact ⟨2, 3, 0, 4, by decide, by norm_num, by norm_num⟩
    · exact ⟨3, 3, 1, 5, by decide, by norm_num, by norm_num⟩
    · exact ⟨5, 4, 1, 8, by decide, by norm_num, by norm_num⟩

private lemma ncard_three_pow_add_two_pow_eq_two_of_sol {a b c d k : ℕ} (hca : c < a)
    (hsol_cases : (a = 1 ∧ b = 1 ∧ c = 0 ∧ d = 2) ∨ (a = 2 ∧ b = 1 ∧ c = 1 ∧ d = 3) ∨
      (a = 2 ∧ b = 3 ∧ c = 0 ∧ d = 4) ∨ (a = 3 ∧ b = 3 ∧ c = 1 ∧ d = 5) ∨
      (a = 5 ∧ b = 4 ∧ c = 1 ∧ d = 8))
    (ha : 3 ^ a + 2 ^ b = k) (hc : 3 ^ c + 2 ^ d = k) :
    {p : ℕ × ℕ | 3 ^ p.1 + 2 ^ p.2 = k}.ncard = 2 := by
  have hset : {p : ℕ × ℕ | 3 ^ p.1 + 2 ^ p.2 = k} = {(a, b), (c, d)} := by
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun hxy ↦ ?_, ?_⟩
    · rcases lt_trichotomy x a with hxa | rfl | hax
      · have h := (three_pow_add_two_pow_eq_iff_of_lt hxa).mp (ha.trans hxy.symm)
        rcases hsol_cases with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
            ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
          · rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
                ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;> simp_all
      · have h2 : 2 ^ y = 2 ^ b := by omega
        exact Or.inl (Prod.ext rfl (Nat.pow_right_injective (by decide : 2 ≤ 2) h2))
      · have h := (three_pow_add_two_pow_eq_iff_of_lt hax).mp (hxy.trans ha.symm)
        rcases hsol_cases with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
            ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
          · rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
                ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;> simp_all
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> assumption
  rw [hset]
  exact Set.ncard_pair (fun h ↦ by cases h; omega)

/-- Every $k \in \{5, 11, 17, 35, 259\}$ has exact representation count $2$ as $3^a + 2^b$
($a, b \in \mathbb{N}$). -/
theorem ncard_three_pow_add_two_pow_eq_two {k : ℕ}
    (hk : k ∈ ({5, 11, 17, 35, 259} : Finset ℕ)) :
    {p : ℕ × ℕ | 3 ^ p.1 + 2 ^ p.2 = k}.ncard = 2 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact ncard_three_pow_add_two_pow_eq_two_of_sol (by decide : 0 < 1)
      (Or.inl ⟨rfl, rfl, rfl, rfl⟩) (by norm_num) (by norm_num)
  · exact ncard_three_pow_add_two_pow_eq_two_of_sol (by decide : 1 < 2)
      (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)) (by norm_num) (by norm_num)
  · exact ncard_three_pow_add_two_pow_eq_two_of_sol (by decide : 0 < 2)
      (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))) (by norm_num) (by norm_num)
  · exact ncard_three_pow_add_two_pow_eq_two_of_sol (by decide : 1 < 3)
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))) (by norm_num) (by norm_num)
  · exact ncard_three_pow_add_two_pow_eq_two_of_sol (by decide : 1 < 5)
      (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)))) (by norm_num) (by norm_num)

/-- Every $k \notin \{5, 11, 17, 35, 259\}$ has at most one representation as $3^a + 2^b$
($a, b \in \mathbb{N}$). -/
theorem ncard_three_pow_add_two_pow_le_one {k : ℕ}
    (hk : k ∉ ({5, 11, 17, 35, 259} : Finset ℕ)) :
    {p : ℕ × ℕ | 3 ^ p.1 + 2 ^ p.2 = k}.ncard ≤ 1 := by
  let s : Set (ℕ × ℕ) := {p : ℕ × ℕ | 3 ^ p.1 + 2 ^ p.2 = k}
  rcases s.eq_empty_or_nonempty with hemp | ⟨p, hp⟩
  · change s.ncard ≤ 1
    rw [hemp, Set.ncard_empty]
    decide
  · have hsub : s = {p} := by
      ext q
      simp only [s, Set.mem_ofPred_eq, Set.mem_singleton_iff] at hp ⊢
      refine ⟨fun hq ↦ ?_, fun hq ↦ hq ▸ hp⟩
      by_contra hne
      exact hk (exists_ne_three_pow_add_two_pow_eq_iff.mp
        ⟨q.1, q.2, p.1, p.2, hne, hq, hp⟩)
    change s.ncard ≤ 1
    rw [hsub, Set.ncard_singleton]

/-- Upper bound $3^x - 3^y < 500$ whenever $y < x$, $w < z$, and $3^x - 3^y = 2^z - 2^w$ in
$\mathbb{N}$. -/
theorem three_pow_sub_eq_two_pow_sub_lt {x y z w : ℕ} (hyx : y < x) (hwz : w < z)
    (h : 3 ^ x - 3 ^ y = 2 ^ z - 2 ^ w) : 3 ^ x - 3 ^ y < 500 := by
  have h3 : 3 ^ y ≤ 3 ^ x := Nat.pow_le_pow_right (by decide) hyx.le
  have h2 : 2 ^ w ≤ 2 ^ z := Nat.pow_le_pow_right (by decide) hwz.le
  have heq : 3 ^ x + 2 ^ w = 3 ^ y + 2 ^ z := by omega
  rcases (three_pow_add_two_pow_eq_iff_of_lt hyx).mp heq with
      ⟨rfl, -, rfl, -⟩ | ⟨rfl, -, rfl, -⟩ | ⟨rfl, -, rfl, -⟩ |
      ⟨rfl, -, rfl, -⟩ | ⟨rfl, -, rfl, -⟩ <;> norm_num

/-- Characterization of solutions to $2^y + 3^1 = 3^m + 2^1$ in $\mathbb{N}$: the equation holds
if and only if $(y, m) = (1, 1)$ or $(y, m) = (3, 2)$ (and in particular $m < 6$). -/
theorem two_pow_add_three_pow_one_eq_iff {y m : ℕ} :
    2 ^ y + 3 ^ 1 = 3 ^ m + 2 ^ 1 ↔ (y = 1 ∧ m = 1) ∨ (y = 3 ∧ m = 2) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases lt_trichotomy m 1 with hm0 | rfl | hm1
    · have hm_eq0 : m = 0 := by omega
      subst hm_eq0
      have hpos : 0 < 2 ^ y := Nat.two_pow_pos y
      omega
    · have h2y : 2 ^ y = 2 ^ 1 := by omega
      exact Or.inl ⟨Nat.pow_right_injective (by decide : 2 ≤ 2) h2y, rfl⟩
    · have h1m : 2 ≤ m := hm1
      have hsub : 3 ^ m - 1 = 2 ^ y := by
        have h1 : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by decide)
        omega
      obtain ⟨-, rfl, rfl⟩ := (Nat.pow_sub_one_eq_two_pow_iff (by decide : 2 ≤ 3) h1m).mp hsub
      exact Or.inr ⟨rfl, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

end Papers.arxiv_2401_14125
