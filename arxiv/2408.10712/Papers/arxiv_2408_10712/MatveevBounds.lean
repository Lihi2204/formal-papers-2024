module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herbert Batte, Prosper Kaggwa, "Perrin
   numbers that are palindromic concatenations of two repdigits", arXiv:2408.10712,
   https://arxiv.org/abs/2408.10712, DOI: https://doi.org/10.5281/zenodo.13886753. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.Height.NumberField
public import Papers.arxiv_2408_10712.Defs

import PaperLib.NumberTheory.DiophantineApproximation.MatveevLaurent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2408_10712.LogBounds
import Papers.arxiv_2408_10712.Preliminaries
import TauCeti.NumberTheory.Height.NumberField

/-!
# Matveev Linear-Form Bounds for `arXiv:2408.10712`

Formalizes Section 3.2 ("The Initial Bound on $n$") of Batte and Kaggwa (`arXiv:2408.10712`),
proving inequalities (3.1), (3.3), and (3.5), nonvanishing of the three associated linear forms
in logarithms, Lemmas 3.1, 3.2, and 3.3, the iterated Matveev bound on $m$ when $\ell \le 36$,
and the unified bound $2\ell + m \le 21 \cdot 10^{30}$ (covering both $m \ge 1$ and $m = 0$).
Uses `PaperLib.Real.mul_log_sub_log_lt_of_matveev` (backed by
`PaperLib.NumberField.matveev_reducedDegree_linearForm_log`) and the Guzmán Sánchez–Luca lemma
(`lt_two_pow_mul_log_pow_of_div_log_pow_lt_nat`).
-/

namespace Papers.arxiv_2408_10712

public section

/-! ### 1. Rational Height Bound and Auxiliary Estimates -/

/-- Absolute logarithmic height bound for a positive rational ratio:
$h(a / b) \le \log(\max(a, b))$ for positive natural numbers $a, b$. -/
theorem absLogHeight₁_rat_div_le {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    NumberField.absLogHeight₁ ((a : ℝ) / (b : ℝ)) ≤ Real.log (max (a : ℝ) (b : ℝ)) := by
  let q : ℚ := (a : ℚ) / (b : ℚ)
  have hq_cast : ((q : ℚ) : ℝ) = (a : ℝ) / (b : ℝ) := by
    simp [q]
  rw [← hq_cast, NumberField.absLogHeight₁_ratCast, Rat.logHeight₁_eq_log_max]
  have hmulQ : (q.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) := by
    have h1 := Rat.num_div_den q
    have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
    have hb_ne : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
    have hqeq : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (b : ℚ) := h1
    field_simp [hden_ne, hb_ne] at hqeq
    linarith
  have hmulZ : q.num * (b : ℤ) = (a : ℤ) * (q.den : ℤ) := by
    exact_mod_cast hmulQ
  have hmulN : q.num.natAbs * b = a * q.den := by
    have habs := congrArg Int.natAbs hmulZ
    simpa [Int.natAbs_mul] using habs
  have hnum_dvd : q.num.natAbs ∣ a := by
    have hdvd : q.num.natAbs ∣ a * q.den := ⟨b, hmulN.symm⟩
    exact q.reduced.dvd_of_dvd_mul_right hdvd
  have hden_dvd : q.den ∣ b := by
    have hdvd : q.den ∣ b * q.num.natAbs := ⟨a, by linarith⟩
    exact q.reduced.symm.dvd_of_dvd_mul_right hdvd
  have hnum_le : q.num.natAbs ≤ a := Nat.le_of_dvd ha hnum_dvd
  have hden_le : q.den ≤ b := Nat.le_of_dvd hb hden_dvd
  have hmax_le : max q.num.natAbs q.den ≤ max a b := max_le_max hnum_le hden_le
  have hmax_pos : (0 : ℝ) < (max q.num.natAbs q.den : ℕ) := by
    exact_mod_cast lt_of_lt_of_le q.pos (le_max_right _ _)
  have hcast_le : ((max q.num.natAbs q.den : ℕ) : ℝ) ≤ max (a : ℝ) (b : ℝ) := by
    calc
      ((max q.num.natAbs q.den : ℕ) : ℝ) ≤ ((max a b : ℕ) : ℝ) := by exact_mod_cast hmax_le
      _ = max (a : ℝ) (b : ℝ) := by rw [Nat.cast_max]
  exact Real.log_le_log hmax_pos hcast_le

private theorem nine_mul_abs_perrinError_lt_one {n : ℕ} (hn : 700 < n) :
    9 * |perrinError n| < 1 := by
  have herr := abs_perrinError_lt n
  have hpow : (27 : ℝ) < plasticAlpha ^ ((n : ℝ) / 2) := by
    have h132 : (1.32 : ℝ) < plasticAlpha := plasticAlpha_gt_132
    have h15 : (15 : ℝ) ≤ (n : ℝ) / 2 := by
      have hnR : (701 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    calc
      (27 : ℝ) < (1.32 : ℝ) ^ (15 : ℕ) := by norm_num
      _ ≤ plasticAlpha ^ (15 : ℕ) := pow_le_pow_left₀ (by norm_num) h132.le 15
      _ = plasticAlpha ^ (15 : ℝ) := (Real.rpow_natCast plasticAlpha 15).symm
      _ ≤ plasticAlpha ^ ((n : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_le one_lt_plasticAlpha.le h15
  have hden_pos : 0 < plasticAlpha ^ ((n : ℝ) / 2) :=
    Real.rpow_pos_of_pos plasticAlpha_pos _
  have h27 : 27 / plasticAlpha ^ ((n : ℝ) / 2) < 1 := by
    rw [div_lt_one hden_pos]
    exact hpow
  linarith [show 9 * |perrinError n| < 9 * (3 / plasticAlpha ^ ((n : ℝ) / 2)) by linarith,
    show 9 * (3 / plasticAlpha ^ ((n : ℝ) / 2)) = 27 / plasticAlpha ^ ((n : ℝ) / 2) by ring]

private theorem two_mul_add_lt_n_of_eq {n d₁ d₂ l m : ℕ}
    (hd₁ : 1 ≤ d₁) (hd₁9 : d₁ ≤ 9) (hd₂9 : d₂ ≤ 9) (hl : 1 ≤ l)
    (heq : perrin n = palindromicRepdigitConcat d₁ d₂ l m) : 2 * l + m < n := by
  have hn2 : 2 ≤ n := two_le_of_perrin_eq_palindromic hd₁ hd₁9 hd₂9 hl heq
  have hlow_nat : 10 ^ (2 * l + m - 1) ≤ perrin n := by
    rw [heq]
    exact (pow_le_palindromicRepdigitConcat_lt hd₁ hd₁9 hd₂9 hl).1
  have hlow : (10 : ℝ) ^ (2 * l + m - 1) ≤ (perrin n : ℝ) := by exact_mod_cast hlow_nat
  have hup : (perrin n : ℝ) ≤ plasticAlpha ^ (n + 1) := (perrin_bounds_of_two_le hn2).2
  have hexp : n + 1 ≤ 3 * (n - 1) := by omega
  have hpow1 : plasticAlpha ^ (n + 1) ≤ (plasticAlpha ^ 3) ^ (n - 1) := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ one_lt_plasticAlpha.le hexp
  have ha3_lt : plasticAlpha ^ 3 < 10 := by
    linarith [plasticAlpha_cube_eq, plasticAlpha_lt_133]
  have hpow2 : (plasticAlpha ^ 3) ^ (n - 1) < (10 : ℝ) ^ (n - 1) :=
    pow_lt_pow_left₀ ha3_lt (pow_nonneg plasticAlpha_pos.le 3) (by omega)
  have h10_lt : (10 : ℝ) ^ (2 * l + m - 1) < (10 : ℝ) ^ (n - 1) := by linarith
  by_contra hge
  have hle : n - 1 ≤ 2 * l + m - 1 := by omega
  have hrev : (10 : ℝ) ^ (n - 1) ≤ (10 : ℝ) ^ (2 * l + m - 1) :=
    pow_le_pow_right₀ (by norm_num) hle
  linarith

private theorem log_gt_65_of_gt_700 {n : ℕ} (hn : 700 < n) : (6.5 : ℝ) < Real.log (n : ℝ) := by
  have hn_ge : (701 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hcube : (3 : ℝ) * (10 : ℝ) ^ (8 : ℕ) < (701 : ℝ) ^ (3 : ℕ) := by norm_num
  have hlog_lt := Real.log_lt_log (by positivity) hcube
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow] at hlog_lt
  have hlog_le : Real.log (701 : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) hn_ge
  have h3 := log_3_bounds
  have h10 := log_10_bounds
  push_cast at hlog_lt
  linarith

private theorem three_rpow_four_point_five_lt : (3 : ℝ) ^ (4.5 : ℝ) < 140.3001 := by
  have hsq : Real.sqrt 3 < 1.7321 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hsplit : (3 : ℝ) ^ (4.5 : ℝ) = (3 : ℝ) ^ (4 : ℕ) * Real.sqrt 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (3 : ℝ) 4,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
    norm_num
  rw [hsplit]
  norm_num at hsq ⊢
  linarith

private theorem matveev_plasticField_bound
    {r : ℚ} {b₂ b₃ : ℤ} {B A₁ C ρ x : ℝ}
    (hr : 0 < (r : ℝ)) (hB : 1 ≤ B)
    (hb1 : |(1 : ℝ)| ≤ B) (hb2 : |(b₂ : ℝ)| ≤ B) (hb3 : |(b₃ : ℝ)| ≤ B)
    (hA1 : max (3 * NumberField.absLogHeight₁ (r : ℝ)) (max |Real.log (r : ℝ)| 0.16) ≤ A₁)
    (hΛ : (r : ℝ) * plasticAlpha ^ b₂ * (10 : ℝ) ^ b₃ - 1 ≠ 0)
    (hC : 0 < C) (hρ : 0 < ρ)
    (hub : |(r : ℝ) * plasticAlpha ^ b₂ * (10 : ℝ) ^ b₃ - 1| ≤ C * ρ ^ (-x)) :
    x * Real.log ρ - Real.log C < 5.26e12 * (1 + Real.log B) * A₁ := by
  let γ0 : plasticField := algebraMap ℚ plasticField r
  let γ1 : plasticField := ⟨plasticAlpha, plasticAlpha_mem_plasticField⟩
  let γ2 : plasticField := algebraMap ℚ plasticField 10
  let γ : Fin 3 → plasticField := ![γ0, γ1, γ2]
  let b : Fin 3 → ℤ := ![1, b₂, b₃]
  let A : Fin 3 → ℝ := ![A₁, Real.log plasticAlpha, 3 * Real.log 10]
  have hγ0_coe : (γ 0 : ℝ) = (r : ℝ) := by
    change (algebraMap ℚ plasticField r : ℝ) = (r : ℝ)
    simp
  have hγ1_coe : (γ 1 : ℝ) = plasticAlpha := rfl
  have hγ2_coe : (γ 2 : ℝ) = 10 := by
    change plasticField.val (algebraMap ℚ plasticField 10) = 10
    rw [AlgHom.commutes]
    norm_num
  have hb0_val : b 0 = 1 := rfl
  have hb1_val : b 1 = b₂ := rfl
  have hb2_val : b 2 = b₃ := rfl
  have hA0_val : A 0 = A₁ := rfl
  have hA1_val : A 1 = Real.log plasticAlpha := rfl
  have hA2_val : A 2 = 3 * Real.log 10 := rfl
  have hform : PaperLib.Real.mulLinearFormSubOne b (fun i ↦ (γ i : ℝ)) =
      (r : ℝ) * plasticAlpha ^ b₂ * (10 : ℝ) ^ b₃ - 1 := by
    rw [PaperLib.Real.mulLinearFormSubOne_def, Fin.prod_univ_three, hγ0_coe, hγ1_coe, hγ2_coe,
      hb0_val, hb1_val, hb2_val, zpow_one]
  have hγ_pos : ∀ i : Fin 3, 0 < (γ i : ℝ) := by
    intro i
    fin_cases i
    · change 0 < (γ 0 : ℝ); rw [hγ0_coe]; exact hr
    · change 0 < (γ 1 : ℝ); rw [hγ1_coe]; exact plasticAlpha_pos
    · change 0 < (γ 2 : ℝ); rw [hγ2_coe]; norm_num
  have hB_all : ∀ i : Fin 3, |(b i : ℝ)| ≤ B := by
    intro i
    fin_cases i
    · change |(b 0 : ℝ)| ≤ B; rw [hb0_val]; push_cast; exact hb1
    · change |(b 1 : ℝ)| ≤ B; rw [hb1_val]; exact hb2
    · change |(b 2 : ℝ)| ≤ B; rw [hb2_val]; exact hb3
  have hA_all : ∀ i : Fin 3,
      max ((Module.finrank ℚ plasticField : ℝ) * NumberField.absLogHeight₁ (γ i : ℝ))
        (max |Real.log (γ i : ℝ)| 0.16) ≤ A i := by
    intro i
    rw [finrank_plasticField]
    fin_cases i
    · change max ((3 : ℕ) * NumberField.absLogHeight₁ (γ 0 : ℝ))
        (max |Real.log (γ 0 : ℝ)| 0.16) ≤ A 0
      rw [hγ0_coe, hA0_val]
      push_cast
      exact hA1
    · change max ((3 : ℕ) * NumberField.absLogHeight₁ (γ 1 : ℝ))
        (max |Real.log (γ 1 : ℝ)| 0.16) ≤ A 1
      rw [hγ1_coe, hA1_val, absLogHeight₁_plasticAlpha]
      have hlogα := log_plasticAlpha_bounds
      have hmul : ((3 : ℕ) : ℝ) * (Real.log plasticAlpha / 3) = Real.log plasticAlpha := by
        push_cast; ring
      rw [hmul, abs_of_pos (by linarith [hlogα.1])]
      exact max_le le_rfl (max_le le_rfl (by linarith [hlogα.1]))
    · change max ((3 : ℕ) * NumberField.absLogHeight₁ (γ 2 : ℝ))
        (max |Real.log (γ 2 : ℝ)| 0.16) ≤ A 2
      rw [hγ2_coe, hA2_val]
      have h10 : NumberField.absLogHeight₁ (10 : ℝ) = Real.log 10 := by
        simpa using NumberField.absLogHeight₁_natCast (F := ℝ) 10
      have hlog10 := log_10_bounds
      rw [h10, abs_of_pos (by linarith [hlog10.1])]
      push_cast
      exact max_le le_rfl (max_le (by linarith [hlog10.1]) (by linarith [hlog10.1]))
  have hmat := PaperLib.Real.mul_log_sub_log_lt_of_matveev plasticField hγ_pos (hform.symm ▸ hΛ)
    hB_all hA_all hC hρ (hform.symm ▸ hub)
  rw [finrank_plasticField, PaperLib.Real.matveevLowerBoundRHS_def, Fin.prod_univ_three,
    hA0_val, hA1_val, hA2_val] at hmat
  have h3pow := three_rpow_four_point_five_lt
  have hlog3 := log_3_bounds
  have hlogα := log_plasticAlpha_bounds
  have hlog10 := log_10_bounds
  have h1logB_pos : 0 < 1 + Real.log B := by
    have : 0 ≤ Real.log B := Real.log_nonneg hB
    linarith
  have hA1_pos : 0 < A₁ := by
    have h16 : (0.16 : ℝ) ≤ A₁ :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hA1
    linarith
  have hconst :
      1.4 * (30 : ℝ) ^ (3 + 3) * (3 : ℝ) ^ (4.5 : ℝ) * ((3 : ℕ) : ℝ) ^ 2 *
          (1 + Real.log (3 : ℕ)) * (Real.log plasticAlpha * (3 * Real.log 10)) < 5.26e12 := by
    have h1 : 0 < 1.4 * (30 : ℝ) ^ (3 + 3) := by positivity
    have h2 : 0 < (3 : ℝ) ^ (4.5 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    have h3 : 0 < ((3 : ℕ) : ℝ) ^ 2 := by positivity
    have h4 : 0 < 1 + Real.log (3 : ℕ) := by push_cast; linarith [hlog3.1]
    have h5 : 0 < Real.log plasticAlpha := by linarith [hlogα.1]
    have h6 : 0 < 3 * Real.log 10 := by linarith [hlog10.1]
    have hp1 : 1.4 * (30 : ℝ) ^ (3 + 3) * (3 : ℝ) ^ (4.5 : ℝ) * ((3 : ℕ) : ℝ) ^ 2 <
        1.4 * (30 : ℝ) ^ 6 * 140.3001 * 9 := by
      push_cast
      nlinarith
    have hp2 : (1 + Real.log (3 : ℕ)) * (Real.log plasticAlpha * (3 * Real.log 10)) <
        (1 + 1.0987) * (0.2813 * (3 * 2.3026)) := by
      push_cast
      have hm1 : Real.log plasticAlpha * (3 * Real.log 10) < 0.2813 * (3 * 2.3026) :=
        mul_lt_mul'' hlogα.2 (by linarith [hlog10.2]) h5.le h6.le
      exact mul_lt_mul'' (by linarith [hlog3.2]) hm1 h4.le (mul_nonneg h5.le h6.le)
    have hprod := mul_lt_mul'' hp1 hp2 (by positivity) (by positivity)
    linarith [hprod, show 1.4 * (30 : ℝ) ^ 6 * 140.3001 * 9 *
      ((1 + 1.0987) * (0.2813 * (3 * 2.3026))) < 5.26e12 by norm_num]
  have hmul_lt :
      1.4 * (30 : ℝ) ^ (3 + 3) * (3 : ℝ) ^ (4.5 : ℝ) * ((3 : ℕ) : ℝ) ^ 2 *
          (1 + Real.log (3 : ℕ)) * (1 + Real.log B) *
          (A₁ * Real.log plasticAlpha * (3 * Real.log 10)) <
        5.26e12 * (1 + Real.log B) * A₁ := by
    have hre :
        1.4 * (30 : ℝ) ^ (3 + 3) * (3 : ℝ) ^ (4.5 : ℝ) * ((3 : ℕ) : ℝ) ^ 2 *
            (1 + Real.log (3 : ℕ)) * (1 + Real.log B) *
            (A₁ * Real.log plasticAlpha * (3 * Real.log 10)) =
          (1.4 * (30 : ℝ) ^ (3 + 3) * (3 : ℝ) ^ (4.5 : ℝ) * ((3 : ℕ) : ℝ) ^ 2 *
            (1 + Real.log (3 : ℕ)) * (Real.log plasticAlpha * (3 * Real.log 10))) *
            ((1 + Real.log B) * A₁) := by ring
    rw [hre, show 5.26e12 * (1 + Real.log B) * A₁ = 5.26e12 * ((1 + Real.log B) * A₁) by ring]
    exact mul_lt_mul_of_pos_right hconst (mul_pos h1logB_pos hA1_pos)
  exact lt_trans hmat hmul_lt

/-! ### 2. Inequality (3.1) and Lemma 3.1 -/

/-- First linear-form approximation bound (valid for all $m \ge 0$):
$\left\lvert \frac{9}{d_1} \alpha^n 10^{-2\ell - m} - 1 \right\rvert < 28 \cdot 10^{-\ell}$. -/
theorem gamma_ineq_3_1 {n d₁ d₂ l m : ℕ}
    (hd₁ : 1 ≤ d₁) (hd₁9 : d₁ ≤ 9) (hd₂9 : d₂ ≤ 9) (hl : 1 ≤ l)
    (heq : perrin n = palindromicRepdigitConcat d₁ d₂ l m) (hn : 700 < n) :
    |(9 / (d₁ : ℝ)) * plasticAlpha ^ (n : ℤ) * (10 : ℝ) ^ (-(2 * l + m : ℤ)) - 1| <
      28 * (10 : ℝ) ^ (-(l : ℤ)) := by
  have hd₁_pos : (0 : ℝ) < (d₁ : ℝ) := by exact_mod_cast hd₁
  have hd₁_ge1 : (1 : ℝ) ≤ (d₁ : ℝ) := by exact_mod_cast hd₁
  have hd₁_le9 : (d₁ : ℝ) ≤ 9 := by exact_mod_cast hd₁9
  have hd₂_le9 : (d₂ : ℝ) ≤ 9 := by exact_mod_cast hd₂9
  have hd₂_nonneg : (0 : ℝ) ≤ (d₂ : ℝ) := Nat.cast_nonneg d₂
  have hdiff_abs : |(d₁ : ℝ) - (d₂ : ℝ)| ≤ 9 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hreal : (perrin n : ℝ) =
      ((d₁ : ℝ) * (10 : ℝ) ^ (2 * l + m) - ((d₁ : ℝ) - (d₂ : ℝ)) * (10 : ℝ) ^ (l + m) +
        ((d₁ : ℝ) - (d₂ : ℝ)) * (10 : ℝ) ^ l - (d₁ : ℝ)) / 9 := by
    rw [heq]
    exact palindromicRepdigitConcat_real d₁ d₂ l m
  have hmain : 9 * plasticAlpha ^ n - (d₁ : ℝ) * (10 : ℝ) ^ (2 * l + m) =
      -9 * perrinError n - ((d₁ : ℝ) - (d₂ : ℝ)) * (10 : ℝ) ^ (l + m) +
        ((d₁ : ℝ) - (d₂ : ℝ)) * (10 : ℝ) ^ l - (d₁ : ℝ) := by
    rw [perrinError_def]
    linarith
  have h10lm_ge10 : (10 : ℝ) ≤ (10 : ℝ) ^ (l + m) := by
    calc
      (10 : ℝ) = (10 : ℝ) ^ (1 : ℕ) := (pow_one 10).symm
      _ ≤ (10 : ℝ) ^ (l + m) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h10l_le : (10 : ℝ) ^ l ≤ (10 : ℝ) ^ (l + m) :=
    pow_le_pow_right₀ (by norm_num) (Nat.le_add_right l m)
  have herr : 9 * |perrinError n| < 1 := nine_mul_abs_perrinError_lt_one hn
  have hnum_lt : |9 * plasticAlpha ^ n - (d₁ : ℝ) * (10 : ℝ) ^ (2 * l + m)| <
      28 * (10 : ℝ) ^ (l + m) := by
    rw [hmain]
    have h1 : |-9 * perrinError n| < 1 := by
      rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 9)]
      exact herr
    have h2 : |-(((d₁ : ℝ) - (d₂ : ℝ)) * (10 : ℝ) ^ (l + m))| ≤ 9 * (10 : ℝ) ^ (l + m) := by
      rw [abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (10 : ℝ) ^ (l + m))]
      exact mul_le_mul_of_nonneg_right hdiff_abs (by positivity)
    have h3 : |((d₁ : ℝ) - (d₂ : ℝ)) * (10 : ℝ) ^ l| ≤ 9 * (10 : ℝ) ^ (l + m) := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (10 : ℝ) ^ l)]
      exact (mul_le_mul_of_nonneg_right hdiff_abs (by positivity)).trans
        (mul_le_mul_of_nonneg_left h10l_le (by norm_num))
    have h4 : |-(d₁ : ℝ)| ≤ (10 : ℝ) ^ (l + m) := by
      rw [abs_neg, abs_of_pos hd₁_pos]
      linarith
    have htri : |-9 * perrinError n - ((d₁ : ℝ) - (d₂ : ℝ)) * (10 : ℝ) ^ (l + m) +
          ((d₁ : ℝ) - (d₂ : ℝ)) * (10 : ℝ) ^ l - (d₁ : ℝ)| ≤
        |-9 * perrinError n| + |-(((d₁ : ℝ) - (d₂ : ℝ)) * (10 : ℝ) ^ (l + m))| +
          |((d₁ : ℝ) - (d₂ : ℝ)) * (10 : ℝ) ^ l| + |-(d₁ : ℝ)| := by
      have hre : -9 * perrinError n - ((d₁ : ℝ) - (d₂ : ℝ)) * (10 : ℝ) ^ (l + m) +
            ((d₁ : ℝ) - (d₂ : ℝ)) * (10 : ℝ) ^ l - (d₁ : ℝ) =
          ((-9 * perrinError n + -(((d₁ : ℝ) - (d₂ : ℝ)) * (10 : ℝ) ^ (l + m))) +
            ((d₁ : ℝ) - (d₂ : ℝ)) * (10 : ℝ) ^ l) + (-(d₁ : ℝ)) := by ring
      rw [hre]
      exact (abs_add_le _ _).trans
        (add_le_add_left ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)) _)
    linarith
  have hden_pos : 0 < (d₁ : ℝ) * (10 : ℝ) ^ (2 * l + m) := by positivity
  have hdiv_eq :
      |(9 / (d₁ : ℝ)) * plasticAlpha ^ (n : ℤ) * (10 : ℝ) ^ (-(2 * l + m : ℤ)) - 1| =
        |9 * plasticAlpha ^ n - (d₁ : ℝ) * (10 : ℝ) ^ (2 * l + m)| /
          ((d₁ : ℝ) * (10 : ℝ) ^ (2 * l + m)) := by
    have h1 : |9 * plasticAlpha ^ n - (d₁ : ℝ) * (10 : ℝ) ^ (2 * l + m)| /
          ((d₁ : ℝ) * (10 : ℝ) ^ (2 * l + m)) =
        |(9 * plasticAlpha ^ n - (d₁ : ℝ) * (10 : ℝ) ^ (2 * l + m)) /
          ((d₁ : ℝ) * (10 : ℝ) ^ (2 * l + m))| := by
      rw [abs_div, abs_of_pos hden_pos]
    rw [h1]
    congr 1
    rw [zpow_natCast, zpow_neg, show (2 * l + m : ℤ) = ((2 * l + m : ℕ) : ℤ) by push_cast; rfl,
      zpow_natCast]
    field_simp [hd₁_pos.ne', (show (10 : ℝ) ^ (2 * l + m) ≠ 0 by positivity)]
  have hpow_ratio : (10 : ℝ) ^ (l + m) / (10 : ℝ) ^ (2 * l + m) = (10 : ℝ) ^ (-(l : ℤ)) := by
    rw [zpow_neg, zpow_natCast,
      show (10 : ℝ) ^ (2 * l + m) = (10 : ℝ) ^ (l + m) * (10 : ℝ) ^ l by
        rw [← pow_add]; congr 1; omega]
    have hne1 : (10 : ℝ) ^ (l + m) ≠ 0 := by positivity
    rw [div_mul_eq_div_div, div_self hne1, one_div]
  rw [hdiv_eq]
  calc
    |9 * plasticAlpha ^ n - (d₁ : ℝ) * (10 : ℝ) ^ (2 * l + m)| /
        ((d₁ : ℝ) * (10 : ℝ) ^ (2 * l + m))
      < (28 * (10 : ℝ) ^ (l + m)) / ((d₁ : ℝ) * (10 : ℝ) ^ (2 * l + m)) :=
        div_lt_div_of_pos_right hnum_lt hden_pos
    _ ≤ (28 * (10 : ℝ) ^ (l + m)) / ((1 : ℝ) * (10 : ℝ) ^ (2 * l + m)) := by
        exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_right hd₁_ge1 (by positivity))
    _ = 28 * (10 : ℝ) ^ (-(l : ℤ)) := by
        rw [one_mul, mul_div_assoc, hpow_ratio]

/-- Nonvanishing of $\Gamma = \frac{9}{d_1} \alpha^n 10^{-2\ell - m} - 1$ for $d_1 \ge 1$ and
$n \ge 1$. -/
theorem gamma_ne_zero {n d₁ l m : ℕ} (hd₁ : 1 ≤ d₁) (hn : 1 ≤ n) :
    (9 / (d₁ : ℝ)) * plasticAlpha ^ (n : ℤ) * (10 : ℝ) ^ (-(2 * l + m : ℤ)) - 1 ≠ 0 := by
  intro hzero
  have hd₁_ne : (d₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow_ne : (10 : ℝ) ^ (2 * l + m) ≠ 0 := by positivity
  have hrat : plasticAlpha ^ n = (((d₁ : ℚ) * (10 : ℚ) ^ (2 * l + m) / 9 : ℚ) : ℝ) := by
    rw [zpow_natCast, zpow_neg, show (2 * l + m : ℤ) = ((2 * l + m : ℕ) : ℤ) by push_cast; rfl,
      zpow_natCast] at hzero
    push_cast
    field_simp [hd₁_ne, hpow_ne] at hzero ⊢
    linarith
  exact plasticAlpha_pow_ne_rat hn _ hrat

/-- Upper bound on the outer repdigit block length (extended to all $m \ge 0$):
if $P_n = \overline{d_1^\ell d_2^m d_1^\ell}$ with $n > 700$, then
$\ell < 4.1 \cdot 10^{13} \log n$. -/
theorem lemma_lbound_of_eq {n d₁ d₂ l m : ℕ}
    (hd₁ : 1 ≤ d₁) (hd₁9 : d₁ ≤ 9) (hd₂9 : d₂ ≤ 9) (hl : 1 ≤ l)
    (heq : perrin n = palindromicRepdigitConcat d₁ d₂ l m) (hn : 700 < n) :
    (l : ℝ) < 4.1e13 * Real.log (n : ℝ) := by
  have hd₁_pos : 0 < d₁ := by omega
  have hd₁_posR : (0 : ℝ) < (d₁ : ℝ) := by exact_mod_cast hd₁_pos
  have hd₁_ge1 : (1 : ℝ) ≤ (d₁ : ℝ) := by exact_mod_cast hd₁
  have hd₁_le9 : (d₁ : ℝ) ≤ 9 := by exact_mod_cast hd₁9
  have h2lm_lt : 2 * l + m < n := two_mul_add_lt_n_of_eq hd₁ hd₁9 hd₂9 hl heq
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hlogn_gt : (6.5 : ℝ) < Real.log (n : ℝ) := log_gt_65_of_gt_700 hn
  have hlog9 := log_9_bounds
  have hlog10 := log_10_bounds
  have hlog3 := log_3_bounds
  let r : ℚ := 9 / (d₁ : ℚ)
  have hr_cast : (r : ℝ) = 9 / (d₁ : ℝ) := by simp [r]
  have hr_pos : 0 < (r : ℝ) := by rw [hr_cast]; positivity
  have hA1 : max (3 * NumberField.absLogHeight₁ (r : ℝ)) (max |Real.log (r : ℝ)| 0.16) ≤ 15 := by
    rw [hr_cast]
    have hht : NumberField.absLogHeight₁ ((9 : ℝ) / (d₁ : ℝ)) ≤ Real.log 9 := by
      have h := absLogHeight₁_rat_div_le (a := 9) (b := d₁) (by decide) hd₁_pos
      simpa [max_eq_left hd₁_le9] using h
    have hlog_ge : 0 ≤ Real.log (9 / (d₁ : ℝ)) := by
      apply Real.log_nonneg
      rw [one_le_div hd₁_posR]
      exact hd₁_le9
    have hlog_le : Real.log (9 / (d₁ : ℝ)) ≤ Real.log 9 := by
      apply Real.log_le_log (by positivity)
      rw [div_le_iff₀ hd₁_posR]
      nlinarith
    rw [abs_of_nonneg hlog_ge]
    exact max_le (by linarith [hht, hlog9.2])
      (max_le (by linarith [hlog_le, hlog9.2]) (by norm_num))
  have hineq := gamma_ineq_3_1 hd₁ hd₁9 hd₂9 hl heq hn
  have hub : |(r : ℝ) * plasticAlpha ^ (n : ℤ) * (10 : ℝ) ^ (-(2 * l + m : ℤ)) - 1| ≤
      28 * (10 : ℝ) ^ (-(l : ℝ)) := by
    rw [hr_cast]
    have hrp : (10 : ℝ) ^ (-(l : ℝ)) = (10 : ℝ) ^ (-(l : ℤ)) := by
      rw [show -(l : ℝ) = ((-(l : ℤ) : ℤ) : ℝ) by push_cast; rfl, Real.rpow_intCast]
    rw [hrp]
    exact hineq.le
  have hne : (r : ℝ) * plasticAlpha ^ (n : ℤ) * (10 : ℝ) ^ (-(2 * l + m : ℤ)) - 1 ≠ 0 := by
    rw [hr_cast]
    exact gamma_ne_zero hd₁ (by omega)
  have hb3 : |((-(2 * l + m : ℤ) : ℤ) : ℝ)| ≤ (n : ℝ) := by
    push_cast
    rw [abs_neg, abs_of_nonneg (by positivity)]
    exact_mod_cast h2lm_lt.le
  have hmat := matveev_plasticField_bound (r := r) (b₂ := (n : ℤ)) (b₃ := -(2 * l + m : ℤ))
    (B := (n : ℝ)) (A₁ := 15) (C := 28) (ρ := 10) (x := (l : ℝ))
    hr_pos hn_ge1 (by rw [abs_one]; exact hn_ge1)
    (by push_cast; rw [abs_of_nonneg (Nat.cast_nonneg n)]) hb3 hA1 hne
    (by norm_num) (by norm_num) hub
  have hlog28 : Real.log 28 < 3.41 := by
    have hlt : Real.log (28 : ℝ) < Real.log (3 * 10) := Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_mul (by norm_num) (by norm_num)] at hlt
    linarith [hlog3.2, hlog10.2]
  have h1logn : 1 + Real.log (n : ℝ) < 1.154 * Real.log (n : ℝ) := by linarith
  have hl_nonneg : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
  nlinarith [hmat, hlog28, h1logn, hlog10.1, hlogn_gt, hl_nonneg]

/-- Upper bound on the outer repdigit block length: for any solution with $n > 700$,
$\ell < 4.1 \cdot 10^{13} \log n$. -/
theorem lemma_lbound {n d₁ d₂ l m : ℕ}
    (hsol : IsPerrinSolution n d₁ d₂ l m) (hn : 700 < n) :
    (l : ℝ) < 4.1e13 * Real.log (n : ℝ) := by
  rcases (isPerrinSolution_iff.mp hsol) with ⟨hd₁, hd₁9, hd₂9, hl, _, heq⟩
  exact lemma_lbound_of_eq hd₁ hd₁9 hd₂9 hl heq hn

/-! ### 3. Inequality (3.3), Lemma 3.2, and Iterated Bound for $\ell \le 36$ -/

private theorem denom1_nat_eq (d₁ d₂ l : ℕ) :
    ((d₁ * (10 ^ l - 1) + d₂ : ℕ) : ℝ) = (d₁ : ℝ) * (10 : ℝ) ^ l - ((d₁ : ℝ) - (d₂ : ℝ)) := by
  have hpow : 1 ≤ 10 ^ l := Nat.one_le_pow l 10 (by decide)
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hpow]
  push_cast
  ring

private theorem denom1_bounds {d₁ d₂ l : ℕ} (hd₁ : 1 ≤ d₁) (hd₁9 : d₁ ≤ 9) (hd₂9 : d₂ ≤ 9)
    (hl : 1 ≤ l) :
    9 ≤ d₁ * (10 ^ l - 1) + d₂ ∧ d₁ * (10 ^ l - 1) + d₂ ≤ 9 * 10 ^ l := by
  have h10l : 10 ≤ 10 ^ l := by
    calc
      10 = 10 ^ 1 := (pow_one 10).symm
      _ ≤ 10 ^ l := Nat.pow_le_pow_right (by decide) hl
  constructor
  · have h1 : 9 ≤ d₁ * (10 ^ l - 1) := by
      calc
        9 = 1 * 9 := by decide
        _ ≤ d₁ * (10 ^ l - 1) := Nat.mul_le_mul hd₁ (by omega)
    omega
  · have h1 : d₁ * (10 ^ l - 1) ≤ 9 * (10 ^ l - 1) := Nat.mul_le_mul_right _ hd₁9
    omega

/-- Second linear-form approximation bound:
$\left\lvert \frac{9}{d_1 \cdot 10^\ell - (d_1 - d_2)} \alpha^n 10^{-\ell - m} - 1 \right\rvert
< 19 \cdot 10^{-m}$. -/
theorem gamma1_ineq_3_3 {n d₁ d₂ l m : ℕ}
    (hsol : IsPerrinSolution n d₁ d₂ l m) (hn : 700 < n) :
    |(9 / ((d₁ : ℝ) * (10 : ℝ) ^ l - ((d₁ : ℝ) - (d₂ : ℝ)))) *
        plasticAlpha ^ (n : ℤ) * (10 : ℝ) ^ (-(l + m : ℤ)) - 1| <
      19 * (10 : ℝ) ^ (-(m : ℤ)) := by
  rcases (isPerrinSolution_iff.mp hsol) with ⟨hd₁, hd₁9, hd₂9, hl, _, heq⟩
  have hd₁_pos : (0 : ℝ) < (d₁ : ℝ) := by exact_mod_cast hd₁
  have hd₁_le9 : (d₁ : ℝ) ≤ 9 := by exact_mod_cast hd₁9
  have hd₂_le9 : (d₂ : ℝ) ≤ 9 := by exact_mod_cast hd₂9
  have hd₂_nonneg : (0 : ℝ) ≤ (d₂ : ℝ) := Nat.cast_nonneg d₂
  have hdiff_abs : |(d₁ : ℝ) - (d₂ : ℝ)| ≤ 9 := abs_le.mpr ⟨by linarith, by linarith⟩
  let K : ℝ := (d₁ : ℝ) * (10 : ℝ) ^ l - ((d₁ : ℝ) - (d₂ : ℝ))
  have hK_ge9 : (9 : ℝ) ≤ K := by
    have h := (denom1_bounds hd₁ hd₁9 hd₂9 hl).1
    have hR : (9 : ℝ) ≤ ((d₁ * (10 ^ l - 1) + d₂ : ℕ) : ℝ) := by exact_mod_cast h
    rwa [denom1_nat_eq] at hR
  have hK_pos : 0 < K := by linarith
  have hreal : (perrin n : ℝ) =
      ((d₁ : ℝ) * (10 : ℝ) ^ (2 * l + m) - ((d₁ : ℝ) - (d₂ : ℝ)) * (10 : ℝ) ^ (l + m) +
        ((d₁ : ℝ) - (d₂ : ℝ)) * (10 : ℝ) ^ l - (d₁ : ℝ)) / 9 := by
    rw [heq]
    exact palindromicRepdigitConcat_real d₁ d₂ l m
  have hpow_split : (10 : ℝ) ^ (2 * l + m) = (10 : ℝ) ^ l * (10 : ℝ) ^ (l + m) := by
    rw [← pow_add]
    congr 1
    omega
  have hmain : 9 * plasticAlpha ^ n - K * (10 : ℝ) ^ (l + m) =
      -9 * perrinError n + ((d₁ : ℝ) - (d₂ : ℝ)) * (10 : ℝ) ^ l - (d₁ : ℝ) := by
    have h9 : 9 * plasticAlpha ^ n =
        (d₁ : ℝ) * (10 : ℝ) ^ (2 * l + m) - ((d₁ : ℝ) - (d₂ : ℝ)) * (10 : ℝ) ^ (l + m) +
          ((d₁ : ℝ) - (d₂ : ℝ)) * (10 : ℝ) ^ l - (d₁ : ℝ) - 9 * perrinError n := by
      rw [perrinError_def]
      linarith
    rw [h9, hpow_split]
    dsimp only [K]
    ring
  have h10l_ge1 : (1 : ℝ) ≤ (10 : ℝ) ^ l := one_le_pow₀ (by norm_num)
  have herr : 9 * |perrinError n| < 1 := nine_mul_abs_perrinError_lt_one hn
  have hnum_lt : |9 * plasticAlpha ^ n - K * (10 : ℝ) ^ (l + m)| < 19 * (10 : ℝ) ^ l := by
    rw [hmain]
    have h1 : |-9 * perrinError n| < 1 := by
      rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 9)]
      exact herr
    have h2 : |((d₁ : ℝ) - (d₂ : ℝ)) * (10 : ℝ) ^ l| ≤ 9 * (10 : ℝ) ^ l := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (10 : ℝ) ^ l)]
      exact mul_le_mul_of_nonneg_right hdiff_abs (by positivity)
    have h3 : |-(d₁ : ℝ)| ≤ 9 * (10 : ℝ) ^ l := by
      rw [abs_neg, abs_of_pos hd₁_pos]
      nlinarith
    have htri : |-9 * perrinError n + ((d₁ : ℝ) - (d₂ : ℝ)) * (10 : ℝ) ^ l - (d₁ : ℝ)| ≤
        |-9 * perrinError n| + |((d₁ : ℝ) - (d₂ : ℝ)) * (10 : ℝ) ^ l| + |-(d₁ : ℝ)| := by
      have hre : -9 * perrinError n + ((d₁ : ℝ) - (d₂ : ℝ)) * (10 : ℝ) ^ l - (d₁ : ℝ) =
          (-9 * perrinError n + ((d₁ : ℝ) - (d₂ : ℝ)) * (10 : ℝ) ^ l) + (-(d₁ : ℝ)) := by ring
      rw [hre]
      exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    linarith
  have hden_pos : 0 < K * (10 : ℝ) ^ (l + m) := by positivity
  have hdiv_eq :
      |(9 / K) * plasticAlpha ^ (n : ℤ) * (10 : ℝ) ^ (-(l + m : ℤ)) - 1| =
        |9 * plasticAlpha ^ n - K * (10 : ℝ) ^ (l + m)| / (K * (10 : ℝ) ^ (l + m)) := by
    have h1 : |9 * plasticAlpha ^ n - K * (10 : ℝ) ^ (l + m)| / (K * (10 : ℝ) ^ (l + m)) =
        |(9 * plasticAlpha ^ n - K * (10 : ℝ) ^ (l + m)) / (K * (10 : ℝ) ^ (l + m))| := by
      rw [abs_div, abs_of_pos hden_pos]
    rw [h1]
    congr 1
    rw [zpow_natCast, zpow_neg, show (l + m : ℤ) = ((l + m : ℕ) : ℤ) by push_cast; rfl,
      zpow_natCast]
    field_simp [hK_pos.ne', (show (10 : ℝ) ^ (l + m) ≠ 0 by positivity)]
  have hpow_ratio : (10 : ℝ) ^ l / (10 : ℝ) ^ (l + m) = (10 : ℝ) ^ (-(m : ℤ)) := by
    rw [zpow_neg, zpow_natCast, pow_add]
    have hne1 : (10 : ℝ) ^ l ≠ 0 := by positivity
    rw [div_mul_eq_div_div, div_self hne1, one_div]
  change |(9 / K) * plasticAlpha ^ (n : ℤ) * (10 : ℝ) ^ (-(l + m : ℤ)) - 1| <
    19 * (10 : ℝ) ^ (-(m : ℤ))
  rw [hdiv_eq]
  calc
    |9 * plasticAlpha ^ n - K * (10 : ℝ) ^ (l + m)| / (K * (10 : ℝ) ^ (l + m))
      < (19 * (10 : ℝ) ^ l) / (K * (10 : ℝ) ^ (l + m)) :=
        div_lt_div_of_pos_right hnum_lt hden_pos
    _ ≤ (19 * (10 : ℝ) ^ l) / ((1 : ℝ) * (10 : ℝ) ^ (l + m)) := by
        exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    _ = 19 * (10 : ℝ) ^ (-(m : ℤ)) := by
        rw [one_mul, mul_div_assoc, hpow_ratio]

/-- Nonvanishing of $\Gamma_1 = \frac{9}{d_1 \cdot 10^\ell - (d_1 - d_2)} \alpha^n
10^{-\ell - m} - 1$. -/
theorem gamma1_ne_zero {n d₁ d₂ l m : ℕ}
    (hd₁ : 1 ≤ d₁) (hd₁9 : d₁ ≤ 9) (hd₂9 : d₂ ≤ 9) (hl : 1 ≤ l) (hn : 1 ≤ n) :
    (9 / ((d₁ : ℝ) * (10 : ℝ) ^ l - ((d₁ : ℝ) - (d₂ : ℝ)))) *
        plasticAlpha ^ (n : ℤ) * (10 : ℝ) ^ (-(l + m : ℤ)) - 1 ≠ 0 := by
  intro hzero
  let kNat : ℕ := d₁ * (10 ^ l - 1) + d₂
  have hk_eq : (kNat : ℝ) = (d₁ : ℝ) * (10 : ℝ) ^ l - ((d₁ : ℝ) - (d₂ : ℝ)) :=
    denom1_nat_eq d₁ d₂ l
  have hk_pos : 0 < kNat := lt_of_lt_of_le (by decide : 0 < 9) (denom1_bounds hd₁ hd₁9 hd₂9 hl).1
  have hk_ne : (kNat : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
  have hpow_ne : (10 : ℝ) ^ (l + m) ≠ 0 := by positivity
  have hrat : plasticAlpha ^ n = (((kNat : ℚ) * (10 : ℚ) ^ (l + m) / 9 : ℚ) : ℝ) := by
    rw [← hk_eq, zpow_natCast, zpow_neg,
      show (l + m : ℤ) = ((l + m : ℕ) : ℤ) by push_cast; rfl, zpow_natCast] at hzero
    push_cast
    field_simp [hk_ne, hpow_ne] at hzero ⊢
    linarith
  exact plasticAlpha_pow_ne_rat hn _ hrat

private theorem gamma1_matveev_step {n d₁ d₂ l m : ℕ}
    (hsol : IsPerrinSolution n d₁ d₂ l m) (hn : 700 < n) {A₁ : ℝ}
    (hA1_ge : 3 * (Real.log 9 + (l : ℝ) * Real.log 10) ≤ A₁) :
    (m : ℝ) * Real.log 10 - Real.log 19 < 5.26e12 * (1 + Real.log (n : ℝ)) * A₁ := by
  rcases (isPerrinSolution_iff.mp hsol) with ⟨hd₁, hd₁9, hd₂9, hl, _, heq⟩
  let kNat : ℕ := d₁ * (10 ^ l - 1) + d₂
  have hk_eq : (kNat : ℝ) = (d₁ : ℝ) * (10 : ℝ) ^ l - ((d₁ : ℝ) - (d₂ : ℝ)) :=
    denom1_nat_eq d₁ d₂ l
  have hk_bds := denom1_bounds hd₁ hd₁9 hd₂9 hl
  have hk_pos : 0 < kNat := lt_of_lt_of_le (by decide : 0 < 9) hk_bds.1
  have hk_ge9 : (9 : ℝ) ≤ (kNat : ℝ) := by exact_mod_cast hk_bds.1
  have hk_le : (kNat : ℝ) ≤ 9 * (10 : ℝ) ^ l := by exact_mod_cast hk_bds.2
  have hk_posR : (0 : ℝ) < (kNat : ℝ) := by linarith
  have h2lm_lt : 2 * l + m < n := two_mul_add_lt_n_of_eq hd₁ hd₁9 hd₂9 hl heq
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  let r : ℚ := 9 / (kNat : ℚ)
  have hr_cast : (r : ℝ) = 9 / (kNat : ℝ) := by simp [r]
  have hr_pos : 0 < (r : ℝ) := by rw [hr_cast]; positivity
  have hlogK_le : Real.log (kNat : ℝ) ≤ Real.log 9 + (l : ℝ) * Real.log 10 := by
    calc
      Real.log (kNat : ℝ) ≤ Real.log (9 * (10 : ℝ) ^ l) := Real.log_le_log hk_posR hk_le
      _ = Real.log 9 + (l : ℝ) * Real.log 10 := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  have hlog9 := log_9_bounds
  have hlog10 := log_10_bounds
  have hA1 : max (3 * NumberField.absLogHeight₁ (r : ℝ)) (max |Real.log (r : ℝ)| 0.16) ≤ A₁ := by
    rw [hr_cast]
    have hht : NumberField.absLogHeight₁ ((9 : ℝ) / (kNat : ℝ)) ≤ Real.log (kNat : ℝ) := by
      have h := absLogHeight₁_rat_div_le (a := 9) (b := kNat) (by decide) hk_pos
      simpa [max_eq_right hk_ge9] using h
    have hlog_neg : Real.log (9 / (kNat : ℝ)) ≤ 0 := by
      apply Real.log_nonpos (by positivity)
      rw [div_le_one hk_posR]
      exact hk_ge9
    have habs_log : |Real.log (9 / (kNat : ℝ))| ≤ Real.log (kNat : ℝ) := by
      rw [abs_of_nonpos hlog_neg, Real.log_div (by norm_num) hk_posR.ne']
      linarith [hlog9.1]
    have hprod_nonneg : 0 ≤ (l : ℝ) * Real.log 10 :=
      mul_nonneg (Nat.cast_nonneg l) (by linarith [hlog10.1])
    exact max_le (by linarith [hht, hlogK_le, hA1_ge])
      (max_le (by linarith [habs_log, hlogK_le, hlog9.1, hprod_nonneg, hA1_ge])
        (by linarith [hlog9.1, hprod_nonneg, hA1_ge]))
  have hineq := gamma1_ineq_3_3 hsol hn
  have hub : |(r : ℝ) * plasticAlpha ^ (n : ℤ) * (10 : ℝ) ^ (-(l + m : ℤ)) - 1| ≤
      19 * (10 : ℝ) ^ (-(m : ℝ)) := by
    rw [hr_cast, hk_eq]
    have hrp : (10 : ℝ) ^ (-(m : ℝ)) = (10 : ℝ) ^ (-(m : ℤ)) := by
      rw [show -(m : ℝ) = ((-(m : ℤ) : ℤ) : ℝ) by push_cast; rfl, Real.rpow_intCast]
    rw [hrp]
    exact hineq.le
  have hne : (r : ℝ) * plasticAlpha ^ (n : ℤ) * (10 : ℝ) ^ (-(l + m : ℤ)) - 1 ≠ 0 := by
    rw [hr_cast, hk_eq]
    exact gamma1_ne_zero hd₁ hd₁9 hd₂9 hl (by omega)
  have hb3 : |((-(l + m : ℤ) : ℤ) : ℝ)| ≤ (n : ℝ) := by
    push_cast
    rw [abs_neg, abs_of_nonneg (by positivity)]
    exact_mod_cast (by omega : l + m ≤ n)
  exact matveev_plasticField_bound (r := r) (b₂ := (n : ℤ)) (b₃ := -(l + m : ℤ))
    (B := (n : ℝ)) (A₁ := A₁) (C := 19) (ρ := 10) (x := (m : ℝ))
    hr_pos hn_ge1 (by rw [abs_one]; exact hn_ge1)
    (by push_cast; rw [abs_of_nonneg (Nat.cast_nonneg n)]) hb3 hA1 hne
    (by norm_num) (by norm_num) hub

/-- Upper bound on the middle repdigit block length: for any solution with $n > 700$,
$m < 1.6 \cdot 10^{27} (\log n)^2$. -/
theorem lemma_mbound {n d₁ d₂ l m : ℕ}
    (hsol : IsPerrinSolution n d₁ d₂ l m) (hn : 700 < n) :
    (m : ℝ) < 1.6e27 * (Real.log (n : ℝ)) ^ 2 := by
  have hl_ub : (l : ℝ) < 4.1e13 * Real.log (n : ℝ) := lemma_lbound hsol hn
  have hlogn_gt : (6.5 : ℝ) < Real.log (n : ℝ) := log_gt_65_of_gt_700 hn
  have hlog9 := log_9_bounds
  have hlog10 := log_10_bounds
  have hlog3 := log_3_bounds
  have hA1_ge : 3 * (Real.log 9 + (l : ℝ) * Real.log 10) ≤ 2.9e14 * Real.log (n : ℝ) := by
    have hmul : (l : ℝ) * Real.log 10 < 4.1e13 * Real.log (n : ℝ) * 2.3026 := by
      exact mul_lt_mul'' hl_ub hlog10.2 (Nat.cast_nonneg l) (by linarith [hlog10.1])
    linarith [hlog9.2, hlogn_gt]
  have hmat := gamma1_matveev_step hsol hn hA1_ge
  have hlog19 : Real.log 19 < 3.41 := by
    have hlt : Real.log (19 : ℝ) < Real.log (3 * 10) := Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_mul (by norm_num) (by norm_num)] at hlt
    linarith [hlog3.2, hlog10.2]
  have h1logn : 1 + Real.log (n : ℝ) < 1.154 * Real.log (n : ℝ) := by linarith
  have hlogn_sq : (42.25 : ℝ) < (Real.log (n : ℝ)) ^ 2 := by nlinarith
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hrhs_lt : 5.26e12 * (1 + Real.log (n : ℝ)) * (2.9e14 * Real.log (n : ℝ)) <
      1.77e27 * (Real.log (n : ℝ)) ^ 2 := by
    have hpos : 0 < 2.9e14 * Real.log (n : ℝ) := by linarith
    have h1 := mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_left h1logn (by norm_num : (0 : ℝ) < 5.26e12)) hpos
    nlinarith
  nlinarith [hmat, hlog19, hrhs_lt, hlogn_sq, hlog10.1, hm_nonneg]

/-- Iterated Matveev bound on $m$ after reducing $\ell$ to $\ell \le 36$:
when $n > 700$, $\ell \le 36$, and $n < 2.8 \cdot 10^{48}$, we have $m < 6.8 \cdot 10^{16}$. -/
theorem mbound_of_l_le_36 {n d₁ d₂ l m : ℕ}
    (hsol : IsPerrinSolution n d₁ d₂ l m) (hn : 700 < n) (hl36 : l ≤ 36)
    (hn_ub : (n : ℝ) < 2.8e48) :
    (m : ℝ) < 6.8e16 := by
  have hlog9 := log_9_bounds
  have hlog10 := log_10_bounds
  have hlog3 := log_3_bounds
  have hlR : (l : ℝ) ≤ 36 := by exact_mod_cast hl36
  have hA1_ge : 3 * (Real.log 9 + (l : ℝ) * Real.log 10) ≤ 256 := by
    have hmul : (l : ℝ) * Real.log 10 ≤ 36 * 2.3026 :=
      mul_le_mul hlR hlog10.2.le (by linarith [hlog10.1]) (by norm_num)
    linarith [hlog9.2]
  have hmat := gamma1_matveev_step hsol hn hA1_ge
  have hlogn_ub : Real.log (n : ℝ) < 111.63 := by
    have hlt : (n : ℝ) < 3 * (10 : ℝ) ^ (48 : ℕ) := by
      have h28 : (2.8e48 : ℝ) < 3 * (10 : ℝ) ^ (48 : ℕ) := by norm_num
      linarith
    have hlog := Real.log_lt_log (by exact_mod_cast (by omega : 0 < n)) hlt
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlog
    push_cast at hlog
    linarith [hlog3.2, hlog10.2]
  have hlog19 : Real.log 19 < 3.41 := by
    have hlt : Real.log (19 : ℝ) < Real.log (3 * 10) := Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_mul (by norm_num) (by norm_num)] at hlt
    linarith [hlog3.2, hlog10.2]
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  nlinarith [hmat, hlogn_ub, hlog19, hlog10.1, hm_nonneg]

/-! ### 4. Inequality (3.5), Lemma 3.3, and Unified Upper Bound on $2\ell + m$ -/

private theorem num2_nat_eq {d₁ d₂ l m : ℕ} (hd₁ : 1 ≤ d₁) (hd₁9 : d₁ ≤ 9) (hd₂9 : d₂ ≤ 9)
    (hl : 1 ≤ l) (hm : 1 ≤ m) :
    (((d₁ * (10 ^ l - 1) + d₂) * 10 ^ m + d₁ - d₂ : ℕ) : ℝ) =
      (d₁ : ℝ) * (10 : ℝ) ^ (l + m) - ((d₁ : ℝ) - (d₂ : ℝ)) * (10 : ℝ) ^ m +
        ((d₁ : ℝ) - (d₂ : ℝ)) := by
  have hk_ge9 := (denom1_bounds hd₁ hd₁9 hd₂9 hl).1
  have h10m : 10 ≤ 10 ^ m := by
    calc
      10 = 10 ^ 1 := (pow_one 10).symm
      _ ≤ 10 ^ m := Nat.pow_le_pow_right (by decide) hm
  have hsub : d₂ ≤ (d₁ * (10 ^ l - 1) + d₂) * 10 ^ m + d₁ := by
    have : 90 ≤ (d₁ * (10 ^ l - 1) + d₂) * 10 ^ m := Nat.mul_le_mul hk_ge9 h10m
    omega
  rw [Nat.cast_sub hsub, Nat.cast_add, Nat.cast_mul, denom1_nat_eq]
  push_cast
  rw [pow_add]
  ring

private theorem num2_bounds {d₁ d₂ l m : ℕ} (hd₁ : 1 ≤ d₁) (hd₁9 : d₁ ≤ 9) (hd₂9 : d₂ ≤ 9)
    (hl : 1 ≤ l) (hm : 1 ≤ m) :
    82 ≤ (d₁ * (10 ^ l - 1) + d₂) * 10 ^ m + d₁ - d₂ ∧
      (d₁ * (10 ^ l - 1) + d₂) * 10 ^ m + d₁ - d₂ ≤ 10 ^ (l + m + 1) := by
  have hk_bds := denom1_bounds hd₁ hd₁9 hd₂9 hl
  have h10m : 10 ≤ 10 ^ m := by
    calc
      10 = 10 ^ 1 := (pow_one 10).symm
      _ ≤ 10 ^ m := Nat.pow_le_pow_right (by decide) hm
  have h10l : 10 ≤ 10 ^ l := by
    calc
      10 = 10 ^ 1 := (pow_one 10).symm
      _ ≤ 10 ^ l := Nat.pow_le_pow_right (by decide) hl
  constructor
  · have : 90 ≤ (d₁ * (10 ^ l - 1) + d₂) * 10 ^ m := Nat.mul_le_mul hk_bds.1 h10m
    omega
  · have h1 : (d₁ * (10 ^ l - 1) + d₂) * 10 ^ m ≤ 9 * 10 ^ l * 10 ^ m :=
      Nat.mul_le_mul_right _ hk_bds.2
    have h2 : 10 ^ l * 10 ^ m = 10 ^ (l + m) := (pow_add 10 l m).symm
    rw [mul_assoc, h2] at h1
    have h3 : 100 ≤ 10 ^ (l + m) := by
      rw [← h2]
      exact Nat.mul_le_mul h10l h10m
    have h4 : 10 ^ (l + m + 1) = 10 * 10 ^ (l + m) := by rw [pow_succ, mul_comm]
    omega

/-- Third linear-form approximation bound:
$\left\lvert \frac{d_1 \cdot 10^{\ell + m} - (d_1 - d_2) \cdot 10^m + (d_1 - d_2)}{9}
\alpha^{-n} 10^\ell - 1 \right\rvert < \frac{10}{9} \alpha^{-n}$. -/
theorem gamma2_ineq_3_5 {n d₁ d₂ l m : ℕ}
    (hsol : IsPerrinSolution n d₁ d₂ l m) (hn : 700 < n) :
    |(((d₁ : ℝ) * (10 : ℝ) ^ (l + m) - ((d₁ : ℝ) - (d₂ : ℝ)) * (10 : ℝ) ^ m +
        ((d₁ : ℝ) - (d₂ : ℝ))) / 9) *
        plasticAlpha ^ (-(n : ℤ)) * (10 : ℝ) ^ (l : ℤ) - 1| <
      (10 / 9 : ℝ) * plasticAlpha ^ (-(n : ℤ)) := by
  rcases (isPerrinSolution_iff.mp hsol) with ⟨hd₁, hd₁9, hd₂9, hl, hm, heq⟩
  have hd₁_pos : (0 : ℝ) < (d₁ : ℝ) := by exact_mod_cast hd₁
  have hd₁_le9 : (d₁ : ℝ) ≤ 9 := by exact_mod_cast hd₁9
  let N₂ : ℝ := (d₁ : ℝ) * (10 : ℝ) ^ (l + m) - ((d₁ : ℝ) - (d₂ : ℝ)) * (10 : ℝ) ^ m +
    ((d₁ : ℝ) - (d₂ : ℝ))
  have hreal : (perrin n : ℝ) =
      ((d₁ : ℝ) * (10 : ℝ) ^ (2 * l + m) - ((d₁ : ℝ) - (d₂ : ℝ)) * (10 : ℝ) ^ (l + m) +
        ((d₁ : ℝ) - (d₂ : ℝ)) * (10 : ℝ) ^ l - (d₁ : ℝ)) / 9 := by
    rw [heq]
    exact palindromicRepdigitConcat_real d₁ d₂ l m
  have hpow1 : (10 : ℝ) ^ (2 * l + m) = (10 : ℝ) ^ (l + m) * (10 : ℝ) ^ l := by
    rw [← pow_add]
    congr 1
    omega
  have hpow2 : (10 : ℝ) ^ (l + m) = (10 : ℝ) ^ m * (10 : ℝ) ^ l := by
    rw [← pow_add]
    congr 1
    omega
  have hmain : N₂ * (10 : ℝ) ^ l - 9 * plasticAlpha ^ n = 9 * perrinError n + (d₁ : ℝ) := by
    have h9 : 9 * plasticAlpha ^ n =
        (d₁ : ℝ) * (10 : ℝ) ^ (2 * l + m) - ((d₁ : ℝ) - (d₂ : ℝ)) * (10 : ℝ) ^ (l + m) +
          ((d₁ : ℝ) - (d₂ : ℝ)) * (10 : ℝ) ^ l - (d₁ : ℝ) - 9 * perrinError n := by
      rw [perrinError_def]
      linarith
    have hN2 : N₂ * (10 : ℝ) ^ l =
        (d₁ : ℝ) * (10 : ℝ) ^ (2 * l + m) - ((d₁ : ℝ) - (d₂ : ℝ)) * (10 : ℝ) ^ (l + m) +
          ((d₁ : ℝ) - (d₂ : ℝ)) * (10 : ℝ) ^ l := by
      dsimp only [N₂]
      rw [hpow1, hpow2]
      ring
    linarith
  have herr : 9 * |perrinError n| < 1 := nine_mul_abs_perrinError_lt_one hn
  have hnum_lt : |N₂ * (10 : ℝ) ^ l - 9 * plasticAlpha ^ n| < 10 := by
    rw [hmain]
    have h1 : |9 * perrinError n| < 1 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9)]
      exact herr
    have h2 : |(d₁ : ℝ)| ≤ 9 := by rw [abs_of_pos hd₁_pos]; exact hd₁_le9
    linarith [abs_add_le (9 * perrinError n) (d₁ : ℝ)]
  have hden_pos : 0 < 9 * plasticAlpha ^ n := by
    have := pow_pos plasticAlpha_pos n
    positivity
  have hdiv_eq :
      |(N₂ / 9) * plasticAlpha ^ (-(n : ℤ)) * (10 : ℝ) ^ (l : ℤ) - 1| =
        |N₂ * (10 : ℝ) ^ l - 9 * plasticAlpha ^ n| / (9 * plasticAlpha ^ n) := by
    have h1 : |N₂ * (10 : ℝ) ^ l - 9 * plasticAlpha ^ n| / (9 * plasticAlpha ^ n) =
        |(N₂ * (10 : ℝ) ^ l - 9 * plasticAlpha ^ n) / (9 * plasticAlpha ^ n)| := by
      rw [abs_div, abs_of_pos hden_pos]
    rw [h1]
    congr 1
    rw [zpow_neg, zpow_natCast, zpow_natCast]
    field_simp [(pow_pos plasticAlpha_pos n).ne']
  have hrhs_eq : (10 : ℝ) / (9 * plasticAlpha ^ n) = (10 / 9 : ℝ) * plasticAlpha ^ (-(n : ℤ)) := by
    rw [zpow_neg, zpow_natCast]
    ring
  change |(N₂ / 9) * plasticAlpha ^ (-(n : ℤ)) * (10 : ℝ) ^ (l : ℤ) - 1| <
    (10 / 9 : ℝ) * plasticAlpha ^ (-(n : ℤ))
  rw [hdiv_eq, ← hrhs_eq]
  exact div_lt_div_of_pos_right hnum_lt hden_pos

/-- Nonvanishing of
$\Gamma_2 = \frac{d_1 \cdot 10^{\ell + m} - (d_1 - d_2) \cdot 10^m + (d_1 - d_2)}{9}
\alpha^{-n} 10^\ell - 1$. -/
theorem gamma2_ne_zero {n d₁ d₂ l m : ℕ}
    (hd₁ : 1 ≤ d₁) (hd₁9 : d₁ ≤ 9) (hd₂9 : d₂ ≤ 9) (hl : 1 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (((d₁ : ℝ) * (10 : ℝ) ^ (l + m) - ((d₁ : ℝ) - (d₂ : ℝ)) * (10 : ℝ) ^ m +
        ((d₁ : ℝ) - (d₂ : ℝ))) / 9) *
        plasticAlpha ^ (-(n : ℤ)) * (10 : ℝ) ^ (l : ℤ) - 1 ≠ 0 := by
  intro hzero
  let n2Nat : ℕ := (d₁ * (10 ^ l - 1) + d₂) * 10 ^ m + d₁ - d₂
  have hn2_eq : (n2Nat : ℝ) =
      (d₁ : ℝ) * (10 : ℝ) ^ (l + m) - ((d₁ : ℝ) - (d₂ : ℝ)) * (10 : ℝ) ^ m +
        ((d₁ : ℝ) - (d₂ : ℝ)) := num2_nat_eq hd₁ hd₁9 hd₂9 hl hm
  have hrat : plasticAlpha ^ n = (((n2Nat : ℚ) / 9 * (10 : ℚ) ^ l : ℚ) : ℝ) := by
    rw [← hn2_eq, zpow_neg, zpow_natCast, zpow_natCast] at hzero
    push_cast
    have ha_ne : plasticAlpha ^ n ≠ 0 := (pow_pos plasticAlpha_pos n).ne'
    field_simp [ha_ne] at hzero ⊢
    linarith
  exact plasticAlpha_pow_ne_rat hn _ hrat

private theorem gamma2_matveev_step {n d₁ d₂ l m : ℕ}
    (hsol : IsPerrinSolution n d₁ d₂ l m) (hn : 700 < n) :
    (n : ℝ) * Real.log plasticAlpha - Real.log (10 / 9 : ℝ) <
      5.26e12 * (1 + Real.log (n : ℝ)) * (1.11e28 * (Real.log (n : ℝ)) ^ 2) := by
  rcases (isPerrinSolution_iff.mp hsol) with ⟨hd₁, hd₁9, hd₂9, hl, hm, heq⟩
  have hl_ub : (l : ℝ) < 4.1e13 * Real.log (n : ℝ) := lemma_lbound hsol hn
  have hm_ub : (m : ℝ) < 1.6e27 * (Real.log (n : ℝ)) ^ 2 := lemma_mbound hsol hn
  have h2lm_lt : 2 * l + m < n := two_mul_add_lt_n_of_eq hd₁ hd₁9 hd₂9 hl heq
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hlogn_gt : (6.5 : ℝ) < Real.log (n : ℝ) := log_gt_65_of_gt_700 hn
  have hlog10 := log_10_bounds
  let n2Nat : ℕ := (d₁ * (10 ^ l - 1) + d₂) * 10 ^ m + d₁ - d₂
  have hn2_eq : (n2Nat : ℝ) =
      (d₁ : ℝ) * (10 : ℝ) ^ (l + m) - ((d₁ : ℝ) - (d₂ : ℝ)) * (10 : ℝ) ^ m +
        ((d₁ : ℝ) - (d₂ : ℝ)) := num2_nat_eq hd₁ hd₁9 hd₂9 hl hm
  have hn2_bds := num2_bounds hd₁ hd₁9 hd₂9 hl hm
  have hn2_pos : 0 < n2Nat := lt_of_lt_of_le (by decide : 0 < 82) hn2_bds.1
  have hn2_ge9 : (9 : ℝ) ≤ (n2Nat : ℝ) := by exact_mod_cast (by omega : 9 ≤ n2Nat)
  have hn2_le : (n2Nat : ℝ) ≤ (10 : ℝ) ^ (l + m + 1) := by exact_mod_cast hn2_bds.2
  have hn2_posR : (0 : ℝ) < (n2Nat : ℝ) := by linarith only [hn2_ge9]
  let r : ℚ := (n2Nat : ℚ) / 9
  have hr_cast : (r : ℝ) = (n2Nat : ℝ) / 9 := by simp [r]
  have hr_pos : 0 < (r : ℝ) := by rw [hr_cast]; positivity
  have hlogN2_le : Real.log (n2Nat : ℝ) ≤ ((l : ℝ) + (m : ℝ) + 1) * Real.log 10 := by
    calc
      Real.log (n2Nat : ℝ) ≤ Real.log ((10 : ℝ) ^ (l + m + 1)) :=
        Real.log_le_log hn2_posR hn2_le
      _ = ((l : ℝ) + (m : ℝ) + 1) * Real.log 10 := by rw [Real.log_pow]; push_cast; ring
  have hA1 : max (3 * NumberField.absLogHeight₁ (r : ℝ)) (max |Real.log (r : ℝ)| 0.16) ≤
      1.11e28 * (Real.log (n : ℝ)) ^ 2 := by
    rw [hr_cast]
    have hht : NumberField.absLogHeight₁ ((n2Nat : ℝ) / (9 : ℝ)) ≤ Real.log (n2Nat : ℝ) := by
      have h := absLogHeight₁_rat_div_le (a := n2Nat) (b := 9) hn2_pos (by decide)
      simpa [max_eq_left hn2_ge9] using h
    have hlog_nonneg : 0 ≤ Real.log ((n2Nat : ℝ) / 9) := by
      apply Real.log_nonneg
      rw [one_le_div (by norm_num)]
      exact hn2_ge9
    have hlog_le : Real.log ((n2Nat : ℝ) / 9) ≤ Real.log (n2Nat : ℝ) := by
      apply Real.log_le_log (by positivity)
      linarith only [hn2_ge9]
    have hlogn_sq : (42.25 : ℝ) < (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlogn_gt]
    have hsum_ub : (l : ℝ) + (m : ℝ) + 1 < 1.601e27 * (Real.log (n : ℝ)) ^ 2 := by
      nlinarith only [hl_ub, hm_ub, hlogn_gt, hlogn_sq]
    have h3log_le : 3 * Real.log (n2Nat : ℝ) ≤ 1.11e28 * (Real.log (n : ℝ)) ^ 2 := by
      have h1 : ((l : ℝ) + (m : ℝ) + 1) * Real.log 10 <
          1.601e27 * (Real.log (n : ℝ)) ^ 2 * 2.3026 :=
        mul_lt_mul'' hsum_ub hlog10.2 (by positivity) (by linarith only [hlog10.1])
      linarith only [hlogN2_le, h1, hlogn_sq]
    have hN2_ge0 : 0 ≤ Real.log (n2Nat : ℝ) := Real.log_nonneg (by linarith only [hn2_ge9])
    rw [abs_of_nonneg hlog_nonneg]
    exact max_le (by linarith only [hht, h3log_le])
      (max_le (by linarith only [hlog_le, hN2_ge0, h3log_le]) (by linarith only [hlogn_sq]))
  have hineq := gamma2_ineq_3_5 hsol hn
  have hub : |(r : ℝ) * plasticAlpha ^ (-(n : ℤ)) * (10 : ℝ) ^ (l : ℤ) - 1| ≤
      (10 / 9 : ℝ) * plasticAlpha ^ (-(n : ℝ)) := by
    rw [hr_cast, hn2_eq]
    have hrp : plasticAlpha ^ (-(n : ℝ)) = plasticAlpha ^ (-(n : ℤ)) := by
      rw [show -(n : ℝ) = ((-(n : ℤ) : ℤ) : ℝ) by push_cast; rfl, Real.rpow_intCast]
    rw [hrp]
    exact hineq.le
  have hne : (r : ℝ) * plasticAlpha ^ (-(n : ℤ)) * (10 : ℝ) ^ (l : ℤ) - 1 ≠ 0 := by
    rw [hr_cast, hn2_eq]
    exact gamma2_ne_zero hd₁ hd₁9 hd₂9 hl hm (by omega)
  have hb2 : |((-(n : ℤ) : ℤ) : ℝ)| ≤ (n : ℝ) := by
    push_cast
    rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg n)]
  have hb3 : |((l : ℤ) : ℝ)| ≤ (n : ℝ) := by
    push_cast
    rw [abs_of_nonneg (Nat.cast_nonneg l)]
    exact_mod_cast (by omega : l ≤ n)
  exact matveev_plasticField_bound (r := r) (b₂ := -(n : ℤ)) (b₃ := (l : ℤ))
    (B := (n : ℝ)) (A₁ := 1.11e28 * (Real.log (n : ℝ)) ^ 2) (C := 10 / 9) (ρ := plasticAlpha)
    (x := (n : ℝ))
    hr_pos hn_ge1 (by rw [abs_one]; exact hn_ge1) hb2 hb3 hA1 hne
    (by norm_num) plasticAlpha_pos hub

private theorem div_log_pow_mono_of_exp_le {m : ℕ} (hm : 1 ≤ m) {x y : ℝ}
    (hx : Real.exp m ≤ x) (hxy : x ≤ y) :
    x / (Real.log x) ^ m ≤ y / (Real.log y) ^ m := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hx_pos : 0 < x := (Real.exp_pos _).trans_le hx
  have hy_pos : 0 < y := hx_pos.trans_le hxy
  set u : ℝ := Real.log x
  set v : ℝ := Real.log y
  have hu_ge : (m : ℝ) ≤ u := by
    have := Real.log_le_log (Real.exp_pos _) hx
    rwa [Real.log_exp] at this
  have hu_pos : 0 < u := hm_pos.trans_le hu_ge
  have huv : u ≤ v := Real.log_le_log hx_pos hxy
  have hv_pos : 0 < v := hu_pos.trans_le huv
  have h1 : v / u ≤ Real.exp ((v - u) / m) := by
    have hstep : v / u = 1 + (v - u) / u := by field_simp [hu_pos.ne']; ring
    have hdiv : (v - u) / u ≤ (v - u) / m :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr huv) hm_pos hu_ge
    calc v / u = 1 + (v - u) / u := hstep
      _ ≤ 1 + (v - u) / m := by linarith
      _ ≤ Real.exp ((v - u) / m) := by linarith [Real.add_one_le_exp ((v - u) / m)]
  have hpow : (v / u) ^ m ≤ y / x := by
    calc (v / u) ^ m ≤ (Real.exp ((v - u) / m)) ^ m := pow_le_pow_left₀ (by positivity) h1 m
      _ = Real.exp ((m : ℝ) * ((v - u) / m)) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (v - u) := by congr 1; field_simp [hm_pos.ne']
      _ = Real.exp v / Real.exp u := Real.exp_sub v u
      _ = y / x := by rw [Real.exp_log hy_pos, Real.exp_log hx_pos]
  rw [div_pow] at hpow
  rw [div_le_div_iff₀ (pow_pos hu_pos m) (pow_pos hv_pos m)]
  rw [div_le_div_iff₀ (pow_pos hu_pos m) hx_pos] at hpow
  linarith

private theorem lt_two_pow_mul_log_pow_of_div_log_pow_lt_nat {m : ℕ} (hm : 1 ≤ m)
    {H L : ℝ} (hH : (4 * (m : ℝ) ^ 2) ^ m < H) (hdiv : L / (Real.log L) ^ m < H) :
    L < 2 ^ m * H * (Real.log H) ^ m := by
  by_contra hle
  push Not at hle
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h4m2 : (4 : ℝ) ≤ 4 * (m : ℝ) ^ 2 := by nlinarith
  have hexp1_lt4 : Real.exp 1 < 4 := by
    have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2 / 3)
    have h3 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 4)
    have hprod : Real.log ((1 / 2 : ℝ) * (2 / 3) * (3 / 4)) =
        Real.log (1 / 2) + Real.log (2 / 3) + Real.log (3 / 4) := by
      rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
    have hlog4 : (1 : ℝ) < Real.log 4 := by
      have h14 : (1 / 2 : ℝ) * (2 / 3) * (3 / 4) = 4⁻¹ := by norm_num
      rw [h14, Real.log_inv] at hprod
      linarith
    calc Real.exp 1 < Real.exp (Real.log 4) := Real.exp_lt_exp.mpr hlog4
      _ = 4 := Real.exp_log (by norm_num)
  have hH_gt4 : (4 : ℝ) < H := by
    have hpow4 : (4 : ℝ) ≤ (4 * (m : ℝ) ^ 2) ^ m :=
      le_trans h4m2 (le_self_pow₀ (by linarith) (by omega))
    linarith
  have hH_pos : 0 < H := by linarith
  have hlogH_pos : 0 < Real.log H := Real.log_pos (by linarith)
  have hlogH_gt1 : 1 < Real.log H := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (by linarith)
  set z : ℝ := H ^ (1 / (2 * (m : ℝ)))
  have hz_pos : 0 < z := Real.rpow_pos_of_pos hH_pos _
  have hz_pow : z ^ (2 * m) = H := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hH_pos.le]
    have hmul : (1 / (2 * (m : ℝ))) * ((2 * m : ℕ) : ℝ) = 1 := by
      push_cast; field_simp [hm_pos.ne']
    rw [hmul, Real.rpow_one]
  have hz_gt : 2 * (m : ℝ) < z := by
    have hbase : (2 * (m : ℝ)) ^ (2 * m) < z ^ (2 * m) := by
      rw [hz_pow, pow_mul]
      simpa [show (2 * (m : ℝ)) ^ 2 = 4 * (m : ℝ) ^ 2 by ring] using hH
    by_contra hzg
    push Not at hzg
    have := pow_le_pow_left₀ hz_pos.le hzg (2 * m)
    linarith
  have hlogz_lt : 2 * Real.log z < z := by
    have h1 : Real.log (z / 2) ≤ z / 2 - 1 := Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div hz_pos.ne' (by norm_num)] at h1
    have hlog2 : Real.log 2 < 1 := by
      have hexp_half : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by
        linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
      have h2lt : (2 : ℝ) < Real.exp 1 := by
        have hsq : (3 / 2 : ℝ) ^ 2 ≤ Real.exp (1 / 2) ^ 2 :=
          pow_le_pow_left₀ (by norm_num) hexp_half 2
        rw [← Real.exp_nat_mul] at hsq
        norm_num at hsq
        linarith
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (by norm_num) h2lt
    linarith
  have hlogH_eq : Real.log H = (2 * (m : ℝ)) * Real.log z := by
    rw [← hz_pow, Real.log_pow]; push_cast; rfl
  have h2logH_lt : 2 * Real.log H < z ^ 2 := by
    calc 2 * Real.log H = 2 * (m : ℝ) * (2 * Real.log z) := by rw [hlogH_eq]; ring
      _ < 2 * (m : ℝ) * z := mul_lt_mul_of_pos_left hlogz_lt (by positivity)
      _ < z * z := mul_lt_mul_of_pos_right hz_gt hz_pos
      _ = z ^ 2 := (sq z).symm
  have h2logH_pow : (2 * Real.log H) ^ m < H := by
    calc (2 * Real.log H) ^ m < (z ^ 2) ^ m := pow_lt_pow_left₀ h2logH_lt (by positivity) (by omega)
      _ = z ^ (2 * m) := by rw [← pow_mul]
      _ = H := hz_pow
  set L₀ : ℝ := 2 ^ m * H * (Real.log H) ^ m
  have hL0_lt : L₀ < H ^ 2 := by
    have hmul : 2 ^ m * (Real.log H) ^ m < H := by
      rwa [mul_pow] at h2logH_pow
    nlinarith
  have hL0_gt_H : H < L₀ := by
    have h1 : (1 : ℝ) < 2 ^ m * (Real.log H) ^ m := by
      have h2m : (2 : ℝ) ≤ 2 ^ m := le_self_pow₀ (by norm_num) (by omega)
      have hl : (1 : ℝ) ≤ (Real.log H) ^ m := one_le_pow₀ hlogH_gt1.le
      nlinarith
    nlinarith
  have hL0_pos : 0 < L₀ := hH_pos.trans hL0_gt_H
  have hlogL0_pos : 0 < Real.log L₀ := Real.log_pos (by linarith)
  have hlogL0_lt : Real.log L₀ < 2 * Real.log H := by
    have := Real.log_lt_log hL0_pos hL0_lt
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have hL0_ratio : H < L₀ / (Real.log L₀) ^ m := by
    rw [lt_div_iff₀ (pow_pos hlogL0_pos m)]
    have hpow := pow_lt_pow_left₀ hlogL0_lt hlogL0_pos.le (by omega : m ≠ 0)
    rw [mul_pow] at hpow
    have := mul_lt_mul_of_pos_left hpow hH_pos
    simpa [L₀, mul_comm, mul_left_comm, mul_assoc] using this
  have hexp_le : Real.exp m ≤ L₀ := by
    have hexpm : Real.exp m < H := by
      calc Real.exp m = (Real.exp 1) ^ m := by rw [← Real.exp_nat_mul, mul_one]
        _ < (4 * (m : ℝ) ^ 2) ^ m :=
          pow_lt_pow_left₀ (by linarith) (Real.exp_pos 1).le (by omega)
        _ < H := hH
    linarith
  have hmono := div_log_pow_mono_of_exp_le hm hexp_le hle
  linarith

/-- Initial absolute upper bounds on $\ell$, $m$, and $n$: for any solution with $n > 700$,
$\ell < 4.6 \cdot 10^{15}$, $m < 2.0 \cdot 10^{31}$, and $n < 2.8 \cdot 10^{48}$. -/
theorem lemma_nbound {n d₁ d₂ l m : ℕ}
    (hsol : IsPerrinSolution n d₁ d₂ l m) (hn : 700 < n) :
    (l : ℝ) < 4.6e15 ∧ (m : ℝ) < 2.0e31 ∧ (n : ℝ) < 2.8e48 := by
  have hl_ub : (l : ℝ) < 4.1e13 * Real.log (n : ℝ) := lemma_lbound hsol hn
  have hm_ub : (m : ℝ) < 1.6e27 * (Real.log (n : ℝ)) ^ 2 := lemma_mbound hsol hn
  have hmat := gamma2_matveev_step hsol hn
  have hlogn_gt : (6.5 : ℝ) < Real.log (n : ℝ) := log_gt_65_of_gt_700 hn
  have hlogα := log_plasticAlpha_bounds
  have hlog10 := log_10_bounds
  have hlog3 := log_3_bounds
  have hlog109 : Real.log (10 / 9 : ℝ) < 1.1 := by
    have hlt := Real.log_lt_log (by norm_num : (0 : ℝ) < 10 / 9) (by norm_num : (10 / 9 : ℝ) < 3)
    linarith only [hlt, hlog3.2]
  have h1logn : 1 + Real.log (n : ℝ) < 1.154 * Real.log (n : ℝ) := by linarith only [hlogn_gt]
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn_gt]
  have hlogn_cube_pos : 0 < (Real.log (n : ℝ)) ^ 3 := pow_pos hlogn_pos 3
  have hlogn_cube_ge : (274 : ℝ) < (Real.log (n : ℝ)) ^ 3 := by
    have hsq : (42.25 : ℝ) < (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlogn_gt]
    nlinarith only [hlogn_gt, hsq]
  have hdiv_lt : (n : ℝ) / (Real.log (n : ℝ)) ^ 3 < 2.5e41 := by
    rw [div_lt_iff₀ hlogn_cube_pos]
    have hprod_lt :
        5.26e12 * (1 + Real.log (n : ℝ)) * (1.11e28 * (Real.log (n : ℝ)) ^ 2) <
          6.74e40 * (Real.log (n : ℝ)) ^ 3 := by
      have hsq_pos : 0 < 1.11e28 * (Real.log (n : ℝ)) ^ 2 := by positivity
      have h1 := mul_lt_mul_of_pos_right
        (mul_lt_mul_of_pos_left h1logn (by norm_num : (0 : ℝ) < 5.26e12)) hsq_pos
      have h2 : 5.26e12 * (1.154 * Real.log (n : ℝ)) * (1.11e28 * (Real.log (n : ℝ)) ^ 2) =
          (5.26e12 * 1.154 * 1.11e28) * (Real.log (n : ℝ)) ^ 3 := by ring
      rw [h2] at h1
      have hc : (5.26e12 : ℝ) * 1.154 * 1.11e28 < 6.74e40 := by norm_num
      nlinarith only [h1, hc, hlogn_cube_pos]
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hstep : (n : ℝ) * 0.2811 ≤ (n : ℝ) * Real.log plasticAlpha :=
      mul_le_mul_of_nonneg_left hlogα.1.le hn_nonneg
    linarith only [hmat, hlog109, hprod_lt, hlogn_cube_ge, hstep]
  have hguz := lt_two_pow_mul_log_pow_of_div_log_pow_lt_nat (m := 3) (by decide)
    (H := 2.5e41) (L := (n : ℝ)) (by norm_num) hdiv_lt
  have hlogH_lt : Real.log (2.5e41 : ℝ) < 96 := by
    have hlt : (2.5e41 : ℝ) < 3 * (10 : ℝ) ^ (41 : ℕ) := by norm_num
    have hlog := Real.log_lt_log (by norm_num) hlt
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlog
    push_cast at hlog
    linarith only [hlog, hlog3.2, hlog10.2]
  have hlogH_nonneg : 0 ≤ Real.log (2.5e41 : ℝ) := Real.log_nonneg (by norm_num)
  have hlogH_cube : (Real.log (2.5e41 : ℝ)) ^ 3 < 96 ^ 3 :=
    pow_lt_pow_left₀ hlogH_lt hlogH_nonneg (by decide)
  have hn_ub : (n : ℝ) < 2.8e48 := by
    have h1 : 2 ^ 3 * (2.5e41 : ℝ) * (Real.log (2.5e41 : ℝ)) ^ 3 <
        2 ^ 3 * (2.5e41 : ℝ) * 96 ^ 3 :=
      mul_lt_mul_of_pos_left hlogH_cube (by norm_num)
    have h2 : 2 ^ 3 * (2.5e41 : ℝ) * 96 ^ 3 < 2.8e48 := by norm_num
    linarith only [hguz, h1, h2]
  have hlogn_ub : Real.log (n : ℝ) < 111.63 := by
    have hlt : (n : ℝ) < 3 * (10 : ℝ) ^ (48 : ℕ) := by
      have h28 : (2.8e48 : ℝ) < 3 * (10 : ℝ) ^ (48 : ℕ) := by norm_num
      linarith only [hn_ub, h28]
    have hlog := Real.log_lt_log (by exact_mod_cast (by omega : 0 < n)) hlt
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlog
    push_cast at hlog
    linarith only [hlog, hlog3.2, hlog10.2]
  refine ⟨?_, ?_, hn_ub⟩
  · linarith only [hl_ub, hlogn_ub]
  · have hsq : (Real.log (n : ℝ)) ^ 2 < 111.63 ^ 2 :=
      pow_lt_pow_left₀ hlogn_ub hlogn_pos.le (by decide)
    have hc : (1.6e27 : ℝ) * 111.63 ^ 2 < 2.0e31 := by norm_num
    linarith only [hm_ub, hsq, hc]

/-- Unified upper bound $2\ell + m \le 21 \cdot 10^{30}$ for all solutions with $n > 700$,
covering both $m \ge 1$ and the degenerate repdigit case $m = 0$. -/
theorem two_mul_add_le_M1_of_eq {n d₁ d₂ l m : ℕ}
    (hd₁ : 1 ≤ d₁) (hd₁9 : d₁ ≤ 9) (hd₂9 : d₂ ≤ 9) (hl : 1 ≤ l)
    (heq : perrin n = palindromicRepdigitConcat d₁ d₂ l m) (hn : 700 < n) :
    2 * l + m ≤ 21 * 10 ^ 30 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have hl_ub : (l : ℝ) < 4.1e13 * Real.log (n : ℝ) :=
      lemma_lbound_of_eq hd₁ hd₁9 hd₂9 hl heq hn
    have hlogn_gt : (6.5 : ℝ) < Real.log (n : ℝ) := log_gt_65_of_gt_700 hn
    have hlogα := log_plasticAlpha_bounds
    have hlog10 := log_10_bounds
    have hpn_lb : plasticAlpha ^ (n - 2) ≤ (perrin n : ℝ) :=
      (perrin_bounds_of_two_le (by omega)).1
    have hpn_ub_nat : perrin n < 10 ^ (2 * l) := by
      rw [heq]
      simpa using (pow_le_palindromicRepdigitConcat_lt (m := 0) hd₁ hd₁9 hd₂9 hl).2
    have hpn_ub : (perrin n : ℝ) < (10 : ℝ) ^ (2 * l) := by exact_mod_cast hpn_ub_nat
    have hpow_lt : plasticAlpha ^ (n - 2) < (10 : ℝ) ^ (2 * l) := lt_of_le_of_lt hpn_lb hpn_ub
    have hlog_lt := Real.log_lt_log (pow_pos plasticAlpha_pos (n - 2)) hpow_lt
    rw [Real.log_pow, Real.log_pow, Nat.cast_sub (by omega : 2 ≤ n)] at hlog_lt
    push_cast at hlog_lt
    have hdiv_lt : (n : ℝ) / (Real.log (n : ℝ)) ^ 1 < 6.8e14 := by
      rw [pow_one, div_lt_iff₀ (by linarith : 0 < Real.log (n : ℝ))]
      have hmul : (2 : ℝ) * (l : ℝ) * Real.log 10 <
          2 * (4.1e13 * Real.log (n : ℝ)) * 2.3026 := by
        have h1 : (2 : ℝ) * (l : ℝ) < 2 * (4.1e13 * Real.log (n : ℝ)) := by linarith
        exact mul_lt_mul'' h1 hlog10.2 (by positivity) (by linarith [hlog10.1])
      have hn_sub_nonneg : (0 : ℝ) ≤ (n : ℝ) - 2 := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
        linarith
      nlinarith [hlog_lt, hmul, hlogα.1, hlogn_gt, hn_sub_nonneg]
    have hguz := lt_two_pow_mul_log_pow_of_div_log_pow_lt_nat (m := 1) (by decide)
      (H := 6.8e14) (L := (n : ℝ)) (by norm_num) hdiv_lt
    have hlogH_lt : Real.log (6.8e14 : ℝ) < 35 := by
      have hlt : (6.8e14 : ℝ) < (10 : ℝ) ^ (15 : ℕ) := by norm_num
      have hlog := Real.log_lt_log (by norm_num) hlt
      rw [Real.log_pow] at hlog
      push_cast at hlog
      linarith [hlog10.2]
    have hn_lt : (n : ℝ) < (10 : ℝ) ^ (17 : ℕ) := by
      simp only [pow_one] at hguz
      linarith [hguz, hlogH_lt, show (2 : ℝ) * 6.8e14 * 35 < (10 : ℝ) ^ (17 : ℕ) by norm_num]
    have hlogn_ub : Real.log (n : ℝ) < 40 := by
      have hlog := Real.log_lt_log (by exact_mod_cast (by omega : 0 < n)) hn_lt
      rw [Real.log_pow] at hlog
      push_cast at hlog
      linarith [hlog10.2]
    have h2l_lt : ((2 * l + 0 : ℕ) : ℝ) < ((21 * 10 ^ 30 : ℕ) : ℝ) := by
      push_cast
      linarith [hl_ub, hlogn_ub, show (2 : ℝ) * (4.1e13 * 40) < 21 * (10 : ℝ) ^ 30 by norm_num]
    exact le_of_lt (by exact_mod_cast h2l_lt)
  · have hsol : IsPerrinSolution n d₁ d₂ l m :=
      isPerrinSolution_iff.mpr ⟨hd₁, hd₁9, hd₂9, hl, hm_pos, heq⟩
    have hnb := lemma_nbound hsol hn
    have hlt : ((2 * l + m : ℕ) : ℝ) < ((21 * 10 ^ 30 : ℕ) : ℝ) := by
      push_cast
      linarith [hnb.1, hnb.2.1,
        show (2 : ℝ) * 4.6e15 + 2.0e31 < 21 * (10 : ℝ) ^ 30 by norm_num]
    exact le_of_lt (by exact_mod_cast hlt)

end

end Papers.arxiv_2408_10712
