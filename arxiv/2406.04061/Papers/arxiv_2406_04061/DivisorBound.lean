module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Víctor Dieulefait, Jorge Urróz,
   "Computing $φ(N)$ for an RSA module with a single quantum query", arXiv:2406.04061,
   https://arxiv.org/abs/2406.04061. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Divisors

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Elementary Divisor-Function Bounds for `arXiv:2406.04061`

Self-contained unconditional bounds on the divisor-counting function `τ(n) = #n.divisors` used in
the proof of Theorem 3.9 (`th:principal`, `main.tex` L371–376) of Dieulefait and Urróz,
*Computing $\varphi(N)$ for an RSA module with a single quantum query* (`arXiv:2406.04061`),
proved strictly under standard Lean axioms without external megatheorems.

## Main results

- `card_divisors_le_const_mul_rpow`: elementary Hardy–Wright bound
  `τ(n) ≤ (max 1 (2 / (δ * log 2))) ^ ⌊2 ^ (1 / δ)⌋ * n ^ δ` for every `n ≥ 1` and `δ > 0`.
- `sixteen_mul_card_divisors_lt_rpow`: for `0 < ε < 1 / 2`, `L > exp (3 / ε) / log 2`,
  `N > 4 ^ (L - 1)`, and `1 ≤ m ≤ N`, we have `16 * τ(m) < N ^ ε`, validating the exact explicit
  threshold `K = exp (3 / ε) / log 2` in `main.tex` L375.
-/

public section

namespace Papers.arxiv_2406_04061

/-- Prime-power factor bound when `p ≥ 2 ^ (1 / δ)`: `(a + 1 : ℝ) / p ^ (δ * a) ≤ 1`. -/
private theorem divisor_factor_le_one {p a : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hp : (2 : ℝ) ^ (1 / δ) ≤ (p : ℝ)) :
    ((a : ℝ) + 1) / (p : ℝ) ^ (δ * (a : ℝ)) ≤ 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := lt_of_lt_of_le (by positivity) hp
  have h2_le_pδ : (2 : ℝ) ≤ (p : ℝ) ^ δ := by
    calc
      (2 : ℝ) = ((2 : ℝ) ^ (1 / δ)) ^ δ := by
        rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2), one_div_mul_cancel hδ.ne',
          Real.rpow_one]
      _ ≤ (p : ℝ) ^ δ := Real.rpow_le_rpow (by positivity) hp hδ.le
  have hpow : (2 : ℝ) ^ a ≤ (p : ℝ) ^ (δ * (a : ℝ)) := by
    calc
      (2 : ℝ) ^ a ≤ ((p : ℝ) ^ δ) ^ a := pow_le_pow_left₀ (by positivity) h2_le_pδ a
      _ = (p : ℝ) ^ (δ * (a : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
  have ha1 : (a : ℝ) + 1 ≤ (2 : ℝ) ^ a := by
    exact_mod_cast (Nat.lt_two_pow_self (n := a)).succ_le
  exact (div_le_one (Real.rpow_pos_of_pos hp_pos _)).mpr (le_trans ha1 hpow)

/-- Prime-power factor bound when `2 ≤ p` and `1 ≤ a`:
`(a + 1 : ℝ) / p ^ (δ * a) ≤ 2 / (δ * Real.log 2)`. -/
private theorem divisor_factor_le_small {p a : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hp : 2 ≤ p) (ha : 1 ≤ a) :
    ((a : ℝ) + 1) / (p : ℝ) ^ (δ * (a : ℝ)) ≤ 2 / (δ * Real.log 2) := by
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have haR : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hda : 0 < δ * (a : ℝ) * Real.log 2 := by positivity
  have hpow_ge : δ * (a : ℝ) * Real.log 2 ≤ (p : ℝ) ^ (δ * (a : ℝ)) := by
    calc
      δ * (a : ℝ) * Real.log 2 ≤ δ * (a : ℝ) * Real.log 2 + 1 := by linarith
      _ ≤ Real.exp (δ * (a : ℝ) * Real.log 2) := Real.add_one_le_exp _
      _ = (2 : ℝ) ^ (δ * (a : ℝ)) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm (Real.log 2)]
      _ ≤ (p : ℝ) ^ (δ * (a : ℝ)) :=
        Real.rpow_le_rpow (by positivity) hpR (by positivity)
  have hnum : (a : ℝ) + 1 ≤ 2 * (a : ℝ) := by linarith
  calc
    ((a : ℝ) + 1) / (p : ℝ) ^ (δ * (a : ℝ))
        ≤ (2 * (a : ℝ)) / (δ * (a : ℝ) * Real.log 2) := by
          exact div_le_div₀ (by positivity) hnum hda hpow_ge
    _ = 2 / (δ * Real.log 2) := by
          have ha_ne : (a : ℝ) ≠ 0 := by positivity
          field_simp [ha_ne]

/-- **Elementary divisor bound:** for every positive integer `n` and every real `δ > 0`,
`#n.divisors ≤ (max 1 (2 / (δ * log 2))) ^ ⌊2 ^ (1 / δ)⌋ * n ^ δ`. -/
theorem card_divisors_le_const_mul_rpow {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) :
    (n.divisors.card : ℝ) ≤
      (max 1 (2 / (δ * Real.log 2))) ^ (Nat.floor ((2 : ℝ) ^ (1 / δ))) * (n : ℝ) ^ δ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnr_pos : (0 : ℝ) < (n : ℝ) ^ δ := Real.rpow_pos_of_pos hn_pos δ
  rw [← div_le_iff₀ hnr_pos]
  have hcard : (n.divisors.card : ℝ) =
      ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
    rw [Nat.card_divisors hn.ne']
    push_cast
    rfl
  have hn_prod : (n : ℝ) ^ δ =
      ∏ p ∈ n.primeFactors, (p : ℝ) ^ (δ * (n.factorization p : ℝ)) := by
    have hfac := Nat.prod_primeFactors_pow_factorization hn.ne'
    have hcast : (n : ℝ) = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ (n.factorization p)) := by
      conv_lhs => rw [hfac]
      push_cast
      rfl
    rw [hcast, ← Real.finsetProd_rpow _ _ (fun p _ ↦ by positivity)]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    have hp_pos : (0 : ℝ) ≤ (p : ℝ) := by positivity
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos, mul_comm]
  rw [hcard, hn_prod, ← Finset.prod_div_distrib]
  set P := fun p : ℕ ↦ (p : ℝ) < (2 : ℝ) ^ (1 / δ)
  classical
  rw [← Finset.prod_filter_mul_prod_filter_not n.primeFactors P]
  set C := max (1 : ℝ) (2 / (δ * Real.log 2))
  have hC1 : 1 ≤ C := le_max_left _ _
  have hsmall_le :
      ∏ p ∈ n.primeFactors.filter P,
          ((n.factorization p : ℝ) + 1) / (p : ℝ) ^ (δ * (n.factorization p : ℝ)) ≤
        C ^ (Nat.floor ((2 : ℝ) ^ (1 / δ))) := by
    have hterm : ∀ p ∈ n.primeFactors.filter P,
        ((n.factorization p : ℝ) + 1) / (p : ℝ) ^ (δ * (n.factorization p : ℝ)) ≤ C := by
      intro p hp
      have hmem : p ∈ n.primeFactors := (Finset.mem_filter.mp hp).1
      have hprime : p.Prime := Nat.prime_of_mem_primeFactors hmem
      have ha : 1 ≤ n.factorization p :=
        Nat.Prime.factorization_pos_of_dvd hprime hn.ne' (Nat.dvd_of_mem_primeFactors hmem)
      exact le_trans (divisor_factor_le_small hδ hprime.two_le ha) (le_max_right _ _)
    have hprod_le :
        ∏ p ∈ n.primeFactors.filter P,
            ((n.factorization p : ℝ) + 1) / (p : ℝ) ^ (δ * (n.factorization p : ℝ)) ≤
          ∏ _p ∈ n.primeFactors.filter P, C := by
      exact Finset.prod_le_prod₀ (fun p _ ↦ by positivity) hterm
    rw [Finset.prod_const] at hprod_le
    have hcard_le : (n.primeFactors.filter P).card ≤ Nat.floor ((2 : ℝ) ^ (1 / δ)) := by
      have hsub : n.primeFactors.filter P ⊆ Finset.Icc 1 (Nat.floor ((2 : ℝ) ^ (1 / δ))) := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hmem, hlt⟩
        have hprime : p.Prime := Nat.prime_of_mem_primeFactors hmem
        exact Finset.mem_Icc.mpr ⟨hprime.one_le, Nat.le_floor hlt.le⟩
      calc
        (n.primeFactors.filter P).card
            ≤ (Finset.Icc 1 (Nat.floor ((2 : ℝ) ^ (1 / δ)))).card := Finset.card_le_card hsub
        _ = Nat.floor ((2 : ℝ) ^ (1 / δ)) := by simp
    exact le_trans hprod_le (pow_le_pow_right₀ hC1 hcard_le)
  have hlarge_le :
      ∏ p ∈ n.primeFactors.filter (fun p ↦ ¬ P p),
          ((n.factorization p : ℝ) + 1) / (p : ℝ) ^ (δ * (n.factorization p : ℝ)) ≤ 1 := by
    refine Finset.prod_le_one₀ (fun p _ ↦ by positivity) fun p hp ↦ ?_
    have hge : (2 : ℝ) ^ (1 / δ) ≤ (p : ℝ) := not_lt.mp (Finset.mem_filter.mp hp).2
    exact divisor_factor_le_one hδ hge
  calc
    (∏ p ∈ n.primeFactors.filter P,
        ((n.factorization p : ℝ) + 1) / (p : ℝ) ^ (δ * (n.factorization p : ℝ))) *
      (∏ p ∈ n.primeFactors.filter (fun p ↦ ¬ P p),
        ((n.factorization p : ℝ) + 1) / (p : ℝ) ^ (δ * (n.factorization p : ℝ)))
        ≤ C ^ (Nat.floor ((2 : ℝ) ^ (1 / δ))) * 1 := by
          exact mul_le_mul hsmall_le hlarge_le (Finset.prod_nonneg fun _ _ ↦ by positivity)
            (by positivity)
    _ = C ^ (Nat.floor ((2 : ℝ) ^ (1 / δ))) := mul_one _

/-- Analytic inequality for `t > 3`:
`4 * log 2 + exp t * log (4 * t) < 3 * (exp t)^2 / (4 * t)`. -/
private theorem exp_margin_ineq {t : ℝ} (ht : 3 < t) :
    4 * Real.log 2 + Real.exp t * Real.log (4 * t) <
      3 * (Real.exp t) ^ 2 / (4 * t) := by
  have hlog2_lt : Real.log 2 < 0.7 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have ht_pos : 0 < t := by linarith
  have hexp_pos : 0 < Real.exp t := Real.exp_pos t
  have hpoly : 1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 ≤ Real.exp t := by
    have hsum := Real.sum_le_exp_of_nonneg ht_pos.le 5
    simp [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith
  have hexp_gt_2t : 2 * t < Real.exp t := by
    have h1 : 2 * t < 1 + t + t ^ 2 / 2 := by nlinarith
    have h2 : 0 ≤ t ^ 3 / 6 + t ^ 4 / 24 := by positivity
    linarith
  have hlog4t : Real.log (4 * t) < t / 2 + 1.1 := by
    have hsplit : 4 * t = 2 ^ 3 * (t / 2) := by ring
    rw [hsplit, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have hsub : Real.log (t / 2) ≤ t / 2 - 1 := Real.log_le_sub_one_of_pos (by positivity)
    push_cast
    linarith
  have hterm1 : 16 * Real.log 2 * t < 6 * Real.exp t := by
    have h1 : 16 * Real.log 2 * t < 16 * 0.7 * t := by nlinarith
    have : 16 * 0.7 * t < 6 * (2 * t) := by linarith
    nlinarith
  have hterm2 : 4 * t * Real.log (4 * t) < 2 * t ^ 2 + 4.4 * t := by
    nlinarith
  have hmain : 6 + (2 * t ^ 2 + 4.4 * t) < 3 * Real.exp t := by
    have hgap : 6 + (2 * t ^ 2 + 4.4 * t) <
        3 * (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24) := by
      have ht3 : 27 < t ^ 3 := by nlinarith
      have ht4 : 81 < t ^ 4 := by nlinarith
      nlinarith
    linarith
  have hscaled : 16 * Real.log 2 * t + 4 * t * Real.exp t * Real.log (4 * t) <
      3 * (Real.exp t) ^ 2 := by
    have hA : 4 * t * Real.exp t * Real.log (4 * t) < (2 * t ^ 2 + 4.4 * t) * Real.exp t := by
      nlinarith
    have hB : 6 * Real.exp t + (2 * t ^ 2 + 4.4 * t) * Real.exp t < 3 * (Real.exp t) ^ 2 := by
      nlinarith
    linarith
  rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * t)]
  nlinarith

/-- **Explicit divisor bound validating `K = exp (3 / ε) / log 2` in Theorem 3.9**
(`main.tex` L375): for `0 < ε < 1 / 2`, `L > exp (3 / ε) / log 2`, `N > 4 ^ (L - 1)`, and
`1 ≤ m ≤ N`, we have `16 * #m.divisors < N ^ ε`. -/
theorem sixteen_mul_card_divisors_lt_rpow {ε : ℝ} (hε : 0 < ε) (hε_half : ε < 1 / 2)
    {L N m : ℕ} (hL : Real.exp (3 / ε) / Real.log 2 < (L : ℝ))
    (hN : 4 ^ (L - 1) < N) (hm : 1 ≤ m) (hmN : m ≤ N) :
    16 * (m.divisors.card : ℝ) < (N : ℝ) ^ ε := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt : 0.693 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog2_lt : Real.log 2 < 0.694 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have h3ε : 6 < 3 / ε := by
    rw [lt_div_iff₀ hε]
    linarith
  have hexp6 : (400 : ℝ) < Real.exp 6 := by
    have he : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hpow : (400 : ℝ) < (2.718 : ℝ) ^ 6 := by norm_num
    have h6 : Real.exp 6 = (Real.exp 1) ^ 6 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h6]
    exact lt_trans hpow (pow_lt_pow_left₀ he (by norm_num) (by decide))
  have hexp3ε : (400 : ℝ) < Real.exp (3 / ε) :=
    lt_trans hexp6 (Real.exp_lt_exp.mpr h3ε)
  have hL_ge : (571 : ℝ) < (L : ℝ) := by
    have : (571 : ℝ) < 400 / 0.694 := by norm_num
    have h2 : 400 / 0.694 < Real.exp (3 / ε) / Real.log 2 := by
      calc
        (400 : ℝ) / 0.694 < Real.exp (3 / ε) / 0.694 := by gcongr
        _ < Real.exp (3 / ε) / Real.log 2 := by gcongr
    linarith
  have hL1 : 1 ≤ L := by
    have : (1 : ℝ) < (L : ℝ) := by linarith
    exact_mod_cast this.le
  set y := Real.log (N : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := lt_of_le_of_lt (Nat.zero_le _) hN
    exact_mod_cast this
  have h4pow : ((4 ^ (L - 1) : ℕ) : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hy_gt : 2 * ((L : ℝ) - 1) * Real.log 2 < y := by
    have h4pos : (0 : ℝ) < ((4 ^ (L - 1) : ℕ) : ℝ) := by positivity
    have hlog_lt := Real.log_lt_log h4pos h4pow
    have hlog4 : Real.log ((4 ^ (L - 1) : ℕ) : ℝ) = 2 * ((L : ℝ) - 1) * Real.log 2 := by
      rw [Nat.cast_pow, Real.log_pow, Nat.cast_sub hL1]
      have h4eq : ((4 : ℕ) : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      rw [h4eq, Real.log_pow]
      push_cast
      ring
    linarith
  have hL_log2 : Real.exp (3 / ε) < (L : ℝ) * Real.log 2 := by
    exact (div_lt_iff₀ hlog2_pos).mp hL
  have hy_gt_exp : Real.exp (3 / ε) < y := by
    linarith
  have hy_pos : 0 < y := lt_trans (Real.exp_pos _) hy_gt_exp
  set u := Real.log y
  have hu_gt : 3 / ε < u := by
    have hlog := Real.log_lt_log (Real.exp_pos _) hy_gt_exp
    rwa [Real.log_exp] at hlog
  have hu6 : 6 < u := lt_trans h3ε hu_gt
  have hu_pos : 0 < u := by linarith
  set t := u / 2
  have ht3 : 3 < t := by dsimp [t]; linarith
  have hexp_t_sq : (Real.exp t) ^ 2 = y := by
    rw [← Real.exp_nat_mul]
    have h2t : (2 : ℕ) * t = u := by dsimp [t]; ring
    rw [h2t]
    exact Real.exp_log hy_pos
  set δ := 3 / (2 * u)
  have hδ_pos : 0 < δ := by positivity
  have hdiv := card_divisors_le_const_mul_rpow hm hδ_pos
  have hC_lt : max (1 : ℝ) (2 / (δ * Real.log 2)) < 2 * u := by
    have hval : 2 / (δ * Real.log 2) = 4 * u / (3 * Real.log 2) := by
      dsimp [δ]
      field_simp [hu_pos.ne', hlog2_pos.ne']
      ring
    have hlt1 : (1 : ℝ) < 2 * u := by linarith
    have hlt2 : 2 / (δ * Real.log 2) < 2 * u := by
      rw [hval, div_lt_iff₀ (by positivity : (0 : ℝ) < 3 * Real.log 2)]
      nlinarith
    exact max_lt hlt1 hlt2
  have h2pow_lt : (2 : ℝ) ^ (1 / δ) < Real.exp t := by
    have hexp_eq : (2 : ℝ) ^ (1 / δ) = Real.exp (u * (2 * Real.log 2 / 3)) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      congr 1
      dsimp [δ]
      field_simp [hu_pos.ne']
    rw [hexp_eq]
    apply Real.exp_lt_exp.mpr
    dsimp [t]
    nlinarith
  have hfloor_lt : (Nat.floor ((2 : ℝ) ^ (1 / δ)) : ℝ) < Real.exp t :=
    lt_of_le_of_lt (Nat.floor_le (by positivity)) h2pow_lt
  have hbase_pos : 0 < max (1 : ℝ) (2 / (δ * Real.log 2)) := by positivity
  have htau_pos : (0 : ℝ) < (m.divisors.card : ℝ) := by
    have hpos : 0 < m.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
    exact_mod_cast hpos
  have hm_le_N : (m : ℝ) ^ δ ≤ (N : ℝ) ^ δ :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast hmN) hδ_pos.le
  have hlog_lhs : Real.log (16 * (m.divisors.card : ℝ)) <
      4 * Real.log 2 + Real.exp t * Real.log (4 * t) + 3 * y / (2 * u) := by
    have h16_le : 16 * (m.divisors.card : ℝ) ≤
        16 * ((max 1 (2 / (δ * Real.log 2))) ^ (Nat.floor ((2 : ℝ) ^ (1 / δ))) * (N : ℝ) ^ δ) := by
      have h1 := le_trans hdiv (mul_le_mul_of_nonneg_left hm_le_N (by positivity))
      linarith
    have hlog_le := Real.log_le_log (by positivity) h16_le
    have hlog_rhs :
        Real.log (16 * ((max 1 (2 / (δ * Real.log 2))) ^ (Nat.floor ((2 : ℝ) ^ (1 / δ))) *
          (N : ℝ) ^ δ)) =
        4 * Real.log 2 +
          (Nat.floor ((2 : ℝ) ^ (1 / δ)) : ℝ) * Real.log (max 1 (2 / (δ * Real.log 2))) +
          δ * y := by
      rw [Real.log_mul (by norm_num) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_rpow hN_pos]
      have hlog16 : Real.log 16 = 4 * Real.log 2 := by
        have h16 : (16 : ℝ) = 2 ^ 4 := by norm_num
        rw [h16, Real.log_pow]
        push_cast
        rfl
      rw [hlog16]
      dsimp only [y]
      ring
    rw [hlog_rhs] at hlog_le
    have hlogC : Real.log (max 1 (2 / (δ * Real.log 2))) < Real.log (4 * t) := by
      have h2u : 2 * u = 4 * t := by dsimp [t]; ring
      rw [← h2u]
      exact Real.log_lt_log hbase_pos hC_lt
    have hlog4t_pos : 0 < Real.log (4 * t) := Real.log_pos (by linarith)
    have hprod_lt : (Nat.floor ((2 : ℝ) ^ (1 / δ)) : ℝ) *
        Real.log (max 1 (2 / (δ * Real.log 2))) < Real.exp t * Real.log (4 * t) := by
      calc
        (Nat.floor ((2 : ℝ) ^ (1 / δ)) : ℝ) * Real.log (max 1 (2 / (δ * Real.log 2)))
            ≤ (Nat.floor ((2 : ℝ) ^ (1 / δ)) : ℝ) * Real.log (4 * t) :=
              mul_le_mul_of_nonneg_left hlogC.le (by positivity)
        _ < Real.exp t * Real.log (4 * t) :=
              mul_lt_mul_of_pos_right hfloor_lt hlog4t_pos
    have hδy : δ * y = 3 * y / (2 * u) := by
      dsimp [δ]
      ring
    linarith
  have hmargin := exp_margin_ineq ht3
  have hmargin_y : 4 * Real.log 2 + Real.exp t * Real.log (4 * t) < 3 * y / (2 * u) := by
    have h4t : 4 * t = 2 * u := by dsimp [t]; ring
    calc
      4 * Real.log 2 + Real.exp t * Real.log (4 * t)
          < 3 * (Real.exp t) ^ 2 / (4 * t) := hmargin
      _ = 3 * y / (2 * u) := by rw [hexp_t_sq, h4t]
  have hlog_total : Real.log (16 * (m.divisors.card : ℝ)) < Real.log ((N : ℝ) ^ ε) := by
    rw [Real.log_rpow hN_pos]
    change Real.log (16 * (m.divisors.card : ℝ)) < ε * y
    have h3u_lt : 3 / u < ε := by
      rw [div_lt_iff₀ hu_pos]
      have h1 := (div_lt_iff₀ hε).mp hu_gt
      linarith
    have hbound : 3 * y / u < ε * y := by
      have : 3 * y / u = (3 / u) * y := by ring
      rw [this]
      exact mul_lt_mul_of_pos_right h3u_lt hy_pos
    have hsum : 3 * y / (2 * u) + 3 * y / (2 * u) = 3 * y / u := by ring
    linarith
  exact (Real.log_lt_log_iff (by positivity) (Real.rpow_pos_of_pos hN_pos ε)).mp hlog_total

end Papers.arxiv_2406_04061
