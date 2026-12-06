module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arya Chandran, Vishnu Namboothiri K, "Some
   asymptotic formulae involving Cohen-Ramanujan expansions", arXiv:2411.11890,
   https://arxiv.org/abs/2411.11890. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.CohenRamanujan.DirichletSeries
public import Papers.arxiv_2411_11890.Defs
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

import Papers.arxiv_2411_11890.Asymptotics
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# Divisor-Sum Correlation Application (`arXiv:2411.11890`, Corollary 3.4)

This module proves the normalized power-divisor-sum correlation application of
Chandran–Namboothiri (`arXiv:2411.11890`):

- **Corollary 3.4**: `realPowerSigma_neg_one_eq_div_rpow`,
  `hasAbsConvCohenRamanujanExpansion_realPowerSigma_div_rpow`,
  `tendsto_inv_mul_sum_sigma_div_rpow_mul_shift`, `isEquivalent_sum_sigma_div_rpow_mul_shift`,
  and the $s = 1$ specialization `tendsto_inv_mul_sum_sigma_div_rpow_mul_shift_one`, proving
  $\sum_{n \le N} \frac{\sigma_{as}(n)}{n^{as}} \frac{\sigma_{bs}(n + h)}{(n + h)^{bs}} \sim
  N \frac{\zeta(as + 1) \zeta(bs + 1)}{\zeta((a + b)s + 2)} \sigma_{-(a + b)s - 1}(h)$ for
  $a, b > 1/2$, $s \ge 1$, and $h \ge 1$, alongside the $s = 2$ discrepancy checks
  `coro_3_4_claimed_constant_ne_actual_at_s_eq_two` and
  `not_isEquivalent_coro_3_4_claimed_at_s_eq_two`.
-/

public section

namespace Papers.arxiv_2411_11890

open Filter Finset PaperLib
open scoped Topology Asymptotics

/-! ### Corollary 3.4: Shifted Correlation of Normalized Power-Divisor Sums -/

section Corollary34

private lemma isEquivalent_of_tendsto_inv_mul {a : ℕ → ℂ} {limVal : ℂ}
    (ht : Tendsto (fun N : ℕ ↦ ((N : ℂ))⁻¹ * a N) atTop (𝓝 limVal)) (hlim : limVal ≠ 0) :
    a ~[atTop] (fun N : ℕ ↦ (N : ℂ) * limVal) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have ht' := ht.div_const limVal
  rw [div_self hlim] at ht'
  refine ht'.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : ((N : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [Pi.div_apply]
  rw [div_eq_inv_mul, div_eq_inv_mul, mul_inv, ← mul_assoc]
  ring

private lemma summable_pnat_rpow_neg {α : ℝ} (hα : 1 < α) :
    Summable (fun r : ℕ+ ↦ ((r : ℕ) : ℝ) ^ (-α)) := by
  have h1 : Summable (fun n : ℕ ↦ ((n : ℝ)) ^ (-α)) :=
    (Real.summable_nat_rpow_inv.mpr hα).congr fun n ↦ by
      rw [Real.rpow_neg (Nat.cast_nonneg n), inv_eq_one_div, one_div]
  exact h1.comp_injective PNat.coe_injective

/-- For every $n \ge 1$ and $u \in \mathbb{R}$,
$\sigma_{-u, 1}^{\mathbb{R}}(n) = \frac{\sigma_u(n)}{n^u} =
\frac{1}{n^u} \sum_{d \mid n} d^u$. -/
theorem realPowerSigma_neg_one_eq_div_rpow {u : ℝ} {n : ℕ} (hn : 1 ≤ n) :
    ArithmeticFunction.realPowerSigma (-u) 1 n =
      (∑ d ∈ n.divisors, (d : ℝ) ^ u) / (n : ℝ) ^ u := by
  have hn0 : n ≠ 0 := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [ArithmeticFunction.realPowerSigma_apply, Nat.powDivisors_one_left]
  simp only [pow_one]
  rw [Finset.sum_div]
  refine Finset.sum_bij (fun d _ ↦ n / d) ?_ ?_ ?_ ?_
  · intro d hd
    exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hn0⟩
  · intro d₁ hd₁ d₂ hd₂ heq
    have h1 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd₁)
    have h2 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd₂)
    have hpos : 0 < n / d₁ := Nat.div_pos (Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hd₁))
      (Nat.pos_of_mem_divisors hd₁)
    rw [heq] at h1
    nlinarith
  · intro d hd
    exact ⟨n / d, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hn0⟩,
      Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hn0⟩
  · intro d hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hd)
    have hmul : (d : ℝ) * ((n / d : ℕ) : ℝ) = (n : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    have hdiv_eq : ((n / d : ℕ) : ℝ) = (n : ℝ) / (d : ℝ) := by
      rw [← hmul, mul_div_cancel_left₀ _ hd_pos.ne']
    rw [hdiv_eq, Real.div_rpow hn_pos.le hd_pos.le, Real.rpow_neg hd_pos.le, inv_eq_one_div]
    field_simp [(Real.rpow_pos_of_pos hd_pos u).ne', (Real.rpow_pos_of_pos hn_pos u).ne']

/-- For $u > 0$, the normalized divisor sum $\sigma_{-u}(n) = \sigma_u(n) / n^u$ admits an
absolutely convergent $s = 1$ Ramanujan expansion with coefficients
$\widehat{f}(r) = \zeta(u + 1) / r^{u + 1}$. -/
theorem hasAbsConvCohenRamanujanExpansion_realPowerSigma_div_rpow {u : ℝ} (hu : 0 < u) :
    HasAbsConvCohenRamanujanExpansion 1
      (fun n ↦ (ArithmeticFunction.realPowerSigma (-u) 1 n : ℂ))
      (fun r ↦ if r = 0 then 0 else
        riemannZeta (((u + 1 : ℝ) : ℂ)) / ((r : ℂ) ^ (((u + 1 : ℝ) : ℂ)))) := by
  rw [hasAbsConvCohenRamanujanExpansion_def]
  intro n hn
  have htsum := Complex.tsum_cohenRamanujanSum_div_rpow le_rfl hn hu
  simp only [Nat.cast_one, mul_one] at htsum
  have hsummable :
      Summable (fun r : ℕ+ ↦
        ‖(if (r : ℕ) = 0 then 0 else
            riemannZeta (((u + 1 : ℝ) : ℂ)) / (((r : ℕ) : ℂ) ^ (((u + 1 : ℝ) : ℂ)))) *
          Complex.cohenRamanujanSum 1 r (n : ℤ)‖) := by
    have hbase : Summable (fun r : ℕ+ ↦
        (‖riemannZeta (((u + 1 : ℝ) : ℂ))‖ *
          (ArithmeticFunction.powerSigma 1 1 n : ℝ)) * ((r : ℕ) : ℝ) ^ (-(u + 1))) :=
      (summable_pnat_rpow_neg (by linarith : 1 < u + 1)).mul_left _
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun r ↦ ?_) hbase
    have hr0 : (r : ℕ) ≠ 0 := r.ne_zero
    have hr_pos : (0 : ℝ) < (r : ℕ) := Nat.cast_pos.mpr r.2
    simp only [hr0, ↓reduceIte, norm_mul, norm_div]
    have hcpow_norm : ‖((r : ℕ) : ℂ) ^ (((u + 1 : ℝ) : ℂ))‖ =
        ((r : ℕ) : ℝ) ^ (u + 1) := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hr_pos]
      simp
    rw [hcpow_norm, div_eq_mul_inv, ← Real.rpow_neg hr_pos.le]
    have hcr := Complex.norm_cohenRamanujanSum_le_powerSigma (r := (r : ℕ)) le_rfl hn
    calc ‖riemannZeta (((u + 1 : ℝ) : ℂ))‖ * (((r : ℕ) : ℝ) ^ (-(u + 1))) *
          ‖Complex.cohenRamanujanSum 1 r (n : ℤ)‖
        ≤ ‖riemannZeta (((u + 1 : ℝ) : ℂ))‖ * (((r : ℕ) : ℝ) ^ (-(u + 1))) *
            (ArithmeticFunction.powerSigma 1 1 n : ℝ) :=
          mul_le_mul_of_nonneg_left hcr (by positivity)
      _ = (‖riemannZeta (((u + 1 : ℝ) : ℂ))‖ *
            (ArithmeticFunction.powerSigma 1 1 n : ℝ)) * ((r : ℕ) : ℝ) ^ (-(u + 1)) := by ring
  refine ⟨hsummable, ?_⟩
  rw [htsum, ← tsum_mul_left]
  refine tsum_congr fun r ↦ ?_
  have hr0 : (r : ℕ) ≠ 0 := r.ne_zero
  simp only [hr0, ↓reduceIte]
  ring

private lemma exists_sigma_zero_le_mul_rpow {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (ArithmeticFunction.sigma 0 n : ℝ) ≤ C * (n : ℝ) ^ δ := by
  obtain ⟨k, hk_lt⟩ := exists_nat_one_div_lt hδ
  set m : ℕ := k + 1
  have hk1 : 1 ≤ m := Nat.le_add_left 1 k
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hk1
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk1
  refine ⟨((m : ℝ)) ^ (2 ^ m), by positivity, fun n hn1 ↦ ?_⟩
  have hn0 : n ≠ 0 := by omega
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  rw [ArithmeticFunction.sigma_zero_apply, Nat.card_divisors hn0, Nat.cast_prod]
  have hfactor : ∀ p ∈ n.primeFactors,
      ((n.factorization p + 1 : ℕ) : ℝ) ≤
        (if p < 2 ^ m then (m : ℝ) else 1) * ((p : ℝ) ^ (n.factorization p)) ^ ((1 : ℝ) / m) := by
    intro p hp
    have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    set a : ℕ := n.factorization p
    have hpow_eq : ((p : ℝ) ^ a) ^ ((1 : ℝ) / m) = (p : ℝ) ^ ((a : ℝ) / m) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le, mul_one_div]
    rw [hpow_eq]
    by_cases hlt : p < 2 ^ m
    · simp only [hlt, ↓reduceIte]
      set q : ℕ := a / m
      have hmod : a % m < m := Nat.mod_lt a hk1
      have hdiv : m * q + a % m = a := Nat.div_add_mod a m
      have hq2 : q + 1 ≤ 2 ^ q := Nat.lt_two_pow_self
      have ha_le : a + 1 ≤ m * 2 ^ q := by
        have h1 : a + 1 ≤ m * (q + 1) := by nlinarith
        exact h1.trans (Nat.mul_le_mul_left m hq2)
      have hcast : ((a + 1 : ℕ) : ℝ) ≤ (m : ℝ) * (2 : ℝ) ^ q := by exact_mod_cast ha_le
      have hq_le : (q : ℝ) ≤ (a : ℝ) / m := by
        rw [le_div_iff₀' hm_pos]
        exact_mod_cast Nat.mul_div_le a m
      have h2_le : (2 : ℝ) ^ q ≤ (p : ℝ) ^ ((a : ℝ) / m) := by
        calc (2 : ℝ) ^ q = (2 : ℝ) ^ (q : ℝ) := (Real.rpow_natCast 2 q).symm
          _ ≤ (2 : ℝ) ^ ((a : ℝ) / m) := Real.rpow_le_rpow_of_exponent_le one_le_two hq_le
          _ ≤ (p : ℝ) ^ ((a : ℝ) / m) := Real.rpow_le_rpow zero_le_two hp2 (by positivity)
      exact hcast.trans (mul_le_mul_of_nonneg_left h2_le (by positivity))
    · simp only [hlt, ↓reduceIte, one_mul]
      have ha2 : ((a + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ a := by
        exact_mod_cast (Nat.lt_two_pow_self : a < 2 ^ a)
      have h2a : (2 : ℝ) ^ a = ((2 : ℝ) ^ m) ^ ((a : ℝ) / m) := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
        congr 1
        field_simp [hm_pos.ne']
      have h2p : ((2 : ℝ) ^ m) ^ ((a : ℝ) / m) ≤ (p : ℝ) ^ ((a : ℝ) / m) :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast (not_lt.mp hlt)) (by positivity)
      exact ha2.trans (h2a ▸ h2p)
  have hprod_rpow :
      (∏ p ∈ n.primeFactors, ((p : ℝ) ^ (n.factorization p)) ^ ((1 : ℝ) / m)) =
        (∏ p ∈ n.primeFactors, (p : ℝ) ^ (n.factorization p)) ^ ((1 : ℝ) / m) := by
    induction n.primeFactors using Finset.induction_on with
    | empty => simp
    | @insert p s hp ih =>
      rw [Finset.prod_insert hp, Finset.prod_insert hp, ih,
        Real.mul_rpow (by positivity) (Finset.prod_nonneg fun _ _ ↦ by positivity)]
  calc ∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ)
      ≤ ∏ p ∈ n.primeFactors,
          ((if p < 2 ^ m then (m : ℝ) else 1) *
            ((p : ℝ) ^ (n.factorization p)) ^ ((1 : ℝ) / m)) := by
        gcongr with p hp
        exact hfactor p hp
    _ = (∏ p ∈ n.primeFactors, (if p < 2 ^ m then (m : ℝ) else 1)) *
          (∏ p ∈ n.primeFactors, ((p : ℝ) ^ (n.factorization p)) ^ ((1 : ℝ) / m)) :=
        Finset.prod_mul_distrib
    _ ≤ (m : ℝ) ^ (2 ^ m) * (n : ℝ) ^ δ := by
        refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
        · rw [← Finset.prod_filter, Finset.prod_const]
          refine pow_le_pow_right₀ hm1 ?_
          have hsub : n.primeFactors.filter (· < 2 ^ m) ⊆ Finset.range (2 ^ m) := fun p hp ↦
            Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
          exact (Finset.card_le_card hsub).trans (by simp)
        · rw [hprod_rpow]
          have hnat : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
            Nat.factorization_inj
              (Finset.prod_ne_zero_iff.mpr fun p hp ↦
                pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)
              hn0
              (Nat.factorization_prod_pow_eq_self fun p hp ↦ Nat.prime_of_mem_primeFactors hp)
          have hprod_n : ∏ p ∈ n.primeFactors, (p : ℝ) ^ (n.factorization p) = (n : ℝ) := by
            exact_mod_cast hnat
          have hm_lt : (1 : ℝ) / m < δ := by simpa [m] using hk_lt
          rw [hprod_n]
          exact Real.rpow_le_rpow_of_exponent_le hn_ge1 hm_lt.le

private lemma summable_double_sigma_coeff {u v : ℝ} (hu : 1 / 2 < u) (hv : 1 / 2 < v) :
    Summable (fun p : ℕ+ × ℕ+ ↦
      ‖if (p.1 : ℕ) = 0 then 0 else
          riemannZeta (((u + 1 : ℝ) : ℂ)) / (((p.1 : ℕ) : ℂ) ^ (((u + 1 : ℝ) : ℂ)))‖ *
        ‖if (p.2 : ℕ) = 0 then 0 else
          riemannZeta (((v + 1 : ℝ) : ℂ)) / (((p.2 : ℕ) : ℂ) ^ (((v + 1 : ℝ) : ℂ)))‖ *
        ((p.1 ^ 1 * p.2 ^ 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
        (ArithmeticFunction.powDivisorCount 1 (p.1 ^ 1) : ℝ) *
        (ArithmeticFunction.powDivisorCount 1 (p.2 ^ 1) : ℝ)) := by
  set δ₁ : ℝ := (u - 1 / 2) / 2
  set δ₂ : ℝ := (v - 1 / 2) / 2
  have hδ₁ : 0 < δ₁ := by dsimp only [δ₁]; linarith
  have hδ₂ : 0 < δ₂ := by dsimp only [δ₂]; linarith
  obtain ⟨C₁, hC₁, htau₁⟩ := exists_sigma_zero_le_mul_rpow hδ₁
  obtain ⟨C₂, hC₂, htau₂⟩ := exists_sigma_zero_le_mul_rpow hδ₂
  have hu1 : 1 < u + 1 / 2 - δ₁ := by dsimp only [δ₁]; linarith
  have hv1 : 1 < v + 1 / 2 - δ₂ := by dsimp only [δ₂]; linarith
  have h1 : Summable (fun r : ℕ+ ↦
      (‖riemannZeta (((u + 1 : ℝ) : ℂ))‖ * C₁) * ((r : ℕ) : ℝ) ^ (-(u + 1 / 2 - δ₁))) :=
    (summable_pnat_rpow_neg hu1).mul_left _
  have h2 : Summable (fun k : ℕ+ ↦
      (‖riemannZeta (((v + 1 : ℝ) : ℂ))‖ * C₂) * ((k : ℕ) : ℝ) ^ (-(v + 1 / 2 - δ₂))) :=
    (summable_pnat_rpow_neg hv1).mul_left _
  have hprod := h1.mul_of_nonneg h2 (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun p ↦ ?_) hprod
  have hp1_pos : (0 : ℝ) < (p.1 : ℕ) := Nat.cast_pos.mpr p.1.2
  have hp2_pos : (0 : ℝ) < (p.2 : ℕ) := Nat.cast_pos.mpr p.2.2
  have ht1 : (ArithmeticFunction.powDivisorCount 1 (p.1 ^ 1) : ℝ) ≤
      C₁ * ((p.1 : ℕ) : ℝ) ^ δ₁ := by
    rw [pow_one, ArithmeticFunction.powDivisorCount_one_left]
    exact htau₁ (p.1 : ℕ) p.1.2
  have ht2 : (ArithmeticFunction.powDivisorCount 1 (p.2 ^ 1) : ℝ) ≤
      C₂ * ((p.2 : ℕ) : ℝ) ^ δ₂ := by
    rw [pow_one, ArithmeticFunction.powDivisorCount_one_left]
    exact htau₂ (p.2 : ℕ) p.2.2
  have hrpow_split :
      ((p.1 ^ 1 * p.2 ^ 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) =
        ((p.1 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) * ((p.2 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := by
    simp only [pow_one, Nat.cast_mul]
    exact Real.mul_rpow hp1_pos.le hp2_pos.le
  simp only [p.1.ne_zero, p.2.ne_zero, ↓reduceIte, norm_div]
  have hn1 : ‖((p.1 : ℕ) : ℂ) ^ (((u + 1 : ℝ) : ℂ))‖ = ((p.1 : ℕ) : ℝ) ^ (u + 1) := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp1_pos]; simp
  have hn2 : ‖((p.2 : ℕ) : ℂ) ^ (((v + 1 : ℝ) : ℂ))‖ = ((p.2 : ℕ) : ℝ) ^ (v + 1) := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp2_pos]; simp
  rw [hn1, hn2, hrpow_split]
  have heq1 : ((p.1 : ℕ) : ℝ) ^ (-(u + 1 / 2 - δ₁)) =
      (((p.1 : ℕ) : ℝ) ^ (u + 1))⁻¹ * ((p.1 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
        ((p.1 : ℕ) : ℝ) ^ δ₁ := by
    calc ((p.1 : ℕ) : ℝ) ^ (-(u + 1 / 2 - δ₁))
        = ((p.1 : ℕ) : ℝ) ^ (-(u + 1) + (1 : ℝ) / 2 + δ₁) := by congr 1; ring
      _ = ((p.1 : ℕ) : ℝ) ^ (-(u + 1) + (1 : ℝ) / 2) * ((p.1 : ℕ) : ℝ) ^ δ₁ :=
          Real.rpow_add hp1_pos _ _
      _ = ((p.1 : ℕ) : ℝ) ^ (-(u + 1)) * ((p.1 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
            ((p.1 : ℕ) : ℝ) ^ δ₁ := by
          rw [Real.rpow_add hp1_pos]
      _ = (((p.1 : ℕ) : ℝ) ^ (u + 1))⁻¹ * ((p.1 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
            ((p.1 : ℕ) : ℝ) ^ δ₁ := by
          rw [Real.rpow_neg hp1_pos.le]
  have heq2 : ((p.2 : ℕ) : ℝ) ^ (-(v + 1 / 2 - δ₂)) =
      (((p.2 : ℕ) : ℝ) ^ (v + 1))⁻¹ * ((p.2 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
        ((p.2 : ℕ) : ℝ) ^ δ₂ := by
    calc ((p.2 : ℕ) : ℝ) ^ (-(v + 1 / 2 - δ₂))
        = ((p.2 : ℕ) : ℝ) ^ (-(v + 1) + (1 : ℝ) / 2 + δ₂) := by congr 1; ring
      _ = ((p.2 : ℕ) : ℝ) ^ (-(v + 1) + (1 : ℝ) / 2) * ((p.2 : ℕ) : ℝ) ^ δ₂ :=
          Real.rpow_add hp2_pos _ _
      _ = ((p.2 : ℕ) : ℝ) ^ (-(v + 1)) * ((p.2 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
            ((p.2 : ℕ) : ℝ) ^ δ₂ := by
          rw [Real.rpow_add hp2_pos]
      _ = (((p.2 : ℕ) : ℝ) ^ (v + 1))⁻¹ * ((p.2 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
            ((p.2 : ℕ) : ℝ) ^ δ₂ := by
          rw [Real.rpow_neg hp2_pos.le]
  calc ‖riemannZeta (((u + 1 : ℝ) : ℂ))‖ / ((p.1 : ℕ) : ℝ) ^ (u + 1) *
          (‖riemannZeta (((v + 1 : ℝ) : ℂ))‖ / ((p.2 : ℕ) : ℝ) ^ (v + 1)) *
          (((p.1 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) * ((p.2 : ℕ) : ℝ) ^ ((1 : ℝ) / 2)) *
          (ArithmeticFunction.powDivisorCount 1 (p.1 ^ 1) : ℝ) *
          (ArithmeticFunction.powDivisorCount 1 (p.2 ^ 1) : ℝ)
      ≤ ‖riemannZeta (((u + 1 : ℝ) : ℂ))‖ / ((p.1 : ℕ) : ℝ) ^ (u + 1) *
          (‖riemannZeta (((v + 1 : ℝ) : ℂ))‖ / ((p.2 : ℕ) : ℝ) ^ (v + 1)) *
          (((p.1 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) * ((p.2 : ℕ) : ℝ) ^ ((1 : ℝ) / 2)) *
          (C₁ * ((p.1 : ℕ) : ℝ) ^ δ₁) * (C₂ * ((p.2 : ℕ) : ℝ) ^ δ₂) := by gcongr
    _ = ((‖riemannZeta (((u + 1 : ℝ) : ℂ))‖ * C₁) *
          ((((p.1 : ℕ) : ℝ) ^ (u + 1))⁻¹ * ((p.1 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
            ((p.1 : ℕ) : ℝ) ^ δ₁)) *
          ((‖riemannZeta (((v + 1 : ℝ) : ℂ))‖ * C₂) *
            ((((p.2 : ℕ) : ℝ) ^ (v + 1))⁻¹ * ((p.2 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
              ((p.2 : ℕ) : ℝ) ^ δ₂)) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]; ring
    _ = ((‖riemannZeta (((u + 1 : ℝ) : ℂ))‖ * C₁) * ((p.1 : ℕ) : ℝ) ^ (-(u + 1 / 2 - δ₁))) *
          ((‖riemannZeta (((v + 1 : ℝ) : ℂ))‖ * C₂) * ((p.2 : ℕ) : ℝ) ^ (-(v + 1 / 2 - δ₂))) := by
        rw [← heq1, ← heq2]

/-- **Corollary 3.4 (general $s \ge 1$, mean-value formula)**: for $a, b > 1/2$, $s \ge 1$, and
$h \ge 1$,
$\lim_{N \to \infty} \frac{1}{N} \sum_{n=1}^N \frac{\sigma_{as}(n)}{n^{as}}
\frac{\sigma_{bs}(n + h)}{(n + h)^{bs}} =
\frac{\zeta(as + 1) \zeta(bs + 1)}{\zeta((a + b)s + 2)} \sigma_{-(a + b)s - 1}(h)$,
where $\sigma_{-w}(n) = \sigma_{-w, 1}^{\mathbb{R}}(n) = \sum_{d \mid n} d^{-w}$. -/
theorem tendsto_inv_mul_sum_sigma_div_rpow_mul_shift {a b : ℝ} (ha : 1 / 2 < a) (hb : 1 / 2 < b)
    {s h : ℕ} (hs : 1 ≤ s) (hh : 1 ≤ h) :
    Tendsto (fun N : ℕ ↦ ((N : ℂ))⁻¹ *
      ∑ n ∈ Finset.Icc 1 N,
        (ArithmeticFunction.realPowerSigma (-(a * (s : ℝ))) 1 n : ℂ) *
          (ArithmeticFunction.realPowerSigma (-(b * (s : ℝ))) 1 (n + h) : ℂ)) atTop
      (𝓝 ((riemannZeta (((a * (s : ℝ) + 1 : ℝ) : ℂ)) *
            riemannZeta (((b * (s : ℝ) + 1 : ℝ) : ℂ)) /
            riemannZeta ((((a + b) * (s : ℝ) + 2 : ℝ) : ℂ))) *
          (ArithmeticFunction.realPowerSigma (-((a + b) * (s : ℝ) + 1)) 1 h : ℂ))) := by
  have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have has : 1 / 2 < a * (s : ℝ) := by nlinarith
  have hbs : 1 / 2 < b * (s : ℝ) := by nlinarith
  have habs_pos : 0 < (a + b) * (s : ℝ) + 1 := by linarith
  have hzeta_ab0 : riemannZeta ((((a + b) * (s : ℝ) + 2 : ℝ) : ℂ)) ≠ 0 :=
    riemannZeta_ne_zero_of_one_lt_re (by simp; linarith)
  have ht := tendsto_inv_mul_sum_mul_shift le_rfl
    (hasAbsConvCohenRamanujanExpansion_realPowerSigma_div_rpow (by linarith : 0 < a * (s : ℝ)))
    (hasAbsConvCohenRamanujanExpansion_realPowerSigma_div_rpow (by linarith : 0 < b * (s : ℝ)))
    (summable_double_sigma_coeff has hbs) h
  have htsum_h := Complex.tsum_cohenRamanujanSum_div_rpow le_rfl hh habs_pos
  simp only [Nat.cast_one, mul_one] at htsum_h
  have h_id :
      (∑' r : ℕ+,
        (if (r : ℕ) = 0 then 0 else
            riemannZeta (((a * (s : ℝ) + 1 : ℝ) : ℂ)) /
              (((r : ℕ) : ℂ) ^ (((a * (s : ℝ) + 1 : ℝ) : ℂ)))) *
          (if (r : ℕ) = 0 then 0 else
            riemannZeta (((b * (s : ℝ) + 1 : ℝ) : ℂ)) /
              (((r : ℕ) : ℂ) ^ (((b * (s : ℝ) + 1 : ℝ) : ℂ)))) *
          Complex.cohenRamanujanSum 1 r (h : ℤ)) =
        (riemannZeta (((a * (s : ℝ) + 1 : ℝ) : ℂ)) *
          riemannZeta (((b * (s : ℝ) + 1 : ℝ) : ℂ)) /
          riemannZeta ((((a + b) * (s : ℝ) + 2 : ℝ) : ℂ))) *
        (ArithmeticFunction.realPowerSigma (-((a + b) * (s : ℝ) + 1)) 1 h : ℂ) := by
    have hterm_eq : ∀ r : ℕ+,
        (if (r : ℕ) = 0 then 0 else
            riemannZeta (((a * (s : ℝ) + 1 : ℝ) : ℂ)) /
              (((r : ℕ) : ℂ) ^ (((a * (s : ℝ) + 1 : ℝ) : ℂ)))) *
          (if (r : ℕ) = 0 then 0 else
            riemannZeta (((b * (s : ℝ) + 1 : ℝ) : ℂ)) /
              (((r : ℕ) : ℂ) ^ (((b * (s : ℝ) + 1 : ℝ) : ℂ)))) *
          Complex.cohenRamanujanSum 1 r (h : ℤ) =
        (riemannZeta (((a * (s : ℝ) + 1 : ℝ) : ℂ)) *
          riemannZeta (((b * (s : ℝ) + 1 : ℝ) : ℂ))) *
          (Complex.cohenRamanujanSum 1 r (h : ℤ) /
            (((r : ℕ) : ℂ) ^ ((((a + b) * (s : ℝ) + 1 + 1 : ℝ) : ℂ)))) := by
      intro r
      have hr_pos : (0 : ℝ) < (r : ℕ) := Nat.cast_pos.mpr r.2
      have hcpow_mul :
          (((r : ℕ) : ℂ) ^ (((a * (s : ℝ) + 1 : ℝ) : ℂ))) *
            (((r : ℕ) : ℂ) ^ (((b * (s : ℝ) + 1 : ℝ) : ℂ))) =
            (((r : ℕ) : ℂ) ^ ((((a + b) * (s : ℝ) + 1 + 1 : ℝ) : ℂ))) := by
        rw [← Complex.ofReal_natCast,
          ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hr_pos.ne')]
        congr 1
        push_cast
        ring
      simp only [r.ne_zero, ↓reduceIte]
      rw [div_mul_div_comm, hcpow_mul]
      ring
    simp_rw [hterm_eq, tsum_mul_left, htsum_h]
    have hzeta_eq :
        riemannZeta ((((a + b) * (s : ℝ) + 1 + 1 : ℝ) : ℂ)) =
          riemannZeta ((((a + b) * (s : ℝ) + 2 : ℝ) : ℂ)) := by
      congr 1; push_cast; ring
    rw [hzeta_eq]
    have hmul_div :
        riemannZeta (((a * (s : ℝ) + 1 : ℝ) : ℂ)) *
          riemannZeta (((b * (s : ℝ) + 1 : ℝ) : ℂ)) =
        (riemannZeta (((a * (s : ℝ) + 1 : ℝ) : ℂ)) *
          riemannZeta (((b * (s : ℝ) + 1 : ℝ) : ℂ)) /
          riemannZeta ((((a + b) * (s : ℝ) + 2 : ℝ) : ℂ))) *
        riemannZeta ((((a + b) * (s : ℝ) + 2 : ℝ) : ℂ)) :=
      (div_mul_cancel₀ _ hzeta_ab0).symm
    conv_lhs => rw [hmul_div, mul_assoc]
  rwa [h_id] at ht

/-- **Corollary 3.4 (general $s \ge 1$, asymptotic equivalence)**: for $a, b > 1/2$, $s \ge 1$,
and $h \ge 1$,
$\sum_{n=1}^N \frac{\sigma_{as}(n)}{n^{as}} \frac{\sigma_{bs}(n + h)}{(n + h)^{bs}} \sim
N \frac{\zeta(as + 1) \zeta(bs + 1)}{\zeta((a + b)s + 2)} \sigma_{-(a + b)s - 1}(h)$. -/
theorem isEquivalent_sum_sigma_div_rpow_mul_shift {a b : ℝ} (ha : 1 / 2 < a) (hb : 1 / 2 < b)
    {s h : ℕ} (hs : 1 ≤ s) (hh : 1 ≤ h) :
    (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N,
      (ArithmeticFunction.realPowerSigma (-(a * (s : ℝ))) 1 n : ℂ) *
        (ArithmeticFunction.realPowerSigma (-(b * (s : ℝ))) 1 (n + h) : ℂ)) ~[atTop]
      (fun N : ℕ ↦ (N : ℂ) *
        ((riemannZeta (((a * (s : ℝ) + 1 : ℝ) : ℂ)) *
          riemannZeta (((b * (s : ℝ) + 1 : ℝ) : ℂ)) /
          riemannZeta ((((a + b) * (s : ℝ) + 2 : ℝ) : ℂ))) *
        (ArithmeticFunction.realPowerSigma (-((a + b) * (s : ℝ) + 1)) 1 h : ℂ))) := by
  have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have has : 1 / 2 < a * (s : ℝ) := by nlinarith
  have hbs : 1 / 2 < b * (s : ℝ) := by nlinarith
  set limVal : ℂ := (riemannZeta (((a * (s : ℝ) + 1 : ℝ) : ℂ)) *
      riemannZeta (((b * (s : ℝ) + 1 : ℝ) : ℂ)) /
      riemannZeta ((((a + b) * (s : ℝ) + 2 : ℝ) : ℂ))) *
    (ArithmeticFunction.realPowerSigma (-((a + b) * (s : ℝ) + 1)) 1 h : ℂ)
  have hlim : limVal ≠ 0 := by
    have hz1 : riemannZeta (((a * (s : ℝ) + 1 : ℝ) : ℂ)) ≠ 0 :=
      riemannZeta_ne_zero_of_one_lt_re (by simp; linarith)
    have hz2 : riemannZeta (((b * (s : ℝ) + 1 : ℝ) : ℂ)) ≠ 0 :=
      riemannZeta_ne_zero_of_one_lt_re (by simp; linarith)
    have hz3 : riemannZeta ((((a + b) * (s : ℝ) + 2 : ℝ) : ℂ)) ≠ 0 :=
      riemannZeta_ne_zero_of_one_lt_re (by simp; linarith)
    have hsig_pos : (0 : ℝ) <
        ArithmeticFunction.realPowerSigma (-((a + b) * (s : ℝ) + 1)) 1 h := by
      rw [ArithmeticFunction.realPowerSigma_apply]
      refine Finset.sum_pos' (fun d hd ↦ ?_) ⟨1, Nat.one_mem_powDivisors le_rfl hh, by simp⟩
      have hd1 : 1 ≤ d := Nat.one_le_of_mem_powDivisors hd
      exact (Real.rpow_pos_of_pos (by positivity) _).le
    exact mul_ne_zero (div_ne_zero (mul_ne_zero hz1 hz2) hz3)
      (Complex.ofReal_ne_zero.mpr hsig_pos.ne')
  exact isEquivalent_of_tendsto_inv_mul
    (tendsto_inv_mul_sum_sigma_div_rpow_mul_shift ha hb hs hh) hlim

/-- **Corollary 3.4 ($s = 1$ specialization)**: for $a, b > 1/2$ and $h \ge 1$,
$\lim_{N \to \infty} \frac{1}{N} \sum_{n=1}^N \frac{\sigma_a(n)}{n^a}
\frac{\sigma_b(n + h)}{(n + h)^b} =
\frac{\zeta(a + 1) \zeta(b + 1)}{\zeta(a + b + 2)} \sigma_{-(a + b + 1)}(h)$. -/
theorem tendsto_inv_mul_sum_sigma_div_rpow_mul_shift_one {a b : ℝ} (ha : 1 / 2 < a)
    (hb : 1 / 2 < b) {h : ℕ} (hh : 1 ≤ h) :
    Tendsto (fun N : ℕ ↦ ((N : ℂ))⁻¹ *
      ∑ n ∈ Finset.Icc 1 N,
        (ArithmeticFunction.realPowerSigma (-a) 1 n : ℂ) *
          (ArithmeticFunction.realPowerSigma (-b) 1 (n + h) : ℂ)) atTop
      (𝓝 ((riemannZeta (((a + 1 : ℝ) : ℂ)) * riemannZeta (((b + 1 : ℝ) : ℂ)) /
            riemannZeta (((a + b + 2 : ℝ) : ℂ))) *
          (ArithmeticFunction.realPowerSigma (-(a + b + 1)) 1 h : ℂ))) := by
  have ht := tendsto_inv_mul_sum_sigma_div_rpow_mul_shift ha hb le_rfl hh
  simpa only [Nat.cast_one, mul_one] using ht

private lemma riemannZeta_natCast_eq_ofReal_tsum {m : ℕ} (hm : 2 ≤ m) :
    riemannZeta (m : ℂ) = ((∑' n : ℕ, ((n : ℝ))⁻¹ ^ m : ℝ) : ℂ) := by
  have hre : 1 < ((m : ℂ)).re := by
    simp only [Complex.natCast_re]
    exact_mod_cast (by omega : 1 < m)
  rw [← LSeries_one_eq_riemannZeta hre, LSeries, Complex.ofReal_tsum]
  refine tsum_congr fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [zero_pow (by omega : m ≠ 0)]
  · rw [LSeries.term_of_ne_zero hn0]
    simp [div_eq_mul_inv]

private lemma riemannZeta_natCast_re_gt {m : ℕ} (hm : 2 ≤ m) :
    1 + ((2 : ℝ))⁻¹ ^ m < (riemannZeta (m : ℂ)).re := by
  rw [riemannZeta_natCast_eq_ofReal_tsum hm, Complex.ofReal_re]
  have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
  have hsummable : Summable (fun n : ℕ ↦ ((n : ℝ))⁻¹ ^ m) := by
    refine (Real.summable_nat_rpow_inv.mpr hm1).congr fun n ↦ ?_
    rw [Real.rpow_natCast, inv_pow]
  have hsub :
      (∑ n ∈ ({1, 2, 3} : Finset ℕ), ((n : ℝ))⁻¹ ^ m) ≤ ∑' n : ℕ, ((n : ℝ))⁻¹ ^ m :=
    hsummable.sum_le_tsum _ fun _ _ ↦ by positivity
  have hsum3 : (∑ n ∈ ({1, 2, 3} : Finset ℕ), ((n : ℝ))⁻¹ ^ m) =
      1 + ((2 : ℝ))⁻¹ ^ m + ((3 : ℝ))⁻¹ ^ m := by
    simp [Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)]
    ring
  have h3pos : (0 : ℝ) < ((3 : ℝ))⁻¹ ^ m := by positivity
  linarith

private lemma riemannZeta_natCast_re_le {m : ℕ} (hm : 2 ≤ m) :
    (riemannZeta (m : ℂ)).re ≤ (1 - ((2 : ℝ))⁻¹ ^ (m - 1))⁻¹ := by
  rw [riemannZeta_natCast_eq_ofReal_tsum hm, Complex.ofReal_re]
  let q : ℝ := ((2 : ℝ))⁻¹ ^ (m - 1)
  have hq_nonneg : 0 ≤ q := by positivity
  have hq_lt1 : q < 1 := pow_lt_one₀ (by positivity) (by norm_num) (by omega)
  have hgeom : (∑' k : ℕ, q ^ k) = (1 - q)⁻¹ := tsum_geometric_of_lt_one hq_nonneg hq_lt1
  rw [← hgeom]
  refine Real.tsum_le_of_sum_le (fun _ ↦ by positivity) fun F ↦ ?_
  obtain ⟨K, hK⟩ := exists_nat_gt (F.sup id)
  have hsub : F ⊆ Finset.Icc (1 : ℕ) (2 ^ K - 1) ∪ {0} := by
    intro n hn
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · rw [Finset.mem_union, Finset.mem_Icc]
      left
      refine ⟨Nat.one_le_iff_ne_zero.mpr hn0, ?_⟩
      have hn_lt : n < K := (Finset.le_sup (f := id) hn).trans_lt hK
      have hK_lt : K < 2 ^ K := Nat.lt_two_pow_self
      omega
  have hsum_F : (∑ n ∈ F, ((n : ℝ))⁻¹ ^ m) ≤
      ∑ n ∈ Finset.Icc (1 : ℕ) (2 ^ K - 1), ((n : ℝ))⁻¹ ^ m := by
    calc (∑ n ∈ F, ((n : ℝ))⁻¹ ^ m)
        ≤ ∑ n ∈ Finset.Icc (1 : ℕ) (2 ^ K - 1) ∪ {0}, ((n : ℝ))⁻¹ ^ m :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ = ∑ n ∈ Finset.Icc (1 : ℕ) (2 ^ K - 1), ((n : ℝ))⁻¹ ^ m := by
          rw [Finset.sum_union (by simp), Finset.sum_singleton]
          simp [zero_pow (by omega : m ≠ 0)]
  have hdyadic : ∀ M : ℕ,
      (∑ n ∈ Finset.Icc (1 : ℕ) ((2 : ℕ) ^ M - 1), ((n : ℝ))⁻¹ ^ m) ≤
        ∑ k ∈ Finset.range M, q ^ k := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      have hsplit : Finset.Icc (1 : ℕ) ((2 : ℕ) ^ (M + 1) - 1) =
          Finset.Icc (1 : ℕ) ((2 : ℕ) ^ M - 1) ∪
            Finset.Icc ((2 : ℕ) ^ M) ((2 : ℕ) ^ (M + 1) - 1) := by
        ext n
        simp only [Finset.mem_Icc, Finset.mem_union]
        have h2M : 1 ≤ (2 : ℕ) ^ M := Nat.one_le_two_pow
        have h2M1 : (2 : ℕ) ^ (M + 1) = (2 : ℕ) ^ M + (2 : ℕ) ^ M := by ring
        omega
      have hdisj : Disjoint (Finset.Icc (1 : ℕ) ((2 : ℕ) ^ M - 1))
          (Finset.Icc ((2 : ℕ) ^ M) ((2 : ℕ) ^ (M + 1) - 1)) := by
        rw [Finset.disjoint_left]
        intro n hn1 hn2
        rw [Finset.mem_Icc] at hn1 hn2
        omega
      have hblock :
          (∑ n ∈ Finset.Icc ((2 : ℕ) ^ M) ((2 : ℕ) ^ (M + 1) - 1), ((n : ℝ))⁻¹ ^ m) ≤ q ^ M := by
        have hcard : (Finset.Icc ((2 : ℕ) ^ M) ((2 : ℕ) ^ (M + 1) - 1)).card = (2 : ℕ) ^ M := by
          rw [Nat.card_Icc]
          have h2M : 1 ≤ (2 : ℕ) ^ M := Nat.one_le_two_pow
          have h2M1 : (2 : ℕ) ^ (M + 1) = (2 : ℕ) ^ M + (2 : ℕ) ^ M := by ring
          omega
        calc (∑ n ∈ Finset.Icc ((2 : ℕ) ^ M) ((2 : ℕ) ^ (M + 1) - 1), ((n : ℝ))⁻¹ ^ m)
            ≤ ∑ _n ∈ Finset.Icc ((2 : ℕ) ^ M) ((2 : ℕ) ^ (M + 1) - 1),
                ((((2 : ℕ) ^ M : ℕ) : ℝ))⁻¹ ^ m := by
              refine Finset.sum_le_sum fun n hn ↦ ?_
              have hn_ge : (((2 : ℕ) ^ M : ℕ) : ℝ) ≤ (n : ℝ) :=
                Nat.cast_le.mpr (Finset.mem_Icc.mp hn).1
              have h2M_pos : (0 : ℝ) < (((2 : ℕ) ^ M : ℕ) : ℝ) := by positivity
              exact pow_le_pow_left₀ (by positivity) (inv_anti₀ h2M_pos hn_ge) m
          _ = (((2 : ℕ) ^ M : ℕ) : ℝ) * ((((2 : ℕ) ^ M : ℕ) : ℝ))⁻¹ ^ m := by
              rw [Finset.sum_const, nsmul_eq_mul, hcard]
          _ = q ^ M := by
              dsimp only [q]
              have hpow : m = 1 + (m - 1) := by omega
              conv_lhs => rhs; rw [hpow, pow_add, pow_one]
              push_cast
              have hne : ((2 : ℝ) ^ M) ≠ 0 := by positivity
              rw [inv_pow, ← pow_mul, mul_comm M (m - 1), pow_mul]
              field_simp [hne]
              rw [← mul_pow, ← mul_pow]
              norm_num
      rw [hsplit, Finset.sum_union hdisj, Finset.sum_range_succ]
      exact add_le_add ih hblock
  have hsum_K : (∑ k ∈ Finset.range K, q ^ k) ≤ ∑' k : ℕ, q ^ k :=
    (summable_geometric_of_lt_one hq_nonneg hq_lt1).sum_le_tsum _ fun _ _ ↦ by positivity
  exact hsum_F.trans ((hdyadic K).trans hsum_K)

/-- Counterexample showing that at $s = 2$, $a = 2$, $b = 2$, $h = 1 = 1^2 \cdot 1$, the true
asymptotic limit $\frac{\zeta(5)^2}{\zeta(10)} \sigma_{-9}(1)$ in Corollary 3.4 differs from the
paper's claimed constant $\frac{\zeta(3)^2}{\zeta(6)} \sigma_{-10}(1)$. -/
theorem coro_3_4_claimed_constant_ne_actual_at_s_eq_two :
    (riemannZeta (((2 * (2 : ℝ) + 1 : ℝ) : ℂ)) * riemannZeta (((2 * (2 : ℝ) + 1 : ℝ) : ℂ)) /
        riemannZeta ((((2 + 2) * (2 : ℝ) + 2 : ℝ) : ℂ))) *
      (ArithmeticFunction.realPowerSigma (-((2 + 2) * (2 : ℝ) + 1)) 1 1 : ℂ) ≠
    (riemannZeta (((2 + 1 : ℝ) : ℂ)) * riemannZeta (((2 + 1 : ℝ) : ℂ)) /
        riemannZeta (((2 + 2 + 2 : ℝ) : ℂ))) *
      (ArithmeticFunction.realPowerSigma (-((2 + 2 + 1) * (2 : ℝ))) 1 1 : ℂ) := by
  have hsig1 : ∀ w : ℝ, ArithmeticFunction.realPowerSigma w 1 1 = 1 := by
    intro w
    simp [ArithmeticFunction.realPowerSigma_apply]
  rw [hsig1, hsig1]
  have h5 : (((2 * (2 : ℝ) + 1 : ℝ) : ℂ)) = ((5 : ℕ) : ℂ) := by norm_num
  have h10 : ((((2 + 2) * (2 : ℝ) + 2 : ℝ) : ℂ)) = ((10 : ℕ) : ℂ) := by norm_num
  have h3 : (((2 + 1 : ℝ) : ℂ)) = ((3 : ℕ) : ℂ) := by norm_num
  have h6 : (((2 + 2 + 2 : ℝ) : ℂ)) = ((6 : ℕ) : ℂ) := by norm_num
  rw [h5, h10, h3, h6, Complex.ofReal_one, mul_one, mul_one]
  intro heq
  have hre := congrArg Complex.re heq
  have hreal : ∀ m : ℕ, 2 ≤ m → riemannZeta (m : ℂ) = ((riemannZeta (m : ℂ)).re : ℂ) := by
    intro m hm
    rw [riemannZeta_natCast_eq_ofReal_tsum hm, Complex.ofReal_re]
  rw [hreal 5 (by decide), hreal 10 (by decide), hreal 3 (by decide), hreal 6 (by decide)] at hre
  norm_cast at hre
  have hz3_gt : 1 + ((2 : ℝ))⁻¹ ^ 3 < (riemannZeta (3 : ℂ)).re :=
    riemannZeta_natCast_re_gt (by decide)
  have hz10_gt : 1 + ((2 : ℝ))⁻¹ ^ 10 < (riemannZeta (10 : ℂ)).re :=
    riemannZeta_natCast_re_gt (by decide)
  have hz5_le : (riemannZeta (5 : ℂ)).re ≤ (1 - ((2 : ℝ))⁻¹ ^ (5 - 1))⁻¹ :=
    riemannZeta_natCast_re_le (by decide)
  have hz6_le : (riemannZeta (6 : ℂ)).re ≤ (1 - ((2 : ℝ))⁻¹ ^ (6 - 1))⁻¹ :=
    riemannZeta_natCast_re_le (by decide)
  have hz5_pos : 0 < (riemannZeta (5 : ℂ)).re :=
    lt_trans (by norm_num) (riemannZeta_natCast_re_gt (by decide))
  have hz6_pos : 0 < (riemannZeta (6 : ℂ)).re :=
    lt_trans (by norm_num) (riemannZeta_natCast_re_gt (by decide))
  have hz10_pos : 0 < (riemannZeta (10 : ℂ)).re := by
    linarith [show (0 : ℝ) < ((2 : ℝ))⁻¹ ^ 10 by positivity]
  have hlhs_lt : (riemannZeta (5 : ℂ)).re * (riemannZeta (5 : ℂ)).re / (riemannZeta (10 : ℂ)).re <
      (16 / 15) * (16 / 15) / 1 := by
    have hnum : (riemannZeta (5 : ℂ)).re * (riemannZeta (5 : ℂ)).re ≤ (16 / 15) * (16 / 15) := by
      have h5' : (riemannZeta (5 : ℂ)).re ≤ 16 / 15 := by norm_num at hz5_le; exact hz5_le
      nlinarith
    have hden : (1 : ℝ) < (riemannZeta (10 : ℂ)).re := by
      linarith [show (0 : ℝ) < ((2 : ℝ))⁻¹ ^ 10 by positivity]
    rw [div_one]
    calc (riemannZeta (5 : ℂ)).re * (riemannZeta (5 : ℂ)).re / (riemannZeta (10 : ℂ)).re
        ≤ ((16 / 15) * (16 / 15)) / (riemannZeta (10 : ℂ)).re :=
          div_le_div_of_nonneg_right hnum hz10_pos.le
      _ < (16 / 15) * (16 / 15) := by
          rw [div_lt_iff₀ hz10_pos]
          nlinarith
  have hrhs_gt : (9 / 8) * (9 / 8) / (32 / 31) <
      (riemannZeta (3 : ℂ)).re * (riemannZeta (3 : ℂ)).re / (riemannZeta (6 : ℂ)).re := by
    have h3' : 9 / 8 < (riemannZeta (3 : ℂ)).re := by norm_num at hz3_gt; exact hz3_gt
    have h6' : (riemannZeta (6 : ℂ)).re ≤ 32 / 31 := by norm_num at hz6_le; exact hz6_le
    have hnum : (9 / 8) * (9 / 8) < (riemannZeta (3 : ℂ)).re * (riemannZeta (3 : ℂ)).re := by
      nlinarith
    calc (9 / 8) * (9 / 8) / (32 / 31)
        ≤ (9 / 8) * (9 / 8) / (riemannZeta (6 : ℂ)).re :=
          div_le_div_of_nonneg_left (by norm_num) hz6_pos h6'
      _ < (riemannZeta (3 : ℂ)).re * (riemannZeta (3 : ℂ)).re / (riemannZeta (6 : ℂ)).re :=
          div_lt_div_of_pos_right hnum hz6_pos
  linarith

/-- Compatibility alias for `coro_3_4_claimed_constant_ne_actual_at_s_eq_two` (preserving the
earlier `Corollary 3.1` identifier). -/
theorem coro_3_1_claimed_constant_ne_actual_at_s_eq_two :
    (riemannZeta (((2 * (2 : ℝ) + 1 : ℝ) : ℂ)) * riemannZeta (((2 * (2 : ℝ) + 1 : ℝ) : ℂ)) /
        riemannZeta ((((2 + 2) * (2 : ℝ) + 2 : ℝ) : ℂ))) *
      (ArithmeticFunction.realPowerSigma (-((2 + 2) * (2 : ℝ) + 1)) 1 1 : ℂ) ≠
    (riemannZeta (((2 + 1 : ℝ) : ℂ)) * riemannZeta (((2 + 1 : ℝ) : ℂ)) /
        riemannZeta (((2 + 2 + 2 : ℝ) : ℂ))) *
      (ArithmeticFunction.realPowerSigma (-((2 + 2 + 1) * (2 : ℝ))) 1 1 : ℂ) :=
  coro_3_4_claimed_constant_ne_actual_at_s_eq_two

/-- Direct refutation of the literal printed asymptotic in Corollary 3.4 at $a = 2$, $b = 2$,
$s = 2$, and $h = 1 = 1^2 \cdot 1$ ($m = 1$, $k = 1$). -/
theorem not_isEquivalent_coro_3_4_claimed_at_s_eq_two :
    ¬((fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N,
        (ArithmeticFunction.realPowerSigma (-(2 * (2 : ℝ))) 1 n : ℂ) *
          (ArithmeticFunction.realPowerSigma (-(2 * (2 : ℝ))) 1 (n + 1) : ℂ)) ~[atTop]
      (fun N : ℕ ↦ (N : ℂ) *
        ((riemannZeta (((2 + 1 : ℝ) : ℂ)) * riemannZeta (((2 + 1 : ℝ) : ℂ)) /
            riemannZeta (((2 + 2 + 2 : ℝ) : ℂ))) *
          (ArithmeticFunction.realPowerSigma (-((2 + 2 + 1) * (2 : ℝ))) 1 1 : ℂ)))) := by
  intro heq
  set claimed : ℂ :=
    (riemannZeta (((2 + 1 : ℝ) : ℂ)) * riemannZeta (((2 + 1 : ℝ) : ℂ)) /
        riemannZeta (((2 + 2 + 2 : ℝ) : ℂ))) *
      (ArithmeticFunction.realPowerSigma (-((2 + 2 + 1) * (2 : ℝ))) 1 1 : ℂ)
  have ht_actual := tendsto_inv_mul_sum_sigma_div_rpow_mul_shift
    (a := 2) (b := 2) (by norm_num) (by norm_num) (s := 2) (h := 1) (by decide) (by decide)
  have hclaimed_ne : claimed ≠ 0 := by
    have hsig1 : ArithmeticFunction.realPowerSigma (-((2 + 2 + 1) * (2 : ℝ))) 1 1 = 1 := by
      simp [ArithmeticFunction.realPowerSigma_apply]
    have h3 : (((2 + 1 : ℝ) : ℂ)) = ((3 : ℕ) : ℂ) := by norm_num
    have h6 : (((2 + 2 + 2 : ℝ) : ℂ)) = ((6 : ℕ) : ℂ) := by norm_num
    dsimp only [claimed]
    rw [hsig1, h3, h6, Complex.ofReal_one, mul_one]
    have hz3 : riemannZeta ((3 : ℕ) : ℂ) ≠ 0 :=
      riemannZeta_ne_zero_of_one_lt_re (by norm_num)
    have hz6 : riemannZeta ((6 : ℕ) : ℂ) ≠ 0 :=
      riemannZeta_ne_zero_of_one_lt_re (by norm_num)
    exact div_ne_zero (mul_ne_zero hz3 hz3) hz6
  have ht_one : Tendsto (fun N : ℕ ↦
      (∑ n ∈ Finset.Icc 1 N,
        (ArithmeticFunction.realPowerSigma (-(2 * (2 : ℝ))) 1 n : ℂ) *
          (ArithmeticFunction.realPowerSigma (-(2 * (2 : ℝ))) 1 (n + 1) : ℂ)) /
        ((N : ℂ) * claimed)) atTop (𝓝 1) := by
    have hzero := heq.isLittleO.tendsto_div_nhds_zero.add_const (1 : ℂ)
    rw [zero_add] at hzero
    refine hzero.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : ((N : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [Pi.sub_apply]
    field_simp [hN0, hclaimed_ne]
    ring
  have ht_claimed : Tendsto (fun N : ℕ ↦ ((N : ℂ))⁻¹ *
      ∑ n ∈ Finset.Icc 1 N,
        (ArithmeticFunction.realPowerSigma (-(2 * (2 : ℝ))) 1 n : ℂ) *
          (ArithmeticFunction.realPowerSigma (-(2 * (2 : ℝ))) 1 (n + 1) : ℂ))
      atTop (𝓝 claimed) := by
    have hmul := ht_one.mul_const claimed
    rw [one_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : ((N : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hN0, hclaimed_ne]
  exact coro_3_4_claimed_constant_ne_actual_at_s_eq_two
    (tendsto_nhds_unique ht_actual ht_claimed)

end Corollary34

end Papers.arxiv_2411_11890
