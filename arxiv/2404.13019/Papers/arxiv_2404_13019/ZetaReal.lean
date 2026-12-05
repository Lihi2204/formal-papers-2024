module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philippe Angot,
   "An elementary Tauberian proof of the Prime Number Theorem", arXiv:2404.13019 (v1),
   https://arxiv.org/abs/2404.13019. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp

import Mathlib.Data.Nat.Prime.Int
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.LSeries.SumCoeff

/-!
# Real-Axis Riemann Zeta Function, Chebyshev Sums, and Laplace–Mellin Asymptotics

This module formalizes the prime-counting and Chebyshev function preliminaries (Section 1) and
the real-variable Riemann zeta function $\zeta(s)$ and Laplace–Mellin transform
$g(s) = \int_0^{+\infty} \psi(e^x) e^{-s x}\,dx = -\zeta'(s) / (s \zeta(s))$ for $s > 1$ together
with their boundary asymptotics as $s \to 1^+$ (Section 3) from Philippe Angot,
*An elementary Tauberian proof of the Prime Number Theorem* (`arXiv:2404.13019v1`).

All results in this module — including the asymptotic equivalence between
$\pi(\lfloor x \rfloor_+) \sim c x / \log x$ and $\psi(x) \sim c x$ ($c \ne 0$) — are proved
without appealing to the Prime Number Theorem or non-vanishing of $\zeta$ on $\mathrm{Re}\,z = 1$.

## Main declarations

- **Section 1 — von Mangoldt function, Chebyshev $\psi$, and Chebyshev equivalence**:
  - `Papers.arxiv_2404_13019.vonMangoldt_apply_prime_pow`,
    `Papers.arxiv_2404_13019.vonMangoldt_eq_ite_prime_pow`: prime-power characterization of
    $\Lambda(n)$.
  - `Papers.arxiv_2404_13019.primeCounting_floor_eq_sum_prime_Icc`,
    `Papers.arxiv_2404_13019.psi_eq_sum_vonMangoldt_Icc_one`,
    `Papers.arxiv_2404_13019.psi_eq_sum_prime_pow`: sum formulas for $\pi(\lfloor x \rfloor_+)$
    and $\psi(x)$.
  - `Papers.arxiv_2404_13019.exists_pos_psi_le_mul_self`,
    `Papers.arxiv_2404_13019.isBigO_psi_id_atTop`,
    `Papers.arxiv_2404_13019.isBigO_primeCounting_div_log_atTop`: elementary Chebyshev bounds
    $\psi(x) \le C x$, $\psi(x) = O(x)$, and $\pi(\lfloor x \rfloor_+) = O(x / \log x)$.
  - `Papers.arxiv_2404_13019.tendsto_primeCounting_div_x_div_log_sub_psi_div`: elementary limit
    $\pi(\lfloor x \rfloor_+) / (x / \log x) - \psi(x) / x \to 0$ as $x \to +\infty$.
  - `Papers.arxiv_2404_13019.isEquivalent_primeCounting_iff_isEquivalent_psi_const`,
    `Papers.arxiv_2404_13019.isEquivalent_primeCounting_div_log_iff_isEquivalent_psi_id`:
    elementary asymptotic equivalence between $\pi(\lfloor x \rfloor_+) \sim c x / \log x$ and
    $\psi(x) \sim c x$ for $c \ne 0$, and its specialization at $c = 1$.
- **Section 3 — Real-axis zeta function $\zeta(s)$ for $s > 1$**:
  - `Papers.arxiv_2404_13019.realZeta`, `Papers.arxiv_2404_13019.realZeta_def`,
    `Papers.arxiv_2404_13019.summable_one_div_nat_add_one_rpow`,
    `Papers.arxiv_2404_13019.ofReal_realZeta`,
    `Papers.arxiv_2404_13019.realZeta_eq_re_riemannZeta`,
    `Papers.arxiv_2404_13019.one_lt_realZeta`, `Papers.arxiv_2404_13019.realZeta_pos`: real
    Dirichlet series $\sum_{n=1}^{+\infty} n^{-s}$ and agreement with `riemannZeta` on
    $(1, +\infty)$.
  - `Papers.arxiv_2404_13019.hasProd_inv_one_sub_nth_prime_rpow`,
    `Papers.arxiv_2404_13019.realZeta_eq_tprod_nth_prime`,
    `Papers.arxiv_2404_13019.hasProd_one_sub_one_div_nth_prime_rpow`,
    `Papers.arxiv_2404_13019.realZeta_eq_inv_tprod_one_sub_nth_prime`: Euler product formulas
    indexed by the ordered prime sequence $p_k = \mathrm{nth}\,\mathrm{Prime}\,k$.
  - `Papers.arxiv_2404_13019.one_div_sub_one_le_realZeta`,
    `Papers.arxiv_2404_13019.realZeta_le_one_add_one_div_sub_one`,
    `Papers.arxiv_2404_13019.isEquivalent_realZeta_one_div_sub_one`,
    `Papers.arxiv_2404_13019.tendsto_realZeta_atTop`: series-integral bounds
    $(s - 1)^{-1} \le \zeta(s) \le 1 + (s - 1)^{-1}$, equivalence $\zeta(s) \sim (s - 1)^{-1}$ as
    $s \to 1^+$, and limit $\zeta(s) \to 1$ as $s \to +\infty$.
  - `Papers.arxiv_2404_13019.isBigO_realZeta_sub_one_div_sub_eulerMascheroni`: expansion
    $\zeta(s) = (s - 1)^{-1} + \gamma + O(s - 1)$ as $s \to 1^+$.
  - `Papers.arxiv_2404_13019.differentiableAt_realZeta`,
    `Papers.arxiv_2404_13019.ofReal_deriv_realZeta`,
    `Papers.arxiv_2404_13019.summable_vonMangoldt_div_rpow`,
    `Papers.arxiv_2404_13019.neg_deriv_realZeta_div_eq_tsum_vonMangoldt`,
    `Papers.arxiv_2404_13019.isBigO_deriv_realZeta_div_realZeta`: real differentiability,
    logarithmic derivative Dirichlet series
    $-\zeta'(s)/\zeta(s) = \sum_{n=1}^{+\infty} \Lambda(n) n^{-s}$, and expansion
    $\zeta'(s)/\zeta(s) = -(s - 1)^{-1} + \gamma + O(s - 1)$ as $s \to 1^+$.
- **Section 3 — Exponential Chebyshev function $\alpha(x)$ and Laplace transform $g(s)$**:
  - `Papers.arxiv_2404_13019.psiExp`, `Papers.arxiv_2404_13019.psiExp_def`,
    `Papers.arxiv_2404_13019.psiExp_zero`, `Papers.arxiv_2404_13019.psiExp_nonneg`,
    `Papers.arxiv_2404_13019.psiExp_mono`,
    `Papers.arxiv_2404_13019.locallyIntegrableOn_psiExp`,
    `Papers.arxiv_2404_13019.psiExp_eq_sum_Icc_one`,
    `Papers.arxiv_2404_13019.psiExp_eq_sum_log_le`: properties and finite-sum formulas for
    $\alpha(x) = \psi(e^x)$.
  - `Papers.arxiv_2404_13019.psiLaplace`, `Papers.arxiv_2404_13019.psiLaplace_def`,
    `Papers.arxiv_2404_13019.integrableOn_psiExp_mul_exp`,
    `Papers.arxiv_2404_13019.integrableOn_psi_mul_rpow_Ioi_one`,
    `Papers.arxiv_2404_13019.psiLaplace_eq_mellin`,
    `Papers.arxiv_2404_13019.psiLaplace_eq_neg_deriv_realZeta_div`: Laplace–Mellin integral
    $g(s)$ and identity $g(s) = -\zeta'(s) / (s \zeta(s))$ for $s > 1$.
  - `Papers.arxiv_2404_13019.isBigO_psiLaplace_sub_first`,
    `Papers.arxiv_2404_13019.isBigO_psiLaplace_sub_second`,
    `Papers.arxiv_2404_13019.tendsto_psiLaplace_sub_one_div`,
    `Papers.arxiv_2404_13019.isEquivalent_psiLaplace_one_div_sub_one`,
    `Papers.arxiv_2404_13019.isEquivalent_psiLaplace_realZeta`: pole asymptotics of $g(s)$ as
    $s \to 1^+$.

## Source correspondence

References to Philippe Angot, `arXiv:2404.13019v1`:
- Section 1:
  - Eq.: `Papers.arxiv_2404_13019.vonMangoldt_apply_prime_pow`,
    `Papers.arxiv_2404_13019.vonMangoldt_eq_ite_prime_pow`.
  - Eq.: `Papers.arxiv_2404_13019.psi_eq_sum_vonMangoldt_Icc_one`,
    `Papers.arxiv_2404_13019.psi_eq_sum_prime_pow`.
  - Eq. and Chebyshev $O$-bounds:
    `Papers.arxiv_2404_13019.exists_pos_psi_le_mul_self`,
    `Papers.arxiv_2404_13019.isBigO_psi_id_atTop`,
    `Papers.arxiv_2404_13019.isBigO_primeCounting_div_log_atTop`.
  - Eqs. and:
    `Papers.arxiv_2404_13019.primeCounting_floor_eq_sum_prime_Icc`,
    `Papers.arxiv_2404_13019.tendsto_primeCounting_div_x_div_log_sub_psi_div`,
    `Papers.arxiv_2404_13019.isEquivalent_primeCounting_iff_isEquivalent_psi_const`,
    `Papers.arxiv_2404_13019.isEquivalent_primeCounting_div_log_iff_isEquivalent_psi_id`.
- Section 3 (real-axis $\zeta(s)$ and $g(s)$ analysis):
  - Eq.: `Papers.arxiv_2404_13019.realZeta`,
    `Papers.arxiv_2404_13019.realZeta_def`,
    `Papers.arxiv_2404_13019.summable_one_div_nat_add_one_rpow`,
    `Papers.arxiv_2404_13019.ofReal_realZeta`,
    `Papers.arxiv_2404_13019.realZeta_eq_re_riemannZeta`,
    `Papers.arxiv_2404_13019.one_lt_realZeta`, `Papers.arxiv_2404_13019.realZeta_pos`.
  - Eq.: `Papers.arxiv_2404_13019.hasProd_inv_one_sub_nth_prime_rpow`,
    `Papers.arxiv_2404_13019.realZeta_eq_tprod_nth_prime`,
    `Papers.arxiv_2404_13019.hasProd_one_sub_one_div_nth_prime_rpow`,
    `Papers.arxiv_2404_13019.realZeta_eq_inv_tprod_one_sub_nth_prime`.
  - Eq. and $s \to +\infty$ limit:
    `Papers.arxiv_2404_13019.one_div_sub_one_le_realZeta`,
    `Papers.arxiv_2404_13019.realZeta_le_one_add_one_div_sub_one`,
    `Papers.arxiv_2404_13019.isEquivalent_realZeta_one_div_sub_one`,
    `Papers.arxiv_2404_13019.tendsto_realZeta_atTop`.
  - Eq.:
    `Papers.arxiv_2404_13019.isBigO_realZeta_sub_one_div_sub_eulerMascheroni`.
  - Eq. and logarithmic-derivative expansion:
    `Papers.arxiv_2404_13019.differentiableAt_realZeta`,
    `Papers.arxiv_2404_13019.ofReal_deriv_realZeta`,
    `Papers.arxiv_2404_13019.summable_vonMangoldt_div_rpow`,
    `Papers.arxiv_2404_13019.neg_deriv_realZeta_div_eq_tsum_vonMangoldt`,
    `Papers.arxiv_2404_13019.isBigO_deriv_realZeta_div_realZeta`.
  - Eq.: `Papers.arxiv_2404_13019.psiExp`,
    `Papers.arxiv_2404_13019.psiExp_def`, `Papers.arxiv_2404_13019.psiExp_zero`,
    `Papers.arxiv_2404_13019.psiExp_nonneg`, `Papers.arxiv_2404_13019.psiExp_mono`,
    `Papers.arxiv_2404_13019.locallyIntegrableOn_psiExp`,
    `Papers.arxiv_2404_13019.psiExp_eq_sum_Icc_one`,
    `Papers.arxiv_2404_13019.psiExp_eq_sum_log_le`.
  - Eq.: `Papers.arxiv_2404_13019.psiLaplace`,
    `Papers.arxiv_2404_13019.psiLaplace_def`,
    `Papers.arxiv_2404_13019.integrableOn_psiExp_mul_exp`,
    `Papers.arxiv_2404_13019.integrableOn_psi_mul_rpow_Ioi_one`,
    `Papers.arxiv_2404_13019.psiLaplace_eq_mellin`,
    `Papers.arxiv_2404_13019.psiLaplace_eq_neg_deriv_realZeta_div`.
  - Eqs.,,:
    `Papers.arxiv_2404_13019.isBigO_psiLaplace_sub_first`,
    `Papers.arxiv_2404_13019.isBigO_psiLaplace_sub_second`,
    `Papers.arxiv_2404_13019.tendsto_psiLaplace_sub_one_div`,
    `Papers.arxiv_2404_13019.isEquivalent_psiLaplace_one_div_sub_one`,
    `Papers.arxiv_2404_13019.isEquivalent_psiLaplace_realZeta`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_13019

open Asymptotics Filter Finset MeasureTheory Set
open scoped LSeries.notation Topology

/-! ### Section 1: von Mangoldt Function, Chebyshev Sums, and Elementary Equivalence -/

/-- At any prime power $p^k$ ($p$ prime, $k \ge 1$), $\Lambda(p^k) = \log p$. -/
theorem vonMangoldt_apply_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    ArithmeticFunction.vonMangoldt (p ^ k) = Real.log p := by
  rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega),
    ArithmeticFunction.vonMangoldt_apply_prime hp]

/-- Piecewise characterization of $\Lambda(n)$: $\Lambda(n) = \log p$ whenever $n = p^k$ with $p$
prime and $k \ge 1$, and $\Lambda(n) = 0$ when $n$ is not a prime power. -/
theorem vonMangoldt_eq_ite_prime_pow (n : ℕ) :
    (∀ p k : ℕ, p.Prime → 1 ≤ k → n = p ^ k → ArithmeticFunction.vonMangoldt n = Real.log p) ∧
      (¬ IsPrimePow n → ArithmeticFunction.vonMangoldt n = 0) :=
  ⟨fun _ _ hp hk hn ↦ hn ▸ vonMangoldt_apply_prime_pow hp hk,
    ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr⟩

/-- Prime-counting sum formula $\pi(\lfloor x \rfloor_+) = \sum_{p \le \lfloor x \rfloor_+} 1$ over
primes $1 \le p \le \lfloor x \rfloor_+$. -/
theorem primeCounting_floor_eq_sum_prime_Icc (x : ℝ) :
    (Nat.primeCounting ⌊x⌋₊ : ℝ) = ∑ _ ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) := by
  rw [Finset.sum_const, nsmul_one, ← Nat.primesLE_eq_filter_Icc_one,
    Nat.primesLE_card_eq_primeCounting]

/-- For every real $x$, $\psi(x) = \sum_{1 \le n \le \lfloor x \rfloor_+} \Lambda(n)$. -/
theorem psi_eq_sum_vonMangoldt_Icc_one (x : ℝ) :
    Chebyshev.psi x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n := by
  rw [Chebyshev.psi, ← Finset.Icc_add_one_left_eq_Ioc, zero_add]

/-- For $x \ge 1$, $\psi(x)$ equals the sum of $\log p$ over all pairs $(p, k)$ with $p$ prime,
$k \ge 1$, and $p^k \le x$. -/
theorem psi_eq_sum_prime_pow {x : ℝ} (hx : 1 ≤ x) :
    Chebyshev.psi x =
      ∑ pk ∈ ((Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime ×ˢ Finset.Icc 1 ⌊x⌋₊).filter
        (fun pk ↦ (pk.1 : ℝ) ^ pk.2 ≤ x), Real.log pk.1 := by
  have hx0 : 0 ≤ x := by linarith
  rw [psi_eq_sum_vonMangoldt_Icc_one x, ← Finset.sum_filter_of_ne (p := IsPrimePow)
    (fun n _ hne ↦ ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hne)]
  symm
  refine Finset.sum_bij (fun pk _ ↦ pk.1 ^ pk.2) ?_ ?_ ?_ ?_
  · intro ⟨p, k⟩ hpk
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hpk ⊢
    obtain ⟨⟨⟨_, hp⟩, hk1, _⟩, hpow⟩ := hpk
    exact ⟨⟨Nat.one_le_pow k p hp.pos, (Nat.le_floor_iff hx0).mpr (by exact_mod_cast hpow)⟩,
      hp.isPrimePow.pow (by omega)⟩
  · intro ⟨p₁, k₁⟩ h₁ ⟨p₂, k₂⟩ h₂ heq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h₁ h₂
    obtain ⟨rfl, rfl⟩ := h₁.1.1.2.pow_inj' h₂.1.1.2 (by omega) (by omega) heq
    rfl
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨_, hnx⟩, hpp⟩ := hn
    obtain ⟨p, k, hp, hk0, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
    have hpow_le : (p : ℝ) ^ k ≤ x := by
      simpa only [Nat.cast_pow] using (Nat.cast_le.mpr hnx).trans (Nat.floor_le hx0)
    have hk_le : k ≤ ⌊x⌋₊ := by
      have hk2 : k < 2 ^ k := k.lt_two_pow_self
      have h2p : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
      omega
    refine ⟨(p, k), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨⟨⟨hp.one_le, le_trans (Nat.le_self_pow hk0.ne' p) hnx⟩, hp⟩, hk0, hk_le⟩, hpow_le⟩
  · intro ⟨p, k⟩ hpk
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hpk
    exact (vonMangoldt_apply_prime_pow hpk.1.1.2 hpk.1.2.1).symm

/-- Linear Chebyshev upper bound: there exists $C > 0$ such that $\psi(x) \le C x$ for all
$x \ge 1$. -/
theorem exists_pos_psi_le_mul_self :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → Chebyshev.psi x ≤ C * x :=
  ⟨Real.log 4 + 4, by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 4)],
    fun _ hx ↦ Chebyshev.psi_le_const_mul_self (by linarith)⟩

/-- Elementary Chebyshev asymptotic upper bound $\psi(x) = O(x)$ as $x \to +\infty$. -/
theorem isBigO_psi_id_atTop : Chebyshev.psi =O[atTop] id := by
  refine IsBigO.of_bound (Real.log 4 + 4) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  rw [id_eq, Real.norm_eq_abs, abs_of_nonneg (Chebyshev.psi_nonneg x),
    Real.norm_eq_abs, abs_of_nonneg hx]
  exact Chebyshev.psi_le_const_mul_self hx

/-- Explicit split bound at $\sqrt{x}$ for $\int_2^x \vartheta(t) / (t (\log t)^2)\,dt$ using only
$\vartheta(t) \le (\log 4) t$. -/
private lemma integral_theta_div_log_sq_le_split {x : ℝ} (hx : 4 ≤ x) :
    ∫ t in (2 : ℝ)..x, Chebyshev.theta t / (t * Real.log t ^ 2) ≤
      (Real.log 4 / Real.log 2 ^ 2) * Real.sqrt x +
        (4 * Real.log 4) * x / Real.log x ^ 2 := by
  have h2_sq : (2 : ℝ) ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith)
  have hsq_x : Real.sqrt x ≤ x := (Real.sqrt_le_left (by linarith)).mpr (by nlinarith)
  have hint_theta : ∀ a b : ℝ, 2 ≤ a → a ≤ b →
      IntervalIntegrable (fun t : ℝ ↦ Chebyshev.theta t / (t * Real.log t ^ 2)) volume a b := by
    intro a b ha hab
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact (Chebyshev.integrableOn_theta_div_id_mul_log_sq b).mono_set (Set.Icc_subset_Icc_left ha)
  have hpt : ∀ t : ℝ, 2 ≤ t →
      Chebyshev.theta t / (t * Real.log t ^ 2) ≤ Real.log 4 / Real.log t ^ 2 := by
    intro t ht
    have ht0 : 0 < t := by linarith
    have hlogt : 0 < Real.log t := Real.log_pos (by linarith)
    calc Chebyshev.theta t / (t * Real.log t ^ 2)
        ≤ (Real.log 4 * t) / (t * Real.log t ^ 2) := by
          gcongr; exact Chebyshev.theta_le_log4_mul_x ht0.le
      _ = Real.log 4 / Real.log t ^ 2 := by field_simp [ht0.ne', hlogt.ne']
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hint_theta 2 (Real.sqrt x) le_rfl h2_sq) (hint_theta (Real.sqrt x) x h2_sq hsq_x)]
  have hleft : ∫ t in (2 : ℝ)..Real.sqrt x, Chebyshev.theta t / (t * Real.log t ^ 2) ≤
      (Real.log 4 / Real.log 2 ^ 2) * Real.sqrt x := by
    calc ∫ t in (2 : ℝ)..Real.sqrt x, Chebyshev.theta t / (t * Real.log t ^ 2)
        ≤ ∫ _ in (2 : ℝ)..Real.sqrt x, Real.log 4 / Real.log 2 ^ 2 := by
          refine intervalIntegral.integral_mono_on h2_sq
            (hint_theta 2 (Real.sqrt x) le_rfl h2_sq) intervalIntegrable_const fun t ht ↦ ?_
          have hlogt : Real.log 2 ≤ Real.log t := Real.log_le_log two_pos ht.1
          have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
          exact (hpt t ht.1).trans (by gcongr)
      _ = (Real.sqrt x - 2) * (Real.log 4 / Real.log 2 ^ 2) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ (Real.log 4 / Real.log 2 ^ 2) * Real.sqrt x := by
          nlinarith [show 0 ≤ Real.log 4 / Real.log 2 ^ 2 by positivity]
  have hright : ∫ t in Real.sqrt x..x, Chebyshev.theta t / (t * Real.log t ^ 2) ≤
      (4 * Real.log 4) * x / Real.log x ^ 2 := by
    have hlog_sq : 0 < Real.log (Real.sqrt x) := Real.log_pos (by linarith)
    calc ∫ t in Real.sqrt x..x, Chebyshev.theta t / (t * Real.log t ^ 2)
        ≤ ∫ _ in Real.sqrt x..x, Real.log 4 / Real.log (Real.sqrt x) ^ 2 := by
          refine intervalIntegral.integral_mono_on hsq_x
            (hint_theta (Real.sqrt x) x h2_sq hsq_x) intervalIntegrable_const fun t ht ↦ ?_
          have hlogt : Real.log (Real.sqrt x) ≤ Real.log t := Real.log_le_log (by linarith) ht.1
          exact (hpt t (h2_sq.trans ht.1)).trans (by gcongr)
      _ = (x - Real.sqrt x) * (Real.log 4 / Real.log (Real.sqrt x) ^ 2) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ x * (Real.log 4 / Real.log (Real.sqrt x) ^ 2) := by
          nlinarith [show 0 ≤ Real.log 4 / Real.log (Real.sqrt x) ^ 2 by positivity,
            Real.sqrt_nonneg x]
      _ = (4 * Real.log 4) * x / Real.log x ^ 2 := by
          have hlogx : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
          rw [Real.log_sqrt (by linarith : 0 ≤ x)]
          field_simp [hlogx]; ring
  linarith

/-- Elementary limit $\pi(\lfloor x \rfloor_+) / (x / \log x) - \psi(x) / x \to 0$ as
$x \to +\infty$, proved solely from Abel summation and Chebyshev's bounds on $\vartheta$ and
$\psi - \vartheta$ by splitting the remainder integral at $\sqrt{x}$. -/
theorem tendsto_primeCounting_div_x_div_log_sub_psi_div :
    Tendsto (fun x : ℝ ↦ (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x) - Chebyshev.psi x / x)
      atTop (𝓝 0) := by
  have hlog_div_sqrt : Tendsto (fun x : ℝ ↦ Real.log x / Real.sqrt x) atTop (𝓝 0) := by
    have h0 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simp only [pow_one, one_mul, add_zero] at h0
    have hcomp := (h0.comp Real.tendsto_sqrt_atTop).const_mul 2
    rw [mul_zero] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    rw [Function.comp_apply, Real.log_sqrt (by linarith)]; ring
  have hint_term :
      Tendsto (fun x : ℝ ↦ (Real.log x / x) *
        ∫ t in (2 : ℝ)..x, Chebyshev.theta t / (t * Real.log t ^ 2)) atTop (𝓝 0) := by
    set A : ℝ := Real.log 4 / Real.log 2 ^ 2
    set B : ℝ := 4 * Real.log 4
    have hupper : Tendsto (fun x : ℝ ↦ A * (Real.log x / Real.sqrt x) + B / Real.log x)
        atTop (𝓝 0) := by
      rw [show (0 : ℝ) = A * 0 + 0 by ring]
      exact (hlog_div_sqrt.const_mul A).add (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [eventually_ge_atTop (4 : ℝ)] with x hx
      have hint_nn : 0 ≤ ∫ t in (2 : ℝ)..x, Chebyshev.theta t / (t * Real.log t ^ 2) :=
        intervalIntegral.integral_nonneg (by linarith) fun t ht ↦
          div_nonneg (Chebyshev.theta_nonneg t) (mul_nonneg (by linarith [ht.1]) (sq_nonneg _))
      exact mul_nonneg (div_nonneg (Real.log_nonneg (by linarith)) (by linarith)) hint_nn
    · filter_upwards [eventually_ge_atTop (4 : ℝ)] with x hx
      have hx0 : 0 < x := by linarith
      have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
      have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
      calc (Real.log x / x) * ∫ t in (2 : ℝ)..x, Chebyshev.theta t / (t * Real.log t ^ 2)
          ≤ (Real.log x / x) * (A * Real.sqrt x + B * x / Real.log x ^ 2) :=
            mul_le_mul_of_nonneg_left (integral_theta_div_log_sq_le_split hx) (by positivity)
        _ = A * (Real.log x / Real.sqrt x) + B / Real.log x := by
            have hsq2 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
            field_simp [hx0.ne', hsq_pos.ne', hlogx.ne']
            calc Real.sqrt x * (Real.log x ^ 2 * A * Real.sqrt x + x * B)
                = (Real.sqrt x * Real.sqrt x) * Real.log x ^ 2 * A +
                    x * (Real.sqrt x * B) := by ring
              _ = x * (Real.log x ^ 2 * A + Real.sqrt x * B) := by rw [hsq2]; ring
  have hpsi_theta :
      Tendsto (fun x : ℝ ↦ (Chebyshev.psi x - Chebyshev.theta x) / x) atTop (𝓝 0) := by
    obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds (x := C)).div_atTop Real.tendsto_sqrt_atTop) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact div_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi x)) hx.le
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
      calc (Chebyshev.psi x - Chebyshev.theta x) / x
          ≤ (C * Real.sqrt x) / x := div_le_div_of_nonneg_right (hC x) hx.le
        _ = C / Real.sqrt x := by field_simp [hx.ne', hsq_pos.ne']; rw [Real.sq_sqrt hx.le]
  have hdiff := hint_term.sub hpsi_theta
  rw [sub_zero] at hdiff
  refine hdiff.congr' ?_
  filter_upwards [eventually_ge_atTop (4 : ℝ)] with x hx
  have hx0 : x ≠ 0 := by linarith
  have hlogx : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
  rw [Chebyshev.primeCounting_eq_theta_div_log_add_integral (by linarith)]
  field_simp [hx0, hlogx]; ring

/-- Elementary Chebyshev asymptotic upper bound $\pi(\lfloor x \rfloor_+) = O(x / \log x)$ as
$x \to +\infty$. -/
theorem isBigO_primeCounting_div_log_atTop :
    (fun x : ℝ ↦ (Nat.primeCounting ⌊x⌋₊ : ℝ)) =O[atTop] (fun x : ℝ ↦ x / Real.log x) := by
  refine IsBigO.of_bound (Real.log 4 + 5) ?_
  have hlim := tendsto_primeCounting_div_x_div_log_sub_psi_div.eventually (Iio_mem_nhds zero_lt_one)
  filter_upwards [eventually_ge_atTop (2 : ℝ), hlim] with x hx hlt
  have hx0 : 0 < x := by linarith
  have hquot : 0 < x / Real.log x := div_pos hx0 (Real.log_pos (by linarith))
  have hpsi : Chebyshev.psi x / x ≤ Real.log 4 + 4 :=
    (div_le_iff₀ hx0).mpr (Chebyshev.psi_le_const_mul_self hx0.le)
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), Real.norm_eq_abs, abs_of_pos hquot]
  exact (div_le_iff₀ hquot).mp (by linarith [Set.mem_Iio.mp hlt])

/-- General elementary Chebyshev equivalence: for every nonzero constant $c \in \mathbb{R}$,
$\pi(\lfloor x \rfloor_+) \sim c (x / \log x)$ as $x \to +\infty$ if and only if
$\psi(x) \sim c x$ as $x \to +\infty$. -/
theorem isEquivalent_primeCounting_iff_isEquivalent_psi_const {c : ℝ} (hc : c ≠ 0) :
    (fun x : ℝ ↦ (Nat.primeCounting ⌊x⌋₊ : ℝ)) ~[atTop] (fun x : ℝ ↦ c * (x / Real.log x)) ↔
      Chebyshev.psi ~[atTop] (fun x : ℝ ↦ c * x) := by
  have hne₁ : ∀ᶠ x : ℝ in atTop, c * (x / Real.log x) ≠ 0 := by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    exact mul_ne_zero hc (div_pos (by linarith) (Real.log_pos (by linarith))).ne'
  have hne₂ : ∀ᶠ x : ℝ in atTop, c * x ≠ 0 := by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    exact mul_ne_zero hc (by linarith)
  rw [isEquivalent_iff_tendsto_one hne₁, isEquivalent_iff_tendsto_one hne₂]
  have hgap : Tendsto
      (fun x : ℝ ↦ (Nat.primeCounting ⌊x⌋₊ : ℝ) / (c * (x / Real.log x)) -
        Chebyshev.psi x / (c * x)) atTop (𝓝 0) := by
    have hmul := tendsto_primeCounting_div_x_div_log_sub_psi_div.const_mul c⁻¹
    rw [mul_zero] at hmul
    exact hmul.congr fun x ↦ by ring
  constructor
  · intro hpi
    have hsub := hpi.sub hgap
    rw [sub_zero] at hsub
    exact hsub.congr fun x ↦ by simp only [Pi.div_apply]; ring
  · intro hpsi
    have hadd := hgap.add hpsi
    rw [zero_add] at hadd
    exact hadd.congr fun x ↦ by simp only [Pi.div_apply]; ring

/-- Chebyshev equivalence between the Prime Number Theorem for $\pi(\lfloor x \rfloor_+)$ and for
$\psi(x)$: $\pi(\lfloor x \rfloor_+) \sim x / \log x$ as $x \to +\infty$ if and only if
$\psi(x) \sim x$ as $x \to +\infty$. -/
theorem isEquivalent_primeCounting_div_log_iff_isEquivalent_psi_id :
    (fun x : ℝ ↦ (Nat.primeCounting ⌊x⌋₊ : ℝ)) ~[atTop] (fun x : ℝ ↦ x / Real.log x) ↔
      Chebyshev.psi ~[atTop] id := by
  have h := isEquivalent_primeCounting_iff_isEquivalent_psi_const one_ne_zero
  simp only [one_mul] at h; exact h

/-! ### Section 3: Real-Axis Riemann Zeta Function, Euler Product, and Pole Asymptotics -/

/-- The Riemann zeta function of a real variable $s$, defined by the real Dirichlet series
$\sum_{n=0}^{+\infty} (n + 1)^{-s} = \sum_{n=1}^{+\infty} n^{-s}$ (convergent for $s > 1$). -/
noncomputable def realZeta (s : ℝ) : ℝ := ∑' n : ℕ, 1 / (n + 1 : ℝ) ^ s

/-- Defining Dirichlet-series formula for `Papers.arxiv_2404_13019.realZeta`. -/
theorem realZeta_def (s : ℝ) : realZeta s = ∑' n : ℕ, 1 / (n + 1 : ℝ) ^ s := by rfl

/-- For every real $s > 1$, the real $p$-series $n \mapsto 1 / (n + 1)^s$ is summable. -/
theorem summable_one_div_nat_add_one_rpow {s : ℝ} (hs : 1 < s) :
    Summable (fun n : ℕ ↦ 1 / (n + 1 : ℝ) ^ s) :=
  ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr hs)).congr
    fun _ ↦ by push_cast; rfl

/-- For every real $s > 1$, `(realZeta s : ℂ)` agrees with `riemannZeta (s : ℂ)`. -/
theorem ofReal_realZeta {s : ℝ} (hs : 1 < s) :
    (realZeta s : ℂ) = riemannZeta (s : ℂ) := by
  rw [realZeta_def, Complex.ofReal_tsum,
    zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa using hs)]
  refine tsum_congr fun n ↦ ?_
  rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_cpow (by positivity)]
  push_cast; rfl

/-- For every real $s > 1$, `realZeta s` equals the real part of `riemannZeta (s : ℂ)`. -/
theorem realZeta_eq_re_riemannZeta {s : ℝ} (hs : 1 < s) :
    realZeta s = (riemannZeta (s : ℂ)).re := by rw [← ofReal_realZeta hs, Complex.ofReal_re]

/-- For every real $s > 1$, `1 < realZeta s`. -/
theorem one_lt_realZeta {s : ℝ} (hs : 1 < s) : 1 < realZeta s := by
  have hsum := summable_one_div_nat_add_one_rpow hs
  rw [realZeta_def, hsum.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_add, Real.one_rpow, div_one]
  have htail : Summable (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) + 1 : ℝ) ^ s) :=
    (summable_nat_add_iff 1).mpr hsum
  linarith [htail.tsum_pos (fun n ↦ by positivity) 0 (by positivity)]

/-- For every real $s > 1$, `0 < realZeta s`. -/
theorem realZeta_pos {s : ℝ} (hs : 1 < s) : 0 < realZeta s :=
  zero_lt_one.trans (one_lt_realZeta hs)

/-- Completely multiplicative real Dirichlet summand $n \mapsto n^{-s}$ for $s > 1$. -/
private noncomputable def realZetaSummandHom {s : ℝ} (hs : 1 < s) : ℕ →*₀ ℝ where
  toFun n := (n : ℝ) ^ (-s)
  map_zero' := by rw [Nat.cast_zero]; exact Real.zero_rpow (by linarith)
  map_one' := by rw [Nat.cast_one]; exact Real.one_rpow (-s)
  map_mul' m n := by push_cast; exact Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)

/-- Bijection `k ↦ p_k` from `ℕ` onto `Nat.Primes` given by `Nat.nth Nat.Prime`. -/
private noncomputable def equivNthPrime : ℕ ≃ Nat.Primes where
  toFun k := ⟨Nat.nth Nat.Prime k, Nat.prime_nth_prime k⟩
  invFun p := Nat.count Nat.Prime p.1
  left_inv k := Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime k
  right_inv p := Subtype.ext (Nat.nth_count p.2)

/-- Euler product convergence for `realZeta s` ($s > 1$) over the prime sequence
$p_k = \mathrm{nth}\,\mathrm{Prime}\,k$: $\prod_{k=0}^{+\infty} (1 - p_k^{-s})^{-1} = \zeta(s)$. -/
theorem hasProd_inv_one_sub_nth_prime_rpow {s : ℝ} (hs : 1 < s) :
    HasProd (fun k : ℕ ↦ 1 / (1 - (Nat.nth Nat.Prime k : ℝ) ^ (-s))) (realZeta s) := by
  have hnorm : Summable (fun n : ℕ ↦ ‖realZetaSummandHom hs n‖) := by
    refine (Real.summable_nat_rpow_inv.mpr hs).congr fun n ↦ ?_
    change ((n : ℝ) ^ s)⁻¹ = ‖(n : ℝ) ^ (-s)‖
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) (-s)),
      Real.rpow_neg (Nat.cast_nonneg n)]
  have htsum : (∑' n : ℕ, realZetaSummandHom hs n) = realZeta s := by
    rw [hnorm.of_norm.tsum_eq_zero_add, map_zero, zero_add, realZeta_def]
    refine tsum_congr fun n ↦ ?_
    change ((n + 1 : ℕ) : ℝ) ^ (-s) = 1 / (n + 1 : ℝ) ^ s
    push_cast
    rw [Real.rpow_neg (by positivity), one_div]
  have hp : HasProd (fun p : Nat.Primes ↦ 1 / (1 - (p : ℝ) ^ (-s))) (realZeta s) := by
    have hp0 := htsum ▸ EulerProduct.eulerProduct_completely_multiplicative_hasProd hnorm
    simpa only [one_div, realZetaSummandHom, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk] using hp0
  exact equivNthPrime.hasProd_iff.mpr hp

/-- Euler product identity for `realZeta s` ($s > 1$) over $p_k = \mathrm{nth}\,\mathrm{Prime}\,k$:
$\zeta(s) = \prod_{k=0}^{+\infty} 1 / (1 - p_k^{-s})$. -/
theorem realZeta_eq_tprod_nth_prime {s : ℝ} (hs : 1 < s) :
    realZeta s = ∏' k : ℕ, 1 / (1 - (Nat.nth Nat.Prime k : ℝ) ^ (-s)) :=
  (hasProd_inv_one_sub_nth_prime_rpow hs).tprod_eq.symm

/-- Reciprocal Euler product convergence for `realZeta s` ($s > 1$):
$\prod_{k=0}^{+\infty} (1 - 1 / p_k^s) = \zeta(s)^{-1}$. -/
theorem hasProd_one_sub_one_div_nth_prime_rpow {s : ℝ} (hs : 1 < s) :
    HasProd (fun k : ℕ ↦ 1 - 1 / (Nat.nth Nat.Prime k : ℝ) ^ s) (realZeta s)⁻¹ := by
  refine ((hasProd_inv_one_sub_nth_prime_rpow hs).inv₀ (realZeta_pos hs).ne').congr_fun fun k ↦ ?_
  symm
  rw [one_div, inv_inv, Real.rpow_neg (Nat.cast_nonneg _), one_div]

/-- Reciprocal Euler product formula for `realZeta s` ($s > 1$):
$\zeta(s) = \bigl(\prod_{k=0}^{+\infty} (1 - 1 / p_k^s)\bigr)^{-1}$. -/
theorem realZeta_eq_inv_tprod_one_sub_nth_prime {s : ℝ} (hs : 1 < s) :
    realZeta s = (∏' k : ℕ, (1 - 1 / (Nat.nth Nat.Prime k : ℝ) ^ s))⁻¹ := by
  rw [(hasProd_one_sub_one_div_nth_prime_rpow hs).tprod_eq, inv_inv]

/-- Series-integral step comparison on $[n + 1, n + 2]$ for $x \mapsto x^{-s}$ ($s > 1$). -/
private lemma interval_rpow_bounds (n : ℕ) {s : ℝ} (hs : 1 < s) :
    1 / (n + 2 : ℝ) ^ s ≤ 1 / (s - 1) * ((n + 1 : ℝ) ^ (-(s - 1)) - (n + 2 : ℝ) ^ (-(s - 1))) ∧
      1 / (s - 1) * ((n + 1 : ℝ) ^ (-(s - 1)) - (n + 2 : ℝ) ^ (-(s - 1))) ≤
        1 / (n + 1 : ℝ) ^ s := by
  have hs0 : 0 ≤ s := by linarith
  have hab : (n + 1 : ℝ) ≤ n + 2 := by linarith
  have h0 : (0 : ℝ) ∉ Set.uIcc (n + 1 : ℝ) (n + 2 : ℝ) := by
    rw [Set.uIcc_of_le hab, Set.mem_Icc]
    exact fun h ↦ by linarith [h.1, Nat.cast_nonneg (α := ℝ) n]
  have hint_eq : ∫ x in (n + 1 : ℝ)..(n + 2 : ℝ), x ^ (-s) =
      1 / (s - 1) * ((n + 1 : ℝ) ^ (-(s - 1)) - (n + 2 : ℝ) ^ (-(s - 1))) := by
    rw [integral_rpow (Or.inr ⟨by linarith, h0⟩), show -s + 1 = -(s - 1) by ring]
    have hsub1 : s - 1 ≠ 0 := by linarith
    have hsub2 : -(s - 1) ≠ 0 := by linarith
    field_simp [hsub1, hsub2]; ring
  have hint : IntervalIntegrable (fun x : ℝ ↦ x ^ (-s)) volume (n + 1 : ℝ) (n + 2 : ℝ) :=
    intervalIntegral.intervalIntegrable_rpow (Or.inr h0)
  rw [← hint_eq]
  constructor
  · have hlo : ∫ _ in (n + 1 : ℝ)..(n + 2 : ℝ), 1 / (n + 2 : ℝ) ^ s ≤
        ∫ x in (n + 1 : ℝ)..(n + 2 : ℝ), x ^ (-s) := by
      refine intervalIntegral.integral_mono_on hab intervalIntegrable_const hint fun x hx ↦ ?_
      have hx_pos : 0 < x := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
      rw [Real.rpow_neg hx_pos.le, ← one_div]
      exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hx_pos s)
        (Real.rpow_le_rpow hx_pos.le hx.2 hs0)
    simpa only [intervalIntegral.integral_const, smul_eq_mul,
      show (n + 2 : ℝ) - (n + 1 : ℝ) = 1 by ring, one_mul] using hlo
  · have hhi : ∫ x in (n + 1 : ℝ)..(n + 2 : ℝ), x ^ (-s) ≤
        ∫ _ in (n + 1 : ℝ)..(n + 2 : ℝ), 1 / (n + 1 : ℝ) ^ s := by
      refine intervalIntegral.integral_mono_on hab hint intervalIntegrable_const fun x hx ↦ ?_
      have hn1_pos : 0 < (n + 1 : ℝ) := by positivity
      have hx_pos : 0 < x := hn1_pos.trans_le hx.1
      rw [Real.rpow_neg hx_pos.le, ← one_div]
      exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hn1_pos s)
        (Real.rpow_le_rpow hn1_pos.le hx.1 hs0)
    simpa only [intervalIntegral.integral_const, smul_eq_mul,
      show (n + 2 : ℝ) - (n + 1 : ℝ) = 1 by ring, one_mul] using hhi

/-- Telescoping partial-sum identity for the integral steps on $[1, N + 1]$. -/
private lemma sum_interval_rpow_eq (N : ℕ) (s : ℝ) :
    (∑ n ∈ Finset.range N,
      1 / (s - 1) * ((n + 1 : ℝ) ^ (-(s - 1)) - (n + 2 : ℝ) ^ (-(s - 1)))) =
      1 / (s - 1) * (1 - (N + 1 : ℝ) ^ (-(s - 1))) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_add, Nat.cast_one,
      show ((N : ℝ) + 1) + 1 = (N : ℝ) + 2 by ring]; ring

/-- Series-integral lower bound: for every real $s > 1$, $1 / (s - 1) \le \zeta(s)$. -/
theorem one_div_sub_one_le_realZeta {s : ℝ} (hs : 1 < s) :
    1 / (s - 1) ≤ realZeta s := by
  have hsum := summable_one_div_nat_add_one_rpow hs
  have hlim_int : Tendsto
      (fun N : ℕ ↦ 1 / (s - 1) * (1 - (N + 1 : ℝ) ^ (-(s - 1)))) atTop (𝓝 (1 / (s - 1))) := by
    have h0 : Tendsto (fun N : ℕ ↦ (N + 1 : ℝ) ^ (-(s - 1))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith : 0 < s - 1)).comp
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    simpa only [sub_zero, mul_one] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).const_mul (1 / (s - 1))
  rw [realZeta_def]
  refine le_of_tendsto_of_tendsto hlim_int hsum.hasSum.tendsto_sum_nat
    (Eventually.of_forall fun N ↦ ?_)
  dsimp only
  rw [← sum_interval_rpow_eq]
  exact Finset.sum_le_sum fun n _ ↦ (interval_rpow_bounds n hs).2

/-- Series-integral upper bound: for every real $s > 1$, $\zeta(s) \le 1 + 1 / (s - 1)$. -/
theorem realZeta_le_one_add_one_div_sub_one {s : ℝ} (hs : 1 < s) :
    realZeta s ≤ 1 + 1 / (s - 1) := by
  have hsum := summable_one_div_nat_add_one_rpow hs
  rw [realZeta_def, hsum.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_add, Real.one_rpow, div_one]
  have htail : Summable (fun n : ℕ ↦ 1 / (n + 2 : ℝ) ^ s) :=
    ((summable_nat_add_iff 1).mpr hsum).congr fun _ ↦ by push_cast; ring_nf
  have htail_eq : (∑' n : ℕ, 1 / ((n + 1 : ℕ) + 1 : ℝ) ^ s) = ∑' n : ℕ, 1 / (n + 2 : ℝ) ^ s :=
    tsum_congr fun _ ↦ by push_cast; ring_nf
  rw [htail_eq]
  have hle : (∑' n : ℕ, 1 / (n + 2 : ℝ) ^ s) ≤ 1 / (s - 1) := by
    refine le_of_tendsto htail.hasSum.tendsto_sum_nat (Eventually.of_forall fun N ↦ ?_)
    calc (∑ n ∈ Finset.range N, 1 / (n + 2 : ℝ) ^ s)
        ≤ ∑ n ∈ Finset.range N,
            1 / (s - 1) * ((n + 1 : ℝ) ^ (-(s - 1)) - (n + 2 : ℝ) ^ (-(s - 1))) :=
          Finset.sum_le_sum fun n _ ↦ (interval_rpow_bounds n hs).1
      _ = 1 / (s - 1) * (1 - (N + 1 : ℝ) ^ (-(s - 1))) := sum_interval_rpow_eq N s
      _ ≤ 1 / (s - 1) * 1 :=
          mul_le_mul_of_nonneg_left (sub_le_self 1 (by positivity)) (by positivity)
      _ = 1 / (s - 1) := mul_one _
  linarith

/-- Asymptotic equivalence $\zeta(s) \sim 1 / (s - 1)$ as $s \to 1^+$. -/
theorem isEquivalent_realZeta_one_div_sub_one :
    realZeta ~[𝓝[>] 1] (fun s : ℝ ↦ 1 / (s - 1)) := by
  have hne : ∀ᶠ s : ℝ in 𝓝[>] 1, 1 / (s - 1) ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s) using one_div_ne_zero (by linarith)
  rw [isEquivalent_iff_tendsto_one hne]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_id.mono_left nhdsWithin_le_nhds) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
    exact (one_le_div (by positivity)).mpr (one_div_sub_one_le_realZeta hs)
  · filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
    have hsub : s - 1 ≠ 0 := by linarith
    calc realZeta s / (1 / (s - 1))
        ≤ (1 + 1 / (s - 1)) / (1 / (s - 1)) :=
          div_le_div_of_nonneg_right (realZeta_le_one_add_one_div_sub_one hs) (by positivity)
      _ = s := by field_simp [hsub]; ring

/-- Limit $\zeta(s) \to 1$ as $s \to +\infty$. -/
theorem tendsto_realZeta_atTop : Tendsto realZeta atTop (𝓝 1) := by
  have hsub : Tendsto (fun s : ℝ ↦ s - 1) atTop atTop :=
    (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id).congr
      fun s ↦ (sub_eq_add_neg s 1).symm
  have hhi : Tendsto (fun s : ℝ ↦ 1 + 1 / (s - 1)) atTop (𝓝 1) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).add ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hsub)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with _ hs using (one_lt_realZeta hs).le
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with _ hs using
      realZeta_le_one_add_one_div_sub_one hs

/-- First-order Laurent expansion of `realZeta` at $s \to 1^+$:
$\zeta(s) = 1 / (s - 1) + \gamma + O(s - 1)$ as $s \to 1^+$. -/
theorem isBigO_realZeta_sub_one_div_sub_eulerMascheroni :
    (fun s : ℝ ↦ realZeta s - 1 / (s - 1) - Real.eulerMascheroniConstant)
      =O[𝓝[>] 1] (fun s : ℝ ↦ s - 1) := by
  have hdiff : DifferentiableAt ℝ (fun s : ℝ ↦ riemannZeta₀ (s : ℂ)) 1 :=
    ((differentiable_riemannZeta₀ (1 : ℂ)).hasDerivAt.comp_ofReal).differentiableAt
  have hO := hdiff.isBigO_sub.mono (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
  have hO' :
      (fun s : ℝ ↦ ((realZeta s - 1 / (s - 1) - Real.eulerMascheroniConstant : ℝ) : ℂ))
        =O[𝓝[>] 1] (fun s : ℝ ↦ s - 1) := by
    refine hO.congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
    have hne : (s : ℂ) ≠ 1 := by exact_mod_cast hs.ne'
    have h0 : riemannZeta₀ (s : ℂ) = riemannZeta (s : ℂ) - ((s : ℂ) - 1)⁻¹ := by
      rw [riemannZeta_eq_inv_sub_add hne]; ring
    rw [Complex.ofReal_one, riemannZeta₀_one, h0, ← ofReal_realZeta hs]
    push_cast; ring
  exact Complex.isBigO_ofReal_left.mp hO'

/-- Real derivative helper for `realZeta` at $s > 1$. -/
private lemma hasDerivAt_realZeta {s : ℝ} (hs : 1 < s) :
    HasDerivAt realZeta (deriv riemannZeta (s : ℂ)).re s := by
  have hne : (s : ℂ) ≠ 1 := by exact_mod_cast hs.ne'
  have hre : HasDerivAt (fun y : ℝ ↦ (riemannZeta (y : ℂ)).re)
      (deriv riemannZeta (s : ℂ)).re s :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt s
      (differentiableAt_riemannZeta hne).hasDerivAt.comp_ofReal
  refine hre.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hs] with y hy using realZeta_eq_re_riemannZeta hy

/-- For every real $s > 1$, `realZeta` is real-differentiable at $s$. -/
theorem differentiableAt_realZeta {s : ℝ} (hs : 1 < s) : DifferentiableAt ℝ realZeta s :=
  (hasDerivAt_realZeta hs).differentiableAt

/-- For every real $s > 1$, the real derivative of `realZeta` at $s$ agrees with the complex
derivative of `riemannZeta` at `(s : ℂ)`. -/
theorem ofReal_deriv_realZeta {s : ℝ} (hs : 1 < s) :
    ((deriv realZeta s : ℝ) : ℂ) = deriv riemannZeta (s : ℂ) := by
  have hne : (s : ℂ) ≠ 1 := by exact_mod_cast hs.ne'
  have h₁ : HasDerivAt (fun y : ℝ ↦ (realZeta y : ℂ)) ((deriv realZeta s : ℝ) : ℂ) s :=
    (differentiableAt_realZeta hs).hasDerivAt.ofReal_comp
  have h₂ : HasDerivAt (fun y : ℝ ↦ (realZeta y : ℂ)) (deriv riemannZeta (s : ℂ)) s :=
    (differentiableAt_riemannZeta hne).hasDerivAt.comp_ofReal.congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds hs] with y hy using ofReal_realZeta hy)
  exact h₁.unique h₂

/-- For every real $s > 1$, the real Dirichlet series $n \mapsto \Lambda(n + 1) / (n + 1)^s$ is
summable. -/
theorem summable_vonMangoldt_div_rpow {s : ℝ} (hs : 1 < s) :
    Summable (fun n : ℕ ↦ ArithmeticFunction.vonMangoldt (n + 1) / (n + 1 : ℝ) ^ s) := by
  have hL : Summable (fun n : ℕ ↦ LSeries.term ↗ArithmeticFunction.vonMangoldt (s : ℂ) (n + 1)) :=
    (summable_nat_add_iff 1).mpr
      (ArithmeticFunction.LSeriesSummable_vonMangoldt (by simpa using hs))
  refine Complex.summable_ofReal.mp (hL.congr fun n ↦ ?_)
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n), Complex.ofReal_div,
    Complex.ofReal_cpow (by positivity)]
  push_cast; rfl

/-- Logarithmic derivative Dirichlet series on the real axis: for every $s > 1$,
$-\zeta'(s) / \zeta(s) = \sum_{n=0}^{+\infty} \Lambda(n + 1) / (n + 1)^s$. -/
theorem neg_deriv_realZeta_div_eq_tsum_vonMangoldt {s : ℝ} (hs : 1 < s) :
    -deriv realZeta s / realZeta s =
      ∑' n : ℕ, ArithmeticFunction.vonMangoldt (n + 1) / (n + 1 : ℝ) ^ s := by
  have hs_re : 1 < ((s : ℂ)).re := by simpa using hs
  have hsum : LSeriesSummable ↗ArithmeticFunction.vonMangoldt (s : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hs_re
  have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs_re
  rw [LSeries, hsum.tsum_eq_zero_add, LSeries.term_zero, zero_add,
    ← ofReal_deriv_realZeta hs, ← ofReal_realZeta hs] at hL
  have hterm : (∑' n : ℕ, LSeries.term ↗ArithmeticFunction.vonMangoldt (s : ℂ) (n + 1)) =
      ((∑' n : ℕ, ArithmeticFunction.vonMangoldt (n + 1) / (n + 1 : ℝ) ^ s : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun n ↦ ?_
    rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n), Complex.ofReal_div,
      Complex.ofReal_cpow (by positivity)]
    push_cast; rfl
  rw [hterm] at hL
  exact Complex.ofReal_injective (by simpa using hL.symm)

/-- Asymptotic expansion of the logarithmic derivative of `realZeta` as $s \to 1^+$:
$\zeta'(s) / \zeta(s) = -1 / (s - 1) + \gamma + O(s - 1)$. -/
theorem isBigO_deriv_realZeta_div_realZeta :
    (fun s : ℝ ↦ deriv realZeta s / realZeta s - (-1 / (s - 1) + Real.eulerMascheroniConstant))
      =O[𝓝[>] 1] (fun s : ℝ ↦ s - 1) := by
  have hC := (Complex.isBigO_comp_ofReal_nhds_ne
    log_deriv_riemannZeta_add_inv_sub_sub_isBigO).mono (nhdsGT_le_nhdsNE 1)
  have hC' :
      (fun s : ℝ ↦ ((deriv realZeta s / realZeta s -
          (-1 / (s - 1) + Real.eulerMascheroniConstant) : ℝ) : ℂ))
        =O[𝓝[>] 1] (fun s : ℝ ↦ ((s - 1 : ℝ) : ℂ)) := by
    refine hC.congr' ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
      rw [← ofReal_deriv_realZeta hs, ← ofReal_realZeta hs]
      push_cast; ring
    · filter_upwards with s; push_cast; rfl
  exact Complex.isBigO_ofReal_left.mp (Complex.isBigO_ofReal_right.mp hC')

/-! ### Section 3: Exponential Chebyshev Function and Laplace–Mellin Transform -/

/-- The exponential Chebyshev function $\alpha(x) := \psi(e^x)$ for $x \in \mathbb{R}$. -/
noncomputable def psiExp (x : ℝ) : ℝ := Chebyshev.psi (Real.exp x)

/-- Defining formula for `Papers.arxiv_2404_13019.psiExp`. -/
theorem psiExp_def (x : ℝ) : psiExp x = Chebyshev.psi (Real.exp x) := by rfl

/-- Evaluation of `Papers.arxiv_2404_13019.psiExp` at $0$: $\alpha(0) = \psi(1) = 0$. -/
@[simp, grind =]
theorem psiExp_zero : psiExp 0 = 0 := by simp [psiExp_def]

/-- Nonnegativity of `Papers.arxiv_2404_13019.psiExp` on $\mathbb{R}$. -/
theorem psiExp_nonneg (x : ℝ) : 0 ≤ psiExp x := Chebyshev.psi_nonneg (Real.exp x)

/-- Monotonicity of `Papers.arxiv_2404_13019.psiExp` on $\mathbb{R}$. -/
theorem psiExp_mono : Monotone psiExp := Chebyshev.psi_mono.comp Real.exp_monotone

/-- Local integrability of `Papers.arxiv_2404_13019.psiExp` on $[0, +\infty)$. -/
theorem locallyIntegrableOn_psiExp :
    MeasureTheory.LocallyIntegrableOn psiExp (Set.Ici 0) MeasureTheory.volume :=
  psiExp_mono.locallyIntegrable.locallyIntegrableOn _

/-- Sum formula $\alpha(x) = \sum_{1 \le n \le \lfloor e^x \rfloor_+} \Lambda(n)$ for real $x$. -/
theorem psiExp_eq_sum_Icc_one (x : ℝ) :
    psiExp x = ∑ n ∈ Finset.Icc 1 ⌊Real.exp x⌋₊, ArithmeticFunction.vonMangoldt n :=
  psi_eq_sum_vonMangoldt_Icc_one (Real.exp x)

/-- For every real $x$, $\alpha(x) = \sum_{\log n \le x} \Lambda(n)$ over integers
$1 \le n \le \lfloor e^x \rfloor_+$. -/
theorem psiExp_eq_sum_log_le (x : ℝ) :
    psiExp x =
      ∑ n ∈ (Finset.Icc 1 ⌊Real.exp x⌋₊).filter (fun n : ℕ ↦ Real.log n ≤ x),
        ArithmeticFunction.vonMangoldt n := by
  rw [psiExp_eq_sum_Icc_one x]
  refine congrArg (Finset.sum · _) (Finset.filter_true_of_mem fun n hn ↦ ?_).symm
  rw [Finset.mem_Icc] at hn
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast hn.1
  have hn_le : (n : ℝ) ≤ Real.exp x :=
    (Nat.cast_le.mpr hn.2).trans (Nat.floor_le (Real.exp_pos x).le)
  exact (Real.log_le_log hn_pos hn_le).trans_eq (Real.log_exp x)

/-- The Laplace transform $g(s) := \int_0^{+\infty} \alpha(x) e^{-s x}\,dx$ of `psiExp`. -/
noncomputable def psiLaplace (s : ℝ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), psiExp x * Real.exp (-s * x)

/-- Defining Laplace-integral formula for `Papers.arxiv_2404_13019.psiLaplace`. -/
theorem psiLaplace_def (s : ℝ) :
    psiLaplace s = ∫ x in Set.Ioi (0 : ℝ), psiExp x * Real.exp (-s * x) := by rfl

/-- For every real $s > 1$, $x \mapsto \alpha(x) e^{-s x}$ is integrable on $(0, +\infty)$. -/
theorem integrableOn_psiExp_mul_exp {s : ℝ} (hs : 1 < s) :
    MeasureTheory.IntegrableOn (fun x : ℝ ↦ psiExp x * Real.exp (-s * x))
      (Set.Ioi 0) MeasureTheory.volume := by
  have hdom : IntegrableOn
      (fun x : ℝ ↦ (Real.log 4 + 4) * Real.exp (-(s - 1) * x)) (Set.Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (by linarith : -(s - 1) < 0) 0).const_mul (Real.log 4 + 4)
  refine hdom.mono' (psiExp_mono.measurable.mul (by fun_prop)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (psiExp_nonneg x) (Real.exp_pos _).le)]
  calc psiExp x * Real.exp (-s * x)
      ≤ ((Real.log 4 + 4) * Real.exp x) * Real.exp (-s * x) :=
        mul_le_mul_of_nonneg_right
          (Chebyshev.psi_le_const_mul_self (Real.exp_pos x).le) (Real.exp_pos _).le
    _ = (Real.log 4 + 4) * (Real.exp x * Real.exp (-s * x)) := by ring
    _ = (Real.log 4 + 4) * Real.exp (-(s - 1) * x) := by rw [← Real.exp_add]; congr 2; ring

/-- Pointwise identity relating the Laplace integrand at $x$ and the Mellin integrand at
$v = e^x$. -/
private lemma exp_smul_mellin_eq_laplace (s x : ℝ) :
    Real.exp x • ((Real.exp x) ^ (-s - 1) * Chebyshev.psi (Real.exp x)) =
      psiExp x * Real.exp (-s * x) := by
  rw [smul_eq_mul, psiExp_def, Real.rpow_def_of_pos (Real.exp_pos x), Real.log_exp]
  calc Real.exp x * (Real.exp (x * (-s - 1)) * Chebyshev.psi (Real.exp x))
      = Chebyshev.psi (Real.exp x) * (Real.exp x * Real.exp (x * (-s - 1))) := by ring
    _ = Chebyshev.psi (Real.exp x) * Real.exp (-s * x) := by rw [← Real.exp_add]; congr 2; ring

/-- For every real $s > 1$, $v \mapsto v^{-s - 1} \psi(v)$ is integrable on $(1, +\infty)$. -/
theorem integrableOn_psi_mul_rpow_Ioi_one {s : ℝ} (hs : 1 < s) :
    MeasureTheory.IntegrableOn (fun v : ℝ ↦ v ^ (-s - 1) * Chebyshev.psi v)
      (Set.Ioi 1) MeasureTheory.volume := by
  have h := integrableOn_comp_exp_Ioi (fun v : ℝ ↦ v ^ (-s - 1) * Chebyshev.psi v) 0
  rw [Real.exp_zero] at h
  exact h.mp ((integrableOn_psiExp_mul_exp hs).congr_fun
    (fun x _ ↦ (exp_smul_mellin_eq_laplace s x).symm) measurableSet_Ioi)

/-- Change of variables $v = e^x$ expressing $g(s)$ as the Mellin integral
$\int_1^{+\infty} v^{-s - 1} \psi(v)\,dv$ for $s > 1$. -/
theorem psiLaplace_eq_mellin {s : ℝ} (hs : 1 < s) :
    psiLaplace s = ∫ v in Set.Ioi (1 : ℝ), v ^ (-s - 1) * Chebyshev.psi v := by
  have h₁ := intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_psiExp_mul_exp hs) tendsto_id
  have h₂ := intervalIntegral_tendsto_integral_Ioi 1
    (integrableOn_psi_mul_rpow_Ioi_one hs) Real.tendsto_exp_atTop
  rw [psiLaplace_def]
  refine tendsto_nhds_unique h₁ (h₂.congr' ?_)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with b hb
  have hexp_le : (1 : ℝ) ≤ Real.exp b := Real.one_le_exp hb
  have himg : Real.exp '' Set.Ioc 0 b = Set.Ioc 1 (Real.exp b) := by
    ext v
    simp only [Set.mem_image, Set.mem_Ioc]
    refine ⟨fun ⟨x, ⟨hx0, hxb⟩, hxv⟩ ↦ ?_, fun ⟨hv1, hvb⟩ ↦ ?_⟩
    · exact hxv ▸ ⟨Real.one_lt_exp_iff.mpr hx0, Real.exp_le_exp.mpr hxb⟩
    · have hv_pos : 0 < v := by linarith
      exact ⟨Real.log v, ⟨Real.log_pos hv1,
        (Real.log_le_log hv_pos hvb).trans_eq (Real.log_exp b)⟩, Real.exp_log hv_pos⟩
  dsimp only [id_eq]
  rw [intervalIntegral.integral_of_le hexp_le, intervalIntegral.integral_of_le hb, ← himg,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc
      (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn]
  refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
  rw [abs_of_pos (Real.exp_pos x), exp_smul_mellin_eq_laplace]

/-- Exact identity $g(s) = -\zeta'(s) / (s \zeta(s))$ for all $s > 1$. -/
theorem psiLaplace_eq_neg_deriv_realZeta_div {s : ℝ} (hs : 1 < s) :
    psiLaplace s = -deriv realZeta s / (s * realZeta s) := by
  have hs_re : (1 : ℝ) < ((s : ℂ)).re := by simpa using hs
  have hO : (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k)
      =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 : ℝ)) := by
    refine IsBigO.of_bound (Real.log 4 + 4) (Eventually.of_forall fun n ↦ ?_)
    have hnn : 0 ≤ ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k :=
      Finset.sum_nonneg fun _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg
    rw [Real.norm_eq_abs, abs_of_nonneg hnn, Real.rpow_one, Real.norm_eq_abs,
      abs_of_nonneg (Nat.cast_nonneg n)]
    have hpsi : (∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k) = Chebyshev.psi n := by
      simpa only [Nat.floor_natCast] using (psi_eq_sum_vonMangoldt_Icc_one (n : ℝ)).symm
    exact hpsi ▸ Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg n)
  have hL := LSeries_eq_mul_integral_of_nonneg (fun n ↦ ArithmeticFunction.vonMangoldt n)
    zero_le_one hs_re hO (fun _ ↦ ArithmeticFunction.vonMangoldt_nonneg)
  have hL_eq : LSeries (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) (s : ℂ) =
      LSeries ↗ArithmeticFunction.vonMangoldt (s : ℂ) := rfl
  rw [hL_eq, ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs_re,
    ← ofReal_deriv_realZeta hs, ← ofReal_realZeta hs] at hL
  have hint_eq :
      (∫ t in Set.Ioi (1 : ℝ),
        (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (ArithmeticFunction.vonMangoldt k : ℂ)) *
          (t : ℂ) ^ (-((s : ℂ) + 1))) =
      ((∫ t in Set.Ioi (1 : ℝ), t ^ (-s - 1) * Chebyshev.psi t : ℝ) : ℂ) := by
    rw [show ((∫ t in Set.Ioi (1 : ℝ), t ^ (-s - 1) * Chebyshev.psi t : ℝ) : ℂ) =
        Complex.ofRealCLM (∫ t in Set.Ioi (1 : ℝ), t ^ (-s - 1) * Chebyshev.psi t) from rfl,
      ← Complex.ofRealCLM.integral_comp_comm (integrableOn_psi_mul_rpow_Ioi_one hs)]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht1 : 1 ≤ t := ht.out.le
    have hsum_t : (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (ArithmeticFunction.vonMangoldt k : ℂ)) =
        (Chebyshev.psi t : ℂ) := by rw [psi_eq_sum_vonMangoldt_Icc_one t, Complex.ofReal_sum]
    have hpow_t : (t : ℂ) ^ (-((s : ℂ) + 1)) = ((t ^ (-s - 1) : ℝ) : ℂ) := by
      rw [show -((s : ℂ) + 1) = ((-s - 1 : ℝ) : ℂ) by push_cast; ring,
        Complex.ofReal_cpow (by linarith)]
    rw [hsum_t, hpow_t, ← Complex.ofReal_mul, mul_comm]; rfl
  rw [hint_eq, ← psiLaplace_eq_mellin hs] at hL
  have hreal : -deriv realZeta s / realZeta s = s * psiLaplace s :=
    Complex.ofReal_injective (by simpa using hL)
  have hs0 : s ≠ 0 := by linarith
  calc psiLaplace s = (-deriv realZeta s / realZeta s) / s := by
        rw [hreal, mul_div_cancel_left₀ _ hs0]
    _ = -deriv realZeta s / (s * realZeta s) := by rw [div_div, mul_comm]

/-- First asymptotic expansion of $g(s)$ as $s \to 1^+$:
$g(s) = \frac{1}{s(s - 1)} - \frac{\gamma}{s} + O(s - 1)$. -/
theorem isBigO_psiLaplace_sub_first :
    (fun s : ℝ ↦ psiLaplace s - (1 / (s * (s - 1)) - Real.eulerMascheroniConstant / s))
      =O[𝓝[>] 1] (fun s : ℝ ↦ s - 1) := by
  have hinv : (fun s : ℝ ↦ -(1 / s)) =O[𝓝[>] 1] (fun _ : ℝ ↦ (1 : ℝ)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
    rw [Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity : 0 < 1 / s),
      Real.norm_eq_abs, abs_one, one_mul]
    exact (div_le_one (by linarith)).mpr hs.le
  have hmul := (hinv.mul isBigO_deriv_realZeta_div_realZeta).congr_right
    fun s ↦ one_mul (s - 1)
  refine hmul.congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
  have hs0 : s ≠ 0 := by linarith
  have hsub : s - 1 ≠ 0 := by linarith
  rw [psiLaplace_eq_neg_deriv_realZeta_div hs]
  field_simp [hs0, hsub]; ring

/-- Second asymptotic expansion of $g(s)$ as $s \to 1^+$:
$g(s) = \frac{1}{s - 1} - \frac{1 + \gamma}{s} + O(s - 1)$. -/
theorem isBigO_psiLaplace_sub_second :
    (fun s : ℝ ↦ psiLaplace s - (1 / (s - 1) - (1 + Real.eulerMascheroniConstant) / s))
      =O[𝓝[>] 1] (fun s : ℝ ↦ s - 1) := by
  refine isBigO_psiLaplace_sub_first.congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
  have hs0 : s ≠ 0 := by linarith
  have hsub : s - 1 ≠ 0 := by linarith
  field_simp [hs0, hsub]; ring

/-- Pole residue limit for $g(s)$ at $s \to 1^+$:
$\lim_{s \to 1^+} \bigl(g(s) - \frac{1}{s - 1}\bigr) = -(1 + \gamma)$. -/
theorem tendsto_psiLaplace_sub_one_div :
    Tendsto (fun s : ℝ ↦ psiLaplace s - 1 / (s - 1))
      (𝓝[>] 1) (𝓝 (-(1 + Real.eulerMascheroniConstant))) := by
  have hsub0 : Tendsto (fun s : ℝ ↦ s - 1) (𝓝[>] 1) (𝓝 0) := by
    have hc : ContinuousAt (fun s : ℝ ↦ s - 1) 1 := by fun_prop
    simpa only [sub_self] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hrem := isBigO_psiLaplace_sub_second.trans_tendsto hsub0
  have hmain : Tendsto (fun s : ℝ ↦ -(1 + Real.eulerMascheroniConstant) / s)
      (𝓝[>] 1) (𝓝 (-(1 + Real.eulerMascheroniConstant))) := by
    have hc : ContinuousAt (fun s : ℝ ↦ -(1 + Real.eulerMascheroniConstant) / s) 1 := by
      fun_prop (disch := norm_num)
    simpa only [div_one] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hadd := hrem.add hmain
  rw [zero_add] at hadd
  exact hadd.congr fun s ↦ by ring

/-- Asymptotic equivalence $g(s) \sim 1 / (s - 1)$ as $s \to 1^+$. -/
theorem isEquivalent_psiLaplace_one_div_sub_one :
    psiLaplace ~[𝓝[>] 1] (fun s : ℝ ↦ 1 / (s - 1)) := by
  have hne : ∀ᶠ s : ℝ in 𝓝[>] 1, 1 / (s - 1) ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s) using one_div_ne_zero (by linarith)
  rw [isEquivalent_iff_tendsto_one hne]
  have hsub0 : Tendsto (fun s : ℝ ↦ s - 1) (𝓝[>] 1) (𝓝 0) := by
    have hc : ContinuousAt (fun s : ℝ ↦ s - 1) 1 := by fun_prop
    simpa only [sub_self] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hprod := tendsto_const_nhds (x := (1 : ℝ)) |>.add (hsub0.mul tendsto_psiLaplace_sub_one_div)
  simp only [zero_mul, add_zero] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
  have hsub : s - 1 ≠ 0 := by linarith
  simp only [Pi.div_apply]; field_simp [hsub]; ring

/-- Asymptotic equivalence $g(s) \sim \zeta(s)$ as $s \to 1^+$. -/
theorem isEquivalent_psiLaplace_realZeta :
    psiLaplace ~[𝓝[>] 1] realZeta :=
  isEquivalent_psiLaplace_one_div_sub_one.trans
    isEquivalent_realZeta_one_div_sub_one.symm

end Papers.arxiv_2404_13019
