module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Zullo, "Lommel functions, Pad\'e
   approximants and hypergeometric functions", arXiv:2406.19359v1,
   https://arxiv.org/abs/2406.19359v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Contiguous
public import Papers.arxiv_2406_19359.Defs

import Papers.arxiv_2406_19359.AlgebraicKernels.HalfIntProd
import Papers.arxiv_2406_19359.IntegralZeros
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-! # Half-Integer Gamma-Series and Low-Order Kernels (Section 3.1)
Helper module for `Papers.arxiv_2406_19359.AlgebraicKernels`, formalizing Eqs. (13), (15), and
(16) of Federico Zullo, *Lommel functions,
Padé approximants and hypergeometric functions* (`arXiv:2406.19359v1`). -/

public section
noncomputable section
open scoped Nat Real Topology Interval
open MeasureTheory Finset Polynomial Hypergeometric Real
namespace Papers.arxiv_2406_19359

private lemma poch_ne_zero {c : ℝ} {N : ℕ} (hc : ∀ k ≤ N, c + (k : ℝ) ≠ 0) {k : ℕ} (hk : k ≤ N) :
    (ascPochhammer ℝ k).eval c ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨j, hj, hj0⟩; exact hc j (hj.le.trans hk)
    (by linear_combination hj0)
private lemma integral_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) {a b : ℝ} (hf : ∀ i ∈ s,
    IntervalIntegrable (f i) volume a b) : IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b ∧
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [intervalIntegrable_const]
  | insert i s hi ih =>
    obtain ⟨his, hsum⟩ := ih fun j hj => hf j (mem_insert_of_mem hj); have hfi := hf i
      (mem_insert_self i s); refine ⟨by simp only [sum_insert hi]; exact hfi.add his, ?_⟩; simp only
      [sum_insert hi]; rw [intervalIntegral.integral_add hfi his, hsum]
/-- **Section 3, Eq. (12)**: Kernel reduction for $\nu = n + 1/2$. -/
private lemma poch_mul_fact (n k : ℕ) : (ascPochhammer ℝ k).eval ((n : ℝ) + 1) * (n ! : ℝ) = ((n +
    k)! : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, mul_right_comm, ih, Nat.add_succ, Nat.factorial_succ]; push_cast;
      ring
private lemma hyp_term_prod (n k : ℕ) (μ : ℝ) : ((ascPochhammer ℝ k).eval (-(n : ℝ)) *
    (ascPochhammer ℝ k).eval ((n : ℝ) + 1)) / ((k ! : ℝ) * (ascPochhammer ℝ k).eval (μ + 1 / 2) * (2
    : ℝ) ^ k) = ∏ q ∈ range k, (((q : ℝ) - (n : ℝ)) * ((q : ℝ) + (n : ℝ) + 1)) / (((q : ℝ) + 1) * (2
    * μ + 2 * (q : ℝ) + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, ← ih, ascPochhammer_succ_eval k (-(n : ℝ)), ascPochhammer_succ_eval k ((n :
      ℝ) + 1), ascPochhammer_succ_eval k (μ + 1 / 2), Nat.factorial_succ, pow_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one, div_mul_div_comm]; exact congr_arg₂ (· / ·) (by ring) (by ring)
private lemma intervalIntegrable_sin_mul_one_sub_rpow (k : ℕ) {μ : ℝ} (hμ : -1 / 2 < μ) (z : ℝ) :
    IntervalIntegrable (fun t : ℝ => sin (z * t) * (1 - t) ^ ((k : ℝ) + μ - 1 / 2)) volume 0 1 := by
  have hb : 0 < (k : ℝ) + μ + 1 / 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hw := TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow zero_lt_one hb
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have hw' : IntervalIntegrable (fun t : ℝ => (1 - t) ^ ((k : ℝ) + μ - 1 / 2)) volume 0 1 := by
    have he : (k : ℝ) + μ + 1 / 2 - 1 = (k : ℝ) + μ - 1 / 2 := by ring
    have hfun : (fun t : ℝ => (1 - t) ^ ((k : ℝ) + μ - 1 / 2)) =
        (fun t : ℝ => t ^ ((1 : ℝ) - 1) * (1 - t) ^ ((k : ℝ) + μ + 1 / 2 - 1)) := by
      funext t; rw [sub_self, rpow_zero, one_mul, he]
    rw [hfun]; exact hw
  have hcont : ContinuousOn (fun t : ℝ => sin (z * t)) (Set.uIcc 0 1) :=
    (Continuous.continuousOn (by fun_prop))
  simpa only [mul_comm] using hw'.mul_continuousOn hcont
private lemma integral_sin_lommelKernel_add_half_eq_inv_mul_sum (n : ℕ) {μ : ℝ} (hμ : -1 / 2 < μ)
    (z : ℝ) :
    ∫ t in (0 : ℝ)..1, sin (z * t) * lommelKernel μ ((n : ℝ) + 1 / 2) t =
      (₂F₁ (-(n : ℝ)) ((n : ℝ) + 1) (μ + 1 / 2) (1 / 2 : ℝ))⁻¹ *
        ∑ k ∈ range (n + 1),
          (∏ q ∈ range k,
            (((q : ℝ) - (n : ℝ)) * ((q : ℝ) + (n : ℝ) + 1)) /
              (((q : ℝ) + 1) * (2 * μ + 2 * (q : ℝ) + 1))) *
            ∫ t in (0 : ℝ)..1, sin (z * t) * (1 - t) ^ ((k : ℝ) + μ - 1 / 2) := by
  simp_rw [← intervalIntegral.integral_const_mul]
  rw [← (integral_sum (range (n + 1)) _ (fun k _ =>
    (intervalIntegrable_sin_mul_one_sub_rpow k hμ z).const_mul _)).2,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae ?_; rw [Set.uIoc_of_le zero_le_one]
  filter_upwards [ae_iff.mpr (show volume {t : ℝ | ¬ t ≠ 1} = 0 by simp)] with t ht1 ⟨_, ht_le⟩
  have h1t : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht_le ht1)
  rw [lommelKernel_add_half_right,
    ordinaryHypergeometric_neg_natCast_eq_sum_ascPochhammer n ((n : ℝ) + 1) (μ + 1 / 2)
      ((1 - t) / 2)]
  set F0 := ₂F₁ (-(n : ℝ)) ((n : ℝ) + 1) (μ + 1 / 2) (1 / 2 : ℝ)
  have hmul (S : ℝ) : sin (z * t) * ((1 - t) ^ (μ - 1 / 2) * (S / F0)) =
      F0⁻¹ * (S * (sin (z * t) * (1 - t) ^ (μ - 1 / 2))) := by
    rw [div_eq_inv_mul]; ring
  rw [hmul, sum_mul]; congr 1
  refine sum_congr rfl fun k _ => ?_
  have hr : (1 - t) ^ (k : ℝ) * (1 - t) ^ (μ - 1 / 2) = (1 - t) ^ ((k : ℝ) + μ - 1 / 2) := by
    rw [← rpow_add h1t, add_sub_assoc]
  rw [div_pow, ← hyp_term_prod n k μ, ← rpow_natCast (1 - t) k, ← hr]; ring
/-- **Section 3, Eq. (13)**: Gamma-series expansion of kernel integral for
$\mu > -1/2$, $(\mu + 2j + 1)^2 \ne (n + 1/2)^2$, and $z > 0$. -/
theorem integral_sin_lommelKernel_eq_sum_gamma (n : ℕ) {μ : ℝ} (hμ : -1 / 2 < μ)
    (hμν : ∀ j : ℕ, (μ + 2 * (j : ℝ) + 1) ^ 2 ≠ ((n : ℝ) + 1 / 2) ^ 2)
    {z : ℝ} (hz : 0 < z) :
    z ^ μ * (∫ t in (0 : ℝ)..1, sin (z * t) * lommelKernel μ ((n : ℝ) + 1 / 2) t) =
      (Gamma ((2 * μ + 3 + 2 * (n : ℝ)) / 4) * Gamma ((2 * μ + 1 - 2 * (n : ℝ)) / 4) /
        ((2 : ℝ) ^ (1 / 2 - μ) * (n ! : ℝ) * sqrt π)) * z ^ μ *
      ∑ k ∈ range (n + 1),
        ((-1 : ℝ) ^ k * ((n + k)! : ℝ) /
          ((2 : ℝ) ^ k * Gamma ((k : ℝ) + μ + 1 / 2)) * (n.choose k : ℝ)) *
        ∫ t in (0 : ℝ)..1, sin (z * t) * (1 - t) ^ ((k : ℝ) + μ - 1 / 2) := by
  have hG0 : Gamma (μ + 1 / 2) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
  have hfac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hc : ∀ k : ℕ, (μ + 1 / 2) + (k : ℝ) ≠ 0 := fun k =>
    by linarith [Nat.cast_nonneg (α := ℝ) k]
  set G1 := Gamma ((2 * μ + 3 + 2 * (n : ℝ)) / 4)
  set G2 := Gamma ((2 * μ + 1 - 2 * (n : ℝ)) / 4)
  set G0 := Gamma (μ + 1 / 2)
  set P := (2 : ℝ) ^ (1 / 2 - μ)
  have hG1 : G1 ≠ 0 := (Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])).ne'
  have hG2 : G2 ≠ 0 := Real.Gamma_ne_zero fun j hj => by
    have heq : μ + 2 * (j : ℝ) + 1 = (n : ℝ) + 1 / 2 := by linarith
    exact hμν j (by rw [heq])
  have hP : P ≠ 0 := (rpow_pos_of_pos two_pos _).ne'
  have hpi : sqrt π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  have hF0_inv :
      (₂F₁ (-(n : ℝ)) ((n : ℝ) + 1) (μ + 1 / 2) (1 / 2 : ℝ))⁻¹ =
        G1 * G2 / (P * sqrt π * G0) := by
    have hbailey := ordinaryHypergeometric_eval_half (μ := μ) (ν := (n : ℝ) + 1 / 2) hc
    rw [show 1 / 2 + ((n : ℝ) + 1 / 2) = (n : ℝ) + 1 by ring,
      show 1 / 2 - ((n : ℝ) + 1 / 2) = -(n : ℝ) by ring,
      ordinaryHypergeometric_symm ((n : ℝ) + 1) (-(n : ℝ)),
      show (μ + 1 + ((n : ℝ) + 1 / 2)) / 2 = (2 * μ + 3 + 2 * (n : ℝ)) / 4 by ring,
      show (μ + 1 - ((n : ℝ) + 1 / 2)) / 2 = (2 * μ + 1 - 2 * (n : ℝ)) / 4 by ring] at hbailey
    refine inv_eq_of_mul_eq_one_right ?_
    rw [hbailey]
    change (P * sqrt π * G0 / (G1 * G2)) * (G1 * G2 / (P * sqrt π * G0)) = 1
    field_simp [hG1, hG2, hP, hpi, hG0]
  have hzμ : z ^ μ ≠ 0 := (rpow_pos_of_pos hz μ).ne'
  have hpre : (G1 * G2 / (P * (n ! : ℝ) * sqrt π)) * z ^ μ =
      z ^ μ * (G1 * G2 / (P * sqrt π * G0)) * (G0 / (n ! : ℝ)) := by field_simp [hG0, hfac, hzμ]
  rw [integral_sin_lommelKernel_add_half_eq_inv_mul_sum n hμ z, hF0_inv, ← mul_assoc (z ^ μ),
    hpre, mul_assoc (z ^ μ * (G1 * G2 / (P * sqrt π * G0))) (G0 / (n ! : ℝ)),
    mul_sum (s := range (n + 1)) (a := G0 / (n ! : ℝ))]
  congr 1; refine sum_congr rfl fun k _ => ?_
  rw [← hyp_term_prod n k μ]
  have hkfac : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hneg' :
      (ascPochhammer ℝ k).eval (-(n : ℝ)) = (-1 : ℝ) ^ k * (n.choose k : ℝ) * (k ! : ℝ) := by
    by_cases hkn : k ≤ n
    · rw [ascPochhammer_eval_neg_natCast_eq_Gamma_div hkn, ← Nat.cast_sub hkn,
        Gamma_nat_eq_factorial, Gamma_nat_eq_factorial]
      have hch : (n.choose k : ℝ) * (k ! : ℝ) * ((n - k)! : ℝ) = (n ! : ℝ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
      have hnk : ((n - k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero
      rw [div_eq_iff hnk, ← hch]; ring
    · have hgt : n < k := Nat.lt_of_not_ge hkn
      have hzero : (ascPochhammer ℝ k).eval (-(n : ℝ)) = 0 := by
        rw [ascPochhammer_eval_eq_zero_iff]
        exact ⟨n, hgt, by ring⟩
      rw [hzero, Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, mul_zero, zero_mul]
  have hGk : Gamma ((k : ℝ) + μ + 1 / 2) = (ascPochhammer ℝ k).eval (μ + 1 / 2) * G0 := by
    dsimp only [G0]; rw [show (k : ℝ) + μ + 1 / 2 = (μ + 1 / 2) + (k : ℝ) by ring]
    exact ((div_eq_iff hG0).mp (ascPochhammer_eval_pos_eq_Gamma_div (by linarith) k).symm)
  have hpoch_k : (ascPochhammer ℝ k).eval (μ + 1 / 2) ≠ 0 :=
    poch_ne_zero (N := k) (fun j _ => by linarith [Nat.cast_nonneg (α := ℝ) j]) le_rfl
  rw [hneg', hGk, ← poch_mul_fact n k]; field_simp [hG0, hfac, hkfac, hpoch_k]
/-- **Section 3, Eq. (13)**: Gamma-series representation of
$s_{\mu, n + 1/2}(z)$ for $\mu > -1/2$, $(\mu + 2j + 1)^2 \ne (n + 1/2)^2$, and $z > 0$. -/
theorem lommelS_add_half_eq_sum_gamma (n : ℕ) {μ z : ℝ} (hμ : -1 / 2 < μ)
    (hμν : ∀ j : ℕ, (μ + 2 * (j : ℝ) + 1) ^ 2 ≠ ((n : ℝ) + 1 / 2) ^ 2) (hz : 0 < z) :
    lommelS μ ((n : ℝ) + 1 / 2) z =
      (Gamma ((2 * μ + 3 + 2 * (n : ℝ)) / 4) * Gamma ((2 * μ + 1 - 2 * (n : ℝ)) / 4) /
        ((2 : ℝ) ^ (1 / 2 - μ) * (n ! : ℝ) * sqrt π)) * z ^ μ *
      ∑ k ∈ range (n + 1),
        ((-1 : ℝ) ^ k * ((n + k)! : ℝ) /
          ((2 : ℝ) ^ k * Gamma ((k : ℝ) + μ + 1 / 2)) * (n.choose k : ℝ)) *
        ∫ t in (0 : ℝ)..1, sin (z * t) * (1 - t) ^ ((k : ℝ) + μ - 1 / 2) := by
  rw [lommelS_eq_integral_lommelKernel hμ hμν hz,
    integral_sin_lommelKernel_eq_sum_gamma n hμ hμν hz]
private lemma hyp_neg_one (b c x : ℝ) : ₂F₁ (-((1 : ℕ) : ℝ)) b c x = 1 - b / c * x := by
  rw [ordinaryHypergeometric_neg_natCast_eq_sum_choose 1]; simp only [sum_range_succ, range_one,
    sum_singleton, Nat.choose, ascPochhammer_zero, eval_one, ascPochhammer_succ_eval, Nat.cast_zero,
    Nat.cast_one]; ring
private lemma hyp_neg_two (b c x : ℝ) : ₂F₁ (-((2 : ℕ) : ℝ)) b c x = 1 - 2 * (b / c) * x + (b * (b +
    1)) / (c * (c + 1)) * x ^ 2 := by
  rw [ordinaryHypergeometric_neg_natCast_eq_sum_choose 2]; simp only [sum_range_succ, range_one,
    sum_singleton, Nat.choose, ascPochhammer_zero, eval_one, ascPochhammer_succ_eval, Nat.cast_zero,
    Nat.cast_one]; ring
/-- **Section 3, Eq. (15)**: Kernel identity for $\nu = 3/2$ ($n = 1$). -/
theorem lommelKernel_three_halves {μ : ℝ} (t : ℝ) (hμ : 2 * μ - 1 ≠ 0) (hμ' : 2 * μ + 1 ≠ 0) :
    lommelKernel μ (3 / 2) t = (1 - t) ^ (μ - 1 / 2) * (1 + 2 / (2 * μ - 1) * t) := by
  have h32 : (3 / 2 : ℝ) = ((1 : ℕ) : ℝ) + 1 / 2 := (by norm_num); have hc0 : μ + 1 / 2 ≠ 0 :=
    (by intro h; apply hμ'; linarith); have hdiv : (((1 : ℕ) : ℝ) + 1) / (μ + 1 / 2) = 4 / (2 * μ +
    1) := (by rw [div_eq_div_iff hc0 hμ']; push_cast; ring); have hden : 1 - 4 / (2 * μ + 1) * (1 /
    2 : ℝ) ≠ 0 :=
    (by intro h; apply hμ; have h' : (2 * μ + 1) * (1 - 4 / (2 * μ + 1) * (1 / 2 : ℝ)) = 2 * μ - 1
          := (by field_simp [hμ']; ring); rw [h, mul_zero] at h'; exact h'.symm); rw [h32,
    lommelKernel_add_half_right, hyp_neg_one, hyp_neg_one, hdiv]; congr 1; rw [div_eq_iff hden];
    apply mul_left_cancel₀ hμ; apply mul_left_cancel₀ hμ'; field_simp [hμ, hμ']; ring
/-- **Section 3, Eq. (15)**: Integral formula for $\nu = 3/2$
($\mu > -1/2$, $2\mu - 1 \ne 0$, $z > 0$). -/
theorem integral_sin_lommelKernel_three_halves {μ : ℝ} (hμ_gt : -1 / 2 < μ)
    (hμ : 2 * μ - 1 ≠ 0) {z : ℝ} (hz : 0 < z) :
    z ^ μ * (∫ t in (0 : ℝ)..1, sin (z * t) * lommelKernel μ (3 / 2) t) =
      z ^ μ * ∫ t in (0 : ℝ)..1,
        (1 - t) ^ (μ - 1 / 2) * (1 + 2 / (2 * μ - 1) * t) * sin (z * t) := by
  have hμ' : 2 * μ + 1 ≠ 0 := by linarith
  rw [mul_left_cancel_iff_of_pos (rpow_pos_of_pos hz μ)]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [lommelKernel_three_halves t hμ hμ', mul_comm]
/-- **Section 3, Eq. (15)**: Integral representation for $s_{\mu, 3/2}(z)$ when
$\mu > -1/2$, $2\mu - 1 \ne 0$, and $z > 0$. -/
theorem lommelS_three_halves {μ z : ℝ} (hμ : -1 / 2 < μ) (hμ1 : 2 * μ - 1 ≠ 0) (hz : 0 < z) :
    lommelS μ (3 / 2) z =
      z ^ μ * ∫ t in (0 : ℝ)..1,
        (1 - t) ^ (μ - 1 / 2) * (1 + 2 / (2 * μ - 1) * t) * sin (z * t) := by
  have hμν : ∀ j : ℕ, (μ + 2 * (j : ℝ) + 1) ^ 2 ≠ (3 / 2 : ℝ) ^ 2 := by
    intro j hsq
    have heq : μ + 2 * (j : ℝ) + 1 = 3 / 2 := by
      have hpos : 0 < μ + 2 * (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
      nlinarith
    cases j with
    | zero => exact hμ1 (by simp at heq; linarith)
    | succ k => push_cast at heq; linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [lommelS_eq_integral_lommelKernel hμ hμν hz,
    integral_sin_lommelKernel_three_halves hμ hμ1 hz]
/-- **Section 3, Eq. (16)**: Kernel identity for $\nu = 5/2$ ($n = 2$). -/
theorem lommelKernel_five_halves {μ : ℝ} (t : ℝ) (hμ1 : 2 * μ + 1 ≠ 0) (hμ2 : 2 * μ - 3 ≠ 0) (hμ3 :
    2 * μ + 3 ≠ 0) : lommelKernel μ (5 / 2) t = (1 - t) ^ (μ - 1 / 2) * (1 + 6 * (2 * μ - 1) / ((2 *
    μ + 1) * (2 * μ - 3)) * t + 12 / ((2 * μ + 1) * (2 * μ - 3)) * t ^ 2) := by
  have h52 : (5 / 2 : ℝ) = ((2 : ℕ) : ℝ) + 1 / 2 := (by norm_num); have hc0 : μ + 1 / 2 ≠ 0 :=
    (by intro h; apply hμ1; linarith); have hc1 : μ + 1 / 2 + 1 ≠ 0 :=
    (by intro h; apply hμ3; linarith); have hdiv1 : (((2 : ℕ) : ℝ) + 1) / (μ + 1 / 2) = 6 / (2 * μ +
    1) := (by rw [div_eq_div_iff hc0 hμ1]; push_cast; ring); have hdiv2 : ((((2 : ℕ) : ℝ) + 1) *
    (((2 : ℕ) : ℝ) + 1 + 1)) / ((μ + 1 / 2) * (μ + 1 / 2 + 1)) = 48 / ((2 * μ + 1) * (2 * μ + 3)) :=
    (by rw [div_eq_div_iff (mul_ne_zero hc0 hc1) (mul_ne_zero hμ1 hμ3)]; push_cast; ring); have
    hden_eq : 1 - 2 * (6 / (2 * μ + 1)) * (1 / 2 : ℝ) + 48 / ((2 * μ + 1) * (2 * μ + 3)) * (1 / 2 :
    ℝ) ^ 2 = (2 * μ - 3) / (2 * μ + 3) :=
    (by rw [eq_div_iff hμ3]; apply mul_left_cancel₀ hμ1; field_simp [hμ1, hμ3]; ring); rw [h52,
    lommelKernel_add_half_right, hyp_neg_two, hyp_neg_two, hdiv1, hdiv2, hden_eq]; congr 1; rw
    [div_eq_iff (div_ne_zero hμ2 hμ3)]; apply mul_left_cancel₀ hμ1; apply mul_left_cancel₀ hμ2;
    apply mul_left_cancel₀ hμ3; field_simp [hμ1, hμ2, hμ3]; ring
/-- **Section 3, Eq. (16)**: Integral formula for $\nu = 5/2$
($\mu > -1/2$, $2\mu - 3 \ne 0$, $z > 0$). -/
theorem integral_sin_lommelKernel_five_halves {μ : ℝ} (hμ : -1 / 2 < μ)
    (hμ2 : 2 * μ - 3 ≠ 0) {z : ℝ} (hz : 0 < z) :
    z ^ μ * (∫ t in (0 : ℝ)..1, sin (z * t) * lommelKernel μ (5 / 2) t) =
      z ^ μ * ∫ t in (0 : ℝ)..1,
        (1 - t) ^ (μ - 1 / 2) *
          (1 + 6 * (2 * μ - 1) / ((2 * μ + 1) * (2 * μ - 3)) * t +
            12 / ((2 * μ + 1) * (2 * μ - 3)) * t ^ 2) * sin (z * t) := by
  have hμ1 : 2 * μ + 1 ≠ 0 := by linarith
  have hμ3 : 2 * μ + 3 ≠ 0 := by linarith
  rw [mul_left_cancel_iff_of_pos (rpow_pos_of_pos hz μ)]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [lommelKernel_five_halves t hμ1 hμ2 hμ3, mul_comm]
/-- **Section 3, Eq. (16)**: Integral representation for $s_{\mu, 5/2}(z)$ when
$\mu > -1/2$, $2\mu - 3 \ne 0$, and $z > 0$. -/
theorem lommelS_five_halves {μ z : ℝ} (hμ : -1 / 2 < μ) (hμ2 : 2 * μ - 3 ≠ 0) (hz : 0 < z) :
    lommelS μ (5 / 2) z =
      z ^ μ * ∫ t in (0 : ℝ)..1,
        (1 - t) ^ (μ - 1 / 2) *
          (1 + 6 * (2 * μ - 1) / ((2 * μ + 1) * (2 * μ - 3)) * t +
            12 / ((2 * μ + 1) * (2 * μ - 3)) * t ^ 2) * sin (z * t) := by
  have hμν : ∀ j : ℕ, (μ + 2 * (j : ℝ) + 1) ^ 2 ≠ (5 / 2 : ℝ) ^ 2 := by
    intro j hsq
    have heq : μ + 2 * (j : ℝ) + 1 = 5 / 2 := by
      have hpos : 0 < μ + 2 * (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
      nlinarith
    cases j with
    | zero => exact hμ2 (by simp at heq; linarith)
    | succ k => push_cast at heq; linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [lommelS_eq_integral_lommelKernel hμ hμν hz,
    integral_sin_lommelKernel_five_halves hμ hμ2 hz]

end Papers.arxiv_2406_19359
end
