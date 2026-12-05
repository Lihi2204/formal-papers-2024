module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Baiocchi, Asmad Razzaque,
   "Asymptotic analysis of sum-rate under SIC", arXiv:2405.12937 (v2),
   https://arxiv.org/abs/2405.12937. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_12937.ThresholdAnalysis

import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Asymptotic Mean Decoded Count, SIC Sum-Rate Limit, and Tangency Discrepancy

This module formalizes the exponential lower-tail concentration for the Rényi variables $V_j$,
unconditional lower and upper large-system probability bounds on the SIC decoded packet count,
the repaired asymptotic mean decoded count and sum-rate limit away from critical local-minimum
tangencies, capture-only mean decoded packet asymptotics, and an explicit central-limit-theorem
counterexample on the critical tangency locus from Andrea Baiocchi and Asmad Razzaque,
*"Asymptotic analysis of sum-rate under SIC"* (`arXiv:2405.12937v2`), under standard Lean axioms.

## Main declarations

- Exponential lower-tail concentration for $V_j$:
  `sub_sq_le_log_one_add`, `measureReal_sicVarV_lt_le_exp`.
- Unconditional lower and upper decoded-fraction tail bounds:
  `tendsto_prob_sicDecodedCount_lt_of_lt_sicStrictThreshold`,
  `tendsto_prob_sicDecodedCount_gt_of_sicThreshold_lt`.
- Repaired SIC decoded-count concentration, mean asymptotics, Rayleigh channel bridge, and
  sum-rate asymptotics away from critical tangency:
  `tendsto_prob_abs_sicDecodedCount_div_sub_gt`, `tendsto_meanDecodedSIC_div_nat`,
  `tendsto_meanDecodedSIC_div_mul`, `tendsto_meanDecodedSIC_iid_complexGaussian_div_mul`,
  `tendsto_sumRateSIC`, `tendsto_sumRateSIC_outageConst`, `tendsto_sumRateSIC_of_threshold_le`.
- Capture-only mean decoded packet asymptotics:
  `tendsto_meanDecodedCapture_div`, `tendsto_meanDecodedCapture_outageConst_div`.
- Critical-tangency discrepancy witness:
  `erratum_theorem3_tangent_local_min`.

## Source correspondence

- `paper_v2.tex` (`arXiv:2405.12937v2`):
  - Section IV (Theorem 3, Eq. (23)) and Appendix F (Proof of Theorem 3): asymptotic mean decoded
    packet count $m_n(\gamma_n) \sim \zeta n$ and threshold $\zeta$.
  - Section IV (Eqs. (24)–(26)): asymptotic SIC sum-rate limit
    $U_n(\gamma_n) \to \zeta / (\alpha \log 2) = U_\infty$.
  - Section IV (Theorem 4, Eqs. (27)–(28) and following remark): asymptotic capture-only mean
    decoded packet count $m_n(1 / (\alpha n)) \sim n (1 - \varepsilon) e^{-1/\alpha}$.

## Formalization notes

In Theorem 3 (Section IV), the weak-inequality threshold $\zeta$ in Eq. (23) jumps strictly above
the interior local minimum $x_1(\alpha / (1 - \xi))$ when $0 < \alpha / (1 - \xi) < e^{-1}$ and
$f_{\alpha,\xi}(x_1(\alpha / (1 - \xi))) = c$ (`IsTangentLocalMin α ξ c`), whereas Gaussian
fluctuations of $V_{\lfloor x_1 n \rfloor}$ halt SIC decoding near $x_1 n$ with asymptotic
probability $1 / 2$, so $m_n(\gamma_n) / (\zeta n)$ and $U_n(\gamma_n)$ fail to converge to $1$
and $\zeta / (\alpha \log 2)$ (`erratum_theorem3_tangent_local_min`). Both limits hold whenever
`¬ IsTangentLocalMin α ξ c` (`tendsto_meanDecodedSIC_div_mul`, `tendsto_sumRateSIC`), and in
particular unconditionally in $\alpha > 0$ whenever $3 - e / (1 - \xi) \le c$
(`tendsto_sumRateSIC_of_threshold_le`).
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2405_12937

/-! ### 1. Exponential Lower-Tail Concentration for $V_j$ -/

section ExponentialTail

/-- Quadratic lower bound $u - u^2 \le \log(1 + u)$ valid for all $u \ge -1 / 2$. -/
theorem sub_sq_le_log_one_add {u : ℝ} (hu : -(1 / 2) ≤ u) : u - u ^ 2 ≤ Real.log (1 + u) := by
  let g : ℝ → ℝ := fun t ↦ Real.log (1 + t) - t + t ^ 2
  let g' : ℝ → ℝ := fun t ↦ t * (1 + 2 * t) / (1 + t)
  have hg_deriv : ∀ t : ℝ, -(1 / 2) ≤ t → HasDerivAt g (g' t) t := fun t ht ↦ by
    have h1t : 1 + t ≠ 0 := by linarith
    have h1x : HasDerivAt (fun x ↦ 1 + x) 1 t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id t)
    exact (((h1x.log h1t).fun_sub (hasDerivAt_id t)).fun_add (hasDerivAt_pow 2 t)).congr_deriv
      (by dsimp [g']; field_simp [h1t]; ring)
  suffices h0 : 0 ≤ g u by dsimp [g] at h0; linarith
  have hg0 : g 0 = 0 := by simp [g]
  rcases lt_trichotomy u 0 with hlt | rfl | hgt
  · obtain ⟨z, hz, hslope⟩ := exists_hasDerivAt_eq_slope g g' hlt
      (fun t ht ↦ (hg_deriv t (hu.trans ht.1)).continuousAt.continuousWithinAt)
      (fun t ht ↦ hg_deriv t (hu.trans ht.1.le))
    rw [hg0, zero_sub, zero_sub, neg_div_neg_eq] at hslope
    have hg'z : g' z ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hz.2.le (by linarith [hu, hz.1])) (by linarith [hu, hz.1])
    rw [show g u = g' z * u by rw [hslope, div_mul_cancel₀ _ hlt.ne]]
    exact mul_nonneg_of_nonpos_of_nonpos hg'z hlt.le
  · simp [g]
  · obtain ⟨z, hz, hslope⟩ := exists_hasDerivAt_eq_slope g g' hgt
      (fun t ht ↦ (hg_deriv t (by linarith [ht.1])).continuousAt.continuousWithinAt)
      (fun t ht ↦ hg_deriv t (by linarith [ht.1]))
    rw [hg0, sub_zero, sub_zero] at hslope
    have hg'z : 0 ≤ g' z :=
      div_nonneg (mul_nonneg hz.1.le (by linarith [hz.1])) (by linarith [hz.1])
    rw [show g u = g' z * u by rw [hslope, div_mul_cancel₀ _ hgt.ne']]
    exact mul_nonneg hg'z hgt.le

private lemma neg_gamma_le_bCoeff {n : ℕ} {α ξ : ℝ} (hα : 0 < α) (hξ : ξ ∈ Set.Icc 0 1)
    (j k : Fin n) : -(1 / (α * n)) ≤ bCoeff (1 / (α * n)) ξ j k := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  have hγ_pos : 0 < 1 / (α * n) := by positivity
  by_cases hkj : (k : ℕ) < (j : ℕ)
  · rw [bCoeff_apply_lt hkj]; nlinarith [hξ.2]
  · rw [bCoeff_apply_le (not_lt.mp hkj)]
    have hnum : 0 ≤ 1 + ((j : ℝ) + 1) * (1 / (α * n)) - (j : ℝ) * (1 / (α * n)) * ξ := by
      rw [show 1 + ((j : ℝ) + 1) * (1 / (α * n)) - (j : ℝ) * (1 / (α * n)) * ξ =
          1 + ((1 - ξ) * (j : ℝ) + 1) * (1 / (α * n)) by ring]
      exact add_nonneg zero_le_one (mul_nonneg (add_nonneg
        (mul_nonneg (sub_nonneg.mpr hξ.2) (Nat.cast_nonneg _)) zero_le_one) hγ_pos.le)
    linarith [div_nonneg hnum (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]

/-- Exponential lower-tail concentration bound for $V_j$ at SNIR $\gamma_n = 1 / (\alpha n)$
for $0 < s \le \alpha n / 2$:
$\mathbb{P}(V_j < c) \le \exp(-s(\mu_j(n) - c) + s^2 \sigma_j^2(n))$. -/
theorem measureReal_sicVarV_lt_le_exp {n : ℕ} {α ξ c s : ℝ} (hα : 0 < α)
    (hξ : ξ ∈ Set.Icc 0 1) (hs0 : 0 < s) (hsn : s ≤ α * n / 2) (j : Fin n) :
    (Measure.pi fun _ : Fin n ↦ expMeasure 1).real
        {x | sicVarV n (1 / (α * n)) ξ j x < c} ≤
      Real.exp (-s * (muV n α ξ j - c) + s ^ 2 * varV n α ξ j) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  set P_n : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ expMeasure 1
  have _ : IsProbabilityMeasure P_n := by dsimp [P_n]; infer_instance
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  have hαn_pos : 0 < α * n := mul_pos hα hn_pos
  set γ : ℝ := 1 / (α * n)
  have hbs_ge : ∀ k : Fin n, -(1 / 2) ≤ bCoeff γ ξ j k * s := fun k ↦ by
    have hb := mul_le_mul_of_nonneg_right (neg_gamma_le_bCoeff hα hξ j k) hs0.le
    have hsn' : -(1 / 2) ≤ -(1 / (α * n)) * s := by
      rw [show -(1 / (α * n)) * s = -(s / (α * n)) by ring, neg_le_neg_iff, div_le_iff₀ hαn_pos]
      linarith
    exact hsn'.trans hb
  have hbs_pos : ∀ k : Fin n, 0 < 1 + bCoeff γ ξ j k * s := fun k ↦ by linarith [hbs_ge k]
  have hsub : {x : Fin n → ℝ | sicVarV n γ ξ j x < c} ⊆
      {x : Fin n → ℝ | Real.exp (-(s * c)) ≤ Real.exp (-(s * sicVarV n γ ξ j x))} :=
    fun x hx ↦ Real.exp_le_exp.mpr (by dsimp only [Set.mem_ofPred_eq] at hx ⊢; nlinarith)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all P_n fun x ↦ (Real.exp_pos (-(s * sicVarV n γ ξ j x))).le)
    (integrable_exp_neg_mul_sicVarV n γ ξ j hbs_pos) (Real.exp (-(s * c)))
  rw [integral_exp_neg_mul_sicVarV n γ ξ j hbs_pos] at hmarkov
  have hprod_eq : 1 / ∏ k : Fin n, (1 + bCoeff γ ξ j k * s) =
      Real.exp (-∑ k : Fin n, Real.log (1 + bCoeff γ ξ j k * s)) := by
    rw [one_div, ← Finset.prod_inv_distrib, Finset.prod_congr rfl fun k _ ↦ by
      rw [← Real.exp_log (hbs_pos k), ← Real.exp_neg], ← Real.exp_sum, Finset.sum_neg_distrib]
  have hsum_log : s * muV n α ξ j - s ^ 2 * varV n α ξ j ≤
      ∑ k : Fin n, Real.log (1 + bCoeff γ ξ j k * s) := by
    have hpt := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ sub_sq_le_log_one_add (hbs_ge k)
    have hid : ∑ k : Fin n, (bCoeff γ ξ j k * s - (bCoeff γ ξ j k * s) ^ 2) =
        s * muV n α ξ j - s ^ 2 * varV n α ξ j := by
      rw [muV_def, integral_sicVarV, varV_def, variance_sicVarV, Finset.sum_sub_distrib,
        Finset.mul_sum, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  have h2 : Real.exp (-(s * c)) * P_n.real {x | sicVarV n γ ξ j x < c} ≤
      Real.exp (-∑ k : Fin n, Real.log (1 + bCoeff γ ξ j k * s)) := by
    rw [← hprod_eq]
    exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_pos _).le).trans hmarkov
  calc P_n.real {x | sicVarV n γ ξ j x < c}
      = Real.exp (s * c) * (Real.exp (-(s * c)) * P_n.real {x | sicVarV n γ ξ j x < c}) := by
        rw [← mul_assoc, ← Real.exp_add]; simp
    _ ≤ Real.exp (s * c) * Real.exp (-∑ k : Fin n, Real.log (1 + bCoeff γ ξ j k * s)) :=
        mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    _ ≤ Real.exp (-s * (muV n α ξ j - c) + s ^ 2 * varV n α ξ j) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)

end ExponentialTail

/-! ### 2. Unconditional Lower and Upper Tail Probability Bounds on `sicDecodedCount` -/

section UnconditionalTailBounds

private lemma muV_sub_fFun_ge_neg {n : ℕ} {α ξ : ℝ} (hα : 0 < α) (hξ : ξ ∈ Set.Icc 0 1)
    (j : Fin n) : -(1 / (α * n)) ≤ muV n α ξ j - fFun α ξ (((j : ℝ) + 1) / n) := by
  set m : ℝ := (j : ℝ) + 1
  have hm_pos : 0 < m := by simp only [m]; positivity
  have hn_ge_m : m ≤ n := show (j : ℝ) + 1 ≤ n by exact_mod_cast j.isLt
  have hn_pos : (0 : ℝ) < n := hm_pos.trans_le hn_ge_m
  have hαn_pos : 0 < α * n := mul_pos hα hn_pos
  set L : ℝ := Real.log (n / m)
  set r : ℝ := (harmonic n : ℝ) - harmonic (j : ℕ) - L
  have hr_nn : 0 ≤ r := by
    simp only [r, L, m]; linarith [(harmonic_sub_bounds j).1, inv_nonneg.mpr hn_pos.le]
  have hL_nn : 0 ≤ L := Real.log_nonneg ((one_le_div hm_pos).mpr hn_ge_m)
  have hdiff : muV n α ξ j - fFun α ξ (m / n) =
      (1 + ((1 - ξ) * m + ξ) / (α * n)) * r + (ξ / (α * n)) * L - (1 - ξ) / (α * n) := by
    rw [muV_eq, fFun_def, show Real.log (m / n) = -L by dsimp [L]; rw [← Real.log_inv, inv_div],
      show (harmonic n : ℝ) - harmonic (j : ℕ) = L + r by simp only [r]; ring,
      show ((j : ℝ) + 1) = m from rfl, show (j : ℝ) = m - 1 by simp only [m]; ring]
    field_simp [hα.ne', hn_pos.ne']; ring
  have h1_nn : 0 ≤ (1 + ((1 - ξ) * m + ξ) / (α * n)) * r :=
    mul_nonneg (add_nonneg zero_le_one (div_nonneg (add_nonneg
      (mul_nonneg (sub_nonneg.mpr hξ.2) hm_pos.le) hξ.1) hαn_pos.le)) hr_nn
  have h2_nn : 0 ≤ (ξ / (α * n)) * L := mul_nonneg (div_nonneg hξ.1 hαn_pos.le) hL_nn
  have h3_le : (1 - ξ) / (α * n) ≤ 1 / (α * n) := by gcongr; linarith [hξ.1]
  linarith

private lemma sum_Ico_inv_sq_le_two_div (m n : ℕ) :
    ∑ k ∈ Finset.Ico m n, ((k : ℝ) + 1)⁻¹ ^ 2 ≤ 2 / ((m : ℝ) + 1) := by
  by_cases hmn : m ≤ n
  · suffices h : ∑ k ∈ Finset.Ico m n, ((k : ℝ) + 1)⁻¹ ^ 2 ≤
        2 / ((m : ℝ) + 1) - 2 / ((n : ℝ) + 1) by
      linarith [show (0 : ℝ) ≤ 2 / ((n : ℝ) + 1) by positivity]
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ k hmk ih =>
      rw [Finset.sum_Ico_succ_top hmk, Nat.cast_add, Nat.cast_one]
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hk2 : (0 : ℝ) < (k : ℝ) + 1 + 1 := by positivity
      have hstep : ((k : ℝ) + 1)⁻¹ ^ 2 ≤ 2 / ((k : ℝ) + 1) - 2 / ((k : ℝ) + 1 + 1) := by
        rw [inv_pow, ← one_div,
          show 2 / ((k : ℝ) + 1) - 2 / ((k : ℝ) + 1 + 1) =
            2 / (((k : ℝ) + 1) * ((k : ℝ) + 1 + 1)) by field_simp [hk1.ne', hk2.ne']; ring,
          div_le_div_iff₀ (sq_pos_of_pos hk1) (mul_pos hk1 hk2)]
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      linarith
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]; positivity

private lemma varV_le_const_div {n : ℕ} {α ξ : ℝ} (hα : 0 < α) (hξ : ξ ∈ Set.Icc 0 1)
    (j : Fin n) :
    varV n α ξ j ≤ (2 * (1 + 1 / α) ^ 2 + 1 / α ^ 2) / ((j : ℝ) + 1) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  have hαn_pos : 0 < α * n := mul_pos hα hn_pos
  have hj1_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hj1_le_n : (j : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  set a : ℝ := 1 + ((j : ℝ) + 1) * (1 / (α * n)) - (j : ℝ) * (1 / (α * n)) * ξ
  have ha_ge0 : 0 ≤ a := by
    rw [show a = 1 + ((1 - ξ) * (j : ℝ) + 1) / (α * n) by simp only [a]; ring]
    exact add_nonneg zero_le_one (div_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hξ.2)
      (Nat.cast_nonneg _)) zero_le_one) hαn_pos.le)
  have ha_le : a ≤ 1 + 1 / α := by
    have hnn : 0 ≤ (j : ℝ) * (1 / (α * n)) * ξ :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity)) hξ.1
    have hj_div : ((j : ℝ) + 1) * (1 / (α * n)) ≤ 1 / α := by
      rw [mul_one_div, div_le_div_iff₀ hαn_pos hα]; nlinarith
    simp only [a]; linarith
  have hmid_nn : 0 ≤ 2 * a * (1 / (α * n)) * ((harmonic n : ℝ) - harmonic j) := by
    have hlog : 0 ≤ Real.log (n / ((j : ℝ) + 1)) :=
      Real.log_nonneg ((one_le_div hj1_pos).mpr hj1_le_n)
    have hH : 0 ≤ (harmonic n : ℝ) - harmonic j := by
      linarith [(harmonic_sub_bounds j).1, inv_nonneg.mpr hn_pos.le]
    positivity
  have hlast_le : (1 / (α * n)) ^ 2 * ((n : ℝ) - j + (j : ℝ) * ξ ^ 2) ≤
      (1 / α ^ 2) / ((j : ℝ) + 1) := by
    have hξ2 : ξ ^ 2 ≤ 1 := by nlinarith [hξ.1, hξ.2]
    have hnj : (n : ℝ) - j + (j : ℝ) * ξ ^ 2 ≤ n := by
      nlinarith [hξ2, Nat.cast_nonneg (α := ℝ) j]
    calc (1 / (α * n)) ^ 2 * ((n : ℝ) - j + (j : ℝ) * ξ ^ 2)
        ≤ (1 / (α * n)) ^ 2 * n := mul_le_mul_of_nonneg_left hnj (sq_nonneg _)
      _ = (1 / α ^ 2) / n := by field_simp [hα.ne', hn_pos.ne']
      _ ≤ (1 / α ^ 2) / ((j : ℝ) + 1) :=
          div_le_div_of_nonneg_left (by positivity) hj1_pos hj1_le_n
  have hterm1 : a ^ 2 * (∑ k ∈ Finset.Ico (j : ℕ) n, ((k : ℝ) + 1)⁻¹ ^ 2) ≤
      2 * (1 + 1 / α) ^ 2 / ((j : ℝ) + 1) := by
    calc a ^ 2 * (∑ k ∈ Finset.Ico (j : ℕ) n, ((k : ℝ) + 1)⁻¹ ^ 2)
        ≤ (1 + 1 / α) ^ 2 * (2 / ((j : ℝ) + 1)) :=
          mul_le_mul (sq_le_sq' (by linarith) ha_le) (sum_Ico_inv_sq_le_two_div j n)
            (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
      _ = 2 * (1 + 1 / α) ^ 2 / ((j : ℝ) + 1) := by ring
  rw [varV_eq]
  change a ^ 2 * (∑ k ∈ Finset.Ico (j : ℕ) n, ((k : ℝ) + 1)⁻¹ ^ 2) -
      2 * a * (1 / (α * n)) * ((harmonic n : ℝ) - harmonic j) +
      (1 / (α * n)) ^ 2 * ((n : ℝ) - j + (j : ℝ) * ξ ^ 2) ≤ _
  rw [add_div]; linarith

private lemma exists_uniform_gap_on_Ioc {α ξ c x' : ℝ} (hα : 0 < α)
    (hx'_pos : 0 < x') (hx'_lt : x' < sicStrictThreshold α ξ c) :
    ∃ δ > 0, ∀ z ∈ Set.Ioc 0 x', c + 2 * δ ≤ fFun α ξ z := by
  have hev : ∀ᶠ z in 𝓝[>] (0 : ℝ), c + 1 < fFun α ξ z :=
    (tendsto_fFun_nhdsGT_zero hα).eventually (eventually_gt_atTop (c + 1))
  rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hev
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := hev
  let r : ℝ := min (r₀ / 2) x'
  have hr_pos : 0 < r := lt_min (half_pos hr₀_pos) hx'_pos
  have hr_small : ∀ z ∈ Set.Ioc 0 r, c + 1 ≤ fFun α ξ z := fun z hz ↦ (hr₀ ⟨by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hz.1]
    exact hz.2.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr₀_pos)), hz.1⟩).le
  obtain ⟨z₀, hz₀_mem, hz₀_min⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (min_le_right _ _))
    ((continuousOn_fFun α ξ).mono fun z hz ↦ hr_pos.trans_le hz.1)
  have hfz₀ : c < fFun α ξ z₀ :=
    lt_fFun_of_lt_sicStrictThreshold hα ⟨hr_pos.trans_le hz₀_mem.1, hz₀_mem.2.trans_lt hx'_lt⟩
  refine ⟨min (1 / 2) ((fFun α ξ z₀ - c) / 2), lt_min (by norm_num) (by linarith), fun z hz ↦ ?_⟩
  rcases le_or_gt z r with hzr | hrz
  · linarith [hr_small z ⟨hz.1, hzr⟩, min_le_left (1 / 2) ((fFun α ξ z₀ - c) / 2)]
  · have hge : fFun α ξ z₀ ≤ fFun α ξ z := hz₀_min ⟨hrz.le, hz.2⟩
    linarith [min_le_right (1 / 2) ((fFun α ξ z₀ - c) / 2)]

private lemma measureReal_sicDecodedCount_eq_sicVarVDecodedCount {n : ℕ} {c γ ξ : ℝ}
    (hc : 0 < c) (hγ : 0 < γ) (hξ : 0 ≤ ξ) (S : Set ℕ) :
    (Measure.pi fun _ : Fin n ↦ expMeasure 1).real {y | sicDecodedCount n c γ ξ y ∈ S} =
      (Measure.pi fun _ : Fin n ↦ expMeasure 1).real {x | sicVarVDecodedCount n c γ ξ x ∈ S} := by
  have hmS : MeasurableSet S := MeasurableSpace.measurableSet_top
  change (Measure.pi fun _ : Fin n ↦ expMeasure 1).real (sicDecodedCount n c γ ξ ⁻¹' S) =
    (Measure.pi fun _ : Fin n ↦ expMeasure 1).real (sicVarVDecodedCount n c γ ξ ⁻¹' S)
  rw [← map_measureReal_apply (measurable_sicDecodedCount n c γ ξ) hmS,
    map_sicDecodedCount_eq_sicVarVDecodedCount hc hγ hξ,
    map_measureReal_apply (measurable_sicVarVDecodedCount n c γ ξ) hmS]

private lemma tendsto_log_sq_div_sqrt_atTop :
    Tendsto (fun n : ℕ ↦ (Real.log n) ^ 2 / Real.sqrt n) atTop (𝓝 0) := by
  have h1 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero
  have h2 : Tendsto (fun n : ℕ ↦ (Real.log n / (n : ℝ) ^ (1 / 4 : ℝ)) ^ 2) atTop (𝓝 0) := by
    simpa using ((h1.comp tendsto_natCast_atTop_atTop).pow 2).congr fun _ ↦ rfl
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  change (Real.log n / (n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = (Real.log n) ^ 2 / Real.sqrt n
  rw [div_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hn_pos.le]
  norm_num [Real.sqrt_eq_rpow]

/-- Unconditional lower-tail bound: for every $x$ strictly below `sicStrictThreshold α ξ c`, the
probability that fewer than $x n$ packets are decoded by SIC tends to $0$ as $n \to \infty$. -/
theorem tendsto_prob_sicDecodedCount_lt_of_lt_sicStrictThreshold {α ξ c x : ℝ} (hα : 0 < α)
    (hξ : ξ ∈ Set.Ico 0 1) (hc : 0 < c) (hx : x < sicStrictThreshold α ξ c) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ expMeasure 1).real
      {y | (sicDecodedCount n c (1 / (α * n)) ξ y : ℝ) < x * n}) atTop (𝓝 0) := by
  rcases le_or_gt x 0 with hx0 | hx0
  · refine tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ ?_)
    have hempty : {y : Fin n → ℝ | (sicDecodedCount n c (1 / (α * n)) ξ y : ℝ) < x * n} = ∅ := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact (mul_nonpos_of_nonpos_of_nonneg hx0 (Nat.cast_nonneg n)).trans (Nat.cast_nonneg _)
    simp only [hempty, measureReal_empty]
  · have hs₁ := sicStrictThreshold_mem_Ioo hα hξ hc
    let x' : ℝ := (x + sicStrictThreshold α ξ c) / 2
    have hx_lt_x' : x < x' := by dsimp [x']; linarith
    have hx'_lt_s₁ : x' < sicStrictThreshold α ξ c := by dsimp [x']; linarith
    have hx'_lt_one : x' < 1 := hx'_lt_s₁.trans hs₁.2
    obtain ⟨δ, hδ_pos, hgap⟩ := exists_uniform_gap_on_Ioc hα (hx0.trans hx_lt_x') hx'_lt_s₁
    let C_v : ℝ := 2 * (1 + 1 / α) ^ 2 + 1 / α ^ 2
    let C₁ : ℝ := Real.exp (4 * (2 / α + c) + 16 * C_v)
    let M : ℝ := max C₁ (Real.exp 1)
    have hlog_n : Tendsto (fun n : ℕ ↦ Real.log n / n) atTop (𝓝 0) :=
      (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop).congr
        fun _ ↦ rfl
    have hlog_div : Tendsto (fun n : ℕ ↦ (2 / δ) * (Real.log n / n)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := 2 / δ)).mul hlog_n
    have hlog_sq : Tendsto (fun n : ℕ ↦ (4 * C_v / δ ^ 2) * ((Real.log n) ^ 2 / Real.sqrt n))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := 4 * C_v / δ ^ 2)).mul
        tendsto_log_sq_div_sqrt_atTop
    have hev_s1 : ∀ᶠ n : ℕ in atTop, 4 ≤ α * n / 2 :=
      ((tendsto_natCast_atTop_atTop.const_mul_atTop hα).atTop_div_const
        two_pos).eventually_ge_atTop 4
    have hev_s2 := (tendsto_order.mp hlog_div).2 (α / 2) (half_pos hα)
    have hev_sq := (tendsto_order.mp hlog_sq).2 1 one_pos
    have hev_inv := (tendsto_order.mp ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.const_mul_atTop hα))).2 δ hδ_pos
    have hev_ceil : ∀ᶠ n : ℕ in atTop, 1 < (x' - x) * (n : ℝ) :=
      (tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr hx_lt_x')).eventually_gt_atTop 1
    have hupper : Tendsto (fun n : ℕ ↦ M / (n : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := M)).div_atTop tendsto_natCast_atTop_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_
    filter_upwards [eventually_ge_atTop 2, hev_s1, hev_s2, hev_sq, hev_inv, hev_ceil] with
      n hn2 hs1 hs2 hsq hinv hceil
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hγ_pos : 0 < 1 / (α * n) := by positivity
    have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
    set P_n : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ expMeasure 1
    have _ : IsProbabilityMeasure P_n := by dsimp [P_n]; infer_instance
    have hmap := measureReal_sicDecodedCount_eq_sicVarVDecodedCount (n := n) hc hγ_pos hξ.1
      {k : ℕ | (k : ℝ) < x * n}
    dsimp only [Set.mem_ofPred_eq] at hmap; rw [hmap]
    let m_n : ℕ := Nat.ceil (x * n)
    have hm_le_x' : (m_n : ℝ) ≤ x' * n := by
      linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ x * n)]
    have hm_le_n : m_n ≤ n :=
      Nat.cast_le (α := ℝ).mp (hm_le_x'.trans (by nlinarith [hx'_lt_one] : x' * n ≤ (n : ℝ)))
    let F : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < m_n)
    have hcov : {y : Fin n → ℝ | (sicVarVDecodedCount n c (1 / (α * n)) ξ y : ℝ) < x * n} ⊆
        ⋃ j ∈ F, {y : Fin n → ℝ | sicVarV n (1 / (α * n)) ξ j y < c} := fun y hy ↦ by
      have hnot_le : ¬ (m_n ≤ sicVarVDecodedCount n c (1 / (α * n)) ξ y) := fun hle ↦ by
        have h2 : (m_n : ℝ) ≤ (sicVarVDecodedCount n c (1 / (α * n)) ξ y : ℝ) :=
          by exact_mod_cast hle
        dsimp only [Set.mem_ofPred_eq] at hy; linarith [Nat.le_ceil (x * n)]
      rw [le_sicVarVDecodedCount_iff_of_le _ _ _ _ y hm_le_n, sicVarVDecodedUpTo_iff] at hnot_le
      push Not at hnot_le
      obtain ⟨j, hjm, hjc⟩ := hnot_le
      exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjm⟩) hjc
    have hterm_le :
        ∀ j ∈ F, P_n.real {y | sicVarV n (1 / (α * n)) ξ j y < c} ≤ M / (n : ℝ) ^ 2 := by
      intro j hj
      have hjm : (j : ℕ) < m_n := (Finset.mem_filter.mp hj).2
      have hξ_Icc : ξ ∈ Set.Icc 0 1 := ⟨hξ.1, hξ.2.le⟩
      have hvar_j : varV n α ξ j ≤ C_v / ((j : ℝ) + 1) := varV_le_const_div hα hξ_Icc j
      have hmu_lb := muV_sub_fFun_ge_neg hα hξ_Icc j
      have hexp_n2 : Real.exp (-2 * Real.log n) = 1 / (n : ℝ) ^ 2 := by
        rw [show -2 * Real.log n = Real.log (((n : ℝ) ^ 2)⁻¹) by
          rw [Real.log_inv, Real.log_pow]; push_cast; ring,
          Real.exp_log (inv_pos.mpr (sq_pos_of_pos hn_pos)), one_div]
      set z_j : ℝ := ((j : ℝ) + 1) / n
      rcases le_or_gt ((j : ℝ) + 1) (Real.sqrt n) with hj_small | hj_large
      · have hz_pos : 0 < z_j := by dsimp [z_j]; positivity
        have hz_le : z_j ≤ 1 / Real.sqrt n := by
          calc z_j ≤ Real.sqrt n / n := div_le_div_of_nonneg_right hj_small hn_pos.le
            _ = 1 / Real.sqrt n := by
                have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
                field_simp [hn_pos.ne', hsn.ne']; rw [Real.sq_sqrt hn_pos.le]
        have hlog_z : Real.log z_j ≤ -(1 / 2) * Real.log n := by
          have h1 := Real.log_le_log hz_pos hz_le
          rw [one_div, Real.log_inv, Real.log_sqrt hn_pos.le] at h1; linarith
        have hlogn_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
        have hcoeff_ge1 : 1 ≤ 1 + (1 - ξ) * z_j / α := le_add_of_nonneg_right
          (div_nonneg (mul_nonneg (sub_nonneg.mpr hξ.2.le) hz_pos.le) hα.le)
        have hf_ge : (1 / 2) * Real.log n - 1 / α ≤ fFun α ξ z_j := by
          rw [fFun_def]
          have hsub_le : (1 - (1 - ξ) * z_j) / α ≤ 1 / α := by
            gcongr; linarith [mul_nonneg (sub_nonneg.mpr hξ.2.le) hz_pos.le]
          nlinarith [hlog_z, hlogn_nn, hcoeff_ge1, hsub_le]
        have h2 : 1 / (α * n) ≤ 1 / α := by
          gcongr; exact le_mul_of_one_le_right hα.le (by exact_mod_cast (by omega : 1 ≤ n))
        have hmu_ge : (1 / 2) * Real.log n - 2 / α ≤ muV n α ξ j := by
          linarith [show 1 / α + 1 / α = 2 / α by ring]
        have hvar_le : varV n α ξ j ≤ C_v :=
          hvar_j.trans (div_le_self (by dsimp [C_v]; positivity)
            (by linarith [Nat.cast_nonneg (α := ℝ) j]))
        refine (measureReal_sicVarV_lt_le_exp (c := c) hα hξ_Icc (by norm_num : (0 : ℝ) < 4)
          hs1 j).trans ?_
        calc Real.exp (-4 * (muV n α ξ j - c) + 4 ^ 2 * varV n α ξ j)
            ≤ Real.exp ((4 * (2 / α + c) + 16 * C_v) + (-2 * Real.log n)) :=
              Real.exp_le_exp.mpr (by linarith)
          _ = C₁ / (n : ℝ) ^ 2 := by rw [Real.exp_add, hexp_n2]; dsimp [C₁]; ring
          _ ≤ M / (n : ℝ) ^ 2 := div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
      · have hz_mem : z_j ∈ Set.Ioc 0 x' := ⟨by dsimp [z_j]; positivity, (div_le_iff₀ hn_pos).mpr
          ((show (j : ℝ) + 1 ≤ m_n by exact_mod_cast Nat.succ_le_of_lt hjm).trans hm_le_x')⟩
        have hmu_gap : δ ≤ muV n α ξ j - c := by linarith [hgap z_j hz_mem]
        have hvar_sqrt : varV n α ξ j ≤ C_v / Real.sqrt n :=
          hvar_j.trans (div_le_div_of_nonneg_left (by dsimp [C_v]; positivity)
            (Real.sqrt_pos.mpr hn_pos) hj_large.le)
        let s : ℝ := 2 * Real.log n / δ
        have hs_pos : 0 < s :=
          div_pos (mul_pos two_pos (Real.log_pos (by exact_mod_cast hn2))) hδ_pos
        have hs_ub : s ≤ α * n / 2 := by
          have hmul := (mul_lt_mul_of_pos_right hs2 hn_pos).le
          rwa [show (2 / δ) * (Real.log n / n) * n = s by
            dsimp [s]; field_simp [hn_pos.ne', hδ_pos.ne'],
            show α / 2 * n = α * n / 2 by ring] at hmul
        have hs2_var : s ^ 2 * varV n α ξ j ≤ 1 :=
          (mul_le_mul_of_nonneg_left hvar_sqrt (sq_nonneg s)).trans
            ((by dsimp [s]; field_simp [hδ_pos.ne']; ring :
              s ^ 2 * (C_v / Real.sqrt n) =
                (4 * C_v / δ ^ 2) * ((Real.log n) ^ 2 / Real.sqrt n)).trans_le hsq.le)
        have hs_mu : -s * (muV n α ξ j - c) ≤ -2 * Real.log n := by
          have := mul_le_mul_of_nonneg_left hmu_gap hs_pos.le
          have hsδ : s * δ = 2 * Real.log n := by dsimp [s]; field_simp [hδ_pos.ne']
          linarith
        refine (measureReal_sicVarV_lt_le_exp (c := c) hα hξ_Icc hs_pos hs_ub j).trans ?_
        calc Real.exp (-s * (muV n α ξ j - c) + s ^ 2 * varV n α ξ j)
            ≤ Real.exp (1 + (-2 * Real.log n)) := Real.exp_le_exp.mpr (by linarith)
          _ = Real.exp 1 / (n : ℝ) ^ 2 := by rw [Real.exp_add, hexp_n2]; ring
          _ ≤ M / (n : ℝ) ^ 2 := div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
    have hcard_le : (F.card : ℝ) ≤ n := by
      exact_mod_cast (Finset.card_filter_le Finset.univ _).trans_eq (by simp)
    have hM_nn : 0 ≤ M := (Real.exp_pos 1).le.trans (le_max_right _ _)
    calc P_n.real {y | (sicVarVDecodedCount n c (1 / (α * n)) ξ y : ℝ) < x * n}
        ≤ P_n.real (⋃ j ∈ F, {y | sicVarV n (1 / (α * n)) ξ j y < c}) :=
          measureReal_mono hcov (measure_ne_top P_n _)
      _ ≤ ∑ j ∈ F, P_n.real {y | sicVarV n (1 / (α * n)) ξ j y < c} :=
          measureReal_biUnion_finset_le F _
      _ ≤ ∑ _j ∈ F, (M / (n : ℝ) ^ 2) := Finset.sum_le_sum hterm_le
      _ = (F.card : ℝ) * (M / (n : ℝ) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) * (M / (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hcard_le (div_nonneg hM_nn (sq_nonneg _))
      _ = M / (n : ℝ) := by field_simp [hn_pos.ne']

private lemma tendsto_natFloor_div {z : ℝ} (hz : 0 ≤ z) :
    Tendsto (fun n : ℕ ↦ (Nat.floor (z * n) : ℝ) / n) atTop (𝓝 z) := by
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).congr fun _ ↦ rfl
  have hlow : Tendsto (fun n : ℕ ↦ z - (n : ℝ)⁻¹) atTop (𝓝 z) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := z)).sub hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    rw [show z - (n : ℝ)⁻¹ = (z * n - 1) / n by field_simp [hn_pos.ne']]
    exact div_le_div_of_nonneg_right (by linarith [Nat.lt_floor_add_one (z * n)]) hn_pos.le
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    exact (div_le_iff₀ hn_pos).mpr (Nat.floor_le (mul_nonneg hz hn_pos.le))

/-- Unconditional upper-tail bound: for every $x$ strictly above `sicThreshold α ξ c`, the
probability that strictly more than $x n$ packets are decoded by SIC tends to $0$ as
$n \to \infty$. -/
theorem tendsto_prob_sicDecodedCount_gt_of_sicThreshold_lt {α ξ c x : ℝ} (hα : 0 < α)
    (hξ : ξ ∈ Set.Ico 0 1) (hc : 0 < c) (hx : sicThreshold α ξ c < x) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ expMeasure 1).real
      {y | x * n < (sicDecodedCount n c (1 / (α * n)) ξ y : ℝ)}) atTop (𝓝 0) := by
  rcases le_or_gt 1 x with hx1 | hx1
  · refine tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ ?_)
    have hempty : {y : Fin n → ℝ | x * n < (sicDecodedCount n c (1 / (α * n)) ξ y : ℝ)} = ∅ := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact (by exact_mod_cast sicDecodedCount_le n c (1 / (α * n)) ξ y :
        (sicDecodedCount n c (1 / (α * n)) ξ y : ℝ) ≤ n).trans
        (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
    simp only [hempty, measureReal_empty]
  · obtain ⟨z, hz_mem, hfz⟩ :=
      exists_mem_Ioo_fFun_lt_of_sicThreshold_lt hα hξ hc ⟨hx, hx1.le⟩
    have hz_pos : 0 < z := (sicThreshold_mem_Ioo hα hξ hc).1.trans hz_mem.1
    have hz_lt1 : z < 1 := hz_mem.2.trans hx1
    let h : ℕ → ℕ := fun n ↦ Nat.floor (z * n)
    have hh : ∀ᶠ n : ℕ in atTop, h n < n := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      exact Nat.cast_lt (α := ℝ).mp
        ((Nat.floor_le (by positivity : 0 ≤ z * n)).trans_lt (by nlinarith : z * n < (n : ℝ)))
    have hhx : Tendsto (fun n : ℕ ↦ (h n : ℝ) / n) atTop (𝓝 z) := tendsto_natFloor_div hz_pos.le
    have hξ_Icc : ξ ∈ Set.Icc 0 1 := ⟨hξ.1, hξ.2.le⟩
    let ε : ℝ := (c - fFun α ξ z) / 3
    have hε_pos : 0 < ε := by dsimp [ε]; linarith
    have hmu_lt := (tendsto_order.mp
      (tendsto_muV_proportional hα hξ_Icc hh ⟨hz_pos, hz_lt1.le⟩ hhx)).2
      (c - 2 * ε) (by dsimp [ε]; linarith)
    have hconc := tendsto_prob_abs_sicVarV_sub_muV_gt_proportional hα hξ_Icc hh
      ⟨hz_pos, hz_lt1.le⟩ hhx hε_pos
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hconc
      (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_
    filter_upwards [eventually_ge_atTop 1, hh, hmu_lt] with n hn1 hn hmu
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hγ_pos : 0 < 1 / (α * n) := by positivity
    have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
    simp only [dite_eq_left hn] at hmu ⊢
    have hmap := measureReal_sicDecodedCount_eq_sicVarVDecodedCount (n := n) hc hγ_pos hξ.1
      {k : ℕ | x * n < (k : ℝ)}
    dsimp only [Set.mem_ofPred_eq] at hmap; rw [hmap]
    refine measureReal_mono fun y hy ↦ ?_
    dsimp only [Set.mem_ofPred_eq] at hy ⊢
    have hhn_lt : (h n : ℝ) < (sicVarVDecodedCount n c (1 / (α * n)) ξ y : ℝ) :=
      (Nat.floor_le (by positivity)).trans_lt ((mul_lt_mul_of_pos_right hz_mem.2 hn_pos).trans hy)
    have hsucc_le : h n + 1 ≤ sicVarVDecodedCount n c (1 / (α * n)) ξ y :=
      Nat.succ_le_of_lt (by exact_mod_cast hhn_lt)
    have hc_le : c ≤ sicVarV n (1 / (α * n)) ξ ⟨h n, hn⟩ y :=
      ((le_sicVarVDecodedCount_iff_of_le _ _ _ _ y hn).mp hsucc_le) ⟨h n, hn⟩ (Nat.lt_succ_self _)
    exact lt_of_lt_of_le (by linarith) (le_abs_self _)

end UnconditionalTailBounds

/-! ### 3. Repaired SIC Decoded-Count and Sum-Rate Asymptotics -/

section RepairedAsymptotics

/-- Away from critical tangency (`¬ IsTangentLocalMin α ξ c`), the normalized SIC decoded packet
fraction `sicDecodedCount / n` converges in probability to `sicThreshold α ξ c`. -/
theorem tendsto_prob_abs_sicDecodedCount_div_sub_gt {α ξ c δ : ℝ} (hα : 0 < α)
    (hξ : ξ ∈ Set.Ico 0 1) (hc : 0 < c) (htan : ¬ IsTangentLocalMin α ξ c) (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ expMeasure 1).real
      {y | δ < |(sicDecodedCount n c (1 / (α * n)) ξ y : ℝ) / n - sicThreshold α ξ c|})
      atTop (𝓝 0) := by
  have heq := (sicStrictThreshold_eq_sicThreshold_iff hα hξ hc).mpr htan
  have hlo := tendsto_prob_sicDecodedCount_lt_of_lt_sicStrictThreshold hα hξ hc
    (show sicThreshold α ξ c - δ < sicStrictThreshold α ξ c by linarith)
  have hhi := tendsto_prob_sicDecodedCount_gt_of_sicThreshold_lt hα hξ hc
    (show sicThreshold α ξ c < sicThreshold α ξ c + δ by linarith)
  have hsum : Tendsto (fun n : ℕ ↦
      (Measure.pi fun _ : Fin n ↦ expMeasure 1).real
        {y | (sicDecodedCount n c (1 / (α * n)) ξ y : ℝ) < (sicThreshold α ξ c - δ) * n} +
      (Measure.pi fun _ : Fin n ↦ expMeasure 1).real
        {y | (sicThreshold α ξ c + δ) * n < (sicDecodedCount n c (1 / (α * n)) ξ y : ℝ)})
      atTop (𝓝 0) := by simpa only [add_zero] using hlo.add hhi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hsub : {y : Fin n → ℝ |
      δ < |(sicDecodedCount n c (1 / (α * n)) ξ y : ℝ) / n - sicThreshold α ξ c|} ⊆
      {y | (sicDecodedCount n c (1 / (α * n)) ξ y : ℝ) < (sicThreshold α ξ c - δ) * n} ∪
      {y | (sicThreshold α ξ c + δ) * n < (sicDecodedCount n c (1 / (α * n)) ξ y : ℝ)} := by
    intro y hy
    rcases lt_abs.mp (Set.mem_ofPred_eq.mp hy) with h1 | h2
    · exact Or.inr ((lt_div_iff₀ hn_pos).mp (by linarith))
    · exact Or.inl ((div_lt_iff₀ hn_pos).mp (by linarith))
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

/-- Away from critical tangency (`¬ IsTangentLocalMin α ξ c`), the normalized mean SIC decoded
packet count `meanDecodedSIC n c (1 / (α * n)) ξ / n` converges to `sicThreshold α ξ c`. -/
theorem tendsto_meanDecodedSIC_div_nat {α ξ c : ℝ} (hα : 0 < α) (hξ : ξ ∈ Set.Ico 0 1)
    (hc : 0 < c) (htan : ¬ IsTangentLocalMin α ξ c) :
    Tendsto (fun n : ℕ ↦ meanDecodedSIC n c (1 / (α * n)) ξ / n)
      atTop (𝓝 (sicThreshold α ξ c)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  have hprob := (tendsto_order.mp
    (tendsto_prob_abs_sicDecodedCount_div_sub_gt hα hξ hc htan hδ)).2 δ hδ
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_ge_atTop 1 |>.and hprob)
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hn1, hpn⟩ := hN n hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hζ := sicThreshold_mem_Ioo hα hξ hc
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  set P_n : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ expMeasure 1
  have _ : IsProbabilityMeasure P_n := by dsimp [P_n]; infer_instance
  let Z : (Fin n → ℝ) → ℝ := fun y ↦ (sicDecodedCount n c (1 / (α * n)) ξ y : ℝ) / n
  have hZ_meas : Measurable Z :=
    ((measurable_from_top (α := ℕ) (β := ℝ)).comp
      (measurable_sicDecodedCount n c (1 / (α * n)) ξ)).div_const (n : ℝ)
  have hZ_bdd : ∀ y, 0 ≤ Z y ∧ Z y ≤ 1 := fun y ↦
    ⟨by dsimp [Z]; positivity, (div_le_one hn_pos).mpr
      (by exact_mod_cast sicDecodedCount_le n c (1 / (α * n)) ξ y)⟩
  have hZ_int : Integrable Z P_n := Integrable.of_bound hZ_meas.aestronglyMeasurable 1
    (ae_of_all P_n fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hZ_bdd y).1]; exact (hZ_bdd y).2)
  let E : Set (Fin n → ℝ) := {y | δ < |Z y - sicThreshold α ξ c|}
  have hE_meas : MeasurableSet E := measurableSet_lt measurable_const
    (continuous_abs.measurable.comp (hZ_meas.sub measurable_const))
  have hdiff_eq : meanDecodedSIC n c (1 / (α * n)) ξ / n - sicThreshold α ξ c =
      ∫ y, (Z y - sicThreshold α ξ c) ∂P_n := by
    rw [meanDecodedSIC_def, ← integral_div, integral_sub hZ_int (integrable_const _),
      integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hpt : ∀ y, |Z y - sicThreshold α ξ c| ≤ δ + E.indicator 1 y := fun y ↦ by
    by_cases hy : y ∈ E
    · rw [Set.indicator_of_mem hy, Pi.one_apply, abs_le]
      exact ⟨by linarith [(hZ_bdd y).1, hζ.2, hδ], by linarith [(hZ_bdd y).2, hζ.1, hδ]⟩
    · rw [Set.indicator_of_notMem hy]
      linarith [not_lt.mp (show ¬ δ < |Z y - sicThreshold α ξ c| from hy)]
  have hint_ind : Integrable (E.indicator (1 : (Fin n → ℝ) → ℝ)) P_n :=
    (integrable_const (1 : ℝ)).indicator hE_meas
  have habs_le : |meanDecodedSIC n c (1 / (α * n)) ξ / n - sicThreshold α ξ c| ≤
      δ + P_n.real E := by
    calc |meanDecodedSIC n c (1 / (α * n)) ξ / n - sicThreshold α ξ c|
        ≤ ∫ y, |Z y - sicThreshold α ξ c| ∂P_n := by
          rw [hdiff_eq]; exact abs_integral_le_integral_abs
      _ ≤ ∫ y, (δ + E.indicator 1 y) ∂P_n := integral_mono
          (hZ_int.sub (integrable_const _)).abs ((integrable_const δ).add hint_ind) hpt
      _ = δ + P_n.real E := by
          rw [integral_add (integrable_const δ) hint_ind, integral_const, probReal_univ,
            smul_eq_mul, one_mul, integral_indicator_one hE_meas]
  rw [Real.dist_eq]
  exact habs_le.trans_lt (by dsimp [δ] at hpn ⊢; linarith)

/-- Asymptotic equivalence $m_n(\gamma_n) \sim \zeta n$ away from critical tangency:
`meanDecodedSIC n c (1 / (α * n)) ξ / (sicThreshold α ξ c * n) → 1`. -/
theorem tendsto_meanDecodedSIC_div_mul {α ξ c : ℝ} (hα : 0 < α) (hξ : ξ ∈ Set.Ico 0 1)
    (hc : 0 < c) (htan : ¬ IsTangentLocalMin α ξ c) :
    Tendsto (fun n : ℕ ↦ meanDecodedSIC n c (1 / (α * n)) ξ / (sicThreshold α ξ c * n))
      atTop (𝓝 1) := by
  have hζ_pos : 0 < sicThreshold α ξ c := (sicThreshold_mem_Ioo hα hξ hc).1
  have hdiv := (tendsto_meanDecodedSIC_div_nat hα hξ hc htan).div_const (sicThreshold α ξ c)
  rw [div_self hζ_pos.ne'] at hdiv
  exact hdiv.congr fun n ↦ by rw [div_div, mul_comm (sicThreshold α ξ c)]

/-- End-to-end Rayleigh fading bridge: for i.i.d. circularly symmetric standard complex Gaussian
channel vectors $h_{n,i} \sim \mathcal{CN}(0, 1)$, the expected SIC decoded packet count
normalized by $\zeta n$ converges to $1$ away from critical tangency. -/
theorem tendsto_meanDecodedSIC_iid_complexGaussian_div_mul {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} {h : ∀ n, Fin n → Ω n → ℂ}
    {α ξ c : ℝ} (hα : 0 < α) (hξ : ξ ∈ Set.Ico 0 1) (hc : 0 < c)
    (htan : ¬ IsTangentLocalMin α ξ c) (hindep : ∀ n, iIndepFun (h n) (P n))
    (hlaw : ∀ n i, HasLaw (h n i) stdComplexGaussianMeasure (P n)) :
    Tendsto (fun n : ℕ ↦
      (∫ ω, (sicDecodedCount n c (1 / (α * n)) ξ (fun i ↦ ‖h n i ω‖ ^ 2) : ℝ) ∂P n) /
        (sicThreshold α ξ c * n))
      atTop (𝓝 1) :=
  (tendsto_meanDecodedSIC_div_mul hα hξ hc htan).congr fun n ↦ by
    rw [meanDecodedSIC_eq_iid_complexGaussian c (1 / (α * n)) ξ (hindep n) (hlaw n)]

private lemma tendsto_nat_mul_spectralEfficiency {α : ℝ} (hα : 0 < α) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * spectralEfficiency (1 / (α * n)))
      atTop (𝓝 (1 / (α * Real.log 2))) := by
  have hlog : Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.log (1 + (1 / α) / n)) atTop (𝓝 (1 / α)) := by
    refine Real.tendsto_nat_mul_log_one_add_of_tendsto (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop 1] with n hn
    field_simp [(Nat.cast_ne_zero.mpr (by omega) : (n : ℝ) ≠ 0)]
  have hdiv := hlog.div_const (Real.log 2)
  rw [div_div] at hdiv
  refine hdiv.congr fun n ↦ ?_
  rw [spectralEfficiency_def, show (1 : ℝ) / (α * n) = (1 / α) / n by ring, mul_div_assoc]

/-- Away from critical tangency (`¬ IsTangentLocalMin α ξ c`), the SIC sum-rate
`sumRateSIC n c (1 / (α * n)) ξ` converges to `asymptoticSumRateSIC α ξ c`. -/
theorem tendsto_sumRateSIC {α ξ c : ℝ} (hα : 0 < α) (hξ : ξ ∈ Set.Ico 0 1) (hc : 0 < c)
    (htan : ¬ IsTangentLocalMin α ξ c) :
    Tendsto (fun n : ℕ ↦ sumRateSIC n c (1 / (α * n)) ξ)
      atTop (𝓝 (asymptoticSumRateSIC α ξ c)) := by
  have hprod := (tendsto_nat_mul_spectralEfficiency hα).mul
    (tendsto_meanDecodedSIC_div_nat hα hξ hc htan)
  rw [one_div_mul_eq_div, ← asymptoticSumRateSIC_def] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [sumRateSIC_def]
  field_simp [(Nat.cast_ne_zero.mpr (by omega) : (n : ℝ) ≠ 0)]

/-- Outage-calibrated SIC sum-rate limit: for $\varepsilon \in (0, 1)$ with
`¬ IsTangentLocalMin α ξ (outageConst ε)`, `sumRateSIC` converges to
`asymptoticSumRateSIC α ξ (outageConst ε)`. -/
theorem tendsto_sumRateSIC_outageConst {α ξ ε : ℝ} (hα : 0 < α) (hξ : ξ ∈ Set.Ico 0 1)
    (hε : ε ∈ Set.Ioo 0 1) (htan : ¬ IsTangentLocalMin α ξ (outageConst ε)) :
    Tendsto (fun n : ℕ ↦ sumRateSIC n (outageConst ε) (1 / (α * n)) ξ)
      atTop (𝓝 (asymptoticSumRateSIC α ξ (outageConst ε))) :=
  tendsto_sumRateSIC hα hξ (outageConst_pos hε) htan

/-- Above or at the jump-discontinuity threshold $3 - e / (1 - \xi) \le c$, critical tangency
never occurs for any $\alpha > 0$, so `sumRateSIC n c (1 / (α * n)) ξ` converges unconditionally
to `asymptoticSumRateSIC α ξ c`. -/
theorem tendsto_sumRateSIC_of_threshold_le {α ξ c : ℝ} (hα : 0 < α) (hξ : ξ ∈ Set.Ico 0 1)
    (hc : 0 < c) (hle : 3 - Real.exp 1 / (1 - ξ) ≤ c) :
    Tendsto (fun n : ℕ ↦ sumRateSIC n c (1 / (α * n)) ξ)
      atTop (𝓝 (asymptoticSumRateSIC α ξ c)) := by
  refine tendsto_sumRateSIC hα hξ hc fun htan ↦ ?_
  obtain ⟨hβ, hf⟩ := isTangentLocalMin_iff.mp htan
  have hlt := fFun_critX1_lt_of_le hξ.1 hξ.2 hle (α / (1 - ξ)) hβ
  rw [mul_div_cancel₀ α (sub_pos.mpr hξ.2).ne'] at hlt
  exact hlt.ne hf

end RepairedAsymptotics

/-! ### 4. Capture-Only Mean Decoded Packet Asymptotic -/

section CaptureMeanAsymptotics

/-- Under capture-only reception (no SIC) with target SNIR $\gamma_n = 1 / (\alpha n)$, the
normalized mean decoded packet count `meanDecodedCapture n c (1 / (α * n)) / n` converges to
$e^{-c} e^{-1/\alpha}$. -/
theorem tendsto_meanDecodedCapture_div {α c : ℝ} (hα : 0 < α) (hc : 0 ≤ c) :
    Tendsto (fun n : ℕ ↦ meanDecodedCapture n c (1 / (α * n)) / n)
      atTop (𝓝 (Real.exp (-c) * Real.exp (-1 / α))) := by
  have hev : (fun n : ℕ ↦ meanDecodedCapture n c (1 / (α * n)) / n) =ᶠ[atTop] fun n : ℕ ↦
      Real.exp (-c) * ((1 + (1 / α) / n) ^ n)⁻¹ * (1 + (1 / α) / n) := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hγ_pos : 0 < 1 / (α * n) := by positivity
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hbase_ne : (1 : ℝ) + (1 / α) / n ≠ 0 := by positivity
    rw [meanDecodedCapture_eq_of_one_lt hn hc hγ_pos]
    have hpow : (1 + (1 / α) / n) ^ (n - 1) = (1 + (1 / α) / n) ^ n / (1 + (1 / α) / n) := by
      rw [show (1 + (1 / α) / n) ^ n = (1 + (1 / α) / n) ^ (n - 1 + 1) by congr 1; omega,
        pow_succ, mul_div_cancel_right₀ _ hbase_ne]
    rw [show (1 : ℝ) / (α * n) = (1 / α) / n by ring, hpow]
    field_simp [hn_ne, hbase_ne]
  have hexp : Tendsto (fun n : ℕ ↦ ((1 + (1 / α) / n) ^ n)⁻¹) atTop (𝓝 (Real.exp (-1 / α))) := by
    simpa only [← Real.exp_neg, neg_div] using
      (Real.tendsto_one_add_div_pow_exp (1 / α)).inv₀ (Real.exp_ne_zero (1 / α))
  have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (1 / α : ℝ) / (n : ℝ)) atTop (𝓝 (1 : ℝ)) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (1 / α : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  have hlim := ((tendsto_const_nhds (x := Real.exp (-c))).mul hexp).mul h1
  rw [mul_one] at hlim
  exact hlim.congr' hev.symm

/-- Outage-calibrated capture-only mean decoded fraction limit: for $\varepsilon \in [0, 1)$
and $\alpha > 0$, `meanDecodedCapture n (outageConst ε) (1 / (α * n)) / n` converges to
$(1 - \varepsilon) e^{-1/\alpha}$. -/
theorem tendsto_meanDecodedCapture_outageConst_div {α ε : ℝ} (hα : 0 < α)
    (hε : ε ∈ Set.Ico 0 1) :
    Tendsto (fun n : ℕ ↦ meanDecodedCapture n (outageConst ε) (1 / (α * n)) / n)
      atTop (𝓝 ((1 - ε) * Real.exp (-1 / α))) := by
  simpa only [exp_neg_outageConst hε.2] using
    tendsto_meanDecodedCapture_div hα (outageConst_nonneg hε)

end CaptureMeanAsymptotics

/-! ### 5. Counterexample on the Critical Tangency Locus -/

section TangencyCounterexample

private lemma tangent_witness_params :
    let α : ℝ := (3 / 2) * Real.exp (-3 / 2)
    let x₁ : ℝ := Real.exp (-3 / 2)
    let c₀ : ℝ := (19 - 4 * Real.exp (3 / 2)) / 6
    let ε : ℝ := 1 - Real.exp (-c₀)
    0 < α ∧ (1 / 5 : ℝ) < α ∧ x₁ < 1 / 4 ∧ 0 < c₀ ∧ ε ∈ Set.Ioo (0 : ℝ) 1 ∧
      outageConst ε = c₀ ∧ critX1 α = x₁ ∧ IsTangentLocalMin α 0 (outageConst ε) := by
  intro α x₁ c₀ ε
  have he1_lt : Real.exp 1 < 11 / 4 := by linarith [Real.exp_one_lt_d9]
  have he1_gt : 271 / 100 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he3_cube : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  have he3_sq : Real.exp 3 = (Real.exp (3 / 2)) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  have he3_lt : Real.exp 3 < (19 / 4) ^ 2 := by
    rw [he3_cube]
    linarith [pow_lt_pow_left₀ he1_lt (Real.exp_pos 1).le (by norm_num : 3 ≠ 0)]
  have he3_gt : (4 : ℝ) ^ 2 < Real.exp 3 := by
    rw [he3_cube]
    linarith [pow_lt_pow_left₀ he1_gt (by norm_num) (by norm_num : 3 ≠ 0)]
  have he32_pos : 0 < Real.exp (3 / 2) := Real.exp_pos _
  have he32_lt : Real.exp (3 / 2) < 19 / 4 := by nlinarith
  have he32_gt : 4 < Real.exp (3 / 2) := by nlinarith
  have hx₁_inv : x₁ = (Real.exp (3 / 2))⁻¹ := by
    dsimp [x₁]; rw [show (-3 / 2 : ℝ) = -(3 / 2) by ring, Real.exp_neg]
  have hx₁_lt_q : x₁ < 1 / 4 := by
    rw [hx₁_inv, one_div]; exact inv_strictAnti₀ (by norm_num) he32_gt
  have hx₁_gt_5 : 1 / 5 < x₁ := by
    rw [hx₁_inv, one_div]; exact inv_strictAnti₀ he32_pos (he32_lt.trans (by norm_num))
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hα_gt : (1 / 5 : ℝ) < α := by dsimp [α, x₁] at hx₁_gt_5 ⊢; linarith
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; linarith
  have hε_mem : ε ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)), sub_lt_self 1 (Real.exp_pos _)⟩
  have hout : outageConst ε = c₀ := by
    rw [outageConst_def]; dsimp [ε]; rw [sub_sub_cancel, Real.log_exp, neg_neg]
  have hα_lt_e1 : α < Real.exp (-1) := by
    have he12_sq : (Real.exp (1 / 2)) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    have he12_gt : 3 / 2 < Real.exp (1 / 2) := by nlinarith [Real.exp_pos (1 / 2)]
    calc α = (3 / 2) * Real.exp (-3 / 2) := rfl
      _ < Real.exp (1 / 2) * Real.exp (-3 / 2) := mul_lt_mul_of_pos_right he12_gt (Real.exp_pos _)
      _ = Real.exp (-1) := by rw [← Real.exp_add]; norm_num
  have hα_Ioo : α ∈ Set.Ioo 0 (Real.exp (-1)) := ⟨hα_pos, hα_lt_e1⟩
  have hx₁_Ioo : x₁ ∈ Set.Ioo 0 (Real.exp (-1)) :=
    ⟨Real.exp_pos _, Real.exp_lt_exp.mpr (by norm_num)⟩
  have hcrit : critX1 α = x₁ :=
    (critX1_unique hα_Ioo hx₁_Ioo (by dsimp [α, x₁]; rw [Real.log_exp]; ring)).symm
  have hfx₁ : fFun α 0 x₁ = c₀ := by
    rw [fFun_def, show Real.log x₁ = -3 / 2 by dsimp [x₁]; rw [Real.log_exp]]
    have hexp_prod : Real.exp (-3 / 2) * Real.exp (3 / 2) = 1 := by rw [← Real.exp_add]; norm_num
    dsimp [α, x₁, c₀]; field_simp [(Real.exp_pos (-3 / 2)).ne']; nlinarith
  exact ⟨hα_pos, hα_gt, hx₁_lt_q, hc₀_pos, hε_mem, hout, hcrit, isTangentLocalMin_iff.mpr
    ⟨by rwa [sub_zero, div_one], by rw [sub_zero, div_one, hcrit, hout]; exact hfx₁⟩⟩

private lemma varV_and_bCoeff_tangent_bounds {α x₁ : ℝ} (hα_gt : (1 / 5 : ℝ) < α)
    (hx₁_pos : 0 < x₁) (hx₁_lt_q : x₁ < 1 / 4) {n : ℕ} (hn20 : 20 ≤ n) :
    let j_n := Nat.floor (x₁ * n)
    ∃ hjn : j_n < n,
      1 / (80 * (n : ℝ)) ≤ varV n α 0 ⟨j_n, hjn⟩ ∧
      ∀ k < n, |bCoeff (1 / (α * n)) 0 j_n k| ≤ ((1 + 1 / α) / x₁) / n := by
  have hα : 0 < α := by linarith
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set j_n := Nat.floor (x₁ * n)
  have hj4 : (j_n : ℝ) < n / 4 := (Nat.floor_le (by positivity)).trans_lt
    ((mul_lt_mul_of_pos_right hx₁_lt_q hn_pos).trans_eq (by ring))
  have hj4_nat : 4 * j_n < n := by exact_mod_cast (by linarith : 4 * (j_n : ℝ) < n)
  have h10 : j_n + n / 10 < n := by omega
  have hjn : j_n < n := by omega
  refine ⟨hjn, ?_, fun k hkn ↦ ?_⟩
  · rw [varV_def, variance_sicVarV,
      Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ bCoeff (1 / (α * n)) 0 j_n k ^ 2) n]
    have hpt : ∀ k ∈ Finset.Ico j_n (j_n + n / 10),
        1 / (4 * (n : ℝ) ^ 2) ≤ bCoeff (1 / (α * n)) 0 j_n k ^ 2 := fun k hk ↦ by
      rw [Finset.mem_Ico] at hk; rw [bCoeff_apply_le hk.1]
      have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hk1_le : (k : ℝ) + 1 ≤ n := by exact_mod_cast (by omega : k + 1 ≤ n)
      have hdiff_le : (k : ℝ) - j_n ≤ (n : ℝ) / 10 := by
        have h1 : ((k - j_n : ℕ) : ℝ) ≤ (n / 10 : ℕ) :=
          by exact_mod_cast (by omega : k - j_n ≤ n / 10)
        have h2 : ((n / 10 : ℕ) : ℝ) ≤ (n : ℝ) / 10 :=
          (le_div_iff₀ (by norm_num)).mpr (by exact_mod_cast Nat.div_mul_le_self n 10)
        rw [Nat.cast_sub hk.1] at h1; exact h1.trans h2
      rw [show (1 + ((j_n : ℝ) + 1) * (1 / (α * n)) - (j_n : ℝ) * (1 / (α * n)) * 0) /
            ((k : ℝ) + 1) - 1 / (α * n) =
          (1 - ((k : ℝ) - j_n) / (α * n)) / ((k : ℝ) + 1) by
        field_simp [hα.ne', hn_pos.ne', hk1_pos.ne']; ring]
      have hdiv_le : ((k : ℝ) - j_n) / (α * n) ≤ 1 / 2 :=
        (div_le_iff₀ (mul_pos hα hn_pos)).mpr (by nlinarith)
      have hnum_ge : 1 / 2 ≤ 1 - ((k : ℝ) - j_n) / (α * n) := by linarith
      have hge : 1 / (2 * (n : ℝ)) ≤ (1 - ((k : ℝ) - j_n) / (α * n)) / ((k : ℝ) + 1) := by
        calc 1 / (2 * (n : ℝ)) = (1 / 2) / n := by ring
          _ ≤ (1 - ((k : ℝ) - j_n) / (α * n)) / ((k : ℝ) + 1) := by gcongr
      rw [show 1 / (4 * (n : ℝ) ^ 2) = (1 / (2 * (n : ℝ))) ^ 2 by ring]
      exact sq_le_sq' (by linarith [show (0 : ℝ) ≤ 1 / (2 * (n : ℝ)) by positivity]) hge
    have hcard : (n : ℝ) / 20 ≤ ((n / 10 : ℕ) : ℝ) :=
      (div_le_iff₀ (by norm_num)).mpr (by exact_mod_cast (by omega : n ≤ n / 10 * 20))
    calc 1 / (80 * (n : ℝ)) = ((n : ℝ) / 20) * (1 / (4 * (n : ℝ) ^ 2)) := by
          field_simp [hn_pos.ne']; ring
      _ ≤ ∑ _k ∈ Finset.Ico j_n (j_n + n / 10), (1 / (4 * (n : ℝ) ^ 2)) := by
          rw [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul]; gcongr
      _ ≤ ∑ k ∈ Finset.Ico j_n (j_n + n / 10), bCoeff (1 / (α * n)) 0 j_n k ^ 2 :=
          Finset.sum_le_sum hpt
      _ ≤ ∑ k ∈ Finset.range n, bCoeff (1 / (α * n)) 0 j_n k ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ Finset.mem_range.mpr
            (by rw [Finset.mem_Ico] at hk; omega)) fun _ _ _ ↦ sq_nonneg _
  · by_cases hkj : k < j_n
    · rw [bCoeff_apply_lt hkj, mul_zero, abs_zero]; positivity
    · rw [bCoeff_apply_le (not_lt.mp hkj), mul_zero, sub_zero]
      have hk_gt : x₁ * n < (k : ℝ) + 1 := (Nat.lt_floor_add_one (x₁ * n)).trans_le
        (by exact_mod_cast Nat.succ_le_succ (not_lt.mp hkj))
      have hnum_le : 1 + ((j_n : ℝ) + 1) * (1 / (α * n)) ≤ 1 + 1 / α := by
        rw [mul_one_div]
        have hj1_le : (j_n : ℝ) + 1 ≤ n := by exact_mod_cast hjn
        have : ((j_n : ℝ) + 1) / (α * n) ≤ 1 / α := by
          rw [div_le_div_iff₀ (mul_pos hα hn_pos) hα]; nlinarith
        linarith
      have hA_nn : 0 ≤ (1 + ((j_n : ℝ) + 1) * (1 / (α * n))) / ((k : ℝ) + 1) := by positivity
      have hA_le : (1 + ((j_n : ℝ) + 1) * (1 / (α * n))) / ((k : ℝ) + 1) ≤
          ((1 + 1 / α) / x₁) / n := by
        rw [div_div]
        exact div_le_div₀ (by positivity) hnum_le (mul_pos hx₁_pos hn_pos) hk_gt.le
      have hB_nn : 0 ≤ 1 / (α * n) := by positivity
      have hB_le : 1 / (α * n) ≤ ((1 + 1 / α) / x₁) / n := by
        have h1 : 1 / α ≤ (1 + 1 / α) / x₁ := by
          calc 1 / α ≤ (1 + 1 / α) / 1 := by linarith
            _ ≤ (1 + 1 / α) / x₁ :=
                div_le_div_of_nonneg_left (by positivity) hx₁_pos (by linarith)
        rw [show 1 / (α * n) = (1 / α) / n by ring]
        exact div_le_div_of_nonneg_right h1 hn_pos.le
      exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma eventually_prob_sicDecoded_le_of_tangent {α x₁ c : ℝ}
    (hα_gt : (1 / 5 : ℝ) < α) (hx₁_pos : 0 < x₁) (hx₁_lt_q : x₁ < 1 / 4)
    (hcrit : critX1 α = x₁) (htan : IsTangentLocalMin α 0 c) :
    ∀ᶠ n : ℕ in atTop, cdf (gaussianReal 0 1) (-1) / 2 <
      (Measure.pi fun _ : Fin n ↦ expMeasure 1).real
        {y | (sicVarVDecodedCount n c (1 / (α * n)) 0 y : ℝ) ≤ x₁ * n} := by
  have hα : 0 < α := by linarith
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  set P₀ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1)
  have _ : IsProbabilityMeasure P₀ := by dsimp [P₀]; infer_instance
  let X : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ ω k - 1
  have hX_meas : ∀ k, Measurable (X k) := fun k ↦ (measurable_pi_apply k).sub measurable_const
  have hexp_law (k : ℕ) : HasLaw (fun ω : ℕ → ℝ ↦ ω k) (expMeasure 1) P₀ :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ expMeasure 1) k).hasLaw
  have hX_law (k : ℕ) : HasLaw (X k) ((expMeasure 1).map (fun x ↦ x - 1)) P₀ :=
    (HasLaw.mk (by fun_prop : Measurable fun x : ℝ ↦ x - 1).aemeasurable rfl).comp (hexp_law k)
  have hindep : iIndepFun X P₀ :=
    (iIndepFun_infinitePi (P := fun _ : ℕ ↦ expMeasure 1) (X := fun _ (x : ℝ) ↦ x)
      (fun _ ↦ measurable_id)).comp (fun _ x ↦ x - 1) (fun _ ↦ by fun_prop)
  have hident (k : ℕ) : IdentDistrib (X k) (X 0) P₀ P₀ :=
    ⟨(hX_meas k).aemeasurable, (hX_meas 0).aemeasurable,
      by rw [(hX_law k).map_eq, (hX_law 0).map_eq]⟩
  have hmean0 : ∫ ω, X 0 ω ∂P₀ = 0 := by
    have hint_id : Integrable (fun x : ℝ ↦ x) (expMeasure 1) :=
      (TauCeti.Probability.memLp_id_expMeasure one_pos).integrable one_le_two
    rw [show X 0 = (fun x : ℝ ↦ x - 1) ∘ (fun ω : ℕ → ℝ ↦ ω 0) from rfl,
      (hexp_law 0).integral_comp (by fun_prop), integral_sub hint_id (integrable_const _),
      TauCeti.Probability.integral_id_expMeasure one_pos, integral_const, probReal_univ,
      smul_eq_mul, one_mul, inv_one, sub_self]
  have hvar0 : ∫ ω, X 0 ω ^ 2 ∂P₀ = 1 := by
    rw [show (fun ω : ℕ → ℝ ↦ X 0 ω ^ 2) = (fun x : ℝ ↦ (x - 1) ^ 2) ∘ (fun ω ↦ ω 0) from rfl,
      (hexp_law 0).integral_comp (by fun_prop)]
    have hveq : Var[id; expMeasure 1] = ∫ x : ℝ, (x - ∫ z, z ∂expMeasure 1) ^ 2 ∂expMeasure 1 :=
      variance_eq_integral (by fun_prop)
    rw [TauCeti.Probability.integral_id_expMeasure one_pos, inv_one] at hveq
    rw [← hveq, TauCeti.Probability.variance_id_expMeasure one_pos]; norm_num
  let j : ℕ → ℕ := fun n ↦ Nat.floor (x₁ * n)
  let w : ℕ → ℕ → ℝ := fun n k ↦
    if hn : 20 ≤ n then
      bCoeff (1 / (α * n)) 0 (j n) k / Real.sqrt (varV n α 0 ⟨j n,
        (varV_and_bCoeff_tangent_bounds hα_gt hx₁_pos hx₁_lt_q hn).1⟩)
    else 0
  have hw_sq : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, w n k ^ 2) atTop (𝓝 ((1 : ℝ≥0) : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 20] with n hn20
    obtain ⟨hjn, hvlb, _⟩ := varV_and_bCoeff_tangent_bounds hα_gt hx₁_pos hx₁_lt_q hn20
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hv_pos : 0 < varV n α 0 ⟨j n, hjn⟩ :=
      (by positivity : 0 < 1 / (80 * (n : ℝ))).trans_le hvlb
    simp only [w, dite_eq_left hn20, div_pow, Real.sq_sqrt hv_pos.le, ← Finset.sum_div]
    rw [show ∑ k ∈ Finset.range n, bCoeff (1 / (α * n)) 0 (j n) k ^ 2 = varV n α 0 ⟨j n, hjn⟩ by
      rw [varV_def, variance_sicVarV,
        Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ bCoeff (1 / (α * n)) 0 (j n) k ^ 2) n],
      div_self hv_pos.ne', NNReal.coe_one]
  let C_b : ℝ := (1 + 1 / α) / x₁
  have hw_cube : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, |w n k| ^ 3) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ C_b * Real.sqrt 80 / Real.sqrt n) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := C_b * Real.sqrt 80)).div_atTop
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have hbound : Tendsto (fun n : ℕ ↦ (C_b * Real.sqrt 80 / Real.sqrt n) *
        ∑ k ∈ Finset.range n, w n k ^ 2) atTop (𝓝 0) := by simpa using h0.mul hw_sq
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
      (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) ?_
    filter_upwards [eventually_ge_atTop 20] with n hn20
    obtain ⟨hjn, hvlb, hble⟩ := varV_and_bCoeff_tangent_bounds hα_gt hx₁_pos hx₁_lt_q hn20
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    have hsqrt_lb : 1 / (Real.sqrt 80 * Real.sqrt n) ≤ Real.sqrt (varV n α 0 ⟨j n, hjn⟩) := by
      rw [show 1 / (Real.sqrt 80 * Real.sqrt n) = Real.sqrt (1 / (80 * n)) by
        rw [Real.sqrt_div (by norm_num), Real.sqrt_one, Real.sqrt_mul (by norm_num)]]
      exact Real.sqrt_le_sqrt hvlb
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hwk : |w n k| ≤ C_b * Real.sqrt 80 / Real.sqrt n := by
      simp only [w, dite_eq_left hn20, abs_div,
        abs_of_pos ((by positivity : 0 < 1 / (Real.sqrt 80 * Real.sqrt n)).trans_le hsqrt_lb)]
      calc |bCoeff (1 / (α * n)) 0 (j n) k| / Real.sqrt (varV n α 0 ⟨j n, hjn⟩)
          ≤ (C_b / n) / (1 / (Real.sqrt 80 * Real.sqrt n)) :=
            div_le_div₀ (by dsimp [C_b]; positivity) (hble k (Finset.mem_range.mp hk))
              (by positivity) hsqrt_lb
        _ = C_b * Real.sqrt 80 / Real.sqrt n := by
            field_simp [hn_pos.ne', hsn_pos.ne']; rw [Real.sq_sqrt hn_pos.le]
    calc |w n k| ^ 3 = |w n k| * |w n k| ^ 2 := by ring
      _ = |w n k| * w n k ^ 2 := by rw [sq_abs]
      _ ≤ (C_b * Real.sqrt 80 / Real.sqrt n) * w n k ^ 2 :=
          mul_le_mul_of_nonneg_right hwk (sq_nonneg _)
  let S : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ ∑ k ∈ Finset.range n, w n k * X k ω
  have hS_meas (n : ℕ) : Measurable (S n) :=
    Finset.measurable_sum _ fun k _ ↦ measurable_const.mul (hX_meas k)
  have hS_dist : TendstoInDistribution S atTop id (fun _ ↦ P₀) (gaussianReal 0 1) :=
    ProbabilityTheory.tendstoInDistribution_sum_mul_of_tendsto_sum_abs_pow_three
      hmean0 hvar0 hindep hident hw_sq hw_cube (HasLaw.id (μ := gaussianReal 0 1))
  have _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hport := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hS_dist.tendsto
    (E := Set.Iic (-1 : ℝ)) (by
      rw [frontier_Iic, ProbabilityMeasure.coe_mk, Measure.map_id]
      exact measure_singleton (-1 : ℝ))
  simp only [ProbabilityMeasure.coe_mk, Measure.map_id] at hport
  let p₀ : ℝ := cdf (gaussianReal 0 1) (-1)
  have hp₀_pos : 0 < p₀ := TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero (-1)
  have hS_cdf : Tendsto (fun n ↦ P₀.real {ω | S n ω ≤ -1}) atTop (𝓝 p₀) := by
    have ht := (ENNReal.tendsto_toReal (measure_ne_top (gaussianReal 0 1) (Set.Iic (-1)))).comp
      hport
    have hmap_eq (n : ℕ) : ((P₀.map (S n)) (Set.Iic (-1))).toReal = P₀.real {ω | S n ω ≤ -1} := by
      rw [← measureReal_def, map_measureReal_apply (hS_meas n) measurableSet_Iic]; rfl
    simpa only [Function.comp_def, hmap_eq, ← measureReal_def, ← cdf_eq_real] using ht
  have hev_p₀ : ∀ᶠ n : ℕ in atTop, p₀ / 2 < P₀.real {ω | S n ω ≤ -1} :=
    (tendsto_order.mp hS_cdf).1 (p₀ / 2) (half_lt_self hp₀_pos)
  let C_m : ℝ := 1 / x₁ + (1 / x₁ + |Real.log x₁| / α) + 2 / α
  have hlog_sqrt : Tendsto (fun n : ℕ ↦ C_m * (Real.log n / Real.sqrt n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ Real.log n / Real.sqrt n) atTop (𝓝 0) :=
      ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop).congr fun n : ℕ ↦ by
          dsimp only [Function.comp_def]; rw [← Real.sqrt_eq_rpow]
    simpa only [mul_zero] using (tendsto_const_nhds (x := C_m)).mul h1
  have hev0 := (tendsto_order.mp hlog_sqrt).2 (1 / (2 * Real.sqrt 80)) (by positivity)
  filter_upwards [eventually_ge_atTop 20, hev_p₀, hev0] with n hn20 hp_lo hsmall
  obtain ⟨hjn, hvlb, _⟩ := varV_and_bCoeff_tangent_bounds hα_gt hx₁_pos hx₁_lt_q hn20
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  set y : ℝ := ((j n : ℝ) + 1) / n
  have hy_gt : x₁ < y := (lt_div_iff₀ hn_pos).mpr (Nat.lt_floor_add_one (x₁ * n))
  have hy_le : y ≤ x₁ + 1 / n := by
    rw [show x₁ + 1 / (n : ℝ) = (x₁ * n + 1) / n by field_simp [hn_pos.ne']]
    exact div_le_div_of_nonneg_right
      (by linarith [Nat.floor_le (by positivity : 0 ≤ x₁ * n)]) hn_pos.le
  have hy_lt1 : y < 1 := by
    have h1n : 1 / (n : ℝ) ≤ 1 / 20 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn20)
    linarith [hx₁_lt_q, hy_le, h1n]
  obtain ⟨z, hz_mem, hslope⟩ := exists_hasDerivAt_eq_slope (fFun α 0)
    (fun t ↦ -1 / t - ((1 - 0) / α) * Real.log t) hy_gt
    (fun t ht ↦ (continuousAt_fFun (hx₁_pos.trans_le ht.1)).continuousWithinAt)
    (fun t ht ↦ hasDerivAt_fFun hα.ne' (hx₁_pos.trans ht.1).ne')
  have hfx₁_c : fFun α 0 x₁ = c := by
    have hf := (isTangentLocalMin_iff.mp htan).2; rwa [sub_zero, div_one, hcrit] at hf
  have hf_ub : fFun α 0 y - c ≤ (1 / x₁ + |Real.log x₁| / α) / n := by
    have hz_pos : 0 < z := hx₁_pos.trans hz_mem.1
    have h1z : 1 / z ≤ 1 / x₁ := one_div_le_one_div_of_le hx₁_pos hz_mem.1.le
    have hlogz_np : Real.log z ≤ 0 := Real.log_nonpos hz_pos.le (hz_mem.2.trans hy_lt1).le
    have hlogz_ge : Real.log x₁ ≤ Real.log z := Real.log_le_log hx₁_pos hz_mem.1.le
    have hlogx1_np : Real.log x₁ ≤ 0 := hlogz_ge.trans hlogz_np
    have hneg_log : -Real.log z ≤ |Real.log x₁| := by rw [abs_of_nonpos hlogx1_np]; linarith
    have hderiv_le : -1 / z - ((1 - 0) / α) * Real.log z ≤ 1 / x₁ + |Real.log x₁| / α := by
      have h1 : -((1 - 0) / α) * Real.log z = (-Real.log z) / α := by ring
      have h2 : (-Real.log z) / α ≤ |Real.log x₁| / α := div_le_div_of_nonneg_right hneg_log hα.le
      have h3 : -1 / z ≤ 1 / x₁ := by
        rw [neg_div]; linarith [show (0 : ℝ) ≤ 1 / z by positivity]
      linarith
    have heq_f : fFun α 0 y - c = (-1 / z - ((1 - 0) / α) * Real.log z) * (y - x₁) := by
      rw [← hfx₁_c, hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hy_gt.ne')]
    rw [heq_f]
    calc (-1 / z - ((1 - 0) / α) * Real.log z) * (y - x₁)
        ≤ (1 / x₁ + |Real.log x₁| / α) * (y - x₁) :=
          mul_le_mul_of_nonneg_right hderiv_le (sub_pos.mpr hy_gt).le
      _ ≤ (1 / x₁ + |Real.log x₁| / α) * (1 / n) :=
          mul_le_mul_of_nonneg_left (by linarith [hy_le]) (by positivity)
      _ = (1 / x₁ + |Real.log x₁| / α) / n := by ring
  have hmu_f := (abs_le.mp (abs_muV_sub_fFun_le hα ⟨le_rfl, zero_le_one⟩ ⟨j n, hjn⟩)).2
  have hj_inv : ((j n : ℝ) + 1)⁻¹ ≤ (1 / x₁) / n := by
    rw [inv_eq_one_div, div_div]
    exact one_div_le_one_div_of_le (mul_pos hx₁_pos hn_pos) (Nat.lt_floor_add_one (x₁ * n)).le
  have hlog_ge1 : 1 ≤ Real.log n := by
    have he_le : Real.exp 1 ≤ n :=
      (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 20).trans (by exact_mod_cast hn20)
    simpa using Real.log_le_log (Real.exp_pos 1) he_le
  have hmu_err : muV n α 0 ⟨j n, hjn⟩ - c < (1 / 2) * Real.sqrt (varV n α 0 ⟨j n, hjn⟩) := by
    have hlog1 : (Real.log n + 1) / (α * n) ≤ (2 / α) * (Real.log n / n) := by
      rw [show (2 / α) * (Real.log n / n) = (2 * Real.log n) / (α * n) by ring]
      gcongr; linarith
    have h1_le_log : 1 / (n : ℝ) ≤ Real.log n / n := div_le_div_of_nonneg_right hlog_ge1 hn_pos.le
    have htot_le : muV n α 0 ⟨j n, hjn⟩ - c ≤ C_m * (Real.log n / n) := by
      have hc1 : (1 / x₁) / n ≤ (1 / x₁) * (Real.log n / n) := by
        rw [show (1 / x₁) / (n : ℝ) = (1 / x₁) * (1 / n) by ring]
        exact mul_le_mul_of_nonneg_left h1_le_log (by positivity)
      have hc2 : (1 / x₁ + |Real.log x₁| / α) / n ≤
          (1 / x₁ + |Real.log x₁| / α) * (Real.log n / n) := by
        rw [show (1 / x₁ + |Real.log x₁| / α) / (n : ℝ) =
          (1 / x₁ + |Real.log x₁| / α) * (1 / n) by ring]
        exact mul_le_mul_of_nonneg_left h1_le_log (by positivity)
      have h_expand : (1 / x₁) * (Real.log n / n) +
          (1 / x₁ + |Real.log x₁| / α) * (Real.log n / n) + (2 / α) * (Real.log n / n) =
          C_m * (Real.log n / n) := by dsimp [C_m]; ring
      change muV n α 0 ⟨j n, hjn⟩ - fFun α 0 y ≤ ((j n : ℝ) + 1)⁻¹ + (Real.log n + 1) / (α * n)
        at hmu_f
      linarith
    have hsqrt_lb : 1 / (Real.sqrt 80 * Real.sqrt n) ≤ Real.sqrt (varV n α 0 ⟨j n, hjn⟩) := by
      rw [show 1 / (Real.sqrt 80 * Real.sqrt n) = Real.sqrt (1 / (80 * n)) by
        rw [Real.sqrt_div (by norm_num), Real.sqrt_one, Real.sqrt_mul (by norm_num)]]
      exact Real.sqrt_le_sqrt hvlb
    have hmul := mul_lt_mul_of_pos_right hsmall (inv_pos.mpr hsn_pos)
    rw [show C_m * (Real.log n / Real.sqrt n) * (Real.sqrt n)⁻¹ = C_m * (Real.log n / n) by
      field_simp [hn_pos.ne', hsn_pos.ne']; rw [Real.sq_sqrt hn_pos.le],
      show 1 / (2 * Real.sqrt 80) * (Real.sqrt n)⁻¹ =
        (1 / 2) * (1 / (Real.sqrt 80 * Real.sqrt n)) by ring] at hmul
    linarith
  let π_n : (ℕ → ℝ) → (Fin n → ℝ) := fun ω i ↦ ω i.val
  have hπ_law : HasLaw π_n (Measure.pi fun _ : Fin n ↦ expMeasure 1) P₀ :=
    ((iIndepFun_infinitePi (P := fun _ : ℕ ↦ expMeasure 1)
      (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id)).precomp Fin.val_injective).hasLaw_pi
      fun i ↦ hexp_law i.val
  let A_n : Set (Fin n → ℝ) := {y | (sicVarVDecodedCount n c (1 / (α * n)) 0 y : ℝ) ≤ x₁ * n}
  have hA_meas : MeasurableSet A_n := measurableSet_le
    ((measurable_from_top (α := ℕ) (β := ℝ)).comp
      (measurable_sicVarVDecodedCount n c (1 / (α * n)) 0)) measurable_const
  rw [← hπ_law.measureReal_eq hA_meas]
  refine hp_lo.trans_le (measureReal_mono fun ω hω ↦ ?_)
  dsimp only [Set.mem_ofPred_eq, Set.mem_preimage, A_n] at hω ⊢
  have hv_pos : 0 < varV n α 0 ⟨j n, hjn⟩ :=
    (by positivity : 0 < 1 / (80 * (n : ℝ))).trans_le hvlb
  have hsn_v : 0 < Real.sqrt (varV n α 0 ⟨j n, hjn⟩) := Real.sqrt_pos.mpr hv_pos
  have hS_eq : S n ω =
      (sicVarV n (1 / (α * n)) 0 ⟨j n, hjn⟩ (π_n ω) - muV n α 0 ⟨j n, hjn⟩) /
        Real.sqrt (varV n α 0 ⟨j n, hjn⟩) := by
    simp only [S, w, dite_eq_left hn20, X, div_mul_eq_mul_div, ← Finset.sum_div]
    congr 1; simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
    rw [muV_def, integral_sicVarV, sicVarV_apply,
      ← Fin.sum_univ_eq_sum_range (fun k ↦ bCoeff (1 / (α * n)) 0 (j n) k * ω k) n,
      ← Fin.sum_univ_eq_sum_range (fun k ↦ bCoeff (1 / (α * n)) 0 (j n) k) n]
  rw [hS_eq, div_le_iff₀ hsn_v] at hω
  have hlt_c : sicVarV n (1 / (α * n)) 0 ⟨j n, hjn⟩ (π_n ω) < c := by linarith
  have hnot_up : ¬ (j n + 1 ≤ sicVarVDecodedCount n c (1 / (α * n)) 0 (π_n ω)) := fun hle ↦
    hlt_c.not_ge (((le_sicVarVDecodedCount_iff_of_le _ _ _ _ _ hjn).mp hle)
      ⟨j n, hjn⟩ (Nat.lt_succ_self _))
  have hle_j : sicVarVDecodedCount n c (1 / (α * n)) 0 (π_n ω) ≤ j n := by omega
  exact (by exact_mod_cast hle_j :
    (sicVarVDecodedCount n c (1 / (α * n)) 0 (π_n ω) : ℝ) ≤ j n).trans
    (Nat.floor_le (by positivity))

/-- Explicit standing-parameter counterexample on the critical tangency locus
($\alpha = \frac{3}{2} e^{-3/2}$, $\xi = 0$,
$\varepsilon = 1 - \exp(-(19 - 4 e^{3/2}) / 6) \in (0, 1)$):
`IsTangentLocalMin α ξ (outageConst ε)` holds, and neither
`meanDecodedSIC n c (1 / (α * n)) ξ / (sicThreshold α ξ c * n) → 1` nor
`sumRateSIC n c (1 / (α * n)) ξ → asymptoticSumRateSIC α ξ c` holds as $n \to \infty$. -/
theorem erratum_theorem3_tangent_local_min :
    let α : ℝ := (3 / 2) * Real.exp (-3 / 2)
    let ξ : ℝ := 0
    let ε : ℝ := 1 - Real.exp (-((19 - 4 * Real.exp (3 / 2)) / 6))
    let c : ℝ := outageConst ε
    0 < α ∧ ξ ∈ Set.Ico (0 : ℝ) 1 ∧ ε ∈ Set.Ioo (0 : ℝ) 1 ∧
      IsTangentLocalMin α ξ c ∧
      ¬ Tendsto (fun n : ℕ ↦ meanDecodedSIC n c (1 / (α * n)) ξ / (sicThreshold α ξ c * n))
          atTop (𝓝 1) ∧
      ¬ Tendsto (fun n : ℕ ↦ sumRateSIC n c (1 / (α * n)) ξ)
          atTop (𝓝 (asymptoticSumRateSIC α ξ c)) := by
  intro α ξ ε c
  obtain ⟨hα, hα_gt, hx₁_lt_q, hc_pos, hε, hout, hcrit, htan⟩ := tangent_witness_params
  have hξ : ξ ∈ Set.Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
  have hc : 0 < c := by dsimp [c]; rw [hout]; exact hc_pos
  set α₀ : ℝ := α
  set c₀ : ℝ := c
  have hα₀ : 0 < α₀ := hα
  let x₁ : ℝ := Real.exp (-3 / 2)
  have hx₁_pos : 0 < x₁ := Real.exp_pos _
  obtain ⟨_, hcrit2_lt⟩ := sicStrictThreshold_lt_exp_neg_one_lt_sicThreshold hα₀ hξ hc htan
  rw [sub_zero, div_one] at hcrit2_lt
  set ζ : ℝ := sicThreshold α₀ 0 c₀
  have hζ_mem : ζ ∈ Set.Ioo 0 1 := sicThreshold_mem_Ioo hα₀ hξ hc
  have hx₁_lt_ζ : x₁ < ζ := by
    have hβ : α₀ ∈ Set.Ioo 0 (Real.exp (-1)) := by
      have := (isTangentLocalMin_iff.mp htan).1; rwa [sub_zero, div_one] at this
    exact (Real.exp_lt_exp.mpr (by norm_num : (-3 / 2 : ℝ) < -1)).trans
      ((critX2_mem_Ioo hβ).1.trans hcrit2_lt)
  let p₀ : ℝ := cdf (gaussianReal 0 1) (-1)
  have hp₀_pos : 0 < p₀ := TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero (-1)
  let δ : ℝ := p₀ * (ζ - x₁) / 8
  have hδ_pos : 0 < δ := div_pos (mul_pos hp₀_pos (sub_pos.mpr hx₁_lt_ζ)) (by norm_num)
  have hev_lo := eventually_prob_sicDecoded_le_of_tangent hα_gt hx₁_pos hx₁_lt_q hcrit htan
  have hev_hi := (tendsto_order.mp (tendsto_prob_sicDecodedCount_gt_of_sicThreshold_lt hα₀ hξ hc
    (show ζ < ζ + δ by linarith))).2 δ hδ_pos
  have hev_mean_ub : ∀ᶠ n : ℕ in atTop, meanDecodedSIC n c₀ (1 / (α₀ * n)) 0 / n ≤ ζ - 2 * δ := by
    filter_upwards [eventually_ge_atTop 1, hev_lo, hev_hi] with n hn1 hp_lo hp_hi
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hγ_pos : 0 < 1 / (α₀ * n) := by positivity
    have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
    set P_n : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ expMeasure 1
    have _ : IsProbabilityMeasure P_n := by dsimp [P_n]; infer_instance
    let A_n : Set (Fin n → ℝ) :=
      {y | (sicVarVDecodedCount n c₀ (1 / (α₀ * n)) 0 y : ℝ) ≤ x₁ * n}
    let B_n : Set (Fin n → ℝ) :=
      {y | (ζ + δ) * n < (sicVarVDecodedCount n c₀ (1 / (α₀ * n)) 0 y : ℝ)}
    have hA_meas : MeasurableSet A_n := measurableSet_le
      ((measurable_from_top (α := ℕ) (β := ℝ)).comp
        (measurable_sicVarVDecodedCount n c₀ (1 / (α₀ * n)) 0)) measurable_const
    have hB_meas : MeasurableSet B_n := measurableSet_lt measurable_const
      ((measurable_from_top (α := ℕ) (β := ℝ)).comp
        (measurable_sicVarVDecodedCount n c₀ (1 / (α₀ * n)) 0))
    have hB_prob : P_n.real B_n < δ := by
      have hmap := measureReal_sicDecodedCount_eq_sicVarVDecodedCount (n := n) hc hγ_pos le_rfl
        {k : ℕ | (ζ + δ) * n < (k : ℝ)}
      dsimp only [Set.mem_ofPred_eq] at hmap; rwa [← hmap]
    let Z : (Fin n → ℝ) → ℝ := fun y ↦ (sicVarVDecodedCount n c₀ (1 / (α₀ * n)) 0 y : ℝ) / n
    have hZ_meas : Measurable Z :=
      ((measurable_from_top (α := ℕ) (β := ℝ)).comp
        (measurable_sicVarVDecodedCount n c₀ (1 / (α₀ * n)) 0)).div_const (n : ℝ)
    have hZ_int : Integrable Z P_n := Integrable.of_bound hZ_meas.aestronglyMeasurable 1
      (ae_of_all P_n fun y ↦ by
        have hnn : 0 ≤ Z y := by dsimp [Z]; positivity
        have hle1 : Z y ≤ 1 := (div_le_one hn_pos).mpr
          (by exact_mod_cast sicVarVDecodedCount_le n c₀ (1 / (α₀ * n)) 0 y)
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]; exact hle1)
    have hpt : ∀ y, Z y ≤ (ζ + δ) - (ζ - x₁) * A_n.indicator 1 y + B_n.indicator 1 y := fun y ↦ by
      by_cases hyA : y ∈ A_n
      · have hyB : y ∉ B_n := fun hB ↦ by
          dsimp only [Set.mem_ofPred_eq, A_n, B_n] at hyA hB; nlinarith [hx₁_lt_ζ, hδ_pos]
        rw [Set.indicator_of_mem hyA, Set.indicator_of_notMem hyB, Pi.one_apply]
        linarith [(div_le_iff₀ hn_pos).mpr hyA]
      · rw [Set.indicator_of_notMem hyA, mul_zero, sub_zero]
        by_cases hyB : y ∈ B_n
        · rw [Set.indicator_of_mem hyB, Pi.one_apply]
          have hle1 : Z y ≤ 1 := (div_le_one hn_pos).mpr
            (by exact_mod_cast sicVarVDecodedCount_le n c₀ (1 / (α₀ * n)) 0 y)
          linarith [hζ_mem.1, hδ_pos]
        · rw [Set.indicator_of_notMem hyB, add_zero]
          exact (div_le_iff₀ hn_pos).mpr (not_lt.mp hyB)
    have hintA : Integrable (A_n.indicator (1 : (Fin n → ℝ) → ℝ)) P_n :=
      (integrable_const (1 : ℝ)).indicator hA_meas
    have hintB : Integrable (B_n.indicator (1 : (Fin n → ℝ) → ℝ)) P_n :=
      (integrable_const (1 : ℝ)).indicator hB_meas
    have hint1 : Integrable (fun y ↦ (ζ + δ) - (ζ - x₁) * A_n.indicator 1 y) P_n :=
      (integrable_const (ζ + δ)).sub (hintA.const_mul (ζ - x₁))
    rw [meanDecodedSIC_eq_integral_sicVarVDecodedCount hc hγ_pos le_rfl, ← integral_div]
    calc ∫ y, Z y ∂P_n
        ≤ ∫ y, ((ζ + δ) - (ζ - x₁) * A_n.indicator 1 y + B_n.indicator 1 y) ∂P_n :=
          integral_mono hZ_int (hint1.add hintB) hpt
      _ = (ζ + δ) - (ζ - x₁) * P_n.real A_n + P_n.real B_n := by
          rw [integral_add (f := fun y ↦ (ζ + δ) - (ζ - x₁) * A_n.indicator 1 y)
              (g := B_n.indicator 1) hint1 hintB,
            integral_sub (f := fun _ ↦ ζ + δ) (g := fun y ↦ (ζ - x₁) * A_n.indicator 1 y)
              (integrable_const (ζ + δ)) (hintA.const_mul (ζ - x₁)),
            integral_const, probReal_univ, smul_eq_mul, one_mul,
            integral_const_mul, integral_indicator_one hA_meas, integral_indicator_one hB_meas]
      _ ≤ ζ - 2 * δ := by
          have hmulA : (ζ - x₁) * (p₀ / 2) < (ζ - x₁) * P_n.real A_n :=
            mul_lt_mul_of_pos_left hp_lo (sub_pos.mpr hx₁_lt_ζ)
          have h4δ : (ζ - x₁) * (p₀ / 2) = 4 * δ := by dsimp [δ]; ring
          linarith
  have hnot_mean_nat : ¬ Tendsto (fun n : ℕ ↦ meanDecodedSIC n c₀ (1 / (α₀ * n)) 0 / n)
      atTop (𝓝 ζ) := fun htend ↦ by linarith [le_of_tendsto htend hev_mean_ub]
  have hnot_div_mul :
      ¬ Tendsto (fun n : ℕ ↦ meanDecodedSIC n c₀ (1 / (α₀ * n)) 0 / (ζ * n)) atTop (𝓝 1) :=
    fun htend ↦ hnot_mean_nat <| by
      have hm := htend.const_mul ζ; rw [mul_one] at hm
      refine hm.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn1
      field_simp [hζ_mem.1.ne', (Nat.cast_ne_zero.mpr (by omega) : (n : ℝ) ≠ 0)]
  have hnot_sumrate :
      ¬ Tendsto (fun n : ℕ ↦ sumRateSIC n c₀ (1 / (α₀ * n)) 0)
          atTop (𝓝 (asymptoticSumRateSIC α₀ 0 c₀)) := fun htend ↦ hnot_mean_nat <| by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hspec := tendsto_nat_mul_spectralEfficiency hα₀
    have hq := htend.div hspec (one_div_ne_zero (mul_ne_zero hα₀.ne' hlog2_pos.ne'))
    rw [asymptoticSumRateSIC_def, show ζ / (α₀ * Real.log 2) / (1 / (α₀ * Real.log 2)) = ζ by
      field_simp [hα₀.ne', hlog2_pos.ne']] at hq
    refine hq.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hse_pos : 0 < spectralEfficiency (1 / (α₀ * n)) := spectralEfficiency_pos (by positivity)
    dsimp only [Pi.div_apply]
    rw [sumRateSIC_def]; field_simp [hn_pos.ne', hse_pos.ne']
  exact ⟨hα, hξ, hε, htan, hnot_div_mul, hnot_sumrate⟩

end TangencyCounterexample

end Papers.arxiv_2405_12937
