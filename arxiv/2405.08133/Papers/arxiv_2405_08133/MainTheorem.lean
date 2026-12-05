module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Torin Greenwood, Tristan Larson,
   "Asymptotics of bivariate algebraico-logarithmic generating functions", arXiv:2405.08133,
   https://arxiv.org/abs/2405.08133. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_08133.BivariateTransfer

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Main Bivariate Algebraico-Logarithmic Asymptotics (`thm:logH` and `lem:Product`)

Main asymptotic theorems of `arXiv:2405.08133` under standard Lean axioms: `thm:logH` (uniform,
finite-series, `tsum`, leading-term, and real-parameter forms), the `α = 0, β ≥ 1` logarithmic
corollary (including `-branchLogH` pole rewriting), and `lem:Product` (the `K * L * N`
factorization and product-integral asymptotic equivalences).

## Main declarations

- `SmoothMinimalCritical.mainTerm_ne_zero`: nonvanishing of `mainTerm` for `2 ≤ r` and `α ∉ -ℕ`.
- `SmoothMinimalCritical.thm_logH_uniform`, `SmoothMinimalCritical.thm_logH_isEquivalent`,
  `SmoothMinimalCritical.thm_logH_tsum_isEquivalent`,
  `SmoothMinimalCritical.thm_logH_leading_isEquivalent`, `SmoothMinimalCritical.thm_logH_real`:
  uniform and asymptotic forms of `\label{thm:logH}`.
- `SmoothMinimalCritical.thm_logH_alpha_zero_uniform`,
  `SmoothMinimalCritical.thm_logH_alpha_zero_isEquivalent`,
  `SmoothMinimalCritical.bivarCoeff_neg_branchLogH_pow_isEquivalent`,
  `SmoothMinimalCritical.bivarCoeff_neg_branchLogH_isEquivalent`: the `α = 0, β ≥ 1` corollary.
- `SmoothMinimalCritical.lem_vInt`: `SmoothMinimalCritical` specialization of `\label{lem:vInt}`.
- `SmoothMinimalCritical.product_integrand_eq_mul_KLN`,
  `SmoothMinimalCritical.lem_product_isEquivalent`,
  `SmoothMinimalCritical.lem_product_alpha_zero_isEquivalent`: algebraic factorization and
  product-integral asymptotics from `\label{lem:Product}`.

## Source correspondence

- `\label{thm:logH}` (`FPSAC-Logarithmic-arXiv.tex`, lines 111–124): `thm_logH_uniform`,
  `thm_logH_isEquivalent`, `thm_logH_tsum_isEquivalent`, `thm_logH_leading_isEquivalent`,
  `thm_logH_real`.
- `α = 0, β ≥ 1` Corollary (`FPSAC-Logarithmic-arXiv.tex`, lines 126–132):
  `thm_logH_alpha_zero_uniform`, `thm_logH_alpha_zero_isEquivalent`,
  `bivarCoeff_neg_branchLogH_pow_isEquivalent`, `bivarCoeff_neg_branchLogH_isEquivalent`.
- `\label{lem:vInt}` (`FPSAC-Logarithmic-arXiv.tex`, lines 307–311):
  `SmoothMinimalCritical.lem_vInt`.
- `\label{lem:Product}` (`FPSAC-Logarithmic-arXiv.tex`, lines 258–265 and 272–282):
  `product_integrand_eq_mul_KLN`, `lem_product_isEquivalent`, `lem_product_alpha_zero_isEquivalent`.

## Formalization Notes

- In `\label{thm:logH}` (`FPSAC-Logarithmic-arXiv.tex`, lines 111–112), assuming non-negative Taylor
  coefficients for `H` at `(0, 0)` while `H(p, q) = 0` for `p, q > 0` and `H_x(p, q) ≠ 0` is
  contradictory on a polydisc containing `(p, q)`; `SmoothMinimalCritical` replaces that condition
  with real-valuedness on real points, `0 < (H 0 0).re`, and strict minimality.
- In `\label{lem:Product}` (`FPSAC-Logarithmic-arXiv.tex`, line 261), `(v - 2)^2` is a typo for
  `(v - q)^2`; `changeVarX`, `product_integrand_eq_mul_KLN`, and `lem_product_isEquivalent` use
  the intended `(v - q)^2`.
-/

public section

namespace Papers.arxiv_2405_08133

open Asymptotics Complex Filter MeasureTheory Metric Set Topology
open scoped Nat

namespace SmoothMinimalCritical

variable {H : ℂ → ℂ → ℂ} {p q lam R₁ R₂ : ℝ}

/-! ### Shared real-positivity and logarithmic-limit helpers -/

private lemma log_natCast_ne_zero {r : ℕ} (hr : 2 ≤ r) : (Real.log (r : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.log_pos (by exact_mod_cast (by omega : 1 < r))).ne'

private lemma one_le_log_natCast_of_three_le {r : ℕ} (hr : 3 ≤ r) : 1 ≤ Real.log (r : ℝ) :=
  (Real.log_exp 1) ▸ Real.log_le_log (Real.exp_pos 1)
    (Real.exp_one_lt_d9.trans (by linarith [show (3 : ℝ) ≤ r by exact_mod_cast hr])).le

private lemma tendsto_finset_sum_inv_log_comp_zero {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (e : ι → ℕ) (he : ∀ i ∈ s, 1 ≤ e i) {r : ℕ → ℕ} (hr : Tendsto r atTop atTop) :
    Tendsto (fun k : ℕ ↦ ∑ i ∈ s, c i / (Real.log (r k : ℝ) : ℂ) ^ e i) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have hinv : Tendsto (fun k : ℕ ↦ ((Real.log (r k : ℝ)) ^ e a)⁻¹) atTop (𝓝 0) :=
      ((tendsto_pow_atTop (by have := he a (Finset.mem_insert_self a s); omega)).comp
        (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hr))).inv_tendsto_atTop
    have h1 : Tendsto (fun k : ℕ ↦ c a * (((Real.log (r k : ℝ) ^ e a)⁻¹ : ℝ) : ℂ))
        atTop (𝓝 (c a * ((0 : ℝ) : ℂ))) :=
      tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp hinv)
    rw [Complex.ofReal_zero, mul_zero] at h1
    simpa only [add_zero] using (h1.congr fun k ↦ by push_cast [div_eq_mul_inv]; rfl).add
      (ih fun i hi ↦ he i (Finset.mem_insert_of_mem hi))

private lemma isLittleO_of_rpow_bound {f L : ℕ → ℂ} {r : ℕ → ℕ} {C c δ : ℝ}
    (hc : 0 < c) (hδ : 0 < δ) (hr : Tendsto r atTop atTop)
    (hbd : ∀ᶠ k in atTop, ‖f k‖ ≤ C * (r k : ℝ) ^ (-δ) * (‖L k‖ / c)) :
    f =o[atTop] L := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have ht := (tendsto_const_nhds (x := C)).mul
    ((tendsto_rpow_neg_atTop hδ).comp (tendsto_natCast_atTop_atTop.comp hr))
  rw [mul_zero] at ht
  filter_upwards [hbd, ht.eventually (ge_mem_nhds (mul_pos hε hc))] with k hk hεk
  exact hk.trans <| (mul_le_mul_of_nonneg_right hεk
    (div_nonneg (norm_nonneg _) hc.le)).trans_eq (by field_simp [hc.ne'])

private lemma mul_two_pi_I_uInt {f g : ℕ → ℂ} {r : ℕ → ℕ}
    (hfg : (fun n ↦ (2 * Real.pi * Complex.I)⁻¹ * f n) ~[atTop] g) (hr : Tendsto r atTop atTop) :
    (fun k ↦ f (r k)) ~[atTop] fun k ↦ (2 * Real.pi * Complex.I) * g (r k) :=
  ((Asymptotics.IsEquivalent.refl (u := fun _ : ℕ ↦ 2 * Real.pi * Complex.I)
    (l := atTop)).mul (hfg.comp_tendsto hr)).congr_left (Filter.Eventually.of_forall fun k ↦ by
      dsimp only [Pi.mul_apply, Function.comp_def]
      rw [← mul_assoc, mul_inv_cancel₀ Complex.two_pi_I_ne_zero, one_mul])

private lemma saddle_pos_params (h : SmoothMinimalCritical H p q lam R₁ R₂) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a = 2 * Real.pi * b ∧
      -(q : ℂ) ^ 2 * saddleM H p q lam = (b : ℂ) ∧
      -2 * (Real.pi : ℂ) * (q : ℂ) ^ 2 * saddleM H p q lam = (a : ℂ) ∧
      Complex.sqrt (-2 * (Real.pi : ℂ) * (q : ℂ) ^ 2 * saddleM H p q lam) =
        ((Real.sqrt a : ℝ) : ℂ) ∧
      (∀ r : ℕ, 1 ≤ r →
        Complex.sqrt (-2 * (Real.pi : ℂ) * (q : ℂ) ^ 2 * saddleM H p q lam * (r : ℂ)) =
          ((Real.sqrt a : ℝ) : ℂ) * ((Real.sqrt (r : ℝ) : ℝ) : ℂ)) := by
  have hM := h.neg_q_sq_mul_saddleM_pos
  let b : ℝ := (-((q : ℂ) ^ 2) * saddleM H p q lam).re
  have hb_eq : -(q : ℂ) ^ 2 * saddleM H p q lam = (b : ℂ) := Complex.ext rfl hM.2
  have ha_pos : 0 < 2 * Real.pi * b := mul_pos Real.two_pi_pos hM.1
  have ha_eq : -2 * (Real.pi : ℂ) * (q : ℂ) ^ 2 * saddleM H p q lam =
      ((2 * Real.pi * b : ℝ) : ℂ) := by
    rw [show -2 * (Real.pi : ℂ) * (q : ℂ) ^ 2 * saddleM H p q lam =
      2 * (Real.pi : ℂ) * (-((q : ℂ) ^ 2) * saddleM H p q lam) by ring, hb_eq]; push_cast; ring
  refine ⟨2 * Real.pi * b, b, ha_pos, hM.1, rfl, hb_eq, ha_eq, ?_, fun r _ ↦ ?_⟩
  · rw [ha_eq, Complex.sqrt_of_nonneg (zero_le_real.mpr ha_pos.le), Complex.ofReal_re]
  · rw [ha_eq, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.sqrt_of_nonneg
      (zero_le_real.mpr (mul_nonneg ha_pos.le (Nat.cast_nonneg r))), Complex.ofReal_re,
      Real.sqrt_mul ha_pos.le, Complex.ofReal_mul]

private lemma sqrt_neg_two_pi_q_sq_saddleM_mul_r_eq (h : SmoothMinimalCritical H p q lam R₁ R₂)
    {r : ℕ} (hr : 1 ≤ r) :
    (r : ℂ)⁻¹ /
        Complex.sqrt (-2 * (Real.pi : ℂ) * (q : ℂ) ^ 2 * saddleM H p q lam * (r : ℂ)) =
      (r : ℂ) ^ (-(3 : ℂ) / 2) /
        Complex.sqrt (-2 * (Real.pi : ℂ) * (q : ℂ) ^ 2 * saddleM H p q lam) := by
  obtain ⟨a, -, ha_pos, -, -, -, -, hsq0, hsqr⟩ := saddle_pos_params h
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hrc : (r : ℂ) ^ (-(3 : ℂ) / 2) = (((r : ℝ)⁻¹ * (Real.sqrt (r : ℝ))⁻¹ : ℝ) : ℂ) := by
    rw [show (-(3 : ℂ) / 2) = ((-(3 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_natCast r, ← Complex.ofReal_cpow hr_pos.le, Real.sqrt_eq_rpow,
      ← Real.rpow_neg_one, ← Real.rpow_neg hr_pos.le, ← Real.rpow_add hr_pos]
    congr 2; norm_num
  rw [hsqr r hr, hsq0, hrc]; push_cast
  field_simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ha_pos).ne',
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hr_pos).ne',
    (Nat.cast_ne_zero.mpr (by omega) : (r : ℂ) ≠ 0)]

private lemma two_pi_I_mul_vSaddle_prefactor (h : SmoothMinimalCritical H p q lam R₁ R₂)
    {r : ℕ} (hr : 1 ≤ r) :
    (2 * (Real.pi : ℂ) * Complex.I) * (Complex.I * Complex.sqrt (2 * (Real.pi : ℂ) /
        (-(q : ℂ) ^ 2 * saddleM H p q lam * (r : ℂ)))) =
      (2 * (Real.pi : ℂ) * Complex.I) ^ 2 /
        Complex.sqrt (-2 * (Real.pi : ℂ) * (q : ℂ) ^ 2 * saddleM H p q lam * (r : ℂ)) := by
  obtain ⟨a, b, ha_pos, hb_pos, ha_b, hb_eq, -, -, hsqr⟩ := saddle_pos_params h
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hsq_lhs : Complex.sqrt (2 * (Real.pi : ℂ) /
      (-(q : ℂ) ^ 2 * saddleM H p q lam * (r : ℂ))) =
      ((Real.sqrt (2 * Real.pi / (b * (r : ℝ))) : ℝ) : ℂ) := by
    rw [hb_eq, show 2 * (Real.pi : ℂ) / ((b : ℂ) * (r : ℂ)) =
        ((2 * Real.pi / (b * (r : ℝ)) : ℝ) : ℂ) by push_cast; ring,
      Complex.sqrt_of_nonneg (zero_le_real.mpr (by positivity [Real.pi_pos])), Complex.ofReal_re]
  have hprodC : ((Real.sqrt (2 * Real.pi / (b * (r : ℝ))) : ℝ) : ℂ) *
      ((Real.sqrt a : ℝ) : ℂ) * ((Real.sqrt (r : ℝ) : ℝ) : ℂ) = 2 * (Real.pi : ℂ) := by
    have hprod : Real.sqrt (2 * Real.pi / (b * (r : ℝ))) * Real.sqrt a * Real.sqrt (r : ℝ) =
        2 * Real.pi := by
      rw [mul_assoc, ha_b, ← Real.sqrt_mul (mul_pos Real.two_pi_pos hb_pos).le (r : ℝ),
        ← Real.sqrt_mul (div_nonneg Real.two_pi_pos.le (mul_pos hb_pos hr_pos).le),
        show (2 * Real.pi / (b * (r : ℝ))) * (2 * Real.pi * b * (r : ℝ)) =
          (2 * Real.pi) ^ 2 by field_simp [hb_pos.ne', hr_pos.ne'],
        Real.sqrt_sq Real.two_pi_pos.le]
    exact_mod_cast hprod
  rw [hsq_lhs, hsqr r hr, eq_div_iff (mul_ne_zero
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ha_pos).ne')
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hr_pos).ne'))]
  calc (2 * (Real.pi : ℂ) * Complex.I) *
        (Complex.I * ((Real.sqrt (2 * Real.pi / (b * (r : ℝ))) : ℝ) : ℂ)) *
        (((Real.sqrt a : ℝ) : ℂ) * ((Real.sqrt (r : ℝ) : ℝ) : ℂ))
      = 2 * (Real.pi : ℂ) * Complex.I ^ 2 *
          (((Real.sqrt (2 * Real.pi / (b * (r : ℝ))) : ℝ) : ℂ) *
            ((Real.sqrt a : ℝ) : ℂ) * ((Real.sqrt (r : ℝ) : ℝ) : ℂ)) := by ring
    _ = _ := by rw [Complex.I_sq, hprodC, mul_pow, Complex.I_sq]; ring

/-! ### `thm:logH`: Uniform and asymptotic forms -/

private lemma neg_p_mul_partialX_cpow_ne_zero (h : SmoothMinimalCritical H p q lam R₁ R₂)
    (α : ℂ) : (-(p : ℂ) * partialX H p q) ^ (-α) ≠ 0 :=
  Complex.cpow_ne_zero_iff.mpr <| Or.inl fun h0 ↦
    by have := h.neg_p_mul_partialX_pos.1; rw [h0] at this; exact this.false

/-- Nonvanishing of `mainTerm` for `2 ≤ r` and `α ∉ -ℕ`. -/
theorem mainTerm_ne_zero (h : SmoothMinimalCritical H p q lam R₁ R₂)
    {α : ℂ} (hα : ∀ n : ℕ, α ≠ -(n : ℂ)) (β : ℕ) {r : ℕ} (hr : 2 ≤ r) (s : ℕ) :
    mainTerm H p q lam α β r s ≠ 0 := by
  obtain ⟨a, -, ha_pos, -, -, -, -, -, hsqr⟩ := saddle_pos_params h
  have hsq_ne :
      Complex.sqrt (-2 * (Real.pi : ℂ) * (q : ℂ) ^ 2 * saddleM H p q lam * (r : ℂ)) ≠ 0 := by
    rw [hsqr r (by omega)]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ha_pos).ne')
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < r)).ne')
  rw [mainTerm_apply]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (div_ne_zero (mul_ne_zero (mul_ne_zero
    (pow_ne_zero β (neg_ne_zero.mpr one_ne_zero)) (neg_p_mul_partialX_cpow_ne_zero h α))
    (Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr (by omega)))))
    (mul_ne_zero (Complex.Gamma_ne_zero hα) hsq_ne))
    (zpow_ne_zero _ (Complex.ofReal_ne_zero.mpr h.p_pos.ne')))
    (zpow_ne_zero _ (Complex.ofReal_ne_zero.mpr h.q_pos.ne')))
    (pow_ne_zero β (log_natCast_ne_zero hr))

/-- **Theorem `thm:logH` (`arXiv:2405.08133`, lines 111–124)**: uniform quantitative asymptotic
estimate with explicit `O(p^{-r} q^{-s} r^{Re(α) - 2 + δ_e})` error for `|r - λ s| ≤ B`. -/
theorem thm_logH_uniform
    {H : ℂ → ℂ → ℂ} {p q lam R₁ R₂ B δ_e : ℝ}
    (h : SmoothMinimalCritical H p q lam R₁ R₂)
    {α : ℂ} (hα : ∀ n : ℕ, α ≠ -(n : ℂ)) (β : ℕ) (hB : 0 ≤ B) (hδ_e : 0 < δ_e) :
    ∃ C > 0, ∃ r₀ : ℕ, 2 ≤ r₀ ∧
      ∀ (r s : ℕ), r₀ ≤ r → |(r : ℝ) - lam * (s : ℝ)| ≤ B →
        ‖bivarCoeff (logHIntegrand H α β) r s -
          mainTerm H p q lam α β r s *
            (1 + ∑ j ∈ Finset.Ico 1 (β + 1),
              errCoeff H p q α β j / (Real.log (r : ℝ) : ℂ) ^ j)‖ ≤
          C * (p : ℝ) ^ (-(r : ℤ)) * (q : ℝ) ^ (-(s : ℤ)) * (r : ℝ) ^ (α.re - 2 + δ_e) := by
  obtain ⟨C, hC_pos, r₀, hr₀, hbd⟩ := h.bivarCoeff_logHIntegrand_asymptotic α β hB hδ_e
  refine ⟨C, hC_pos, r₀, hr₀, fun r s hr hrs ↦ ?_⟩
  have hΓ : Complex.Gamma α ≠ 0 := Complex.Gamma_ne_zero hα
  have hsum : ∑ j ∈ Finset.range (β + 1),
      errCoeffDivGamma H p q α β j / (Real.log (r : ℝ) : ℂ) ^ j = (Complex.Gamma α)⁻¹ *
        (1 + ∑ j ∈ Finset.Ico 1 (β + 1), errCoeff H p q α β j / (Real.log (r : ℝ) : ℂ) ^ j) := by
    have herr_div : ∀ j : ℕ,
        errCoeffDivGamma H p q α β j = (Complex.Gamma α)⁻¹ * errCoeff H p q α β j := fun j ↦ by
      rw [errCoeff_eq_gamma_mul_errCoeffDivGamma, inv_mul_cancel_left₀ hΓ]
    simp_rw [herr_div, div_eq_mul_inv, mul_assoc, ← Finset.mul_sum]; congr 1
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos β),
      errCoeff_zero H p q hΓ β, pow_zero, inv_one, mul_one]
  rw [show mainTerm H p q lam α β r s *
      (1 + ∑ j ∈ Finset.Ico 1 (β + 1), errCoeff H p q α β j / (Real.log (r : ℝ) : ℂ) ^ j) =
      (-1 : ℂ) ^ β * (-(p : ℂ) * partialX H p q) ^ (-α) * (r : ℂ) ^ (α - 1) /
        Complex.sqrt (-2 * (Real.pi : ℂ) * (q : ℂ) ^ 2 * saddleM H p q lam * (r : ℂ)) *
        (p : ℂ) ^ (-(r : ℤ)) * (q : ℂ) ^ (-(s : ℤ)) * (Real.log (r : ℝ) : ℂ) ^ β *
        ∑ j ∈ Finset.range (β + 1), errCoeffDivGamma H p q α β j / (Real.log (r : ℝ) : ℂ) ^ j by
      rw [hsum, mainTerm_apply, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring]
  exact hbd r s hr hrs

private lemma thm_logH_series_isEquivalent_leading
    (h : SmoothMinimalCritical H p q lam R₁ R₂)
    {α : ℂ} (hα : ∀ n : ℕ, α ≠ -(n : ℂ)) (β : ℕ) {r s : ℕ → ℕ}
    (hr : Tendsto r atTop atTop) :
    (fun k ↦ mainTerm H p q lam α β (r k) (s k) *
        (1 + ∑ j ∈ Finset.Ico 1 (β + 1),
          errCoeff H p q α β j / (Real.log (r k : ℝ) : ℂ) ^ j)) ~[atTop]
      fun k ↦ mainTerm H p q lam α β (r k) (s k) := by
  have hlim : Tendsto (fun k ↦ (1 : ℂ) + ∑ j ∈ Finset.Ico 1 (β + 1),
      errCoeff H p q α β j / (Real.log (r k : ℝ) : ℂ) ^ j) atTop (𝓝 1) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℂ))).add
      (tendsto_finset_sum_inv_log_comp_zero _ _ _ (fun j hj ↦ (Finset.mem_Ico.mp hj).1) hr)
  refine Asymptotics.isEquivalent_of_tendsto_one (hlim.congr' ?_)
  filter_upwards [hr.eventually (eventually_ge_atTop 2)] with k hk
  rw [Pi.div_apply, mul_div_cancel_left₀ _ (h.mainTerm_ne_zero hα β hk (s k))]

/-- **Theorem `thm:logH` (`arXiv:2405.08133`, lines 111–124)**: leading-term asymptotic
equivalence. -/
theorem thm_logH_leading_isEquivalent
    {H : ℂ → ℂ → ℂ} {p q lam R₁ R₂ B : ℝ}
    (h : SmoothMinimalCritical H p q lam R₁ R₂)
    {α : ℂ} (hα : ∀ n : ℕ, α ≠ -(n : ℂ)) (β : ℕ) {r s : ℕ → ℕ}
    (hr : Tendsto r atTop atTop)
    (hray : ∀ᶠ k in atTop, |(r k : ℝ) - lam * (s k : ℝ)| ≤ B) :
    (fun k ↦ bivarCoeff (logHIntegrand H α β) (r k) (s k)) ~[atTop]
      fun k ↦ mainTerm H p q lam α β (r k) (s k) := by
  have hB : 0 ≤ B := let ⟨_, hk⟩ := hray.exists; (abs_nonneg _).trans hk
  obtain ⟨C, _, r₀, _, hbd⟩ := h.thm_logH_uniform hα β hB (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨a, -, ha_pos, -, -, -, -, -, hsqr⟩ := saddle_pos_params h
  let c_main : ℝ := ‖(-(p : ℂ) * partialX H p q) ^ (-α)‖ / (‖Complex.Gamma α‖ * Real.sqrt a)
  have hc_pos : 0 < c_main := div_pos (norm_pos_iff.mpr (neg_p_mul_partialX_cpow_ne_zero h α))
    (mul_pos (norm_pos_iff.mpr (Complex.Gamma_ne_zero hα)) (Real.sqrt_pos.mpr ha_pos))
  let M : ℕ → ℂ := fun k ↦ mainTerm H p q lam α β (r k) (s k)
  let S : ℕ → ℂ := fun k ↦ M k *
    (1 + ∑ j ∈ Finset.Ico 1 (β + 1), errCoeff H p q α β j / (Real.log (r k : ℝ) : ℂ) ^ j)
  have herr_o : (fun k ↦ bivarCoeff (logHIntegrand H α β) (r k) (s k) - S k) =o[atTop] M := by
    refine isLittleO_of_rpow_bound (C := C) hc_pos (by norm_num : (0 : ℝ) < 1 / 4) hr ?_
    filter_upwards [hr.eventually (eventually_ge_atTop (max 3 r₀)), hray] with k hkr hks
    have hk3 : 3 ≤ r k := (le_max_left _ _).trans hkr
    have hrk_pos : (0 : ℝ) < (r k : ℝ) := by positivity
    have hlog_ge1 : 1 ≤ Real.log (r k : ℝ) := one_le_log_natCast_of_three_le hk3
    have hM_norm : ‖M k‖ = c_main * (p : ℝ) ^ (-(r k : ℤ)) * (q : ℝ) ^ (-(s k : ℤ)) *
        (r k : ℝ) ^ (α.re - 3 / 2) * (Real.log (r k : ℝ)) ^ β := by
      have hnorm_r : ‖(r k : ℂ) ^ (α - 1)‖ = (r k : ℝ) ^ (α.re - 1) := by
        simpa only [Complex.ofReal_natCast, Complex.sub_re, Complex.one_re] using
          Complex.norm_cpow_eq_rpow_re_of_pos hrk_pos (α - 1)
      dsimp only [M, c_main]; rw [mainTerm_apply, hsqr (r k) (by omega)]
      simp only [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, one_mul, hnorm_r,
        norm_zpow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.norm_of_nonneg h.p_pos.le, Real.norm_of_nonneg h.q_pos.le,
        Real.norm_of_nonneg (by linarith : 0 ≤ Real.log (r k : ℝ))]
      rw [← show (r k : ℝ) ^ (α.re - 1) / Real.sqrt (r k : ℝ) = (r k : ℝ) ^ (α.re - 3 / 2) by
        rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg hrk_pos.le,
          ← Real.rpow_add hrk_pos]; congr 1; ring]; ring
    have hM_low : (p : ℝ) ^ (-(r k : ℤ)) * (q : ℝ) ^ (-(s k : ℤ)) *
        (r k : ℝ) ^ (α.re - 3 / 2) ≤ ‖M k‖ / c_main := (le_div_iff₀ hc_pos).mpr <| by
      rw [mul_comm _ c_main, ← mul_assoc, ← mul_assoc, hM_norm]
      exact le_mul_of_one_le_right (by positivity [h.p_pos, h.q_pos]) (one_le_pow₀ hlog_ge1)
    have h_exp : (r k : ℝ) ^ (α.re - 2 + 1 / 4) =
        (r k : ℝ) ^ (-(1 / 4 : ℝ)) * (r k : ℝ) ^ (α.re - 3 / 2) := by
      rw [← Real.rpow_add hrk_pos]; congr 1; ring
    refine (hbd (r k) (s k) ((le_max_right _ _).trans hkr) hks).trans ?_
    rw [h_exp, show C * (p : ℝ) ^ (-(r k : ℤ)) * (q : ℝ) ^ (-(s k : ℤ)) *
        ((r k : ℝ) ^ (-(1 / 4 : ℝ)) * (r k : ℝ) ^ (α.re - 3 / 2)) =
      (C * (r k : ℝ) ^ (-(1 / 4 : ℝ))) *
        ((p : ℝ) ^ (-(r k : ℤ)) * (q : ℝ) ^ (-(s k : ℤ)) * (r k : ℝ) ^ (α.re - 3 / 2)) by ring]
    exact mul_le_mul_of_nonneg_left hM_low (by positivity)
  exact ((thm_logH_series_isEquivalent_leading h hα β hr).add_isLittleO herr_o).congr_left
    (Filter.Eventually.of_forall fun k ↦ by simp [S, M])

/-- **Theorem `thm:logH` (`arXiv:2405.08133`, lines 111–124)**: asymptotic equivalence with the
finite logarithmic expansion `1 + ∑_{j=1}^β \mathcal{E}_j / log^j r`. -/
theorem thm_logH_isEquivalent
    {H : ℂ → ℂ → ℂ} {p q lam R₁ R₂ B : ℝ}
    (h : SmoothMinimalCritical H p q lam R₁ R₂)
    {α : ℂ} (hα : ∀ n : ℕ, α ≠ -(n : ℂ)) (β : ℕ) {r s : ℕ → ℕ}
    (hr : Tendsto r atTop atTop) (hray : ∀ᶠ k in atTop, |(r k : ℝ) - lam * (s k : ℝ)| ≤ B) :
    (fun k ↦ bivarCoeff (logHIntegrand H α β) (r k) (s k)) ~[atTop]
      fun k ↦ mainTerm H p q lam α β (r k) (s k) *
        (1 + ∑ j ∈ Finset.Ico 1 (β + 1), errCoeff H p q α β j / (Real.log (r k : ℝ) : ℂ) ^ j) :=
  (h.thm_logH_leading_isEquivalent hα β hr hray).trans
    (thm_logH_series_isEquivalent_leading h hα β hr).symm

/-- **Theorem `thm:logH` (`arXiv:2405.08133`, lines 111–124)**: verbatim `tsum` form matching
`1 + ∑_{j ≥ 1} \mathcal{E}_j / log^j r`. -/
theorem thm_logH_tsum_isEquivalent
    {H : ℂ → ℂ → ℂ} {p q lam R₁ R₂ B : ℝ}
    (h : SmoothMinimalCritical H p q lam R₁ R₂)
    {α : ℂ} (hα : ∀ n : ℕ, α ≠ -(n : ℂ)) (β : ℕ) {r s : ℕ → ℕ}
    (hr : Tendsto r atTop atTop) (hray : ∀ᶠ k in atTop, |(r k : ℝ) - lam * (s k : ℝ)| ≤ B) :
    (fun k ↦ bivarCoeff (logHIntegrand H α β) (r k) (s k)) ~[atTop]
      fun k ↦ mainTerm H p q lam α β (r k) (s k) *
        (1 + ∑' j : ℕ, errCoeff H p q α β (j + 1) / (Real.log (r k : ℝ) : ℂ) ^ (j + 1)) := by
  refine (h.thm_logH_isEquivalent hα β hr hray).congr_right (Filter.Eventually.of_forall fun k ↦ ?_)
  dsimp only; congr 2
  rw [tsum_eq_sum (s := Finset.range β) fun j hj ↦ by
    rw [Finset.mem_range, not_lt] at hj
    rw [errCoeff_eq_zero_of_lt H p q α (by omega), zero_div],
    Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [add_comm 1 j]

/-- **Theorem `thm:logH` for real exponent `α ∈ ℝ \ -ℕ`** (`arXiv:2405.08133`, line 118). -/
theorem thm_logH_real
    {H : ℂ → ℂ → ℂ} {p q lam R₁ R₂ B : ℝ}
    (h : SmoothMinimalCritical H p q lam R₁ R₂)
    {α : ℝ} (hα : ∀ n : ℕ, α ≠ -(n : ℝ)) (β : ℕ) {r s : ℕ → ℕ}
    (hr : Tendsto r atTop atTop) (hray : ∀ᶠ k in atTop, |(r k : ℝ) - lam * (s k : ℝ)| ≤ B) :
    (fun k ↦ bivarCoeff (logHIntegrand H (α : ℂ) β) (r k) (s k)) ~[atTop]
      fun k ↦ mainTerm H p q lam (α : ℂ) β (r k) (s k) *
        (1 + ∑' j : ℕ,
          errCoeff H p q (α : ℂ) β (j + 1) / (Real.log (r k : ℝ) : ℂ) ^ (j + 1)) :=
  h.thm_logH_tsum_isEquivalent (fun n heq ↦ hα n (Complex.ofReal_injective (by simpa using heq)))
    β hr hray

/-! ### The `α = 0, β ≥ 1` corollary and `-branchLogH` specialization -/

/-- Uniform quantitative asymptotic bound at `α = 0`, where `1 / Γ(0) = 0` cancels `j = 0`. -/
theorem thm_logH_alpha_zero_uniform
    {H : ℂ → ℂ → ℂ} {p q lam R₁ R₂ B δ_e : ℝ}
    (h : SmoothMinimalCritical H p q lam R₁ R₂)
    (β : ℕ) (hB : 0 ≤ B) (hδ_e : 0 < δ_e) :
    ∃ C > 0, ∃ r₀ : ℕ, 2 ≤ r₀ ∧
      ∀ (r s : ℕ), r₀ ≤ r → |(r : ℝ) - lam * (s : ℝ)| ≤ B →
        ‖bivarCoeff (logHIntegrand H 0 β) r s -
          (-1 : ℂ) ^ β * (r : ℂ)⁻¹ /
            Complex.sqrt
              (-2 * (Real.pi : ℂ) * (q : ℂ) ^ 2 * saddleM H p q lam * (r : ℂ)) *
            (p : ℂ) ^ (-(r : ℤ)) * (q : ℂ) ^ (-(s : ℤ)) * (Real.log (r : ℝ) : ℂ) ^ β *
            ∑ j ∈ Finset.Ico 1 (β + 1),
              errCoeffDivGamma H p q 0 β j / (Real.log (r : ℝ) : ℂ) ^ j‖ ≤
          C * (p : ℝ) ^ (-(r : ℤ)) * (q : ℝ) ^ (-(s : ℤ)) * (r : ℝ) ^ (-(2 : ℝ) + δ_e) := by
  obtain ⟨C, hC_pos, r₀, hr₀, hbd⟩ := h.bivarCoeff_logHIntegrand_asymptotic 0 β hB hδ_e
  refine ⟨C, hC_pos, r₀, hr₀, fun r s hr hrs ↦ ?_⟩
  have h1 := hbd r s hr hrs
  rwa [neg_zero, Complex.cpow_zero, mul_one, zero_sub, Complex.cpow_neg_one, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos β), errCoeffDivGamma_zero, Complex.Gamma_zero,
    inv_zero, zero_div, zero_add, Complex.zero_re, zero_sub] at h1

/-- **`α = 0, β ≥ 1` Corollary (`arXiv:2405.08133`, lines 128–132)**: leading asymptotic
equivalence for `[x^r y^s] log^β H(x, y)`. -/
theorem thm_logH_alpha_zero_isEquivalent
    {H : ℂ → ℂ → ℂ} {p q lam R₁ R₂ B : ℝ}
    (h : SmoothMinimalCritical H p q lam R₁ R₂)
    {β : ℕ} (hβ : 1 ≤ β) {r s : ℕ → ℕ}
    (hr : Tendsto r atTop atTop) (hray : ∀ᶠ k in atTop, |(r k : ℝ) - lam * (s k : ℝ)| ≤ B) :
    (fun k ↦ bivarCoeff (logHIntegrand H 0 β) (r k) (s k)) ~[atTop]
      fun k ↦ (-1 : ℂ) ^ β * (β : ℂ) * (r k : ℂ) ^ (-(3 : ℂ) / 2) *
        (p : ℂ) ^ (-(r k : ℤ)) * (q : ℂ) ^ (-(s k : ℤ)) /
          Complex.sqrt (-2 * (Real.pi : ℂ) * (q : ℂ) ^ 2 * saddleM H p q lam) *
        (Real.log (r k : ℝ) : ℂ) ^ (β - 1) := by
  have hB : 0 ≤ B := let ⟨_, hk⟩ := hray.exists; (abs_nonneg _).trans hk
  obtain ⟨C, _, r₀, _, hbd⟩ :=
    h.thm_logH_alpha_zero_uniform β hB (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨a, -, ha_pos, -, -, -, -, hsq0, -⟩ := saddle_pos_params h
  let L₀ : ℕ → ℂ := fun k ↦ (-1 : ℂ) ^ β * (β : ℂ) * (r k : ℂ) ^ (-(3 : ℂ) / 2) *
    (p : ℂ) ^ (-(r k : ℤ)) * (q : ℂ) ^ (-(s k : ℤ)) /
      Complex.sqrt (-2 * (Real.pi : ℂ) * (q : ℂ) ^ 2 * saddleM H p q lam) *
    (Real.log (r k : ℝ) : ℂ) ^ (β - 1)
  let S₀ : ℕ → ℂ := fun k ↦ (-1 : ℂ) ^ β * (r k : ℂ)⁻¹ /
      Complex.sqrt (-2 * (Real.pi : ℂ) * (q : ℂ) ^ 2 * saddleM H p q lam * (r k : ℂ)) *
    (p : ℂ) ^ (-(r k : ℤ)) * (q : ℂ) ^ (-(s k : ℤ)) * (Real.log (r k : ℝ) : ℂ) ^ β *
    ∑ j ∈ Finset.Ico 1 (β + 1), errCoeffDivGamma H p q 0 β j / (Real.log (r k : ℝ) : ℂ) ^ j
  let c₀ : ℝ := (β : ℝ) / Real.sqrt a
  have hc₀_pos : 0 < c₀ := div_pos (Nat.cast_pos.mpr hβ) (Real.sqrt_pos.mpr ha_pos)
  have herr_o : (fun k ↦ bivarCoeff (logHIntegrand H 0 β) (r k) (s k) - S₀ k) =o[atTop] L₀ := by
    refine isLittleO_of_rpow_bound (C := C) hc₀_pos (by norm_num : (0 : ℝ) < 1 / 4) hr ?_
    filter_upwards [hr.eventually (eventually_ge_atTop (max 3 r₀)), hray] with k hkr hks
    have hrk_pos : (0 : ℝ) < (r k : ℝ) := by have := (le_max_left 3 r₀).trans hkr; positivity
    have hlog_ge1 : 1 ≤ Real.log (r k : ℝ) :=
      one_le_log_natCast_of_three_le ((le_max_left _ _).trans hkr)
    have hL₀_norm : ‖L₀ k‖ = c₀ * (p : ℝ) ^ (-(r k : ℤ)) * (q : ℝ) ^ (-(s k : ℤ)) *
        (r k : ℝ) ^ (-(3 / 2 : ℝ)) * (Real.log (r k : ℝ)) ^ (β - 1) := by
      have hnorm_r : ‖(r k : ℂ) ^ (-(3 : ℂ) / 2)‖ = (r k : ℝ) ^ (-(3 / 2 : ℝ)) := by
        simpa [show (-(3 : ℂ) / 2).re = -(3 / 2 : ℝ) by norm_num] using
          Complex.norm_cpow_eq_rpow_re_of_pos hrk_pos (-(3 : ℂ) / 2)
      dsimp only [L₀, c₀]; rw [hsq0]
      simp only [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Complex.norm_natCast, hnorm_r, norm_zpow, Complex.norm_real,
        Real.norm_of_nonneg h.p_pos.le, Real.norm_of_nonneg h.q_pos.le,
        Real.norm_of_nonneg (Real.sqrt_nonneg a),
        Real.norm_of_nonneg (by linarith : 0 ≤ Real.log (r k : ℝ))]
      ring
    have hL₀_low : (p : ℝ) ^ (-(r k : ℤ)) * (q : ℝ) ^ (-(s k : ℤ)) *
        (r k : ℝ) ^ (-(3 / 2 : ℝ)) ≤ ‖L₀ k‖ / c₀ := (le_div_iff₀ hc₀_pos).mpr <| by
      rw [mul_comm _ c₀, ← mul_assoc, ← mul_assoc, hL₀_norm]
      exact le_mul_of_one_le_right (by positivity [h.p_pos, h.q_pos]) (one_le_pow₀ hlog_ge1)
    have h_exp : (r k : ℝ) ^ (-(2 : ℝ) + 1 / 4) =
        (r k : ℝ) ^ (-(1 / 4 : ℝ)) * (r k : ℝ) ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_add hrk_pos]; congr 1; norm_num
    refine (hbd (r k) (s k) ((le_max_right _ _).trans hkr) hks).trans ?_
    rw [h_exp, show C * (p : ℝ) ^ (-(r k : ℤ)) * (q : ℝ) ^ (-(s k : ℤ)) *
        ((r k : ℝ) ^ (-(1 / 4 : ℝ)) * (r k : ℝ) ^ (-(3 / 2 : ℝ))) =
      (C * (r k : ℝ) ^ (-(1 / 4 : ℝ))) *
        ((p : ℝ) ^ (-(r k : ℤ)) * (q : ℝ) ^ (-(s k : ℤ)) * (r k : ℝ) ^ (-(3 / 2 : ℝ))) by ring]
    exact mul_le_mul_of_nonneg_left hL₀_low (by positivity)
  have h1_lim : Tendsto (fun k ↦ (1 : ℂ) + ∑ j ∈ Finset.Ico 2 (β + 1),
      (errCoeffDivGamma H p q 0 β j / (β : ℂ)) / (Real.log (r k : ℝ) : ℂ) ^ (j - 1))
      atTop (𝓝 1) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℂ))).add
      (tendsto_finset_sum_inv_log_comp_zero _ _ _
        (fun j hj ↦ by have := (Finset.mem_Ico.mp hj).1; omega) hr)
  have hS₀_equiv : S₀ ~[atTop] L₀ := by
    refine Asymptotics.isEquivalent_of_tendsto_one (h1_lim.congr' ?_)
    filter_upwards [hr.eventually (eventually_ge_atTop 2)] with k hk
    have hβ_ne : (β : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hlog_ne : (Real.log (r k : ℝ) : ℂ) ≠ 0 := log_natCast_ne_zero hk
    have hsq_ne : Complex.sqrt (-2 * (Real.pi : ℂ) * (q : ℂ) ^ 2 * saddleM H p q lam) ≠ 0 := by
      rw [hsq0]; exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ha_pos).ne'
    let A : ℂ := (-1 : ℂ) ^ β * (r k : ℂ) ^ (-(3 : ℂ) / 2) /
      Complex.sqrt (-2 * (Real.pi : ℂ) * (q : ℂ) ^ 2 * saddleM H p q lam) *
      (p : ℂ) ^ (-(r k : ℤ)) * (q : ℂ) ^ (-(s k : ℤ)) * (Real.log (r k : ℝ) : ℂ) ^ (β - 1)
    have hA_ne : A ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (div_ne_zero (mul_ne_zero
      (pow_ne_zero β (neg_ne_zero.mpr one_ne_zero))
      (Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr (by omega))))) hsq_ne)
      (zpow_ne_zero _ (Complex.ofReal_ne_zero.mpr h.p_pos.ne')))
      (zpow_ne_zero _ (Complex.ofReal_ne_zero.mpr h.q_pos.ne'))) (pow_ne_zero (β - 1) hlog_ne)
    have hL₀_eq : L₀ k = A * (β : ℂ) := by dsimp only [L₀, A]; ring
    have hS_split : S₀ k = A * (Real.log (r k : ℝ) : ℂ) *
        ((β : ℂ) / (Real.log (r k : ℝ) : ℂ) + ∑ j ∈ Finset.Ico 2 (β + 1),
          errCoeffDivGamma H p q 0 β j / (Real.log (r k : ℝ) : ℂ) ^ j) := by
      dsimp only [S₀]
      rw [mul_div_assoc ((-1 : ℂ) ^ β), sqrt_neg_two_pi_q_sq_saddleM_mul_r_eq h (by omega),
        ← mul_div_assoc ((-1 : ℂ) ^ β),
        show (Real.log (r k : ℝ) : ℂ) ^ β =
          (Real.log (r k : ℝ) : ℂ) ^ (β - 1) * (Real.log (r k : ℝ) : ℂ) by
          conv_lhs => rw [show β = (β - 1) + 1 by omega, pow_add, pow_one],
        Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < β + 1), errCoeffDivGamma_alpha_zero_one,
        pow_one]; dsimp only [A]; ring
    rw [Pi.div_apply, hS_split, mul_add, add_div,
      show (A * (Real.log (r k : ℝ) : ℂ) * ((β : ℂ) / (Real.log (r k : ℝ) : ℂ))) / L₀ k = 1 by
        rw [hL₀_eq, mul_assoc, mul_div_cancel₀ _ hlog_ne, div_self (mul_ne_zero hA_ne hβ_ne)],
      Finset.mul_sum, Finset.sum_div]
    refine congr_arg (1 + ·) (Finset.sum_congr rfl fun j hj ↦ ?_)
    have hj2 : 2 ≤ j := (Finset.mem_Ico.mp hj).1
    rw [hL₀_eq, show (Real.log (r k : ℝ) : ℂ) ^ j =
        (Real.log (r k : ℝ) : ℂ) ^ (j - 1) * (Real.log (r k : ℝ) : ℂ) by
      conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_add, pow_one]]
    field_simp [hA_ne, hβ_ne, hlog_ne, pow_ne_zero (j - 1) hlog_ne]
  exact (hS₀_equiv.add_isLittleO herr_o).congr_left
    (Filter.Eventually.of_forall fun k ↦ by simp only [Pi.add_apply]; ring)

/-- Pole-rewriting corollary (`arXiv:2405.08133`, lines 126–132): asymptotic equivalence for
`[x^r y^s] (-branchLogH H x y) ^ β` when `β ≥ 1`. -/
theorem bivarCoeff_neg_branchLogH_pow_isEquivalent
    {H : ℂ → ℂ → ℂ} {p q lam R₁ R₂ B : ℝ}
    (h : SmoothMinimalCritical H p q lam R₁ R₂)
    {β : ℕ} (hβ : 1 ≤ β) {r s : ℕ → ℕ}
    (hr : Tendsto r atTop atTop)
    (hray : ∀ᶠ k in atTop, |(r k : ℝ) - lam * (s k : ℝ)| ≤ B) :
    (fun k ↦ bivarCoeff (fun x y ↦ (-branchLogH H x y) ^ β) (r k) (s k)) ~[atTop]
      fun k ↦ (β : ℂ) * (r k : ℂ) ^ (-(3 : ℂ) / 2) *
        (p : ℂ) ^ (-(r k : ℤ)) * (q : ℂ) ^ (-(s k : ℤ)) /
          Complex.sqrt (-2 * (Real.pi : ℂ) * (q : ℂ) ^ 2 * saddleM H p q lam) *
        (Real.log (r k : ℝ) : ℂ) ^ (β - 1) := by
  have hmul : ∀ k, bivarCoeff (fun x y ↦ (-branchLogH H x y) ^ β) (r k) (s k) =
      (-1 : ℂ) ^ β * bivarCoeff (logHIntegrand H 0 β) (r k) (s k) := fun k ↦ by
    have hpt : (fun x y ↦ (-branchLogH H x y) ^ β) = fun x y ↦ (-1 : ℂ) ^ β *
        logHIntegrand H 0 β x y := by
      ext x y; rw [logHIntegrand_apply, neg_zero, zero_mul, Complex.exp_zero, one_mul,
        neg_eq_neg_one_mul, mul_pow]
    rw [hpt, bivarCoeff_apply, bivarCoeff_apply, show (fun x ↦ iteratedDeriv (s k)
        (fun y ↦ (-1 : ℂ) ^ β * logHIntegrand H 0 β x y) 0) = fun x ↦ (-1 : ℂ) ^ β *
        iteratedDeriv (s k) (fun y ↦ logHIntegrand H 0 β x y) 0 from
      funext fun x ↦ iteratedDeriv_const_mul_field _ _, iteratedDeriv_const_mul_field,
      mul_div_assoc]
  have hsign : (-1 : ℂ) ^ β * (-1 : ℂ) ^ β = 1 := by
    rw [← mul_pow, show (-1 : ℂ) * (-1 : ℂ) = 1 by norm_num, one_pow]
  refine (((Asymptotics.IsEquivalent.refl (u := fun _ : ℕ ↦ (-1 : ℂ) ^ β) (l := atTop)).mul
    (h.thm_logH_alpha_zero_isEquivalent hβ hr hray)).congr_left
    (Filter.Eventually.of_forall fun k ↦ (hmul k).symm)).congr_right
    (Filter.Eventually.of_forall fun k ↦ ?_)
  dsimp only [Pi.mul_apply]
  calc _ = ((-1 : ℂ) ^ β * (-1 : ℂ) ^ β) * ((β : ℂ) * (r k : ℂ) ^ (-(3 : ℂ) / 2) *
        (p : ℂ) ^ (-(r k : ℤ)) * (q : ℂ) ^ (-(s k : ℤ)) / Complex.sqrt (-2 * (Real.pi : ℂ) *
        (q : ℂ) ^ 2 * saddleM H p q lam) * (Real.log (r k : ℝ) : ℂ) ^ (β - 1)) := by ring
    _ = _ := by rw [hsign, one_mul]

/-- `β = 1` specialization of `bivarCoeff_neg_branchLogH_pow_isEquivalent` for
`[x^r y^s] (-branchLogH H x y)`. -/
theorem bivarCoeff_neg_branchLogH_isEquivalent
    {H : ℂ → ℂ → ℂ} {p q lam R₁ R₂ B : ℝ}
    (h : SmoothMinimalCritical H p q lam R₁ R₂)
    {r s : ℕ → ℕ}
    (hr : Tendsto r atTop atTop)
    (hray : ∀ᶠ k in atTop, |(r k : ℝ) - lam * (s k : ℝ)| ≤ B) :
    (fun k ↦ bivarCoeff (fun x y ↦ -branchLogH H x y) (r k) (s k)) ~[atTop]
      fun k ↦ (r k : ℂ) ^ (-(3 : ℂ) / 2) *
        (p : ℂ) ^ (-(r k : ℤ)) * (q : ℂ) ^ (-(s k : ℤ)) /
          Complex.sqrt (-2 * (Real.pi : ℂ) * (q : ℂ) ^ 2 * saddleM H p q lam) := by
  simpa using h.bivarCoeff_neg_branchLogH_pow_isEquivalent (β := 1) le_rfl hr hray

/-! ### `lem:Product`: Algebraic `K * L * N` factorization and product-integral asymptotics -/

/-- Algebraic factorization of the `(u, v)`-integrand as the product integrand times
`correctionK * correctionL * correctionN` (`arXiv:2405.08133`, lines 272–282, with the repaired
`(v - q)^2` in `changeVarX` and `correctionK`). -/
theorem product_integrand_eq_mul_KLN
    (H : ℂ → ℂ → ℂ) (p q u v α : ℂ) (β r s : ℕ)
    (htilde : tildeH H p q u v ≠ 0)
    (hA : partialX H p q * (u - p) ≠ 0)
    (hlogA : Complex.log (partialX H p q * (u - p)) ≠ 0)
    (hu : u ≠ 0)
    (hvp : 1 - (chi1 H p q * (v - q) + chi2 H p q * (v - q) ^ 2) / p ≠ 0)
    (harg : (partialX H p q * (u - p)).arg +
        (tildeH H p q u v / (partialX H p q * (u - p))).arg ∈ Set.Ioc (-Real.pi) Real.pi) :
    (tildeH H p q u v) ^ (-α) * (Complex.log (tildeH H p q u v)) ^ β *
        (changeVarX H p q u v) ^ (-((r : ℤ) + 1)) * v ^ (-((s : ℤ) + 1)) =
      uHankelIntegrand H p q α β u * u ^ (-((r : ℤ) + 1)) * v ^ (-((s : ℤ) + 1)) *
        (1 - (chi1 H p q * (v - q) + chi2 H p q * (v - q) ^ 2) / p) ^ (-((r : ℤ) + 1)) *
        correctionK H p q u v r * correctionL H p q u v α * correctionN H p q u v β := by
  let A : ℂ := partialX H p q * (u - p)
  let Δ : ℂ := chi1 H p q * (v - q) + chi2 H p q * (v - q) ^ 2
  have hcpow_fac : A ^ (-α) * (tildeH H p q u v / A) ^ (-α) = (tildeH H p q u v) ^ (-α) := by
    rw [Complex.cpow_def_of_ne_zero hA, Complex.cpow_def_of_ne_zero (div_ne_zero htilde hA),
      Complex.cpow_def_of_ne_zero htilde, ← Complex.exp_add, ← add_mul,
      ← Complex.log_mul hA (div_ne_zero htilde hA) harg, mul_div_cancel₀ _ hA]
  have hlog_fac : (Complex.log A) ^ β * (Complex.log (tildeH H p q u v) / Complex.log A) ^ β =
      (Complex.log (tildeH H p q u v)) ^ β := by rw [← mul_pow, mul_div_cancel₀ _ hlogA]
  have hzpow_fac : u ^ (-((r : ℤ) + 1)) * (1 - Δ / p) ^ (-((r : ℤ) + 1)) *
      ((1 - Δ / u) / (1 - Δ / p)) ^ (-((r : ℤ) + 1)) =
      (changeVarX H p q u v) ^ (-((r : ℤ) + 1)) := by
    have hu_fac : u * (1 - Δ / u) = changeVarX H p q u v := by
      rw [mul_sub, mul_one, mul_div_cancel₀ _ hu, changeVarX_apply]; dsimp only [Δ]; ring
    rw [div_zpow, mul_assoc (u ^ (-((r : ℤ) + 1))), mul_div_cancel₀ _ (zpow_ne_zero _ hvp),
      ← mul_zpow, hu_fac]
  rw [uHankelIntegrand_apply, correctionK_apply, correctionL_apply, correctionN_apply]
  calc (tildeH H p q u v) ^ (-α) * (Complex.log (tildeH H p q u v)) ^ β *
          (changeVarX H p q u v) ^ (-((r : ℤ) + 1)) * v ^ (-((s : ℤ) + 1))
      = (A ^ (-α) * (tildeH H p q u v / A) ^ (-α)) *
          ((Complex.log A) ^ β * (Complex.log (tildeH H p q u v) / Complex.log A) ^ β) *
          (u ^ (-((r : ℤ) + 1)) * (1 - Δ / p) ^ (-((r : ℤ) + 1)) *
            ((1 - Δ / u) / (1 - Δ / p)) ^ (-((r : ℤ) + 1))) *
          v ^ (-((s : ℤ) + 1)) := by rw [hcpow_fac, hlog_fac, hzpow_fac]
    _ = _ := by dsimp only [A, Δ]; ring

/-- Specialization of `lem:vInt` (`arXiv:2405.08133`, lines 307–311) to `SmoothMinimalCritical`,
discharging `Re(M) < 0` internally via `h.saddleM_re_neg`. -/
theorem lem_vInt
    {H : ℂ → ℂ → ℂ} {p q lam R₁ R₂ B : ℝ}
    (h : SmoothMinimalCritical H p q lam R₁ R₂) (hB : 0 ≤ B) :
    ∃ δ₀ > 0, ∀ δ ∈ Set.Ioo 0 δ₀, ∃ C_err > 0, ∃ r₀ : ℕ, 1 ≤ r₀ ∧
      ∀ (r s : ℕ), r₀ ≤ r → |(r : ℝ) - lam * (s : ℝ)| ≤ B →
        ‖(∫ θ in (-δ)..δ,
            ((q : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (-((s : ℤ) + 1)) *
              (1 - (chi1 H p q * ((q : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) - (q : ℂ)) +
                chi2 H p q * ((q : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) - (q : ℂ)) ^ 2) /
                (p : ℂ)) ^ (-((r : ℤ) + 1)) *
              (Complex.I * (q : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) -
          Complex.I * (q : ℂ) ^ (-(s : ℤ)) *
            Complex.sqrt (2 * (Real.pi : ℂ) /
              (-(q : ℂ) ^ 2 * saddleM H p q lam * (r : ℂ)))‖ ≤
          C_err * (q : ℝ) ^ (-(s : ℤ)) / (r : ℝ) :=
  Papers.arxiv_2405_08133.lem_vInt h.p_pos h.q_pos h.lam_pos hB h.chi1_eq
    (saddleM_apply H p q lam) h.saddleM_im h.saddleM_re_neg

private lemma vInt_isEquivalent
    {B : ℝ} (h : SmoothMinimalCritical H p q lam R₁ R₂) (hB : 0 ≤ B) :
    ∃ δ₀ > 0, ∀ δ ∈ Set.Ioo 0 δ₀, ∀ {r s : ℕ → ℕ},
      Tendsto r atTop atTop → (∀ᶠ k in atTop, |(r k : ℝ) - lam * (s k : ℝ)| ≤ B) →
      (fun k ↦ ∫ θ in (-δ)..δ,
          ((q : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (-((s k : ℤ) + 1)) *
            (1 - (chi1 H p q * ((q : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) - (q : ℂ)) +
              chi2 H p q * ((q : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) - (q : ℂ)) ^ 2) /
              (p : ℂ)) ^ (-((r k : ℤ) + 1)) *
            (Complex.I * (q : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) ~[atTop]
        fun k ↦ Complex.I * (q : ℂ) ^ (-(s k : ℤ)) *
          Complex.sqrt (2 * (Real.pi : ℂ) /
            (-(q : ℂ) ^ 2 * saddleM H p q lam * (r k : ℂ))) := by
  obtain ⟨δ₀, hδ₀_pos, hv⟩ := h.lem_vInt hB
  obtain ⟨-, b, -, hb_pos, -, hb_eq, -, -, -⟩ := saddle_pos_params h
  refine ⟨δ₀, hδ₀_pos, fun δ hδ r s hr hray ↦ ?_⟩
  obtain ⟨C_err, -, r₀, _, hbd⟩ := hv δ hδ
  let c_v : ℝ := Real.sqrt (2 * Real.pi / b)
  have hcv_pos : 0 < c_v := Real.sqrt_pos.mpr (div_pos Real.two_pi_pos hb_pos)
  let V_main : ℕ → ℂ := fun k ↦ Complex.I * (q : ℂ) ^ (-(s k : ℤ)) *
    Complex.sqrt (2 * (Real.pi : ℂ) / (-(q : ℂ) ^ 2 * saddleM H p q lam * (r k : ℂ)))
  have herr_o : (fun k ↦ (∫ θ in (-δ)..δ,
      ((q : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (-((s k : ℤ) + 1)) *
        (1 - (chi1 H p q * ((q : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) - (q : ℂ)) +
          chi2 H p q * ((q : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) - (q : ℂ)) ^ 2) /
          (p : ℂ)) ^ (-((r k : ℤ) + 1)) *
        (Complex.I * (q : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) -
      V_main k) =o[atTop] V_main := by
    refine isLittleO_of_rpow_bound (C := C_err) hcv_pos (by norm_num : (0 : ℝ) < 1 / 2) hr ?_
    filter_upwards [hr.eventually (eventually_ge_atTop (max 1 r₀)), hray] with k hkr hks
    have hrk_pos : (0 : ℝ) < (r k : ℝ) := by have := (le_max_left 1 r₀).trans hkr; positivity
    have hV_norm : ‖V_main k‖ = c_v * (q : ℝ) ^ (-(s k : ℤ)) * (r k : ℝ) ^ (-(1 / 2 : ℝ)) := by
      have hsq : Complex.sqrt (2 * (Real.pi : ℂ) /
          (-(q : ℂ) ^ 2 * saddleM H p q lam * (r k : ℂ))) =
          ((Real.sqrt (2 * Real.pi / (b * (r k : ℝ))) : ℝ) : ℂ) := by
        rw [hb_eq, show 2 * (Real.pi : ℂ) / ((b : ℂ) * (r k : ℂ)) =
            ((2 * Real.pi / (b * (r k : ℝ)) : ℝ) : ℂ) by push_cast; ring,
          Complex.sqrt_of_nonneg (zero_le_real.mpr (by positivity [Real.pi_pos])),
          Complex.ofReal_re]
      dsimp only [V_main, c_v]
      rw [hsq, norm_mul, norm_mul, Complex.norm_I, one_mul, norm_zpow, Complex.norm_real,
        Real.norm_of_nonneg h.q_pos.le, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        show 2 * Real.pi / (b * (r k : ℝ)) = (2 * Real.pi / b) * (r k : ℝ)⁻¹ by ring,
        Real.sqrt_mul (by positivity [Real.pi_pos]), Real.sqrt_inv, Real.sqrt_eq_rpow (r k : ℝ),
        ← Real.rpow_neg hrk_pos.le]; ring
    have hr_inv : (r k : ℝ)⁻¹ = (r k : ℝ) ^ (-(1 / 2 : ℝ)) * (r k : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add hrk_pos, ← Real.rpow_neg_one]; congr 1; norm_num
    refine (hbd (r k) (s k) ((le_max_right _ _).trans hkr) hks).trans ?_
    rw [div_eq_mul_inv, hr_inv, show C_err * (q : ℝ) ^ (-(s k : ℤ)) *
        ((r k : ℝ) ^ (-(1 / 2 : ℝ)) * (r k : ℝ) ^ (-(1 / 2 : ℝ))) =
      C_err * (r k : ℝ) ^ (-(1 / 2 : ℝ)) *
        ((q : ℝ) ^ (-(s k : ℤ)) * (r k : ℝ) ^ (-(1 / 2 : ℝ))) by ring,
      show (q : ℝ) ^ (-(s k : ℤ)) * (r k : ℝ) ^ (-(1 / 2 : ℝ)) = ‖V_main k‖ / c_v by
        rw [hV_norm]; field_simp [hcv_pos.ne']]
  exact (Asymptotics.IsEquivalent.refl.add_isLittleO herr_o).congr_left
    (Filter.Eventually.of_forall fun k ↦ by simp only [Pi.add_apply]; ring)

/-- **Lemma `lem:Product` (`arXiv:2405.08133`, lines 258–265, repaired `(v - q)^2`)**:
asymptotic equivalence between `(2π i)^2 [x^r y^s] H(x, y)^{-α} log^β H(x, y)` and the product
of the `u`-Hankel circle integral and the `v`-saddle integral when `α ∉ -ℕ`. -/
theorem lem_product_isEquivalent
    {H : ℂ → ℂ → ℂ} {p q lam R₁ R₂ r₁ B : ℝ}
    (h : SmoothMinimalCritical H p q lam R₁ R₂)
    {α : ℂ} (hα : ∀ n : ℕ, α ≠ -(n : ℂ)) (β : ℕ)
    (hr₁ : 0 < r₁) (hr₁p : r₁ < p) (hB : 0 ≤ B) :
    ∃ δ₀ > 0, ∀ δ ∈ Set.Ioo 0 δ₀, ∀ {r s : ℕ → ℕ},
      Tendsto r atTop atTop → (∀ᶠ k in atTop, |(r k : ℝ) - lam * (s k : ℝ)| ≤ B) →
      (fun k ↦ (2 * Real.pi * Complex.I) ^ 2 *
          bivarCoeff (logHIntegrand H α β) (r k) (s k)) ~[atTop]
        fun k ↦ (∮ u in C(0, r₁),
            uHankelIntegrand H p q α β u * u ^ (-((r k : ℤ) + 1))) *
          (∫ θ in (-δ)..δ,
            ((q : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (-((s k : ℤ) + 1)) *
              (1 - (chi1 H p q * ((q : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) - (q : ℂ)) +
                chi2 H p q * ((q : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) - (q : ℂ)) ^ 2) /
                (p : ℂ)) ^ (-((r k : ℤ) + 1)) *
              (Complex.I * (q : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) := by
  obtain ⟨δ₀, hδ₀_pos, hv_equiv⟩ := vInt_isEquivalent h hB
  refine ⟨δ₀, hδ₀_pos, fun δ hδ r s hr hray ↦ ?_⟩
  have hlhs := (Asymptotics.IsEquivalent.refl (u := fun _ : ℕ ↦ (2 * Real.pi * Complex.I) ^ 2)
    (l := atTop)).mul (h.thm_logH_leading_isEquivalent hα β hr hray)
  have hu := mul_two_pi_I_uInt
    (lem_uInt_leading_isEquivalent β h.p_pos hr₁ hr₁p h.neg_p_mul_partialX_pos hα) hr
  have hprod := hu.mul (hv_equiv δ hδ hr hray)
  have hcongr : (fun k ↦ ((2 * Real.pi * Complex.I) *
        ((-1 : ℂ) ^ β * (-(p : ℂ) * partialX H p q) ^ (-α) * (r k : ℂ) ^ (α - 1) /
          Complex.Gamma α * (p : ℂ) ^ (-(r k : ℤ)) * (Real.log (r k : ℝ) : ℂ) ^ β)) *
        (Complex.I * (q : ℂ) ^ (-(s k : ℤ)) * Complex.sqrt (2 * (Real.pi : ℂ) /
          (-(q : ℂ) ^ 2 * saddleM H p q lam * (r k : ℂ))))) ~[atTop]
      fun k ↦ (2 * Real.pi * Complex.I) ^ 2 * mainTerm H p q lam α β (r k) (s k) := by
    refine Filter.EventuallyEq.isEquivalent ?_
    filter_upwards [hr.eventually (eventually_ge_atTop 1)] with k hk
    calc _ = ((2 * (Real.pi : ℂ) * Complex.I) * (Complex.I * Complex.sqrt (2 * (Real.pi : ℂ) /
          (-(q : ℂ) ^ 2 * saddleM H p q lam * (r k : ℂ))))) * ((-1 : ℂ) ^ β *
          (-(p : ℂ) * partialX H p q) ^ (-α) * (r k : ℂ) ^ (α - 1) / Complex.Gamma α *
          (p : ℂ) ^ (-(r k : ℤ)) * (q : ℂ) ^ (-(s k : ℤ)) *
          (Real.log (r k : ℝ) : ℂ) ^ β) := by ring
      _ = _ := by rw [two_pi_I_mul_vSaddle_prefactor h hk, mainTerm_apply]; ring
  exact (hlhs.trans hcongr.symm).trans hprod.symm

/-- **`lem:Product` at `α = 0, β ≥ 1`**: asymptotic equivalence between
`(2π i)^2 [x^r y^s] log^β H(x, y)` and the product of the `u`-Hankel circle integral and the
`v`-saddle integral. -/
theorem lem_product_alpha_zero_isEquivalent
    {H : ℂ → ℂ → ℂ} {p q lam R₁ R₂ r₁ B : ℝ}
    (h : SmoothMinimalCritical H p q lam R₁ R₂)
    {β : ℕ} (hβ : 1 ≤ β) (hr₁ : 0 < r₁) (hr₁p : r₁ < p) (hB : 0 ≤ B) :
    ∃ δ₀ > 0, ∀ δ ∈ Set.Ioo 0 δ₀, ∀ {r s : ℕ → ℕ},
      Tendsto r atTop atTop → (∀ᶠ k in atTop, |(r k : ℝ) - lam * (s k : ℝ)| ≤ B) →
      (fun k ↦ (2 * Real.pi * Complex.I) ^ 2 *
          bivarCoeff (logHIntegrand H 0 β) (r k) (s k)) ~[atTop]
        fun k ↦ (∮ u in C(0, r₁),
            uHankelIntegrand H p q 0 β u * u ^ (-((r k : ℤ) + 1))) *
          (∫ θ in (-δ)..δ,
            ((q : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (-((s k : ℤ) + 1)) *
              (1 - (chi1 H p q * ((q : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) - (q : ℂ)) +
                chi2 H p q * ((q : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) - (q : ℂ)) ^ 2) /
                (p : ℂ)) ^ (-((r k : ℤ) + 1)) *
              (Complex.I * (q : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) := by
  obtain ⟨δ₀, hδ₀_pos, hv_equiv⟩ := vInt_isEquivalent h hB
  refine ⟨δ₀, hδ₀_pos, fun δ hδ r s hr hray ↦ ?_⟩
  have hlhs := (Asymptotics.IsEquivalent.refl (u := fun _ : ℕ ↦ (2 * Real.pi * Complex.I) ^ 2)
    (l := atTop)).mul (h.thm_logH_alpha_zero_isEquivalent hβ hr hray)
  have hu := mul_two_pi_I_uInt
    (lem_uInt_alpha_zero_isEquivalent hβ h.p_pos hr₁ hr₁p h.neg_p_mul_partialX_pos) hr
  have hprod := hu.mul (hv_equiv δ hδ hr hray)
  have hcongr : (fun k ↦ ((2 * Real.pi * Complex.I) *
        ((-1 : ℂ) ^ β * (β : ℂ) * (p : ℂ) ^ (-(r k : ℤ)) *
          (Real.log (r k : ℝ) : ℂ) ^ (β - 1) / (r k : ℂ))) *
        (Complex.I * (q : ℂ) ^ (-(s k : ℤ)) * Complex.sqrt (2 * (Real.pi : ℂ) /
          (-(q : ℂ) ^ 2 * saddleM H p q lam * (r k : ℂ))))) ~[atTop]
      fun k ↦ (2 * Real.pi * Complex.I) ^ 2 *
        ((-1 : ℂ) ^ β * (β : ℂ) * (r k : ℂ) ^ (-(3 : ℂ) / 2) *
          (p : ℂ) ^ (-(r k : ℤ)) * (q : ℂ) ^ (-(s k : ℤ)) /
            Complex.sqrt (-2 * (Real.pi : ℂ) * (q : ℂ) ^ 2 * saddleM H p q lam) *
          (Real.log (r k : ℝ) : ℂ) ^ (β - 1)) := by
    refine Filter.EventuallyEq.isEquivalent ?_
    filter_upwards [hr.eventually (eventually_ge_atTop 1)] with k hk
    rw [div_eq_mul_inv _ (r k : ℂ)]
    calc _ = ((2 * (Real.pi : ℂ) * Complex.I) * (Complex.I * Complex.sqrt (2 * (Real.pi : ℂ) /
          (-(q : ℂ) ^ 2 * saddleM H p q lam * (r k : ℂ))))) * (r k : ℂ)⁻¹ * ((-1 : ℂ) ^ β *
          (β : ℂ) * (p : ℂ) ^ (-(r k : ℤ)) * (q : ℂ) ^ (-(s k : ℤ)) *
          (Real.log (r k : ℝ) : ℂ) ^ (β - 1)) := by ring
      _ = (2 * (Real.pi : ℂ) * Complex.I) ^ 2 * ((r k : ℂ)⁻¹ / Complex.sqrt (-2 * (Real.pi : ℂ) *
          (q : ℂ) ^ 2 * saddleM H p q lam * (r k : ℂ))) * ((-1 : ℂ) ^ β * (β : ℂ) *
          (p : ℂ) ^ (-(r k : ℤ)) * (q : ℂ) ^ (-(s k : ℤ)) *
          (Real.log (r k : ℝ) : ℂ) ^ (β - 1)) := by
          rw [two_pi_I_mul_vSaddle_prefactor h hk]; ring
      _ = _ := by rw [sqrt_neg_two_pi_q_sq_saddleM_mul_r_eq h hk]; ring
  exact (hlhs.trans hcongr.symm).trans hprod.symm

end SmoothMinimalCritical

end Papers.arxiv_2405_08133
