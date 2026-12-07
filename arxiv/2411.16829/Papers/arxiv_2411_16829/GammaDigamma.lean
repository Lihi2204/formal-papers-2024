module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charita Dellaporta, Patrick O'Hara,
   Theodoros Damoulas, "Decision Making under the Exponential Family: Distributionally Robust
   Optimisation with Bayesian Ambiguity Sets", arXiv:2411.16829 (v2),
   https://arxiv.org/abs/2411.16829. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.SpecialFunctions.Gamma.Real
public import TauCeti.Probability.Distributions.Gamma.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Gamma, Digamma, and Logarithmic Gamma Expectations

This module formalizes the Gamma, digamma, and logarithmic Gamma-expectation lemmas used across the
conjugate exponential-family special cases in Appendix A of `arXiv:2411.16829v2` under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2411_16829.gamma_nat_eq_sub_one_factorial`
- `Papers.arxiv_2411_16829.hasDerivAt_gamma_of_pos`
- `Papers.arxiv_2411_16829.hasDerivAt_log_gamma_of_pos`
- `Papers.arxiv_2411_16829.digamma_le_log_of_pos`
- `Papers.arxiv_2411_16829.sub_digamma_nonneg_of_pos`
- `Papers.arxiv_2411_16829.integral_gammaConj_normalizer`
- `Papers.arxiv_2411_16829.integrableOn_rpow_mul_exp_neg_Ioi`
- `Papers.arxiv_2411_16829.integrable_log_gammaMeasure`
- `Papers.arxiv_2411_16829.integral_log_gammaMeasure`

## Source correspondence

- Appendix A, Definition A.1 (`\label{def:gamma-digamma}`, `dro_bas.tex` lines 970–975) and
  Appendices A.1–A.3 logarithmic Gamma expectations: `gamma_nat_eq_sub_one_factorial`,
  `hasDerivAt_gamma_of_pos`, `hasDerivAt_log_gamma_of_pos`, `digamma_le_log_of_pos`,
  `sub_digamma_nonneg_of_pos`, `integral_gammaConj_normalizer`,
  `integrable_log_gammaMeasure`, `integral_log_gammaMeasure`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped Topology

namespace Papers.arxiv_2411_16829

/-- For any positive natural number $n \ge 1$, $\Gamma(n) = (n - 1)!$. -/
theorem gamma_nat_eq_sub_one_factorial {n : ℕ} (hn : 1 ≤ n) :
    Real.Gamma (n : ℝ) = ((n - 1).factorial : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa using Real.Gamma_nat_eq_factorial k

/-- At every $z > 0$, $\Gamma'(z) = \Gamma(z)\,\psi(z)$. -/
theorem hasDerivAt_gamma_of_pos {z : ℝ} (hz : 0 < z) :
    HasDerivAt Real.Gamma (Real.Gamma z * Real.digamma z) z := by
  have hreg : ∀ m : ℕ, z ≠ -(m : ℝ) := fun m ↦ by
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith
  have hd : HasDerivAt Real.Gamma (deriv Real.Gamma z) z :=
    (Real.differentiableAt_Gamma hreg).hasDerivAt
  have hlog : Real.digamma z = deriv Real.Gamma z / Real.Gamma z := by
    rw [Real.digamma_def, logDeriv_apply]
  have hval : deriv Real.Gamma z = Real.Gamma z * Real.digamma z := by
    rw [hlog, mul_div_cancel₀ _ (Real.Gamma_pos_of_pos hz).ne']
  rwa [hval] at hd

/-- At every $z > 0$, $\psi(z)$ is the derivative of $x \mapsto \ln \Gamma(x)$. -/
theorem hasDerivAt_log_gamma_of_pos {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun x ↦ Real.log (Real.Gamma x)) (Real.digamma z) z :=
  Real.hasDerivAt_log_Gamma fun m ↦ by have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith

/-- For $z > 0$, the real digamma function satisfies $\psi(z) \le \ln z$. -/
theorem digamma_le_log_of_pos {z : ℝ} (hz : 0 < z) : Real.digamma z ≤ Real.log z :=
  (Real.digamma_le_log_le hz).1

/-- For $z > 0$, the logarithmic excess $\ln z - \psi(z)$ is nonnegative. -/
theorem sub_digamma_nonneg_of_pos {z : ℝ} (hz : 0 < z) : 0 ≤ Real.log z - Real.digamma z :=
  sub_nonneg.mpr (digamma_le_log_of_pos hz)

/-- Euler's Gamma integral identity
$\int_0^\infty \lambda^{\alpha - 1} e^{-\beta \lambda}\,d\lambda = \beta^{-\alpha}\Gamma(\alpha)$
for $\alpha > 0$ and $\beta > 0$. -/
theorem integral_gammaConj_normalizer {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∫ lam : ℝ in Ioi 0, lam ^ (α - 1) * Real.exp (-(β * lam)) = β ^ (-α) * Real.Gamma α := by
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hα hβ, one_div, Real.inv_rpow hβ.le,
    Real.rpow_neg hβ.le]

/-- Integrability of $\lambda \mapsto \lambda^{a - 1} e^{-\beta \lambda}$ on $(0, \infty)$ for
$a > 0$ and $\beta > 0$. -/
theorem integrableOn_rpow_mul_exp_neg_Ioi {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) :
    IntegrableOn (fun lam : ℝ ↦ lam ^ (a - 1) * Real.exp (-(β * lam))) (Ioi 0) := by
  have : IsProbabilityMeasure (gammaMeasure a β) := isProbabilityMeasure_gammaMeasure ha hβ
  have hc : β ^ a / Real.Gamma a ≠ 0 :=
    div_ne_zero (Real.rpow_pos_of_pos hβ a).ne' (Real.Gamma_pos_of_pos ha).ne'
  have hint := (integrable_gammaMeasure_iff_integrableOn_Ioi ha hβ (fun _ : ℝ ↦ (1 : ℝ))).mp
    (integrable_const (1 : ℝ))
  refine IntegrableOn.congr_fun (hint.const_mul (β ^ a / Real.Gamma a)⁻¹)
    (fun lam _ ↦ ?_) measurableSet_Ioi
  rw [smul_eq_mul, mul_one, mul_assoc, inv_mul_cancel_left₀ hc]

private lemma rpow_mul_abs_log_le {α a lam : ℝ} (hα : 0 < α) (ha_lo : α / 2 < a)
    (ha_hi : a < α + 1) (hlam : 0 < lam) :
    lam ^ (a - 1) * |Real.log lam| ≤
      (4 / α) * lam ^ (α / 4 - 1) + lam ^ ((α + 2) - 1) := by
  rcases le_or_gt lam 1 with hle | hgt
  · have hy_pos : 0 < lam ^ (-(α / 4)) := Real.rpow_pos_of_pos hlam _
    have hid : -Real.log lam = (4 / α) * Real.log (lam ^ (-(α / 4))) := by
      rw [Real.log_rpow hlam]; field_simp [hα.ne']
    have habs : |Real.log lam| ≤ (4 / α) * lam ^ (-(α / 4)) := by
      rw [abs_of_nonpos (Real.log_nonpos hlam.le hle), hid]
      exact mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos hy_pos).trans (by linarith))
        (by positivity)
    have hpow : lam ^ (a - 1) ≤ lam ^ (α / 2 - 1) :=
      Real.rpow_le_rpow_of_exponent_ge hlam hle (by linarith)
    have hprod : lam ^ (a - 1) * |Real.log lam| ≤ (4 / α) * lam ^ (α / 4 - 1) := by
      calc lam ^ (a - 1) * |Real.log lam|
          ≤ lam ^ (α / 2 - 1) * ((4 / α) * lam ^ (-(α / 4))) :=
            mul_le_mul hpow habs (abs_nonneg _) (Real.rpow_nonneg hlam.le _)
        _ = (4 / α) * (lam ^ (α / 2 - 1) * lam ^ (-(α / 4))) := by ring
        _ = (4 / α) * lam ^ (α / 4 - 1) := by rw [← Real.rpow_add hlam]; congr 2; ring
    exact hprod.trans (le_add_of_nonneg_right (Real.rpow_nonneg hlam.le _))
  · have habs : |Real.log lam| ≤ lam := by
      rw [abs_of_nonneg (Real.log_nonneg hgt.le)]
      exact (Real.log_le_sub_one_of_pos hlam).trans (by linarith)
    have hpow : lam ^ (a - 1) ≤ lam ^ α := Real.rpow_le_rpow_of_exponent_le hgt.le (by linarith)
    have hprod : lam ^ (a - 1) * |Real.log lam| ≤ lam ^ ((α + 2) - 1) := by
      calc lam ^ (a - 1) * |Real.log lam|
          ≤ lam ^ α * lam := mul_le_mul hpow habs (abs_nonneg _) (Real.rpow_nonneg hlam.le _)
        _ = lam ^ α * lam ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = lam ^ ((α + 2) - 1) := by rw [← Real.rpow_add hlam]; congr 1; ring
    exact hprod.trans (le_add_of_nonneg_left (by positivity))

private lemma hasDerivAt_gamma_integral_and_integrable {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IntegrableOn (fun lam : ℝ ↦ lam ^ (α - 1) * Real.log lam * Real.exp (-(β * lam))) (Ioi 0) ∧
      ∫ lam : ℝ in Ioi 0, lam ^ (α - 1) * Real.log lam * Real.exp (-(β * lam)) =
        β ^ (-α) * Real.Gamma α * (Real.digamma α - Real.log β) := by
  let μI : Measure ℝ := volume.restrict (Ioi 0)
  let F : ℝ → ℝ → ℝ := fun a lam ↦ lam ^ (a - 1) * Real.exp (-(β * lam))
  let F' : ℝ → ℝ → ℝ := fun a lam ↦ lam ^ (a - 1) * Real.log lam * Real.exp (-(β * lam))
  let bound : ℝ → ℝ := fun lam ↦
    ((4 / α) * lam ^ (α / 4 - 1) + lam ^ ((α + 2) - 1)) * Real.exp (-(β * lam))
  have hs : Ioo (α / 2) (α + 1) ∈ 𝓝 α := Ioo_mem_nhds (by linarith) (by linarith)
  have hF_meas : ∀ᶠ a in 𝓝 α, AEStronglyMeasurable (F a) μI :=
    Eventually.of_forall fun a ↦ (by fun_prop : Measurable (F a)).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' α) μI :=
    (by fun_prop : Measurable (F' α)).aestronglyMeasurable
  have h_bound : ∀ᵐ lam ∂μI, ∀ a ∈ Ioo (α / 2) (α + 1), ‖F' a lam‖ ≤ bound lam := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam hlam a ha
    have hlam_pos : 0 < lam := mem_Ioi.mp hlam
    dsimp only [F', bound]
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hlam_pos _), abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (rpow_mul_abs_log_le hα ha.1 ha.2 hlam_pos)
      (Real.exp_pos _).le
  have hbound_int : Integrable bound μI := by
    have h1 := (integrableOn_rpow_mul_exp_neg_Ioi (a := α / 4) (by positivity) hβ).const_mul
      (4 / α)
    have h2 := integrableOn_rpow_mul_exp_neg_Ioi (a := α + 2) (by positivity) hβ
    exact IntegrableOn.congr_fun (h1.fun_add h2)
      (fun lam _ ↦ by dsimp only [bound]; ring) measurableSet_Ioi
  have h_diff : ∀ᵐ lam ∂μI, ∀ a ∈ Ioo (α / 2) (α + 1), HasDerivAt (F · lam) (F' a lam) a := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam hlam a _
    have hlam_pos : 0 < lam := mem_Ioi.mp hlam
    have hrew : (fun x : ℝ ↦ F x lam) =
        fun x ↦ Real.exp (Real.log lam * (x - 1)) * Real.exp (-(β * lam)) := by
      ext x; dsimp only [F]; rw [Real.rpow_def_of_pos hlam_pos]
    rw [hrew]
    refine (((((hasDerivAt_id' a).sub_const 1).const_mul (Real.log lam)).exp).mul_const
      (Real.exp (-(β * lam)))).congr_deriv ?_
    dsimp only [F']; rw [← Real.rpow_def_of_pos hlam_pos]; ring
  obtain ⟨hint_F', hderiv_int⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas
    (integrableOn_rpow_mul_exp_neg_Ioi hα hβ) hF'_meas h_bound hbound_int h_diff
  have h_rhs_eq : (fun a ↦ ∫ lam, F a lam ∂μI) =ᶠ[𝓝 α] fun a ↦ β ^ (-a) * Real.Gamma a := by
    filter_upwards [hs] with a ha using integral_gammaConj_normalizer (by linarith [ha.1]) hβ
  have hβ_deriv : HasDerivAt (fun a : ℝ ↦ β ^ (-a)) (β ^ (-α) * (-Real.log β)) α := by
    have hrew : (fun a : ℝ ↦ β ^ (-a)) = fun a ↦ Real.exp (Real.log β * (-a)) := by
      ext a; exact Real.rpow_def_of_pos hβ (-a)
    rw [hrew]
    refine (((hasDerivAt_neg α).const_mul (Real.log β)).exp).congr_deriv ?_
    rw [← Real.rpow_def_of_pos hβ]; ring
  have h_rhs_deriv : HasDerivAt (fun a ↦ β ^ (-a) * Real.Gamma a)
      (β ^ (-α) * Real.Gamma α * (Real.digamma α - Real.log β)) α :=
    (hβ_deriv.mul (hasDerivAt_gamma_of_pos hα)).congr_deriv (by ring)
  exact ⟨hint_F', hderiv_int.unique (h_rhs_deriv.congr_of_eventuallyEq h_rhs_eq)⟩

/-- For $\alpha > 0$ and $\beta > 0$, $\lambda \mapsto \ln \lambda$ is integrable under
`gammaMeasure α β`. -/
theorem integrable_log_gammaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Integrable Real.log (gammaMeasure α β) := by
  rw [integrable_gammaMeasure_iff_integrableOn_Ioi hα hβ]
  refine IntegrableOn.congr_fun
    (((hasDerivAt_gamma_integral_and_integrable hα hβ).1).const_mul (β ^ α / Real.Gamma α))
    (fun lam _ ↦ ?_) measurableSet_Ioi
  rw [smul_eq_mul]; ring

/-- **Logarithmic expectation under the Gamma distribution**: for $\alpha > 0$ and $\beta > 0$,
$\int \ln \lambda\,d\mathrm{Gamma}(\alpha, \beta) = \psi(\alpha) - \ln \beta$. -/
theorem integral_log_gammaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∫ lam : ℝ, Real.log lam ∂(gammaMeasure α β) = Real.digamma α - Real.log β := by
  rw [integral_gammaMeasure_eq_integral_Ioi hα hβ]
  have hcongr : EqOn
      (fun lam : ℝ ↦ (β ^ α / Real.Gamma α * lam ^ (α - 1) * Real.exp (-(β * lam))) •
        Real.log lam)
      (fun lam : ℝ ↦ (β ^ α / Real.Gamma α) *
        (lam ^ (α - 1) * Real.log lam * Real.exp (-(β * lam)))) (Ioi 0) :=
    fun lam _ ↦ by dsimp only; rw [smul_eq_mul]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    (hasDerivAt_gamma_integral_and_integrable hα hβ).2]
  have hΓ : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  have hβ_pow : β ^ α * β ^ (-α) = 1 := by
    rw [← Real.rpow_add hβ, add_neg_cancel, Real.rpow_zero]
  calc (β ^ α / Real.Gamma α) * (β ^ (-α) * Real.Gamma α * (Real.digamma α - Real.log β))
      = ((β ^ α * β ^ (-α)) * (Real.Gamma α / Real.Gamma α)) *
          (Real.digamma α - Real.log β) := by ring
    _ = Real.digamma α - Real.log β := by rw [hβ_pow, div_self hΓ, one_mul, one_mul]

end Papers.arxiv_2411_16829
