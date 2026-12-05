module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihad Fahs, Ibrahim Abou-Faycal, Ibrahim
   Issa, "Testing the Isotropic Cauchy Hypothesis", arXiv:2408.06269 (v1),
   https://arxiv.org/abs/2408.06269, DOI: https://doi.org/10.3390/e26121084. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_06269.FalseAlarmAsymptotics
public import Papers.arxiv_2408_06269.FalseAlarmIntegrals

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Asymptotic Limits of the False-Alarm Probability `P_F`

This module combines the Laplace-method representation from `FalseAlarmIntegrals` with the
quadratic rate comparisons, Gaussian change-of-variables identities, and tail bounds from
`FalseAlarmAsymptotics` to prove:

1. **Lemma 1 (`\label{lem:asymptotics}`, `P_F` part, `\eqref{eq:tailQ}`)**: under Regime `(R-i)`,
   $P_F \sim 2 Q\big(\sqrt{2 \ln(\eta_{\max} / \eta)}\big)$.
2. **Regime `(R-ii)` exponential bounds (`\eqref{eq:Q}` and `\eqref{eq:caseiiibd}`)**: whenever
   $(\eta / \eta_{\max})^{2 / (n + 1)} \to \kappa \in (0, 1)$, there exist constants
   $\kappa_1, \kappa_2, \kappa_3, \kappa_4 > 0$ with
   $\kappa_1 e^{-\kappa_2 n} / \sqrt{n} \le P_F \le \kappa_3 e^{-\kappa_4 n} / \sqrt{n}$
   eventually, and in particular $P_F \to 0$.

## Main declarations

* `Papers.«arxiv-2408.06269».tendsto_pFalseAlarm_div_regime1`: Lemma 1 asymptotic equivalence for
  $P_F$ under Regime `(R-i)`.
* `Papers.«arxiv-2408.06269».exists_bounds_pFalseAlarm_regime2`: two-sided exponential bounds
  for $P_F$ under Regime `(R-ii)`.
* `Papers.«arxiv-2408.06269».tendsto_pFalseAlarm_regime2`: convergence $P_F \to 0$ under
  Regime `(R-ii)`.

## Source correspondence

* `Arxiv.tex`:
  - Section 4.2 (`\label{lem:asymptotics}`), Eqs. `\eqref{eq:Lapmeth}`–`\eqref{eq:tailQ}`.
  - Section 4.3 (`\label{th:error}`, Case 2 proof), Eqs. `\eqref{eq:upperexpo}`–`\eqref{eq:Q}`
    and `\eqref{eq:lowerbdhigh}`–`\eqref{eq:caseiiibd}`.

-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Topology

open scoped Interval

namespace Papers.arxiv_2408_06269

private noncomputable def laplacePrefactor (n : ℕ) : ℝ :=
  (((n : ℝ) / 2 - 1) ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2)) *
    Real.exp (-((n : ℝ) / 2 - 1)) * Real.sqrt (4 * Real.pi / ((n : ℝ) - 2))

private lemma laplacePrefactor_div_sqrt_eq {n : ℕ} (hn : 3 ≤ n) :
    laplacePrefactor n / Real.sqrt (2 * Real.pi / ((n : ℝ) / 2 - 1)) =
      (((n : ℝ) / 2 - 1) ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2)) *
        Real.exp (-((n : ℝ) / 2 - 1)) := by
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hm_pos : 0 < (n : ℝ) / 2 - 1 := by linarith
  have h4eq : 4 * Real.pi / ((n : ℝ) - 2) = 2 * Real.pi / ((n : ℝ) / 2 - 1) := by
    field_simp [show (n : ℝ) - 2 ≠ 0 by linarith, hm_pos.ne']; ring
  have hsq_pos : 0 < Real.sqrt (2 * Real.pi / ((n : ℝ) / 2 - 1)) :=
    Real.sqrt_pos.mpr (by positivity)
  rw [laplacePrefactor, h4eq, mul_div_cancel_right₀ _ hsq_pos.ne']

private lemma exp_mul_log_sub_eq (m x : ℝ) :
    Real.exp (m * (Real.log x - x)) = Real.exp (-m) * Real.exp (-m * rateFn x) := by
  rw [← Real.exp_add, rateFn_apply]
  congr 1
  ring

private lemma pFalseAlarm_eq_rate_integral {n : ℕ} (hn : 3 ≤ n) {σ γ η : ℝ} (hσ : 0 < σ)
    (hγ : 0 < γ) (hη₀ : 0 < η) (hη : η ≤ etaMax n (xiParam σ γ)) :
    pFalseAlarm n σ γ η =
      (laplacePrefactor n / Real.sqrt (2 * Real.pi / ((n : ℝ) / 2 - 1))) *
        ((∫ x in Ioc 0 (2 * max 0 (rootR1Sq n (xiParam σ γ) η) /
            ((xiParam σ γ) ^ 2 * ((n : ℝ) - 2))),
            Real.exp (-((n : ℝ) / 2 - 1) * rateFn x)) +
          ∫ x in Ioi (2 * max 0 (rootR2Sq n (xiParam σ γ) η) /
              ((xiParam σ γ) ^ 2 * ((n : ℝ) - 2))),
            Real.exp (-((n : ℝ) / 2 - 1) * rateFn x)) := by
  let ξ := xiParam σ γ
  have hξ : 0 < ξ := xiParam_pos hσ hγ
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hm : (n : ℝ) / 2 - 1 > 0 := by linarith
  let m : ℝ := (n : ℝ) / 2 - 1
  let x₁ : ℝ := 2 * max 0 (rootR1Sq n ξ η) / (ξ ^ 2 * ((n : ℝ) - 2))
  let x₂ : ℝ := 2 * max 0 (rootR2Sq n ξ η) / (ξ ^ 2 * ((n : ℝ) - 2))
  have hx₁_nn : 0 ≤ x₁ := by
    have hn2 : 0 ≤ (n : ℝ) - 2 := by linarith
    positivity
  have h1 : ∫ x in (0 : ℝ)..x₁, Real.exp (m * (Real.log x - x)) =
      Real.exp (-m) * ∫ x in Ioc 0 x₁, Real.exp (-m * rateFn x) := by
    rw [intervalIntegral.integral_of_le hx₁_nn, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ exp_mul_log_sub_eq m x
  have h2 : ∫ x in Ioi x₂, Real.exp (m * (Real.log x - x)) =
      Real.exp (-m) * ∫ x in Ioi x₂, Real.exp (-m * rateFn x) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ exp_mul_log_sub_eq m x
  rw [pFalseAlarm_eq_laplace_integral hn hσ hγ hη₀ hη, laplacePrefactor_div_sqrt_eq hn]
  change (m ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2)) *
      ((∫ x in (0 : ℝ)..x₁, Real.exp (m * (Real.log x - x))) +
        ∫ x in Ioi x₂, Real.exp (m * (Real.log x - x))) =
    ((m ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2)) * Real.exp (-m)) *
      ((∫ x in Ioc 0 x₁, Real.exp (-m * rateFn x)) +
        ∫ x in Ioi x₂, Real.exp (-m * rateFn x))
  rw [h1, h2]
  ring

private lemma sqrt_mul_exp_div_gaussianQ_tendsto_zero {L : ℕ → ℝ}
    (hL_nn : ∀ᶠ n in atTop, 0 ≤ L n)
    (hL_div : Tendsto (fun n : ℕ ↦ L n / ((n : ℝ) + 1)) atTop (𝓝 0))
    {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦
        Real.sqrt (n : ℝ) * Real.exp (-(((n : ℝ) / 2 - 1) - 1) * c) /
          gaussianQ (Real.sqrt (2 * L n)))
      atTop (𝓝 0) := by
  let v : ℕ → ℝ := fun n ↦ Real.sqrt (2 * L n)
  let M : ℝ := 2 * Real.sqrt (2 * Real.pi) * Real.exp ((5 / 2) * c)
  have hdom : Tendsto (fun n : ℕ ↦
      M * (((n : ℝ) + 1) * Real.exp (-(c / 4) * ((n : ℝ) + 1)))) atTop (𝓝 0) := by
    have hn1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * Real.exp (-(c / 4) * ((n : ℝ) + 1)))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.rpow_one] using
        (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (c / 4) (by positivity)).comp hn1
    simpa only [mul_zero] using (tendsto_const_nhds (x := M)).mul h0
  refine squeeze_zero' (Eventually.of_forall fun n ↦ by
    exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _))
      (ProbabilityTheory.gaussianQ_nonneg _)) ?_ hdom
  filter_upwards [eventually_ge_atTop 1, hL_nn,
    hL_div.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < min (1 / 2) (c / 4)))] with
      n hn hLn hLbd
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1n_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hL_le1 : L n / ((n : ℝ) + 1) ≤ 1 / 2 := hLbd.trans (min_le_left _ _)
  have hL_lec : L n / ((n : ℝ) + 1) ≤ c / 4 := hLbd.trans (min_le_right _ _)
  have h2L_le : 2 * L n ≤ (n : ℝ) + 1 := by
    have := (div_le_iff₀ h1n_pos).mp hL_le1
    linarith
  have hv_nn : 0 ≤ v n := Real.sqrt_nonneg _
  have hv_sq : v n ^ 2 = 2 * L n := Real.sq_sqrt (mul_nonneg zero_le_two hLn)
  have hv_le : v n ≤ Real.sqrt ((n : ℝ) + 1) := Real.sqrt_le_sqrt h2L_le
  have hsn_le : Real.sqrt (n : ℝ) ≤ Real.sqrt ((n : ℝ) + 1) :=
    Real.sqrt_le_sqrt (by linarith)
  have hsqrt_le_add : Real.sqrt ((n : ℝ) + 1) ≤ (n : ℝ) + 1 := by
    nlinarith [Real.mul_self_sqrt h1n_pos.le]
  have hv1_le : v n + 1 ≤ 2 * Real.sqrt ((n : ℝ) + 1) := by
    have h1 : (1 : ℝ) ≤ Real.sqrt ((n : ℝ) + 1) := Real.one_le_sqrt.mpr (by linarith)
    linarith
  have hprod_le : Real.sqrt (n : ℝ) * (v n + 1) ≤ 2 * ((n : ℝ) + 1) := by
    calc
      Real.sqrt (n : ℝ) * (v n + 1)
        ≤ Real.sqrt ((n : ℝ) + 1) * (2 * Real.sqrt ((n : ℝ) + 1)) :=
          mul_le_mul hsn_le hv1_le (by positivity) (by positivity)
      _ = 2 * (Real.sqrt ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1)) := by ring
      _ = 2 * ((n : ℝ) + 1) := by rw [Real.mul_self_sqrt h1n_pos.le]
  have hbirn := ProbabilityTheory.two_mul_gaussianPDFReal_div_sqrt_add_lt_gaussianQ (v n)
  have hsq_add4 : Real.sqrt (v n ^ 2 + 4) ≤ v n + 2 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith⟩
  have hden_pos : 0 < Real.sqrt (v n ^ 2 + 4) + v n := by positivity
  have hden_le : Real.sqrt (v n ^ 2 + 4) + v n ≤ 2 * (v n + 1) := by linarith
  have hq_lb : (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-L n) / (v n + 1) <
      gaussianQ (v n) := by
    have hpdf : ProbabilityTheory.gaussianPDFReal 0 1 (v n) =
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-L n) := by
      rw [TauCeti.Probability.gaussianPDFReal_zero_one, hv_sq]
      congr 2; ring
    have h2 : (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-L n) / (v n + 1) ≤
        2 * ProbabilityTheory.gaussianPDFReal 0 1 (v n) / (Real.sqrt (v n ^ 2 + 4) + v n) := by
      rw [hpdf, div_le_div_iff₀ (by positivity) hden_pos]
      have hexp0 : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-L n) := by positivity
      calc
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-L n) * (Real.sqrt (v n ^ 2 + 4) + v n)
          ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-L n) * (2 * (v n + 1)) :=
            mul_le_mul_of_nonneg_left hden_le hexp0
        _ = 2 * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-L n)) * (v n + 1) := by ring
    exact h2.trans_lt hbirn
  have hinv_ub : (gaussianQ (v n))⁻¹ < Real.sqrt (2 * Real.pi) * (v n + 1) * Real.exp (L n) := by
    have hq_pos : 0 < gaussianQ (v n) := ProbabilityTheory.gaussianQ_pos _
    have hmul := (div_lt_iff₀ (by positivity : 0 < v n + 1)).mp hq_lb
    have h1 : 1 < (Real.sqrt (2 * Real.pi) * (v n + 1) * Real.exp (L n)) * gaussianQ (v n) := by
      have hexp : Real.exp (-L n) * Real.exp (L n) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have hpi : (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (2 * Real.pi) = 1 :=
        inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne'
      calc
        1 = ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-L n)) *
            (Real.sqrt (2 * Real.pi) * Real.exp (L n)) := by
          calc
            (1 : ℝ) = 1 * 1 := by ring
            _ = ((Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (2 * Real.pi)) *
                  (Real.exp (-L n) * Real.exp (L n)) := by rw [hpi, hexp]
            _ = _ := by ring
        _ < (gaussianQ (v n) * (v n + 1)) * (Real.sqrt (2 * Real.pi) * Real.exp (L n)) :=
          mul_lt_mul_of_pos_right hmul (by positivity)
        _ = (Real.sqrt (2 * Real.pi) * (v n + 1) * Real.exp (L n)) * gaussianQ (v n) := by ring
    exact (inv_lt_iff_one_lt_mul₀ hq_pos).mpr h1
  have hexp_bd : Real.exp (L n) * Real.exp (-(((n : ℝ) / 2 - 1) - 1) * c) ≤
      Real.exp ((5 / 2) * c) * Real.exp (-(c / 4) * ((n : ℝ) + 1)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hLc : L n ≤ (c / 4) * ((n : ℝ) + 1) := (div_le_iff₀ h1n_pos).mp hL_lec
    linarith
  have hnum_nn : 0 ≤ Real.sqrt (n : ℝ) * Real.exp (-(((n : ℝ) / 2 - 1) - 1) * c) := by positivity
  calc
    Real.sqrt (n : ℝ) * Real.exp (-(((n : ℝ) / 2 - 1) - 1) * c) / gaussianQ (v n)
      = (Real.sqrt (n : ℝ) * Real.exp (-(((n : ℝ) / 2 - 1) - 1) * c)) * (gaussianQ (v n))⁻¹ := by
        rw [div_eq_mul_inv]
    _ ≤ (Real.sqrt (n : ℝ) * Real.exp (-(((n : ℝ) / 2 - 1) - 1) * c)) *
          (Real.sqrt (2 * Real.pi) * (v n + 1) * Real.exp (L n)) :=
        mul_le_mul_of_nonneg_left hinv_ub.le hnum_nn
    _ = Real.sqrt (2 * Real.pi) * (Real.sqrt (n : ℝ) * (v n + 1)) *
          (Real.exp (L n) * Real.exp (-(((n : ℝ) / 2 - 1) - 1) * c)) := by ring
    _ ≤ Real.sqrt (2 * Real.pi) * (2 * ((n : ℝ) + 1)) *
          (Real.exp ((5 / 2) * c) * Real.exp (-(c / 4) * ((n : ℝ) + 1))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hprod_le (Real.sqrt_nonneg _)) hexp_bd
          (by positivity) (by positivity)
    _ = M * (((n : ℝ) + 1) * Real.exp (-(c / 4) * ((n : ℝ) + 1))) := by dsimp [M]; ring

private lemma pFalseAlarm_sandwich_at {n : ℕ} (hn : 4 ≤ n) {σ γ δ η v : ℝ}
    (hσ : 0 < σ) (hγ : 0 < γ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hη0 : 0 < η) (hηm : η < etaMax n (xiParam σ γ))
    (hx1_mem : 2 * max 0 (rootR1Sq n (xiParam σ γ) η) / ((xiParam σ γ) ^ 2 * ((n : ℝ) - 2)) ∈
      Ioo (1 - δ) (1 + δ))
    (hx2_mem : 2 * max 0 (rootR2Sq n (xiParam σ γ) η) / ((xiParam σ γ) ^ 2 * ((n : ℝ) - 2)) ∈
      Ioo (1 - δ) (1 + δ))
    (hPp : 0 < laplacePrefactor n) :
    let m : ℝ := (n : ℝ) / 2 - 1
    let ξ : ℝ := xiParam σ γ
    let x₁ : ℝ := 2 * max 0 (rootR1Sq n ξ η) / (ξ ^ 2 * ((n : ℝ) - 2))
    let x₂ : ℝ := 2 * max 0 (rootR2Sq n ξ η) / (ξ ^ 2 * ((n : ℝ) - 2))
    let u₁ : ℝ := -Real.sqrt m * sCoord x₁
    let u₂ : ℝ := Real.sqrt m * sCoord x₂
    (1 - δ) * (laplacePrefactor n * ((gaussianQ u₁ + gaussianQ u₂) / (2 * gaussianQ v))) -
      laplacePrefactor n *
        (gaussianQ (-Real.sqrt m * sCoord (1 - δ)) + gaussianQ (Real.sqrt m * sCoord (1 + δ))) /
        (2 * gaussianQ v) ≤ pFalseAlarm n σ γ η / (2 * gaussianQ v) ∧
    pFalseAlarm n σ γ η / (2 * gaussianQ v) ≤
      (1 + δ) * (laplacePrefactor n * ((gaussianQ u₁ + gaussianQ u₂) / (2 * gaussianQ v))) +
      (laplacePrefactor n * Real.sqrt (m / (2 * Real.pi))) *
        (Real.exp (-(m - 1) * rateFn (1 - δ)) +
          Real.exp 1 * Real.exp (-(m - 1) * rateFn (1 + δ))) /
        (2 * gaussianQ v) := by
  intro m ξ x₁ x₂ u₁ u₂
  have hn3 : 3 ≤ n := by omega
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hm1 : 1 ≤ m := by dsimp [m]; linarith
  have hm_pos : 0 < m := by linarith
  have h1mδ : 0 < 1 - δ := sub_pos.mpr hδ1
  have h1pδ : 0 < 1 + δ := by linarith
  have hx1_pos : 0 < x₁ := lt_of_lt_of_le h1mδ hx1_mem.1.le
  have hx2_pos : 0 < x₂ := lt_of_lt_of_le h1mδ hx2_mem.1.le
  have hpf := pFalseAlarm_eq_rate_integral hn3 hσ hγ hη0 hηm.le
  change pFalseAlarm n σ γ η =
      (laplacePrefactor n / Real.sqrt (2 * Real.pi / m)) *
        ((∫ x in Ioc 0 x₁, Real.exp (-m * rateFn x)) +
          ∫ x in Ioi x₂, Real.exp (-m * rateFn x)) at hpf
  let f : ℝ → ℝ := fun x ↦ Real.exp (-m * rateFn x)
  let g : ℝ → ℝ := fun x ↦ Real.exp (-m * rateFn x) * sCoordDeriv x
  have hf_nn : ∀ x : ℝ, 0 ≤ f x := fun x ↦ Real.exp_nonneg _
  have hg_nn : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ g x := fun x hx ↦
    mul_nonneg (hf_nn x) (sCoordDeriv_pos hx).le
  have hf_int0 : IntegrableOn f (Ioi 0) := integrableOn_exp_neg_mul_rateFn hm_pos le_rfl
  have hf_int_0_1d : IntegrableOn f (Ioc 0 (1 - δ)) := hf_int0.mono_set Ioc_subset_Ioi_self
  have hf_int_1d_x1 : IntegrableOn f (Ioc (1 - δ) x₁) :=
    hf_int0.mono_set fun _ hx ↦ lt_trans h1mδ hx.1
  have hf_int_x2_1p : IntegrableOn f (Ioc x₂ (1 + δ)) :=
    hf_int0.mono_set fun _ hx ↦ lt_trans hx2_pos hx.1
  have hf_int_1p_top : IntegrableOn f (Ioi (1 + δ)) :=
    integrableOn_exp_neg_mul_rateFn hm_pos h1pδ.le
  obtain ⟨hg_int_1d, hg_val_1d⟩ := integral_Ioc_gaussian_sCoord hm_pos h1mδ
  obtain ⟨hg_int_x1, hg_val_x1⟩ := integral_Ioc_gaussian_sCoord hm_pos hx1_pos
  obtain ⟨hg_int_x2, hg_val_x2⟩ := integral_Ioi_gaussian_sCoord hm_pos hx2_pos
  obtain ⟨hg_int_1p, hg_val_1p⟩ := integral_Ioi_gaussian_sCoord hm_pos h1pδ
  have hg_int_1d_x1 : IntegrableOn g (Ioc (1 - δ) x₁) :=
    hg_int_x1.mono_set (Ioc_subset_Ioc_left h1mδ.le)
  have hg_int_x2_1p : IntegrableOn g (Ioc x₂ (1 + δ)) :=
    hg_int_x2.mono_set Ioc_subset_Ioi_self
  have hdisjL : Disjoint (Ioc 0 (1 - δ)) (Ioc (1 - δ) x₁) :=
    disjoint_left.mpr fun _ h1 h2 ↦ (h1.2.trans_lt h2.1).false
  have hf_splitL : ∫ x in Ioc 0 x₁, f x =
      (∫ x in Ioc 0 (1 - δ), f x) + ∫ x in Ioc (1 - δ) x₁, f x := by
    rw [← Ioc_union_Ioc_eq_Ioc h1mδ.le hx1_mem.1.le]
    exact setIntegral_union hdisjL measurableSet_Ioc hf_int_0_1d hf_int_1d_x1
  have hg_splitL : ∫ x in Ioc 0 x₁, g x =
      (∫ x in Ioc 0 (1 - δ), g x) + ∫ x in Ioc (1 - δ) x₁, g x := by
    rw [← Ioc_union_Ioc_eq_Ioc h1mδ.le hx1_mem.1.le]
    exact setIntegral_union hdisjL measurableSet_Ioc hg_int_1d hg_int_1d_x1
  have hf_splitR : ∫ x in Ioi x₂, f x =
      (∫ x in Ioc x₂ (1 + δ), f x) + ∫ x in Ioi (1 + δ), f x := by
    rw [← Ioc_union_Ioi_eq_Ioi hx2_mem.2.le]
    exact setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hf_int_x2_1p hf_int_1p_top
  have hg_splitR : ∫ x in Ioi x₂, g x =
      (∫ x in Ioc x₂ (1 + δ), g x) + ∫ x in Ioi (1 + δ), g x := by
    rw [← Ioc_union_Ioi_eq_Ioi hx2_mem.2.le]
    exact setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hg_int_x2_1p hg_int_1p
  have hmidL_lo : (1 - δ) * ∫ x in Ioc (1 - δ) x₁, g x ≤ ∫ x in Ioc (1 - δ) x₁, f x := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hg_int_1d_x1.const_mul (1 - δ)) hf_int_1d_x1
      measurableSet_Ioc fun x hx ↦ ?_
    have hmem : x ∈ Icc (1 - δ) (1 + δ) := ⟨hx.1.le, hx.2.trans hx1_mem.2.le⟩
    have hs := (mul_sCoordDeriv_le_one_le hδ0 hδ1 hmem).1
    calc
      (1 - δ) * g x = f x * ((1 - δ) * sCoordDeriv x) := by dsimp [f, g]; ring
      _ ≤ f x * 1 := mul_le_mul_of_nonneg_left hs (hf_nn x)
      _ = f x := mul_one _
  have hmidL_hi : ∫ x in Ioc (1 - δ) x₁, f x ≤ (1 + δ) * ∫ x in Ioc (1 - δ) x₁, g x := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hf_int_1d_x1 (hg_int_1d_x1.const_mul (1 + δ))
      measurableSet_Ioc fun x hx ↦ ?_
    have hmem : x ∈ Icc (1 - δ) (1 + δ) := ⟨hx.1.le, hx.2.trans hx1_mem.2.le⟩
    have hs := (mul_sCoordDeriv_le_one_le hδ0 hδ1 hmem).2
    calc
      f x = f x * 1 := (mul_one _).symm
      _ ≤ f x * ((1 + δ) * sCoordDeriv x) := mul_le_mul_of_nonneg_left hs (hf_nn x)
      _ = (1 + δ) * g x := by dsimp [f, g]; ring
  have hmidR_lo : (1 - δ) * ∫ x in Ioc x₂ (1 + δ), g x ≤ ∫ x in Ioc x₂ (1 + δ), f x := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hg_int_x2_1p.const_mul (1 - δ)) hf_int_x2_1p
      measurableSet_Ioc fun x hx ↦ ?_
    have hmem : x ∈ Icc (1 - δ) (1 + δ) := ⟨hx2_mem.1.le.trans hx.1.le, hx.2⟩
    have hs := (mul_sCoordDeriv_le_one_le hδ0 hδ1 hmem).1
    calc
      (1 - δ) * g x = f x * ((1 - δ) * sCoordDeriv x) := by dsimp [f, g]; ring
      _ ≤ f x * 1 := mul_le_mul_of_nonneg_left hs (hf_nn x)
      _ = f x := mul_one _
  have hmidR_hi : ∫ x in Ioc x₂ (1 + δ), f x ≤ (1 + δ) * ∫ x in Ioc x₂ (1 + δ), g x := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hf_int_x2_1p (hg_int_x2_1p.const_mul (1 + δ))
      measurableSet_Ioc fun x hx ↦ ?_
    have hmem : x ∈ Icc (1 - δ) (1 + δ) := ⟨hx2_mem.1.le.trans hx.1.le, hx.2⟩
    have hs := (mul_sCoordDeriv_le_one_le hδ0 hδ1 hmem).2
    calc
      f x = f x * 1 := (mul_one _).symm
      _ ≤ f x * ((1 + δ) * sCoordDeriv x) := mul_le_mul_of_nonneg_left hs (hf_nn x)
      _ = (1 + δ) * g x := by dsimp [f, g]; ring
  have hsq_m : Real.sqrt (2 * Real.pi / m) = Real.sqrt (2 * Real.pi) / Real.sqrt m :=
    Real.sqrt_div (by positivity) m
  have hc_inv : (Real.sqrt m / Real.sqrt (2 * Real.pi))⁻¹ = Real.sqrt (2 * Real.pi / m) := by
    rw [hsq_m, inv_div]
  have hg_x1_eq : ∫ x in Ioc 0 x₁, g x = Real.sqrt (2 * Real.pi / m) * gaussianQ u₁ := by
    dsimp [u₁]
    rw [← hg_val_x1, ← mul_assoc, ← hc_inv, inv_mul_cancel₀ (by positivity), one_mul]
  have hg_1d_eq : ∫ x in Ioc 0 (1 - δ), g x =
      Real.sqrt (2 * Real.pi / m) * gaussianQ (-Real.sqrt m * sCoord (1 - δ)) := by
    rw [← hg_val_1d, ← mul_assoc, ← hc_inv, inv_mul_cancel₀ (by positivity), one_mul]
  have hg_x2_eq : ∫ x in Ioi x₂, g x = Real.sqrt (2 * Real.pi / m) * gaussianQ u₂ := by
    dsimp [u₂]
    rw [← hg_val_x2, ← mul_assoc, ← hc_inv, inv_mul_cancel₀ (by positivity), one_mul]
  have hg_1p_eq : ∫ x in Ioi (1 + δ), g x =
      Real.sqrt (2 * Real.pi / m) * gaussianQ (Real.sqrt m * sCoord (1 + δ)) := by
    rw [← hg_val_1p, ← mul_assoc, ← hc_inv, inv_mul_cancel₀ (by positivity), one_mul]
  have h0L_nn : 0 ≤ ∫ x in Ioc 0 (1 - δ), f x :=
    setIntegral_nonneg measurableSet_Ioc fun x _ ↦ hf_nn x
  have h0R_nn : 0 ≤ ∫ x in Ioi (1 + δ), f x :=
    setIntegral_nonneg measurableSet_Ioi fun x _ ↦ hf_nn x
  have hg_1d_nn : 0 ≤ ∫ x in Ioc 0 (1 - δ), g x :=
    setIntegral_nonneg measurableSet_Ioc fun x hx ↦ hg_nn x hx.1
  have hg_1p_nn : 0 ≤ ∫ x in Ioi (1 + δ), g x :=
    setIntegral_nonneg measurableSet_Ioi fun x hx ↦ hg_nn x (lt_trans h1pδ hx)
  have hg_midL : (∫ x in Ioc 0 x₁, g x) - ∫ x in Ioc 0 (1 - δ), g x =
      ∫ x in Ioc (1 - δ) x₁, g x := by
    rw [hg_splitL, add_sub_cancel_left]
  have hg_midR : (∫ x in Ioi x₂, g x) - ∫ x in Ioi (1 + δ), g x =
      ∫ x in Ioc x₂ (1 + δ), g x := by
    rw [hg_splitR, add_sub_cancel_right]
  have hIL_lo : (1 - δ) * Real.sqrt (2 * Real.pi / m) *
      (gaussianQ u₁ - gaussianQ (-Real.sqrt m * sCoord (1 - δ))) ≤
      ∫ x in Ioc 0 x₁, f x := by
    calc
      (1 - δ) * Real.sqrt (2 * Real.pi / m) *
          (gaussianQ u₁ - gaussianQ (-Real.sqrt m * sCoord (1 - δ)))
        = (1 - δ) * (Real.sqrt (2 * Real.pi / m) * gaussianQ u₁ -
            Real.sqrt (2 * Real.pi / m) * gaussianQ (-Real.sqrt m * sCoord (1 - δ))) := by ring
      _ = (1 - δ) * ((∫ x in Ioc 0 x₁, g x) - ∫ x in Ioc 0 (1 - δ), g x) := by
          rw [hg_x1_eq, hg_1d_eq]
      _ = (1 - δ) * ∫ x in Ioc (1 - δ) x₁, g x := by rw [hg_midL]
      _ ≤ ∫ x in Ioc (1 - δ) x₁, f x := hmidL_lo
      _ ≤ (∫ x in Ioc 0 (1 - δ), f x) + ∫ x in Ioc (1 - δ) x₁, f x :=
          le_add_of_nonneg_left h0L_nn
      _ = ∫ x in Ioc 0 x₁, f x := hf_splitL.symm
  have hIR_lo : (1 - δ) * Real.sqrt (2 * Real.pi / m) *
      (gaussianQ u₂ - gaussianQ (Real.sqrt m * sCoord (1 + δ))) ≤
      ∫ x in Ioi x₂, f x := by
    calc
      (1 - δ) * Real.sqrt (2 * Real.pi / m) *
          (gaussianQ u₂ - gaussianQ (Real.sqrt m * sCoord (1 + δ)))
        = (1 - δ) * (Real.sqrt (2 * Real.pi / m) * gaussianQ u₂ -
            Real.sqrt (2 * Real.pi / m) * gaussianQ (Real.sqrt m * sCoord (1 + δ))) := by ring
      _ = (1 - δ) * ((∫ x in Ioi x₂, g x) - ∫ x in Ioi (1 + δ), g x) := by
          rw [hg_x2_eq, hg_1p_eq]
      _ = (1 - δ) * ∫ x in Ioc x₂ (1 + δ), g x := by rw [hg_midR]
      _ ≤ ∫ x in Ioc x₂ (1 + δ), f x := hmidR_lo
      _ ≤ (∫ x in Ioc x₂ (1 + δ), f x) + ∫ x in Ioi (1 + δ), f x :=
          le_add_of_nonneg_right h0R_nn
      _ = ∫ x in Ioi x₂, f x := hf_splitR.symm
  have htail_L : ∫ x in Ioc 0 (1 - δ), f x ≤ Real.exp (-(m - 1) * rateFn (1 - δ)) :=
    integral_Ioc_exp_neg_mul_rateFn_le hm1 hδ0 hδ1
  have htail_R : ∫ x in Ioi (1 + δ), f x ≤ Real.exp 1 * Real.exp (-(m - 1) * rateFn (1 + δ)) :=
    integral_Ioi_exp_neg_mul_rateFn_le hm1 hδ0
  have hIL_hi : ∫ x in Ioc 0 x₁, f x ≤
      (1 + δ) * Real.sqrt (2 * Real.pi / m) * gaussianQ u₁ +
        Real.exp (-(m - 1) * rateFn (1 - δ)) := by
    have hg_le : ∫ x in Ioc (1 - δ) x₁, g x ≤ ∫ x in Ioc 0 x₁, g x := by
      rw [hg_splitL]
      exact le_add_of_nonneg_left hg_1d_nn
    calc
      ∫ x in Ioc 0 x₁, f x
        = (∫ x in Ioc 0 (1 - δ), f x) + ∫ x in Ioc (1 - δ) x₁, f x := hf_splitL
      _ ≤ Real.exp (-(m - 1) * rateFn (1 - δ)) + (1 + δ) * ∫ x in Ioc (1 - δ) x₁, g x :=
          add_le_add htail_L hmidL_hi
      _ ≤ Real.exp (-(m - 1) * rateFn (1 - δ)) + (1 + δ) * ∫ x in Ioc 0 x₁, g x :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hg_le (by linarith))
      _ = (1 + δ) * Real.sqrt (2 * Real.pi / m) * gaussianQ u₁ +
            Real.exp (-(m - 1) * rateFn (1 - δ)) := by
          rw [hg_x1_eq]; ring
  have hIR_hi : ∫ x in Ioi x₂, f x ≤
      (1 + δ) * Real.sqrt (2 * Real.pi / m) * gaussianQ u₂ +
        Real.exp 1 * Real.exp (-(m - 1) * rateFn (1 + δ)) := by
    have hg_le : ∫ x in Ioc x₂ (1 + δ), g x ≤ ∫ x in Ioi x₂, g x := by
      rw [hg_splitR]
      exact le_add_of_nonneg_right hg_1p_nn
    calc
      ∫ x in Ioi x₂, f x
        = (∫ x in Ioc x₂ (1 + δ), f x) + ∫ x in Ioi (1 + δ), f x := hf_splitR
      _ ≤ (1 + δ) * (∫ x in Ioc x₂ (1 + δ), g x) +
            Real.exp 1 * Real.exp (-(m - 1) * rateFn (1 + δ)) :=
          add_le_add hmidR_hi htail_R
      _ ≤ (1 + δ) * (∫ x in Ioi x₂, g x) +
            Real.exp 1 * Real.exp (-(m - 1) * rateFn (1 + δ)) :=
          add_le_add (mul_le_mul_of_nonneg_left hg_le h1pδ.le) le_rfl
      _ = (1 + δ) * Real.sqrt (2 * Real.pi / m) * gaussianQ u₂ +
            Real.exp 1 * Real.exp (-(m - 1) * rateFn (1 + δ)) := by
          rw [hg_x2_eq]; ring
  have hsq_div_pos : 0 < Real.sqrt (2 * Real.pi / m) := Real.sqrt_pos.mpr (by positivity)
  have hpref_nn : 0 ≤ laplacePrefactor n / Real.sqrt (2 * Real.pi / m) :=
    div_nonneg hPp.le hsq_div_pos.le
  have hsq_prod : (laplacePrefactor n / Real.sqrt (2 * Real.pi / m)) *
      Real.sqrt (2 * Real.pi / m) = laplacePrefactor n :=
    div_mul_cancel₀ _ hsq_div_pos.ne'
  have hsq_inv : laplacePrefactor n / Real.sqrt (2 * Real.pi / m) =
      laplacePrefactor n * Real.sqrt (m / (2 * Real.pi)) := by
    rw [Real.sqrt_div (by positivity) m, Real.sqrt_div hm_pos.le (2 * Real.pi),
      div_div_eq_mul_div, mul_div_assoc']
  have hq_pos : 0 < 2 * gaussianQ v := mul_pos zero_lt_two (ProbabilityTheory.gaussianQ_pos _)
  have hq_tail_nn : 0 ≤ laplacePrefactor n *
      (gaussianQ (-Real.sqrt m * sCoord (1 - δ)) + gaussianQ (Real.sqrt m * sCoord (1 + δ))) :=
    mul_nonneg hPp.le
      (add_nonneg (ProbabilityTheory.gaussianQ_nonneg _) (ProbabilityTheory.gaussianQ_nonneg _))
  have htail_le : (1 - δ) * (laplacePrefactor n *
        (gaussianQ (-Real.sqrt m * sCoord (1 - δ)) +
          gaussianQ (Real.sqrt m * sCoord (1 + δ)))) ≤
      laplacePrefactor n *
        (gaussianQ (-Real.sqrt m * sCoord (1 - δ)) +
          gaussianQ (Real.sqrt m * sCoord (1 + δ))) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (by linarith : 1 - δ ≤ 1) hq_tail_nn
  have hpf_lo : (1 - δ) * (laplacePrefactor n * (gaussianQ u₁ + gaussianQ u₂)) -
      laplacePrefactor n *
        (gaussianQ (-Real.sqrt m * sCoord (1 - δ)) + gaussianQ (Real.sqrt m * sCoord (1 + δ))) ≤
      pFalseAlarm n σ γ η := by
    rw [hpf]
    have hmul := mul_le_mul_of_nonneg_left (add_le_add hIL_lo hIR_lo) hpref_nn
    calc
      (1 - δ) * (laplacePrefactor n * (gaussianQ u₁ + gaussianQ u₂)) -
          laplacePrefactor n *
            (gaussianQ (-Real.sqrt m * sCoord (1 - δ)) +
              gaussianQ (Real.sqrt m * sCoord (1 + δ)))
        ≤ (1 - δ) * (laplacePrefactor n * (gaussianQ u₁ + gaussianQ u₂)) -
            (1 - δ) * (laplacePrefactor n *
              (gaussianQ (-Real.sqrt m * sCoord (1 - δ)) +
                gaussianQ (Real.sqrt m * sCoord (1 + δ)))) :=
          sub_le_sub_left htail_le _
      _ = ((laplacePrefactor n / Real.sqrt (2 * Real.pi / m)) * Real.sqrt (2 * Real.pi / m)) *
            ((1 - δ) * (gaussianQ u₁ - gaussianQ (-Real.sqrt m * sCoord (1 - δ))) +
              (1 - δ) * (gaussianQ u₂ - gaussianQ (Real.sqrt m * sCoord (1 + δ)))) := by
          rw [hsq_prod]; ring
      _ = (laplacePrefactor n / Real.sqrt (2 * Real.pi / m)) *
            ((1 - δ) * Real.sqrt (2 * Real.pi / m) *
              (gaussianQ u₁ - gaussianQ (-Real.sqrt m * sCoord (1 - δ))) +
              (1 - δ) * Real.sqrt (2 * Real.pi / m) *
                (gaussianQ u₂ - gaussianQ (Real.sqrt m * sCoord (1 + δ)))) := by ring
      _ ≤ (laplacePrefactor n / Real.sqrt (2 * Real.pi / m)) *
            ((∫ x in Ioc 0 x₁, f x) + ∫ x in Ioi x₂, f x) := hmul
  have hpf_hi : pFalseAlarm n σ γ η ≤
      (1 + δ) * (laplacePrefactor n * (gaussianQ u₁ + gaussianQ u₂)) +
        (laplacePrefactor n * Real.sqrt (m / (2 * Real.pi))) *
          (Real.exp (-(m - 1) * rateFn (1 - δ)) +
            Real.exp 1 * Real.exp (-(m - 1) * rateFn (1 + δ))) := by
    rw [hpf]
    have hmul := mul_le_mul_of_nonneg_left (add_le_add hIL_hi hIR_hi) hpref_nn
    refine hmul.trans_eq ?_
    calc
      (laplacePrefactor n / Real.sqrt (2 * Real.pi / m)) *
          ((1 + δ) * Real.sqrt (2 * Real.pi / m) * gaussianQ u₁ +
            Real.exp (-(m - 1) * rateFn (1 - δ)) +
            ((1 + δ) * Real.sqrt (2 * Real.pi / m) * gaussianQ u₂ +
              Real.exp 1 * Real.exp (-(m - 1) * rateFn (1 + δ))))
        = (1 + δ) * ((laplacePrefactor n / Real.sqrt (2 * Real.pi / m)) *
              Real.sqrt (2 * Real.pi / m) * (gaussianQ u₁ + gaussianQ u₂)) +
            (laplacePrefactor n / Real.sqrt (2 * Real.pi / m)) *
              (Real.exp (-(m - 1) * rateFn (1 - δ)) +
                Real.exp 1 * Real.exp (-(m - 1) * rateFn (1 + δ))) := by ring
      _ = (1 + δ) * (laplacePrefactor n * (gaussianQ u₁ + gaussianQ u₂)) +
            (laplacePrefactor n * Real.sqrt (m / (2 * Real.pi))) *
              (Real.exp (-(m - 1) * rateFn (1 - δ)) +
                Real.exp 1 * Real.exp (-(m - 1) * rateFn (1 + δ))) := by
          rw [hsq_prod, hsq_inv]
  refine ⟨?_, ?_⟩
  · refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right hpf_lo hq_pos.le)
    ring
  · refine (div_le_div_of_nonneg_right hpf_hi hq_pos.le).trans_eq ?_
    ring

/-- Lemma 1 (`\label{lem:asymptotics}`, `P_F` part, `\eqref{eq:tailQ}`): under Regime `(R-i)`,
`P_F ~ 2 * Q (√(2 * ln (η_max / η)))`. -/
theorem tendsto_pFalseAlarm_div_regime1 {σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) {η : ℕ → ℝ}
    (hη : ∀ᶠ n in atTop, 0 < η n ∧ η n < etaMax n (xiParam σ γ))
    (hreg : Tendsto (fun n : ℕ ↦
        (η n / etaMax n (xiParam σ γ)) ^ ((2 : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ ↦ pFalseAlarm n σ γ (η n) /
      (2 * gaussianQ (Real.sqrt (2 * Real.log (etaMax n (xiParam σ γ) / η n)))))
      atTop (𝓝 1) := by
  let ξ := xiParam σ γ
  have hξ : 0 < ξ := xiParam_pos hσ hγ
  let m : ℕ → ℝ := fun n ↦ (n : ℝ) / 2 - 1
  let x₁ : ℕ → ℝ := fun n ↦ 2 * max 0 (rootR1Sq n ξ (η n)) / (ξ ^ 2 * ((n : ℝ) - 2))
  let x₂ : ℕ → ℝ := fun n ↦ 2 * max 0 (rootR2Sq n ξ (η n)) / (ξ ^ 2 * ((n : ℝ) - 2))
  let L : ℕ → ℝ := fun n ↦ Real.log (etaMax n ξ / η n)
  let v : ℕ → ℝ := fun n ↦ Real.sqrt (2 * L n)
  let u₁ : ℕ → ℝ := fun n ↦ -Real.sqrt (m n) * sCoord (x₁ n)
  let u₂ : ℕ → ℝ := fun n ↦ Real.sqrt (m n) * sCoord (x₂ n)
  obtain ⟨hx1_lim, hx2_lim, _, _⟩ := eventually_scaledRoots_regime1 hξ hη hreg
  obtain ⟨hL_div, hx1_diff, hx2_diff, hmin1, hmin2⟩ := tendsto_rate_sub_log_regime1 hξ hη hreg
  have hL_nn : ∀ᶠ n in atTop, 0 ≤ L n := by
    filter_upwards [hη] with n ⟨hn₀, hnm⟩
    exact (Real.log_pos ((one_lt_div hn₀).mpr hnm)).le
  have hP_lim : Tendsto laplacePrefactor atTop (𝓝 1) := tendsto_laplace_prefactor
  have hu1_sq : Tendsto (fun n ↦ u₁ n ^ 2 - v n ^ 2) atTop (𝓝 0) := by
    have h2 := hx1_diff.const_mul 2
    rw [mul_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 3, hx1_lim.eventually (Ioi_mem_nhds (by norm_num :
      (1 / 2 : ℝ) < 1)), hL_nn] with n hn hx1_pos hLn
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hm_pos : 0 < m n := by dsimp [m]; linarith
    have hx1_pos' : 0 < x₁ n := lt_trans (by norm_num) hx1_pos
    have hsq_v : v n ^ 2 = 2 * L n := Real.sq_sqrt (mul_nonneg zero_le_two hLn)
    dsimp [u₁]
    rw [mul_pow, neg_sq, Real.sq_sqrt hm_pos.le,
      show m n * sCoord (x₁ n) ^ 2 = 2 * m n * (sCoord (x₁ n) ^ 2 / 2) by ring,
      sCoord_sq_div_two hx1_pos', hsq_v]
    ring
  have hu2_sq : Tendsto (fun n ↦ u₂ n ^ 2 - v n ^ 2) atTop (𝓝 0) := by
    have h2 := hx2_diff.const_mul 2
    rw [mul_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 3, hx2_lim.eventually (Ioi_mem_nhds (by norm_num :
      (1 / 2 : ℝ) < 1)), hL_nn] with n hn hx2_pos hLn
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hm_pos : 0 < m n := by dsimp [m]; linarith
    have hx2_pos' : 0 < x₂ n := lt_trans (by norm_num) hx2_pos
    have hsq_v : v n ^ 2 = 2 * L n := Real.sq_sqrt (mul_nonneg zero_le_two hLn)
    dsimp [u₂]
    rw [mul_pow, Real.sq_sqrt hm_pos.le,
      show m n * sCoord (x₂ n) ^ 2 = 2 * m n * (sCoord (x₂ n) ^ 2 / 2) by ring,
      sCoord_sq_div_two hx2_pos', hsq_v]
    ring
  have hq1 : Tendsto (fun n ↦ gaussianQ (u₁ n) / gaussianQ (v n)) atTop (𝓝 1) :=
    tendsto_gaussianQ_div_of_sq_sub (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _) hu1_sq hmin1
  have hq2 : Tendsto (fun n ↦ gaussianQ (u₂ n) / gaussianQ (v n)) atTop (𝓝 1) :=
    tendsto_gaussianQ_div_of_sq_sub (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _) hu2_sq hmin2
  have hmain : Tendsto (fun n ↦ laplacePrefactor n *
      ((gaussianQ (u₁ n) + gaussianQ (u₂ n)) / (2 * gaussianQ (v n)))) atTop (𝓝 1) := by
    have hsum : Tendsto (fun n ↦
        (gaussianQ (u₁ n) / gaussianQ (v n) + gaussianQ (u₂ n) / gaussianQ (v n)) / 2)
        atTop (𝓝 1) := by
      simpa only [show ((1 : ℝ) + 1) / 2 = 1 by norm_num] using (hq1.add hq2).div_const 2
    have hmul := hP_lim.mul hsum
    rw [mul_one] at hmul
    refine hmul.congr fun n ↦ ?_
    ring
  let ratio : ℕ → ℝ := fun n ↦ pFalseAlarm n σ γ (η n) / (2 * gaussianQ (v n))
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := min (ε / 3) (1 / 4)
  have hδ0 : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ12 : δ < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hδ1 : δ < 1 := lt_trans hδ12 (by norm_num)
  have h1mδ : 0 < 1 - δ := by linarith
  have h1pδ : 1 < 1 + δ := by linarith
  have hc_lo_pos : 0 < rateFn (1 - δ) := rateFn_pos h1mδ (by linarith)
  have hc_hi_pos : 0 < rateFn (1 + δ) := rateFn_pos (by linarith) (by linarith)
  have herr_tail_lo := sqrt_mul_exp_div_gaussianQ_tendsto_zero hL_nn hL_div hc_lo_pos
  have herr_tail_hi := sqrt_mul_exp_div_gaussianQ_tendsto_zero hL_nn hL_div hc_hi_pos
  have hsand : (∀ᶠ n in atTop, 1 - 2 * δ ≤ ratio n) ∧
      (∀ᶠ n in atTop, ratio n ≤ 1 + 2 * δ) := by
    have hq_lo_bound : ∀ᶠ n in atTop,
        laplacePrefactor n *
          (gaussianQ (-Real.sqrt (m n) * sCoord (1 - δ)) +
            gaussianQ (Real.sqrt (m n) * sCoord (1 + δ))) /
          (2 * gaussianQ (v n)) ≤ δ / 4 := by
      have hq1_small : Tendsto (fun n ↦ laplacePrefactor n *
          gaussianQ (-Real.sqrt (m n) * sCoord (1 - δ)) / (2 * gaussianQ (v n))) atTop (𝓝 0) := by
        have hdom : Tendsto (fun n : ℕ ↦ (laplacePrefactor n / 2) *
            (Real.sqrt (n : ℝ) * Real.exp (-(m n - 1) * rateFn (1 - δ)) / gaussianQ (v n)))
            atTop (𝓝 0) := by
          simpa only [mul_zero] using (hP_lim.div_const 2).mul herr_tail_lo
        refine squeeze_zero_norm' ?_ hdom
        filter_upwards [eventually_ge_atTop 4,
          hP_lim.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn hPp
        have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hm1 : 1 ≤ m n := by dsimp [m]; linarith
        have hm_pos : 0 < m n := by linarith
        have hsn : 1 ≤ Real.sqrt (n : ℝ) := Real.one_le_sqrt.mpr (by linarith)
        have hsc_neg : sCoord (1 - δ) < 0 := sCoord_neg_of_lt h1mδ (by linarith)
        have harg_nn : 0 ≤ -Real.sqrt (m n) * sCoord (1 - δ) :=
          mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (Real.sqrt_nonneg _)) hsc_neg.le
        have hq_exp := ProbabilityTheory.gaussianQ_le_half_mul_exp_neg_sq_div_two harg_nn
        have harg_sq : -(-Real.sqrt (m n) * sCoord (1 - δ)) ^ 2 / 2 = -m n * rateFn (1 - δ) := by
          rw [mul_pow, neg_sq, Real.sq_sqrt hm_pos.le]
          rw [show -(m n * sCoord (1 - δ) ^ 2) / 2 = -m n * (sCoord (1 - δ) ^ 2 / 2) by ring,
            sCoord_sq_div_two h1mδ]
        rw [harg_sq] at hq_exp
        have hexp_le : Real.exp (-m n * rateFn (1 - δ)) ≤
            Real.exp (-(m n - 1) * rateFn (1 - δ)) :=
          Real.exp_le_exp.mpr (by nlinarith [hc_lo_pos])
        have hq_bd : gaussianQ (-Real.sqrt (m n) * sCoord (1 - δ)) ≤
            Real.sqrt (n : ℝ) * Real.exp (-(m n - 1) * rateFn (1 - δ)) := by
          calc
            gaussianQ (-Real.sqrt (m n) * sCoord (1 - δ))
              ≤ 1 / 2 * Real.exp (-m n * rateFn (1 - δ)) := hq_exp
            _ ≤ 1 * Real.exp (-(m n - 1) * rateFn (1 - δ)) := by
                nlinarith [Real.exp_pos (-m n * rateFn (1 - δ))]
            _ ≤ Real.sqrt (n : ℝ) * Real.exp (-(m n - 1) * rateFn (1 - δ)) :=
              mul_le_mul_of_nonneg_right hsn (Real.exp_nonneg _)
        rw [Real.norm_of_nonneg
          (div_nonneg (mul_nonneg hPp.le (ProbabilityTheory.gaussianQ_nonneg _))
            (mul_nonneg zero_le_two (ProbabilityTheory.gaussianQ_nonneg _)))]
        have hqpos : 0 < gaussianQ (v n) := ProbabilityTheory.gaussianQ_pos _
        calc
          laplacePrefactor n * gaussianQ (-Real.sqrt (m n) * sCoord (1 - δ)) /
              (2 * gaussianQ (v n))
            ≤ laplacePrefactor n *
                (Real.sqrt (n : ℝ) * Real.exp (-(m n - 1) * rateFn (1 - δ))) /
                (2 * gaussianQ (v n)) := by
              refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hq_bd hPp.le)
                (by positivity)
          _ = (laplacePrefactor n / 2) *
                (Real.sqrt (n : ℝ) * Real.exp (-(m n - 1) * rateFn (1 - δ)) / gaussianQ (v n)) := by
              ring
      have hq2_small : Tendsto (fun n ↦ laplacePrefactor n *
          gaussianQ (Real.sqrt (m n) * sCoord (1 + δ)) / (2 * gaussianQ (v n))) atTop (𝓝 0) := by
        have hdom : Tendsto (fun n : ℕ ↦ (laplacePrefactor n / 2) *
            (Real.sqrt (n : ℝ) * Real.exp (-(m n - 1) * rateFn (1 + δ)) / gaussianQ (v n)))
            atTop (𝓝 0) := by
          simpa only [mul_zero] using (hP_lim.div_const 2).mul herr_tail_hi
        refine squeeze_zero_norm' ?_ hdom
        filter_upwards [eventually_ge_atTop 4,
          hP_lim.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn hPp
        have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hsn : 1 ≤ Real.sqrt (n : ℝ) := Real.one_le_sqrt.mpr (by linarith)
        have hm_pos : 0 < m n := by dsimp [m]; linarith
        have hsc_pos : 0 < sCoord (1 + δ) := sCoord_pos_of_gt h1pδ
        have harg_nn : 0 ≤ Real.sqrt (m n) * sCoord (1 + δ) :=
          mul_nonneg (Real.sqrt_nonneg _) hsc_pos.le
        have hq_exp := ProbabilityTheory.gaussianQ_le_half_mul_exp_neg_sq_div_two harg_nn
        have harg_sq : -(Real.sqrt (m n) * sCoord (1 + δ)) ^ 2 / 2 = -m n * rateFn (1 + δ) := by
          rw [mul_pow, Real.sq_sqrt hm_pos.le]
          rw [show -(m n * sCoord (1 + δ) ^ 2) / 2 = -m n * (sCoord (1 + δ) ^ 2 / 2) by ring,
            sCoord_sq_div_two (by linarith)]
        rw [harg_sq] at hq_exp
        have hexp_le : Real.exp (-m n * rateFn (1 + δ)) ≤
            Real.exp (-(m n - 1) * rateFn (1 + δ)) :=
          Real.exp_le_exp.mpr (by nlinarith [hc_hi_pos])
        have hq_bd : gaussianQ (Real.sqrt (m n) * sCoord (1 + δ)) ≤
            Real.sqrt (n : ℝ) * Real.exp (-(m n - 1) * rateFn (1 + δ)) := by
          calc
            gaussianQ (Real.sqrt (m n) * sCoord (1 + δ))
              ≤ 1 / 2 * Real.exp (-m n * rateFn (1 + δ)) := hq_exp
            _ ≤ 1 * Real.exp (-(m n - 1) * rateFn (1 + δ)) := by
                nlinarith [Real.exp_pos (-m n * rateFn (1 + δ))]
            _ ≤ Real.sqrt (n : ℝ) * Real.exp (-(m n - 1) * rateFn (1 + δ)) :=
              mul_le_mul_of_nonneg_right hsn (Real.exp_nonneg _)
        rw [Real.norm_of_nonneg
          (div_nonneg (mul_nonneg hPp.le (ProbabilityTheory.gaussianQ_nonneg _))
            (mul_nonneg zero_le_two (ProbabilityTheory.gaussianQ_nonneg _)))]
        have hqpos : 0 < gaussianQ (v n) := ProbabilityTheory.gaussianQ_pos _
        calc
          laplacePrefactor n * gaussianQ (Real.sqrt (m n) * sCoord (1 + δ)) /
              (2 * gaussianQ (v n))
            ≤ laplacePrefactor n *
                (Real.sqrt (n : ℝ) * Real.exp (-(m n - 1) * rateFn (1 + δ))) /
                (2 * gaussianQ (v n)) := by
              refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hq_bd hPp.le)
                (by positivity)
          _ = (laplacePrefactor n / 2) *
                (Real.sqrt (n : ℝ) * Real.exp (-(m n - 1) * rateFn (1 + δ)) / gaussianQ (v n)) := by
              ring
      have hq_sum := hq1_small.add hq2_small
      rw [add_zero] at hq_sum
      filter_upwards [hq_sum.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < δ / 4))] with n hn
      have heq : laplacePrefactor n *
          (gaussianQ (-Real.sqrt (m n) * sCoord (1 - δ)) +
            gaussianQ (Real.sqrt (m n) * sCoord (1 + δ))) /
          (2 * gaussianQ (v n)) =
          laplacePrefactor n * gaussianQ (-Real.sqrt (m n) * sCoord (1 - δ)) /
            (2 * gaussianQ (v n)) +
          laplacePrefactor n * gaussianQ (Real.sqrt (m n) * sCoord (1 + δ)) /
            (2 * gaussianQ (v n)) := by ring
      rw [heq]
      exact hn.le
    have htail_hi_bound : ∀ᶠ n in atTop,
        (laplacePrefactor n * Real.sqrt (m n / (2 * Real.pi))) *
          (Real.exp (-(m n - 1) * rateFn (1 - δ)) +
            Real.exp 1 * Real.exp (-(m n - 1) * rateFn (1 + δ))) /
          (2 * gaussianQ (v n)) ≤ δ / 4 := by
      let c_min : ℝ := min (rateFn (1 - δ)) (rateFn (1 + δ))
      have hc_min : 0 < c_min := lt_min hc_lo_pos hc_hi_pos
      have herr_min := sqrt_mul_exp_div_gaussianQ_tendsto_zero hL_nn hL_div hc_min
      have hdom : Tendsto (fun n : ℕ ↦
          (laplacePrefactor n * (1 + Real.exp 1) / (2 * Real.sqrt (2 * Real.pi))) *
            (Real.sqrt (n : ℝ) * Real.exp (-(m n - 1) * c_min) / gaussianQ (v n))) atTop (𝓝 0) := by
        simpa only [mul_zero] using
          ((hP_lim.mul_const (1 + Real.exp 1)).div_const (2 * Real.sqrt (2 * Real.pi))).mul herr_min
      have hle_dom : ∀ᶠ n in atTop,
          (laplacePrefactor n * Real.sqrt (m n / (2 * Real.pi))) *
            (Real.exp (-(m n - 1) * rateFn (1 - δ)) +
              Real.exp 1 * Real.exp (-(m n - 1) * rateFn (1 + δ))) /
            (2 * gaussianQ (v n)) ≤
          (laplacePrefactor n * (1 + Real.exp 1) / (2 * Real.sqrt (2 * Real.pi))) *
            (Real.sqrt (n : ℝ) * Real.exp (-(m n - 1) * c_min) / gaussianQ (v n)) := by
        filter_upwards [eventually_ge_atTop 4,
          hP_lim.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn hPp
        have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hm1 : 1 ≤ m n := by dsimp [m]; linarith
        have hm_pos : 0 < m n := by linarith
        have hm_le_n : Real.sqrt (m n) ≤ Real.sqrt (n : ℝ) :=
          Real.sqrt_le_sqrt (by dsimp [m]; linarith)
        have hexp1 : Real.exp (-(m n - 1) * rateFn (1 - δ)) ≤
            Real.exp (-(m n - 1) * c_min) :=
          Real.exp_le_exp.mpr (by nlinarith [min_le_left (rateFn (1 - δ)) (rateFn (1 + δ))])
        have hexp2 : Real.exp (-(m n - 1) * rateFn (1 + δ)) ≤
            Real.exp (-(m n - 1) * c_min) :=
          Real.exp_le_exp.mpr (by nlinarith [min_le_right (rateFn (1 - δ)) (rateFn (1 + δ))])
        have hsum_le : Real.exp (-(m n - 1) * rateFn (1 - δ)) +
            Real.exp 1 * Real.exp (-(m n - 1) * rateFn (1 + δ)) ≤
            (1 + Real.exp 1) * Real.exp (-(m n - 1) * c_min) := by
          linarith [mul_le_mul_of_nonneg_left hexp2 (Real.exp_nonneg 1)]
        have hsq_eq : Real.sqrt (m n / (2 * Real.pi)) =
            Real.sqrt (m n) / Real.sqrt (2 * Real.pi) :=
          Real.sqrt_div hm_pos.le (2 * Real.pi)
        rw [hsq_eq]
        have hnum_le : laplacePrefactor n * (Real.sqrt (m n) / Real.sqrt (2 * Real.pi)) *
            (Real.exp (-(m n - 1) * rateFn (1 - δ)) +
              Real.exp 1 * Real.exp (-(m n - 1) * rateFn (1 + δ))) ≤
            laplacePrefactor n * (Real.sqrt (n : ℝ) / Real.sqrt (2 * Real.pi)) *
              ((1 + Real.exp 1) * Real.exp (-(m n - 1) * c_min)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hm_le_n (Real.sqrt_nonneg _)) hPp.le)
            hsum_le (by positivity) (by positivity)
        calc
          laplacePrefactor n * (Real.sqrt (m n) / Real.sqrt (2 * Real.pi)) *
              (Real.exp (-(m n - 1) * rateFn (1 - δ)) +
                Real.exp 1 * Real.exp (-(m n - 1) * rateFn (1 + δ))) /
              (2 * gaussianQ (v n))
            ≤ laplacePrefactor n * (Real.sqrt (n : ℝ) / Real.sqrt (2 * Real.pi)) *
                ((1 + Real.exp 1) * Real.exp (-(m n - 1) * c_min)) /
                (2 * gaussianQ (v n)) :=
              div_le_div_of_nonneg_right hnum_le
                (mul_nonneg zero_le_two (ProbabilityTheory.gaussianQ_nonneg _))
          _ = (laplacePrefactor n * (1 + Real.exp 1) / (2 * Real.sqrt (2 * Real.pi))) *
                (Real.sqrt (n : ℝ) * Real.exp (-(m n - 1) * c_min) / gaussianQ (v n)) := by
              ring
      filter_upwards [hle_dom,
        hdom.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < δ / 4))] with
          n hn_dom hn_small
      exact hn_dom.trans hn_small.le
    have hmain_lo : ∀ᶠ n in atTop, 1 - δ / 4 ≤ laplacePrefactor n *
        ((gaussianQ (u₁ n) + gaussianQ (u₂ n)) / (2 * gaussianQ (v n))) :=
      hmain.eventually (Ici_mem_nhds (by linarith))
    have hmain_hi : ∀ᶠ n in atTop, laplacePrefactor n *
        ((gaussianQ (u₁ n) + gaussianQ (u₂ n)) / (2 * gaussianQ (v n))) ≤ 1 + δ / 4 :=
      hmain.eventually (Iic_mem_nhds (by linarith))
    have hsand_raw : ∀ᶠ n in atTop,
        (1 - δ) * (laplacePrefactor n *
          ((gaussianQ (u₁ n) + gaussianQ (u₂ n)) / (2 * gaussianQ (v n)))) -
          laplacePrefactor n *
            (gaussianQ (-Real.sqrt (m n) * sCoord (1 - δ)) +
              gaussianQ (Real.sqrt (m n) * sCoord (1 + δ))) /
            (2 * gaussianQ (v n)) ≤ ratio n ∧
        ratio n ≤
          (1 + δ) * (laplacePrefactor n *
            ((gaussianQ (u₁ n) + gaussianQ (u₂ n)) / (2 * gaussianQ (v n)))) +
          (laplacePrefactor n * Real.sqrt (m n / (2 * Real.pi))) *
            (Real.exp (-(m n - 1) * rateFn (1 - δ)) +
              Real.exp 1 * Real.exp (-(m n - 1) * rateFn (1 + δ))) /
            (2 * gaussianQ (v n)) := by
      filter_upwards [eventually_ge_atTop 4, hη,
        hx1_lim.eventually (Ioo_mem_nhds (by linarith : 1 - δ < 1) (by linarith : 1 < 1 + δ)),
        hx2_lim.eventually (Ioo_mem_nhds (by linarith : 1 - δ < 1) (by linarith : 1 < 1 + δ)),
        hP_lim.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))] with
          n hn ⟨hn₀, hnm⟩ hx1_mem hx2_mem hPp
      exact pFalseAlarm_sandwich_at hn hσ hγ hδ0 hδ1 hn₀ hnm hx1_mem hx2_mem hPp
    have hδ_le_14 : δ ≤ 1 / 4 := min_le_right _ _
    have h1_lo : 1 - 2 * δ ≤ (1 - δ) * (1 - δ / 4) - δ / 4 := by
      nlinarith [sq_nonneg δ]
    have h1_hi : (1 + δ) * (1 + δ / 4) + δ / 4 ≤ 1 + 2 * δ := by
      nlinarith [sq_nonneg δ]
    refine ⟨?_, ?_⟩
    · filter_upwards [hsand_raw, hmain_lo, hq_lo_bound] with n ⟨hlo, _⟩ hm_lo hq_bd
      have hmul : (1 - δ) * (1 - δ / 4) ≤ (1 - δ) *
          (laplacePrefactor n *
            ((gaussianQ (u₁ n) + gaussianQ (u₂ n)) / (2 * gaussianQ (v n)))) :=
        mul_le_mul_of_nonneg_left hm_lo h1mδ.le
      calc
        1 - 2 * δ ≤ (1 - δ) * (1 - δ / 4) - δ / 4 := h1_lo
        _ ≤ (1 - δ) * (laplacePrefactor n *
              ((gaussianQ (u₁ n) + gaussianQ (u₂ n)) / (2 * gaussianQ (v n)))) -
            laplacePrefactor n *
              (gaussianQ (-Real.sqrt (m n) * sCoord (1 - δ)) +
                gaussianQ (Real.sqrt (m n) * sCoord (1 + δ))) /
              (2 * gaussianQ (v n)) := sub_le_sub hmul hq_bd
        _ ≤ ratio n := hlo
    · filter_upwards [hsand_raw, hmain_hi, htail_hi_bound] with n ⟨_, hhi⟩ hm_hi ht_bd
      have hmul : (1 + δ) *
          (laplacePrefactor n *
            ((gaussianQ (u₁ n) + gaussianQ (u₂ n)) / (2 * gaussianQ (v n)))) ≤
          (1 + δ) * (1 + δ / 4) := mul_le_mul_of_nonneg_left hm_hi (by linarith)
      calc
        ratio n ≤ (1 + δ) * (laplacePrefactor n *
              ((gaussianQ (u₁ n) + gaussianQ (u₂ n)) / (2 * gaussianQ (v n)))) +
            (laplacePrefactor n * Real.sqrt (m n / (2 * Real.pi))) *
              (Real.exp (-(m n - 1) * rateFn (1 - δ)) +
                Real.exp 1 * Real.exp (-(m n - 1) * rateFn (1 + δ))) /
              (2 * gaussianQ (v n)) := hhi
        _ ≤ (1 + δ) * (1 + δ / 4) + δ / 4 := add_le_add hmul ht_bd
        _ ≤ 1 + 2 * δ := h1_hi
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hsand.1.and hsand.2)
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := hN n hn
  rw [Real.dist_eq, abs_lt]
  have h2δε : 2 * δ < ε := by
    have : δ ≤ ε / 3 := min_le_left _ _
    linarith
  exact ⟨by linarith, by linarith⟩

/-- Two-sided exponential bounds `\eqref{eq:Q}` and `\eqref{eq:caseiiibd}` on `P_F` under Regime
`(R-ii)`: if `(η / η_max)^{2 / (n + 1)} → κ ∈ (0, 1)`, there exist `κ₁, κ₂, κ₃, κ₄ > 0` such that
eventually `κ₁ * exp (-κ₂ * n) / √n ≤ P_F ≤ κ₃ * exp (-κ₄ * n) / √n`. -/
theorem exists_bounds_pFalseAlarm_regime2 {σ γ κ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ)
    (hκ : κ ∈ Ioo 0 1) {η : ℕ → ℝ} (hη : ∀ᶠ n in atTop, 0 < η n)
    (hreg : Tendsto (fun n : ℕ ↦
        (η n / etaMax n (xiParam σ γ)) ^ ((2 : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 κ)) :
    ∃ κ₁ κ₂ κ₃ κ₄ : ℝ, 0 < κ₁ ∧ 0 < κ₂ ∧ 0 < κ₃ ∧ 0 < κ₄ ∧
      ∀ᶠ n : ℕ in atTop,
        κ₁ * Real.exp (-κ₂ * (n : ℝ)) / Real.sqrt (n : ℝ) ≤ pFalseAlarm n σ γ (η n) ∧
        pFalseAlarm n σ γ (η n) ≤ κ₃ * Real.exp (-κ₄ * (n : ℝ)) / Real.sqrt (n : ℝ) := by
  let ξ := xiParam σ γ
  have hξ : 0 < ξ := xiParam_pos hσ hγ
  have hw0 := neg_lambertW_mem_Ioo hκ
  have hw1 := one_lt_neg_lambertWNeg hκ
  let w₀ : ℝ := -Real.lambertW (-κ * Real.exp (-1))
  let w₁ : ℝ := -Real.lambertWNeg (-κ * Real.exp (-1))
  let a_hi : ℝ := (w₀ + 1) / 2
  let b_lo : ℝ := (1 + w₁) / 2
  let b_hi : ℝ := w₁ + 1
  have ha_hi : a_hi ∈ Ioo (0 : ℝ) 1 :=
    ⟨by dsimp [a_hi]; linarith [hw0.1], by dsimp [a_hi]; linarith [hw0.2]⟩
  have hb_lo : 1 < b_lo := by dsimp [b_lo]; linarith
  have hb_hi : w₁ < b_hi := by dsimp [b_hi]; linarith
  have hr1_lim := tendsto_rootR1Sq_scaled_regime2 hξ hκ hreg
  have hr2_lim := tendsto_rootR2Sq_scaled_regime2 hξ hκ hreg
  let c_lo : ℝ := min (rateFn a_hi) (rateFn b_lo)
  have hc_lo_pos : 0 < c_lo :=
    lt_min (rateFn_pos ha_hi.1 ha_hi.2.ne) (rateFn_pos (zero_lt_one.trans hb_lo) hb_lo.ne')
  let c_hi : ℝ := rateFn (b_hi + 1)
  have hc_hi_pos : 0 < c_hi := rateFn_pos (by linarith : 0 < b_hi + 1) (by linarith : b_hi + 1 ≠ 1)
  refine ⟨1, c_hi, 1, c_lo / 4, zero_lt_one, hc_hi_pos, zero_lt_one, by positivity, ?_⟩
  have hP_lim : Tendsto laplacePrefactor atTop (𝓝 1) := tendsto_laplace_prefactor
  have hup_lim : Tendsto (fun n : ℕ ↦
      laplacePrefactor n * (Real.sqrt (n : ℝ) * Real.sqrt ((n : ℝ) - 2) / Real.sqrt (4 * Real.pi)) *
        ((1 + Real.exp 1) * Real.exp (2 * c_lo) * Real.exp (-(c_lo / 4) * (n : ℝ))))
      atTop (𝓝 0) := by
    have hpoly : Tendsto (fun n : ℕ ↦
        (n : ℝ) * Real.exp (-(c_lo / 4) * (n : ℝ))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.rpow_one] using
        (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (c_lo / 4) (by positivity)).comp
          tendsto_natCast_atTop_atTop
    have hdom : Tendsto (fun n : ℕ ↦
        (laplacePrefactor n * ((1 + Real.exp 1) * Real.exp (2 * c_lo) / Real.sqrt (4 * Real.pi))) *
          ((n : ℝ) * Real.exp (-(c_lo / 4) * (n : ℝ)))) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (hP_lim.mul_const
          ((1 + Real.exp 1) * Real.exp (2 * c_lo) / Real.sqrt (4 * Real.pi))).mul hpoly
    refine squeeze_zero_norm' ?_ hdom
    filter_upwards [eventually_ge_atTop 4,
      hP_lim.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn hPp
    have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hsn : Real.sqrt ((n : ℝ) - 2) ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt (by linarith)
    have hsn_prod : Real.sqrt (n : ℝ) * Real.sqrt ((n : ℝ) - 2) ≤ (n : ℝ) := by
      calc
        Real.sqrt (n : ℝ) * Real.sqrt ((n : ℝ) - 2)
          ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
            mul_le_mul_of_nonneg_left hsn (Real.sqrt_nonneg _)
        _ = (n : ℝ) := Real.mul_self_sqrt (by linarith)
    have hnn : 0 ≤ laplacePrefactor n *
        (Real.sqrt (n : ℝ) * Real.sqrt ((n : ℝ) - 2) / Real.sqrt (4 * Real.pi)) *
        ((1 + Real.exp 1) * Real.exp (2 * c_lo) * Real.exp (-(c_lo / 4) * (n : ℝ))) := by positivity
    rw [Real.norm_of_nonneg hnn]
    calc
      laplacePrefactor n * (Real.sqrt (n : ℝ) * Real.sqrt ((n : ℝ) - 2) / Real.sqrt (4 * Real.pi)) *
          ((1 + Real.exp 1) * Real.exp (2 * c_lo) * Real.exp (-(c_lo / 4) * (n : ℝ)))
        = laplacePrefactor n * ((1 + Real.exp 1) * Real.exp (2 * c_lo) / Real.sqrt (4 * Real.pi)) *
            ((Real.sqrt (n : ℝ) * Real.sqrt ((n : ℝ) - 2)) * Real.exp (-(c_lo / 4) * (n : ℝ))) := by
          ring
      _ ≤ laplacePrefactor n * ((1 + Real.exp 1) * Real.exp (2 * c_lo) / Real.sqrt (4 * Real.pi)) *
            ((n : ℝ) * Real.exp (-(c_lo / 4) * (n : ℝ))) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hsn_prod (Real.exp_nonneg _)) (by positivity)
  have hlo_lim : Tendsto (fun n : ℕ ↦
      laplacePrefactor n * (Real.sqrt (n : ℝ) * Real.sqrt ((n : ℝ) - 2) / Real.sqrt (4 * Real.pi)) *
        Real.exp (c_hi) * Real.exp ((c_hi / 2) * (n : ℝ))) atTop atTop := by
    have hm2 : Tendsto (fun n : ℕ ↦ (n : ℝ) - 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hsqrt_top : Tendsto (fun n : ℕ ↦
        Real.sqrt (n : ℝ) * Real.sqrt ((n : ℝ) - 2) / Real.sqrt (4 * Real.pi)) atTop atTop :=
      ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_mul_atTop₀
        (Real.tendsto_sqrt_atTop.comp hm2)).atTop_div_const (Real.sqrt_pos.mpr (by positivity))
    have hexp_top : Tendsto (fun n : ℕ ↦ Real.exp ((c_hi / 2) * (n : ℝ))) atTop atTop :=
      Real.tendsto_exp_atTop.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : 0 < c_hi / 2))
    exact ((hP_lim.pos_mul_atTop zero_lt_one hsqrt_top).atTop_mul_const
      (Real.exp_pos c_hi)).atTop_mul_atTop₀ hexp_top
  filter_upwards [eventually_ge_atTop 4, hη,
    hreg.eventually (Iio_mem_nhds hκ.2),
    hr1_lim.eventually (Ioo_mem_nhds (show (0 : ℝ) < w₀ from hw0.1)
      (show w₀ < a_hi by dsimp [a_hi]; linarith [hw0.2])),
    hr2_lim.eventually (Ioo_mem_nhds (show b_lo < w₁ by dsimp [b_lo]; linarith [hw1]) hb_hi),
    hP_lim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
    hup_lim.eventually (Iic_mem_nhds zero_lt_one),
    hlo_lim.eventually_ge_atTop (1 : ℝ)] with
      n hn hn₀ hκ_lt hr1_mem hr2_mem hPp hup_bd hlo_bd
  have hn3 : 3 ≤ n := by omega
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hm_pos : 0 < (n : ℝ) / 2 - 1 := by linarith
  have hm1 : 1 ≤ (n : ℝ) / 2 - 1 := by linarith
  let m : ℝ := (n : ℝ) / 2 - 1
  have hη_lt_max : η n < etaMax n ξ := by
    by_contra hle; push Not at hle
    have h1le : 1 ≤ (η n / etaMax n ξ) ^ ((2 : ℝ) / ((n : ℝ) + 1)) :=
      Real.one_le_rpow ((one_le_div (etaMax_pos n hξ)).mpr hle) (by positivity)
    linarith
  have hr1_pos : 0 < rootR1Sq n ξ (η n) := by
    have := hr1_mem.1
    by_contra hle; push Not at hle
    have hnonpos : 2 * rootR1Sq n ξ (η n) / (ξ ^ 2 * ((n : ℝ) - 2)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos zero_le_two hle)
        (mul_nonneg (sq_nonneg ξ) (by linarith))
    linarith
  have hr2_pos : 0 < rootR2Sq n ξ (η n) := by
    have := lt_trans (zero_lt_one.trans hb_lo) hr2_mem.1
    by_contra hle; push Not at hle
    have hnonpos : 2 * rootR2Sq n ξ (η n) / (ξ ^ 2 * ((n : ℝ) - 2)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos zero_le_two hle)
        (mul_nonneg (sq_nonneg ξ) (by linarith))
    linarith
  let x₁ : ℝ := 2 * max 0 (rootR1Sq n ξ (η n)) / (ξ ^ 2 * ((n : ℝ) - 2))
  let x₂ : ℝ := 2 * max 0 (rootR2Sq n ξ (η n)) / (ξ ^ 2 * ((n : ℝ) - 2))
  have hx1_eq : x₁ = 2 * rootR1Sq n ξ (η n) / (ξ ^ 2 * ((n : ℝ) - 2)) := by
    dsimp [x₁]; rw [max_eq_right hr1_pos.le]
  have hx2_eq : x₂ = 2 * rootR2Sq n ξ (η n) / (ξ ^ 2 * ((n : ℝ) - 2)) := by
    dsimp [x₂]; rw [max_eq_right hr2_pos.le]
  have hx1_le : x₁ ≤ a_hi := by rw [hx1_eq]; exact hr1_mem.2.le
  have hx2_ge : b_lo ≤ x₂ := by rw [hx2_eq]; exact hr2_mem.1.le
  have hx2_le : x₂ ≤ b_hi := by rw [hx2_eq]; exact hr2_mem.2.le
  have hx2_pos : 0 < x₂ := lt_of_lt_of_le (zero_lt_one.trans hb_lo) hx2_ge
  have hpf := pFalseAlarm_eq_rate_integral hn3 hσ hγ hn₀ hη_lt_max.le
  change pFalseAlarm n σ γ (η n) =
      (laplacePrefactor n / Real.sqrt (2 * Real.pi / m)) *
        ((∫ x in Ioc 0 x₁, Real.exp (-m * rateFn x)) +
          ∫ x in Ioi x₂, Real.exp (-m * rateFn x)) at hpf
  let f : ℝ → ℝ := fun x ↦ Real.exp (-m * rateFn x)
  have hf_nn : ∀ x : ℝ, 0 ≤ f x := fun x ↦ Real.exp_nonneg _
  have hf_int0 : IntegrableOn f (Ioi 0) := integrableOn_exp_neg_mul_rateFn hm_pos le_rfl
  have hf_int_0_ahi : IntegrableOn f (Ioc 0 a_hi) := hf_int0.mono_set Ioc_subset_Ioi_self
  have hf_int_blo : IntegrableOn f (Ioi b_lo) :=
    integrableOn_exp_neg_mul_rateFn hm_pos (by linarith)
  have hf_int_x2 : IntegrableOn f (Ioi x₂) := integrableOn_exp_neg_mul_rateFn hm_pos hx2_pos.le
  have h4eq : Real.sqrt (2 * Real.pi / m) = Real.sqrt (4 * Real.pi / ((n : ℝ) - 2)) := by
    congr 1; dsimp [m]; field_simp [show (n : ℝ) - 2 ≠ 0 by linarith, hm_pos.ne']; ring
  have hpref_eq : laplacePrefactor n / Real.sqrt (2 * Real.pi / m) =
      laplacePrefactor n * (Real.sqrt ((n : ℝ) - 2) / Real.sqrt (4 * Real.pi)) := by
    rw [h4eq, Real.sqrt_div (by positivity) ((n : ℝ) - 2), div_div_eq_mul_div]
    ring
  have hpref_nn : 0 ≤ laplacePrefactor n / Real.sqrt (2 * Real.pi / m) :=
    div_nonneg (by linarith) (Real.sqrt_pos.mpr (by positivity)).le
  have hL_nn : 0 ≤ ∫ x in Ioc 0 x₁, f x := setIntegral_nonneg measurableSet_Ioc fun x _ ↦ hf_nn x
  have hL_le : ∫ x in Ioc 0 x₁, f x ≤ Real.exp (-(m - 1) * c_lo) := by
    have hsub : ∫ x in Ioc 0 x₁, f x ≤ ∫ x in Ioc 0 a_hi, f x :=
      setIntegral_mono_set hf_int_0_ahi (ae_of_all _ hf_nn)
        (Ioc_subset_Ioc_right hx1_le).eventuallySubset
    have htail := integral_Ioc_exp_neg_mul_rateFn_le (m := m) (δ := 1 - a_hi) hm1
      (sub_pos.mpr ha_hi.2) (by linarith [ha_hi.1])
    rw [show 1 - (1 - a_hi) = a_hi by ring] at htail
    have hexp : Real.exp (-(m - 1) * rateFn a_hi) ≤ Real.exp (-(m - 1) * c_lo) := by
      refine Real.exp_le_exp.mpr ?_
      rw [neg_mul, neg_mul]
      exact neg_le_neg (mul_le_mul_of_nonneg_left (min_le_left _ _) (sub_nonneg.mpr hm1))
    exact hsub.trans (htail.trans hexp)
  have hR_le : ∫ x in Ioi x₂, f x ≤ Real.exp 1 * Real.exp (-(m - 1) * c_lo) := by
    have hsub : ∫ x in Ioi x₂, f x ≤ ∫ x in Ioi b_lo, f x :=
      setIntegral_mono_set hf_int_blo (ae_of_all _ hf_nn) (Ioi_subset_Ioi hx2_ge).eventuallySubset
    have htail := integral_Ioi_exp_neg_mul_rateFn_le (m := m) (δ := b_lo - 1) hm1
      (sub_pos.mpr hb_lo)
    rw [show 1 + (b_lo - 1) = b_lo by ring] at htail
    have hexp : Real.exp 1 * Real.exp (-(m - 1) * rateFn b_lo) ≤
        Real.exp 1 * Real.exp (-(m - 1) * c_lo) := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg 1)
      rw [neg_mul, neg_mul]
      exact neg_le_neg (mul_le_mul_of_nonneg_left (min_le_right _ _) (sub_nonneg.mpr hm1))
    exact hsub.trans (htail.trans hexp)
  have hsum_le : (∫ x in Ioc 0 x₁, f x) + ∫ x in Ioi x₂, f x ≤
      (1 + Real.exp 1) * Real.exp (2 * c_lo) * Real.exp (-(c_lo / 2) * (n : ℝ)) := by
    have hm_exp : Real.exp (-(m - 1) * c_lo) =
        Real.exp (2 * c_lo) * Real.exp (-(c_lo / 2) * (n : ℝ)) := by
      rw [← Real.exp_add]
      congr 1; dsimp [m]; ring
    calc
      (∫ x in Ioc 0 x₁, f x) + ∫ x in Ioi x₂, f x
        ≤ Real.exp (-(m - 1) * c_lo) + Real.exp 1 * Real.exp (-(m - 1) * c_lo) :=
          add_le_add hL_le hR_le
      _ = (1 + Real.exp 1) * Real.exp (-(m - 1) * c_lo) := by ring
      _ = (1 + Real.exp 1) * Real.exp (2 * c_lo) * Real.exp (-(c_lo / 2) * (n : ℝ)) := by
          rw [hm_exp]; ring
  have hR_ge : Real.exp c_hi * Real.exp (-(c_hi / 2) * (n : ℝ)) ≤ ∫ x in Ioi x₂, f x := by
    have hsub_set : Ioc b_hi (b_hi + 1) ⊆ Ioi x₂ := fun x hx ↦ hx2_le.trans_lt hx.1
    have hsub : ∫ x in Ioc b_hi (b_hi + 1), f x ≤ ∫ x in Ioi x₂, f x :=
      setIntegral_mono_set hf_int_x2 (ae_of_all _ hf_nn) hsub_set.eventuallySubset
    have hconst_int : ∫ _x in Ioc b_hi (b_hi + 1), Real.exp (-m * c_hi) =
        Real.exp (-m * c_hi) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
        show b_hi + 1 - b_hi = 1 by ring, ENNReal.toReal_ofReal zero_le_one, one_mul]
    have hb_hi_gt : 1 < b_hi := by change 1 < w₁ at hw1; exact hw1.trans hb_hi
    have hpt : ∀ x ∈ Ioc b_hi (b_hi + 1), Real.exp (-m * c_hi) ≤ f x := fun x hx ↦ by
      have hx1 : (1 : ℝ) ≤ x := (hb_hi_gt.trans hx.1).le
      have hbp1 : (1 : ℝ) ≤ b_hi + 1 := by linarith [hb_hi_gt]
      have hrate : rateFn x ≤ c_hi := monotoneOn_rateFn hx1 hbp1 hx.2
      dsimp only [f]
      refine Real.exp_le_exp.mpr ?_
      rw [neg_mul, neg_mul]
      exact neg_le_neg (mul_le_mul_of_nonneg_left hrate hm_pos.le)
    have hmono := setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (hf_int0.mono_set (fun x hx ↦ (lt_trans (zero_lt_one.trans hb_hi_gt) hx.1)))
      measurableSet_Ioc hpt
    rw [hconst_int] at hmono
    have hm_exp : Real.exp (-m * c_hi) = Real.exp c_hi * Real.exp (-(c_hi / 2) * (n : ℝ)) := by
      rw [← Real.exp_add]
      congr 1; dsimp [m]; ring
    exact (hm_exp ▸ hmono).trans hsub
  have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by linarith)
  refine ⟨?_, ?_⟩
  · have hpf_ge : laplacePrefactor n * (Real.sqrt ((n : ℝ) - 2) / Real.sqrt (4 * Real.pi)) *
        (Real.exp c_hi * Real.exp (-(c_hi / 2) * (n : ℝ))) ≤ pFalseAlarm n σ γ (η n) := by
      have hsum_ge : Real.exp c_hi * Real.exp (-(c_hi / 2) * (n : ℝ)) ≤
          (∫ x in Ioc 0 x₁, f x) + ∫ x in Ioi x₂, f x :=
        hR_ge.trans (le_add_of_nonneg_left hL_nn)
      rw [hpf, hpref_eq]
      exact mul_le_mul_of_nonneg_left hsum_ge (mul_nonneg (by linarith) (by positivity))
    have h1_le : 1 * Real.exp (-c_hi * (n : ℝ)) / Real.sqrt (n : ℝ) ≤
        laplacePrefactor n * (Real.sqrt ((n : ℝ) - 2) / Real.sqrt (4 * Real.pi)) *
          (Real.exp c_hi * Real.exp (-(c_hi / 2) * (n : ℝ))) := by
      rw [one_mul, div_le_iff₀ hsn_pos]
      have hexp_eq : Real.exp (-c_hi * (n : ℝ)) * Real.exp ((c_hi / 2) * (n : ℝ)) =
          Real.exp (-(c_hi / 2) * (n : ℝ)) := by
        rw [← Real.exp_add]; congr 1; ring
      have hmul := mul_le_mul_of_nonneg_right hlo_bd (Real.exp_nonneg (-c_hi * (n : ℝ)))
      rw [one_mul] at hmul
      refine hmul.trans_eq ?_
      calc
        laplacePrefactor n *
            (Real.sqrt (n : ℝ) * Real.sqrt ((n : ℝ) - 2) / Real.sqrt (4 * Real.pi)) *
            Real.exp c_hi * Real.exp (c_hi / 2 * (n : ℝ)) * Real.exp (-c_hi * (n : ℝ))
          = laplacePrefactor n * (Real.sqrt ((n : ℝ) - 2) / Real.sqrt (4 * Real.pi)) *
              (Real.exp c_hi * (Real.exp (-c_hi * (n : ℝ)) * Real.exp (c_hi / 2 * (n : ℝ)))) *
              Real.sqrt (n : ℝ) := by ring
        _ = laplacePrefactor n * (Real.sqrt ((n : ℝ) - 2) / Real.sqrt (4 * Real.pi)) *
              (Real.exp c_hi * Real.exp (-(c_hi / 2) * (n : ℝ))) * Real.sqrt (n : ℝ) := by
            rw [hexp_eq]
    exact h1_le.trans hpf_ge
  · have hpf_le : pFalseAlarm n σ γ (η n) ≤
        laplacePrefactor n * (Real.sqrt ((n : ℝ) - 2) / Real.sqrt (4 * Real.pi)) *
          ((1 + Real.exp 1) * Real.exp (2 * c_lo) * Real.exp (-(c_lo / 2) * (n : ℝ))) := by
      rw [hpf, hpref_eq]
      exact mul_le_mul_of_nonneg_left hsum_le (mul_nonneg (by linarith) (by positivity))
    have hbd_le : laplacePrefactor n * (Real.sqrt ((n : ℝ) - 2) / Real.sqrt (4 * Real.pi)) *
          ((1 + Real.exp 1) * Real.exp (2 * c_lo) * Real.exp (-(c_lo / 2) * (n : ℝ))) ≤
        1 * Real.exp (-(c_lo / 4) * (n : ℝ)) / Real.sqrt (n : ℝ) := by
      rw [one_mul, le_div_iff₀ hsn_pos]
      have hexp_eq : Real.exp (-(c_lo / 4) * (n : ℝ)) * Real.exp (-(c_lo / 4) * (n : ℝ)) =
          Real.exp (-(c_lo / 2) * (n : ℝ)) := by
        rw [← Real.exp_add]; congr 1; ring
      have hmul := mul_le_mul_of_nonneg_right hup_bd (Real.exp_nonneg (-(c_lo / 4) * (n : ℝ)))
      rw [one_mul] at hmul
      refine le_trans (le_of_eq ?_) hmul
      calc
        laplacePrefactor n * (Real.sqrt ((n : ℝ) - 2) / Real.sqrt (4 * Real.pi)) *
            ((1 + Real.exp 1) * Real.exp (2 * c_lo) * Real.exp (-(c_lo / 2) * (n : ℝ))) *
            Real.sqrt (n : ℝ)
          = laplacePrefactor n *
              (Real.sqrt (n : ℝ) * Real.sqrt ((n : ℝ) - 2) / Real.sqrt (4 * Real.pi)) *
              ((1 + Real.exp 1) * Real.exp (2 * c_lo) *
                (Real.exp (-(c_lo / 4) * (n : ℝ)) * Real.exp (-(c_lo / 4) * (n : ℝ)))) := by
            rw [hexp_eq]; ring
        _ = laplacePrefactor n *
              (Real.sqrt (n : ℝ) * Real.sqrt ((n : ℝ) - 2) / Real.sqrt (4 * Real.pi)) *
              ((1 + Real.exp 1) * Real.exp (2 * c_lo) * Real.exp (-(c_lo / 4) * (n : ℝ))) *
              Real.exp (-(c_lo / 4) * (n : ℝ)) := by ring
    exact hpf_le.trans hbd_le

/-- Under Regime `(R-ii)`, `P_F → 0`. -/
theorem tendsto_pFalseAlarm_regime2 {σ γ κ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ)
    (hκ : κ ∈ Ioo 0 1) {η : ℕ → ℝ} (hη : ∀ᶠ n in atTop, 0 < η n)
    (hreg : Tendsto (fun n : ℕ ↦
        (η n / etaMax n (xiParam σ γ)) ^ ((2 : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 κ)) :
    Tendsto (fun n : ℕ ↦ pFalseAlarm n σ γ (η n)) atTop (𝓝 0) := by
  obtain ⟨_, _, κ₃, κ₄, _, _, _, hκ₄, hbd⟩ :=
    exists_bounds_pFalseAlarm_regime2 hσ hγ hκ hη hreg
  have hlim : Tendsto (fun n : ℕ ↦ κ₃ * Real.exp (-κ₄ * (n : ℝ)) / Real.sqrt (n : ℝ))
      atTop (𝓝 0) := by
    have hexp : Tendsto (fun n : ℕ ↦ Real.exp (-κ₄ * (n : ℝ))) atTop (𝓝 0) :=
      (Real.tendsto_exp_atBot.comp
        (tendsto_neg_atBot_iff.mpr (tendsto_natCast_atTop_atTop.const_mul_atTop hκ₄))).congr
        fun n ↦ by dsimp only [Function.comp_def]; rw [neg_mul]
    have hnum : Tendsto (fun n : ℕ ↦ κ₃ * Real.exp (-κ₄ * (n : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := κ₃)).mul hexp
    have hden : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    exact hnum.div_atTop hden
  refine squeeze_zero' (Eventually.of_forall fun n ↦ (pFalseAlarm_mem_Icc n σ γ (η n)).1)
    ?_ hlim
  filter_upwards [hbd] with n hn
  exact hn.2

end Papers.arxiv_2408_06269
