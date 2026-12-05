module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nikita Puchkin, Maxim Rakhuba, "Dimension-free Structured Covariance Estimation",
arXiv:2402.10032, https://arxiv.org/abs/2402.10032.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.IdentDistrib

import Mathlib.Probability.Independence.Integration
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# PAC-Bayesian Variational Inequality

This module formalizes the Catoni–Giulini PAC-Bayesian variational inequality for an
independent and identically distributed sample `X : Fin n → Ω → 𝒳` (`0 < n`) with common
marginal law agreeing with `X₀ : Ω → 𝒳` under a probability measure `P` and a prior
probability measure `μ` on the parameter space `Θ`:

1. **Truncated-support PAC-Bayesian inequality** (`ProbabilityTheory.pacBayes_event_exists`):
   without requiring global exponential integrability at every parameter `θ : Θ`, constructs a
   measurable event `E : Set Ω` with `1 - δ ≤ P.real E` on which, simultaneously for every
   posterior probability measure `ρ : Measure Θ` with finite Kullback–Leibler divergence
   `InformationTheory.klDiv ρ μ ≠ ⊤` that is `ρ`-almost surely supported on the exponential
   integrability locus `{θ | Integrable (fun ω' ↦ Real.exp (f (X₀ ω') θ)) P}`, the
   `ρ`-average of the empirical mean `(n : ℝ)⁻¹ * ∑ i : Fin n, f (X i ω) θ` is bounded above by
   `∫ θ, Real.log (∫ ω', Real.exp (f (X₀ ω') θ) ∂P) ∂ρ +`
   `((InformationTheory.klDiv ρ μ).toReal + Real.log (1 / δ)) / (n : ℝ)`.
2. **Full-domain PAC-Bayesian variational inequality**
   (`ProbabilityTheory.pacBayes_variational_inequality`,
   `ProbabilityTheory.measureReal_pacBayes_variational_inequality_ge`): when
   `fun ω' ↦ Real.exp (f (X₀ ω') θ)` is `P`-integrable for every `θ : Θ`, specializes the
   event and `P.real` coverage lower bound to all posterior probability measures with finite
   relative entropy and integrable empirical and cumulant terms.

## Main declarations

- `ProbabilityTheory.pacBayes_event_exists`
- `ProbabilityTheory.pacBayes_variational_inequality`
- `ProbabilityTheory.measureReal_pacBayes_variational_inequality_ge`

## Source correspondence

- `main_colt.tex`, Lemma (`\label{lem:pac-bayes}`,
  lines 456–464), quoting Proposition 2.1 of Catoni and Giulini (2017).

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal BigOperators

namespace Papers.arxiv_2402_10032

private noncomputable def pacBayesMGF {Ω 𝒳 Θ : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X₀ : Ω → 𝒳) (f : 𝒳 → Θ → ℝ) (θ : Θ) : ℝ≥0∞ :=
  ∫⁻ ω', ENNReal.ofReal (Real.exp (f (X₀ ω') θ)) ∂P

private lemma pacBayesMGF_eq_ofReal_integral {Ω 𝒳 Θ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X₀ : Ω → 𝒳} {f : 𝒳 → Θ → ℝ} {θ : Θ}
    (hInt : Integrable (fun ω' ↦ Real.exp (f (X₀ ω') θ)) P) :
    pacBayesMGF P X₀ f θ = ENNReal.ofReal (∫ ω', Real.exp (f (X₀ ω') θ) ∂P) :=
  (ofReal_integral_eq_lintegral_ofReal hInt
    (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)).symm

section Helpers

variable {Ω 𝒳 Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace Θ]

private lemma measurable_pacBayesMGF {P : Measure Ω} [IsFiniteMeasure P] {X₀ : Ω → 𝒳}
    (hX₀ : Measurable X₀) {f : 𝒳 → Θ → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (pacBayesMGF P X₀ f) := by
  have hprod : Measurable (fun p : Ω × Θ ↦ ENNReal.ofReal (Real.exp (f (X₀ p.1) p.2))) :=
    ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp (hf.comp ((hX₀.comp measurable_fst).prodMk measurable_snd)))
  exact hprod.lintegral_prod_left'

private lemma pacBayesMGF_ne_top_iff {P : Measure Ω} {X₀ : Ω → 𝒳} (hX₀ : Measurable X₀)
    {f : 𝒳 → Θ → ℝ} (hf : Measurable (Function.uncurry f)) (θ : Θ) :
    pacBayesMGF P X₀ f θ ≠ ⊤ ↔ Integrable (fun ω' ↦ Real.exp (f (X₀ ω') θ)) P := by
  have hm : Measurable (fun ω' ↦ Real.exp (f (X₀ ω') θ)) :=
    Real.measurable_exp.comp ((hf.comp (measurable_id.prodMk measurable_const)).comp hX₀)
  exact lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable
    (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)

private lemma integral_exp_eq_toReal_pacBayesMGF {P : Measure Ω} {X₀ : Ω → 𝒳}
    (hX₀ : Measurable X₀) {f : 𝒳 → Θ → ℝ} (hf : Measurable (Function.uncurry f)) (θ : Θ) :
    ∫ ω', Real.exp (f (X₀ ω') θ) ∂P = (pacBayesMGF P X₀ f θ).toReal := by
  by_cases hInt : Integrable (fun ω' ↦ Real.exp (f (X₀ ω') θ)) P
  · have heq := ofReal_integral_eq_lintegral_ofReal hInt
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
    rw [pacBayesMGF, ← heq, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ (Real.exp_pos _).le)]
  · have htop : pacBayesMGF P X₀ f θ = ⊤ :=
      not_ne_iff.mp ((pacBayesMGF_ne_top_iff hX₀ hf θ).not.mpr hInt)
    rw [integral_undef hInt, htop, ENNReal.toReal_top]

private noncomputable def pacBayesIntegrand (P : Measure Ω) (n : ℕ) (X₀ : Ω → 𝒳)
    (X : Fin n → Ω → 𝒳) (f : 𝒳 → Θ → ℝ) (ω : Ω) (θ : Θ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (∑ i : Fin n, f (X i ω) θ)) / (pacBayesMGF P X₀ f θ) ^ n

private lemma measurable_pacBayesIntegrand {P : Measure Ω} [IsFiniteMeasure P] {n : ℕ}
    {X₀ : Ω → 𝒳} (hX₀ : Measurable X₀) {X : Fin n → Ω → 𝒳}
    (hX_meas : ∀ i, Measurable (X i)) {f : 𝒳 → Θ → ℝ}
    (hf : Measurable (Function.uncurry f)) :
    Measurable (Function.uncurry (pacBayesIntegrand P n X₀ X f)) := by
  have hsum : Measurable (fun p : Ω × Θ ↦ ∑ i : Fin n, f (X i p.1) p.2) :=
    Finset.measurable_sum Finset.univ fun i _ ↦
      hf.comp (((hX_meas i).comp measurable_fst).prodMk measurable_snd)
  have hnum : Measurable (fun p : Ω × Θ ↦
      ENNReal.ofReal (Real.exp (∑ i : Fin n, f (X i p.1) p.2))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hsum)
  have hden : Measurable (fun p : Ω × Θ ↦ (pacBayesMGF P X₀ f p.2) ^ n) :=
    ((measurable_pacBayesMGF hX₀ hf).comp measurable_snd).pow_const n
  exact hnum.div hden

private lemma measurable_pacBayesIntegrand_right {P : Measure Ω} [IsFiniteMeasure P] {n : ℕ}
    {X₀ : Ω → 𝒳} (hX₀ : Measurable X₀) {X : Fin n → Ω → 𝒳} {f : 𝒳 → Θ → ℝ}
    (hf : Measurable (Function.uncurry f)) (ω : Ω) :
    Measurable (fun θ ↦ pacBayesIntegrand P n X₀ X f ω θ) := by
  have hsum : Measurable (fun θ ↦ ∑ i : Fin n, f (X i ω) θ) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ hf.comp (measurable_const.prodMk measurable_id)
  exact (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hsum)).div
    ((measurable_pacBayesMGF hX₀ hf).pow_const n)

private noncomputable def pacBayesWeight (P : Measure Ω) (μ : Measure Θ) (n : ℕ)
    (X₀ : Ω → 𝒳) (X : Fin n → Ω → 𝒳) (f : 𝒳 → Θ → ℝ) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ θ, pacBayesIntegrand P n X₀ X f ω θ ∂μ

private lemma measurable_pacBayesWeight {P : Measure Ω} [IsFiniteMeasure P] {μ : Measure Θ}
    [SFinite μ] {n : ℕ} {X₀ : Ω → 𝒳} (hX₀ : Measurable X₀) {X : Fin n → Ω → 𝒳}
    (hX_meas : ∀ i, Measurable (X i)) {f : 𝒳 → Θ → ℝ}
    (hf : Measurable (Function.uncurry f)) :
    Measurable (pacBayesWeight P μ n X₀ X f) :=
  (measurable_pacBayesIntegrand (P := P) hX₀ hX_meas hf).lintegral_prod_right

private lemma lintegral_pacBayesWeight_le_one {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Θ} [IsProbabilityMeasure μ] {n : ℕ} {X₀ : Ω → 𝒳} (hX₀ : Measurable X₀)
    {X : Fin n → Ω → 𝒳} (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X P)
    (hX_ident : ∀ i, IdentDistrib (X i) X₀ P P) {f : 𝒳 → Θ → ℝ}
    (hf : Measurable (Function.uncurry f)) :
    ∫⁻ ω, pacBayesWeight P μ n X₀ X f ω ∂P ≤ 1 := by
  have hΦ_meas := measurable_pacBayesIntegrand (P := P) hX₀ hX_meas hf
  have hswap : ∫⁻ ω, pacBayesWeight P μ n X₀ X f ω ∂P =
      ∫⁻ θ, ∫⁻ ω, pacBayesIntegrand P n X₀ X f ω θ ∂P ∂μ :=
    lintegral_lintegral_swap hΦ_meas.aemeasurable
  have hθ_eq : ∀ θ, (∫⁻ ω, pacBayesIntegrand P n X₀ X f ω θ ∂P) =
      (pacBayesMGF P X₀ f θ) ^ n / (pacBayesMGF P X₀ f θ) ^ n := by
    intro θ
    have hnum_θ : Measurable (fun ω ↦ ENNReal.ofReal (Real.exp (∑ i : Fin n, f (X i ω) θ))) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (Finset.measurable_sum Finset.univ
        fun i _ ↦ (hf.comp (measurable_id.prodMk measurable_const)).comp (hX_meas i)))
    simp only [pacBayesIntegrand, div_eq_mul_inv]
    rw [lintegral_mul_const _ hnum_θ]
    congr 1
    have hprod_eq : (fun ω ↦ ENNReal.ofReal (Real.exp (∑ i : Fin n, f (X i ω) θ))) =
        fun ω ↦ ∏ i : Fin n, ENNReal.ofReal (Real.exp (f (X i ω) θ)) := by
      ext ω
      rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le]
    rw [hprod_eq]
    have hg_meas : Measurable (fun x ↦ ENNReal.ofReal (Real.exp (f x θ))) :=
      ENNReal.measurable_ofReal.comp
        (Real.measurable_exp.comp (hf.comp (measurable_id.prodMk measurable_const)))
    have h_indep := hX_indep.comp (fun _ x ↦ ENNReal.ofReal (Real.exp (f x θ))) (fun _ ↦ hg_meas)
    have h_prod := lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ h_indep
      (fun i ↦ hg_meas.comp (hX_meas i))
    simp only [Function.comp_apply] at h_prod
    rw [h_prod]
    have h_ident : ∀ i : Fin n,
        (∫⁻ ω, ENNReal.ofReal (Real.exp (f (X i ω) θ)) ∂P) = pacBayesMGF P X₀ f θ :=
      fun i ↦ ((hX_ident i).comp hg_meas).lintegral_eq
    simp_rw [h_ident, Finset.prod_const, Finset.card_fin]
  rw [hswap, lintegral_congr hθ_eq]
  exact (lintegral_mono fun _ ↦ ENNReal.div_self_le_one).trans (by simp)

private lemma pacBayes_ineq_of_weight_le {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Θ} [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    {X₀ : Ω → 𝒳} (hX₀ : Measurable X₀) {X : Fin n → Ω → 𝒳}
    {f : 𝒳 → Θ → ℝ} (hf : Measurable (Function.uncurry f))
    {δ : ℝ} (hδ : 0 < δ) {ω : Ω}
    (hω : pacBayesWeight P μ n X₀ X f ω ≤ ENNReal.ofReal (1 / δ))
    {ρ : Measure Θ} [IsProbabilityMeasure ρ]
    (hkl : InformationTheory.klDiv ρ μ ≠ ⊤)
    (hS : ∀ᵐ θ ∂ρ, Integrable (fun ω' ↦ Real.exp (f (X₀ ω') θ)) P)
    (hint_emp : Integrable (fun θ ↦ ∑ i : Fin n, f (X i ω) θ) ρ)
    (hint_cgf : Integrable (fun θ ↦ Real.log (∫ ω', Real.exp (f (X₀ ω') θ) ∂P)) ρ) :
    ∫ θ, ((n : ℝ)⁻¹ * ∑ i : Fin n, f (X i ω) θ) ∂ρ ≤
      ∫ θ, Real.log (∫ ω', Real.exp (f (X₀ ω') θ) ∂P) ∂ρ +
        ((InformationTheory.klDiv ρ μ).toReal + Real.log (1 / δ)) / (n : ℝ) := by
  let S : Set Θ := {θ : Θ | pacBayesMGF P X₀ f θ ≠ ⊤}
  have hS_meas : MeasurableSet S :=
    (measurable_pacBayesMGF hX₀ hf) (MeasurableSet.singleton ⊤).compl
  have hS_ae : ∀ᵐ θ ∂ρ, θ ∈ S := hS.mono fun θ hθ ↦ (pacBayesMGF_ne_top_iff hX₀ hf θ).mpr hθ
  let g : Θ → ℝ := fun θ ↦
    (∑ i : Fin n, f (X i ω) θ) - (n : ℝ) * Real.log (∫ ω', Real.exp (f (X₀ ω') θ) ∂P) -
      Real.log (1 / δ)
  have hg_int : Integrable g ρ :=
    (hint_emp.sub (hint_cgf.const_mul (n : ℝ))).sub (integrable_const _)
  have hg_meas : Measurable g := by
    have h1 : Measurable (fun θ ↦ ∑ i : Fin n, f (X i ω) θ) :=
      Finset.measurable_sum Finset.univ fun i _ ↦
        hf.comp (measurable_const.prodMk measurable_id)
    have h2 : Measurable (fun θ ↦ ∫ ω', Real.exp (f (X₀ ω') θ) ∂P) := by
      simp_rw [integral_exp_eq_toReal_pacBayesMGF hX₀ hf]
      exact (measurable_pacBayesMGF hX₀ hf).ennreal_toReal
    exact (h1.sub (measurable_const.mul h2.log)).sub measurable_const
  have h_pt : ∀ θ, ENNReal.ofReal (S.indicator (fun θ ↦ Real.exp (g θ)) θ) ≤
      ENNReal.ofReal δ * pacBayesIntegrand P n X₀ X f ω θ := by
    intro θ
    by_cases hθ : θ ∈ S
    · rw [Set.indicator_of_mem hθ]
      have hInt : Integrable (fun ω' ↦ Real.exp (f (X₀ ω') θ)) P :=
        (pacBayesMGF_ne_top_iff hX₀ hf θ).mp hθ
      set I : ℝ := ∫ ω', Real.exp (f (X₀ ω') θ) ∂P
      have hI_pos : 0 < I := integral_exp_pos hInt
      have hZ_eq : pacBayesMGF P X₀ f θ = ENNReal.ofReal I := pacBayesMGF_eq_ofReal_integral hInt
      have hexp_eq : Real.exp (g θ) = δ * (Real.exp (∑ i : Fin n, f (X i ω) θ) / I ^ n) := by
        simp only [g]
        rw [Real.exp_sub, Real.exp_sub, Real.exp_nat_mul, Real.exp_log hI_pos,
          Real.exp_log (one_div_pos.mpr hδ)]
        field_simp
      rw [hexp_eq, pacBayesIntegrand, ENNReal.ofReal_mul hδ.le,
        ENNReal.ofReal_div_of_pos (pow_pos hI_pos n), hZ_eq, ← ENNReal.ofReal_pow hI_pos.le]
    · rw [Set.indicator_of_notMem hθ, ENNReal.ofReal_zero]
      exact bot_le
  have h_lint_le_one :
      ∫⁻ θ, ENNReal.ofReal (S.indicator (fun θ ↦ Real.exp (g θ)) θ) ∂μ ≤ 1 := by
    have hΦ_ω := measurable_pacBayesIntegrand_right (P := P) (X := X) hX₀ hf ω
    calc ∫⁻ θ, ENNReal.ofReal (S.indicator (fun θ ↦ Real.exp (g θ)) θ) ∂μ
        ≤ ∫⁻ θ, ENNReal.ofReal δ * pacBayesIntegrand P n X₀ X f ω θ ∂μ :=
          lintegral_mono h_pt
      _ = ENNReal.ofReal δ * pacBayesWeight P μ n X₀ X f ω := lintegral_const_mul _ hΦ_ω
      _ ≤ ENNReal.ofReal δ * ENNReal.ofReal (1 / δ) := mul_le_mul_right hω _
      _ = 1 := by rw [← ENNReal.ofReal_mul hδ.le, mul_one_div_cancel hδ.ne', ENNReal.ofReal_one]
  have h_ind_nonneg : ∀ θ, 0 ≤ S.indicator (fun θ ↦ Real.exp (g θ)) θ := fun θ ↦
    Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) θ
  have hef : Integrable (S.indicator fun θ ↦ Real.exp (g θ)) μ :=
    (lintegral_ofReal_ne_top_iff_integrable (hg_meas.exp.indicator hS_meas).aestronglyMeasurable
      (Eventually.of_forall h_ind_nonneg)).mp (h_lint_le_one.trans_lt ENNReal.one_lt_top).ne
  have h_ind_le_one : ∫ θ, S.indicator (fun θ ↦ Real.exp (g θ)) θ ∂μ ≤ 1 := by
    rw [← ENNReal.ofReal_le_ofReal_iff zero_le_one, ENNReal.ofReal_one,
      ofReal_integral_eq_lintegral_ofReal hef (Eventually.of_forall h_ind_nonneg)]
    exact h_lint_le_one
  have h_sub_le_zero : ∫ θ, (S.indicator (fun θ ↦ Real.exp (g θ)) θ - 1) ∂μ ≤ 0 := by
    rw [integral_sub hef (integrable_const 1), integral_const, probReal_univ,
      smul_eq_mul, one_mul]
    linarith
  have h_kl_bound :=
    TauCeti.ofReal_integral_sub_integral_indicator_exp_sub_one_le_klDiv hS_ae hg_int hef
  have h_g_le : ∫ θ, g θ ∂ρ ≤ (InformationTheory.klDiv ρ μ).toReal := by
    have h1 : ∫ θ, g θ ∂ρ - ∫ θ, (S.indicator (fun θ ↦ Real.exp (g θ)) θ - 1) ∂μ ≤
        (InformationTheory.klDiv ρ μ).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal hkl).mp h_kl_bound
    linarith
  have hg_eq : ∫ θ, g θ ∂ρ =
      (∫ θ, ∑ i : Fin n, f (X i ω) θ ∂ρ) -
        (n : ℝ) * ∫ θ, Real.log (∫ ω', Real.exp (f (X₀ ω') θ) ∂P) ∂ρ - Real.log (1 / δ) := by
    have h1 : Integrable (fun θ ↦ ∑ i : Fin n, f (X i ω) θ -
        (n : ℝ) * Real.log (∫ ω', Real.exp (f (X₀ ω') θ) ∂P)) ρ :=
      hint_emp.sub (hint_cgf.const_mul (n : ℝ))
    have h2 : Integrable (fun _ : Θ ↦ Real.log (1 / δ)) ρ := integrable_const _
    calc ∫ θ, g θ ∂ρ
        = ∫ θ, (∑ i : Fin n, f (X i ω) θ -
            (n : ℝ) * Real.log (∫ ω', Real.exp (f (X₀ ω') θ) ∂P)) ∂ρ -
            ∫ _ : Θ, Real.log (1 / δ) ∂ρ := integral_sub h1 h2
      _ = (∫ θ, ∑ i : Fin n, f (X i ω) θ ∂ρ -
            ∫ θ, (n : ℝ) * Real.log (∫ ω', Real.exp (f (X₀ ω') θ) ∂P) ∂ρ) -
            Real.log (1 / δ) := by
          rw [integral_sub hint_emp (hint_cgf.const_mul (n : ℝ)),
            integral_const, probReal_univ, smul_eq_mul, one_mul]
      _ = _ := by rw [integral_const_mul]
  rw [hg_eq] at h_g_le
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [integral_const_mul]
  have hmul := mul_le_mul_of_nonneg_left
    (show ∫ θ, ∑ i : Fin n, f (X i ω) θ ∂ρ ≤
        (n : ℝ) * ∫ θ, Real.log (∫ ω', Real.exp (f (X₀ ω') θ) ∂P) ∂ρ +
          ((InformationTheory.klDiv ρ μ).toReal + Real.log (1 / δ)) by linarith)
    (inv_nonneg.mpr hn_pos.le)
  refine hmul.trans_eq ?_
  field_simp

end Helpers

/-- **Truncated-support PAC-Bayesian variational inequality.** Given `n > 0` i.i.d. random
elements `X : Fin n → Ω → 𝒳` distributed like `X₀` under probability measure `P`, a prior
probability measure `μ` on `Θ`, a jointly measurable function `f : 𝒳 → Θ → ℝ`, and `δ > 0`,
there exists a measurable event `E` with `1 - δ ≤ P.real E` on which, for every `ω ∈ E` and
every probability measure `ρ` on `Θ` with `klDiv ρ μ ≠ ⊤` supported `ρ`-a.e. on the exponential
integrability locus of `f (X₀ ·) θ`, the `ρ`-average of `(n : ℝ)⁻¹ * ∑ i, f (X i ω) θ` is
bounded by `∫ θ, Real.log (∫ ω', Real.exp (f (X₀ ω') θ) ∂P) ∂ρ +`
`((InformationTheory.klDiv ρ μ).toReal + Real.log (1 / δ)) / (n : ℝ)`. -/
theorem pacBayes_event_exists
    {Ω 𝒳 Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace Θ]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Θ} [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 0 < n)
    {X₀ : Ω → 𝒳} (hX₀ : Measurable X₀)
    {X : Fin n → Ω → 𝒳} (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : iIndepFun X P) (hX_ident : ∀ i, IdentDistrib (X i) X₀ P P)
    {f : 𝒳 → Θ → ℝ} (hf : Measurable (Function.uncurry f))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - δ ≤ P.real E ∧
      ∀ ω ∈ E, ∀ (ρ : Measure Θ) [IsProbabilityMeasure ρ],
        InformationTheory.klDiv ρ μ ≠ ⊤ →
        (∀ᵐ θ ∂ρ, Integrable (fun ω' ↦ Real.exp (f (X₀ ω') θ)) P) →
        Integrable (fun θ ↦ ∑ i : Fin n, f (X i ω) θ) ρ →
        Integrable (fun θ ↦ Real.log (∫ ω', Real.exp (f (X₀ ω') θ) ∂P)) ρ →
        ∫ θ, ((n : ℝ)⁻¹ * ∑ i : Fin n, f (X i ω) θ) ∂ρ ≤
          ∫ θ, Real.log (∫ ω', Real.exp (f (X₀ ω') θ) ∂P) ∂ρ +
            ((InformationTheory.klDiv ρ μ).toReal + Real.log (1 / δ)) / (n : ℝ) := by
  let E : Set Ω := {ω : Ω | pacBayesWeight P μ n X₀ X f ω ≤ ENNReal.ofReal (1 / δ)}
  have hW_meas : Measurable (pacBayesWeight P μ n X₀ X f) :=
    measurable_pacBayesWeight hX₀ hX_meas hf
  have hE_meas : MeasurableSet E := measurableSet_le hW_meas measurable_const
  have hW_int : ∫⁻ ω, pacBayesWeight P μ n X₀ X f ω ∂P ≤ 1 :=
    lintegral_pacBayesWeight_le_one hX₀ hX_meas hX_indep hX_ident hf
  have hE_prob : 1 - δ ≤ P.real E := by
    have hε_pos : 0 < ENNReal.ofReal (1 / δ) := ENNReal.ofReal_pos.mpr (one_div_pos.mpr hδ)
    have hEc_le : P Eᶜ ≤ ENNReal.ofReal δ := by
      have hsub : Eᶜ ⊆ {ω : Ω | ENNReal.ofReal (1 / δ) ≤ pacBayesWeight P μ n X₀ X f ω} :=
        fun ω hω ↦ by
          simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, E] at hω
          exact hω.le
      refine (measure_mono hsub).trans ?_
      refine (meas_ge_le_lintegral_div hW_meas.aemeasurable hε_pos.ne'
        ENNReal.ofReal_ne_top).trans ?_
      refine (ENNReal.div_le_div_right hW_int _).trans_eq ?_
      rw [one_div, one_div, ENNReal.ofReal_inv_of_pos hδ, inv_inv]
    have hEc_real : P.real Eᶜ ≤ δ := by
      rw [measureReal_def]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hEc_le).trans_eq
        (ENNReal.toReal_ofReal hδ.le)
    rw [probReal_compl_eq_one_sub hE_meas] at hEc_real
    linarith
  refine ⟨E, hE_meas, hE_prob, fun ω hω ρ _ hkl hS hint_emp hint_cgf ↦ ?_⟩
  exact pacBayes_ineq_of_weight_le hn hX₀ hf hδ hω hkl hS hint_emp hint_cgf

/-- **PAC-Bayesian variational inequality.** Given `n > 0` i.i.d. random elements
`X : Fin n → Ω → 𝒳` distributed like `X₀` under probability measure `P`, a prior probability
measure `μ` on `Θ`, a jointly measurable function `f : 𝒳 → Θ → ℝ` such that
`fun ω' ↦ Real.exp (f (X₀ ω') θ)` is `P`-integrable for every `θ : Θ`, and `δ > 0`, there
exists a measurable event `E` with `1 - δ ≤ P.real E` on which, simultaneously for every
probability measure `ρ` on `Θ` with `InformationTheory.klDiv ρ μ ≠ ⊤` and integrable empirical
and log-MGF terms, the `ρ`-average of `(n : ℝ)⁻¹ * ∑ i, f (X i ω) θ` is at most
`∫ θ, Real.log (∫ ω', Real.exp (f (X₀ ω') θ) ∂P) ∂ρ +`
`((InformationTheory.klDiv ρ μ).toReal + Real.log (1 / δ)) / (n : ℝ)`. -/
theorem pacBayes_variational_inequality
    {Ω 𝒳 Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace Θ]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Θ} [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 0 < n)
    {X₀ : Ω → 𝒳} (hX₀ : Measurable X₀)
    {X : Fin n → Ω → 𝒳} (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : iIndepFun X P) (hX_ident : ∀ i, IdentDistrib (X i) X₀ P P)
    {f : 𝒳 → Θ → ℝ} (hf : Measurable (Function.uncurry f))
    (h_exp_int : ∀ θ, Integrable (fun ω' ↦ Real.exp (f (X₀ ω') θ)) P)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - δ ≤ P.real E ∧
      ∀ ω ∈ E, ∀ (ρ : Measure Θ) [IsProbabilityMeasure ρ],
        InformationTheory.klDiv ρ μ ≠ ⊤ →
        Integrable (fun θ ↦ ∑ i : Fin n, f (X i ω) θ) ρ →
        Integrable (fun θ ↦ Real.log (∫ ω', Real.exp (f (X₀ ω') θ) ∂P)) ρ →
        ∫ θ, ((n : ℝ)⁻¹ * ∑ i : Fin n, f (X i ω) θ) ∂ρ ≤
          ∫ θ, Real.log (∫ ω', Real.exp (f (X₀ ω') θ) ∂P) ∂ρ +
            ((InformationTheory.klDiv ρ μ).toReal + Real.log (1 / δ)) / (n : ℝ) := by
  obtain ⟨E, hEm, hEP, hE⟩ :=
    pacBayes_event_exists (μ := μ) hn hX₀ hX_meas hX_indep hX_ident hf hδ
  exact ⟨E, hEm, hEP, fun ω hω ρ _ hkl hint_emp hint_cgf ↦
    hE ω hω ρ hkl (Eventually.of_forall h_exp_int) hint_emp hint_cgf⟩

/-- **PAC-Bayesian variational inequality (probability lower bound on the event itself).**
Under the hypotheses of `ProbabilityTheory.pacBayes_variational_inequality`, the set of sample
points `ω : Ω` at which the PAC-Bayesian variational inequality holds simultaneously for all
valid posterior probability measures `ρ` has `P.real`-measure at least `1 - δ`. -/
theorem measureReal_pacBayes_variational_inequality_ge
    {Ω 𝒳 Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace Θ]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Θ} [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 0 < n)
    {X₀ : Ω → 𝒳} (hX₀ : Measurable X₀)
    {X : Fin n → Ω → 𝒳} (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : iIndepFun X P) (hX_ident : ∀ i, IdentDistrib (X i) X₀ P P)
    {f : 𝒳 → Θ → ℝ} (hf : Measurable (Function.uncurry f))
    (h_exp_int : ∀ θ, Integrable (fun ω' ↦ Real.exp (f (X₀ ω') θ)) P)
    {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ P.real {ω | ∀ (ρ : Measure Θ) [IsProbabilityMeasure ρ],
      InformationTheory.klDiv ρ μ ≠ ⊤ →
      Integrable (fun θ ↦ ∑ i : Fin n, f (X i ω) θ) ρ →
      Integrable (fun θ ↦ Real.log (∫ ω', Real.exp (f (X₀ ω') θ) ∂P)) ρ →
      ∫ θ, ((n : ℝ)⁻¹ * ∑ i : Fin n, f (X i ω) θ) ∂ρ ≤
        ∫ θ, Real.log (∫ ω', Real.exp (f (X₀ ω') θ) ∂P) ∂ρ +
          ((InformationTheory.klDiv ρ μ).toReal + Real.log (1 / δ)) / (n : ℝ)} := by
  obtain ⟨E, -, hEP, hE⟩ :=
    pacBayes_variational_inequality (μ := μ) hn hX₀ hX_meas hX_indep hX_ident hf h_exp_int hδ
  exact hEP.trans (measureReal_mono (fun ω hω ↦ hE ω hω) (measure_ne_top P _))

end Papers.arxiv_2402_10032
