module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Cirkovic, Tiandong Wang, Daren B. H.
   Cline, "On tail inference in scale-free inhomogeneous random graphs", arXiv:2410.22703,
   https://arxiv.org/abs/2410.22703. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Asymptotic.UStatistic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2410_22703.Defs
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.Probability.Distributions.Uniform.Basic

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.Distributions.OrderStatistic.Joint

/-!
# Uniform U-Statistic and Score Joint CLT for Probability-Weighted Moments

Establishes positive semidefiniteness of the normalized PWM asymptotic covariance matrix
`pwmCovMatrix` (`\eqref{eq:pwms:norm}`) via the bivariate joint central limit theorem for the
uniform order-statistic U-statistic and linear score (`I2Ord`, `I1Ord`).

## Main declarations

* `Papers.«arxiv-2410.22703».posSemidef_pwmCovMatrix`: positive semidefiniteness of
  `pwmCovMatrix γ` for `0 < γ < 1 / 2`.
* `Papers.«arxiv-2410.22703».tendstoInDistribution_pwmI21_uniform`: joint bivariate Gaussian limit
  of `(√m (I^{(2)} - (2(2 - γ))⁻¹), √m (I^{(1)} - (1 - γ)⁻¹))` for i.i.d. `Uniform(0, 1)`.

## Source correspondence

Corresponds to `InhomogeneousMRV2.tex` (`arXiv:2410.22703`,
Section 4.2 `\eqref{eq:pwms:norm}`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2410_22703

/-! ### 1. Uniform PWM Kernel, Moments, and Score Covariance Matrix -/

section UniformPWMKernels

/-- Box-Cox score kernel `(u ^ (-γ) - 1) / γ` on `(0, ∞)` used in uniform PWM decompositions. -/
@[expose] noncomputable def pwmG0 (γ u : ℝ) : ℝ :=
  if 0 < u then (u ^ (-γ) - 1) / γ else 0

/-- Unfolding lemma for `pwmG0`. -/
@[simp]
theorem pwmG0_apply (γ u : ℝ) :
    pwmG0 γ u = if 0 < u then (u ^ (-γ) - 1) / γ else 0 := rfl

/-- Symmetric order-2 U-statistic kernel `((1_{y₁ ≤ y₀} g(y₀)) + (1_{y₀ ≤ y₁} g(y₁))) / 2`. -/
private noncomputable def pwmH0 (γ : ℝ) (y : Fin 2 → ℝ) : ℝ :=
  ((if y 1 ≤ y 0 then pwmG0 γ (y 0) else 0) +
    (if y 0 ≤ y 1 then pwmG0 γ (y 1) else 0)) / 2

/-- Centered score function `pwmG0 γ u - (1 - γ)⁻¹` under `Uniform(0, 1)`. -/
private noncomputable def pwmS0 (γ u : ℝ) : ℝ := pwmG0 γ u - (1 - γ)⁻¹

/-- Measurability of `pwmG0 γ`. -/
@[fun_prop]
theorem measurable_pwmG0 (γ : ℝ) : Measurable (pwmG0 γ) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_id)
    (((measurable_id.pow_const (-γ)).sub measurable_const).div_const γ) measurable_const

@[fun_prop]
private lemma measurable_pwmH0 (γ : ℝ) : Measurable (pwmH0 γ) :=
  ((Measurable.ite (measurableSet_le (measurable_pi_apply 1) (measurable_pi_apply 0))
      ((measurable_pwmG0 γ).comp (measurable_pi_apply 0)) measurable_const).add
    (Measurable.ite (measurableSet_le (measurable_pi_apply 0) (measurable_pi_apply 1))
      ((measurable_pwmG0 γ).comp (measurable_pi_apply 1)) measurable_const)).div_const 2

@[fun_prop]
private lemma measurable_pwmS0 (γ : ℝ) : Measurable (pwmS0 γ) :=
  (measurable_pwmG0 γ).sub measurable_const

private lemma isSymmetricKernel_pwmH0 (γ : ℝ) : IsSymmetricKernel (pwmH0 γ) := by
  intro e y
  have h2 (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  have hne : e 0 ≠ e 1 := e.injective.ne (by decide)
  rcases h2 (e 0) with h0e | h0e <;> rcases h2 (e 1) with h1e | h1e
  · exact absurd (h0e.trans h1e.symm) hne
  · simp [pwmH0, h0e, h1e]
  · simp [pwmH0, h0e, h1e, add_comm]
  · exact absurd (h0e.trans h1e.symm) hne

/-- Integrability of `u ↦ u ^ p` under `uniformMeasure 0 1` for `-1 < p`. -/
theorem integrable_rpow_uniform {p : ℝ} (hp : -1 < p) :
    Integrable (fun u : ℝ ↦ u ^ p) (uniformMeasure 0 1) :=
  integrable_uniformMeasure ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    (intervalIntegral.intervalIntegrable_rpow' hp))

/-- Expectation `∫ u ^ p dUnif(0, 1) = (p + 1)⁻¹` for `-1 < p`. -/
theorem integral_rpow_uniform {p : ℝ} (hp : -1 < p) :
    ∫ u : ℝ, u ^ p ∂uniformMeasure 0 1 = (p + 1)⁻¹ := by
  rw [integral_uniformMeasure zero_le_one, sub_zero, inv_one, one_smul,
    integral_rpow (Or.inl hp), Real.one_rpow, Real.zero_rpow (by linarith), sub_zero, one_div]

private lemma pwmG0_ae_eq_uniform (γ : ℝ) :
    pwmG0 γ =ᵐ[uniformMeasure 0 1] fun u ↦ (u ^ (-γ) - 1) / γ :=
  ae_mem_Ioc_uniformMeasure.mono fun u hu ↦ by simp [pwmG0, hu.1]

/-- Integrability of `pwmG0 γ` under `uniformMeasure 0 1` for `γ < 1 / 2`. -/
theorem integrable_pwmG0_uniform {γ : ℝ} (hγ : γ < 1 / 2) :
    Integrable (pwmG0 γ) (uniformMeasure 0 1) :=
  (((integrable_rpow_uniform (by linarith : -1 < -γ)).sub (integrable_const 1)).div_const
    γ).congr (pwmG0_ae_eq_uniform γ).symm

private lemma integral_pwmG0_uniform {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ < 1 / 2) :
    ∫ u : ℝ, pwmG0 γ u ∂uniformMeasure 0 1 = (1 - γ)⁻¹ := by
  rw [integral_congr_ae (pwmG0_ae_eq_uniform γ), integral_div,
    integral_sub (integrable_rpow_uniform (by linarith)) (integrable_const 1),
    integral_rpow_uniform (by linarith), integral_const, probReal_univ, one_smul]
  have h1 : 1 - γ ≠ 0 := by linarith
  rw [show -γ + 1 = 1 - γ by ring]; field_simp [hγ0.ne', h1]; ring

private lemma memLp_two_pwmG0_uniform {γ : ℝ} (hγ : γ < 1 / 2) :
    MemLp (pwmG0 γ) 2 (uniformMeasure 0 1) := by
  refine (memLp_two_iff_integrable_sq (measurable_pwmG0 γ).aestronglyMeasurable).mpr ?_
  have hint : Integrable (fun u : ℝ ↦ (u ^ (-2 * γ) - 2 * u ^ (-γ) + 1) / γ ^ 2)
      (uniformMeasure 0 1) :=
    ((((integrable_rpow_uniform (by linarith : -1 < -2 * γ)).sub
      ((integrable_rpow_uniform (by linarith : -1 < -γ)).const_mul 2)).add
      (integrable_const 1)).div_const (γ ^ 2))
  refine hint.congr (ae_mem_Ioc_uniformMeasure.mono fun u hu ↦ ?_)
  have hsq : (u ^ (-γ)) ^ 2 = u ^ (-2 * γ) := by
    rw [sq, ← Real.rpow_add hu.1]; congr 1; ring
  simp only [pwmG0, hu.1, ↓reduceIte, div_pow, sub_sq, hsq]; ring

private lemma memLp_two_pwmS0_uniform {γ : ℝ} (hγ : γ < 1 / 2) :
    MemLp (pwmS0 γ) 2 (uniformMeasure 0 1) :=
  (memLp_two_pwmG0_uniform hγ).sub (memLp_const _)

private lemma integral_pwmS0_uniform {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ < 1 / 2) :
    ∫ u : ℝ, pwmS0 γ u ∂uniformMeasure 0 1 = 0 := by
  simp only [pwmS0, integral_sub (integrable_pwmG0_uniform hγ) (integrable_const _),
    integral_pwmG0_uniform hγ0 hγ, integral_const, probReal_univ, one_smul, sub_self]

private lemma memLp_two_pwmH0_pi {γ : ℝ} (hγ : γ < 1 / 2) :
    MemLp (pwmH0 γ) 2 (Measure.pi fun _ : Fin 2 ↦ uniformMeasure 0 1) := by
  have hg2 := memLp_two_pwmG0_uniform hγ
  have h0m : MemLp (fun y : Fin 2 → ℝ ↦ pwmG0 γ (y 0)) 2
      (Measure.pi fun _ : Fin 2 ↦ uniformMeasure 0 1) :=
    hg2.comp_measurePreserving (measurePreserving_eval _ 0)
  have h1m : MemLp (fun y : Fin 2 → ℝ ↦ pwmG0 γ (y 1)) 2
      (Measure.pi fun _ : Fin 2 ↦ uniformMeasure 0 1) :=
    hg2.comp_measurePreserving (measurePreserving_eval _ 1)
  refine (memLp_two_iff_integrable_sq (measurable_pwmH0 γ).aestronglyMeasurable).mpr
    ((h0m.integrable_sq.add h1m.integrable_sq).mono'
      ((measurable_pwmH0 γ).pow_const 2).aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_))
  rw [Real.norm_of_nonneg (sq_nonneg _)]; simp only [Pi.add_apply, pwmH0]
  set a := pwmG0 γ (y 0); set b := pwmG0 γ (y 1)
  by_cases h10 : y 1 ≤ y 0 <;> by_cases h01 : y 0 ≤ y 1 <;>
    simp only [h10, h01, ↓reduceIte, add_zero, zero_add] <;>
    nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (a - b)]

private lemma integral_ite_le_const_uniform {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) (c : ℝ) :
    ∫ y : ℝ, (if y ≤ x then c else 0) ∂uniformMeasure 0 1 = x * c := by
  rw [show (fun y : ℝ ↦ if y ≤ x then c else 0) =
      (Set.Iic x).indicator (fun _ ↦ c) from funext fun _ ↦ by simp [Set.indicator],
    integral_indicator_const _ measurableSet_Iic, smul_eq_mul, ← cdf_eq_real,
    cdf_uniformMeasure zero_lt_one x]
  by_cases hx2 : 1 ≤ x
  · have : x = 1 := le_antisymm hx.2 hx2; subst this; simp
  · simp [not_le.mpr hx.1, hx2]

private lemma integral_mul_pwmG0_uniform {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ < 1 / 2) :
    ∫ x : ℝ, x * pwmG0 γ x ∂uniformMeasure 0 1 = (2 * (2 - γ))⁻¹ := by
  have hae : (fun x : ℝ ↦ x * pwmG0 γ x) =ᵐ[uniformMeasure 0 1]
      fun x ↦ (x ^ (1 - γ) - x ^ (1 : ℝ)) / γ :=
    ae_mem_Ioc_uniformMeasure.mono fun x hx ↦ by
      have hmul : x * x ^ (-γ) = x ^ (1 - γ) := by
        calc x * x ^ (-γ) = x ^ (1 : ℝ) * x ^ (-γ) := by rw [Real.rpow_one]
          _ = x ^ (1 - γ) := by rw [← Real.rpow_add hx.1, sub_eq_add_neg]
      simp only [pwmG0, hx.1, ↓reduceIte]; rw [← hmul, Real.rpow_one]; ring
  rw [integral_congr_ae hae, integral_div,
    integral_sub (integrable_rpow_uniform (by linarith)) (integrable_rpow_uniform (by norm_num)),
    integral_rpow_uniform (by linarith : -1 < 1 - γ), integral_rpow_uniform (by norm_num)]
  have h1 : 1 - γ + 1 = 2 - γ := by ring
  have h2 : (1 : ℝ) + 1 = 2 := by norm_num
  have hne : 2 - γ ≠ 0 := by linarith
  rw [h1, h2]; field_simp [hγ0.ne', hne]; ring

private lemma uStatMean_pwmH0 {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ < 1 / 2) :
    uStatMean (uniformMeasure 0 1) (pwmH0 γ) = (2 * (2 - γ))⁻¹ := by
  have hg_int := integrable_pwmG0_uniform hγ
  have hprod_mp := measurePreserving_finTwoArrow (uniformMeasure 0 1)
  rw [uStatMean_def, show pwmH0 γ = fun y : Fin 2 → ℝ ↦
      (fun p : ℝ × ℝ ↦ pwmH0 γ ![p.1, p.2]) (MeasurableEquiv.finTwoArrow y) from
    funext fun y ↦ congrArg (pwmH0 γ) (funext fun i ↦ by fin_cases i <;> rfl),
    hprod_mp.integral_comp' (g := fun p : ℝ × ℝ ↦ pwmH0 γ ![p.1, p.2])]
  let F₁ : ℝ × ℝ → ℝ := fun p ↦ if p.2 ≤ p.1 then pwmG0 γ p.1 else 0
  let F₂ : ℝ × ℝ → ℝ := fun p ↦ if p.1 ≤ p.2 then pwmG0 γ p.2 else 0
  have hF₁_m : Measurable F₁ :=
    Measurable.ite (measurableSet_le measurable_snd measurable_fst)
      ((measurable_pwmG0 γ).comp measurable_fst) measurable_const
  have hF₁_int : Integrable F₁ ((uniformMeasure 0 1).prod (uniformMeasure 0 1)) :=
    (measurePreserving_fst.integrable_comp_of_integrable hg_int).mono hF₁_m.aestronglyMeasurable
      (Eventually.of_forall fun p ↦ by dsimp [F₁]; split_ifs <;> simp)
  have hF₂_eq : F₂ = F₁ ∘ Prod.swap := funext fun _ ↦ rfl
  have hF₂_int : Integrable F₂ ((uniformMeasure 0 1).prod (uniformMeasure 0 1)) :=
    hF₂_eq ▸ Measure.measurePreserving_swap.integrable_comp_of_integrable hF₁_int
  have hsw : ((uniformMeasure 0 1).prod (uniformMeasure 0 1)).map Prod.swap =
      (uniformMeasure 0 1).prod (uniformMeasure 0 1) := Measure.measurePreserving_swap.map_eq
  have hF₂_intg : ∫ p, F₂ p ∂((uniformMeasure 0 1).prod (uniformMeasure 0 1)) =
      ∫ p, F₁ p ∂((uniformMeasure 0 1).prod (uniformMeasure 0 1)) :=
    hF₂_eq ▸ (integral_map measurable_swap.aemeasurable
      (hsw ▸ hF₁_m.aestronglyMeasurable)).symm.trans (by rw [hsw])
  rw [show (fun p : ℝ × ℝ ↦ pwmH0 γ ![p.1, p.2]) = fun p ↦ (F₁ p + F₂ p) / 2 from
      funext fun _ ↦ rfl,
    integral_div, integral_add hF₁_int hF₂_int, hF₂_intg,
    show ∀ a : ℝ, (a + a) / 2 = a from fun a ↦ by ring, integral_prod _ hF₁_int]
  rw [integral_congr_ae (ae_mem_Ioc_uniformMeasure.mono fun x hx ↦
    integral_ite_le_const_uniform hx (pwmG0 γ x)), integral_mul_pwmG0_uniform hγ0 hγ]

private lemma uStatProj1_pwmH0 {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ < 1 / 2) {x : ℝ}
    (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    uStatProj1 (uniformMeasure 0 1) (pwmH0 γ) x =
      (2 * ((1 - γ) * (2 - γ)))⁻¹ - x ^ (1 - γ) / (2 * (1 - γ)) := by
  rw [uStatProj1_eq_integral_finCons, uStatMean_pwmH0 hγ0 hγ]
  have hint_eq : ∫ u : Fin 1 → ℝ, pwmH0 γ (Fin.cons x u)
        ∂(Measure.pi fun _ : Fin 1 ↦ uniformMeasure 0 1) =
      ∫ y : ℝ, pwmH0 γ ![x, y] ∂uniformMeasure 0 1 := by
    have hmp := measurePreserving_funUnique (uniformMeasure 0 1) (Fin 1)
    rw [show (fun u : Fin 1 → ℝ ↦ pwmH0 γ (Fin.cons x u)) =
        fun u ↦ pwmH0 γ ![x, (MeasurableEquiv.funUnique (Fin 1) ℝ) u] from
      funext fun u ↦ congrArg (pwmH0 γ) (funext fun i ↦ by fin_cases i <;> rfl)]
    exact hmp.integral_comp' (g := fun y : ℝ ↦ pwmH0 γ ![x, y])
  rw [hint_eq]
  let A : ℝ → ℝ := fun y ↦ if y ≤ x then pwmG0 γ x else 0
  let B : ℝ → ℝ := fun y ↦ if x ≤ y then pwmG0 γ y else 0
  have hA_int : Integrable A (uniformMeasure 0 1) :=
    (integrable_const (pwmG0 γ x)).mono
      ((measurable_const.ite measurableSet_Iic measurable_const).aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ by dsimp [A]; split_ifs <;> simp)
  have hB_int : Integrable B (uniformMeasure 0 1) :=
    (integrable_pwmG0_uniform hγ).mono
      ((measurable_pwmG0 γ).ite measurableSet_Ici measurable_const).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ by dsimp [B]; split_ifs <;> simp)
  have hIB : ∫ y, B y ∂uniformMeasure 0 1 = ((1 - x ^ (1 - γ)) / (1 - γ) - (1 - x)) / γ := by
    rw [integral_uniformMeasure zero_le_one, sub_zero, inv_one, one_smul]
    have hB_ii : IntervalIntegrable B volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr (by
        rwa [IntegrableOn, ← show uniformMeasure 0 1 = volume.restrict (Set.Ioc 0 1) by
          simp [uniformMeasure_eq_smul]])
    have hxu : x ∈ Set.uIcc (0 : ℝ) 1 := by simp [Set.uIcc, hx.1.le, hx.2]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hB_ii.mono_set (Set.uIcc_subset_uIcc_left hxu))
      (hB_ii.mono_set (Set.uIcc_subset_uIcc_right hxu))]
    have hleft : ∫ y in (0 : ℝ)..x, B y = 0 := by
      rw [intervalIntegral.integral_of_le hx.1.le, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
      exact setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by simp [B, not_le.mpr hy.2]
    have hB_eq : Set.EqOn B (fun y ↦ (y ^ (-γ) - 1) / γ) (Set.Ioc x 1) := fun y hy ↦ by
      simp [B, pwmG0, hy.1.le, hx.1.trans hy.1]
    have hright : ∫ y in x..1, B y = ((1 - x ^ (1 - γ)) / (1 - γ) - (1 - x)) / γ := by
      rw [intervalIntegral.integral_of_le hx.2, setIntegral_congr_fun measurableSet_Ioc hB_eq,
        ← intervalIntegral.integral_of_le hx.2, intervalIntegral.integral_div,
        intervalIntegral.integral_sub
          ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -γ)).mono_set
            (Set.uIcc_subset_uIcc_right hxu)) intervalIntegrable_const,
        integral_rpow (Or.inl (by linarith : -1 < -γ)), intervalIntegral.integral_const,
        smul_eq_mul, mul_one, Real.one_rpow, show -γ + 1 = 1 - γ by ring]
    rw [hleft, zero_add, hright]
  rw [show (fun y : ℝ ↦ pwmH0 γ ![x, y]) = fun y ↦ (A y + B y) / 2 from funext fun _ ↦ rfl,
    integral_div, integral_add hA_int hB_int, integral_ite_le_const_uniform hx (pwmG0 γ x), hIB]
  have hxpow : x * pwmG0 γ x = (x ^ (1 - γ) - x) / γ := by
    have hmul : x * x ^ (-γ) = x ^ (1 - γ) := by
      calc x * x ^ (-γ) = x ^ (1 : ℝ) * x ^ (-γ) := by rw [Real.rpow_one]
        _ = x ^ (1 - γ) := by rw [← Real.rpow_add hx.1, sub_eq_add_neg]
    simp only [pwmG0, hx.1, ↓reduceIte]; linear_combination hmul / γ
  rw [hxpow]
  have h1g : 1 - γ ≠ 0 := by linarith
  have h2g : 2 - γ ≠ 0 := by linarith
  field_simp [hγ0.ne', h1g, h2g]; ring

private lemma integral_uStatProj1_pwmH0_sq {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ < 1 / 2) :
    ∫ x : ℝ, (uStatProj1 (uniformMeasure 0 1) (pwmH0 γ) x) ^ 2 ∂uniformMeasure 0 1 =
      (4 * (3 - 2 * γ) * (2 - γ) ^ 2)⁻¹ := by
  let c1 : ℝ := (2 * ((1 - γ) * (2 - γ)))⁻¹
  let c2 : ℝ := (2 * (1 - γ))⁻¹
  have hae : (fun x : ℝ ↦ (uStatProj1 (uniformMeasure 0 1) (pwmH0 γ) x) ^ 2)
      =ᵐ[uniformMeasure 0 1]
      fun x ↦ c1 ^ 2 - 2 * c1 * c2 * x ^ (1 - γ) + c2 ^ 2 * x ^ (2 - 2 * γ) :=
    ae_mem_Ioc_uniformMeasure.mono fun x hx ↦ by
      have hsq : (x ^ (1 - γ)) ^ 2 = x ^ (2 - 2 * γ) := by
        rw [sq, ← Real.rpow_add hx.1]; congr 1; ring
      dsimp only; rw [uStatProj1_pwmH0 hγ0 hγ hx]; dsimp [c1, c2]
      rw [sub_sq, div_eq_mul_inv, mul_pow, hsq]; ring
  have hsub : Integrable (fun x : ℝ ↦ c1 ^ 2 - 2 * c1 * c2 * x ^ (1 - γ))
      (uniformMeasure 0 1) :=
    (integrable_const _).sub ((integrable_rpow_uniform (by linarith)).const_mul _)
  rw [integral_congr_ae hae,
    integral_add hsub ((integrable_rpow_uniform (by linarith)).const_mul _),
    integral_sub (integrable_const _) ((integrable_rpow_uniform (by linarith)).const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
    integral_rpow_uniform (by linarith : -1 < 1 - γ),
    integral_rpow_uniform (by linarith : -1 < 2 - 2 * γ)]
  have h1 : 1 - γ + 1 = 2 - γ := by ring
  have h2 : 2 - 2 * γ + 1 = 3 - 2 * γ := by ring
  have h1g : 1 - γ ≠ 0 := by linarith
  have h2g : 2 - γ ≠ 0 := by linarith
  have h3g : 3 - 2 * γ ≠ 0 := by linarith
  rw [h1, h2]; dsimp [c1, c2]; field_simp [h1g, h2g, h3g]; ring

private lemma integral_uStatProj1_pwmH0_mul_pwmS0 {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ < 1 / 2) :
    ∫ x : ℝ, uStatProj1 (uniformMeasure 0 1) (pwmH0 γ) x * pwmS0 γ x ∂uniformMeasure 0 1 =
      (4 * (1 - γ) ^ 2 * (2 - γ))⁻¹ := by
  let c1 : ℝ := (2 * ((1 - γ) * (2 - γ)))⁻¹
  let c2 : ℝ := (2 * (1 - γ))⁻¹
  let a : ℝ := (1 - γ)⁻¹
  have hae : (fun x : ℝ ↦ uStatProj1 (uniformMeasure 0 1) (pwmH0 γ) x * pwmS0 γ x)
      =ᵐ[uniformMeasure 0 1]
      fun x ↦ c1 * pwmS0 γ x -
        c2 * ((x ^ (1 - 2 * γ) - x ^ (1 - γ)) / γ - a * x ^ (1 - γ)) :=
    ae_mem_Ioc_uniformMeasure.mono fun x hx ↦ by
      have hmul : x ^ (1 - γ) * x ^ (-γ) = x ^ (1 - 2 * γ) := by
        rw [← Real.rpow_add hx.1]; congr 1; ring
      dsimp only; rw [uStatProj1_pwmH0 hγ0 hγ hx]; simp only [pwmS0, pwmG0, hx.1, ↓reduceIte]
      dsimp [c1, c2, a]; linear_combination -((2 * (1 - γ))⁻¹ * hmul / γ)
  have hdiv_i : Integrable (fun x : ℝ ↦ (x ^ (1 - 2 * γ) - x ^ (1 - γ)) / γ)
      (uniformMeasure 0 1) :=
    ((integrable_rpow_uniform (by linarith)).sub
      (integrable_rpow_uniform (by linarith))).div_const γ
  have ha_i : Integrable (fun x : ℝ ↦ a * x ^ (1 - γ)) (uniformMeasure 0 1) :=
    (integrable_rpow_uniform (by linarith)).const_mul a
  have hright : Integrable (fun x : ℝ ↦
      c2 * ((x ^ (1 - 2 * γ) - x ^ (1 - γ)) / γ - a * x ^ (1 - γ))) (uniformMeasure 0 1) :=
    (hdiv_i.sub ha_i).const_mul c2
  have hleft : Integrable (fun x : ℝ ↦ c1 * pwmS0 γ x) (uniformMeasure 0 1) :=
    ((integrable_pwmG0_uniform hγ).sub (integrable_const _)).const_mul _
  rw [integral_congr_ae hae, integral_sub hleft hright,
    integral_const_mul, integral_pwmS0_uniform hγ0 hγ, mul_zero, zero_sub, integral_const_mul,
    integral_sub hdiv_i ha_i, integral_div,
    integral_sub (integrable_rpow_uniform (by linarith)) (integrable_rpow_uniform (by linarith)),
    integral_const_mul, integral_rpow_uniform (by linarith : -1 < 1 - 2 * γ),
    integral_rpow_uniform (by linarith : -1 < 1 - γ)]
  have h1 : 1 - 2 * γ + 1 = 2 * (1 - γ) := by ring
  have h2 : 1 - γ + 1 = 2 - γ := by ring
  have h1g : 1 - γ ≠ 0 := by linarith
  have h2g : 2 - γ ≠ 0 := by linarith
  rw [h1, h2]; dsimp [c2, a]; field_simp [hγ0.ne', h1g, h2g]; ring

private lemma integral_pwmS0_sq {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ < 1 / 2) :
    ∫ x : ℝ, (pwmS0 γ x) ^ 2 ∂uniformMeasure 0 1 = ((1 - 2 * γ) * (1 - γ) ^ 2)⁻¹ := by
  let a : ℝ := (1 - γ)⁻¹
  have h1g : 1 - γ ≠ 0 := by linarith
  have h12g : 1 - 2 * γ ≠ 0 := by linarith
  have hae : (fun x : ℝ ↦ (pwmS0 γ x) ^ 2) =ᵐ[uniformMeasure 0 1]
      fun x ↦ (x ^ (-2 * γ) - 2 * a * x ^ (-γ) + a ^ 2) / γ ^ 2 :=
    ae_mem_Ioc_uniformMeasure.mono fun x hx ↦ by
      have hsq : (x ^ (-γ)) ^ 2 = x ^ (-2 * γ) := by
        rw [sq, ← Real.rpow_add hx.1]; congr 1; ring
      have heq : (x ^ (-γ) - 1) / γ - (1 - γ)⁻¹ = (x ^ (-γ) - a) / γ := by
        dsimp [a]; field_simp [hγ0.ne', h1g]; ring
      dsimp only; simp only [pwmS0, pwmG0, hx.1, ↓reduceIte]; rw [heq, div_pow, sub_sq, hsq]; ring
  have hsub : Integrable (fun x : ℝ ↦ x ^ (-2 * γ) - 2 * a * x ^ (-γ))
      (uniformMeasure 0 1) :=
    (integrable_rpow_uniform (by linarith)).sub
      ((integrable_rpow_uniform (by linarith)).const_mul _)
  rw [integral_congr_ae hae, integral_div, integral_add hsub (integrable_const _),
    integral_sub (integrable_rpow_uniform (by linarith))
      ((integrable_rpow_uniform (by linarith)).const_mul _),
    integral_const_mul, integral_const, probReal_univ, one_smul,
    integral_rpow_uniform (by linarith : -1 < -2 * γ),
    integral_rpow_uniform (by linarith : -1 < -γ)]
  have h1 : -2 * γ + 1 = 1 - 2 * γ := by ring
  have h2 : -γ + 1 = 1 - γ := by ring
  rw [h1, h2]; dsimp [a]; field_simp [hγ0.ne', h1g, h12g]; ring

/-- `2 × 2` asymptotic covariance matrix of the uniform U-statistic + score pair. -/
noncomputable def pwmS0Mat (γ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  uStatScoreCovMatrix (uniformMeasure 0 1) (pwmH0 γ) (pwmS0 γ)

/-- Positive semidefiniteness of `pwmS0Mat γ` for `0 < γ < 1 / 2`. -/
theorem posSemidef_pwmS0Mat {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ < 1 / 2) :
    (pwmS0Mat γ).PosSemidef :=
  posSemidef_uStatScoreCovMatrix (uniformMeasure 0 1)
    (memLp_two_pwmH0_pi hγ) (memLp_two_pwmS0_uniform hγ) (integral_pwmS0_uniform hγ0 hγ)

private lemma pwmS0Mat_00 {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ < 1 / 2) :
    pwmS0Mat γ 0 0 = ((3 - 2 * γ) * (2 - γ) ^ 2)⁻¹ := by
  simp only [pwmS0Mat, uStatScoreCovMatrix_zero_zero, integral_uStatProj1_pwmH0_sq hγ0 hγ]
  have h2g : 2 - γ ≠ 0 := by linarith
  have h3g : 3 - 2 * γ ≠ 0 := by linarith
  norm_num; field_simp [h2g, h3g]

private lemma pwmS0Mat_01 {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ < 1 / 2) :
    pwmS0Mat γ 0 1 = (2 * (1 - γ) ^ 2 * (2 - γ))⁻¹ := by
  simp only [pwmS0Mat, uStatScoreCovMatrix_zero_one,
    integral_uStatProj1_pwmH0_mul_pwmS0 hγ0 hγ]
  have h1g : 1 - γ ≠ 0 := by linarith
  have h2g : 2 - γ ≠ 0 := by linarith
  norm_num; field_simp [h1g, h2g]; ring

private lemma pwmS0Mat_10 {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ < 1 / 2) :
    pwmS0Mat γ 1 0 = (2 * (1 - γ) ^ 2 * (2 - γ))⁻¹ := by
  rw [pwmS0Mat, uStatScoreCovMatrix_one_zero, ← uStatScoreCovMatrix_zero_one]
  exact pwmS0Mat_01 hγ0 hγ

private lemma pwmS0Mat_11 {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ < 1 / 2) :
    pwmS0Mat γ 1 1 = ((1 - 2 * γ) * (1 - γ) ^ 2)⁻¹ := by
  simp only [pwmS0Mat, uStatScoreCovMatrix_one_one, integral_pwmS0_sq hγ0 hγ]

/-- `3 × 3` block-diagonal asymptotic covariance matrix `(pwmS0Mat γ) ⊕ 1` of `(I2, I1, T)`. -/
noncomputable def pwmS3Mat (γ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![pwmS0Mat γ 0 0, pwmS0Mat γ 0 1, 0],
    ![pwmS0Mat γ 1 0, pwmS0Mat γ 1 1, 0], ![0, 0, 1]]

/-- `2 × 3` Jacobian matrix `D` mapping `(I2, I1, T)` to `(T^γ I1, T^γ I2)` at `(θ2, θ1, 1)`. -/
@[expose] noncomputable def pwmDJac (γ : ℝ) : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of ![![0, 1, γ * (1 - γ)⁻¹], ![1, 0, γ * (2 * (2 - γ))⁻¹]]

/-- Unfolding lemma for entries of `pwmDJac γ`. -/
@[simp]
theorem pwmDJac_apply (γ : ℝ) (i : Fin 2) (j : Fin 3) :
    pwmDJac γ i j =
      (![![0, 1, γ * (1 - γ)⁻¹], ![1, 0, γ * (2 * (2 - γ))⁻¹]] :
        Fin 2 → Fin 3 → ℝ) i j := rfl

/-- Quadratic form decomposition of `pwmS3Mat γ` into `pwmS0Mat γ` and the third coordinate. -/
theorem dotProduct_mulVec_pwmS3Mat (γ : ℝ) (x : Fin 3 → ℝ) :
    star x ⬝ᵥ (pwmS3Mat γ).mulVec x =
      (star (![x 0, x 1] : Fin 2 → ℝ) ⬝ᵥ (pwmS0Mat γ).mulVec ![x 0, x 1]) + (x 2) ^ 2 := by
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Fin.sum_univ_two, pwmS3Mat]; ring

/-- Positive semidefiniteness of `pwmS3Mat γ` for `0 < γ < 1 / 2`. -/
theorem posSemidef_pwmS3Mat {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ < 1 / 2) :
    (pwmS3Mat γ).PosSemidef := by
  have hS0 := posSemidef_pwmS0Mat hγ0 hγ
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x ↦ ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [pwmS3Mat, pwmS0Mat_01 hγ0 hγ, pwmS0Mat_10 hγ0 hγ]
  · rw [dotProduct_mulVec_pwmS3Mat]
    exact add_nonneg (hS0.dotProduct_mulVec_nonneg ![x 0, x 1]) (sq_nonneg _)

/-- Factorization `pwmCovMatrix γ = pwmDJac γ * pwmS3Mat γ * (pwmDJac γ).transpose`. -/
theorem pwmCovMatrix_eq_D_mul_S3 {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ < 1 / 2) :
    pwmCovMatrix γ = pwmDJac γ * pwmS3Mat γ * (pwmDJac γ).transpose := by
  have h1g : 1 - γ ≠ 0 := by linarith
  have h2g : 2 - γ ≠ 0 := by linarith
  have h12g : 1 - 2 * γ ≠ 0 := by linarith
  have h3g : 3 - 2 * γ ≠ 0 := by linarith
  have hcov00 : pwmCovMatrix γ 0 0 =
      1 / (((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) - γ) * ((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) - γ)) *
        (((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) / (((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) - 1 - 2 * γ) +
          γ ^ 2) := rfl
  have hcov01 : pwmCovMatrix γ 0 1 =
      1 / (((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) - γ) * ((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - γ)) *
        (((1 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) / (((1 : ℕ) : ℝ) + ((2 : ℕ) : ℝ) - 1 - 2 * γ) +
          γ ^ 2) := rfl
  have hcov10 : pwmCovMatrix γ 1 0 =
      1 / (((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - γ) * ((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) - γ)) *
        (((2 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) - 1 - 2 * γ) +
          γ ^ 2) := rfl
  have hcov11 : pwmCovMatrix γ 1 1 =
      1 / (((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - γ) * ((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - γ)) *
        (((2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) + ((2 : ℕ) : ℝ) - 1 - 2 * γ) +
          γ ^ 2) := rfl
  ext i j
  fin_cases i <;> fin_cases j
  · change pwmCovMatrix γ 0 0 = _; rw [hcov00]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, pwmDJac, pwmS3Mat,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      pwmS0Mat_00 hγ0 hγ, pwmS0Mat_01 hγ0 hγ, pwmS0Mat_10 hγ0 hγ, pwmS0Mat_11 hγ0 hγ]
    norm_num; field_simp [h1g, h2g, h12g, h3g]
  · change pwmCovMatrix γ 0 1 = _; rw [hcov01]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, pwmDJac, pwmS3Mat,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      pwmS0Mat_00 hγ0 hγ, pwmS0Mat_01 hγ0 hγ, pwmS0Mat_10 hγ0 hγ, pwmS0Mat_11 hγ0 hγ]
    norm_num; field_simp [h1g, h2g, h12g, h3g]
  · change pwmCovMatrix γ 1 0 = _; rw [hcov10]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, pwmDJac, pwmS3Mat,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      pwmS0Mat_00 hγ0 hγ, pwmS0Mat_01 hγ0 hγ, pwmS0Mat_10 hγ0 hγ, pwmS0Mat_11 hγ0 hγ]
    norm_num; field_simp [h1g, h2g, h12g, h3g]
  · change pwmCovMatrix γ 1 1 = _; rw [hcov11]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, pwmDJac, pwmS3Mat,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      pwmS0Mat_00 hγ0 hγ, pwmS0Mat_01 hγ0 hγ, pwmS0Mat_10 hγ0 hγ, pwmS0Mat_11 hγ0 hγ]
    norm_num; field_simp [h1g, h2g, h12g, h3g]; ring

/-- Positive semidefiniteness of the asymptotic PWM covariance matrix `pwmCovMatrix γ` for
`0 < γ < 1 / 2`. -/
theorem posSemidef_pwmCovMatrix {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ < 1 / 2) :
    (pwmCovMatrix γ).PosSemidef :=
  (pwmCovMatrix_eq_D_mul_S3 hγ0 hγ).symm ▸
    posSemidef_mul_mul_transpose (posSemidef_pwmS3Mat hγ0 hγ) (pwmDJac γ)

end UniformPWMKernels

/-! ### 2. Uniform Order-Statistic PWM Joint Central Limit Theorem -/

section UniformPWMCLT

/-- Second uniform PWM statistic `m⁻¹ ∑_{i=0}^{m-1} ((i + 1) / m) g_0(U_{(i+1)})`. -/
@[expose] noncomputable def pwmI2Ord (γ : ℝ) (m : ℕ) (u : Fin m → ℝ) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i : Fin m,
    (((i.val + 1 : ℕ) : ℝ) / (m : ℝ)) * pwmG0 γ (TauCeti.orderStatistic i u)

/-- First uniform PWM statistic `m⁻¹ ∑_{i=0}^{m-1} g_0(U_{(i+1)})`. -/
@[expose] noncomputable def pwmI1Ord (γ : ℝ) (m : ℕ) (u : Fin m → ℝ) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i : Fin m, pwmG0 γ (TauCeti.orderStatistic i u)

/-- Pointwise evaluation of `pwmI2Ord`. -/
@[simp]
theorem pwmI2Ord_apply (γ : ℝ) (m : ℕ) (u : Fin m → ℝ) :
    pwmI2Ord γ m u = (m : ℝ)⁻¹ * ∑ i : Fin m,
      (((i.val + 1 : ℕ) : ℝ) / (m : ℝ)) * pwmG0 γ (TauCeti.orderStatistic i u) := rfl

/-- Pointwise evaluation of `pwmI1Ord`. -/
@[simp]
theorem pwmI1Ord_apply (γ : ℝ) (m : ℕ) (u : Fin m → ℝ) :
    pwmI1Ord γ m u = (m : ℝ)⁻¹ * ∑ i : Fin m, pwmG0 γ (TauCeti.orderStatistic i u) := rfl

/-- Measurability of `pwmI2Ord γ m`. -/
@[fun_prop]
theorem measurable_pwmI2Ord (γ : ℝ) (m : ℕ) : Measurable (pwmI2Ord γ m) :=
  measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
    measurable_const.mul ((measurable_pwmG0 γ).comp (TauCeti.measurable_orderStatistic i)))

/-- Measurability of `pwmI1Ord γ m`. -/
@[fun_prop]
theorem measurable_pwmI1Ord (γ : ℝ) (m : ℕ) : Measurable (pwmI1Ord γ m) :=
  measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
    (measurable_pwmG0 γ).comp (TauCeti.measurable_orderStatistic i))

/-- Symmetry identity rewriting `pwmI1Ord γ m u` as an unordered sample average. -/
theorem pwmI1Ord_eq_avg (γ : ℝ) (m : ℕ) (u : Fin m → ℝ) :
    pwmI1Ord γ m u = (m : ℝ)⁻¹ * ∑ j : Fin m, pwmG0 γ (u j) := by
  simp only [pwmI1Ord, TauCeti.orderStatistic_def]
  rw [Equiv.sum_comp (Tuple.sort u) fun j ↦ pwmG0 γ (u j)]

private lemma orderedUStatistic_pwmH0_eq_of_strictMono {γ : ℝ} {m : ℕ}
    {u : Fin m → ℝ} (hstrict : StrictMono (fun i : Fin m ↦ TauCeti.orderStatistic i u)) :
    orderedUStatistic (pwmH0 γ) u =
      ((m : ℝ) * ((m : ℝ) - 1))⁻¹ *
        ∑ i : Fin m, (i.val : ℝ) * pwmG0 γ (TauCeti.orderStatistic i u) := by
  let uOrd : Fin m → ℝ := fun i ↦ TauCeti.orderStatistic i u
  rw [show orderedUStatistic (pwmH0 γ) u = orderedUStatistic (pwmH0 γ) uOrd from by
    rw [show uOrd = u ∘ Tuple.sort u from funext fun i ↦ TauCeti.orderStatistic_def i u,
      orderedUStatistic_comp_equiv], orderedUStatistic_def, smul_eq_mul,
    show (Fintype.card (Fin 2 ↪ Fin m) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) by
      rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin,
        Nat.descFactorial_succ, Nat.descFactorial_one, Nat.cast_mul]
      rcases Nat.eq_zero_or_pos m with rfl | hm0
      · simp
      · rw [Nat.cast_sub hm0, Nat.cast_one]; ring]
  congr 1
  let eProd : (Fin 2 ↪ Fin m) ≃ {p : Fin m × Fin m // p.1 ≠ p.2} :=
    { toFun := fun e ↦ ⟨(e 0, e 1), e.injective.ne (by decide)⟩
      invFun := fun p ↦ ⟨![p.1.1, p.1.2], fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all [p.2, p.2.symm]⟩
      left_inv := fun e ↦ DFunLike.ext _ _ fun i ↦ by fin_cases i <;> rfl
      right_inv := fun p ↦ Subtype.ext rfl }
  rw [Fintype.sum_equiv eProd _
    (fun p : {p : Fin m × Fin m // p.1 ≠ p.2} ↦ pwmH0 γ ![uOrd p.1.1, uOrd p.1.2])
    (fun e ↦ congrArg (pwmH0 γ) (funext fun i ↦ by fin_cases i <;> rfl))]
  have hsub := Fintype.sum_subtype_add_sum_subtype (fun p : Fin m × Fin m ↦ p.1 ≠ p.2)
    (fun p : Fin m × Fin m ↦ if p.1 ≠ p.2 then pwmH0 γ ![uOrd p.1, uOrd p.2] else 0)
  have h0d : ∑ p : {p : Fin m × Fin m // ¬ p.1 ≠ p.2},
      (if p.1.1 ≠ p.1.2 then pwmH0 γ ![uOrd p.1.1, uOrd p.1.2] else 0) = 0 :=
    Finset.sum_eq_zero fun p _ ↦ by simp [p.2]
  rw [Finset.sum_congr rfl (fun (p : {p : Fin m × Fin m // p.1 ≠ p.2}) _ ↦
      (ite_eq_left p.2).symm),
    ← add_zero (∑ p : {p : Fin m × Fin m // p.1 ≠ p.2}, _), ← h0d, hsub]
  have hsplit : ∀ p : Fin m × Fin m,
      (if p.1 ≠ p.2 then pwmH0 γ ![uOrd p.1, uOrd p.2] else 0) =
        (if p.2 < p.1 then pwmG0 γ (uOrd p.1) / 2 else 0) +
          (if p.1 < p.2 then pwmG0 γ (uOrd p.2) / 2 else 0) := fun p ↦ by
    rcases lt_trichotomy p.1 p.2 with h12 | h12 | h12
    · have hlt : uOrd p.1 < uOrd p.2 := hstrict h12
      simp only [eq_true h12.ne, eq_true h12, not_lt.mpr h12.le, ↓reduceIte, pwmH0,
        Matrix.cons_val_zero, Matrix.cons_val_one, eq_true hlt.le, not_le.mpr hlt, zero_add]
    · simp [h12]
    · have hlt : uOrd p.2 < uOrd p.1 := hstrict h12
      simp only [eq_true h12.ne', eq_true h12, not_lt.mpr h12.le, ↓reduceIte, pwmH0,
        Matrix.cons_val_zero, Matrix.cons_val_one, eq_true hlt.le, not_le.mpr hlt, add_zero]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hs1 : ∑ p : Fin m × Fin m, (if p.2 < p.1 then pwmG0 γ (uOrd p.1) / 2 else 0) =
      ∑ a : Fin m, (a.val : ℝ) * (pwmG0 γ (uOrd a) / 2) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    dsimp only
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      show (Finset.univ.filter fun b : Fin m ↦ b < a) = Finset.Iio a by ext; simp, Fin.card_Iio]
  have hs2 : ∑ p : Fin m × Fin m, (if p.1 < p.2 then pwmG0 γ (uOrd p.2) / 2 else 0) =
      ∑ b : Fin m, (b.val : ℝ) * (pwmG0 γ (uOrd b) / 2) := by
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    dsimp only
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      show (Finset.univ.filter fun a : Fin m ↦ a < b) = Finset.Iio b by ext; simp, Fin.card_Iio]
  rw [hs1, hs2, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma ae_orderStatistic_strictMono_Ioo_uniform (m : ℕ) :
    ∀ᵐ u : Fin m → ℝ ∂(Measure.pi fun _ : Fin m ↦ uniformMeasure 0 1),
      StrictMono (fun i : Fin m ↦ TauCeti.orderStatistic i u) ∧
        ∀ i : Fin m, TauCeti.orderStatistic i u ∈ Set.Ioo (0 : ℝ) 1 := by
  let S : Set (Fin m → ℝ) := {y : Fin m → ℝ | StrictMono y ∧ ∀ i, y i ∈ Set.Ioo (0 : ℝ) 1}
  have hS_m : MeasurableSet S :=
    (show S = {x : Fin m → ℝ | StrictMono x} ∩ Set.univ.pi fun _ ↦ Set.Ioo (0 : ℝ) 1 by
      ext; simp [S]) ▸
      TauCeti.measurableSet_setOf_strictMono.inter (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)
  rw [← ae_map_iff (measurable_pi_iff.mpr fun i ↦ TauCeti.measurable_orderStatistic i).aemeasurable
      hS_m, map_orderStatistics_pi_uniformMeasure m, ae_iff]
  change (volume.withDensity _) Sᶜ = 0
  rw [withDensity_apply _ hS_m.compl, ← lintegral_indicator hS_m.compl, Set.indicator_indicator,
    Set.compl_inter_self S, Set.indicator_empty, lintegral_zero]

/-- Joint bivariate CLT for `(√m (I^{(2)} - (2(2 - γ))⁻¹), √m (I^{(1)} - (1 - γ)⁻¹))` under
i.i.d. `uniformMeasure 0 1`. -/
theorem tendstoInDistribution_pwmI21_uniform {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ < 1 / 2)
    {m : ℕ → ℕ} (hm_top : Tendsto m atTop atTop) :
    TendstoInDistribution
      (fun (n : ℕ) (u : Fin (m n) → ℝ) ↦
        WithLp.toLp 2 ![√(m n : ℝ) * (pwmI2Ord γ (m n) u - (2 * (2 - γ))⁻¹),
          √(m n : ℝ) * (pwmI1Ord γ (m n) u - (1 - γ)⁻¹)])
      atTop (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (fun n ↦ Measure.pi fun _ : Fin (m n) ↦ uniformMeasure 0 1)
      (multivariateGaussian 0 (pwmS0Mat γ)) := by
  let μ₀ := uniformMeasure (0 : ℝ) 1
  have hsub := (tendstoInDistribution_orderedUStatistic_score_pair μ₀
    (isSymmetricKernel_pwmH0 γ) (memLp_two_pwmH0_pi hγ) (memLp_two_pwmS0_uniform hγ)
    (integral_pwmS0_uniform hγ0 hγ)).comp_tendsto hm_top
  have hmean_val := uStatMean_pwmH0 hγ0 hγ
  have hrew : ∀ᶠ n in atTop,
      (fun u : Fin (m n) → ℝ ↦
        WithLp.toLp 2 ![√(m n : ℝ) * (orderedUStatistic (pwmH0 γ) u - uStatMean μ₀ (pwmH0 γ)),
          (√(m n : ℝ))⁻¹ * ∑ i : Fin (m n), pwmS0 γ (u i)]) =ᵐ[Measure.pi fun _ : Fin (m n) ↦ μ₀]
      fun u : Fin (m n) → ℝ ↦
        WithLp.toLp 2 ![√(m n : ℝ) * (orderedUStatistic (pwmH0 γ) u - (2 * (2 - γ))⁻¹),
          √(m n : ℝ) * (pwmI1Ord γ (m n) u - (1 - γ)⁻¹)] := by
    filter_upwards [hm_top.eventually_ge_atTop 1] with n hn
    refine Eventually.of_forall fun u ↦ ?_
    have hm_pos : (0 : ℝ) < m n := Nat.cast_pos.mpr hn
    ext i; fin_cases i
    · dsimp [μ₀]; rw [hmean_val]
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
        pwmI1Ord_eq_avg, pwmS0, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp [hm_pos.ne', (Real.sqrt_pos.mpr hm_pos).ne']; rw [Real.sq_sqrt hm_pos.le]
  have hmeas_ord (n : ℕ) :
      Measurable (fun u : Fin (m n) → ℝ ↦ orderedUStatistic (pwmH0 γ) u) := by
    simp_rw [orderedUStatistic_def, smul_eq_mul]
    exact (Finset.measurable_sum (Finset.univ : Finset (Fin 2 ↪ Fin (m n))) fun e _ ↦
      (measurable_pwmH0 γ).comp
        (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (e k))).const_mul _
  have hU := hsub.congr' (fun n ↦ (PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin 2 ↦ ℝ)).symm.continuous.measurable.comp_aemeasurable (aemeasurable_pi_iff.mpr
    fun j ↦ by
      fin_cases j
      · exact (((hmeas_ord n).sub measurable_const).const_mul _).aemeasurable
      · exact (((measurable_pwmI1Ord γ (m n)).sub measurable_const).const_mul _).aemeasurable))
    hrew EventuallyEq.rfl
  have hmeas_I (n : ℕ) : AEMeasurable (fun u : Fin (m n) → ℝ ↦
      WithLp.toLp 2 ![√(m n : ℝ) * (pwmI2Ord γ (m n) u - (2 * (2 - γ))⁻¹),
        √(m n : ℝ) * (pwmI1Ord γ (m n) u - (1 - γ)⁻¹)]) (Measure.pi fun _ : Fin (m n) ↦ μ₀) :=
    (PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin 2 ↦ ℝ)).symm.continuous.measurable.comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun j ↦ by
        fin_cases j
        · exact (((measurable_pwmI2Ord γ (m n)).sub measurable_const).const_mul _).aemeasurable
        · exact (((measurable_pwmI1Ord γ (m n)).sub measurable_const).const_mul _).aemeasurable)
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hU hmeas_I fun ε hε ↦ ?_
  let C : ℝ := ∫ x : ℝ, |pwmG0 γ x| ∂μ₀
  have hg_abs_int : Integrable (fun x : ℝ ↦ |pwmG0 γ x|) μ₀ := (integrable_pwmG0_uniform hγ).norm
  have hbd : Tendsto (fun n : ℕ ↦ (√(m n : ℝ))⁻¹ * C / ε) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (√(m n : ℝ))⁻¹) atTop (𝓝 0) :=
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hm_top))).congr
        fun _ ↦ by simp
    simpa only [zero_mul, zero_div] using (h1.mul_const C).div_const ε
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hbd
  filter_upwards [hm_top.eventually_ge_atTop 2] with n hn
  let Pn := Measure.pi fun _ : Fin (m n) ↦ μ₀
  let avgAbs (u : Fin (m n) → ℝ) : ℝ := (m n : ℝ)⁻¹ * ∑ j : Fin (m n), |pwmG0 γ (u j)|
  have hm_pos : (0 : ℝ) < m n := Nat.cast_pos.mpr (by omega)
  have hm1_pos : (0 : ℝ) < (m n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ m n := Nat.cast_le.mpr hn; linarith
  have hf_int (j : Fin (m n)) : Integrable (fun a : Fin (m n) → ℝ ↦ |pwmG0 γ (a j)|) Pn :=
    (measurePreserving_eval (fun _ : Fin (m n) ↦ μ₀) j).integrable_comp_of_integrable hg_abs_int
  have havg_int : Integrable avgAbs Pn :=
    (integrable_finsetSum Finset.univ fun j _ ↦ hf_int j).const_mul _
  have havg_eq : ∫ u, avgAbs u ∂Pn = C := by
    simp only [avgAbs, integral_const_mul]
    rw [integral_finsetSum Finset.univ fun j _ ↦ hf_int j, Finset.sum_congr rfl fun j _ ↦ by
      have hmp := measurePreserving_eval (fun _ : Fin (m n) ↦ μ₀) j
      exact (integral_map hmp.measurable.aemeasurable
        (hmp.map_eq ▸ hg_abs_int.aestronglyMeasurable)).symm.trans (by rw [hmp.map_eq]),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hm_pos.ne', one_mul]
  have hle_markov : Pn.real {u | ε ≤ (√(m n : ℝ))⁻¹ * avgAbs u} ≤ (√(m n : ℝ))⁻¹ * C / ε := by
    refine (le_div_iff₀' hε).mpr ?_
    have hmk := mul_meas_ge_le_integral_of_nonneg (μ := Pn)
      (Eventually.of_forall fun u ↦ mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
        (mul_nonneg (inv_nonneg.mpr hm_pos.le) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)))
      (havg_int.const_mul (√(m n : ℝ))⁻¹) ε
    rw [integral_const_mul, havg_eq] at hmk
    exact hmk
  refine (ENNReal.toReal_mono (measure_ne_top Pn _) (measure_mono_ae ?_)).trans hle_markov
  filter_upwards [(ae_orderStatistic_strictMono_Ioo_uniform (m n)).mono fun _ h ↦ h.1]
    with u hstrict hu
  have hdist_eq :
      dist (WithLp.toLp 2 ![√(m n : ℝ) * (pwmI2Ord γ (m n) u - (2 * (2 - γ))⁻¹),
          √(m n : ℝ) * (pwmI1Ord γ (m n) u - (1 - γ)⁻¹)])
        (WithLp.toLp 2 ![√(m n : ℝ) * (orderedUStatistic (pwmH0 γ) u - (2 * (2 - γ))⁻¹),
          √(m n : ℝ) * (pwmI1Ord γ (m n) u - (1 - γ)⁻¹)]) =
        √(m n : ℝ) * |pwmI2Ord γ (m n) u - orderedUStatistic (pwmH0 γ) u| := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, dist_self, zero_pow two_ne_zero,
      add_zero, Real.dist_eq, Real.sqrt_sq_eq_abs, abs_abs]
    rw [show √(m n : ℝ) * (pwmI2Ord γ (m n) u - (2 * (2 - γ))⁻¹) -
        √(m n : ℝ) * (orderedUStatistic (pwmH0 γ) u - (2 * (2 - γ))⁻¹) =
        √(m n : ℝ) * (pwmI2Ord γ (m n) u - orderedUStatistic (pwmH0 γ) u) by ring,
      abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hdiff_eq : pwmI2Ord γ (m n) u - orderedUStatistic (pwmH0 γ) u = ∑ i : Fin (m n),
      (((m n : ℝ) - 1 - (i.val : ℝ)) / ((m n : ℝ) ^ 2 * ((m n : ℝ) - 1))) *
        pwmG0 γ (TauCeti.orderStatistic i u) := by
    rw [pwmI2Ord, orderedUStatistic_pwmH0_eq_of_strictMono hstrict, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by push_cast; field_simp [hm_pos.ne', hm1_pos.ne']; ring
  have hbound : |pwmI2Ord γ (m n) u - orderedUStatistic (pwmH0 γ) u| ≤ (m n : ℝ)⁻¹ * avgAbs u := by
    rw [hdiff_eq]
    calc |∑ i : Fin (m n),
          (((m n : ℝ) - 1 - (i.val : ℝ)) / ((m n : ℝ) ^ 2 * ((m n : ℝ) - 1))) *
            pwmG0 γ (TauCeti.orderStatistic i u)|
        ≤ ∑ i : Fin (m n),
            |(((m n : ℝ) - 1 - (i.val : ℝ)) / ((m n : ℝ) ^ 2 * ((m n : ℝ) - 1))) *
              pwmG0 γ (TauCeti.orderStatistic i u)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin (m n), (m n : ℝ)⁻¹ ^ 2 * |pwmG0 γ (TauCeti.orderStatistic i u)| := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          have hi_le : (i.val : ℝ) + 1 ≤ m n := by exact_mod_cast i.isLt
          have hden : 0 < (m n : ℝ) ^ 2 * ((m n : ℝ) - 1) := by positivity
          rw [abs_of_nonneg (div_nonneg (by linarith) hden.le), div_le_iff₀ hden, inv_pow,
            show ((m n : ℝ) ^ 2)⁻¹ * ((m n : ℝ) ^ 2 * ((m n : ℝ) - 1)) = (m n : ℝ) - 1 by
              field_simp [hm_pos.ne']]
          linarith [(Nat.cast_nonneg i.val : (0 : ℝ) ≤ i.val)]
      _ = (m n : ℝ)⁻¹ * avgAbs u := by
          rw [← Finset.mul_sum, show ∑ i : Fin (m n), |pwmG0 γ (TauCeti.orderStatistic i u)| =
              ∑ j : Fin (m n), |pwmG0 γ (u j)| from by
            simp only [TauCeti.orderStatistic_def]
            exact Equiv.sum_comp (Tuple.sort u) (fun j ↦ |pwmG0 γ (u j)|)]
          dsimp [avgAbs]; rw [sq, ← mul_assoc]
  have hsqrt_ne : √(m n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
  dsimp only [Function.comp_apply] at hu
  change ε ≤ dist (WithLp.toLp 2 ![√(m n : ℝ) * (pwmI2Ord γ (m n) u - (2 * (2 - γ))⁻¹),
      √(m n : ℝ) * (pwmI1Ord γ (m n) u - (1 - γ)⁻¹)])
    (WithLp.toLp 2 ![√(m n : ℝ) * (orderedUStatistic (pwmH0 γ) u - (2 * (2 - γ))⁻¹),
      √(m n : ℝ) * (pwmI1Ord γ (m n) u - (1 - γ)⁻¹)]) at hu
  rw [hdist_eq] at hu
  refine hu.trans ((mul_le_mul_of_nonneg_left hbound (Real.sqrt_nonneg _)).trans_eq ?_)
  calc √(m n : ℝ) * ((m n : ℝ)⁻¹ * avgAbs u) = (√(m n : ℝ) / (m n : ℝ)) * avgAbs u := by ring
    _ = (√(m n : ℝ))⁻¹ * avgAbs u := by nth_rw 2 [← Real.sq_sqrt hm_pos.le]; field_simp [hsqrt_ne]

end UniformPWMCLT

end Papers.arxiv_2410_22703
