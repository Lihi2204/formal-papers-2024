module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joan Ponce, Horst R. Thieme, "A
   Kermack--McKendrick type epidemic model with double threshold phenomenon (and a possible
   application to Covid-19)", arXiv:2409.17278 (v1), https://arxiv.org/abs/2409.17278v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2409_17278.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.MonotoneConvergence
import Papers.arxiv_2409_17278.InfectivityAge
import Papers.arxiv_2409_17278.VolterraModel

/-!
# Distributed-Resistance Volterra Equation, Final-Size Limit, and Lower Bound

This module formalizes the distributed host-resistance epidemic model, probability-density
normalization, Volterra well-posedness, minimal solution when initial force stays outside the
support of $\sigma$, asymptotic final-size convergence, and Skellam-root final-size lower bound of
Joan Ponce and Horst R. Thieme, *"A Kermack--McKendrick type epidemic model with double threshold
phenomenon (and a possible application to Covid-19)"* (`arXiv:2409.17278v1`), under standard Lean
axioms.

## Main declarations

- `distributedSusceptibles_eq_of_hasDerivAt`, `distributedVolterraOp_eq_of_density`,
  `distributedResponse_eq_intervalIntegral`, `mul_distributedResponse_eq_distributedKernel`
- `tendstoUniformlyOn_distributedVolterraIter`, `continuousOn_distributedCumForce`,
  `monotoneOn_distributedCumForce`, `distributedCumForce_eq_distributedVolterraOp`,
  `eq_distributedCumForce_of_distributedVolterraOp`, `distributedCumForce_eq_of_integral_zero`
- `tendsto_distributedCumForce_atTop`, `tendsto_distributedSusceptibles_atTop`,
  `distributed_finalSize_estim_below`

## Source correspondence

- `main.tex`, Section 4:
  equations `(eq:sus-cumforce-dist)`, `(eq:model-Volt-int-dist)`--`(eq:model-Volt-int-dist1)`,
  Proposition `re:minimal`, equations `(eq:model-Volt-int0)`--`(eq:sus-cumforce-fin-dist)`, and
  Proposition `re:estim-below`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_17278

open Filter MeasureTheory Set Topology
open scoped Interval

/-! ### Distributed-resistance susceptible dynamics and normalization -/

/-- For distributed host resistance $m \ge 0$, integrating $\partial_t S(t, m) = -S(t, m) I(t)$
on $(0, \infty)$ for continuous $S(\cdot, m)$ and $I$ yields $S(t, m) = S(0, m) e^{-J(t)}$ for all
$t \ge 0$. -/
theorem distributedSusceptibles_eq_of_hasDerivAt {S : ℝ → ℝ → ℝ} {I : ℝ → ℝ}
    (hI : ContinuousOn I (Ici 0)) (hS_cont : ∀ m ≥ 0, ContinuousOn (fun u ↦ S u m) (Ici 0))
    (hS_deriv : ∀ m ≥ 0, ∀ u > 0, HasDerivAt (fun r ↦ S r m) (-S u m * I u) u)
    {t m : ℝ} (ht : 0 ≤ t) (hm : 0 ≤ m) :
    S t m = S 0 m * Real.exp (-cumForceFromInfluence I t) := by
  rw [susceptibles_eq_of_hasDerivAt hI (hS_cont m hm) (hS_deriv m hm) ht, susceptibles_apply]

/-- Normalizing the initial susceptible resistance density $S(0, m)$ by
$S_0 = \int_0^\infty S(0, m) \, dm \ne 0$ produces a unit-integral density $\sigma(m) = S(0, m)/S_0$
and rewrites the unnormalized distributed Volterra integral into `distributedVolterraOp`. -/
theorem distributedVolterraOp_eq_of_density {S₀_dens P κ J₀ J : ℝ → ℝ}
    (hS₀ : (∫ m in Ici (0 : ℝ), S₀_dens m) ≠ 0) (t : ℝ) :
    let S₀ := ∫ m in Ici (0 : ℝ), S₀_dens m
    let σ := fun m ↦ S₀_dens m / S₀
    let ξ := infectivityKernel S₀ P κ
    (∫ m in Ici (0 : ℝ), σ m) = 1 ∧
      distributedVolterraOp ξ σ J₀ J t =
        (∫ a in (0 : ℝ)..t,
          (∫ m in Ici (0 : ℝ), S₀_dens m * skellam (posPart (J (t - a) - m))) * P a * κ a) +
          J₀ t := by
  intro S₀ σ ξ
  refine ⟨?_, ?_⟩
  · dsimp only [σ]; simp_rw [div_eq_mul_inv]; rw [integral_mul_const]; exact mul_inv_cancel₀ hS₀
  · rw [distributedVolterraOp_apply]
    congr 1; refine intervalIntegral.integral_congr fun a _ ↦ ?_
    dsimp only [ξ]; rw [distributedResponse_apply, infectivityKernel_apply]
    have hpull : (∫ m in Ici (0 : ℝ), σ m * skellam (posPart (J (t - a) - m))) =
        S₀⁻¹ * ∫ m in Ici (0 : ℝ), S₀_dens m * skellam (posPart (J (t - a) - m)) := by
      dsimp only [σ]
      have hfn : (fun m ↦ S₀_dens m / S₀ * skellam (posPart (J (t - a) - m))) =
          fun m ↦ S₀⁻¹ * (S₀_dens m * skellam (posPart (J (t - a) - m))) := by ext m; ring
      rw [hfn, integral_const_mul]
    rw [hpull]
    calc S₀⁻¹ * (∫ m in Ici (0 : ℝ), S₀_dens m * skellam (posPart (J (t - a) - m))) *
          (S₀ * P a * κ a)
        = (S₀⁻¹ * S₀) * (∫ m in Ici (0 : ℝ), S₀_dens m * skellam (posPart (J (t - a) - m))) *
            P a * κ a := by ring
      _ = (∫ m in Ici (0 : ℝ), S₀_dens m * skellam (posPart (J (t - a) - m))) * P a * κ a := by
          rw [inv_mul_cancel₀ hS₀, one_mul]

/-- For $y \ge 0$, the population-averaged incidence response equals the finite-interval
convolution $\int_0^y \sigma(m) f(y - m) \, dm$. -/
theorem distributedResponse_eq_intervalIntegral (σ : ℝ → ℝ) {y : ℝ} (hy : 0 ≤ y) :
    distributedResponse σ y = ∫ m in (0 : ℝ)..y, σ m * skellam (y - m) := by
  rw [distributedResponse_apply, intervalIntegral.integral_of_le hy,
    ← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Ioc]
  have hae0 : ∀ᵐ m : ℝ ∂volume, m ≠ 0 := by rw [ae_iff]; simp [measure_singleton]
  refine integral_congr_ae (hae0.mono fun m hm0 ↦ ?_)
  by_cases hm : 0 ≤ m
  · have hm_pos : 0 < m := lt_of_le_of_ne hm hm0.symm
    have hm_Ici : m ∈ Ici (0 : ℝ) := hm
    by_cases hmy : m ≤ y
    · have hm_Ioc : m ∈ Ioc 0 y := ⟨hm_pos, hmy⟩
      rw [Set.indicator_of_mem hm_Ici, Set.indicator_of_mem hm_Ioc,
        posPart_of_nonneg (sub_nonneg.mpr hmy)]
    · rw [Set.indicator_of_mem hm_Ici, Set.indicator_of_notMem (fun h : m ∈ Ioc 0 y ↦ hmy h.2),
        posPart_of_nonpos (sub_nonpos.mpr (lt_of_not_ge hmy).le), skellam_zero, mul_zero]
  · rw [Set.indicator_of_notMem (show m ∉ Ici (0 : ℝ) from hm),
      Set.indicator_of_notMem (fun h : m ∈ Ioc 0 y ↦ hm h.1.le)]

/-- Scaling `distributedResponse σ y` by $\mathcal{R}_\diamond$ yields `distributedKernel R_d σ y`
for all $y \ge 0$. -/
theorem mul_distributedResponse_eq_distributedKernel (R_d : ℝ) (σ : ℝ → ℝ) {y : ℝ} (hy : 0 ≤ y) :
    R_d * distributedResponse σ y = distributedKernel R_d σ y := by
  rw [distributedResponse_eq_intervalIntegral σ hy, distributedKernel_apply]

/-! ### Distributed-resistance Volterra well-posedness -/

private lemma distributedResponse_integrable {σ : ℝ → ℝ} (hσ_nonneg : ∀ m ≥ 0, 0 ≤ σ m)
    (hσ_int : IntegrableOn σ (Ici 0) volume) (y : ℝ) :
    IntegrableOn (fun m ↦ σ m * skellam (posPart (y - m))) (Ici 0) volume := by
  have hcont : Continuous (fun m ↦ skellam (posPart (y - m))) :=
    continuous_skellam.comp (lipschitzWith_posPart.continuous.comp
      (continuous_const.sub continuous_id))
  refine hσ_int.mono' (hσ_int.aestronglyMeasurable.mul hcont.aestronglyMeasurable.restrict) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with m hm
  rw [Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (hσ_nonneg m hm) (skellam_nonneg (posPart_nonneg _)))]
  exact mul_le_of_le_one_right (hσ_nonneg m hm) (skellam_le_one _)

private lemma distributedResponse_props {σ : ℝ → ℝ} (hσ_nonneg : ∀ m ≥ 0, 0 ≤ σ m)
    (hσ_int : IntegrableOn σ (Ici 0) volume) (hσ_norm : (∫ m in Ici (0 : ℝ), σ m) = 1) :
    LipschitzWith 1 (distributedResponse σ) ∧ Monotone (distributedResponse σ) ∧
      (∀ y, 0 ≤ distributedResponse σ y) ∧ (∀ y, distributedResponse σ y ≤ 1) := by
  refine ⟨LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_, fun y₁ y₂ h12 ↦ ?_, fun y ↦ ?_, fun y ↦ ?_⟩
  · rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, distributedResponse_apply,
      distributedResponse_apply,
      ← integral_sub (distributedResponse_integrable hσ_nonneg hσ_int y₁)
        (distributedResponse_integrable hσ_nonneg hσ_int y₂)]
    calc |∫ m in Ici (0 : ℝ),
            (σ m * skellam (posPart (y₁ - m)) - σ m * skellam (posPart (y₂ - m)))|
        ≤ ∫ m in Ici (0 : ℝ), σ m * |y₁ - y₂| := by
          refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans
            (setIntegral_mono_on
              ((distributedResponse_integrable hσ_nonneg hσ_int y₁).sub
                (distributedResponse_integrable hσ_nonneg hσ_int y₂)).norm
              (hσ_int.mul_const |y₁ - y₂|) measurableSet_Ici fun m hm ↦ ?_)
          have hlip : |skellam (posPart (y₁ - m)) - skellam (posPart (y₂ - m))| ≤ |y₁ - y₂| := by
            simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using
              (lipschitzWith_skellam_posPart m).dist_le_mul y₁ y₂
          rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hσ_nonneg m hm)]
          exact mul_le_mul_of_nonneg_left hlip (hσ_nonneg m hm)
      _ = |y₁ - y₂| := by rw [integral_mul_const, hσ_norm, one_mul]
  · rw [distributedResponse_apply, distributedResponse_apply]
    exact setIntegral_mono_on (distributedResponse_integrable hσ_nonneg hσ_int y₁)
      (distributedResponse_integrable hσ_nonneg hσ_int y₂) measurableSet_Ici fun m hm ↦
      mul_le_mul_of_nonneg_left (skellam_mono (posPart_mono (sub_le_sub_right h12 m)))
        (hσ_nonneg m hm)
  · rw [distributedResponse_apply]
    exact setIntegral_nonneg measurableSet_Ici fun m hm ↦
      mul_nonneg (hσ_nonneg m hm) (skellam_nonneg (posPart_nonneg _))
  · rw [distributedResponse_apply, ← hσ_norm]
    exact setIntegral_mono_on (distributedResponse_integrable hσ_nonneg hσ_int y) hσ_int
      measurableSet_Ici fun m hm ↦ mul_le_of_le_one_right (hσ_nonneg m hm) (skellam_le_one _)

private lemma distributedVolterraOp_eq_volterraOp (ξ σ J₀ J : ℝ → ℝ) :
    distributedVolterraOp ξ σ J₀ J = volterraOp (distributedResponse σ) ξ J₀ J :=
  funext fun t ↦ by simp [distributedVolterraOp_apply, volterraOp_apply]

private lemma distributedVolterraIter_apply_eq (ξ σ J₀ : ℝ → ℝ) :
    ∀ n, distributedVolterraIter ξ σ J₀ n = volterraIter (distributedResponse σ) ξ J₀ n
  | 0 => (distributedVolterraIter_zero ξ σ J₀).trans (volterraIter_zero _ ξ J₀).symm
  | n + 1 => by
      rw [distributedVolterraIter_succ, volterraIter_succ,
        distributedVolterraIter_apply_eq ξ σ J₀ n, distributedVolterraOp_eq_volterraOp]

private lemma distributedVolterraIter_eq_volterraIter (ξ σ J₀ : ℝ → ℝ) :
    distributedVolterraIter ξ σ J₀ = volterraIter (distributedResponse σ) ξ J₀ :=
  funext (distributedVolterraIter_apply_eq ξ σ J₀)

private lemma distributedCumForce_eq_volterraCumForce (ξ σ J₀ : ℝ → ℝ) :
    distributedCumForce ξ σ J₀ = volterraCumForce (distributedResponse σ) ξ J₀ :=
  funext fun t ↦ by
    simp [distributedCumForce_apply, volterraCumForce_apply, distributedVolterraIter_apply_eq]

/-- For a probability density $\sigma$ on $[0, \infty)$, the Picard iterates
`distributedVolterraIter ξ σ J₀` converge uniformly on $[0, T]$ to `distributedCumForce ξ σ J₀`
for every $T \ge 0$. -/
theorem tendstoUniformlyOn_distributedVolterraIter {ξ σ J₀ : ℝ → ℝ}
    (hσ_nonneg : ∀ m ≥ 0, 0 ≤ σ m) (hσ_int : IntegrableOn σ (Ici 0) volume)
    (hσ_norm : (∫ m in Ici (0 : ℝ), σ m) = 1) (hξ_nonneg : ∀ a ≥ 0, 0 ≤ ξ a)
    (hξ_int : ∀ t ≥ 0, IntegrableOn ξ (Icc 0 t) volume) (hJ₀_cont : ContinuousOn J₀ (Ici 0))
    (hJ₀_mono : MonotoneOn J₀ (Ici 0)) {T : ℝ} (hT : 0 ≤ T) :
    TendstoUniformlyOn (distributedVolterraIter ξ σ J₀) (distributedCumForce ξ σ J₀)
      atTop (Icc 0 T) := by
  have hp := distributedResponse_props hσ_nonneg hσ_int hσ_norm
  rw [distributedVolterraIter_eq_volterraIter, distributedCumForce_eq_volterraCumForce]
  exact (volterra_wellPosed hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 hξ_nonneg hξ_int hJ₀_cont
    hJ₀_mono).1 T hT

/-- For a probability density $\sigma$ on $[0, \infty)$, `distributedCumForce ξ σ J₀` is continuous
on $[0, \infty)$. -/
theorem continuousOn_distributedCumForce {ξ σ J₀ : ℝ → ℝ} (hσ_nonneg : ∀ m ≥ 0, 0 ≤ σ m)
    (hσ_int : IntegrableOn σ (Ici 0) volume) (hσ_norm : (∫ m in Ici (0 : ℝ), σ m) = 1)
    (hξ_nonneg : ∀ a ≥ 0, 0 ≤ ξ a) (hξ_int : ∀ t ≥ 0, IntegrableOn ξ (Icc 0 t) volume)
    (hJ₀_cont : ContinuousOn J₀ (Ici 0)) (hJ₀_mono : MonotoneOn J₀ (Ici 0)) :
    ContinuousOn (distributedCumForce ξ σ J₀) (Ici 0) := by
  have hp := distributedResponse_props hσ_nonneg hσ_int hσ_norm
  rw [distributedCumForce_eq_volterraCumForce]
  exact (volterra_wellPosed hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 hξ_nonneg hξ_int hJ₀_cont hJ₀_mono).2.1

/-- For a probability density $\sigma$ on $[0, \infty)$, `distributedCumForce ξ σ J₀` is monotone
increasing on $[0, \infty)$. -/
theorem monotoneOn_distributedCumForce {ξ σ J₀ : ℝ → ℝ} (hσ_nonneg : ∀ m ≥ 0, 0 ≤ σ m)
    (hσ_int : IntegrableOn σ (Ici 0) volume) (hσ_norm : (∫ m in Ici (0 : ℝ), σ m) = 1)
    (hξ_nonneg : ∀ a ≥ 0, 0 ≤ ξ a) (hξ_int : ∀ t ≥ 0, IntegrableOn ξ (Icc 0 t) volume)
    (hJ₀_cont : ContinuousOn J₀ (Ici 0)) (hJ₀_mono : MonotoneOn J₀ (Ici 0)) :
    MonotoneOn (distributedCumForce ξ σ J₀) (Ici 0) := by
  have hp := distributedResponse_props hσ_nonneg hσ_int hσ_norm
  rw [distributedCumForce_eq_volterraCumForce]
  exact (volterra_wellPosed hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 hξ_nonneg hξ_int hJ₀_cont hJ₀_mono).2.2.1

/-- `distributedCumForce ξ σ J₀` solves the distributed-resistance Volterra integral equation on
$[0, \infty)$. -/
theorem distributedCumForce_eq_distributedVolterraOp {ξ σ J₀ : ℝ → ℝ}
    (hσ_nonneg : ∀ m ≥ 0, 0 ≤ σ m) (hσ_int : IntegrableOn σ (Ici 0) volume)
    (hσ_norm : (∫ m in Ici (0 : ℝ), σ m) = 1) (hξ_nonneg : ∀ a ≥ 0, 0 ≤ ξ a)
    (hξ_int : ∀ t ≥ 0, IntegrableOn ξ (Icc 0 t) volume) (hJ₀_cont : ContinuousOn J₀ (Ici 0))
    (hJ₀_mono : MonotoneOn J₀ (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    distributedCumForce ξ σ J₀ t =
      distributedVolterraOp ξ σ J₀ (distributedCumForce ξ σ J₀) t := by
  have hp := distributedResponse_props hσ_nonneg hσ_int hσ_norm
  rw [distributedCumForce_eq_volterraCumForce, distributedVolterraOp_eq_volterraOp]
  exact (volterra_wellPosed hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 hξ_nonneg hξ_int hJ₀_cont
    hJ₀_mono).2.2.2.1 t ht

/-- Any continuous solution of the distributed-resistance Volterra equation on $[0, \infty)$
coincides with `distributedCumForce ξ σ J₀`. -/
theorem eq_distributedCumForce_of_distributedVolterraOp {ξ σ J₀ u : ℝ → ℝ}
    (hσ_nonneg : ∀ m ≥ 0, 0 ≤ σ m) (hσ_int : IntegrableOn σ (Ici 0) volume)
    (hσ_norm : (∫ m in Ici (0 : ℝ), σ m) = 1) (hξ_nonneg : ∀ a ≥ 0, 0 ≤ ξ a)
    (hξ_int : ∀ t ≥ 0, IntegrableOn ξ (Icc 0 t) volume) (hJ₀_cont : ContinuousOn J₀ (Ici 0))
    (hJ₀_mono : MonotoneOn J₀ (Ici 0)) (hu_cont : ContinuousOn u (Ici 0))
    (hu_eq : ∀ t ≥ 0, u t = distributedVolterraOp ξ σ J₀ u t) {t : ℝ} (ht : 0 ≤ t) :
    u t = distributedCumForce ξ σ J₀ t := by
  have hp := distributedResponse_props hσ_nonneg hσ_int hσ_norm
  rw [distributedCumForce_eq_volterraCumForce]
  exact (volterra_wellPosed hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 hξ_nonneg hξ_int hJ₀_cont
    hJ₀_mono).2.2.2.2 u hu_cont
      (fun s hs ↦ distributedVolterraOp_eq_volterraOp ξ σ J₀ u ▸ hu_eq s hs) t ht

/-- When $\int_0^{J_0(\infty)} \sigma(m) \, dm = 0$, the distributed-resistance cumulative force of
infection satisfies $J(t) = J_0(t)$ for all $t \ge 0$. -/
theorem distributedCumForce_eq_of_integral_zero {ξ σ J₀ : ℝ → ℝ} {J₀_inf : ℝ}
    (hσ_nonneg : ∀ m ≥ 0, 0 ≤ σ m) (hσ_int : IntegrableOn σ (Ici 0) volume)
    (hJ₀_mono : MonotoneOn J₀ (Ici 0)) (hJ₀_nonneg : ∀ t ≥ 0, 0 ≤ J₀ t)
    (hJ₀_lim : Tendsto J₀ atTop (𝓝 J₀_inf)) (hσ_zero : (∫ m in (0 : ℝ)..J₀_inf, σ m) = 0)
    {t : ℝ} (ht : 0 ≤ t) : distributedCumForce ξ σ J₀ t = J₀ t := by
  have hJ₀_le : ∀ s ≥ 0, J₀ s ≤ J₀_inf := fun s hs ↦
    ge_of_tendsto hJ₀_lim (eventually_ge_atTop s |>.mono fun u hu ↦ hJ₀_mono hs (hs.trans hu) hu)
  have hresp0 : ∀ s ≥ 0, distributedResponse σ (J₀ s) = 0 := fun s hs ↦ by
    have hnn : 0 ≤ distributedResponse σ (J₀ s) := by
      rw [distributedResponse_apply]
      exact setIntegral_nonneg measurableSet_Ici fun m hm ↦
        mul_nonneg (hσ_nonneg m hm) (skellam_nonneg (posPart_nonneg _))
    refine le_antisymm ?_ hnn
    rw [distributedResponse_eq_intervalIntegral σ (hJ₀_nonneg s hs)]
    have hσ_sub : ∀ b : ℝ, IntegrableOn σ (Ioc 0 b) volume := fun _ ↦
      hσ_int.mono_set fun _ hx ↦ hx.1.le
    have hi1 : IntervalIntegrable (fun m ↦ σ m * skellam (J₀ s - m)) volume 0 (J₀ s) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (hJ₀_nonneg s hs)]
      refine (hσ_sub (J₀ s)).mono' ((hσ_sub (J₀ s)).aestronglyMeasurable.mul
        (continuous_skellam.comp (continuous_const.sub continuous_id)
          |>.aestronglyMeasurable.restrict)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with m hm
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hσ_nonneg m hm.1.le)
        (skellam_nonneg (sub_nonneg.mpr hm.2)))]
      exact mul_le_of_le_one_right (hσ_nonneg m hm.1.le) (skellam_le_one _)
    have hi2 : IntervalIntegrable σ volume 0 (J₀ s) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (hJ₀_nonneg s hs)).mpr (hσ_sub (J₀ s))
    have h1 : (∫ m in (0 : ℝ)..J₀ s, σ m * skellam (J₀ s - m)) ≤ ∫ m in (0 : ℝ)..J₀ s, σ m :=
      intervalIntegral.integral_mono_on (hJ₀_nonneg s hs) hi1 hi2 fun m hm ↦
        mul_le_of_le_one_right (hσ_nonneg m hm.1) (skellam_le_one _)
    have h2 : (∫ m in (0 : ℝ)..J₀ s, σ m) ≤ ∫ m in (0 : ℝ)..J₀_inf, σ m := by
      rw [intervalIntegral.integral_of_le (hJ₀_nonneg s hs),
        intervalIntegral.integral_of_le ((hJ₀_nonneg s hs).trans (hJ₀_le s hs))]
      exact setIntegral_mono_set (hσ_sub J₀_inf)
        ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun m hm ↦ hσ_nonneg m hm.1.le))
        (Eventually.of_forall (Ioc_subset_Ioc_right (hJ₀_le s hs)))
    exact (h1.trans h2).trans_eq hσ_zero
  have hiter : ∀ n : ℕ, ∀ s ≥ 0, distributedVolterraIter ξ σ J₀ n s = J₀ s := fun n ↦ by
    induction n with
    | zero => intro _ _; rw [distributedVolterraIter_zero]
    | succ n ih =>
      intro s hs
      rw [distributedVolterraIter_succ, distributedVolterraOp_apply,
        (intervalIntegral.integral_congr fun a ha ↦ by
          rw [uIcc_of_le hs] at ha
          rw [ih (s - a) (sub_nonneg.mpr ha.2), hresp0 (s - a) (sub_nonneg.mpr ha.2), zero_mul])
          |>.trans intervalIntegral.integral_zero, zero_add]
  rw [distributedCumForce_apply]; simp_rw [hiter _ t ht, ciSup_const]

/-! ### Asymptotic final-size convergence and lower bound -/

/-- As $t \to \infty$, `distributedCumForce ξ σ J₀ t` converges to the least nonnegative solution
`finalSizeCurve (distributedKernel R_d σ) J₀_inf` of both the infinite-interval and
finite-interval distributed final-size equations. -/
theorem tendsto_distributedCumForce_atTop {ξ σ J₀ : ℝ → ℝ} {J₀_inf : ℝ}
    (hσ_nonneg : ∀ m ≥ 0, 0 ≤ σ m) (hσ_int : IntegrableOn σ (Ici 0) volume)
    (hσ_norm : (∫ m in Ici (0 : ℝ), σ m) = 1) (hξ_nonneg : ∀ a ≥ 0, 0 ≤ ξ a)
    (hξ_int : IntegrableOn ξ (Ici 0) volume) (hJ₀_cont : ContinuousOn J₀ (Ici 0))
    (hJ₀_mono : MonotoneOn J₀ (Ici 0)) (hJ₀_nonneg : ∀ t ≥ 0, 0 ≤ J₀ t)
    (hJ₀_lim : Tendsto J₀ atTop (𝓝 J₀_inf)) :
    let R_d := ∫ a in Ici (0 : ℝ), ξ a
    let J_inf := finalSizeCurve (distributedKernel R_d σ) J₀_inf
    Tendsto (distributedCumForce ξ σ J₀) atTop (𝓝 J_inf) ∧
      J_inf = R_d * distributedResponse σ J_inf + J₀_inf ∧
      J_inf = distributedKernel R_d σ J_inf + J₀_inf ∧
      IsLeast {z ∈ Ici 0 | z = distributedKernel R_d σ z + J₀_inf} J_inf := by
  intro R_d J_inf
  have hp := distributedResponse_props hσ_nonneg hσ_int hσ_norm
  have hfs := volterra_finalSize_tendsto hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 hξ_nonneg hξ_int hJ₀_cont
    hJ₀_mono hJ₀_lim
  have hJ₀_inf_nn : 0 ≤ J₀_inf :=
    ge_of_tendsto hJ₀_lim (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ hJ₀_nonneg t ht)
  have hR_nn : 0 ≤ R_d := setIntegral_nonneg measurableSet_Ici hξ_nonneg
  set F := fun y ↦ R_d * distributedResponse σ y
  have hiter_eq : ∀ n : ℕ, 0 ≤ finalSizeIter F n J₀_inf ∧
      finalSizeIter F n J₀_inf = finalSizeIter (distributedKernel R_d σ) n J₀_inf := by
    intro n; induction n with
    | zero => rw [finalSizeIter_zero, finalSizeIter_zero]; exact ⟨hJ₀_inf_nn, rfl⟩
    | succ n ih =>
      rw [finalSizeIter_succ, finalSizeIter_succ]
      refine ⟨add_nonneg (mul_nonneg hR_nn (hp.2.2.1 _)) hJ₀_inf_nn, ?_⟩
      rw [← ih.2, ← mul_distributedResponse_eq_distributedKernel R_d σ ih.1]
  have hcurve_eq : finalSizeCurve F J₀_inf = J_inf := by
    simp_rw [J_inf, finalSizeCurve_apply, (hiter_eq _).2]
  have hleast_F : IsLeast {z ∈ Ici 0 | z = F z + J₀_inf} (finalSizeCurve F J₀_inf) :=
    isLeast_volterraKernel_fixedPoint hp.1.continuous hp.2.1 hp.2.2.1 hp.2.2.2 hR_nn hJ₀_inf_nn
  have hset_eq : {z ∈ Ici 0 | z = F z + J₀_inf} =
      {z ∈ Ici 0 | z = distributedKernel R_d σ z + J₀_inf} := by
    ext z; simp only [mem_ofPred_eq, mem_Ici]
    exact and_congr_right fun hz ↦ by
      dsimp only [F]; rw [mul_distributedResponse_eq_distributedKernel R_d σ hz]
  have hleast : IsLeast {z ∈ Ici 0 | z = distributedKernel R_d σ z + J₀_inf} J_inf := by
    rwa [hcurve_eq, hset_eq] at hleast_F
  rw [distributedCumForce_eq_volterraCumForce]
  refine ⟨hcurve_eq ▸ hfs.1, ?_, hleast.1.2, hleast⟩
  rw [mul_distributedResponse_eq_distributedKernel R_d σ hleast.1.1]
  exact hleast.1.2

/-- Total susceptible population $\int_0^\infty S_0(m) e^{-J(t)} \, dm$ converges as $t \to \infty$
to `finalSusceptibles S₀ J_inf`, where $S_0 = \int_0^\infty S_0(m) \, dm$. -/
theorem tendsto_distributedSusceptibles_atTop {ξ σ J₀ S₀_dens : ℝ → ℝ} {J_inf : ℝ}
    (hJ_lim : Tendsto (distributedCumForce ξ σ J₀) atTop (𝓝 J_inf)) :
    Tendsto
      (fun t ↦ ∫ m in Ici (0 : ℝ), S₀_dens m * Real.exp (-distributedCumForce ξ σ J₀ t)) atTop
      (𝓝 (finalSusceptibles (∫ m in Ici (0 : ℝ), S₀_dens m) J_inf)) := by
  simp_rw [integral_mul_const, finalSusceptibles_apply]
  exact ((Real.continuous_exp.tendsto (-J_inf)).comp hJ_lim.neg).const_mul _

/-- When $\mathcal{R}_\diamond \int_0^{J_0(\infty)} \sigma(m) \, dm > 1$, the distributed final
size satisfies $J(\infty) \ge J_0(\infty) + x$, where $x = \mathrm{skellamRoot}(c) > 0$ is the
unique positive root of $x = c f(x)$ with $c = \mathcal{R}_\diamond \int_0^{J_0(\infty)} \sigma$. -/
theorem distributed_finalSize_estim_below {σ : ℝ → ℝ} {R_d J₀_inf : ℝ}
    (hσ_nonneg : ∀ m ≥ 0, 0 ≤ σ m) (hσ_int : IntegrableOn σ (Ici 0) volume)
    (hJ₀_inf : 0 ≤ J₀_inf) (hc : 1 < R_d * ∫ m in (0 : ℝ)..J₀_inf, σ m) :
    let c := R_d * ∫ m in (0 : ℝ)..J₀_inf, σ m
    J₀_inf + skellamRoot c ≤ finalSizeCurve (distributedKernel R_d σ) J₀_inf := by
  intro c
  have hσ_sub : ∀ a b : ℝ, 0 ≤ a → IntegrableOn σ (Ioc a b) volume := fun a _ ha ↦
    hσ_int.mono_set fun _ hx ↦ ha.trans hx.1.le
  have hσ_ii : ∀ a b : ℝ, 0 ≤ a → a ≤ b → IntervalIntegrable σ volume a b := fun a b ha hab ↦
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr (hσ_sub a b ha)
  have hσf_ii : ∀ y : ℝ, ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ y →
      IntervalIntegrable (fun m ↦ σ m * skellam (y - m)) volume a b := fun y a b ha hab hby ↦ by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    refine (hσ_sub a b ha).mono' ((hσ_sub a b ha).aestronglyMeasurable.mul
      (continuous_skellam.comp (continuous_const.sub continuous_id)
        |>.aestronglyMeasurable.restrict)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with m hm
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hσ_nonneg m (ha.trans hm.1.le))
      (skellam_nonneg (sub_nonneg.mpr (hm.2.trans hby))))]
    exact mul_le_of_le_one_right (hσ_nonneg m (ha.trans hm.1.le)) (skellam_le_one _)
  have h_int_pos : 0 < ∫ m in (0 : ℝ)..J₀_inf, σ m := by
    rcases (intervalIntegral.integral_nonneg (μ := volume) hJ₀_inf fun m hm ↦
      hσ_nonneg m hm.1).eq_or_lt with h0 | hpos
    · exfalso; rw [← h0, mul_zero] at hc; linarith
    · exact hpos
  have hR_pos : 0 < R_d := by
    by_contra! hle
    linarith [mul_nonpos_of_nonpos_of_nonneg hle h_int_pos.le]
  set M := ∫ m in Ici (0 : ℝ), σ m
  set K := distributedKernel R_d σ
  have hK_props : ∀ y ≥ 0, 0 ≤ K y ∧ K y ≤ R_d * M := fun y hy ↦ by
    dsimp only [K]; rw [← mul_distributedResponse_eq_distributedKernel R_d σ hy]
    refine ⟨mul_nonneg hR_pos.le ?_, mul_le_mul_of_nonneg_left ?_ hR_pos.le⟩
    · rw [distributedResponse_apply]
      exact setIntegral_nonneg measurableSet_Ici fun m hm ↦
        mul_nonneg (hσ_nonneg m hm) (skellam_nonneg (posPart_nonneg _))
    · rw [distributedResponse_apply]
      exact setIntegral_mono_on (distributedResponse_integrable hσ_nonneg hσ_int y) hσ_int
        measurableSet_Ici fun m hm ↦ mul_le_of_le_one_right (hσ_nonneg m hm) (skellam_le_one _)
  have hK_mono : MonotoneOn K (Ici 0) := fun y₁ hy₁ y₂ hy₂ h12 ↦ by
    dsimp only [K]
    rw [← mul_distributedResponse_eq_distributedKernel R_d σ hy₁,
      ← mul_distributedResponse_eq_distributedKernel R_d σ hy₂,
      distributedResponse_apply, distributedResponse_apply]
    exact mul_le_mul_of_nonneg_left
      (setIntegral_mono_on (distributedResponse_integrable hσ_nonneg hσ_int y₁)
        (distributedResponse_integrable hσ_nonneg hσ_int y₂) measurableSet_Ici fun m hm ↦
        mul_le_mul_of_nonneg_left (skellam_mono (posPart_mono (sub_le_sub_right h12 m)))
          (hσ_nonneg m hm)) hR_pos.le
  have hK_cont : ContinuousOn K (Ici 0) := by
    have hresp_lip : LipschitzWith (Real.toNNReal M) (distributedResponse σ) := by
      refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
      rw [Real.coe_toNNReal M (setIntegral_nonneg measurableSet_Ici hσ_nonneg), Real.dist_eq,
        Real.dist_eq, distributedResponse_apply, distributedResponse_apply,
        ← integral_sub (distributedResponse_integrable hσ_nonneg hσ_int y₁)
          (distributedResponse_integrable hσ_nonneg hσ_int y₂)]
      calc |∫ m in Ici (0 : ℝ),
              (σ m * skellam (posPart (y₁ - m)) - σ m * skellam (posPart (y₂ - m)))|
          ≤ ∫ m in Ici (0 : ℝ), σ m * |y₁ - y₂| := by
            refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans
              (setIntegral_mono_on
                ((distributedResponse_integrable hσ_nonneg hσ_int y₁).sub
                  (distributedResponse_integrable hσ_nonneg hσ_int y₂)).norm
                (hσ_int.mul_const |y₁ - y₂|) measurableSet_Ici fun m hm ↦ ?_)
            have hlip : |skellam (posPart (y₁ - m)) - skellam (posPart (y₂ - m))| ≤ |y₁ - y₂| := by
              simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using
                (lipschitzWith_skellam_posPart m).dist_le_mul y₁ y₂
            rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hσ_nonneg m hm)]
            exact mul_le_mul_of_nonneg_left hlip (hσ_nonneg m hm)
        _ = M * |y₁ - y₂| := integral_mul_const _ _
    exact (continuous_const.mul hresp_lip.continuous).continuousOn.congr fun y hy ↦
      (mul_distributedResponse_eq_distributedKernel R_d σ hy).symm
  have hz_props : ∀ n : ℕ, J₀_inf ≤ finalSizeIter K n J₀_inf ∧
      finalSizeIter K n J₀_inf ≤ finalSizeIter K (n + 1) J₀_inf ∧
      finalSizeIter K n J₀_inf ≤ R_d * M + J₀_inf := by
    intro n; induction n with
    | zero =>
      rw [finalSizeIter_succ, finalSizeIter_zero]
      exact ⟨le_rfl, le_add_of_nonneg_left (hK_props J₀_inf hJ₀_inf).1,
        le_add_of_nonneg_left
          (mul_nonneg hR_pos.le (setIntegral_nonneg measurableSet_Ici hσ_nonneg))⟩
    | succ n ih =>
      have hnn_n : 0 ≤ finalSizeIter K n J₀_inf := hJ₀_inf.trans ih.1
      have hnn_s : 0 ≤ finalSizeIter K (n + 1) J₀_inf := hJ₀_inf.trans (ih.1.trans ih.2.1)
      refine ⟨by rw [finalSizeIter_succ]; exact le_add_of_nonneg_left (hK_props _ hnn_n).1, ?_,
        by rw [finalSizeIter_succ]; exact add_le_add_left (hK_props _ hnn_n).2 _⟩
      rw [finalSizeIter_succ K n, finalSizeIter_succ K (n + 1)]
      exact add_le_add_left (hK_mono hnn_n hnn_s ih.2.1) _
  set J_inf := finalSizeCurve K J₀_inf
  have hz_bdd : BddAbove (range fun n ↦ finalSizeIter K n J₀_inf) :=
    ⟨R_d * M + J₀_inf, by rintro _ ⟨n, rfl⟩; exact (hz_props n).2.2⟩
  have hz_lim : Tendsto (fun n ↦ finalSizeIter K n J₀_inf) atTop (𝓝 J_inf) := by
    dsimp only [J_inf]; rw [finalSizeCurve_apply]
    exact tendsto_atTop_ciSup (monotone_nat_of_le_succ fun n ↦ (hz_props n).2.1) hz_bdd
  have hJ_inf_ge : J₀_inf ≤ J_inf := by
    refine (hz_props 0).1.trans ?_
    dsimp only [J_inf]; rw [finalSizeCurve_apply]; exact le_ciSup hz_bdd 0
  have hJ_inf_fp : J_inf = K J_inf + J₀_inf := by
    have hk_lim : Tendsto (fun n ↦ K (finalSizeIter K n J₀_inf) + J₀_inf) atTop
        (𝓝 (K J_inf + J₀_inf)) :=
      (((hK_cont.continuousWithinAt (hJ₀_inf.trans hJ_inf_ge)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hz_lim
          (Eventually.of_forall fun n ↦ hJ₀_inf.trans (hz_props n).1))).add_const J₀_inf)
        |>.congr fun _ ↦ rfl
    exact tendsto_nhds_unique
      (by simpa only [finalSizeIter_succ] using (tendsto_add_atTop_iff_nat 1).mpr hz_lim) hk_lim
  have hconv_pos : 0 < ∫ m in (0 : ℝ)..J₀_inf, σ m * skellam (J₀_inf - m) := by
    rcases (intervalIntegral.integral_nonneg (μ := volume) hJ₀_inf fun m hm ↦
      mul_nonneg (hσ_nonneg m hm.1) (skellam_nonneg (sub_nonneg.mpr hm.2))).eq_or_lt with h0 | hpos
    · exfalso
      rw [intervalIntegral.integral_of_le hJ₀_inf] at h0
      have hae0 := (setIntegral_eq_zero_iff_of_nonneg_ae
        ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun m hm ↦
          mul_nonneg (hσ_nonneg m hm.1.le) (skellam_nonneg (sub_nonneg.mpr hm.2))))
        ((hσf_ii J₀_inf 0 J₀_inf le_rfl hJ₀_inf le_rfl).1)).mp h0.symm
      have hne_end : ∀ᵐ m : ℝ ∂volume, m ≠ J₀_inf := by rw [ae_iff]; simp [measure_singleton]
      have hσ_ae0 : σ =ᵐ[volume.restrict (Ioc 0 J₀_inf)] 0 := by
        filter_upwards [hae0, ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne_end]
          with m hm_prod hm_mem hm_ne
        exact (mul_eq_zero.mp hm_prod).resolve_right
          (skellam_pos (sub_pos.mpr (lt_of_le_of_ne hm_mem.2 hm_ne))).ne'
      have hσ0 : (∫ m in (0 : ℝ)..J₀_inf, σ m) = 0 := by
        rw [intervalIntegral.integral_of_le hJ₀_inf]; exact integral_eq_zero_of_ae hσ_ae0
      linarith
    · exact hpos
  set y := J_inf - J₀_inf
  have hy_pos : 0 < y := by
    have hz1 : finalSizeIter K 1 J₀_inf ≤ J_inf := by
      dsimp only [J_inf]; rw [finalSizeCurve_apply]; exact le_ciSup hz_bdd 1
    rw [finalSizeIter_succ, finalSizeIter_zero] at hz1
    dsimp only [K] at hz1; rw [distributedKernel_apply] at hz1
    have : 0 < R_d * ∫ m in (0 : ℝ)..J₀_inf, σ m * skellam (J₀_inf - m) :=
      mul_pos hR_pos hconv_pos
    dsimp only [y]; linarith
  have hy_ineq : c * skellam y ≤ y := by
    have hy_eq : y = R_d * ∫ m in (0 : ℝ)..J_inf, σ m * skellam (J_inf - m) := by
      have hfp := hJ_inf_fp; dsimp only [K] at hfp; rw [distributedKernel_apply] at hfp
      dsimp only [y]; linarith
    have htail_nn : 0 ≤ ∫ m in J₀_inf..J_inf, σ m * skellam (J_inf - m) :=
      intervalIntegral.integral_nonneg (μ := volume) hJ_inf_ge fun m hm ↦
        mul_nonneg (hσ_nonneg m (hJ₀_inf.trans hm.1)) (skellam_nonneg (sub_nonneg.mpr hm.2))
    have hlow : (∫ m in (0 : ℝ)..J₀_inf, σ m) * skellam y ≤
        ∫ m in (0 : ℝ)..J₀_inf, σ m * skellam (J_inf - m) := by
      rw [← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_mono_on hJ₀_inf
        ((hσ_ii 0 J₀_inf le_rfl hJ₀_inf).mul_const _)
        (hσf_ii J_inf 0 J₀_inf le_rfl hJ₀_inf hJ_inf_ge) fun m hm ↦ ?_
      exact mul_le_mul_of_nonneg_left
        (skellam_mono (by dsimp only [y]; linarith [hm.2])) (hσ_nonneg m hm.1)
    calc c * skellam y
        = R_d * ((∫ m in (0 : ℝ)..J₀_inf, σ m) * skellam y) := by dsimp only [c]; ring
      _ ≤ R_d * ((∫ m in (0 : ℝ)..J₀_inf, σ m * skellam (J_inf - m)) +
            ∫ m in J₀_inf..J_inf, σ m * skellam (J_inf - m)) :=
          mul_le_mul_of_nonneg_left (hlow.trans (le_add_of_nonneg_right htail_nn)) hR_pos.le
      _ = y := by
          rw [hy_eq, ← intervalIntegral.integral_add_adjacent_intervals
            (hσf_ii J_inf 0 J₀_inf le_rfl hJ₀_inf hJ_inf_ge)
            (hσf_ii J_inf J₀_inf J_inf hJ₀_inf hJ_inf_ge le_rfl)]
  rcases skellamRoot_spec hc with ⟨hx_pos, hx_eq⟩
  have hc_pos : 0 < c := zero_lt_one.trans hc
  have hxy : skellamRoot c ≤ y := by
    by_contra! hlt
    have hanti := strictAntiOn_skellam_div hy_pos hx_pos hlt
    have hdiv_x : skellam (skellamRoot c) / skellamRoot c = 1 / c := by
      rw [div_eq_div_iff hx_pos.ne' hc_pos.ne']; linarith
    have hdiv_y : skellam y / y ≤ 1 / c := by
      rw [div_le_div_iff₀ hy_pos hc_pos]; linarith
    linarith
  dsimp only [y] at hxy; linarith

end Papers.arxiv_2409_17278
