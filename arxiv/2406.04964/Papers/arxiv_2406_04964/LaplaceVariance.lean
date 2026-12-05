module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrien Carrel, "Neural Laplace for learning
   Stochastic Differential Equations", arXiv:2406.04964 (v1), https://arxiv.org/abs/2406.04964v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_04964.LaplaceGBM

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Exact Second Moment and Sharp Complex Variance Bounds for the GBM Laplace Transform

This module formalizes the exact two-time correlation double integral and sharp second-moment and
variance bounds for the Laplace transform of a Geometric Brownian Motion (Section 2.4, Theorem 2.3
`\label{theorem:gbm}`) of Adrien Carrel, *Neural Laplace for learning Stochastic Differential
Equations* (`arXiv:2406.04964v1`):

1. **Exact double-integral second moment for $\mathrm{Re}(s) > \mu + \frac{\sigma^2}{2}$**:
   Using Fubini–Tonelli on $([0, \infty) \times [0, \infty)) \times \Omega$ and the exact two-time
   Geometric Brownian Motion correlation
   $\mathbb{E}[X_t X_u] = X_0^2 e^{\mu(t+u) + \sigma^2 \min(t,u)}$,
   proves that for all $s \in \mathbb{C}$ with $\mathrm{Re}(s) > \mu + \frac{\sigma^2}{2}$,
   $$\mathbb{E}\left[\left(\int_0^\infty \|X_t e^{-st}\|\, dt\right)^2\right] =
     \frac{X_0^2}{(\mathrm{Re}(s) - \mu)\left(\mathrm{Re}(s) - \mu - \frac{\sigma^2}{2}\right)}$$
   (`integral_sq_integral_norm_gbmLaplaceIntegrand`).
2. **Sharp second-moment and variance bounds on the complex half-plane
   $\mathrm{Re}(s) > \mu + \frac{\sigma^2}{2}$**:
   - $\mathbb{E}[\|F(s)\|^2] \le
     \frac{X_0^2}{(\mathrm{Re}(s) - \mu)(\mathrm{Re}(s) - \mu - \sigma^2 / 2)}$
     (`integral_norm_sq_gbmLaplaceTransform_le_sharp`),
   - $\mathbb{V}[\|F(s)\|] \le
     \frac{X_0^2}{(\mathrm{Re}(s) - \mu)(\mathrm{Re}(s) - \mu - \sigma^2 / 2)} -
     \frac{X_0^2}{\|s - \mu\|^2} \le
     \frac{X_0^2}{(\mathrm{Re}(s) - \mu)(\mathrm{Re}(s) - \mu - \sigma^2 / 2)}$
     (`variance_norm_gbmLaplaceTransform_le_sub_sharp`,
     `variance_norm_gbmLaplaceTransform_le_sharp`).

## Main declarations

- `Papers.arxiv_2406_04964.integral_Ici_integral_Ici_exp_gbm_corr`,
  `Papers.arxiv_2406_04964.integral_sq_integral_norm_gbmLaplaceIntegrand`.
- `Papers.arxiv_2406_04964.integral_norm_sq_gbmLaplaceTransform_le_sharp`,
  `Papers.arxiv_2406_04964.variance_norm_gbmLaplaceTransform_le_sub_sharp`,
  `Papers.arxiv_2406_04964.variance_norm_gbmLaplaceTransform_le_sharp`.

## Source correspondence

Corresponds to `report.tex` (`arXiv:2406.04964v1`):
- Section 2.4, Theorem 2.3 (`\label{theorem:gbm}`, Part 2, lines 244–247 & 261–271):
  `integral_sq_integral_norm_gbmLaplaceIntegrand`,
  `integral_norm_sq_gbmLaplaceTransform_le_sharp`,
  `variance_norm_gbmLaplaceTransform_le_sub_sharp`,
  `variance_norm_gbmLaplaceTransform_le_sharp`.

## Formalization Notes

Establishes the sharp repaired second-moment and variance bounds on the half-plane
$\mathrm{Re}(s) > \mu + \frac{\sigma^2}{2}$ for Theorem 2.3 (`\label{theorem:gbm}`, `report.tex`,
lines 244–247). See `Papers.arxiv_2406_04964.LaplaceCounterexamples` and
`README.md#formalization-notes` for the exact real-frequency variance and counterexamples.
-/

public section

namespace Papers.arxiv_2406_04964

open MeasureTheory ProbabilityTheory Filter Set Real Complex TauCeti.Probability
open scoped NNReal ENNReal Topology ProbabilityTheory

noncomputable section

/-! ### Deterministic double integral of the two-time GBM correlation kernel -/

section DeterministicDoubleIntegral

/-- For $t \ge 0$ and $r > \mu$, the inner correlation integral over $u \in [0, \infty)$ decomposes
into its $[0, t]$ and $(t, \infty)$ pieces:
$$\int_0^\infty e^{(\mu - r)(t + u) + \sigma^2 \min(t, u)}\, du =
  e^{-(r - \mu) t} \left(\int_0^t e^{(\mu + \sigma^2 - r) u}\, du\right) +
  \frac{e^{-(2r - 2\mu - \sigma^2) t}}{r - \mu}.$$ -/
private lemma inner_gbm_corr_integral_eq (μ σ : ℝ) {r : ℝ} (hr : μ < r) {t : ℝ} (ht : 0 ≤ t) :
    (∫ u in Ici (0 : ℝ), rexp ((μ - r) * (t + u) + σ ^ 2 * min t u)) =
      rexp (-(r - μ) * t) * (∫ u in (0 : ℝ)..t, rexp ((μ + σ ^ 2 - r) * u)) +
        rexp (-(2 * r - 2 * μ - σ ^ 2) * t) / (r - μ) := by
  let f : ℝ → ℝ := fun u ↦ rexp ((μ - r) * (t + u) + σ ^ 2 * min t u)
  have hf_cont : Continuous f := by fun_prop
  have hf_int_Ioi : IntegrableOn f (Ioi (0 : ℝ)) := by
    have hdom : IntegrableOn
        (fun u : ℝ ↦ rexp ((μ + σ ^ 2 - r) * t) * rexp (-(r - μ) * u)) (Ioi (0 : ℝ)) :=
      (integrableOn_exp_mul_Ioi (by linarith : -(r - μ) < 0) 0).const_mul _
    refine Integrable.mono' hdom hf_cont.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u _ ↦ ?_)
    dsimp [f]
    rw [abs_of_nonneg (Real.exp_nonneg _), ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hmin : min t u ≤ t := min_le_left t u
    nlinarith [sq_nonneg σ]
  rw [integral_Ici_eq_integral_Ioi,
    ← intervalIntegral.integral_interval_add_Ioi hf_int_Ioi
      (hf_int_Ioi.mono_set (Ioi_subset_Ioi ht))]
  have hleft : (∫ u in (0 : ℝ)..t, f u) =
      rexp (-(r - μ) * t) * ∫ u in (0 : ℝ)..t, rexp ((μ + σ ^ 2 - r) * u) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    have hu' : u ∈ Icc (0 : ℝ) t := by simpa [uIcc_of_le ht] using hu
    dsimp [f]
    rw [min_eq_right hu'.2, ← Real.exp_add]
    congr 1
    ring
  have hright : (∫ u in Ioi t, f u) = rexp (-(2 * r - 2 * μ - σ ^ 2) * t) / (r - μ) := by
    have hcongr :
        EqOn f (fun u : ℝ ↦ rexp ((μ + σ ^ 2 - r) * t) * rexp (-(r - μ) * u)) (Ioi t) := by
      intro u (hu : t < u)
      dsimp [f]
      rw [min_eq_left hu.le, ← Real.exp_add]
      congr 1
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      integral_exp_mul_Ioi (by linarith : -(r - μ) < 0)]
    rw [neg_div_neg_eq, mul_div_assoc', ← Real.exp_add]
    congr 2
    ring
  rw [hleft, hright]

/-- Pointwise bound on $\int_0^t e^{a u}\, du$ for $t \ge 0$:
$$0 \le \int_0^t e^{a u}\, du \le t e^{\max(a, 0) t} \le e^{(\max(a, 0) + \delta) t} / \delta$$
for any $\delta > 0$. -/
private lemma intervalIntegral_exp_mul_le_exp (a : ℝ) {δ : ℝ} (hδ : 0 < δ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ (∫ u in (0 : ℝ)..t, rexp (a * u)) ∧
      (∫ u in (0 : ℝ)..t, rexp (a * u)) ≤ rexp ((max a 0 + δ) * t) / δ := by
  have hnn : 0 ≤ ∫ u in (0 : ℝ)..t, rexp (a * u) :=
    intervalIntegral.integral_nonneg ht fun u _ ↦ Real.exp_nonneg _
  refine ⟨hnn, ?_⟩
  have hle1 : (∫ u in (0 : ℝ)..t, rexp (a * u)) ≤ ∫ _ in (0 : ℝ)..t, rexp (max a 0 * t) := by
    refine intervalIntegral.integral_mono_on ht
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _) fun u hu ↦ ?_
    refine Real.exp_le_exp.mpr ?_
    calc a * u ≤ max a 0 * u := mul_le_mul_of_nonneg_right (le_max_left a 0) hu.1
      _ ≤ max a 0 * t := mul_le_mul_of_nonneg_left hu.2 (le_max_right a 0)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle1
  have hle2 : t ≤ rexp (δ * t) / δ := by
    rw [le_div_iff₀ hδ, mul_comm]
    linarith [add_one_le_exp (δ * t)]
  calc (∫ u in (0 : ℝ)..t, rexp (a * u))
      ≤ t * rexp (max a 0 * t) := hle1
    _ ≤ (rexp (δ * t) / δ) * rexp (max a 0 * t) :=
        mul_le_mul_of_nonneg_right hle2 (Real.exp_nonneg _)
    _ = rexp ((max a 0 + δ) * t) / δ := by
        rw [div_mul_eq_mul_div, ← Real.exp_add]
        congr 2
        ring

/-- **Exact deterministic double integral of the GBM correlation kernel**:
for all $X_0, \mu, \sigma, r \in \mathbb{R}$ with $r > \mu + \frac{\sigma^2}{2}$,
$$\int_0^\infty \left(\int_0^\infty X_0^2 e^{(\mu - r)(t + u) + \sigma^2 \min(t, u)}\, du\right)
  dt = \frac{X_0^2}{(r - \mu)\left(r - \mu - \frac{\sigma^2}{2}\right)}.$$ -/
theorem integral_Ici_integral_Ici_exp_gbm_corr (X₀ μ σ : ℝ) {r : ℝ}
    (hr : μ + σ ^ 2 / 2 < r) :
    (∫ t in Ici (0 : ℝ),
      (∫ u in Ici (0 : ℝ), X₀ ^ 2 * rexp ((μ - r) * (t + u) + σ ^ 2 * min t u))) =
      X₀ ^ 2 / ((r - μ) * (r - μ - σ ^ 2 / 2)) := by
  have hr_mu : μ < r := by nlinarith [sq_nonneg σ]
  have h2r : 0 < 2 * r - 2 * μ - σ ^ 2 := by linarith
  have hrm : 0 < r - μ := by linarith
  let a : ℝ := μ + σ ^ 2 - r
  let A : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, rexp (a * u)
  let I : ℝ → ℝ := fun t ↦
    rexp (-(r - μ) * t) * A t + rexp (-(2 * r - 2 * μ - σ ^ 2) * t) / (r - μ)
  have hpull :
      (∫ t in Ici (0 : ℝ),
        (∫ u in Ici (0 : ℝ), X₀ ^ 2 * rexp ((μ - r) * (t + u) + σ ^ 2 * min t u))) =
      X₀ ^ 2 * ∫ t in Ioi (0 : ℝ), I t := by
    rw [integral_Ici_eq_integral_Ioi, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    rw [integral_const_mul, inner_gbm_corr_integral_eq μ σ hr_mu ht.le]
  rw [hpull]
  let Ψ : ℝ → ℝ := fun t ↦
    -(rexp (-(r - μ) * t) / (r - μ)) * A t -
      2 * rexp (-(2 * r - 2 * μ - σ ^ 2) * t) / ((r - μ) * (2 * r - 2 * μ - σ ^ 2))
  have hA_deriv : ∀ t : ℝ, HasDerivAt A (rexp (a * t)) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right
      ((by fun_prop : Continuous fun u : ℝ ↦ rexp (a * u)).intervalIntegrable 0 t)
      ((by fun_prop : Continuous fun u : ℝ ↦ rexp (a * u)).stronglyMeasurableAtFilter _ _)
      (by fun_prop : Continuous fun u : ℝ ↦ rexp (a * u)).continuousAt
  have hΨ_deriv : ∀ t : ℝ, HasDerivAt Ψ (I t) t := by
    intro t
    have h1 : HasDerivAt (fun u : ℝ ↦ -(rexp (-(r - μ) * u) / (r - μ)))
        (rexp (-(r - μ) * t)) t := by
      have hd := ((((hasDerivAt_id' t).const_mul (-(r - μ))).exp).div_const (r - μ)).neg
      refine hd.congr_deriv ?_
      have hne : r - μ ≠ 0 := hrm.ne'
      field_simp [hne]
    have h2 : HasDerivAt
        (fun u : ℝ ↦
          2 * rexp (-(2 * r - 2 * μ - σ ^ 2) * u) / ((r - μ) * (2 * r - 2 * μ - σ ^ 2)))
        (-2 * rexp (-(2 * r - 2 * μ - σ ^ 2) * t) / (r - μ)) t := by
      have hd := ((((hasDerivAt_id' t).const_mul
        (-(2 * r - 2 * μ - σ ^ 2))).exp).const_mul 2).div_const
          ((r - μ) * (2 * r - 2 * μ - σ ^ 2))
      refine hd.congr_deriv ?_
      have hne2 : 2 * r - 2 * μ - σ ^ 2 ≠ 0 := h2r.ne'
      have hrew :
          2 * (rexp (-(2 * r - 2 * μ - σ ^ 2) * t) * (-(2 * r - 2 * μ - σ ^ 2) * 1)) =
            (-2 * rexp (-(2 * r - 2 * μ - σ ^ 2) * t)) * (2 * r - 2 * μ - σ ^ 2) := by ring
      rw [hrew, mul_div_mul_right _ _ hne2]
    have h3 := (h1.mul (hA_deriv t)).sub h2
    refine h3.congr_deriv ?_
    dsimp [I, a]
    have hexp : rexp (-(r - μ) * t) * rexp ((μ + σ ^ 2 - r) * t) =
        rexp (-(2 * r - 2 * μ - σ ^ 2) * t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc rexp (-(r - μ) * t) * A t +
          -(rexp (-(r - μ) * t) / (r - μ)) * rexp ((μ + σ ^ 2 - r) * t) -
          -2 * rexp (-(2 * r - 2 * μ - σ ^ 2) * t) / (r - μ)
        = rexp (-(r - μ) * t) * A t -
            (rexp (-(r - μ) * t) * rexp ((μ + σ ^ 2 - r) * t)) / (r - μ) +
            2 * rexp (-(2 * r - 2 * μ - σ ^ 2) * t) / (r - μ) := by ring
      _ = rexp (-(r - μ) * t) * A t +
            rexp (-(2 * r - 2 * μ - σ ^ 2) * t) / (r - μ) := by
          rw [hexp]
          ring
  let δ : ℝ := min (2 * r - 2 * μ - σ ^ 2) (r - μ) / 2
  have hδ : 0 < δ := half_pos (lt_min h2r hrm)
  have hrate : -(r - μ) + max a 0 + δ ≤ -δ := by
    have h1 : δ ≤ (2 * r - 2 * μ - σ ^ 2) / 2 :=
      div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
    have h2 : δ ≤ (r - μ) / 2 :=
      div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
    rcases le_total a 0 with ha | ha
    · rw [max_eq_right ha]
      linarith
    · rw [max_eq_left ha]
      dsimp [a]
      linarith
  have hA_bound : ∀ t ≥ (0 : ℝ), 0 ≤ rexp (-(r - μ) * t) * A t ∧
      rexp (-(r - μ) * t) * A t ≤ (1 / δ) * rexp (-δ * t) := by
    intro t ht
    obtain ⟨hA0, hAle⟩ := intervalIntegral_exp_mul_le_exp a hδ ht
    refine ⟨mul_nonneg (Real.exp_nonneg _) hA0, ?_⟩
    calc rexp (-(r - μ) * t) * A t
        ≤ rexp (-(r - μ) * t) * (rexp ((max a 0 + δ) * t) / δ) :=
          mul_le_mul_of_nonneg_left hAle (Real.exp_nonneg _)
      _ = (1 / δ) * rexp ((-(r - μ) + max a 0 + δ) * t) := by
          rw [mul_div_assoc', one_div_mul_eq_div, ← Real.exp_add]
          congr 2
          ring
      _ ≤ (1 / δ) * rexp (-δ * t) := by
          gcongr
  have hI_int : IntegrableOn I (Ioi (0 : ℝ)) := by
    have hA_cont : Continuous A :=
      intervalIntegral.continuous_primitive
        (fun u v ↦ (by fun_prop : Continuous fun x : ℝ ↦ rexp (a * x)).intervalIntegrable u v) 0
    have hI_cont : Continuous I := by
      dsimp [I]
      exact ((by fun_prop : Continuous fun t ↦ rexp (-(r - μ) * t)).mul hA_cont).add (by fun_prop)
    have hdom : IntegrableOn
        (fun t : ℝ ↦ (1 / δ) * rexp (-δ * t) +
          (1 / (r - μ)) * rexp (-(2 * r - 2 * μ - σ ^ 2) * t)) (Ioi (0 : ℝ)) :=
      ((integrableOn_exp_mul_Ioi (by linarith : -δ < 0) 0).const_mul (1 / δ)).add
        ((integrableOn_exp_mul_Ioi (by linarith : -(2 * r - 2 * μ - σ ^ 2) < 0) 0).const_mul
          (1 / (r - μ)))
    refine Integrable.mono' hdom hI_cont.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_)
    obtain ⟨h0, hle⟩ := hA_bound t ht.le
    have hI_nn : 0 ≤ I t := add_nonneg h0 (div_nonneg (Real.exp_nonneg _) hrm.le)
    rw [Real.norm_of_nonneg hI_nn]
    dsimp [I]
    have hdiv : rexp (-(2 * r - 2 * μ - σ ^ 2) * t) / (r - μ) =
        (1 / (r - μ)) * rexp (-(2 * r - 2 * μ - σ ^ 2) * t) := by ring
    linarith
  have hΨ_lim : Tendsto Ψ atTop (𝓝 0) := by
    have hlim1 : Tendsto (fun t : ℝ ↦ -(rexp (-(r - μ) * t) / (r - μ)) * A t) atTop (𝓝 0) := by
      have heq : (fun t : ℝ ↦ -(rexp (-(r - μ) * t) / (r - μ)) * A t) =
          fun t : ℝ ↦ -(1 / (r - μ)) * (rexp (-(r - μ) * t) * A t) := by
        ext t
        ring
      rw [heq, ← mul_zero (-(1 / (r - μ)))]
      refine Tendsto.const_mul _ (squeeze_zero' (eventually_ge_atTop 0 |>.mono fun t ht ↦
        (hA_bound t ht).1) (eventually_ge_atTop 0 |>.mono fun t ht ↦ (hA_bound t ht).2) ?_)
      simpa using (Real.tendsto_exp_atBot.comp
        (Filter.tendsto_id.const_mul_atTop_of_neg (by linarith : -δ < 0))).const_mul (1 / δ)
    have hlim2 : Tendsto
        (fun t : ℝ ↦
          2 * rexp (-(2 * r - 2 * μ - σ ^ 2) * t) / ((r - μ) * (2 * r - 2 * μ - σ ^ 2)))
        atTop (𝓝 0) := by
      simpa using ((Real.tendsto_exp_atBot.comp
        (Filter.tendsto_id.const_mul_atTop_of_neg
          (by linarith : -(2 * r - 2 * μ - σ ^ 2) < 0))).const_mul 2).div_const
            ((r - μ) * (2 * r - 2 * μ - σ ^ 2))
    have h := hlim1.sub hlim2
    rw [sub_zero] at h
    exact h
  have hIoi := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ ↦ hΨ_deriv t) hI_int hΨ_lim
  have hΨ0 : Ψ 0 = -(1 / ((r - μ) * (r - μ - σ ^ 2 / 2))) := by
    dsimp [Ψ, A]
    simp only [intervalIntegral.integral_same, mul_zero, Real.exp_zero, zero_sub]
    have h2eq : 2 * r - 2 * μ - σ ^ 2 = 2 * (r - μ - σ ^ 2 / 2) := by ring
    have hne1 : r - μ ≠ 0 := hrm.ne'
    have hne2 : r - μ - σ ^ 2 / 2 ≠ 0 := by linarith
    rw [h2eq]
    field_simp [hne1, hne2]
  rw [hIoi, hΨ0, sub_neg_eq_add, zero_add]
  ring

end DeterministicDoubleIntegral

/-! ### Exact Tonelli second moment and sharp complex variance bounds -/

section SharpVarianceBounds

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- Joint product integrability on $([0, \infty) \times [0, \infty)) \times \Omega$ of the two-time
GBM Laplace norm product
$((t, u), \omega) \mapsto \|e^{-st} X_t(\omega)\| \cdot \|e^{-su} X_u(\omega)\|$
whenever $\mathrm{Re}(s) > \mu + \frac{\sigma^2}{2}$. -/
private lemma integrable_prod_norm_gbmLaplaceIntegrand (hB : IsBrownianReal B P)
    (X₀ μ σ : ℝ) {s : ℂ} (hs : μ + σ ^ 2 / 2 < s.re) :
    let ν : Measure ℝ := volume.restrict (Ici (0 : ℝ))
    Integrable
      (fun p : (ℝ × ℝ) × Ω ↦
        (geometricBrownianMotion |X₀| μ σ B p.1.1.toNNReal p.2 * rexp (-s.re * p.1.1)) *
          (geometricBrownianMotion |X₀| μ σ B p.1.2.toNNReal p.2 * rexp (-s.re * p.1.2)))
      ((ν.prod ν).prod P) := by
  intro ν
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let G (t : ℝ) (ω : Ω) : ℝ :=
    geometricBrownianMotion |X₀| μ σ B t.toNNReal ω * rexp (-s.re * t)
  have hG1 : AEMeasurable (fun p : (ℝ × ℝ) × Ω ↦ G p.1.1 p.2) ((ν.prod ν).prod P) :=
    (aemeasurable_comp_geometricBrownianMotion hB |X₀| μ σ measurable_fst).mul
      (by fun_prop : Measurable fun p : (ℝ × ℝ) × Ω ↦ rexp (-s.re * p.1.1)).aemeasurable
  have hG2 : AEMeasurable (fun p : (ℝ × ℝ) × Ω ↦ G p.1.2 p.2) ((ν.prod ν).prod P) :=
    (aemeasurable_comp_geometricBrownianMotion hB |X₀| μ σ measurable_snd).mul
      (by fun_prop : Measurable fun p : (ℝ × ℝ) × Ω ↦ rexp (-s.re * p.1.2)).aemeasurable
  have hm : AEStronglyMeasurable
      (fun p : (ℝ × ℝ) × Ω ↦ G p.1.1 p.2 * G p.1.2 p.2) ((ν.prod ν).prod P) :=
    (hG1.mul hG2).aestronglyMeasurable
  rw [integrable_prod_iff hm]
  have hae_int : ∀ᵐ (q : ℝ × ℝ) ∂(ν.prod ν),
      Integrable (fun ω : Ω ↦ G q.1 ω * G q.2 ω) P := by
    refine ae_of_all (ν.prod ν) fun q ↦ ?_
    have hrew : (fun ω : Ω ↦ G q.1 ω * G q.2 ω) =
        fun ω : Ω ↦
          (rexp (-s.re * q.1) * rexp (-s.re * q.2)) *
            (geometricBrownianMotion |X₀| μ σ B q.1.toNNReal ω *
              geometricBrownianMotion |X₀| μ σ B q.2.toNNReal ω) := by
      ext ω
      dsimp [G]
      ring
    rw [hrew]
    exact (integrable_mul_geometricBrownianMotion hB.toIsPreBrownianReal |X₀| μ σ
      q.1.toNNReal q.2.toNNReal).const_mul _
  refine ⟨hae_int, ?_⟩
  have hae_box : ∀ᵐ (q : ℝ × ℝ) ∂(ν.prod ν), 0 ≤ q.1 ∧ 0 ≤ q.2 :=
    (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
      (ae_restrict_mem measurableSet_Ici)).and
      (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
        (ae_restrict_mem measurableSet_Ici))
  have hnorm_eq : ∀ᵐ (q : ℝ × ℝ) ∂(ν.prod ν),
      (∫ ω : Ω, ‖G q.1 ω * G q.2 ω‖ ∂P) =
        X₀ ^ 2 * rexp ((μ - s.re) * (q.1 + q.2) + σ ^ 2 * min q.1 q.2) := by
    filter_upwards [hae_box] with q ⟨hq1_nn, hq2_nn⟩
    have hG_nn (ω : Ω) : 0 ≤ G q.1 ω * G q.2 ω := by
      dsimp [G]
      have h1 : 0 ≤ geometricBrownianMotion |X₀| μ σ B q.1.toNNReal ω := by
        rw [← abs_geometricBrownianMotion]
        exact abs_nonneg _
      have h2 : 0 ≤ geometricBrownianMotion |X₀| μ σ B q.2.toNNReal ω := by
        rw [← abs_geometricBrownianMotion]
        exact abs_nonneg _
      positivity
    have hrew : (fun ω : Ω ↦ ‖G q.1 ω * G q.2 ω‖) =
        fun ω : Ω ↦
          (rexp (-s.re * q.1) * rexp (-s.re * q.2)) *
            (geometricBrownianMotion |X₀| μ σ B q.1.toNNReal ω *
              geometricBrownianMotion |X₀| μ σ B q.2.toNNReal ω) := by
      ext ω
      rw [Real.norm_of_nonneg (hG_nn ω)]
      dsimp [G]
      ring
    rw [integral_congr_ae (.of_forall (congrFun hrew)), integral_const_mul,
      integral_mul_geometricBrownianMotion_eq hB.toIsPreBrownianReal |X₀| μ σ
        q.1.toNNReal q.2.toNNReal,
      sq_abs, Real.coe_toNNReal q.1 hq1_nn, Real.coe_toNNReal q.2 hq2_nn]
    calc (rexp (-s.re * q.1) * rexp (-s.re * q.2)) *
          (X₀ ^ 2 * rexp (μ * (q.1 + q.2) + σ ^ 2 * min q.1 q.2))
        = X₀ ^ 2 * (rexp (-s.re * q.1) * rexp (-s.re * q.2) *
            rexp (μ * (q.1 + q.2) + σ ^ 2 * min q.1 q.2)) := by ring
      _ = X₀ ^ 2 * rexp ((μ - s.re) * (q.1 + q.2) + σ ^ 2 * min q.1 q.2) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 2
          ring
  rw [integrable_congr hnorm_eq]
  have hm_corr : AEStronglyMeasurable
      (fun q : ℝ × ℝ ↦ X₀ ^ 2 * rexp ((μ - s.re) * (q.1 + q.2) + σ ^ 2 * min q.1 q.2))
      (ν.prod ν) := (by fun_prop : Continuous _).aestronglyMeasurable
  rw [integrable_prod_iff hm_corr]
  have hr_mu : μ < s.re := by nlinarith [sq_nonneg σ]
  have hae_u : ∀ᵐ (t : ℝ) ∂ν,
      Integrable (fun u : ℝ ↦ X₀ ^ 2 * rexp ((μ - s.re) * (t + u) + σ ^ 2 * min t u)) ν := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t _
    change IntegrableOn
      (fun u : ℝ ↦ X₀ ^ 2 * rexp ((μ - s.re) * (t + u) + σ ^ 2 * min t u)) (Ici (0 : ℝ))
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    have hdom : IntegrableOn
        (fun u : ℝ ↦ (X₀ ^ 2 * rexp ((μ + σ ^ 2 - s.re) * t)) * rexp (-(s.re - μ) * u))
        (Ioi (0 : ℝ)) :=
      (integrableOn_exp_mul_Ioi (by linarith : -(s.re - μ) < 0) 0).const_mul _
    refine Integrable.mono' hdom (by fun_prop : Continuous _).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u _ ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity), mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sq_nonneg X₀)
    have hmin : min t u ≤ t := min_le_left t u
    nlinarith [sq_nonneg σ]
  refine ⟨hae_u, ?_⟩
  have hinner_norm : ∀ᵐ (t : ℝ) ∂ν,
      (∫ u : ℝ, ‖X₀ ^ 2 * rexp ((μ - s.re) * (t + u) + σ ^ 2 * min t u)‖ ∂ν) =
        X₀ ^ 2 * (rexp (-(s.re - μ) * t) * (∫ u in (0 : ℝ)..t, rexp ((μ + σ ^ 2 - s.re) * u)) +
          rexp (-(2 * s.re - 2 * μ - σ ^ 2) * t) / (s.re - μ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t (ht : 0 ≤ t)
    have hnn (u : ℝ) :
        ‖X₀ ^ 2 * rexp ((μ - s.re) * (t + u) + σ ^ 2 * min t u)‖ =
          X₀ ^ 2 * rexp ((μ - s.re) * (t + u) + σ ^ 2 * min t u) :=
      Real.norm_of_nonneg (by positivity)
    simp_rw [hnn]
    change (∫ u in Ici (0 : ℝ), X₀ ^ 2 * rexp ((μ - s.re) * (t + u) + σ ^ 2 * min t u)) = _
    rw [integral_const_mul, inner_gbm_corr_integral_eq μ σ hr_mu ht]
  rw [integrable_congr hinner_norm]
  change IntegrableOn
    (fun t : ℝ ↦ X₀ ^ 2 *
      (rexp (-(s.re - μ) * t) * (∫ u in (0 : ℝ)..t, rexp ((μ + σ ^ 2 - s.re) * u)) +
        rexp (-(2 * s.re - 2 * μ - σ ^ 2) * t) / (s.re - μ))) (Ici (0 : ℝ))
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  let δ : ℝ := min (2 * s.re - 2 * μ - σ ^ 2) (s.re - μ) / 2
  have h2r : 0 < 2 * s.re - 2 * μ - σ ^ 2 := by linarith
  have hrm : 0 < s.re - μ := by linarith
  have hδ : 0 < δ := half_pos (lt_min h2r hrm)
  have hdom : IntegrableOn
      (fun t : ℝ ↦ X₀ ^ 2 * ((1 / δ) * rexp (-δ * t) +
        (1 / (s.re - μ)) * rexp (-(2 * s.re - 2 * μ - σ ^ 2) * t))) (Ioi (0 : ℝ)) :=
    (((integrableOn_exp_mul_Ioi (by linarith : -δ < 0) 0).const_mul (1 / δ)).add
      ((integrableOn_exp_mul_Ioi (by linarith : -(2 * s.re - 2 * μ - σ ^ 2) < 0) 0).const_mul
        (1 / (s.re - μ)))).const_mul (X₀ ^ 2)
  have hcont_t : Continuous
      (fun t : ℝ ↦ X₀ ^ 2 *
        (rexp (-(s.re - μ) * t) * (∫ u in (0 : ℝ)..t, rexp ((μ + σ ^ 2 - s.re) * u)) +
          rexp (-(2 * s.re - 2 * μ - σ ^ 2) * t) / (s.re - μ))) := by
    have hA_cont : Continuous (fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, rexp ((μ + σ ^ 2 - s.re) * u)) :=
      intervalIntegral.continuous_primitive
        (fun u v ↦
          (by fun_prop : Continuous fun x : ℝ ↦ rexp ((μ + σ ^ 2 - s.re) * x)).intervalIntegrable
            u v) 0
    exact continuous_const.mul
      (((by fun_prop : Continuous fun t ↦ rexp (-(s.re - μ) * t)).mul hA_cont).add (by fun_prop))
  refine Integrable.mono' hdom hcont_t.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_)
  obtain ⟨hA0, hAle⟩ := intervalIntegral_exp_mul_le_exp (μ + σ ^ 2 - s.re) hδ ht.le
  have hrate : -(s.re - μ) + max (μ + σ ^ 2 - s.re) 0 + δ ≤ -δ := by
    have h1 : δ ≤ (2 * s.re - 2 * μ - σ ^ 2) / 2 :=
      div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
    have h2 : δ ≤ (s.re - μ) / 2 :=
      div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
    rcases le_total (μ + σ ^ 2 - s.re) 0 with ha | ha
    · rw [max_eq_right ha]; linarith
    · rw [max_eq_left ha]; linarith
  have hAb : rexp (-(s.re - μ) * t) * (∫ u in (0 : ℝ)..t, rexp ((μ + σ ^ 2 - s.re) * u)) ≤
      (1 / δ) * rexp (-δ * t) := by
    calc rexp (-(s.re - μ) * t) * (∫ u in (0 : ℝ)..t, rexp ((μ + σ ^ 2 - s.re) * u))
        ≤ rexp (-(s.re - μ) * t) * (rexp ((max (μ + σ ^ 2 - s.re) 0 + δ) * t) / δ) :=
          mul_le_mul_of_nonneg_left hAle (Real.exp_nonneg _)
      _ = (1 / δ) * rexp ((-(s.re - μ) + max (μ + σ ^ 2 - s.re) 0 + δ) * t) := by
          rw [mul_div_assoc', one_div_mul_eq_div, ← Real.exp_add]
          congr 2
          ring
      _ ≤ (1 / δ) * rexp (-δ * t) := by
          gcongr
  have hnn : 0 ≤ X₀ ^ 2 *
      (rexp (-(s.re - μ) * t) * (∫ u in (0 : ℝ)..t, rexp ((μ + σ ^ 2 - s.re) * u)) +
        rexp (-(2 * s.re - 2 * μ - σ ^ 2) * t) / (s.re - μ)) := by
    refine mul_nonneg (sq_nonneg X₀) (add_nonneg (mul_nonneg (Real.exp_nonneg _) hA0) ?_)
    exact div_nonneg (Real.exp_nonneg _) hrm.le
  rw [Real.norm_of_nonneg hnn]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg X₀)
  have hdiv : rexp (-(2 * s.re - 2 * μ - σ ^ 2) * t) / (s.re - μ) =
      (1 / (s.re - μ)) * rexp (-(2 * s.re - 2 * μ - σ ^ 2) * t) := by ring
  linarith

/-- **Exact second moment of the integrated GBM Laplace norm**:
for all $s \in \mathbb{C}$ with $\mathrm{Re}(s) > \mu + \frac{\sigma^2}{2}$,
$$\mathbb{E}\left[\left(\int_0^\infty \|X_t e^{-st}\|\, dt\right)^2\right] =
  \frac{X_0^2}{(\mathrm{Re}(s) - \mu)\left(\mathrm{Re}(s) - \mu - \frac{\sigma^2}{2}\right)}.$$ -/
theorem integral_sq_integral_norm_gbmLaplaceIntegrand (hB : IsBrownianReal B P)
    (X₀ μ σ : ℝ) {s : ℂ} (hs : μ + σ ^ 2 / 2 < s.re) :
    (∫ ω : Ω,
      (∫ t in Ioi (0 : ℝ),
        ‖cexp (-s * (t : ℂ)) * (geometricBrownianMotion X₀ μ σ B t.toNNReal ω : ℂ)‖) ^ 2 ∂P) =
      X₀ ^ 2 / ((s.re - μ) * (s.re - μ - σ ^ 2 / 2)) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let ν : Measure ℝ := volume.restrict (Ici (0 : ℝ))
  let G (t : ℝ) (ω : Ω) : ℝ :=
    geometricBrownianMotion |X₀| μ σ B t.toNNReal ω * rexp (-s.re * t)
  have hsq_eq (ω : Ω) :
      (∫ t in Ioi (0 : ℝ),
        ‖cexp (-s * (t : ℂ)) * (geometricBrownianMotion X₀ μ σ B t.toNNReal ω : ℂ)‖) ^ 2 =
      ∫ q : ℝ × ℝ, G q.1 ω * G q.2 ω ∂(ν.prod ν) := by
    rw [← integral_Ici_eq_integral_Ioi]
    simp_rw [norm_gbmLaplaceIntegrand_eq X₀ μ σ B s _ ω]
    change (∫ t : ℝ, G t ω ∂ν) ^ 2 = ∫ q : ℝ × ℝ, G q.1 ω * G q.2 ω ∂(ν.prod ν)
    rw [sq, ← integral_prod_mul]
  simp_rw [hsq_eq]
  have hint := integrable_prod_norm_gbmLaplaceIntegrand hB X₀ μ σ hs
  have hfub :
      (∫ ω : Ω, (∫ q : ℝ × ℝ, G q.1 ω * G q.2 ω ∂(ν.prod ν)) ∂P) =
      ∫ q : ℝ × ℝ, (∫ ω : Ω, G q.1 ω * G q.2 ω ∂P) ∂(ν.prod ν) := by
    rw [← integral_prod_symm _ hint, integral_prod _ hint]
  rw [hfub]
  have hae_box : ∀ᵐ (q : ℝ × ℝ) ∂(ν.prod ν), 0 ≤ q.1 ∧ 0 ≤ q.2 :=
    (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
      (ae_restrict_mem measurableSet_Ici)).and
      (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
        (ae_restrict_mem measurableSet_Ici))
  have hinner_eq : ∀ᵐ (q : ℝ × ℝ) ∂(ν.prod ν),
      (∫ ω : Ω, G q.1 ω * G q.2 ω ∂P) =
        X₀ ^ 2 * rexp ((μ - s.re) * (q.1 + q.2) + σ ^ 2 * min q.1 q.2) := by
    filter_upwards [hae_box] with q ⟨hq1_nn, hq2_nn⟩
    have hrew : (fun ω : Ω ↦ G q.1 ω * G q.2 ω) =
        fun ω : Ω ↦
          (rexp (-s.re * q.1) * rexp (-s.re * q.2)) *
            (geometricBrownianMotion |X₀| μ σ B q.1.toNNReal ω *
              geometricBrownianMotion |X₀| μ σ B q.2.toNNReal ω) := by
      ext ω
      dsimp [G]
      ring
    rw [integral_congr_ae (.of_forall (congrFun hrew)), integral_const_mul,
      integral_mul_geometricBrownianMotion_eq hB.toIsPreBrownianReal |X₀| μ σ
        q.1.toNNReal q.2.toNNReal,
      sq_abs, Real.coe_toNNReal q.1 hq1_nn, Real.coe_toNNReal q.2 hq2_nn]
    calc (rexp (-s.re * q.1) * rexp (-s.re * q.2)) *
          (X₀ ^ 2 * rexp (μ * (q.1 + q.2) + σ ^ 2 * min q.1 q.2))
        = X₀ ^ 2 * (rexp (-s.re * q.1) * rexp (-s.re * q.2) *
            rexp (μ * (q.1 + q.2) + σ ^ 2 * min q.1 q.2)) := by ring
      _ = X₀ ^ 2 * rexp ((μ - s.re) * (q.1 + q.2) + σ ^ 2 * min q.1 q.2) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 2
          ring
  rw [integral_congr_ae hinner_eq]
  have hint_q : Integrable
      (fun q : ℝ × ℝ ↦ X₀ ^ 2 * rexp ((μ - s.re) * (q.1 + q.2) + σ ^ 2 * min q.1 q.2))
      (ν.prod ν) := by
    rw [← integrable_congr hinner_eq]
    exact hint.integral_prod_left
  rw [integral_prod _ hint_q]
  exact integral_Ici_integral_Ici_exp_gbm_corr X₀ μ σ hs

/-- **Sharp complex second-moment bound for the GBM Laplace transform**:
for all $s \in \mathbb{C}$ with $\mathrm{Re}(s) > \mu + \frac{\sigma^2}{2}$,
$$\mathbb{E}\left[\|F(s)\|^2\right] \le
  \frac{X_0^2}{(\mathrm{Re}(s) - \mu)\left(\mathrm{Re}(s) - \mu - \frac{\sigma^2}{2}\right)}.$$ -/
theorem integral_norm_sq_gbmLaplaceTransform_le_sharp (hB : IsBrownianReal B P)
    (X₀ μ σ : ℝ) {s : ℂ} (hs : μ + σ ^ 2 / 2 < s.re) :
    ∫ ω, ‖gbmLaplaceTransform X₀ μ σ B s ω‖ ^ 2 ∂P ≤
      X₀ ^ 2 / ((s.re - μ) * (s.re - μ - σ ^ 2 / 2)) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  rw [← integral_sq_integral_norm_gbmLaplaceIntegrand hB X₀ μ σ hs]
  have hint_lhs : Integrable (fun ω ↦ ‖gbmLaplaceTransform X₀ μ σ B s ω‖ ^ 2) P :=
    (memLp_two_norm_gbmLaplaceTransform hB X₀ μ σ hs).integrable_sq
  have hint_rhs : Integrable
      (fun ω : Ω ↦
        (∫ t in Ioi (0 : ℝ),
          ‖cexp (-s * (t : ℂ)) *
            (geometricBrownianMotion X₀ μ σ B t.toNNReal ω : ℂ)‖) ^ 2) P := by
    let ν : Measure ℝ := volume.restrict (Ici (0 : ℝ))
    let G (t : ℝ) (ω : Ω) : ℝ :=
      geometricBrownianMotion |X₀| μ σ B t.toNNReal ω * rexp (-s.re * t)
    have hsq_eq :
        (fun ω : Ω ↦
          (∫ t in Ioi (0 : ℝ),
            ‖cexp (-s * (t : ℂ)) *
              (geometricBrownianMotion X₀ μ σ B t.toNNReal ω : ℂ)‖) ^ 2) =
        fun ω : Ω ↦ ∫ q : ℝ × ℝ, G q.1 ω * G q.2 ω ∂(ν.prod ν) := by
      ext ω
      rw [← integral_Ici_eq_integral_Ioi]
      simp_rw [norm_gbmLaplaceIntegrand_eq X₀ μ σ B s _ ω]
      change (∫ t : ℝ, G t ω ∂ν) ^ 2 = ∫ q : ℝ × ℝ, G q.1 ω * G q.2 ω ∂(ν.prod ν)
      rw [sq, ← integral_prod_mul]
    rw [hsq_eq]
    exact (integrable_prod_norm_gbmLaplaceIntegrand hB X₀ μ σ hs).integral_prod_right
  refine integral_mono_ae hint_lhs hint_rhs (.of_forall fun ω ↦ ?_)
  dsimp only
  rw [gbmLaplaceTransform_def]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2

/-- **Sharp complex variance bound for the GBM Laplace transform (subtracting
$\|\mathbb{E}[F(s)]\|^2$)**:
for all $s \in \mathbb{C}$ with $\mathrm{Re}(s) > \mu + \frac{\sigma^2}{2}$,
$$\mathbb{V}\left[\|F(s)\|\right] \le
  \frac{X_0^2}{(\mathrm{Re}(s) - \mu)\left(\mathrm{Re}(s) - \mu - \frac{\sigma^2}{2}\right)} -
  \frac{X_0^2}{\|s - \mu\|^2}.$$ -/
theorem variance_norm_gbmLaplaceTransform_le_sub_sharp (hB : IsBrownianReal B P)
    (X₀ μ σ : ℝ) {s : ℂ} (hs : μ + σ ^ 2 / 2 < s.re) :
    Var[fun ω ↦ ‖gbmLaplaceTransform X₀ μ σ B s ω‖; P] ≤
      X₀ ^ 2 / ((s.re - μ) * (s.re - μ - σ ^ 2 / 2)) -
        X₀ ^ 2 / ‖s - (μ : ℂ)‖ ^ 2 := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hs_mu : μ < s.re := by nlinarith [sq_nonneg σ]
  have hmem := memLp_two_norm_gbmLaplaceTransform hB X₀ μ σ hs
  rw [variance_eq_sub hmem, Pi.pow_def]
  have hmean_ge :
      X₀ ^ 2 / ‖s - (μ : ℂ)‖ ^ 2 ≤ (∫ ω, ‖gbmLaplaceTransform X₀ μ σ B s ω‖ ∂P) ^ 2 := by
    have h1 := norm_integral_le_integral_norm (gbmLaplaceTransform X₀ μ σ B s) (μ := P)
    rw [integral_gbmLaplaceTransform hB X₀ μ σ hs_mu, norm_div, Complex.norm_real,
      Real.norm_eq_abs] at h1
    have hsq := pow_le_pow_left₀ (by positivity) h1 2
    rwa [div_pow, sq_abs] at hsq
  linarith [integral_norm_sq_gbmLaplaceTransform_le_sharp hB X₀ μ σ hs]

/-- **Sharp complex variance bound for the GBM Laplace transform**:
for all $s \in \mathbb{C}$ with $\mathrm{Re}(s) > \mu + \frac{\sigma^2}{2}$,
$$\mathbb{V}\left[\|F(s)\|\right] \le
  \frac{X_0^2}{(\mathrm{Re}(s) - \mu)\left(\mathrm{Re}(s) - \mu - \frac{\sigma^2}{2}\right)}.$$ -/
theorem variance_norm_gbmLaplaceTransform_le_sharp (hB : IsBrownianReal B P)
    (X₀ μ σ : ℝ) {s : ℂ} (hs : μ + σ ^ 2 / 2 < s.re) :
    Var[fun ω ↦ ‖gbmLaplaceTransform X₀ μ σ B s ω‖; P] ≤
      X₀ ^ 2 / ((s.re - μ) * (s.re - μ - σ ^ 2 / 2)) := by
  have h := variance_norm_gbmLaplaceTransform_le_sub_sharp hB X₀ μ σ hs
  have hnn : 0 ≤ X₀ ^ 2 / ‖s - (μ : ℂ)‖ ^ 2 := by positivity
  linarith

end SharpVarianceBounds

end

end Papers.arxiv_2406_04964
