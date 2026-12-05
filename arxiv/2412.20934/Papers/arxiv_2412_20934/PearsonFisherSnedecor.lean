module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saber Jafarizadeh, "Optimal Diffusion
   Processes", arXiv:2412.20934 (v1), https://arxiv.org/abs/2412.20934, DOI:
   https://doi.org/10.1109/LCSYS.2018.2843172. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_20934.HypergeometricODE
public import Papers.arxiv_2412_20934.OptimalDiffusion
public import TauCeti.Probability.Distributions.FisherSnedecor.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Probability.Distributions.FisherSnedecor.Moments

/-!
# Fisher–Snedecor Pearson Diffusion Process (Table 1, Row 7)

This module formalizes Section 5.1, Row 7 (the Fisher–Snedecor diffusion
process on $(0, \infty)$ for $\nu_1 > 0$, $\nu_2 > 4$) of Saber Jafarizadeh, *Optimal Diffusion
Processes*, `arXiv:2412.20934v1` (`Diffusion_Process_ArXiv_Format.tex`, lines 3182–3275), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* Stationary density `fisherDiffusionDensity ν₁ ν₂`, first moment $\nu_2 / (\nu_2 - 2)$,
  stationary variance $2 \nu_2^2 (\nu_1 + \nu_2 - 2) / (\nu_1 (\nu_2 - 2)^2 (\nu_2 - 4))$,
  linear drift `fisherDiffusionDrift ν₁ ν₂`, volatility `fisherDiffusionVolatility ν₁ ν₂`,
  reversibility, average variance $\nu_2 (\nu_1 + \nu_2 - 2) / ((\nu_2 - 2)(\nu_2 - 4))$, and
  optimality ($\lambda_1^* = \nu_1 (\nu_2 - 2) / (2 \nu_2)$).
* Hypergeometric eigenfunctions `fisherDiffusionEigenfn n ν₁ ν₂` satisfying the Fisher–Snedecor
  differential equation and forming Sturm–Liouville and generator eigenpairs with eigenvalue
  $\frac{\nu_1}{2\nu_2} n (\nu_2 - 2n)$ for $4n < \nu_2$.
* Counterexamples to the printed Table 1 spectral gap, eigenvalue formula, average variance,
  drift/ODE coefficient, and unnormalized eigenfunction prefactor.

## Main declarations

* `Papers.arxiv_2412_20934.fisherDiffusionDensity`,
  `Papers.arxiv_2412_20934.isStationaryDensityOn_fisherDiffusionDensity`,
  `Papers.arxiv_2412_20934.firstMoment_fisherDiffusionDensity`,
  `Papers.arxiv_2412_20934.stationaryVariance_fisherDiffusionDensity`,
  `Papers.arxiv_2412_20934.fisherDiffusionDrift`,
  `Papers.arxiv_2412_20934.fisherDiffusionVolatility`,
  `Papers.arxiv_2412_20934.isReversibleDiffusionOn_fisherDiffusion`,
  `Papers.arxiv_2412_20934.averageVariance_fisherDiffusion`,
  `Papers.arxiv_2412_20934.fisherDiffusion_optimal`,
  `Papers.arxiv_2412_20934.fisherDiffusionEigenfn`,
  `Papers.arxiv_2412_20934.fisherDiffusionEigenfn_ode`,
  `Papers.arxiv_2412_20934.isSturmLiouvilleEigenpair_fisherDiffusionEigenfn`,
  `Papers.arxiv_2412_20934.isGeneratorEigenpair_fisherDiffusionEigenfn`,
  `Papers.arxiv_2412_20934.fisherDiffusion_table1_printed_counterexample`.

## Source correspondence

* `Diffusion_Process_ArXiv_Format.tex`, Section 5.1, Row 7 (Fisher–Snedecor
  Diffusion, lines 3182–3275).

## Formalization Notes

* **Table 1, Row 7 (Fisher–Snedecor Diffusion)**: the eigenvalues are printed with $6 + \nu_2 - 2n$
  instead of $\nu_2 - 2n$, $\lambda_1$ as $\nu_1 (2/\nu_2 + 1/2)$ instead of
  $\nu_1 (\nu_2 - 2) / (2\nu_2)$, the average variance as $\nu_2 (\nu_2 - 4) / (\nu_1 + \nu_2 - 2)$
  instead of $\nu_2 (\nu_1 + \nu_2 - 2) / ((\nu_2 - 2)(\nu_2 - 4))$, the drift/ODE coefficient has
  an extraneous $-1$ and wrong slope sign, and the printed prefactor $\nu_1 \nu_2^n 2^{n-1}$ fails
  $L^2(\pi)$ unit normalization (e.g., yielding squared norm $4 \neq 1$ at $n = 0, \nu_1 = 4,
  \nu_2 = 6$).
-/

public section

noncomputable section

namespace Papers.arxiv_2412_20934

open Filter Finset MeasureTheory Polynomial ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### Helper Lemmas -/

section Helpers

private lemma openInterval_zero_top : openInterval 0 ⊤ = Set.Ioi (0 : ℝ) := by
  rw [← EReal.coe_zero, openInterval_coe_top]

private lemma rightFilter_zero : rightFilter 0 = nhdsWithin (0 : ℝ) (Set.Ioi 0) := by
  rw [← EReal.coe_zero, rightFilter_coe]

private lemma zero_lt_top_ereal : (0 : EReal) < ⊤ :=
  EReal.coe_zero ▸ EReal.coe_lt_top 0

private lemma exists_poly_comp_aff (P : ℝ[X]) (p q : ℝ) :
    ∃ Q : ℝ[X], Q.natDegree ≤ P.natDegree ∧ ∀ x : ℝ, P.eval (p + q * x) = Q.eval x := by
  refine ⟨P.comp (C p + C q * X), natDegree_comp_le.trans ?_, fun x ↦ ?_⟩
  · have hd : (C p + C q * X : ℝ[X]).natDegree ≤ 1 := by compute_degree!
    simpa using Nat.mul_le_mul_left P.natDegree hd
  · simp [eval_comp]

private lemma abs_poly_eval_le_sum_pow (P : ℝ[X]) {d : ℕ} (hdeg : P.natDegree ≤ d) {x : ℝ}
    (hx : 0 ≤ x) :
    |P.eval x| ≤ ∑ r ∈ range (d + 1), |P.coeff r| * x ^ r := by
  rw [P.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg) x]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ ↦ ?_)
  rw [abs_mul, abs_pow, abs_of_nonneg hx]

end Helpers

/-! ### Row 7: Fisher–Snedecor Diffusion Process -/

section Row7Fisher

/-- Stationary probability density of the Fisher–Snedecor diffusion process on `(0, ∞)`:
$\pi(x) = \frac{(\nu_1/\nu_2)^{\nu_1/2} x^{\nu_1/2 - 1}}
{B(\nu_1/2, \nu_2/2)(1 + (\nu_1/\nu_2)x)^{(\nu_1+\nu_2)/2}}$. -/
@[expose] def fisherDiffusionDensity (ν₁ ν₂ x : ℝ) : ℝ :=
  TauCeti.Probability.fisherSnedecorPDFReal ν₁ ν₂ x

/-- Definitional function equality for `fisherDiffusionDensity`. -/
lemma fisherDiffusionDensity_def (ν₁ ν₂ : ℝ) :
    fisherDiffusionDensity ν₁ ν₂ = TauCeti.Probability.fisherSnedecorPDFReal ν₁ ν₂ := rfl

/-- Pointwise evaluation of `fisherDiffusionDensity`. -/
@[simp, grind =] lemma fisherDiffusionDensity_apply (ν₁ ν₂ x : ℝ) :
    fisherDiffusionDensity ν₁ ν₂ x = TauCeti.Probability.fisherSnedecorPDFReal ν₁ ν₂ x := rfl

private lemma isStationaryDensityOn_and_measure_fisher {ν₁ ν₂ : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 4 < ν₂) :
    IsStationaryDensityOn 0 ⊤ (fisherDiffusionDensity ν₁ ν₂) ∧
      stationaryMeasure 0 ⊤ (fisherDiffusionDensity ν₁ ν₂) =
        TauCeti.Probability.fisherSnedecorMeasure ν₁ ν₂ := by
  have hν₂_pos : 0 < ν₂ := by linarith
  have : IsProbabilityMeasure (TauCeti.Probability.fisherSnedecorMeasure ν₁ ν₂) :=
    TauCeti.Probability.isProbabilityMeasure_fisherSnedecorMeasure hν₁ hν₂_pos
  have hμ : TauCeti.Probability.fisherSnedecorMeasure ν₁ ν₂ =
      volume.withDensity (fun x ↦ ENNReal.ofReal (fisherDiffusionDensity ν₁ ν₂ x)) := by
    rw [TauCeti.Probability.fisherSnedecorMeasure_eq_withDensity]
    congr 1; funext x; exact TauCeti.Probability.fisherSnedecorPDF_eq_ofReal ν₁ ν₂ x
  have hcont : ContinuousOn (fisherDiffusionDensity ν₁ ν₂) (openInterval 0 ⊤) := by
    rw [openInterval_zero_top]
    refine ContinuousOn.congr ?_ (fun x hx ↦
      TauCeti.Probability.fisherSnedecorPDFReal_of_pos hν₁ hν₂_pos hx)
    refine (((continuousOn_const.mul (continuousOn_id.rpow_const fun x hx ↦
      Or.inl (ne_of_gt hx))).mul ((continuous_const.add
        ((continuous_const.mul continuous_id).div_const ν₂)).continuousOn.rpow_const
        fun x hx ↦ Or.inl (ne_of_gt (by
          have hx' : 0 < x := hx
          dsimp only [Pi.add_apply, Pi.mul_apply, id_eq]
          linarith [div_pos (mul_pos hν₁ hx') hν₂_pos])))))
  have hpos : ∀ x ∈ openInterval 0 ⊤, 0 < fisherDiffusionDensity ν₁ ν₂ x := by
    intro x hx; rw [openInterval_zero_top] at hx
    have hx' : 0 < x := hx
    rw [fisherDiffusionDensity_apply,
      TauCeti.Probability.fisherSnedecorPDFReal_of_pos hν₁ hν₂_pos hx']
    exact mul_pos (mul_pos (mul_pos (div_pos (Real.Gamma_pos_of_pos (by linarith))
      (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith))))
      (Real.rpow_pos_of_pos (div_pos hν₁ hν₂_pos) _)) (Real.rpow_pos_of_pos hx' _))
      (Real.rpow_pos_of_pos (by positivity) _)
  have hoff : ∀ x ∉ openInterval 0 ⊤, fisherDiffusionDensity ν₁ ν₂ x = 0 := by
    intro x hx; rw [openInterval_zero_top, Set.mem_Ioi, not_lt] at hx
    exact TauCeti.Probability.fisherSnedecorPDFReal_of_nonpos hx ν₁ ν₂
  have hmem : MemLp id 2 (TauCeti.Probability.fisherSnedecorMeasure ν₁ ν₂) := by
    rw [memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable]
    exact (TauCeti.Probability.integrable_sq_fisherSnedecorMeasure_iff hν₁ hν₂_pos).mpr hν₂
  exact isStationaryDensityOn_of_withDensity zero_lt_top_ereal hμ hcont hpos hoff hmem

/-- For `0 < ν₁` and `4 < ν₂`, `fisherDiffusionDensity ν₁ ν₂` is a stationary probability density on
`(0, ∞)`. -/
theorem isStationaryDensityOn_fisherDiffusionDensity {ν₁ ν₂ : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 4 < ν₂) :
    IsStationaryDensityOn 0 ⊤ (fisherDiffusionDensity ν₁ ν₂) :=
  (isStationaryDensityOn_and_measure_fisher hν₁ hν₂).1

/-- First moment of the Fisher–Snedecor stationary density (`0 < ν₁`, `4 < ν₂`):
`m₁ = ν₂ / (ν₂ - 2)`. -/
theorem firstMoment_fisherDiffusionDensity {ν₁ ν₂ : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 4 < ν₂) :
    firstMoment 0 ⊤ (fisherDiffusionDensity ν₁ ν₂) = ν₂ / (ν₂ - 2) := by
  obtain ⟨hπ, hμ⟩ := isStationaryDensityOn_and_measure_fisher hν₁ hν₂
  rw [firstMoment_eq_integral hπ, hμ,
    TauCeti.Probability.integral_id_fisherSnedecorMeasure hν₁ (by linarith)]

/-- Stationary variance of the Fisher–Snedecor stationary density (`0 < ν₁`, `4 < ν₂`):
`m₂ - m₁² = 2 * ν₂ ^ 2 * (ν₁ + ν₂ - 2) / (ν₁ * (ν₂ - 2) ^ 2 * (ν₂ - 4))`. -/
theorem stationaryVariance_fisherDiffusionDensity {ν₁ ν₂ : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 4 < ν₂) :
    stationaryVariance 0 ⊤ (fisherDiffusionDensity ν₁ ν₂) =
      2 * ν₂ ^ 2 * (ν₁ + ν₂ - 2) / (ν₁ * (ν₂ - 2) ^ 2 * (ν₂ - 4)) := by
  obtain ⟨hπ, hμ⟩ := isStationaryDensityOn_and_measure_fisher hν₁ hν₂
  rw [stationaryVariance_eq_variance hπ, hμ,
    TauCeti.Probability.variance_id_fisherSnedecorMeasure hν₁ hν₂]

/-- Drift coefficient
$\mu(x) = \frac{\nu_1}{2} + \left(\frac{\nu_1}{\nu_2} - \frac{\nu_1}{2}\right)x$
of the Fisher–Snedecor diffusion process. -/
@[expose] def fisherDiffusionDrift (ν₁ ν₂ x : ℝ) : ℝ :=
  ν₁ / 2 + (ν₁ / ν₂ - ν₁ / 2) * x

/-- Definitional function equality for `fisherDiffusionDrift`. -/
lemma fisherDiffusionDrift_def (ν₁ ν₂ : ℝ) :
    fisherDiffusionDrift ν₁ ν₂ = fun x ↦ ν₁ / 2 + (ν₁ / ν₂ - ν₁ / 2) * x := rfl

/-- Pointwise evaluation of `fisherDiffusionDrift`. -/
@[simp, grind =] lemma fisherDiffusionDrift_apply (ν₁ ν₂ x : ℝ) :
    fisherDiffusionDrift ν₁ ν₂ x = ν₁ / 2 + (ν₁ / ν₂ - ν₁ / 2) * x := rfl

/-- Volatility coefficient $\sigma(x) = \sqrt{2 x (1 + (\nu_1/\nu_2)x)}$ of the Fisher–Snedecor
diffusion process. -/
@[expose] def fisherDiffusionVolatility (ν₁ ν₂ x : ℝ) : ℝ :=
  Real.sqrt (2 * (x * (1 + (ν₁ / ν₂) * x)))

/-- Definitional function equality for `fisherDiffusionVolatility`. -/
lemma fisherDiffusionVolatility_def (ν₁ ν₂ : ℝ) :
    fisherDiffusionVolatility ν₁ ν₂ =
      fun x ↦ Real.sqrt (2 * (x * (1 + (ν₁ / ν₂) * x))) := rfl

/-- Pointwise evaluation of `fisherDiffusionVolatility`. -/
@[simp, grind =] lemma fisherDiffusionVolatility_apply (ν₁ ν₂ x : ℝ) :
    fisherDiffusionVolatility ν₁ ν₂ x = Real.sqrt (2 * (x * (1 + (ν₁ / ν₂) * x))) := rfl

private lemma half_sq_fisherVolatility {ν₁ ν₂ x : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hx : 0 ≤ x) :
    (1 / 2 : ℝ) * fisherDiffusionVolatility ν₁ ν₂ x ^ 2 = x * (1 + (ν₁ / ν₂) * x) := by
  rw [fisherDiffusionVolatility_apply, Real.sq_sqrt (by positivity)]; ring

private lemma hasDerivAt_fisherVarianceMulDensity {ν₁ ν₂ x : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂)
    (hx : 0 < x) :
    HasDerivAt (fun y ↦ (1 / 2 : ℝ) * fisherDiffusionVolatility ν₁ ν₂ y ^ 2 *
        fisherDiffusionDensity ν₁ ν₂ y)
      (fisherDiffusionDrift ν₁ ν₂ x * fisherDiffusionDensity ν₁ ν₂ x) x := by
  let C₀ : ℝ := Real.Gamma ((ν₁ + ν₂) / 2) / (Real.Gamma (ν₁ / 2) * Real.Gamma (ν₂ / 2)) *
    (ν₁ / ν₂) ^ (ν₁ / 2)
  have heq : (fun y ↦ (1 / 2 : ℝ) * fisherDiffusionVolatility ν₁ ν₂ y ^ 2 *
        fisherDiffusionDensity ν₁ ν₂ y) =ᶠ[𝓝 x]
      fun y ↦ C₀ * (y ^ (ν₁ / 2) * (1 + ν₁ * y / ν₂) ^ (1 - (ν₁ + ν₂) / 2)) := by
    refine eventuallyEq_of_mem (Ioi_mem_nhds hx) fun y hy ↦ ?_
    have hy' : 0 < y := hy
    rw [half_sq_fisherVolatility hν₁ hν₂ hy'.le, fisherDiffusionDensity_apply,
      TauCeti.Probability.fisherSnedecorPDFReal_of_pos hν₁ hν₂ hy']
    have hp1 : y * y ^ (ν₁ / 2 - 1) = y ^ (ν₁ / 2) := by
      conv_lhs => lhs; rw [← Real.rpow_one y]
      rw [← Real.rpow_add hy']; congr 1; ring
    have hp2 : (1 + (ν₁ / ν₂) * y) * (1 + ν₁ * y / ν₂) ^ (-((ν₁ + ν₂) / 2)) =
        (1 + ν₁ * y / ν₂) ^ (1 - (ν₁ + ν₂) / 2) := by
      rw [show (ν₁ / ν₂) * y = ν₁ * y / ν₂ by ring]
      conv_lhs => lhs; rw [← Real.rpow_one (1 + ν₁ * y / ν₂)]
      rw [← Real.rpow_add (by positivity), ← sub_eq_add_neg]
    dsimp only [C₀]
    calc
      y * (1 + (ν₁ / ν₂) * y) *
          (C₀ * y ^ (ν₁ / 2 - 1) * (1 + ν₁ * y / ν₂) ^ (-((ν₁ + ν₂) / 2)))
        = C₀ * ((y * y ^ (ν₁ / 2 - 1)) *
            ((1 + (ν₁ / ν₂) * y) * (1 + ν₁ * y / ν₂) ^ (-((ν₁ + ν₂) / 2)))) := by ring
      _ = C₀ * (y ^ (ν₁ / 2) * (1 + ν₁ * y / ν₂) ^ (1 - (ν₁ + ν₂) / 2)) := by rw [hp1, hp2]
  have hd_pow1 := Real.hasDerivAt_rpow_const (p := ν₁ / 2) (Or.inl hx.ne')
  have hlin : HasDerivAt (fun y : ℝ ↦ 1 + ν₁ * y / ν₂) (ν₁ / ν₂) x := by
    have hfn : (fun y : ℝ ↦ 1 + ν₁ * y / ν₂) = fun y ↦ 1 + (ν₁ / ν₂) * y := by ext y; ring
    rw [hfn]
    simpa using ((hasDerivAt_id x).const_mul (ν₁ / ν₂)).const_add (1 : ℝ)
  have hd_pow2 := (Real.hasDerivAt_rpow_const (p := 1 - (ν₁ + ν₂) / 2)
    (Or.inl (by positivity : 1 + ν₁ * x / ν₂ ≠ 0))).comp x hlin
  have hd := (hd_pow1.mul hd_pow2).const_mul C₀
  refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
  have hb1 : (1 + ν₁ * x / ν₂) ^ (1 - (ν₁ + ν₂) / 2) =
      (1 + ν₁ * x / ν₂) * (1 + ν₁ * x / ν₂) ^ (-((ν₁ + ν₂) / 2)) := by
    conv_rhs => lhs; rw [← Real.rpow_one (1 + ν₁ * x / ν₂)]
    rw [← Real.rpow_add (by positivity), sub_eq_add_neg]
  have hb2 : x ^ (ν₁ / 2) = x * x ^ (ν₁ / 2 - 1) := by
    conv_rhs => lhs; rw [← Real.rpow_one x]
    rw [← Real.rpow_add hx]; congr 1; ring
  have hexp : 1 - (ν₁ + ν₂) / 2 - 1 = -((ν₁ + ν₂) / 2) := by ring
  dsimp only [Function.comp_apply]
  rw [fisherDiffusionDrift_apply, fisherDiffusionDensity_apply,
    TauCeti.Probability.fisherSnedecorPDFReal_of_pos hν₁ hν₂ hx, hexp, hb1, hb2]
  dsimp only [C₀]; field_simp [hν₂.ne']; ring

/-- For `0 < ν₁` and `4 < ν₂`, the Fisher–Snedecor process is a reversible diffusion on
`(0, ∞)`. -/
theorem isReversibleDiffusionOn_fisherDiffusion {ν₁ ν₂ : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 4 < ν₂) :
    IsReversibleDiffusionOn 0 ⊤ (fisherDiffusionDrift ν₁ ν₂) (fisherDiffusionVolatility ν₁ ν₂)
      (fisherDiffusionDensity ν₁ ν₂) := by
  have hν₂_pos : 0 < ν₂ := by linarith
  have hπ := isStationaryDensityOn_fisherDiffusionDensity hν₁ hν₂
  have hint_var : IntegrableOn (fun x ↦ (1 / 2 : ℝ) * fisherDiffusionVolatility ν₁ ν₂ x ^ 2 *
      fisherDiffusionDensity ν₁ ν₂ x) (openInterval 0 ⊤) := by
    have heq : (fun x ↦ (1 / 2 : ℝ) * fisherDiffusionVolatility ν₁ ν₂ x ^ 2 *
        fisherDiffusionDensity ν₁ ν₂ x) =
        fun x ↦ x * fisherDiffusionDensity ν₁ ν₂ x +
          (ν₁ / ν₂) * (x ^ 2 * fisherDiffusionDensity ν₁ ν₂ x) := by
      ext x
      by_cases hx : 0 ≤ x
      · rw [half_sq_fisherVolatility hν₁ hν₂_pos hx]; ring
      · rw [fisherDiffusionDensity_apply,
          TauCeti.Probability.fisherSnedecorPDFReal_of_nonpos (le_of_not_ge hx) ν₁ ν₂]
        ring
    rw [heq]; exact (integrableOn_id_mul_density hπ).add
      (hπ.integrableOn_sq_mul_pi.const_mul (ν₁ / ν₂))
  have hint_flux' : IntegrableOn (fun x ↦ fisherDiffusionDrift ν₁ ν₂ x *
      fisherDiffusionDensity ν₁ ν₂ x) (openInterval 0 ⊤) := by
    have heq : (fun x ↦ fisherDiffusionDrift ν₁ ν₂ x * fisherDiffusionDensity ν₁ ν₂ x) =
        fun x ↦ (ν₁ / 2) * fisherDiffusionDensity ν₁ ν₂ x +
          (ν₁ / ν₂ - ν₁ / 2) * (x * fisherDiffusionDensity ν₁ ν₂ x) := by
      ext x; rw [fisherDiffusionDrift_apply]; ring
    rw [heq]; exact (hπ.integrableOn_pi.const_mul (ν₁ / 2)).add
      ((integrableOn_id_mul_density hπ).const_mul (ν₁ / ν₂ - ν₁ / 2))
  refine ⟨hπ, Continuous.continuousOn (Real.continuous_sqrt.comp (continuous_const.mul
    (continuous_id.mul (continuous_const.add (continuous_const.mul continuous_id))))),
    hint_var,
    fun x hx ↦ by
      rw [openInterval_zero_top] at hx
      exact hasDerivAt_fisherVarianceMulDensity hν₁ hν₂_pos hx,
    ?_, ?_⟩
  · rw [rightFilter_zero]
    let C₀ : ℝ := Real.Gamma ((ν₁ + ν₂) / 2) / (Real.Gamma (ν₁ / 2) * Real.Gamma (ν₂ / 2)) *
      (ν₁ / ν₂) ^ (ν₁ / 2)
    have hpow0 : Tendsto (fun x : ℝ ↦ x ^ (ν₁ / 2)) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun x : ℝ ↦ x ^ (ν₁ / 2)) 0 :=
        (Real.continuous_rpow_const (by linarith : 0 ≤ ν₁ / 2)).continuousAt
      simpa [Real.zero_rpow (by linarith : ν₁ / 2 ≠ 0)] using
        hc.tendsto.mono_left nhdsWithin_le_nhds
    have hbase0 : Tendsto (fun x : ℝ ↦ C₀ * (x ^ (ν₁ / 2) *
        (1 + ν₁ * x / ν₂) ^ (1 - (ν₁ + ν₂) / 2))) (𝓝[>] 0) (𝓝 0) := by
      have h2 : Tendsto (fun x : ℝ ↦ (1 + ν₁ * x / ν₂) ^ (1 - (ν₁ + ν₂) / 2))
          (𝓝[>] 0) (𝓝 1) := by
        have hc : ContinuousAt (fun x : ℝ ↦ (1 + ν₁ * x / ν₂) ^ (1 - (ν₁ + ν₂) / 2)) 0 :=
          ContinuousAt.rpow_const
            (continuous_const.add ((continuous_const.mul continuous_id).div_const ν₂)).continuousAt
            (Or.inl (by norm_num : (1 : ℝ) + ν₁ * 0 / ν₂ ≠ 0))
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      simpa using (hpow0.mul h2).const_mul C₀
    refine hbase0.congr' (eventually_of_mem self_mem_nhdsWithin fun x hx ↦ ?_)
    have hx' : 0 < x := hx
    dsimp only
    rw [half_sq_fisherVolatility hν₁ hν₂_pos hx'.le, fisherDiffusionDensity_apply,
      TauCeti.Probability.fisherSnedecorPDFReal_of_pos hν₁ hν₂_pos hx']
    have hp1 : x * x ^ (ν₁ / 2 - 1) = x ^ (ν₁ / 2) := by
      conv_lhs => lhs; rw [← Real.rpow_one x]
      rw [← Real.rpow_add hx']; congr 1; ring
    have hp2 : (1 + (ν₁ / ν₂) * x) * (1 + ν₁ * x / ν₂) ^ (-((ν₁ + ν₂) / 2)) =
        (1 + ν₁ * x / ν₂) ^ (1 - (ν₁ + ν₂) / 2) := by
      rw [show (ν₁ / ν₂) * x = ν₁ * x / ν₂ by ring]
      conv_lhs => lhs; rw [← Real.rpow_one (1 + ν₁ * x / ν₂)]
      rw [← Real.rpow_add (by positivity), ← sub_eq_add_neg]
    dsimp only [C₀]
    calc
      C₀ * (x ^ (ν₁ / 2) * (1 + ν₁ * x / ν₂) ^ (1 - (ν₁ + ν₂) / 2))
        = C₀ * ((x * x ^ (ν₁ / 2 - 1)) *
            ((1 + (ν₁ / ν₂) * x) * (1 + ν₁ * x / ν₂) ^ (-((ν₁ + ν₂) / 2)))) := by rw [hp1, hp2]
      _ = x * (1 + (ν₁ / ν₂) * x) *
            (C₀ * x ^ (ν₁ / 2 - 1) * (1 + ν₁ * x / ν₂) ^ (-((ν₁ + ν₂) / 2))) := by ring
  · rw [openInterval_zero_top] at hint_var hint_flux'
    exact tendsto_zero_leftFilter_top_of_hasDerivAt_integrable (a := 0)
      (fun x hx ↦ hasDerivAt_fisherVarianceMulDensity hν₁ hν₂_pos hx) hint_var hint_flux'

/-- Average variance of the Fisher–Snedecor diffusion process (`0 < ν₁`, `4 < ν₂`):
$\frac{1}{2}\widehat{\sigma}^2 = \frac{\nu_2(\nu_1 + \nu_2 - 2)}{(\nu_2 - 2)(\nu_2 - 4)}$. -/
theorem averageVariance_fisherDiffusion {ν₁ ν₂ : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 4 < ν₂) :
    averageVariance 0 ⊤ (fisherDiffusionVolatility ν₁ ν₂) (fisherDiffusionDensity ν₁ ν₂) =
      ν₂ * (ν₁ + ν₂ - 2) / ((ν₂ - 2) * (ν₂ - 4)) := by
  obtain ⟨hπ, hμ⟩ := isStationaryDensityOn_and_measure_fisher hν₁ hν₂
  have hν₂_pos : 0 < ν₂ := by linarith
  have heq : (fun x ↦ (1 / 2 : ℝ) * fisherDiffusionVolatility ν₁ ν₂ x ^ 2 *
      fisherDiffusionDensity ν₁ ν₂ x) =
      fun x ↦ x * fisherDiffusionDensity ν₁ ν₂ x +
        (ν₁ / ν₂) * (x ^ 2 * fisherDiffusionDensity ν₁ ν₂ x) := by
    ext x
    by_cases hx : 0 ≤ x
    · rw [half_sq_fisherVolatility hν₁ hν₂_pos hx]; ring
    · rw [fisherDiffusionDensity_apply,
        TauCeti.Probability.fisherSnedecorPDFReal_of_nonpos (le_of_not_ge hx) ν₁ ν₂]
      ring
  have hm₂ : secondMoment 0 ⊤ (fisherDiffusionDensity ν₁ ν₂) =
      ν₂ ^ 2 * (ν₁ + 2) / (ν₁ * (ν₂ - 2) * (ν₂ - 4)) := by
    rw [secondMoment_eq_integral hπ, hμ,
      TauCeti.Probability.integral_sq_fisherSnedecorMeasure hν₁ hν₂]
  rw [averageVariance_def, setIntegral_congr_fun (measurableSet_openInterval 0 ⊤) fun x _ ↦
      congrFun heq x,
    integral_add (integrableOn_id_mul_density hπ)
      (hπ.integrableOn_sq_mul_pi.const_mul (ν₁ / ν₂)),
    integral_const_mul, ← firstMoment_def, ← secondMoment_def,
    firstMoment_fisherDiffusionDensity hν₁ hν₂, hm₂]
  field_simp [hν₁.ne', hν₂_pos.ne', show ν₂ - 2 ≠ 0 by linarith, show ν₂ - 4 ≠ 0 by linarith]
  ring

/-- Optimality of the Fisher–Snedecor diffusion process (`0 < ν₁`, `4 < ν₂`): spectral gap
$\lambda_1^* = \frac{\nu_1(\nu_2 - 2)}{2\nu_2}$, optimal drift
$\mu^*(x) = \frac{\nu_1}{2} + \left(\frac{\nu_1}{\nu_2} - \frac{\nu_1}{2}\right)x$, and optimal
variance $V^*(x) = x(1 + (\nu_1/\nu_2)x)$. -/
theorem fisherDiffusion_optimal {ν₁ ν₂ : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 4 < ν₂) :
    let σ_hat_sq := 2 * (ν₂ * (ν₁ + ν₂ - 2) / ((ν₂ - 2) * (ν₂ - 4)))
    spectralGap 0 ⊤ (fisherDiffusionVolatility ν₁ ν₂) (fisherDiffusionDensity ν₁ ν₂) =
        ν₁ * (ν₂ - 2) / (2 * ν₂) ∧
      optimalRate 0 ⊤ (fisherDiffusionDensity ν₁ ν₂) σ_hat_sq = ν₁ * (ν₂ - 2) / (2 * ν₂) ∧
      (∀ x ∈ openInterval 0 ⊤, fisherDiffusionDrift ν₁ ν₂ x =
        optimalDrift 0 ⊤ (fisherDiffusionDensity ν₁ ν₂) σ_hat_sq x) ∧
      (∀ x ∈ openInterval 0 ⊤, (1 / 2 : ℝ) * fisherDiffusionVolatility ν₁ ν₂ x ^ 2 =
        optimalVarianceFn 0 ⊤ (fisherDiffusionDensity ν₁ ν₂) σ_hat_sq x) := by
  intro σ_hat_sq
  have hrev := isReversibleDiffusionOn_fisherDiffusion hν₁ hν₂
  have havg : averageVariance 0 ⊤ (fisherDiffusionVolatility ν₁ ν₂)
      (fisherDiffusionDensity ν₁ ν₂) = σ_hat_sq / 2 := by
    dsimp only [σ_hat_sq]; rw [averageVariance_fisherDiffusion hν₁ hν₂]; ring
  have hσ : 0 < σ_hat_sq := by
    dsimp only [σ_hat_sq]
    exact mul_pos two_pos (div_pos (mul_pos (by linarith) (by linarith))
      (mul_pos (by linarith) (by linarith)))
  obtain ⟨_, _, hpt, hgap1, hgap2⟩ := isOptimal_of_linear_drift hrev
    (a := ν₁ / ν₂ - ν₁ / 2) (b := ν₁ / 2)
    (fun x _ ↦ by rw [fisherDiffusionDrift_apply]; ring) havg hσ
  have hrate : -(ν₁ / ν₂ - ν₁ / 2) = ν₁ * (ν₂ - 2) / (2 * ν₂) := by
    field_simp [show ν₂ ≠ 0 by linarith]; ring
  refine ⟨by linarith, by linarith, fun x hx ↦ (hpt x hx).1, fun x hx ↦ (hpt x hx).2⟩

/-- Hypergeometric eigenfunction
$\phi_n(x) = {}_2F_1(-n, n - \frac{\nu_2}{2}; \frac{\nu_1}{2}; -\frac{\nu_1}{\nu_2}x)$ of the
Fisher–Snedecor diffusion process (omitting the unnormalized Table 1 scalar factor
$\nu_1 \nu_2^n 2^{n-1}$). -/
@[expose] def fisherDiffusionEigenfn (n : ℕ) (ν₁ ν₂ x : ℝ) : ℝ :=
  ₂F₁ (-(n : ℝ)) ((n : ℝ) - ν₂ / 2) (ν₁ / 2) (-(ν₁ / ν₂) * x)

/-- Definitional function equality for `fisherDiffusionEigenfn`. -/
lemma fisherDiffusionEigenfn_def (n : ℕ) (ν₁ ν₂ : ℝ) :
    fisherDiffusionEigenfn n ν₁ ν₂ =
      fun x ↦ ₂F₁ (-(n : ℝ)) ((n : ℝ) - ν₂ / 2) (ν₁ / 2) (-(ν₁ / ν₂) * x) := rfl

/-- Pointwise evaluation of `fisherDiffusionEigenfn`. -/
@[simp, grind =] lemma fisherDiffusionEigenfn_apply (n : ℕ) (ν₁ ν₂ x : ℝ) :
    fisherDiffusionEigenfn n ν₁ ν₂ x =
      ₂F₁ (-(n : ℝ)) ((n : ℝ) - ν₂ / 2) (ν₁ / 2) (-(ν₁ / ν₂) * x) := rfl

/-- Second-order Fisher–Snedecor differential equation on `ℝ` (`0 < ν₁`, `0 < ν₂`):
$x(1 + \frac{\nu_1}{\nu_2}x)\phi_n''(x) + (\frac{\nu_1}{2} + (\frac{\nu_1}{\nu_2} -
\frac{\nu_1}{2})x)\phi_n'(x) + \frac{\nu_1}{2\nu_2} n(\nu_2 - 2n)\phi_n(x) = 0$. -/
theorem fisherDiffusionEigenfn_ode (n : ℕ) {ν₁ ν₂ : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (x : ℝ) :
    x * (1 + (ν₁ / ν₂) * x) * deriv (deriv (fisherDiffusionEigenfn n ν₁ ν₂)) x +
      (ν₁ / 2 + (ν₁ / ν₂ - ν₁ / 2) * x) * deriv (fisherDiffusionEigenfn n ν₁ ν₂) x +
      (ν₁ / (2 * ν₂)) * (n : ℝ) * (ν₂ - 2 * (n : ℝ)) *
        fisherDiffusionEigenfn n ν₁ ν₂ x = 0 := by
  have hc : ∀ k < n, ν₁ / 2 + (k : ℝ) ≠ 0 := fun k _ ↦ by positivity
  have hq : -(ν₁ / ν₂) ≠ 0 := neg_ne_zero.mpr (div_pos hν₁ hν₂).ne'
  have hode := ordinaryHypergeometric_neg_nat_comp_ode n ((n : ℝ) - ν₂ / 2) hc 0 hq x
  have hfn : (fun z : ℝ ↦ ₂F₁ (-(n : ℝ)) ((n : ℝ) - ν₂ / 2) (ν₁ / 2) (0 + -(ν₁ / ν₂) * z)) =
      fisherDiffusionEigenfn n ν₁ ν₂ := by
    ext z; simp [fisherDiffusionEigenfn_apply]
  rw [hfn] at hode
  have h0 : 0 + -(ν₁ / ν₂) * x = -(ν₁ / ν₂) * x := zero_add _
  rw [h0] at hode
  have h1 : (-(ν₁ / ν₂) * x) * (1 - -(ν₁ / ν₂) * x) / (-(ν₁ / ν₂)) ^ 2 =
      -(ν₂ / ν₁) * (x * (1 + (ν₁ / ν₂) * x)) := by
    field_simp [hν₁.ne', hν₂.ne']; ring
  have h2 : (ν₁ / 2 - (-(n : ℝ) + ((n : ℝ) - ν₂ / 2) + 1) * (-(ν₁ / ν₂) * x)) / (-(ν₁ / ν₂)) =
      -(ν₂ / ν₁) * (ν₁ / 2 + (ν₁ / ν₂ - ν₁ / 2) * x) := by
    field_simp [hν₁.ne', hν₂.ne']; ring
  have h3 : (n : ℝ) * ((n : ℝ) - ν₂ / 2) =
      -(ν₂ / ν₁) * ((ν₁ / (2 * ν₂)) * (n : ℝ) * (ν₂ - 2 * (n : ℝ))) := by
    field_simp [hν₁.ne', hν₂.ne']; ring
  rw [h1, h2, h3, ← fisherDiffusionEigenfn_apply] at hode
  have hfin : -(ν₁ / ν₂) *
      (-(ν₂ / ν₁) * (x * (1 + (ν₁ / ν₂) * x)) * deriv (deriv (fisherDiffusionEigenfn n ν₁ ν₂)) x +
        -(ν₂ / ν₁) * (ν₁ / 2 + (ν₁ / ν₂ - ν₁ / 2) * x) *
          deriv (fisherDiffusionEigenfn n ν₁ ν₂) x +
        -(ν₂ / ν₁) * ((ν₁ / (2 * ν₂)) * (n : ℝ) * (ν₂ - 2 * (n : ℝ))) *
          fisherDiffusionEigenfn n ν₁ ν₂ x) =
      x * (1 + (ν₁ / ν₂) * x) * deriv (deriv (fisherDiffusionEigenfn n ν₁ ν₂)) x +
        (ν₁ / 2 + (ν₁ / ν₂ - ν₁ / 2) * x) * deriv (fisherDiffusionEigenfn n ν₁ ν₂) x +
        (ν₁ / (2 * ν₂)) * (n : ℝ) * (ν₂ - 2 * (n : ℝ)) *
          fisherDiffusionEigenfn n ν₁ ν₂ x := by
    field_simp [hν₁.ne', hν₂.ne']; ring
  rw [← hfin, hode, mul_zero]

private lemma integrableOn_poly_mul_fisherDensity (P : ℝ[X]) {m : ℕ} (hdeg : P.natDegree ≤ 2 * m)
    {ν₁ ν₂ : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 4 < ν₂) (hm : 4 * (m : ℝ) < ν₂) :
    IntegrableOn (fun x : ℝ ↦ P.eval x * fisherDiffusionDensity ν₁ ν₂ x) (Ioi 0) := by
  have hν₂_pos : 0 < ν₂ := by linarith
  have hsum : ∀ s : Finset ℕ, (∀ r ∈ s, r ≤ 2 * m) →
      IntegrableOn (fun x : ℝ ↦ ∑ r ∈ s, P.coeff r * (x ^ r * fisherDiffusionDensity ν₁ ν₂ x))
        (Ioi 0) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert a s ha ih =>
      intro hle
      have har : 2 * (a : ℝ) < ν₂ := by
        have hle_a : (a : ℝ) ≤ (2 * m : ℕ) := by exact_mod_cast hle a (Finset.mem_insert_self a s)
        push_cast at hle_a; linarith
      have hint_pow : Integrable (fun x : ℝ ↦ x ^ a)
          (TauCeti.Probability.fisherSnedecorMeasure ν₁ ν₂) :=
        (TauCeti.Probability.integrable_pow_fisherSnedecorMeasure_iff hν₁ hν₂_pos a).mpr har
      have hpdf : TauCeti.Probability.fisherSnedecorPDF ν₁ ν₂ =
          fun x ↦ ENNReal.ofReal (TauCeti.Probability.fisherSnedecorPDFReal ν₁ ν₂ x) :=
        funext (TauCeti.Probability.fisherSnedecorPDF_eq_ofReal ν₁ ν₂)
      rw [TauCeti.Probability.fisherSnedecorMeasure_eq_withDensity, hpdf,
        TauCeti.Probability.integrable_withDensity_ofReal_iff
          (TauCeti.Probability.measurable_fisherSnedecorPDFReal ν₁ ν₂).aemeasurable
          (ae_of_all _ (TauCeti.Probability.fisherSnedecorPDFReal_nonneg ν₁ ν₂))] at hint_pow
      have ha_int : IntegrableOn (fun x : ℝ ↦ P.coeff a * (x ^ a * fisherDiffusionDensity ν₁ ν₂ x))
          (Ioi 0) :=
        ((hint_pow.congr (ae_of_all _ fun x ↦ mul_comm _ _)).integrableOn).const_mul (P.coeff a)
      have hs_int := ih fun r hr ↦ hle r (Finset.mem_insert_of_mem hr)
      simpa [Finset.sum_insert ha, Pi.add_def] using ha_int.add hs_int
  refine (hsum (range (2 * m + 1)) fun r hr ↦ Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)).congr_fun
    (fun x _ ↦ ?_) measurableSet_Ioi
  rw [P.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg) x, sum_mul]
  exact sum_congr rfl fun _ _ ↦ by ring

private lemma tendsto_poly_mul_fisherDensity_atTop (P : ℝ[X]) {n : ℕ}
    (hdeg : P.natDegree ≤ 2 * n + 1) {ν₁ ν₂ : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂)
    (hn : 4 * (n : ℝ) < ν₂) :
    Tendsto (fun x : ℝ ↦ P.eval x * fisherDiffusionDensity ν₁ ν₂ x) atTop (𝓝 0) := by
  let C₀ : ℝ := Real.Gamma ((ν₁ + ν₂) / 2) / (Real.Gamma (ν₁ / 2) * Real.Gamma (ν₂ / 2)) *
    (ν₁ / ν₂) ^ (ν₁ / 2) * (ν₁ / ν₂) ^ (-((ν₁ + ν₂) / 2))
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  let B : ℝ → ℝ := fun x ↦
    ∑ r ∈ range (2 * n + 2), (|P.coeff r| * C₀) * x ^ ((r : ℝ) - 1 - ν₂ / 2)
  have hB_lim : Tendsto B atTop (𝓝 0) := by
    have hsum : ∀ s : Finset ℕ, (∀ r ∈ s, r ≤ 2 * n + 1) →
        Tendsto (fun x : ℝ ↦ ∑ r ∈ s, (|P.coeff r| * C₀) * x ^ ((r : ℝ) - 1 - ν₂ / 2))
          atTop (𝓝 0) := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | @insert a s ha ih =>
        intro hle
        have har : (a : ℝ) - 1 - ν₂ / 2 < 0 := by
          have hle_a : (a : ℝ) ≤ (2 * n + 1 : ℕ) := by
            exact_mod_cast hle a (Finset.mem_insert_self a s)
          push_cast at hle_a; linarith
        have ha_lim : Tendsto (fun x : ℝ ↦ (|P.coeff a| * C₀) * x ^ ((a : ℝ) - 1 - ν₂ / 2))
            atTop (𝓝 0) := by
          simpa [neg_neg] using
            (tendsto_rpow_neg_atTop (by linarith : 0 < -((a : ℝ) - 1 - ν₂ / 2))).const_mul _
        have hs_lim := ih fun r hr ↦ hle r (Finset.mem_insert_of_mem hr)
        simpa [Finset.sum_insert ha] using ha_lim.add hs_lim
    exact hsum (range (2 * n + 2)) fun r hr ↦ Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  refine squeeze_zero_norm' ?_ hB_lim
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with x hx
  have hx' : 0 < x := hx
  have hπ_nn : 0 ≤ fisherDiffusionDensity ν₁ ν₂ x :=
    TauCeti.Probability.fisherSnedecorPDFReal_nonneg ν₁ ν₂ x
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hπ_nn]
  have hbase_le : (1 + ν₁ * x / ν₂) ^ (-((ν₁ + ν₂) / 2)) ≤
      (ν₁ / ν₂) ^ (-((ν₁ + ν₂) / 2)) * x ^ (-((ν₁ + ν₂) / 2)) := by
    have hpos1 : 0 < (ν₁ / ν₂) * x := by positivity
    have hle1 : (ν₁ / ν₂) * x ≤ 1 + ν₁ * x / ν₂ := by
      rw [show (ν₁ / ν₂) * x = ν₁ * x / ν₂ by ring]; linarith
    calc
      (1 + ν₁ * x / ν₂) ^ (-((ν₁ + ν₂) / 2))
        ≤ ((ν₁ / ν₂) * x) ^ (-((ν₁ + ν₂) / 2)) :=
            Real.rpow_le_rpow_of_nonpos hpos1 hle1 (by linarith)
      _ = (ν₁ / ν₂) ^ (-((ν₁ + ν₂) / 2)) * x ^ (-((ν₁ + ν₂) / 2)) :=
            Real.mul_rpow (by positivity) hx'.le
  have hπ_le : fisherDiffusionDensity ν₁ ν₂ x ≤ C₀ * x ^ (-1 - ν₂ / 2) := by
    rw [fisherDiffusionDensity_apply,
      TauCeti.Probability.fisherSnedecorPDFReal_of_pos hν₁ hν₂ hx']
    have hpref_nn : 0 ≤ Real.Gamma ((ν₁ + ν₂) / 2) /
        (Real.Gamma (ν₁ / 2) * Real.Gamma (ν₂ / 2)) * (ν₁ / ν₂) ^ (ν₁ / 2) *
        x ^ (ν₁ / 2 - 1) := by
      positivity
    calc
      Real.Gamma ((ν₁ + ν₂) / 2) / (Real.Gamma (ν₁ / 2) * Real.Gamma (ν₂ / 2)) *
          (ν₁ / ν₂) ^ (ν₁ / 2) * x ^ (ν₁ / 2 - 1) * (1 + ν₁ * x / ν₂) ^ (-((ν₁ + ν₂) / 2))
        ≤ Real.Gamma ((ν₁ + ν₂) / 2) / (Real.Gamma (ν₁ / 2) * Real.Gamma (ν₂ / 2)) *
            (ν₁ / ν₂) ^ (ν₁ / 2) * x ^ (ν₁ / 2 - 1) *
            ((ν₁ / ν₂) ^ (-((ν₁ + ν₂) / 2)) * x ^ (-((ν₁ + ν₂) / 2))) :=
              mul_le_mul_of_nonneg_left hbase_le hpref_nn
      _ = C₀ * (x ^ (ν₁ / 2 - 1) * x ^ (-((ν₁ + ν₂) / 2))) := by dsimp only [C₀]; ring
      _ = C₀ * x ^ (-1 - ν₂ / 2) := by
            rw [← Real.rpow_add hx']; congr 2; ring
  calc
    |P.eval x| * fisherDiffusionDensity ν₁ ν₂ x
      ≤ (∑ r ∈ range (2 * n + 2), |P.coeff r| * x ^ r) * (C₀ * x ^ (-1 - ν₂ / 2)) :=
          mul_le_mul (abs_poly_eval_le_sum_pow P hdeg hx'.le) hπ_le hπ_nn
            (sum_nonneg fun _ _ ↦ by positivity)
    _ = B x := by
          dsimp only [B]; rw [sum_mul]
          refine sum_congr rfl fun r _ ↦ ?_
          rw [← Real.rpow_natCast x r]
          have hp : x ^ (r : ℝ) * x ^ (-1 - ν₂ / 2) = x ^ ((r : ℝ) - 1 - ν₂ / 2) := by
            rw [← Real.rpow_add hx']; congr 1; ring
          calc
            |P.coeff r| * x ^ (r : ℝ) * (C₀ * x ^ (-1 - ν₂ / 2))
              = (|P.coeff r| * C₀) * (x ^ (r : ℝ) * x ^ (-1 - ν₂ / 2)) := by ring
            _ = (|P.coeff r| * C₀) * x ^ ((r : ℝ) - 1 - ν₂ / 2) := by rw [hp]

private lemma exists_poly_fisherEigenfn (n : ℕ) (ν₁ ν₂ : ℝ) :
    ∃ Q : ℝ[X], Q.natDegree ≤ n ∧ ∀ x : ℝ, fisherDiffusionEigenfn n ν₁ ν₂ x = Q.eval x := by
  let P₀ : ℝ[X] := ∑ r ∈ range (n + 1),
    monomial r (ordinaryHypergeometricCoefficient (-(n : ℝ)) ((n : ℝ) - ν₂ / 2) (ν₁ / 2) r)
  have hP₀_deg : P₀.natDegree ≤ n :=
    natDegree_sum_le_of_forall_le _ _ fun r hr ↦
      (natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
  have hP₀_eval : ∀ x : ℝ, fisherDiffusionEigenfn n ν₁ ν₂ x = P₀.eval (0 + -(ν₁ / ν₂) * x) := by
    intro x
    rw [fisherDiffusionEigenfn_apply, ordinaryHypergeometric_neg_nat_eq_sum, zero_add]
    simp only [P₀, eval_finsetSum, eval_monomial, ordinaryHypergeometricCoefficient]
  obtain ⟨Q, hQdeg, hQeval⟩ := exists_poly_comp_aff P₀ 0 (-(ν₁ / ν₂))
  exact ⟨Q, hQdeg.trans hP₀_deg, fun x ↦ (hP₀_eval x).trans (hQeval x)⟩

/-- For `0 < ν₁`, `4 < ν₂`, and `4 * (n : ℝ) < ν₂`, `fisherDiffusionEigenfn n ν₁ ν₂` is a
Sturm–Liouville eigenpair on `(0, ∞)` with eigenvalue `(ν₁ / (2 * ν₂)) * n * (ν₂ - 2 * n)`. -/
theorem isSturmLiouvilleEigenpair_fisherDiffusionEigenfn (n : ℕ) {ν₁ ν₂ : ℝ} (hν₁ : 0 < ν₁)
    (hν₂ : 4 < ν₂) (hn : 4 * (n : ℝ) < ν₂) :
    IsSturmLiouvilleEigenpair 0 ⊤ (fisherDiffusionVolatility ν₁ ν₂)
      (fisherDiffusionDensity ν₁ ν₂) ((ν₁ / (2 * ν₂)) * (n : ℝ) * (ν₂ - 2 * (n : ℝ)))
      (fisherDiffusionEigenfn n ν₁ ν₂) := by
  have hν₂_pos : 0 < ν₂ := by linarith
  obtain ⟨Q, hQdeg, hφ_poly⟩ := exists_poly_fisherEigenfn n ν₁ ν₂
  have hdφ_poly : ∀ x : ℝ, deriv (fisherDiffusionEigenfn n ν₁ ν₂) x = Q.derivative.eval x :=
    fun x ↦ by rw [funext hφ_poly]; exact (Q.hasDerivAt x).deriv
  have hd1_diff : Differentiable ℝ (deriv (fisherDiffusionEigenfn n ν₁ ν₂)) := by
    rw [funext hdφ_poly]; exact Q.derivative.differentiable
  have hquad_deg : (X * (1 + C (ν₁ / ν₂) * X) : ℝ[X]).natDegree ≤ 2 := by compute_degree!
  have hode : ∀ x ∈ openInterval 0 ⊤, HasDerivAt
      (fun y ↦ (1 / 2 : ℝ) * fisherDiffusionVolatility ν₁ ν₂ y ^ 2 *
        fisherDiffusionDensity ν₁ ν₂ y * deriv (fisherDiffusionEigenfn n ν₁ ν₂) y)
      (-((ν₁ / (2 * ν₂)) * (n : ℝ) * (ν₂ - 2 * (n : ℝ))) * fisherDiffusionDensity ν₁ ν₂ x *
        fisherDiffusionEigenfn n ν₁ ν₂ x) x := by
    intro x hx; rw [openInterval_zero_top] at hx
    have hprod := (hasDerivAt_fisherVarianceMulDensity hν₁ hν₂_pos hx).mul (hd1_diff x).hasDerivAt
    have heq : fisherDiffusionDrift ν₁ ν₂ x * fisherDiffusionDensity ν₁ ν₂ x *
          deriv (fisherDiffusionEigenfn n ν₁ ν₂) x +
        (1 / 2 : ℝ) * fisherDiffusionVolatility ν₁ ν₂ x ^ 2 * fisherDiffusionDensity ν₁ ν₂ x *
          deriv (deriv (fisherDiffusionEigenfn n ν₁ ν₂)) x =
        -((ν₁ / (2 * ν₂)) * (n : ℝ) * (ν₂ - 2 * (n : ℝ))) * fisherDiffusionDensity ν₁ ν₂ x *
          fisherDiffusionEigenfn n ν₁ ν₂ x := by
      rw [half_sq_fisherVolatility hν₁ hν₂_pos hx.le, fisherDiffusionDrift_apply]
      have hode0 := fisherDiffusionEigenfn_ode n hν₁ hν₂_pos x
      linear_combination fisherDiffusionDensity ν₁ ν₂ x * hode0
    rwa [heq] at hprod
  have hint_sq : IntegrableOn (fun x ↦ fisherDiffusionDensity ν₁ ν₂ x *
      fisherDiffusionEigenfn n ν₁ ν₂ x ^ 2) (openInterval 0 ⊤) := by
    rw [openInterval_zero_top]
    have hQ2deg : (Q ^ 2 : ℝ[X]).natDegree ≤ 2 * n := natDegree_pow_le.trans (by omega)
    refine (integrableOn_poly_mul_fisherDensity (Q ^ 2) hQ2deg hν₁ hν₂ hn).congr_fun
      (fun x _ ↦ ?_) measurableSet_Ioi
    dsimp only; rw [hφ_poly x, eval_pow]; ring
  have hint_en : IntegrableOn (fun x ↦ (1 / 2 : ℝ) * fisherDiffusionVolatility ν₁ ν₂ x ^ 2 *
      fisherDiffusionDensity ν₁ ν₂ x * deriv (fisherDiffusionEigenfn n ν₁ ν₂) x ^ 2)
      (openInterval 0 ⊤) := by
    rw [openInterval_zero_top]
    let R : ℝ[X] := (X * (1 + C (ν₁ / ν₂) * X)) * Q.derivative ^ 2
    have hRdeg : R.natDegree ≤ 2 * n := by
      cases n with
      | zero =>
        obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp (by omega : Q.natDegree = 0)
        have hQ0 : Q.derivative = 0 := by rw [← hc, derivative_C]
        simp [R, hQ0]
      | succ m =>
        have h1 : Q.derivative.natDegree ≤ m :=
          (Polynomial.natDegree_derivative_le (p := Q)).trans (by omega)
        have h2 : (Q.derivative ^ 2 : ℝ[X]).natDegree ≤ 2 * m := natDegree_pow_le.trans (by omega)
        exact natDegree_mul_le.trans (by omega)
    refine (integrableOn_poly_mul_fisherDensity R hRdeg hν₁ hν₂ hn).congr_fun
      (fun x hx ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [half_sq_fisherVolatility hν₁ hν₂_pos hx.le, hdφ_poly x]
    simp only [R, eval_mul, eval_add, eval_one, eval_pow, eval_C, eval_X]; ring
  have hrev := isReversibleDiffusionOn_fisherDiffusion hν₁ hν₂
  have hJ_right : Tendsto (fun x ↦ (1 / 2 : ℝ) * fisherDiffusionVolatility ν₁ ν₂ x ^ 2 *
      fisherDiffusionDensity ν₁ ν₂ x * deriv (fisherDiffusionEigenfn n ν₁ ν₂) x)
      (rightFilter 0) (nhds 0) := by
    have hlim : Tendsto (fun x ↦ ((1 / 2 : ℝ) * fisherDiffusionVolatility ν₁ ν₂ x ^ 2 *
        fisherDiffusionDensity ν₁ ν₂ x) * Q.derivative.eval x) (rightFilter 0) (nhds 0) := by
      simpa using hrev.tendsto_right_zero.mul
        (Q.derivative.differentiable.continuous.continuousAt.tendsto.mono_left
          (by rw [rightFilter_zero]; exact nhdsWithin_le_nhds))
    refine hlim.congr' ?_
    rw [rightFilter_zero]
    exact eventually_of_mem self_mem_nhdsWithin fun x _ ↦ by dsimp only; rw [hdφ_poly x]
  have hJ_left : Tendsto (fun x ↦ (1 / 2 : ℝ) * fisherDiffusionVolatility ν₁ ν₂ x ^ 2 *
      fisherDiffusionDensity ν₁ ν₂ x * deriv (fisherDiffusionEigenfn n ν₁ ν₂) x)
      (leftFilter ⊤) (nhds 0) := by
    rw [leftFilter_top]
    let R : ℝ[X] := (X * (1 + C (ν₁ / ν₂) * X)) * Q.derivative
    have hRdeg : R.natDegree ≤ 2 * n + 1 := by
      cases n with
      | zero =>
        obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp (by omega : Q.natDegree = 0)
        have hQ0 : Q.derivative = 0 := by rw [← hc, derivative_C]
        simp [R, hQ0]
      | succ m =>
        have h2 : Q.derivative.natDegree ≤ m :=
          (Polynomial.natDegree_derivative_le (p := Q)).trans (by omega)
        exact natDegree_mul_le.trans (by omega)
    refine (tendsto_poly_mul_fisherDensity_atTop R hRdeg hν₁ hν₂_pos hn).congr'
      (eventually_of_mem (Ioi_mem_atTop 0) fun x hx ↦ ?_)
    have hx' : 0 < x := hx
    dsimp only
    rw [half_sq_fisherVolatility hν₁ hν₂_pos hx'.le, hdφ_poly x]
    simp only [R, eval_mul, eval_add, eval_one, eval_C, eval_X]; ring
  have hφJ_right : Tendsto (fun x ↦ fisherDiffusionEigenfn n ν₁ ν₂ x *
      ((1 / 2 : ℝ) * fisherDiffusionVolatility ν₁ ν₂ x ^ 2 *
        fisherDiffusionDensity ν₁ ν₂ x * deriv (fisherDiffusionEigenfn n ν₁ ν₂) x))
      (rightFilter 0) (nhds 0) := by
    have hφ0 : Tendsto (fisherDiffusionEigenfn n ν₁ ν₂) (rightFilter 0) (nhds (Q.eval 0)) := by
      rw [rightFilter_zero]
      exact (Q.differentiable.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
        (eventually_of_mem self_mem_nhdsWithin fun x _ ↦ (hφ_poly x).symm)
    simpa using hφ0.mul hJ_right
  have hφJ_left : Tendsto (fun x ↦ fisherDiffusionEigenfn n ν₁ ν₂ x *
      ((1 / 2 : ℝ) * fisherDiffusionVolatility ν₁ ν₂ x ^ 2 *
        fisherDiffusionDensity ν₁ ν₂ x * deriv (fisherDiffusionEigenfn n ν₁ ν₂) x))
      (leftFilter ⊤) (nhds 0) := by
    rw [leftFilter_top]
    let R : ℝ[X] := Q * ((X * (1 + C (ν₁ / ν₂) * X)) * Q.derivative)
    have hRdeg : R.natDegree ≤ 2 * n + 1 := by
      cases n with
      | zero =>
        obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp (by omega : Q.natDegree = 0)
        have hQ0 : Q.derivative = 0 := by rw [← hc, derivative_C]
        simp [R, hQ0]
      | succ m =>
        have h2 : Q.derivative.natDegree ≤ m :=
          (Polynomial.natDegree_derivative_le (p := Q)).trans (by omega)
        have h3 : ((X * (1 + C (ν₁ / ν₂) * X)) * Q.derivative : ℝ[X]).natDegree ≤ 2 + m :=
          natDegree_mul_le.trans (by omega)
        exact natDegree_mul_le.trans (by omega)
    refine (tendsto_poly_mul_fisherDensity_atTop R hRdeg hν₁ hν₂_pos hn).congr'
      (eventually_of_mem (Ioi_mem_atTop 0) fun x hx ↦ ?_)
    have hx' : 0 < x := hx
    dsimp only
    rw [hφ_poly x, half_sq_fisherVolatility hν₁ hν₂_pos hx'.le, hdφ_poly x]
    simp only [R, eval_mul, eval_add, eval_one, eval_C, eval_X]; ring
  refine ⟨fun x _ ↦ by rw [funext hφ_poly]; exact Q.differentiable x,
    hode, hJ_right, hJ_left, hφJ_right, hφJ_left, hint_sq, hint_en, ?_⟩
  by_contra hall; push Not at hall
  have hlim1 : Tendsto (fisherDiffusionEigenfn n ν₁ ν₂) (𝓝[>] 0) (𝓝 1) := by
    have h1 : fisherDiffusionEigenfn n ν₁ ν₂ 0 = 1 := by
      rw [fisherDiffusionEigenfn_apply, mul_zero, ordinaryHypergeometric_neg_nat_eq_sum,
        sum_eq_single 0]
      · simp
      · intro r _ hr; simp [zero_pow hr]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ n)) h
    rw [← h1, hφ_poly 0]
    exact (Q.differentiable.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (eventually_of_mem self_mem_nhdsWithin fun x _ ↦ (hφ_poly x).symm)
  have hlim0 : Tendsto (fisherDiffusionEigenfn n ν₁ ν₂) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_of_mem self_mem_nhdsWithin fun x hx ↦ by
      rw [← openInterval_zero_top] at hx; exact (hall x hx).symm)
  exact zero_ne_one (tendsto_nhds_unique hlim0 hlim1)

/-- For `0 < ν₁`, `4 < ν₂`, and `4 * (n : ℝ) < ν₂`, `fisherDiffusionEigenfn n ν₁ ν₂` is a
generator eigenpair on `(0, ∞)` with eigenvalue `(ν₁ / (2 * ν₂)) * n * (ν₂ - 2 * n)`. -/
theorem isGeneratorEigenpair_fisherDiffusionEigenfn (n : ℕ) {ν₁ ν₂ : ℝ} (hν₁ : 0 < ν₁)
    (hν₂ : 4 < ν₂) (hn : 4 * (n : ℝ) < ν₂) :
    IsGeneratorEigenpair 0 ⊤ (fisherDiffusionDrift ν₁ ν₂) (fisherDiffusionVolatility ν₁ ν₂)
      (fisherDiffusionDensity ν₁ ν₂) ((ν₁ / (2 * ν₂)) * (n : ℝ) * (ν₂ - 2 * (n : ℝ)))
      (fisherDiffusionEigenfn n ν₁ ν₂) := by
  refine isGeneratorEigenpair_of_isSturmLiouvilleEigenpair
    (isReversibleDiffusionOn_fisherDiffusion hν₁ hν₂)
    (isSturmLiouvilleEigenpair_fisherDiffusionEigenfn n hν₁ hν₂ hn) fun x _ ↦ ?_
  obtain ⟨Q, _, hφ_poly⟩ := exists_poly_fisherEigenfn n ν₁ ν₂
  have hdφ : deriv (fisherDiffusionEigenfn n ν₁ ν₂) = fun y : ℝ ↦ Q.derivative.eval y := by
    ext y; rw [funext hφ_poly]; exact (Q.hasDerivAt y).deriv
  rw [hdφ]; exact Q.derivative.differentiable x

/-- Counterexample (Table 1, Row 7, Fisher–Snedecor Diffusion): for `ν₁ = 2, ν₂ = 6`, the printed
`λ₁ = ν₁ * (2 / ν₂ + 1 / 2) = 5 / 3` disagrees with `optimalRate = 2 / 3`, the printed
`\widehat{\sigma}^2 / 2 = 2` disagrees with `averageVariance = 9 / 2`, the printed drift
`ν₁ / 2 - 1 - (2 * ν₁ / ν₂ + ν₁ / 2) * x = -(5 / 3) * x` fails detailed balance, the printed
eigenvalue `λ₁ = 5 / 3` fails the ODE for `fisherDiffusionEigenfn 1 2 6` at `x = 1`, and for
`n = 0, ν₁ = 4, ν₂ = 6`, the printed eigenfunction prefactor `ν₁ * ν₂^0 * 2^(-1) = 2` gives
squared $L^2(\pi)$-norm `4 ≠ 1`. -/
theorem fisherDiffusion_table1_printed_counterexample :
    let printedRate : ℝ := 2 * (2 / 6 + 1 / 2)
    let printedAvgVar : ℝ := 6 * (6 - 4) / (2 + 6 - 2)
    let printedDrift : ℝ → ℝ := fun x ↦ 2 / 2 - 1 - (2 * 2 / 6 + 2 / 2) * x
    let printedEigval : ℝ := (2 / (2 * 6)) * 1 * (6 + 6 - 2 * 1)
    let printedEig0 : ℝ → ℝ := fun x ↦
      (4 : ℝ) * (6 : ℝ) ^ (0 : ℕ) * (2 : ℝ) ^ (-(1 : ℤ)) * fisherDiffusionEigenfn 0 4 6 x
    printedRate ≠ optimalRate 0 ⊤ (fisherDiffusionDensity 2 6)
        (2 * averageVariance 0 ⊤ (fisherDiffusionVolatility 2 6) (fisherDiffusionDensity 2 6)) ∧
      printedAvgVar ≠ averageVariance 0 ⊤ (fisherDiffusionVolatility 2 6)
        (fisherDiffusionDensity 2 6) ∧
      deriv (fun y ↦ (1 / 2 : ℝ) * fisherDiffusionVolatility 2 6 y ^ 2 *
        fisherDiffusionDensity 2 6 y) 1 ≠ printedDrift 1 * fisherDiffusionDensity 2 6 1 ∧
      1 * (1 + (2 / 6) * 1) * deriv (deriv (fisherDiffusionEigenfn 1 2 6)) 1 +
        printedDrift 1 * deriv (fisherDiffusionEigenfn 1 2 6) 1 +
        printedEigval * fisherDiffusionEigenfn 1 2 6 1 ≠ 0 ∧
      ∫ x in openInterval 0 ⊤, printedEig0 x ^ 2 * fisherDiffusionDensity 4 6 x = 4 := by
  have hν₁ : (0 : ℝ) < 2 := by norm_num
  have hν₂ : (4 : ℝ) < 6 := by norm_num
  have havg := averageVariance_fisherDiffusion hν₁ hν₂
  have hopt := (fisherDiffusion_optimal hν₁ hν₂).2.1
  have hdb :=
    (hasDerivAt_fisherVarianceMulDensity hν₁ (by norm_num : (0 : ℝ) < 6) zero_lt_one).deriv
  have hπ1 : 0 < fisherDiffusionDensity 2 6 1 :=
    (isStationaryDensityOn_fisherDiffusionDensity hν₁ hν₂).pos_on 1
      (by rw [openInterval_zero_top]; norm_num)
  have hφ_eq : fisherDiffusionEigenfn 1 2 6 = fun y : ℝ ↦ 1 - (2 / 3 : ℝ) * y := by
    ext y
    rw [fisherDiffusionEigenfn_apply, ordinaryHypergeometric_neg_nat_eq_sum, sum_range_succ,
      sum_range_one]
    simp only [Nat.cast_one, Nat.factorial_zero, inv_one, ascPochhammer_zero, eval_one, mul_one,
      pow_zero, Nat.factorial_one, ascPochhammer_one, eval_X, pow_one]
    norm_num; ring
  have hdφ : deriv (fisherDiffusionEigenfn 1 2 6) = fun _ : ℝ ↦ -(2 / 3 : ℝ) := by
    ext y; rw [hφ_eq]
    have hd : HasDerivAt (fun z : ℝ ↦ 1 - (2 / 3 : ℝ) * z) (-(2 / 3)) y := by
      simpa using ((hasDerivAt_id y).const_mul (2 / 3 : ℝ)).const_sub 1
    exact hd.deriv
  have hddφ : deriv (deriv (fisherDiffusionEigenfn 1 2 6)) 1 = 0 := by rw [hdφ]; simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [havg, hopt]; norm_num
  · rw [havg]; norm_num
  · rw [hdb, fisherDiffusionDrift_apply]; intro h; nlinarith
  · rw [hddφ, hdφ, hφ_eq]; norm_num
  · have hφ0 : ∀ x : ℝ, fisherDiffusionEigenfn 0 4 6 x = 1 := fun x ↦ by
      rw [fisherDiffusionEigenfn_apply, ordinaryHypergeometric_neg_nat_eq_sum, sum_range_one]
      simp
    have hπ46 := isStationaryDensityOn_fisherDiffusionDensity
      (by norm_num : (0 : ℝ) < 4) hν₂
    have heq : (fun x : ℝ ↦
        ((4 : ℝ) * (6 : ℝ) ^ (0 : ℕ) * (2 : ℝ) ^ (-(1 : ℤ)) *
          fisherDiffusionEigenfn 0 4 6 x) ^ 2 * fisherDiffusionDensity 4 6 x) =
        fun x : ℝ ↦ 4 * fisherDiffusionDensity 4 6 x := by
      ext x; rw [hφ0 x]; norm_num
    rw [heq, integral_const_mul, hπ46.integral_eq_one, mul_one]

end Row7Fisher

end Papers.arxiv_2412_20934
