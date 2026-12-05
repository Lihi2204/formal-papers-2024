module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Jiang, Xiao Li, Andre Milzarek, Junwen
   Qiu, "A Generalized Version of Chung's Lemma and its Applications", arXiv:2406.05637,
   https://arxiv.org/abs/2406.05637. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_05637.ExpCosine
public import Papers.arxiv_2406_05637.PolyStep

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# SGD and Random Reshuffling Rates under Polynomial Step Sizes, and Noise Adaptivity

This module formalizes the polynomial step-size convergence theorems for Stochastic Gradient Descent
(`SGD`) and Random Reshuffling (`RR`) across all parameter regimes (`p < ϱ`, `p = ϱ`,
`ϱ < p < 1`, and harmonic `p = 1`), the tuned optimal-exponent rates, the explicit rate-exponent
identities `polySGDRateW` and `polyRRRateW`, and the cumulative step-size lower bounds underlying
the noise-adaptivity comparison across constant, polynomial, cosine, and exponential schedules
(including `p = 1` via `noise_adaptivity_poly_harmonic_sum_bounds`), under domain-restricted
assumptions `SGDAssumptionsOn D`, `RRAssumptionsOn D`, and `SatisfiesThetaPLOn D`, in Lean 4 under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_05637.polySGDRateW`, `Papers.arxiv_2406_05637.polyRRRateW`,
  `Papers.arxiv_2406_05637.polySGDRateW_eq_min`, `Papers.arxiv_2406_05637.polyRRRateW_eq_min`:
  polynomial convergence-rate exponents `w_s(p, θ)` and `w_r(p, θ)` and their piecewise-minimum
  identities.
* `Papers.arxiv_2406_05637.sgd_poly_subcritical_rate`,
  `Papers.arxiv_2406_05637.sgd_poly_critical_rate`,
  `Papers.arxiv_2406_05637.sgd_poly_supercritical_rate`,
  `Papers.arxiv_2406_05637.sgd_poly_harmonic_rate`,
  `Papers.arxiv_2406_05637.sgd_poly_tuned_rate`:
  non-asymptotic and tuned convergence rates for SGD with polynomial step sizes (noting that the
  `θ = 1/2, p = 1` endpoint satisfies `p = sgdVarro (1/2)` and is covered by
  `sgd_poly_critical_rate` and `sgd_poly_tuned_rate`).
* `Papers.arxiv_2406_05637.rr_poly_subcritical_rate`,
  `Papers.arxiv_2406_05637.rr_poly_critical_rate`,
  `Papers.arxiv_2406_05637.rr_poly_supercritical_rate`,
  `Papers.arxiv_2406_05637.rr_poly_harmonic_rate`,
  `Papers.arxiv_2406_05637.rr_poly_tuned_rate`:
  non-asymptotic and tuned convergence rates for Random Reshuffling with polynomial step sizes
  (noting that the `θ = 1/2, p = 1` endpoint satisfies `p = rrVarro (1/2)` and is covered by
  `rr_poly_critical_rate` and `rr_poly_tuned_rate`).
* `Papers.arxiv_2406_05637.noise_adaptivity_step_sum_bounds`,
  `Papers.arxiv_2406_05637.noise_adaptivity_poly_harmonic_sum_bounds`:
  cumulative step-size estimates across constant, polynomial (`0 < p < 1` and harmonic `p = 1`),
  cosine, and exponential schedules.

## Source correspondence

From `main.tex`:

* Section 3.5.2, `\label{thm:sgd_poly}`:
  `polySGDRateW`, `polySGDRateW_eq_min`, `sgd_poly_subcritical_rate`, `sgd_poly_critical_rate`,
  `sgd_poly_supercritical_rate`, `sgd_poly_harmonic_rate`, `sgd_poly_tuned_rate`.
* Section 3.5.2, `\label{thm:rr_poly}`:
  `polyRRRateW`, `polyRRRateW_eq_min`, `rr_poly_subcritical_rate`, `rr_poly_critical_rate`,
  `rr_poly_supercritical_rate`, `rr_poly_harmonic_rate`, `rr_poly_tuned_rate`.
* Section 3.6.2 and Appendix E, `\label{sec:noise-adaptivity}` and `\label{proof:noise-free}`:
  `noise_adaptivity_step_sum_bounds`, `noise_adaptivity_poly_harmonic_sum_bounds` (along with
  `gd_rate_theta_half` and `gd_rate_theta_gt_half` in `PLRelaxation.lean`).

## Formalization Notes

* `\label{lem:poly}` part (d) (`main.tex` lines 1774–1776), inherited in the `p = 1`
  harmonic polynomial rate statements: the
  threshold `γ₀` depends on all problem constants `(α, θ, L, A, μ, σ)` (and `N` for RR), not
  solely on `(α, θ, μ)`.
* Because global `HasLipschitzGrad` (`0 < L`) and global `SatisfiesThetaPL` (`1/2 < θ`) force
  `f = fStar f` (`eq_fStar_of_hasLipschitzGrad_of_thetaPL_gt_half`), all SGD and RR rate statements
  here use convex invariant domains `D : Set E` via `SGDAssumptionsOn D`, `RRAssumptionsOn D`,
  and `SatisfiesThetaPLOn D`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2406_05637

/-! ### Polynomial Convergence-Rate Exponents `w_s` and `w_r` -/

/-- Critical exponent rate `w` for SGD (`τ = 2`) in the polynomial regime `p ∈ (0, 1]`:
`p / (2 * θ)` for `p ≤ sgdVarro θ` and `(1 - p) / (2 * θ - 1)` for `sgdVarro θ < p`. -/
def polySGDRateW (θ p : ℝ) : ℝ :=
  if p ≤ sgdVarro θ then p / (2 * θ) else (1 - p) / (2 * θ - 1)

/-- Definitional formula for `polySGDRateW`. -/
@[simp, grind =]
theorem polySGDRateW_def (θ p : ℝ) :
    polySGDRateW θ p = if p ≤ sgdVarro θ then p / (2 * θ) else (1 - p) / (2 * θ - 1) := by
  rfl

/-- Critical exponent rate `w` for Random Reshuffling (`τ = 3`) in the polynomial regime
`p ∈ (0, 1]`: `p / θ` for `p ≤ rrVarro θ` and `(1 - p) / (2 * θ - 1)` for `rrVarro θ < p`. -/
def polyRRRateW (θ p : ℝ) : ℝ :=
  if p ≤ rrVarro θ then p / θ else (1 - p) / (2 * θ - 1)

/-- Definitional formula for `polyRRRateW`. -/
@[simp, grind =]
theorem polyRRRateW_def (θ p : ℝ) :
    polyRRRateW θ p = if p ≤ rrVarro θ then p / θ else (1 - p) / (2 * θ - 1) := by
  rfl

/-- Bridge identity `polySGDRateW θ p = min (p / (2 * θ)) ((1 - p) / (2 * θ - 1))`
for `1 / 2 < θ`. -/
theorem polySGDRateW_eq_min {θ p : ℝ} (hθ : 1 / 2 < θ) :
    polySGDRateW θ p = min (p / (2 * θ)) ((1 - p) / (2 * θ - 1)) := by
  have h2θ_pos : 0 < 2 * θ := by linarith
  have h2θ1_pos : 0 < 2 * θ - 1 := by linarith
  have hden_pos : 0 < 4 * θ - 1 := by linarith
  rw [polySGDRateW_def, sgdVarro_def]
  have hdiff : (1 - p) / (2 * θ - 1) - p / (2 * θ) =
      (2 * θ - p * (4 * θ - 1)) / (2 * θ * (2 * θ - 1)) := by
    field_simp [h2θ_pos.ne', h2θ1_pos.ne']; ring
  split_ifs with h
  · have hle : 0 ≤ 2 * θ - p * (4 * θ - 1) := by
      have hm := mul_le_mul_of_nonneg_right h hden_pos.le
      rw [div_mul_cancel₀ _ hden_pos.ne'] at hm
      linarith
    have hnn : 0 ≤ (1 - p) / (2 * θ - 1) - p / (2 * θ) := by
      rw [hdiff]; exact div_nonneg hle (by positivity)
    exact (min_eq_left (by linarith)).symm
  · have hlt : 2 * θ - p * (4 * θ - 1) < 0 := by
      have hp_gt : 2 * θ / (4 * θ - 1) < p := not_le.mp h
      have hm := (div_lt_iff₀ hden_pos).mp hp_gt
      linarith
    have hneg : (1 - p) / (2 * θ - 1) - p / (2 * θ) < 0 := by
      rw [hdiff]; exact div_neg_of_neg_of_pos hlt (by positivity)
    exact (min_eq_right (by linarith)).symm

/-- Bridge identity `polyRRRateW θ p = min (p / θ) ((1 - p) / (2 * θ - 1))`
for `1 / 2 < θ`. -/
theorem polyRRRateW_eq_min {θ p : ℝ} (hθ : 1 / 2 < θ) :
    polyRRRateW θ p = min (p / θ) ((1 - p) / (2 * θ - 1)) := by
  have hθ_pos : 0 < θ := by linarith
  have h2θ1_pos : 0 < 2 * θ - 1 := by linarith
  have hden_pos : 0 < 3 * θ - 1 := by linarith
  rw [polyRRRateW_def, rrVarro_def]
  have hdiff : (1 - p) / (2 * θ - 1) - p / θ =
      (θ - p * (3 * θ - 1)) / (θ * (2 * θ - 1)) := by
    field_simp [hθ_pos.ne', h2θ1_pos.ne']; ring
  split_ifs with h
  · have hle : 0 ≤ θ - p * (3 * θ - 1) := by
      have hm := mul_le_mul_of_nonneg_right h hden_pos.le
      rw [div_mul_cancel₀ _ hden_pos.ne'] at hm
      linarith
    have hnn : 0 ≤ (1 - p) / (2 * θ - 1) - p / θ := by
      rw [hdiff]; exact div_nonneg hle (by positivity)
    exact (min_eq_left (by linarith)).symm
  · have hlt : θ - p * (3 * θ - 1) < 0 := by
      have hp_gt : θ / (3 * θ - 1) < p := not_le.mp h
      have hm := (div_lt_iff₀ hden_pos).mp hp_gt
      linarith
    have hneg : (1 - p) / (2 * θ - 1) - p / θ < 0 := by
      rw [hdiff]; exact div_neg_of_neg_of_pos hlt (by positivity)
    exact (min_eq_right (by linarith)).symm

/-! ### Factored Recursion & Admissibility Bridges -/

private lemma sgd_poly_step_aux {Ω E : Type*} {m : MeasurableSpace Ω} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ m) {D : Set E} {K : ℕ} {L A σ θ μ α γ p : ℝ}
    {f : E → ℝ} {gradF : E → E} {x g : ℕ → Ω → E}
    (htraj : IsSGDTrajectory K (ProbabilityTheory.polyStepSize α γ p) x g)
    (hassm : SGDAssumptionsOn D P ℱ K L A σ f gradF x g)
    (hPL : SatisfiesThetaPLOn D θ μ f gradF)
    (hα : 0 < α) (hγ : 0 < γ) (hp : 0 ≤ p) (hstep_le : α / γ ^ p ≤ 1 / L) :
    ∀ k < K,
      optGap P f (x (k + 1)) ≤
        (1 + (A * L / 2) * (ProbabilityTheory.polyStepSize α γ p k) ^ (2 : ℝ)) *
            optGap P f (x k) -
          μ * (ProbabilityTheory.polyStepSize α γ p k) * (optGap P f (x k)) ^ (2 * θ) +
            (L * σ ^ 2 / 2) * (ProbabilityTheory.polyStepSize α γ p k) ^ (2 : ℝ) := by
  intro k hk
  let step := ProbabilityTheory.polyStepSize α γ p k
  have hbds := polyStepSize_pos_and_le hα hγ hp k
  have hd := sgd_descent_step P ℱ htraj hassm hPL hk hbds.1 (hbds.2.trans hstep_le)
  have hrpow2 : step ^ (2 : ℝ) = step ^ 2 := by
    exact_mod_cast Real.rpow_natCast step 2
  change optGap P f (x (k + 1)) ≤
    (1 + (A * L / 2) * step ^ (2 : ℝ)) * optGap P f (x k) -
      μ * step * (optGap P f (x k)) ^ (2 * θ) + (L * σ ^ 2 / 2) * step ^ (2 : ℝ)
  rw [hrpow2]
  have heq : (1 + (A * L / 2) * step ^ 2) * optGap P f (x k) -
      μ * step * (optGap P f (x k)) ^ (2 * θ) + (L * σ ^ 2 / 2) * step ^ 2 =
      (1 + A * L * step ^ 2 / 2) * optGap P f (x k) -
        μ * step * (optGap P f (x k)) ^ (2 * θ) + L * σ ^ 2 * step ^ 2 / 2 := by ring
  change optGap P f (x (k + 1)) ≤
    (1 + A * L * step ^ 2 / 2) * optGap P f (x k) -
      μ * step * (optGap P f (x k)) ^ (2 * θ) + L * σ ^ 2 * step ^ 2 / 2 at hd
  linarith

private lemma rr_poly_step_aux {Ω E : Type*} {m : MeasurableSpace Ω} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] {D : Set E} {N K : ℕ}
    {L A σ θ μ α γ p : ℝ} {f : Fin N → E → ℝ} {gradF : Fin N → E → E}
    {π : ℕ → Ω → Equiv.Perm (Fin N)} {x : ℕ → Ω → E}
    (htraj : IsRRTrajectory K gradF (ProbabilityTheory.polyStepSize α γ p) π x)
    (hassm : RRAssumptionsOn D P K L A σ f gradF π x)
    (hPL : SatisfiesThetaPLOn D θ μ (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad gradF))
    (hD_inner : ∀ k < K, ∀ (σ₀ : Equiv.Perm (Fin N)) (i : ℕ), i ≤ N → ∀ ω : Ω,
      rrInnerIter gradF (ProbabilityTheory.polyStepSize α γ p k) σ₀ (x k ω) i ∈ D)
    (hα : 0 < α) (hγ : 0 < γ) (hp : 0 ≤ p) (hstep_le : α / γ ^ p ≤ 1 / (2 * L)) :
    ∀ k < K,
      optGap P (TauCeti.finiteSumObj f) (x (k + 1)) ≤
        (1 + (A * L ^ 2 / (2 * (N : ℝ))) *
              (ProbabilityTheory.polyStepSize α γ p k) ^ (3 : ℝ)) *
            optGap P (TauCeti.finiteSumObj f) (x k) -
          (μ / 2) * (ProbabilityTheory.polyStepSize α γ p k) *
              (optGap P (TauCeti.finiteSumObj f) (x k)) ^ (2 * θ) +
            (L ^ 2 * σ ^ 2 / (2 * (N : ℝ))) *
              (ProbabilityTheory.polyStepSize α γ p k) ^ (3 : ℝ) := by
  intro k hk
  let step := ProbabilityTheory.polyStepSize α γ p k
  have hbds := polyStepSize_pos_and_le hα hγ hp k
  have hd := rr_descent_step P htraj hassm hPL hD_inner hk hbds.1
    (hbds.2.trans hstep_le)
  have hrpow3 : step ^ (3 : ℝ) = step ^ 3 := by
    exact_mod_cast Real.rpow_natCast step 3
  change optGap P (TauCeti.finiteSumObj f) (x (k + 1)) ≤
    (1 + (A * L ^ 2 / (2 * (N : ℝ))) * step ^ (3 : ℝ)) *
        optGap P (TauCeti.finiteSumObj f) (x k) -
      (μ / 2) * step * (optGap P (TauCeti.finiteSumObj f) (x k)) ^ (2 * θ) +
        (L ^ 2 * σ ^ 2 / (2 * (N : ℝ))) * step ^ (3 : ℝ)
  rw [hrpow3]
  have heq : (1 + (A * L ^ 2 / (2 * (N : ℝ))) * step ^ 3) *
        optGap P (TauCeti.finiteSumObj f) (x k) -
      (μ / 2) * step * (optGap P (TauCeti.finiteSumObj f) (x k)) ^ (2 * θ) +
        (L ^ 2 * σ ^ 2 / (2 * (N : ℝ))) * step ^ 3 =
      (1 + A * L ^ 2 * step ^ 3 / (2 * (N : ℝ))) *
        optGap P (TauCeti.finiteSumObj f) (x k) -
      (μ * step / 2) * (optGap P (TauCeti.finiteSumObj f) (x k)) ^ (2 * θ) +
        L ^ 2 * σ ^ 2 * step ^ 3 / (2 * (N : ℝ)) := by ring
  change optGap P (TauCeti.finiteSumObj f) (x (k + 1)) ≤
    (1 + A * L ^ 2 * step ^ 3 / (2 * (N : ℝ))) *
        optGap P (TauCeti.finiteSumObj f) (x k) -
      (μ * step / 2) * (optGap P (TauCeti.finiteSumObj f) (x k)) ^ (2 * θ) +
        L ^ 2 * σ ^ 2 * step ^ 3 / (2 * (N : ℝ)) at hd
  linarith

private lemma sgd_alphaBar_poly_bridge {θ L A μ σ r : ℝ} (hL : 0 < L)
    (hsub : r ≤ sgdAlphaBar θ L A μ σ) :
    r ≤
      (if 0 < A * L / 2 then
        min ((θ * plAuxFactor θ * μ * (1 : ℝ) ^ (2 * θ - 1) / (A * L / 2)) ^ (2 * θ / (2 - 1)))
          ((plXi θ 1 μ (L * σ ^ 2 / 2)) ^ (-plVarro θ 2))
      else (plXi θ 1 μ (L * σ ^ 2 / 2)) ^ (-plVarro θ 2)) := by
  have hmatch := sgd_params_eq_generic θ L μ σ
  have h1pow : (1 : ℝ) ^ (2 * θ - 1) = 1 := Real.one_rpow _
  rw [h1pow, ← hmatch.1, ← hmatch.2.2.2]
  rw [sgdAlphaBar_def] at hsub
  by_cases hA_pos : 0 < A
  · have hAL_pos : 0 < A * L / 2 := by positivity
    rw [ite_eq_left_iff.mpr fun h ↦ (h hA_pos).elim] at hsub
    rw [ite_eq_left_iff.mpr fun h ↦ (h hAL_pos).elim]
    refine hsub.trans (min_le_min ?_ (min_le_left _ _))
    have hnum : (2 * θ * plAuxFactor θ * μ / (A * L)) ^ (2 * θ) =
        (θ * plAuxFactor θ * μ * 1 / (A * L / 2)) ^ (2 * θ / (2 - 1)) := by
      congr 1 <;> [field_simp [hL.ne']; norm_num]
    rw [hnum]
  · have hAL_npos : ¬ 0 < A * L / 2 := by
      have : A ≤ 0 := not_lt.mp hA_pos
      have : A * L / 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg this hL.le) (by norm_num)
      exact not_lt.mpr this
    rw [ite_eq_right_iff.mpr fun h ↦ (hA_pos h).elim] at hsub
    rw [ite_eq_right_iff.mpr fun h ↦ (hAL_npos h).elim]
    exact hsub.trans (min_le_left _ _)

private lemma rr_alphaBar_poly_bridge {N : ℕ} (hN : 1 ≤ N) {θ L A μ σ r : ℝ}
    (hθ : θ ∈ Set.Icc (1 / 2 : ℝ) 1) (hL : 0 < L) (hμ : 0 < μ)
    (hsub : r ≤ rrAlphaBar N θ L A μ σ) :
    r ≤
      (if 0 < A * L ^ 2 / (2 * (N : ℝ)) then
        min ((θ * plAuxFactor θ * (μ / 2) * ((N : ℝ) ^ (-1 / (2 * θ))) ^ (2 * θ - 1) /
            (A * L ^ 2 / (2 * (N : ℝ)))) ^ (2 * θ / (3 - 1)))
          ((plXi θ ((N : ℝ) ^ (-1 / (2 * θ))) (μ / 2) (L ^ 2 * σ ^ 2 / (2 * (N : ℝ)))) ^
            (-plVarro θ 3))
      else (plXi θ ((N : ℝ) ^ (-1 / (2 * θ))) (μ / 2) (L ^ 2 * σ ^ 2 / (2 * (N : ℝ)))) ^
        (-plVarro θ 3)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hmatch := rr_params_eq_generic (L := L) (σ := σ) hN hθ hμ
  have hxi_pos : 0 < rrXi N θ L μ σ := by
    rw [hmatch.2.2.2]
    exact (pl_params_pos hθ (by norm_num : (1 : ℝ) < 3) (Real.rpow_pos_of_pos hNpos _)
      (half_pos hμ) (by positivity)).2.2.2
  have hxi_eq : ((N : ℝ) ^ (1 - 1 / (2 * θ)) / rrXiBar θ L μ σ) ^ rrVarro θ =
      (rrXi N θ L μ σ) ^ (-rrVarro θ) := by
    rw [← inv_div, ← rrXi_def, Real.inv_rpow hxi_pos.le, ← Real.rpow_neg hxi_pos.le]
  rw [← hmatch.1, ← hmatch.2.2.2]
  rw [rrAlphaBar_def] at hsub
  by_cases hA_pos : 0 < A
  · have hAL_pos : 0 < A * L ^ 2 / (2 * (N : ℝ)) := by positivity
    rw [ite_eq_left_iff.mpr fun h ↦ (h hA_pos).elim] at hsub
    rw [ite_eq_left_iff.mpr fun h ↦ (h hAL_pos).elim]
    rw [← hxi_eq]
    refine hsub.trans (min_le_min ?_ (min_le_left _ _))
    have hδ_pow : ((N : ℝ) ^ (-1 / (2 * θ))) ^ (2 * θ - 1) = (N : ℝ) ^ (1 / (2 * θ) - 1) := by
      rw [← Real.rpow_mul hNpos.le]
      congr 1
      have hθ_ne : θ ≠ 0 := by linarith [hθ.1]
      field_simp [hθ_ne]; ring
    have hnum : (θ * plAuxFactor θ * μ * (N : ℝ) ^ (1 / (2 * θ)) / (A * L ^ 2)) ^ θ =
        (θ * plAuxFactor θ * (μ / 2) * ((N : ℝ) ^ (-1 / (2 * θ))) ^ (2 * θ - 1) /
          (A * L ^ 2 / (2 * (N : ℝ)))) ^ (2 * θ / (3 - 1)) := by
      rw [hδ_pow]
      have hN_pow : (N : ℝ) ^ (1 / (2 * θ) - 1) * (N : ℝ) = (N : ℝ) ^ (1 / (2 * θ)) := by
        rw [← Real.rpow_add_one hNpos.ne']; congr 1; ring
      have hdiv_eq : θ * plAuxFactor θ * (μ / 2) * (N : ℝ) ^ (1 / (2 * θ) - 1) /
          (A * L ^ 2 / (2 * (N : ℝ))) =
          θ * plAuxFactor θ * μ * (N : ℝ) ^ (1 / (2 * θ)) / (A * L ^ 2) := by
        calc θ * plAuxFactor θ * (μ / 2) * (N : ℝ) ^ (1 / (2 * θ) - 1) /
              (A * L ^ 2 / (2 * (N : ℝ)))
            = θ * plAuxFactor θ * μ * ((N : ℝ) ^ (1 / (2 * θ) - 1) * (N : ℝ)) /
                (A * L ^ 2) := by field_simp [hNpos.ne', hL.ne', hA_pos.ne']
          _ = θ * plAuxFactor θ * μ * (N : ℝ) ^ (1 / (2 * θ)) / (A * L ^ 2) := by rw [hN_pow]
      rw [hdiv_eq]
      congr 1; norm_num
    rw [hnum]
  · have hAL_npos : ¬ 0 < A * L ^ 2 / (2 * (N : ℝ)) := by
      have : A ≤ 0 := not_lt.mp hA_pos
      have : A * L ^ 2 / (2 * (N : ℝ)) ≤ 0 := by
        have : A * L ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg this (sq_nonneg _)
        exact div_nonpos_of_nonpos_of_nonneg this (by positivity)
      exact not_lt.mpr this
    rw [ite_eq_right_iff.mpr fun h ↦ (hA_pos h).elim] at hsub
    rw [ite_eq_right_iff.mpr fun h ↦ (hAL_npos h).elim]
    rw [← hxi_eq]
    exact hsub.trans (min_le_left _ _)

/-! ### Polynomial SGD Convergence Rates (`thm:sgd_poly`) -/

/-- Subcritical polynomial SGD rate (`0 < p < sgdVarro θ`; at `θ = 1 / 2`, `sgdVarro (1 / 2) = 1`,
so all `p ∈ (0, 1)` are subcritical while `p = 1` is critical). -/
theorem sgd_poly_subcritical_rate {Ω E : Type*} {m : MeasurableSpace Ω} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ m) {D : Set E} {K : ℕ} (hK : 1 ≤ K) {L A σ θ μ α γ p : ℝ}
    {f : E → ℝ} {gradF : E → E} {x g : ℕ → Ω → E}
    (htraj : IsSGDTrajectory K (ProbabilityTheory.polyStepSize α γ p) x g)
    (hassm : SGDAssumptionsOn D P ℱ K L A σ f gradF x g)
    (hPL : SatisfiesThetaPLOn D θ μ f gradF)
    (hα : 0 < α) (hγ : 0 < γ) (hp0 : 0 < p) (hp_lt : p < sgdVarro θ)
    (hstep_cond : α / γ ^ p ≤ sgdAlphaBar θ L A μ σ)
    (hγ_cond : (p / (θ * sgdXi θ L μ σ * α ^ (1 / sgdVarro θ))) ^
      (1 / (1 - p / sgdVarro θ)) ≤ γ) :
    let ϱs := sgdVarro θ
    let ζs := sgdZeta θ L μ σ
    let ξs := sgdXi θ L μ σ
    optGap P f (x K) ≤
      4 * ζs * α ^ (1 / (2 * θ)) * ((K : ℝ) + γ) ^ (-(polySGDRateW θ p)) +
        optGap P f (x 0) * Real.exp
          (-(ξs * α ^ (1 / ϱs) * (K : ℝ) / ((K : ℝ) + γ) ^ (p / ϱs))) := by
  intro ϱs ζs ξs
  have hmatch := sgd_params_eq_generic θ L μ σ
  obtain ⟨_, hbar_le_L, _⟩ :=
    sgdAlphaBar_pos_and_relaxation hPL.1 hassm.1 hassm.2.2.1 hPL.2.1
  have hstep' := sgd_alphaBar_poly_bridge hassm.1 hstep_cond
  have hrec := sgd_poly_step_aux P ℱ htraj hassm hPL hα hγ hp0.le (hstep_cond.trans hbar_le_L)
  have hu1_eq : polyRateU₁ θ 2 p = p / (2 * θ) := by rw [polyRateU₁_def]; ring
  have hw_eq : polySGDRateW θ p = p / (2 * θ) := by
    rw [polySGDRateW_def, ite_eq_left_iff.mpr fun h ↦ (h hp_lt.le).elim]
  have hγ_cond' : (2 * polyRateU₁ θ 2 p /
      (plXi θ 1 μ (L * σ ^ 2 / 2) * α ^ (1 / plVarro θ 2))) ^
      (1 / (1 - p / plVarro θ 2)) ≤ γ := by
    rw [← hmatch.1, ← hmatch.2.2.2, hu1_eq]
    have h2 : 2 * (p / (2 * θ)) = p / θ := by ring
    rwa [h2, div_div, show θ * (ξs * α ^ (1 / ϱs)) = θ * ξs * α ^ (1 / ϱs) by ring]
  have hgen := pl_poly_recursion_subcritical (K - 1) hPL.1 one_lt_two zero_lt_one
    (show 0 ≤ A * L / 2 by have := hassm.1; have := hassm.2.2.1; positivity)
    hPL.2.1 (show 0 ≤ L * σ ^ 2 / 2 by have := hassm.1; positivity)
    hα hγ hp0 (by rwa [← hmatch.1]) hstep' hγ_cond'
    (fun i _ ↦ optGap_nonneg P hPL.2.2.1 (x i))
    (fun i hi ↦ hrec i (by omega))
  dsimp only at hgen
  rw [← hmatch.1, ← hmatch.2.2.1, ← hmatch.2.2.2] at hgen
  have hK1 : ((K - 1 : ℕ) : ℝ) + 1 = (K : ℝ) := by
    rw [Nat.cast_sub hK, Nat.cast_one]; ring
  rw [show K - 1 + 1 = K by omega, hK1, show ((2 : ℝ) - 1) / (2 * θ) = 1 / (2 * θ) by ring,
    hu1_eq, ← hw_eq] at hgen
  exact hgen

/-- Critical polynomial SGD rate (`p = sgdVarro θ`; in particular, this covers the endpoint
`θ = 1 / 2, p = 1` where `sgdVarro (1 / 2) = 1` and `sgdOmega (1 / 2) = 1`). -/
theorem sgd_poly_critical_rate {Ω E : Type*} {m : MeasurableSpace Ω} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ m) {D : Set E} {K : ℕ} (hK : 1 ≤ K) {L A σ θ μ α γ : ℝ}
    {f : E → ℝ} {gradF : E → E} {x g : ℕ → Ω → E}
    (htraj : IsSGDTrajectory K (ProbabilityTheory.polyStepSize α γ (sgdVarro θ)) x g)
    (hassm : SGDAssumptionsOn D P ℱ K L A σ f gradF x g)
    (hPL : SatisfiesThetaPLOn D θ μ f gradF)
    (hα : 0 < α) (hγ : 0 < γ)
    (hstep_cond : α / γ ^ sgdVarro θ ≤ sgdAlphaBar θ L A μ σ)
    (hα_cond : (2 * sgdOmega θ / sgdXi θ L μ σ) ^ (sgdVarro θ) ≤ α) :
    let ϱs := sgdVarro θ
    let ωs := sgdOmega θ
    let ζs := sgdZeta θ L μ σ
    let ξs := sgdXi θ L μ σ
    optGap P f (x K) ≤
      4 * ζs * α ^ (1 / (2 * θ)) * ((K : ℝ) + γ) ^ (-ωs) +
        optGap P f (x 0) * (γ⁻¹ * ((K : ℝ) + γ)) ^ (-(ξs * α ^ (1 / ϱs))) := by
  intro ϱs ωs ζs ξs
  have hmatch := sgd_params_eq_generic θ L μ σ
  have hp_all := pl_params_pos hPL.1 one_lt_two zero_lt_one hPL.2.1
    (show 0 ≤ L * σ ^ 2 / 2 by have := hassm.1; positivity)
  have hϱ_pos : 0 < ϱs := by dsimp [ϱs]; rw [hmatch.1]; exact hp_all.1
  obtain ⟨_, hbar_le_L, _⟩ :=
    sgdAlphaBar_pos_and_relaxation hPL.1 hassm.1 hassm.2.2.1 hPL.2.1
  have hstep' := sgd_alphaBar_poly_bridge hassm.1 hstep_cond
  have hrec := sgd_poly_step_aux P ℱ htraj hassm hPL hα hγ hϱ_pos.le (hstep_cond.trans hbar_le_L)
  have hrec' : ∀ i ≤ K - 1,
      optGap P f (x (i + 1)) ≤
        (1 + (A * L / 2) * (ProbabilityTheory.polyStepSize α γ (plVarro θ 2) i) ^ (2 : ℝ)) *
            optGap P f (x i) -
          μ * (ProbabilityTheory.polyStepSize α γ (plVarro θ 2) i) *
              (optGap P f (x i)) ^ (2 * θ) +
            (L * σ ^ 2 / 2) *
              (ProbabilityTheory.polyStepSize α γ (plVarro θ 2) i) ^ (2 : ℝ) := by
    intro i hi; rw [← hmatch.1]; exact hrec i (by omega)
  have hu2_eq : polyRateU₂ θ 2 = ωs := by
    dsimp [ωs]; rw [hmatch.2.1, polyRateU₂_eq_plOmega]
  have hα_cond' : (2 * polyRateU₂ θ 2 / plXi θ 1 μ (L * σ ^ 2 / 2)) ^ (plVarro θ 2) ≤ α := by
    rwa [← hmatch.1, ← hmatch.2.2.2, hu2_eq]
  rw [hmatch.1] at hstep'
  have hgen := pl_poly_recursion_critical (K - 1) hPL.1 one_lt_two zero_lt_one
    (show 0 ≤ A * L / 2 by have := hassm.1; have := hassm.2.2.1; positivity)
    hPL.2.1 (show 0 ≤ L * σ ^ 2 / 2 by have := hassm.1; positivity)
    hα hγ hstep' hα_cond' (fun i _ ↦ optGap_nonneg P hPL.2.2.1 (x i)) hrec'
  dsimp only at hgen
  rw [← hmatch.1, ← hmatch.2.2.1, ← hmatch.2.2.2, hu2_eq] at hgen
  have hK1 : ((K - 1 : ℕ) : ℝ) + 1 = (K : ℝ) := by
    rw [Nat.cast_sub hK, Nat.cast_one]; ring
  rwa [show K - 1 + 1 = K by omega, hK1, show ((2 : ℝ) - 1) / (2 * θ) = 1 / (2 * θ) by ring] at hgen

/-- Tuned critical polynomial SGD rate (`eq:sgd_poly2`; covers `(θ = 1 / 2, p = 1)` since
`sgdVarro (1 / 2) = 1`): choosing `p = sgdVarro θ` and
`α ≥ (2 * sgdOmega θ / sgdXi θ L μ σ) ^ (sgdVarro θ)` with `α / γ ^ (sgdVarro θ) ≤ sgdAlphaBar`,
gives `optGap P f (x K) ≤ 4 * ζs * α ^ (1 / (2 * θ)) * (K + γ) ^ (-ωs)`
`  + optGap P f (x 0) * (γ⁻¹ * (K + γ)) ^ (-2 * ωs)` (`= O(K ^ (-ωs))`). -/
theorem sgd_poly_tuned_rate {Ω E : Type*} {m : MeasurableSpace Ω} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ m) {D : Set E} {K : ℕ} (hK : 1 ≤ K) {L A σ θ μ α γ : ℝ}
    {f : E → ℝ} {gradF : E → E} {x g : ℕ → Ω → E}
    (htraj : IsSGDTrajectory K (ProbabilityTheory.polyStepSize α γ (sgdVarro θ)) x g)
    (hassm : SGDAssumptionsOn D P ℱ K L A σ f gradF x g)
    (hPL : SatisfiesThetaPLOn D θ μ f gradF)
    (hα : 0 < α) (hγ : 0 < γ)
    (hstep_cond : α / γ ^ sgdVarro θ ≤ sgdAlphaBar θ L A μ σ)
    (hα_cond : (2 * sgdOmega θ / sgdXi θ L μ σ) ^ (sgdVarro θ) ≤ α) :
    let ωs := sgdOmega θ
    let ζs := sgdZeta θ L μ σ
    optGap P f (x K) ≤
      4 * ζs * α ^ (1 / (2 * θ)) * ((K : ℝ) + γ) ^ (-ωs) +
        optGap P f (x 0) * (γ⁻¹ * ((K : ℝ) + γ)) ^ (-(2 * ωs)) := by
  intro ωs ζs
  have hmatch := sgd_params_eq_generic θ L μ σ
  have hp_all := pl_params_pos hPL.1 one_lt_two zero_lt_one hPL.2.1
    (show 0 ≤ L * σ ^ 2 / 2 by have := hassm.1; positivity)
  have hϱ_pos : 0 < sgdVarro θ := by rw [hmatch.1]; exact hp_all.1
  have hω_pos : 0 < ωs := by dsimp [ωs]; rw [hmatch.2.1]; exact hp_all.2.1
  have hξ_pos : 0 < sgdXi θ L μ σ := by rw [hmatch.2.2.2]; exact hp_all.2.2.2
  have hrate := sgd_poly_critical_rate P ℱ hK htraj hassm hPL hα hγ hstep_cond hα_cond
  dsimp only at hrate
  have h2ω : 2 * ωs ≤ sgdXi θ L μ σ * α ^ (1 / sgdVarro θ) := by
    have hbase_nn : 0 ≤ 2 * ωs / sgdXi θ L μ σ :=
      div_nonneg (mul_nonneg zero_le_two hω_pos.le) hξ_pos.le
    have hp1 := Real.rpow_le_rpow (Real.rpow_nonneg hbase_nn _) hα_cond
      (one_div_nonneg.mpr hϱ_pos.le)
    rw [← Real.rpow_mul hbase_nn, mul_one_div_cancel hϱ_pos.ne', Real.rpow_one] at hp1
    have hm := mul_le_mul_of_nonneg_left hp1 hξ_pos.le
    rwa [mul_div_cancel₀ _ hξ_pos.ne'] at hm
  have hK1_ge : 1 ≤ γ⁻¹ * ((K : ℝ) + γ) := by
    rw [one_le_inv_mul₀ hγ]
    linarith [show (0 : ℝ) ≤ (K : ℝ) by positivity]
  have hpow_le : (γ⁻¹ * ((K : ℝ) + γ)) ^ (-(sgdXi θ L μ σ * α ^ (1 / sgdVarro θ))) ≤
      (γ⁻¹ * ((K : ℝ) + γ)) ^ (-(2 * ωs)) :=
    Real.rpow_le_rpow_of_exponent_le hK1_ge (by linarith)
  have hy0_nn : 0 ≤ optGap P f (x 0) := optGap_nonneg P hPL.2.2.1 (x 0)
  have hm := mul_le_mul_of_nonneg_left hpow_le hy0_nn
  linarith

/-- Supercritical polynomial SGD rate (`θ ∈ (1 / 2, 1]`, `sgdVarro θ < p < 1`). -/
theorem sgd_poly_supercritical_rate {Ω E : Type*} {m : MeasurableSpace Ω} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ m) {D : Set E} {K : ℕ} (hK : 1 ≤ K) {L A σ θ μ α γ p : ℝ}
    {f : E → ℝ} {gradF : E → E} {x g : ℕ → Ω → E}
    (htraj : IsSGDTrajectory K (ProbabilityTheory.polyStepSize α γ p) x g)
    (hassm : SGDAssumptionsOn D P ℱ K L A σ f gradF x g)
    (hPL : SatisfiesThetaPLOn D θ μ f gradF)
    (hθ_gt : 1 / 2 < θ) (hα : 0 < α) (hγ : 0 < γ)
    (hp_gt : sgdVarro θ < p) (hp_lt : p < 1)
    (hstep_le : α / γ ^ p ≤ 1 / L)
    (hα_cond : 2 * polySGDRateW θ p / (θ * μ) ≤ α)
    (hγ_cond1 : (α * (A * L / 2) / (θ * μ)) ^ (1 / (2 * p - 1)) ≤ γ)
    (hγ_cond2 : (α * (L * σ ^ 2 / 2) / μ) ^ (1 / (2 * p - polySGDRateW θ p - 1)) ≤ γ)
    (hγ_cond3 : α * θ * μ ≤ γ) :
    optGap P f (x K) ≤
      4 * ((K : ℝ) + γ) ^ (-(polySGDRateW θ p)) +
        optGap P f (x 0) * (γ⁻¹ * ((K : ℝ) + γ)) ^ (-(θ * μ * α)) := by
  have hmatch := sgd_params_eq_generic θ L μ σ
  have hp_pos : 0 < p := lt_trans (by
    rw [sgdVarro_def]
    exact div_pos (by linarith [hPL.1.1]) (by linarith [hPL.1.1])) hp_gt
  have hw_eq : polySGDRateW θ p = polyRateU₃ θ p := by
    rw [polySGDRateW_def, ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hp_gt h).elim, polyRateU₃_def]
  rw [hw_eq] at hα_cond hγ_cond2 ⊢
  have hrec := sgd_poly_step_aux P ℱ htraj hassm hPL hα hγ hp_pos.le hstep_le
  have hγ_cond1' : (α ^ (2 - 1 : ℝ) * (A * L / 2) / (θ * μ)) ^ (1 / (2 * p - 1)) ≤ γ := by
    rwa [show (2 - 1 : ℝ) = (1 : ℝ) by norm_num, Real.rpow_one]
  have hγ_cond2' : (α ^ (2 - 1 : ℝ) * (L * σ ^ 2 / 2) / μ) ^
      (1 / (2 * p - polyRateU₃ θ p - 1)) ≤ γ := by
    rwa [show (2 - 1 : ℝ) = (1 : ℝ) by norm_num, Real.rpow_one]
  have hgen := pl_poly_recursion_supercritical (K - 1) hθ_gt hPL.1.2 one_lt_two
    (show 0 ≤ A * L / 2 by have := hassm.1; have := hassm.2.2.1; positivity)
    hPL.2.1 (show 0 ≤ L * σ ^ 2 / 2 by have := hassm.1; positivity)
    hα hγ (by rwa [← hmatch.1]) hp_lt hα_cond hγ_cond1' hγ_cond2' hγ_cond3
    (fun i _ ↦ optGap_nonneg P hPL.2.2.1 (x i))
    (fun i hi ↦ hrec i (by omega))
  dsimp only at hgen
  have hK1 : ((K - 1 : ℕ) : ℝ) + 1 = (K : ℝ) := by
    rw [Nat.cast_sub hK, Nat.cast_one]; ring
  rwa [show K - 1 + 1 = K by omega, hK1, show α * θ * μ = θ * μ * α by ring] at hgen

/-- Harmonic (`p = 1`) polynomial SGD rate (`θ ∈ (1 / 2, 1]`; note that `θ = 1 / 2, p = 1`
satisfies `p = sgdVarro (1 / 2)` and is covered by `sgd_poly_critical_rate` and
`sgd_poly_tuned_rate`): for every `α ≥ 2 / (θ * (2 * θ - 1) * μ)`, there exists `γ₀` (depending on
`(α, θ, L, A, μ, σ)`) such that for all `γ ≥ max γ₀ (L * α)` and `K ≥ 1`,
`optGap P f (x K) ≤ 4 * (log (K + γ)) ^ (-1 / (2 * θ - 1)) +`
`  optGap P f (x 0) * (log (K + γ) / log γ) ^ (-α * θ * μ)`. -/
theorem sgd_poly_harmonic_rate {L A σ θ μ α : ℝ} (hθ_gt : 1 / 2 < θ) (hθ_le : θ ≤ 1)
    (hL : 0 < L) (hA : 0 ≤ A) (hμ : 0 < μ)
    (hα_cond : 2 / (θ * (2 * θ - 1) * μ) ≤ α) :
    ∃ γ₀ : ℝ, 1 < γ₀ ∧ ∀ {Ω E : Type*} {m : MeasurableSpace Ω} [NormedAddCommGroup E]
      [InnerProductSpace ℝ E] [CompleteSpace E] (P : Measure Ω) [IsProbabilityMeasure P]
      (ℱ : Filtration ℕ m) {D : Set E} {K : ℕ} {γ : ℝ}
      {f : E → ℝ} {gradF : E → E} {x g : ℕ → Ω → E},
      1 ≤ K →
      max γ₀ (L * α) ≤ γ →
      IsSGDTrajectory K (ProbabilityTheory.polyStepSize α γ 1) x g →
      SGDAssumptionsOn D P ℱ K L A σ f gradF x g →
      SatisfiesThetaPLOn D θ μ f gradF →
      optGap P f (x K) ≤
        4 * (Real.log ((K : ℝ) + γ)) ^ (-1 / (2 * θ - 1)) +
          optGap P f (x 0) * (Real.log ((K : ℝ) + γ) / Real.log γ) ^ (-(α * θ * μ)) := by
  have h2θ1_pos : 0 < 2 * θ - 1 := by linarith
  have hθ_pos : 0 < θ := by linarith
  have hα_pos : 0 < α :=
    lt_of_lt_of_le (div_pos two_pos (mul_pos (mul_pos hθ_pos h2θ1_pos) hμ)) hα_cond
  obtain ⟨γ₀, hγ₀_gt1, hharm⟩ := pl_poly_recursion_harmonic
    hθ_gt hθ_le one_lt_two (show 0 ≤ A * L / 2 by positivity) hμ
    (show 0 ≤ L * σ ^ 2 / 2 by positivity) hα_cond
  refine ⟨γ₀, hγ₀_gt1, @fun Ω E m _ _ _ P _ ℱ D K γ f gradF x g hK hγ htraj hassm hPL ↦ ?_⟩
  have hγ₀_le : γ₀ ≤ γ := (le_max_left _ _).trans hγ
  have hγ_pos : 0 < γ := lt_of_lt_of_le (lt_trans zero_lt_one hγ₀_gt1) hγ₀_le
  have hstep_le : α / γ ^ (1 : ℝ) ≤ 1 / L := by
    have hLα : L * α ≤ γ := (le_max_right _ _).trans hγ
    rw [Real.rpow_one, div_le_div_iff₀ hγ_pos hL, one_mul]
    linarith
  have hrec := sgd_poly_step_aux P ℱ htraj hassm hPL hα_pos hγ_pos zero_le_one hstep_le
  have hbound := hharm (y := fun i ↦ optGap P f (x i)) hγ₀_le (K - 1)
    (fun i _ ↦ optGap_nonneg P hPL.2.2.1 (x i))
    (fun i hi ↦ hrec i (by omega))
  have hK1 : ((K - 1 : ℕ) : ℝ) + 1 = (K : ℝ) := by
    rw [Nat.cast_sub hK, Nat.cast_one]; ring
  rwa [show K - 1 + 1 = K by omega, hK1] at hbound

/-! ### Polynomial Random Reshuffling Rates (`thm:rr_poly`) -/

/-- Subcritical polynomial Random Reshuffling rate (`0 < p < rrVarro θ`; at `θ = 1 / 2`,
`rrVarro (1 / 2) = 1`, so all `p ∈ (0, 1)` are subcritical while `p = 1` is critical). -/
theorem rr_poly_subcritical_rate {Ω E : Type*} {m : MeasurableSpace Ω} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] {D : Set E} {N K : ℕ} (hK : 1 ≤ K)
    {L A σ θ μ α γ p : ℝ} {f : Fin N → E → ℝ} {gradF : Fin N → E → E}
    {π : ℕ → Ω → Equiv.Perm (Fin N)} {x : ℕ → Ω → E}
    (htraj : IsRRTrajectory K gradF (ProbabilityTheory.polyStepSize α γ p) π x)
    (hassm : RRAssumptionsOn D P K L A σ f gradF π x)
    (hPL : SatisfiesThetaPLOn D θ μ (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad gradF))
    (hD_inner : ∀ k < K, ∀ (σ₀ : Equiv.Perm (Fin N)) (i : ℕ), i ≤ N → ∀ ω : Ω,
      rrInnerIter gradF (ProbabilityTheory.polyStepSize α γ p k) σ₀ (x k ω) i ∈ D)
    (hα : 0 < α) (hγ : 0 < γ) (hp0 : 0 < p) (hp_lt : p < rrVarro θ)
    (hstep_cond : α / γ ^ p ≤ rrAlphaBar N θ L A μ σ)
    (hγ_cond : (2 * p / (θ * rrXi N θ L μ σ * α ^ (1 / rrVarro θ))) ^
      (1 / (1 - p / rrVarro θ)) ≤ γ) :
    let ϱr := rrVarro θ
    let ζr := rrZeta N θ L μ σ
    let ξr := rrXi N θ L μ σ
    optGap P (TauCeti.finiteSumObj f) (x K) ≤
      4 * ζr * α ^ (1 / θ) * ((K : ℝ) + γ) ^ (-(polyRRRateW θ p)) +
        optGap P (TauCeti.finiteSumObj f) (x 0) * Real.exp
          (-(ξr * α ^ (1 / ϱr) * (K : ℝ) / ((K : ℝ) + γ) ^ (p / ϱr))) := by
  intro ϱr ζr ξr
  have hN : 1 ≤ N := hassm.1
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hδ_pos : 0 < (N : ℝ) ^ (-1 / (2 * θ)) := Real.rpow_pos_of_pos hNpos _
  have hmatch := rr_params_eq_generic (L := L) (σ := σ) hN hPL.1 hPL.2.1
  obtain ⟨_, hbar_le_2L, _⟩ := rrAlphaBar_pos_and_relaxation hN hPL.1 hassm.2.1 hassm.2.2.2.1
    hPL.2.1
  have hstep' := rr_alphaBar_poly_bridge hN hPL.1 hassm.2.1 hPL.2.1 hstep_cond
  have hrec := rr_poly_step_aux P htraj hassm hPL hD_inner hα hγ hp0.le
    (hstep_cond.trans hbar_le_2L)
  have hu1_eq : polyRateU₁ θ 3 p = p / θ := by rw [polyRateU₁_def]; ring
  have hw_eq : polyRRRateW θ p = p / θ := by
    rw [polyRRRateW_def, ite_eq_left_iff.mpr fun h ↦ (h hp_lt.le).elim]
  have hγ_cond' : (2 * polyRateU₁ θ 3 p /
      (plXi θ ((N : ℝ) ^ (-1 / (2 * θ))) (μ / 2) (L ^ 2 * σ ^ 2 / (2 * (N : ℝ))) *
        α ^ (1 / plVarro θ 3))) ^ (1 / (1 - p / plVarro θ 3)) ≤ γ := by
    rw [← hmatch.1, ← hmatch.2.2.2, hu1_eq]
    have h2 : 2 * (p / θ) = 2 * p / θ := by ring
    rwa [h2, div_div, show θ * (ξr * α ^ (1 / ϱr)) = θ * ξr * α ^ (1 / ϱr) by ring]
  have hgen := pl_poly_recursion_subcritical (K - 1) hPL.1 (by norm_num : (1 : ℝ) < 3) hδ_pos
    (show 0 ≤ A * L ^ 2 / (2 * (N : ℝ)) by
      have := hassm.2.1; have := hassm.2.2.2.1; positivity)
    (half_pos hPL.2.1)
    (show 0 ≤ L ^ 2 * σ ^ 2 / (2 * (N : ℝ)) by have := hassm.2.1; positivity)
    hα hγ hp0 (by rwa [← hmatch.1]) hstep' hγ_cond'
    (fun i _ ↦ optGap_nonneg P hPL.2.2.1 (x i))
    (fun i hi ↦ hrec i (by omega))
  dsimp only at hgen
  rw [← hmatch.1, ← hmatch.2.2.1, ← hmatch.2.2.2] at hgen
  have hK1 : ((K - 1 : ℕ) : ℝ) + 1 = (K : ℝ) := by
    rw [Nat.cast_sub hK, Nat.cast_one]; ring
  rw [show K - 1 + 1 = K by omega, hK1, show ((3 : ℝ) - 1) / (2 * θ) = 1 / θ by ring,
    hu1_eq, ← hw_eq] at hgen
  exact hgen

/-- Critical polynomial Random Reshuffling rate (`p = rrVarro θ`; in particular, this covers the
endpoint `θ = 1 / 2, p = 1` where `rrVarro (1 / 2) = 1` and `rrOmega (1 / 2) = 2`). -/
theorem rr_poly_critical_rate {Ω E : Type*} {m : MeasurableSpace Ω} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] {D : Set E} {N K : ℕ} (hK : 1 ≤ K)
    {L A σ θ μ α γ : ℝ} {f : Fin N → E → ℝ} {gradF : Fin N → E → E}
    {π : ℕ → Ω → Equiv.Perm (Fin N)} {x : ℕ → Ω → E}
    (htraj : IsRRTrajectory K gradF (ProbabilityTheory.polyStepSize α γ (rrVarro θ)) π x)
    (hassm : RRAssumptionsOn D P K L A σ f gradF π x)
    (hPL : SatisfiesThetaPLOn D θ μ (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad gradF))
    (hD_inner : ∀ k < K, ∀ (σ₀ : Equiv.Perm (Fin N)) (i : ℕ), i ≤ N → ∀ ω : Ω,
      rrInnerIter gradF (ProbabilityTheory.polyStepSize α γ (rrVarro θ) k) σ₀ (x k ω) i ∈ D)
    (hα : 0 < α) (hγ : 0 < γ)
    (hstep_cond : α / γ ^ rrVarro θ ≤ rrAlphaBar N θ L A μ σ)
    (hα_cond : (2 * rrOmega θ / rrXi N θ L μ σ) ^ (rrVarro θ) ≤ α) :
    let ϱr := rrVarro θ
    let ωr := rrOmega θ
    let ζr := rrZeta N θ L μ σ
    let ξr := rrXi N θ L μ σ
    optGap P (TauCeti.finiteSumObj f) (x K) ≤
      4 * ζr * α ^ (1 / θ) * ((K : ℝ) + γ) ^ (-ωr) +
        optGap P (TauCeti.finiteSumObj f) (x 0) *
          (γ⁻¹ * ((K : ℝ) + γ)) ^ (-(ξr * α ^ (1 / ϱr))) := by
  intro ϱr ωr ζr ξr
  have hN : 1 ≤ N := hassm.1
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hδ_pos : 0 < (N : ℝ) ^ (-1 / (2 * θ)) := Real.rpow_pos_of_pos hNpos _
  have hmatch := rr_params_eq_generic (L := L) (σ := σ) hN hPL.1 hPL.2.1
  have hp_all := pl_params_pos hPL.1 (by norm_num : (1 : ℝ) < 3) hδ_pos (half_pos hPL.2.1)
    (show 0 ≤ L ^ 2 * σ ^ 2 / (2 * (N : ℝ)) by have := hassm.2.1; positivity)
  have hϱ_pos : 0 < ϱr := by dsimp [ϱr]; rw [hmatch.1]; exact hp_all.1
  obtain ⟨_, hbar_le_2L, _⟩ := rrAlphaBar_pos_and_relaxation hN hPL.1 hassm.2.1 hassm.2.2.2.1
    hPL.2.1
  have hstep' := rr_alphaBar_poly_bridge hN hPL.1 hassm.2.1 hPL.2.1 hstep_cond
  have hrec := rr_poly_step_aux P htraj hassm hPL hD_inner hα hγ hϱ_pos.le
    (hstep_cond.trans hbar_le_2L)
  have hrec' : ∀ i ≤ K - 1,
      let step := ProbabilityTheory.polyStepSize α γ (plVarro θ 3) i
      optGap P (TauCeti.finiteSumObj f) (x (i + 1)) ≤
        (1 + (A * L ^ 2 / (2 * (N : ℝ))) * step ^ (3 : ℝ)) *
            optGap P (TauCeti.finiteSumObj f) (x i) -
          (μ / 2) * step * (optGap P (TauCeti.finiteSumObj f) (x i)) ^ (2 * θ) +
            (L ^ 2 * σ ^ 2 / (2 * (N : ℝ))) * step ^ (3 : ℝ) := by
    intro i hi; rw [← hmatch.1]; exact hrec i (by omega)
  have hu2_eq : polyRateU₂ θ 3 = ωr := by
    dsimp [ωr]; rw [hmatch.2.1, polyRateU₂_eq_plOmega]
  have hα_cond' : (2 * polyRateU₂ θ 3 /
      plXi θ ((N : ℝ) ^ (-1 / (2 * θ))) (μ / 2) (L ^ 2 * σ ^ 2 / (2 * (N : ℝ)))) ^
      (plVarro θ 3) ≤ α := by
    rwa [← hmatch.1, ← hmatch.2.2.2, hu2_eq]
  rw [hmatch.1] at hstep'
  have hgen := pl_poly_recursion_critical (K - 1) hPL.1 (by norm_num : (1 : ℝ) < 3) hδ_pos
    (show 0 ≤ A * L ^ 2 / (2 * (N : ℝ)) by
      have := hassm.2.1; have := hassm.2.2.2.1; positivity)
    (half_pos hPL.2.1)
    (show 0 ≤ L ^ 2 * σ ^ 2 / (2 * (N : ℝ)) by have := hassm.2.1; positivity)
    hα hγ hstep' hα_cond' (fun i _ ↦ optGap_nonneg P hPL.2.2.1 (x i)) hrec'
  dsimp only at hgen
  rw [← hmatch.1, ← hmatch.2.2.1, ← hmatch.2.2.2, hu2_eq] at hgen
  have hK1 : ((K - 1 : ℕ) : ℝ) + 1 = (K : ℝ) := by
    rw [Nat.cast_sub hK, Nat.cast_one]; ring
  rwa [show K - 1 + 1 = K by omega, hK1, show ((3 : ℝ) - 1) / (2 * θ) = 1 / θ by ring] at hgen

/-- Tuned critical polynomial Random Reshuffling rate (`eq:rr_poly2`; covers `(θ = 1 / 2, p = 1)`
since `rrVarro (1 / 2) = 1`): choosing `p = rrVarro θ`,
`α = (β * log(√N * K) * N ^ (1 - 1 / (2 * θ))) ^ (rrVarro θ)` with `3 ≤ K`,
`β ≥ 2 * rrOmega θ / rrXiBar θ L μ σ`,
`γ ≥ β * log(√N * K) * N ^ (1 - 1 / (2 * θ)) / rrAlphaBar ^ (1 / rrVarro θ)`, and `K ≥ 2 * γ`,
yields `optGap P (TauCeti.finiteSumObj f) (x K) ≤`
`  4 * rrZetaBar θ L μ σ * β ^ ωr * (log(√N * K) / (√N * (K + γ))) ^ ωr`
`  + optGap P (TauCeti.finiteSumObj f) (x 0) * (√N * K) ^ (-2 * ωr)`. -/
theorem rr_poly_tuned_rate {Ω E : Type*} {m : MeasurableSpace Ω} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] {D : Set E} {N K : ℕ} (hK : 3 ≤ K)
    {L A σ θ μ β γ : ℝ} {f : Fin N → E → ℝ} {gradF : Fin N → E → E}
    {π : ℕ → Ω → Equiv.Perm (Fin N)} {x : ℕ → Ω → E}
    (htraj : IsRRTrajectory K gradF
      (ProbabilityTheory.polyStepSize ((β * Real.log (Real.sqrt (N : ℝ) * (K : ℝ)) *
        (N : ℝ) ^ (1 - 1 / (2 * θ))) ^ (rrVarro θ)) γ (rrVarro θ)) π x)
    (hassm : RRAssumptionsOn D P K L A σ f gradF π x)
    (hPL : SatisfiesThetaPLOn D θ μ (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad gradF))
    (hD_inner : ∀ k < K, ∀ (σ₀ : Equiv.Perm (Fin N)) (i : ℕ), i ≤ N → ∀ ω : Ω,
      rrInnerIter gradF
        (ProbabilityTheory.polyStepSize ((β * Real.log (Real.sqrt (N : ℝ) * (K : ℝ)) *
          (N : ℝ) ^ (1 - 1 / (2 * θ))) ^ (rrVarro θ)) γ (rrVarro θ) k)
        σ₀ (x k ω) i ∈ D)
    (hβ : 2 * rrOmega θ / rrXiBar θ L μ σ ≤ β)
    (hγ : β * Real.log (Real.sqrt (N : ℝ) * (K : ℝ)) * (N : ℝ) ^ (1 - 1 / (2 * θ)) /
      (rrAlphaBar N θ L A μ σ) ^ (1 / rrVarro θ) ≤ γ)
    (hKγ : 2 * γ ≤ (K : ℝ)) :
    let ωr := rrOmega θ
    let ζbar := rrZetaBar θ L μ σ
    optGap P (TauCeti.finiteSumObj f) (x K) ≤
      4 * ζbar * β ^ ωr *
          (Real.log (Real.sqrt (N : ℝ) * (K : ℝ)) /
            (Real.sqrt (N : ℝ) * ((K : ℝ) + γ))) ^ ωr +
        optGap P (TauCeti.finiteSumObj f) (x 0) *
          (Real.sqrt (N : ℝ) * (K : ℝ)) ^ (-(2 * ωr)) := by
  intro ωr ζbar
  have hK1 : 1 ≤ K := by omega
  have hN : 1 ≤ N := hassm.1
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsqrtN_ge1 : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hN)
  have hsqrtN_pos : 0 < Real.sqrt (N : ℝ) := by positivity
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
  have hK_ge3 : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hNK_ge3 : (3 : ℝ) ≤ Real.sqrt (N : ℝ) * (K : ℝ) := by nlinarith
  have hNK_pos : 0 < Real.sqrt (N : ℝ) * (K : ℝ) := by positivity
  have hlog3_gt1 : 1 < Real.log 3 := by
    rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
    have hm6 : (5 / 6 : ℝ) ≤ Real.exp (-1 / 6 : ℝ) := by
      linarith [Real.add_one_le_exp (-1 / 6 : ℝ)]
    have hp6 : (5 / 6 : ℝ) ^ 6 ≤ (Real.exp (-1 / 6 : ℝ)) ^ 6 :=
      pow_le_pow_left₀ (by norm_num) hm6 6
    rw [← Real.exp_nat_mul, show ((6 : ℕ) : ℝ) * (-1 / 6 : ℝ) = -1 by norm_num] at hp6
    have hprod1 : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
    have hm := mul_le_mul_of_nonneg_left hp6 (Real.exp_pos 1).le
    rw [hprod1] at hm
    have hnum : (5 / 6 : ℝ) ^ 6 * 3 > 1 := by norm_num
    nlinarith
  have hlogNK_gt1 : 1 < Real.log (Real.sqrt (N : ℝ) * (K : ℝ)) :=
    lt_of_lt_of_le hlog3_gt1 (Real.log_le_log (by norm_num) hNK_ge3)
  have hmatch := rr_params_eq_generic (L := L) (σ := σ) hN hPL.1 hPL.2.1
  have hδ_pos : 0 < (N : ℝ) ^ (-1 / (2 * θ)) := Real.rpow_pos_of_pos hNpos _
  have hp_all := pl_params_pos hPL.1 (by norm_num : (1 : ℝ) < 3) hδ_pos (half_pos hPL.2.1)
    (show 0 ≤ L ^ 2 * σ ^ 2 / (2 * (N : ℝ)) by have := hassm.2.1; positivity)
  have hϱ_pos : 0 < rrVarro θ := by rw [hmatch.1]; exact hp_all.1
  have hω_pos : 0 < ωr := by dsimp [ωr]; rw [hmatch.2.1]; exact hp_all.2.1
  have hxi_pos : 0 < rrXi N θ L μ σ := by rw [hmatch.2.2.2]; exact hp_all.2.2.2
  have hζbar_nn : 0 ≤ ζbar := by
    dsimp [ζbar]; rw [rrZetaBar_def]; exact le_trans (by linarith [hPL.1.1]) (le_max_left _ _)
  have hξbar_pos : 0 < rrXiBar θ L μ σ := by
    have hxi_pos' : 0 < rrXi N θ L μ σ := hxi_pos
    rw [rrXi_def, div_pos_iff_of_pos_right (Real.rpow_pos_of_pos hNpos _)] at hxi_pos'
    exact hxi_pos'
  have hβ_pos : 0 < β := lt_of_lt_of_le (div_pos (mul_pos two_pos hω_pos) hξbar_pos) hβ
  obtain ⟨hbar_pos, _, _⟩ := rrAlphaBar_pos_and_relaxation hN hPL.1 hassm.2.1 hassm.2.2.2.1
    hPL.2.1
  let base : ℝ := β * Real.log (Real.sqrt (N : ℝ) * (K : ℝ)) * (N : ℝ) ^ (1 - 1 / (2 * θ))
  let α : ℝ := base ^ rrVarro θ
  have hbase_pos : 0 < base := by dsimp [base]; positivity
  have hα_pos : 0 < α := Real.rpow_pos_of_pos hbase_pos _
  have hγ_pos : 0 < γ :=
    lt_of_lt_of_le (div_pos (mul_pos (mul_pos hβ_pos (lt_trans zero_lt_one hlogNK_gt1))
      (Real.rpow_pos_of_pos hNpos _)) (Real.rpow_pos_of_pos hbar_pos _)) hγ
  have hstep_cond : α / γ ^ rrVarro θ ≤ rrAlphaBar N θ L A μ σ := by
    have hdiv_le : base ≤ (rrAlphaBar N θ L A μ σ) ^ (1 / rrVarro θ) * γ := by
      have hm := (div_le_iff₀ (Real.rpow_pos_of_pos hbar_pos _)).mp hγ
      linarith [show γ * (rrAlphaBar N θ L A μ σ) ^ (1 / rrVarro θ) =
        (rrAlphaBar N θ L A μ σ) ^ (1 / rrVarro θ) * γ by ring]
    have hp1 := Real.rpow_le_rpow hbase_pos.le hdiv_le hϱ_pos.le
    rw [Real.mul_rpow (Real.rpow_nonneg hbar_pos.le _) hγ_pos.le,
      ← Real.rpow_mul hbar_pos.le,
      show (1 / rrVarro θ) * rrVarro θ = 1 by field_simp [hϱ_pos.ne'], Real.rpow_one] at hp1
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hγ_pos _)).mpr hp1
  have hα_cond : (2 * ωr / rrXi N θ L μ σ) ^ rrVarro θ ≤ α := by
    refine Real.rpow_le_rpow (div_nonneg (mul_nonneg zero_le_two hω_pos.le) hxi_pos.le) ?_
      hϱ_pos.le
    rw [rrXi_def, div_div_eq_mul_div]
    calc 2 * ωr * (N : ℝ) ^ (1 - 1 / (2 * θ)) / rrXiBar θ L μ σ
        = (2 * ωr / rrXiBar θ L μ σ) * (N : ℝ) ^ (1 - 1 / (2 * θ)) := by ring
      _ ≤ β * (N : ℝ) ^ (1 - 1 / (2 * θ)) :=
          mul_le_mul_of_nonneg_right hβ (Real.rpow_nonneg hNpos.le _)
      _ ≤ β * Real.log (Real.sqrt (N : ℝ) * (K : ℝ)) * (N : ℝ) ^ (1 - 1 / (2 * θ)) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (le_mul_of_one_le_left (Real.rpow_nonneg hNpos.le _) hlogNK_gt1.le) hβ_pos.le
  have hrate := rr_poly_critical_rate P hK1 htraj hassm hPL hD_inner hα_pos hγ_pos hstep_cond
    hα_cond
  dsimp only at hrate
  have hθ_ne : θ ≠ 0 := by linarith [hPL.1.1]
  have h3θ_ne : 3 * θ - 1 ≠ 0 := by linarith [hPL.1.1]
  have h2θ_ne : 2 * θ ≠ 0 := by linarith [hPL.1.1]
  have hexp_om : rrVarro θ * (1 / θ) = ωr := by
    dsimp [ωr]; rw [rrVarro_def, rrOmega_def]; field_simp [hθ_ne, h3θ_ne]
  have hN_exp : (1 - 1 / (2 * θ)) * ωr - 1 / (2 * θ) = -(ωr / 2) := by
    dsimp [ωr]; rw [rrOmega_def]
    apply mul_left_cancel₀ h2θ_ne
    apply mul_left_cancel₀ h3θ_ne
    field_simp [h2θ_ne, h3θ_ne, hθ_ne]; ring
  have hlead_eq : 4 * rrZeta N θ L μ σ * α ^ (1 / θ) * ((K : ℝ) + γ) ^ (-ωr) =
      4 * ζbar * β ^ ωr *
        (Real.log (Real.sqrt (N : ℝ) * (K : ℝ)) /
          (Real.sqrt (N : ℝ) * ((K : ℝ) + γ))) ^ ωr := by
    have hα_pow : α ^ (1 / θ) =
        (β * Real.log (Real.sqrt (N : ℝ) * (K : ℝ))) ^ ωr *
          (N : ℝ) ^ ((1 - 1 / (2 * θ)) * ωr) := by
      dsimp [α, base]
      rw [← Real.rpow_mul hbase_pos.le, hexp_om,
        Real.mul_rpow (by positivity) (Real.rpow_nonneg hNpos.le _),
        ← Real.rpow_mul hNpos.le]
    rw [rrZeta_def, hα_pow]
    have hN_comb : (N : ℝ) ^ (-1 / (2 * θ)) * (N : ℝ) ^ ((1 - 1 / (2 * θ)) * ωr) =
        (Real.sqrt (N : ℝ)) ^ (-ωr) := by
      rw [← Real.rpow_add hNpos, show -1 / (2 * θ) + (1 - 1 / (2 * θ)) * ωr =
        (1 - 1 / (2 * θ)) * ωr - 1 / (2 * θ) by ring, hN_exp, Real.sqrt_eq_rpow,
        ← Real.rpow_mul hNpos.le]
      congr 1; ring
    have hdiv_pow : (Real.log (Real.sqrt (N : ℝ) * (K : ℝ)) /
        (Real.sqrt (N : ℝ) * ((K : ℝ) + γ))) ^ ωr =
        (Real.log (Real.sqrt (N : ℝ) * (K : ℝ))) ^ ωr *
          (Real.sqrt (N : ℝ)) ^ (-ωr) * ((K : ℝ) + γ) ^ (-ωr) := by
      rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (inv_nonneg.mpr (by positivity)),
        Real.inv_rpow (by positivity), Real.mul_rpow hsqrtN_pos.le (by positivity),
        mul_inv, ← Real.rpow_neg hsqrtN_pos.le, ← Real.rpow_neg (by positivity)]
      ring
    rw [hdiv_pow, Real.mul_rpow hβ_pos.le (by positivity)]
    calc 4 * ((N : ℝ) ^ (-1 / (2 * θ)) * ζbar) *
          ((β ^ ωr * (Real.log (Real.sqrt (N : ℝ) * (K : ℝ))) ^ ωr) *
            (N : ℝ) ^ ((1 - 1 / (2 * θ)) * ωr)) * ((K : ℝ) + γ) ^ (-ωr)
        = 4 * ζbar * β ^ ωr * (Real.log (Real.sqrt (N : ℝ) * (K : ℝ))) ^ ωr *
            ((N : ℝ) ^ (-1 / (2 * θ)) * (N : ℝ) ^ ((1 - 1 / (2 * θ)) * ωr)) *
            ((K : ℝ) + γ) ^ (-ωr) := by ring
      _ = _ := by rw [hN_comb]; ring
  have htr_le : (γ⁻¹ * ((K : ℝ) + γ)) ^ (-(rrXi N θ L μ σ * α ^ (1 / rrVarro θ))) ≤
      (Real.sqrt (N : ℝ) * (K : ℝ)) ^ (-(2 * ωr)) := by
    have hα_root : α ^ (1 / rrVarro θ) = base := by
      dsimp [α]
      rw [← Real.rpow_mul hbase_pos.le,
        show rrVarro θ * (1 / rrVarro θ) = 1 by field_simp [hϱ_pos.ne'], Real.rpow_one]
    have hxi_base : rrXi N θ L μ σ * α ^ (1 / rrVarro θ) =
        rrXiBar θ L μ σ * β * Real.log (Real.sqrt (N : ℝ) * (K : ℝ)) := by
      rw [hα_root, rrXi_def]
      dsimp [base]
      have hNpow_ne : (N : ℝ) ^ (1 - 1 / (2 * θ)) ≠ 0 := (Real.rpow_pos_of_pos hNpos _).ne'
      field_simp [hNpow_ne]
    rw [hxi_base]
    have hKγ_ge3 : 3 ≤ γ⁻¹ * ((K : ℝ) + γ) := by
      rw [le_inv_mul_iff₀ hγ_pos]
      linarith
    have hlogKγ_gt1 : 1 ≤ Real.log (γ⁻¹ * ((K : ℝ) + γ)) :=
      (hlog3_gt1.le).trans (Real.log_le_log (by norm_num) hKγ_ge3)
    have hprod_le : 2 * ωr * Real.log (Real.sqrt (N : ℝ) * (K : ℝ)) ≤
        (rrXiBar θ L μ σ * β * Real.log (Real.sqrt (N : ℝ) * (K : ℝ))) *
          Real.log (γ⁻¹ * ((K : ℝ) + γ)) := by
      have h1 : 2 * ωr ≤ rrXiBar θ L μ σ * β := by
        have hm := mul_le_mul_of_nonneg_left hβ hξbar_pos.le
        rwa [mul_div_cancel₀ _ hξbar_pos.ne'] at hm
      have h2 : 2 * ωr * Real.log (Real.sqrt (N : ℝ) * (K : ℝ)) ≤
          rrXiBar θ L μ σ * β * Real.log (Real.sqrt (N : ℝ) * (K : ℝ)) :=
        mul_le_mul_of_nonneg_right h1 (by linarith)
      have h3 : rrXiBar θ L μ σ * β * Real.log (Real.sqrt (N : ℝ) * (K : ℝ)) ≤
          (rrXiBar θ L μ σ * β * Real.log (Real.sqrt (N : ℝ) * (K : ℝ))) *
            Real.log (γ⁻¹ * ((K : ℝ) + γ)) :=
        le_mul_of_one_le_right (by positivity) hlogKγ_gt1
      exact h2.trans h3
    rw [Real.rpow_def_of_pos (by positivity : 0 < γ⁻¹ * ((K : ℝ) + γ)),
      Real.rpow_def_of_pos hNK_pos, Real.exp_le_exp]
    linarith
  have hy0_nn : 0 ≤ optGap P (TauCeti.finiteSumObj f) (x 0) := optGap_nonneg P hPL.2.2.1 (x 0)
  have hm := mul_le_mul_of_nonneg_left htr_le hy0_nn
  rw [hlead_eq] at hrate
  linarith

/-- Supercritical polynomial Random Reshuffling rate (`θ ∈ (1 / 2, 1]`, `rrVarro θ < p < 1`). -/
theorem rr_poly_supercritical_rate {Ω E : Type*} {m : MeasurableSpace Ω} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] {D : Set E} {N K : ℕ} (hK : 1 ≤ K)
    {L A σ θ μ α γ p : ℝ} {f : Fin N → E → ℝ} {gradF : Fin N → E → E}
    {π : ℕ → Ω → Equiv.Perm (Fin N)} {x : ℕ → Ω → E}
    (htraj : IsRRTrajectory K gradF (ProbabilityTheory.polyStepSize α γ p) π x)
    (hassm : RRAssumptionsOn D P K L A σ f gradF π x)
    (hPL : SatisfiesThetaPLOn D θ μ (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad gradF))
    (hD_inner : ∀ k < K, ∀ (σ₀ : Equiv.Perm (Fin N)) (i : ℕ), i ≤ N → ∀ ω : Ω,
      rrInnerIter gradF (ProbabilityTheory.polyStepSize α γ p k) σ₀ (x k ω) i ∈ D)
    (hθ_gt : 1 / 2 < θ) (hα : 0 < α) (hγ : 0 < γ)
    (hp_gt : rrVarro θ < p) (hp_lt : p < 1)
    (hstep_le : α / γ ^ p ≤ 1 / (2 * L))
    (hα_cond : 4 * polyRRRateW θ p / (θ * μ) ≤ α)
    (hγ_cond1 : (α ^ 2 * (A * L ^ 2 / ((N : ℝ) * θ * μ))) ^ (1 / (3 * p - 1)) ≤ γ)
    (hγ_cond2 : (α ^ 2 * (L ^ 2 * σ ^ 2 / ((N : ℝ) * μ))) ^
      (1 / (3 * p - polyRRRateW θ p - 1)) ≤ γ)
    (hγ_cond3 : α * θ * μ / 2 ≤ γ) :
    optGap P (TauCeti.finiteSumObj f) (x K) ≤
      4 * ((K : ℝ) + γ) ^ (-(polyRRRateW θ p)) +
        optGap P (TauCeti.finiteSumObj f) (x 0) * (γ⁻¹ * ((K : ℝ) + γ)) ^ (-(θ * (μ / 2) * α)) := by
  have hN : 1 ≤ N := hassm.1
  have hmatch := rr_params_eq_generic (L := L) (σ := σ) hN hPL.1 hPL.2.1
  have hp_pos : 0 < p := lt_trans (by
    rw [rrVarro_def]
    exact div_pos (by linarith [hPL.1.1]) (by linarith [hPL.1.1])) hp_gt
  have hw_eq : polyRRRateW θ p = polyRateU₃ θ p := by
    rw [polyRRRateW_def, ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hp_gt h).elim, polyRateU₃_def]
  rw [hw_eq] at hα_cond hγ_cond2 ⊢
  have hrec := rr_poly_step_aux P htraj hassm hPL hD_inner hα hγ hp_pos.le hstep_le
  have hα_cond' : 2 * polyRateU₃ θ p / (θ * (μ / 2)) ≤ α := by
    have heq : 2 * polyRateU₃ θ p / (θ * (μ / 2)) = 4 * polyRateU₃ θ p / (θ * μ) := by ring
    rwa [heq]
  have hγ_cond1' : (α ^ (3 - 1 : ℝ) * (A * L ^ 2 / (2 * (N : ℝ))) / (θ * (μ / 2))) ^
      (1 / (3 * p - 1)) ≤ γ := by
    have hlhs : α ^ (3 - 1 : ℝ) * (A * L ^ 2 / (2 * (N : ℝ))) / (θ * (μ / 2)) =
        α ^ 2 * (A * L ^ 2 / ((N : ℝ) * θ * μ)) := by
      rw [show (3 - 1 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]; ring
    rwa [hlhs]
  have hγ_cond2' : (α ^ (3 - 1 : ℝ) * (L ^ 2 * σ ^ 2 / (2 * (N : ℝ))) / (μ / 2)) ^
      (1 / (3 * p - polyRateU₃ θ p - 1)) ≤ γ := by
    have hlhs : α ^ (3 - 1 : ℝ) * (L ^ 2 * σ ^ 2 / (2 * (N : ℝ))) / (μ / 2) =
        α ^ 2 * (L ^ 2 * σ ^ 2 / ((N : ℝ) * μ)) := by
      rw [show (3 - 1 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]; ring
    rwa [hlhs]
  have hgen := pl_poly_recursion_supercritical (K - 1) hθ_gt hPL.1.2 (by norm_num : (1 : ℝ) < 3)
    (show 0 ≤ A * L ^ 2 / (2 * (N : ℝ)) by
      have := hassm.2.1; have := hassm.2.2.2.1; positivity)
    (half_pos hPL.2.1)
    (show 0 ≤ L ^ 2 * σ ^ 2 / (2 * (N : ℝ)) by have := hassm.2.1; positivity)
    hα hγ (by rwa [← hmatch.1]) hp_lt hα_cond' hγ_cond1' hγ_cond2'
    (by linarith)
    (fun i _ ↦ optGap_nonneg P hPL.2.2.1 (x i))
    (fun i hi ↦ hrec i (by omega))
  dsimp only at hgen
  have hK1 : ((K - 1 : ℕ) : ℝ) + 1 = (K : ℝ) := by
    rw [Nat.cast_sub hK, Nat.cast_one]; ring
  rwa [show K - 1 + 1 = K by omega, hK1, show α * θ * (μ / 2) = θ * (μ / 2) * α by ring] at hgen

/-- Harmonic (`p = 1`) polynomial Random Reshuffling rate (`θ ∈ (1 / 2, 1]`; note that
`θ = 1 / 2, p = 1` satisfies `p = rrVarro (1 / 2)` and is covered by `rr_poly_critical_rate` and
`rr_poly_tuned_rate`): for fixed `N ≥ 1`, `α ≥ 4 / (θ * (2 * θ - 1) * μ)`, there exists `γ₀`
(depending on `(α, θ, L, A, μ, σ, N)`) such that for all `γ ≥ max γ₀ (2 * L * α)` and `K ≥ 1`,
`optGap P (TauCeti.finiteSumObj f) (x K) ≤ 4 * (log (K + γ)) ^ (-1 / (2 * θ - 1))`
`  + optGap P (TauCeti.finiteSumObj f) (x 0) * (log (K + γ) / log γ) ^ (-α * θ * (μ / 2))`. -/
theorem rr_poly_harmonic_rate {N : ℕ} {L A σ θ μ α : ℝ}
    (hθ_gt : 1 / 2 < θ) (hθ_le : θ ≤ 1)
    (hL : 0 < L) (hA : 0 ≤ A) (hμ : 0 < μ)
    (hα_cond : 4 / (θ * (2 * θ - 1) * μ) ≤ α) :
    ∃ γ₀ : ℝ, 1 < γ₀ ∧ ∀ {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
      [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
      (P : Measure Ω) [IsProbabilityMeasure P] {D : Set E} {K : ℕ} {γ : ℝ}
      {f : Fin N → E → ℝ} {gradF : Fin N → E → E}
      {π : ℕ → Ω → Equiv.Perm (Fin N)} {x : ℕ → Ω → E},
      1 ≤ K →
      max γ₀ (2 * L * α) ≤ γ →
      IsRRTrajectory K gradF (ProbabilityTheory.polyStepSize α γ 1) π x →
      RRAssumptionsOn D P K L A σ f gradF π x →
      SatisfiesThetaPLOn D θ μ (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad gradF) →
      (∀ k < K, ∀ (σ₀ : Equiv.Perm (Fin N)) (i : ℕ), i ≤ N → ∀ ω : Ω,
        rrInnerIter gradF (ProbabilityTheory.polyStepSize α γ 1 k) σ₀ (x k ω) i ∈ D) →
      optGap P (TauCeti.finiteSumObj f) (x K) ≤
        4 * (Real.log ((K : ℝ) + γ)) ^ (-1 / (2 * θ - 1)) +
          optGap P (TauCeti.finiteSumObj f) (x 0) *
            (Real.log ((K : ℝ) + γ) / Real.log γ) ^ (-(α * θ * (μ / 2))) := by
  have hθ_pos : 0 < θ := by linarith
  have h2θ1_pos : 0 < 2 * θ - 1 := by linarith
  have hα_pos : 0 < α :=
    lt_of_lt_of_le (div_pos (by norm_num) (mul_pos (mul_pos hθ_pos h2θ1_pos) hμ)) hα_cond
  have hα_cond' : 2 / (θ * (2 * θ - 1) * (μ / 2)) ≤ α := by
    have heq : 2 / (θ * (2 * θ - 1) * (μ / 2)) = 4 / (θ * (2 * θ - 1) * μ) := by
      field_simp [hθ_pos.ne', h2θ1_pos.ne', hμ.ne']; ring
    rwa [heq]
  obtain ⟨γ₀, hγ₀_gt1, hharm⟩ := pl_poly_recursion_harmonic
    hθ_gt hθ_le (by norm_num : (1 : ℝ) < 3)
    (show 0 ≤ A * L ^ 2 / (2 * (N : ℝ)) by positivity) (half_pos hμ)
    (show 0 ≤ L ^ 2 * σ ^ 2 / (2 * (N : ℝ)) by positivity) hα_cond'
  refine ⟨γ₀, hγ₀_gt1, @fun Ω E _ _ _ _ _ P _ D K γ f gradF π x hK hγ htraj hassm hPL
    hD_inner ↦ ?_⟩
  have hγ₀_le : γ₀ ≤ γ := (le_max_left _ _).trans hγ
  have hγ_pos : 0 < γ := lt_of_lt_of_le (lt_trans zero_lt_one hγ₀_gt1) hγ₀_le
  have hstep_le : α / γ ^ (1 : ℝ) ≤ 1 / (2 * L) := by
    have hLα : 2 * L * α ≤ γ := (le_max_right _ _).trans hγ
    rw [Real.rpow_one, div_le_div_iff₀ hγ_pos (by positivity), one_mul]
    linarith
  have hrec := rr_poly_step_aux P htraj hassm hPL hD_inner hα_pos hγ_pos zero_le_one hstep_le
  have hbound := hharm (y := fun i ↦ optGap P (TauCeti.finiteSumObj f) (x i)) hγ₀_le (K - 1)
    (fun i _ ↦ optGap_nonneg P hPL.2.2.1 (x i))
    (fun i hi ↦ hrec i (by omega))
  have hK1 : ((K - 1 : ℕ) : ℝ) + 1 = (K : ℝ) := by
    rw [Nat.cast_sub hK, Nat.cast_one]; ring
  rwa [show K - 1 + 1 = K by omega, hK1] at hbound

/-! ### Noise-Adaptivity Step-Size Sum Estimates (Section 3.6.2) -/

/-- Cumulative step-size two-sided and lower estimates comparing constant, polynomial, cosine,
and exponential schedules (`sec:noise-adaptivity` / `proof:noise-free` / Table `table:sum-op-step`):
- Constant `α_k = α`: `∑_{k < K} α = α * K`.
- Polynomial `α_k = α / (k + γ)^p` (`0 < p < 1`, `0 < γ`):
  `α * ((K + γ)^{1 - p} - γ^{1 - p}) / (1 - p) ≤ ∑_{k < K} α_k` and
  `∑_{k < K} α_k ≤ α * γ^{-p} + α * ((K + γ)^{1 - p} - γ^{1 - p}) / (1 - p)`.
- Cosine `α_k = cosStep K α p k`:
  `α * K / (2 ^ max 1 p) ≤ ∑_{k < K} α_k` and `∑_{k < K} α_k ≤ α * K`.
- Exponential `α_k = expStep K α β p k` (`0 < β < K`, `0 < p`):
  `α * (1 - (β / K)^p) * K / (p * log (K / β)) ≤ ∑_{k < K} α_k`. -/
theorem noise_adaptivity_step_sum_bounds {K : ℕ} (hK : 1 ≤ K) {α γ β p : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hp0 : 0 < p) (hp1 : p < 1) (hβ0 : 0 < β) (hβK : β < (K : ℝ)) :
    (∑ _k ∈ Finset.range K, α = α * (K : ℝ)) ∧
      (α * (((K : ℝ) + γ) ^ (1 - p) - γ ^ (1 - p)) / (1 - p) ≤
          ∑ k ∈ Finset.range K, ProbabilityTheory.polyStepSize α γ p k ∧
        ∑ k ∈ Finset.range K, ProbabilityTheory.polyStepSize α γ p k ≤
          α * γ ^ (-p) + α * (((K : ℝ) + γ) ^ (1 - p) - γ ^ (1 - p)) / (1 - p)) ∧
      (α * (K : ℝ) / (2 : ℝ) ^ max (1 : ℝ) p ≤ ∑ k ∈ Finset.range K, cosStep K α p k ∧
        ∑ k ∈ Finset.range K, cosStep K α p k ≤ α * (K : ℝ)) ∧
      (α * (1 - (β / (K : ℝ)) ^ p) * (K : ℝ) / (p * Real.log ((K : ℝ) / β)) ≤
        ∑ k ∈ Finset.range K, expStep K α β p k) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  refine ⟨by simp [Finset.sum_const, nsmul_eq_mul, mul_comm], ?_, ?_, ?_⟩
  · let f : ℝ → ℝ := fun z ↦ α * (z + γ) ^ (-p)
    have hf_cont : ContinuousOn f (Set.Ici 0) :=
      continuousOn_const.mul (ContinuousOn.rpow_const (continuousOn_id.add continuousOn_const)
        fun z hz ↦ Or.inl (by have : 0 ≤ z := hz; linarith))
    have hf_anti : AntitoneOn f (Set.Ici 0) := fun x hx y _ hxy ↦
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by have : 0 ≤ x := hx; linarith) (by linarith) (by linarith))
        hα.le
    have hint_all := integral_test_range hf_cont hf_anti le_rfl (K - 1)
    have hint := hint_all.1
    have hint_up := hint_all.2
    have hK1 : ((K - 1 : ℕ) : ℝ) + 1 = (K : ℝ) := by
      rw [Nat.cast_sub hK, Nat.cast_one]; ring
    have hKsub : K - 1 + 1 = K := by omega
    rw [hKsub, hK1] at hint
    rw [hKsub] at hint_up
    have h1p_pos : 0 < 1 - p := sub_pos.mpr hp1
    have hftc_of_nonneg : ∀ b : ℝ, 0 ≤ b →
        ∫ z in (0 : ℝ)..b, f z = α * ((b + γ) ^ (1 - p) - γ ^ (1 - p)) / (1 - p) := by
      intro b hb
      have hdF : ∀ z ∈ Set.uIcc (0 : ℝ) b,
          HasDerivAt (fun w : ℝ ↦ α * (w + γ) ^ (1 - p) / (1 - p)) (f z) z := by
        intro z hz
        rw [Set.uIcc_of_le hb] at hz
        have hz_pos : 0 < z + γ := by linarith [hz.1]
        have hdp : HasDerivAt (fun w : ℝ ↦ (w + γ) ^ (1 - p))
            ((1 - p) * (z + γ) ^ (-p)) z := by
          have hd0 : HasDerivAt (fun u : ℝ ↦ u ^ (1 - p))
              ((1 - p) * (z + γ) ^ (1 - p - 1)) (z + γ) :=
            Real.hasDerivAt_rpow_const (Or.inl hz_pos.ne')
          have hd1 := hd0.comp z ((hasDerivAt_id z).add_const γ)
          refine hd1.congr_deriv ?_
          rw [mul_one, show 1 - p - 1 = -p by ring]
        have hd := (hdp.const_mul α).div_const (1 - p)
        refine hd.congr_deriv ?_
        dsimp [f]
        have h1p_ne : 1 - p ≠ 0 := h1p_pos.ne'
        field_simp [h1p_ne]
      have hintF : IntervalIntegrable f MeasureTheory.volume (0 : ℝ) b :=
        (hf_cont.mono (by rw [Set.uIcc_of_le hb]; exact fun z hz ↦ hz.1)).intervalIntegrable
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdF hintF]
      simp [mul_sub, div_eq_mul_inv]
      ring
    have hftc := hftc_of_nonneg (K : ℝ) (by positivity)
    have hftc_up := hftc_of_nonneg ((K - 1 : ℕ) : ℝ) (Nat.cast_nonneg _)
    have hKm1_le : ((K - 1 : ℕ) : ℝ) + γ ≤ (K : ℝ) + γ := by
      rw [Nat.cast_sub hK, Nat.cast_one]; linarith
    have hrpow_le : (((K - 1 : ℕ) : ℝ) + γ) ^ (1 - p) ≤ ((K : ℝ) + γ) ^ (1 - p) :=
      Real.rpow_le_rpow (by positivity) hKm1_le h1p_pos.le
    have hint_up_bd : ∫ z in (0 : ℝ)..((K - 1 : ℕ) : ℝ), f z ≤
        α * (((K : ℝ) + γ) ^ (1 - p) - γ ^ (1 - p)) / (1 - p) := by
      rw [hftc_up]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sub_le_sub_right hrpow_le _) hα.le) h1p_pos.le
    have hf0 : f 0 = α * γ ^ (-p) := by dsimp [f]; rw [zero_add]
    have hsum_eq : ∑ k ∈ Finset.range K, ProbabilityTheory.polyStepSize α γ p k =
        ∑ k ∈ Finset.range K, f (k : ℝ) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp [f]
      rw [ProbabilityTheory.polyStepSize_apply, div_eq_mul_inv, Real.rpow_neg (by positivity)]
    exact ⟨by linarith [hftc, hsum_eq], by linarith [hint_up, hint_up_bd, hf0, hsum_eq]⟩
  · have hsum_cos := tech_sum_half_one_add_cos_rpow_ge hK hp0
    have hsum_eq : ∑ k ∈ Finset.range K, cosStep K α p k =
        α * ∑ k ∈ Finset.range K, ((1 + Real.cos ((k : ℝ) * Real.pi / (K : ℝ))) / 2) ^ p := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [cosStep_def]
    have hsum_cos_le :
        ∑ k ∈ Finset.range K, ((1 + Real.cos ((k : ℝ) * Real.pi / (K : ℝ))) / 2) ^ p ≤
          (K : ℝ) := by
      calc ∑ k ∈ Finset.range K, ((1 + Real.cos ((k : ℝ) * Real.pi / (K : ℝ))) / 2) ^ p
          ≤ ∑ _k ∈ Finset.range K, (1 : ℝ) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            exact Real.rpow_le_one
              (div_nonneg (by linarith [Real.neg_one_le_cos ((k : ℝ) * Real.pi / (K : ℝ))])
                zero_le_two)
              (div_le_one_of_le₀
                (by linarith [Real.cos_le_one ((k : ℝ) * Real.pi / (K : ℝ))]) zero_le_two)
              hp0.le
        _ = (K : ℝ) := by simp
    rw [hsum_eq]
    have hm := mul_le_mul_of_nonneg_left hsum_cos hα.le
    have hm_up := mul_le_mul_of_nonneg_left hsum_cos_le hα.le
    exact ⟨by linarith [show α * ((K : ℝ) / (2 : ℝ) ^ max (1 : ℝ) p) =
      α * (K : ℝ) / (2 : ℝ) ^ max (1 : ℝ) p by ring], hm_up⟩
  · let γ₀ : ℝ := (β / (K : ℝ)) ^ (p / (K : ℝ))
    have hγ₀_pos : 0 < γ₀ := Real.rpow_pos_of_pos (div_pos hβ0 hKpos) _
    have hγ₀_lt1 : γ₀ < 1 :=
      Real.rpow_lt_one (div_nonneg hβ0.le hKpos.le) ((div_lt_one hKpos).mpr hβK) (by positivity)
    have hlog_eq : Real.log γ₀ = -(p / (K : ℝ) * Real.log ((K : ℝ) / β)) := by
      dsimp [γ₀]
      rw [Real.log_rpow (div_pos hβ0 hKpos), Real.log_div hβ0.ne' hKpos.ne',
        Real.log_div hKpos.ne' hβ0.ne']
      ring
    have hsum_eq : ∑ k ∈ Finset.range K, expStep K α β p k =
        α * ∑ k ∈ Finset.range K, γ₀ ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [expStep_def]
    have hgeom : ∑ k ∈ Finset.range K, γ₀ ^ k = (1 - (β / (K : ℝ)) ^ p) / (1 - γ₀) := by
      rw [geom_sum_eq hγ₀_lt1.ne]
      have hpowK : γ₀ ^ K = (β / (K : ℝ)) ^ p := by
        dsimp [γ₀]
        rw [← Real.rpow_natCast _ K, ← Real.rpow_mul (div_nonneg hβ0.le hKpos.le)]
        congr 1; field_simp [hKpos.ne']
      rw [hpowK, ← neg_div_neg_eq]; ring
    have h1_sub_le : 1 - γ₀ ≤ p * Real.log ((K : ℝ) / β) / (K : ℝ) := by
      have hlog := Real.log_le_sub_one_of_pos hγ₀_pos
      rw [hlog_eq] at hlog
      have hmul_eq : p / (K : ℝ) * Real.log ((K : ℝ) / β) =
          p * Real.log ((K : ℝ) / β) / (K : ℝ) := by ring
      linarith [hmul_eq]
    have hlogK_pos : 0 < Real.log ((K : ℝ) / β) := Real.log_pos ((one_lt_div hβ0).mpr hβK)
    have hnum_nn : 0 ≤ 1 - (β / (K : ℝ)) ^ p := by
      have : (β / (K : ℝ)) ^ p ≤ 1 :=
        Real.rpow_le_one (div_nonneg hβ0.le hKpos.le) ((div_le_one hKpos).mpr hβK.le) hp0.le
      linarith
    have hgeom_ge : (1 - (β / (K : ℝ)) ^ p) * (K : ℝ) / (p * Real.log ((K : ℝ) / β)) ≤
        ∑ k ∈ Finset.range K, γ₀ ^ k := by
      rw [hgeom, div_le_div_iff₀ (by positivity) (sub_pos.mpr hγ₀_lt1)]
      calc (1 - (β / (K : ℝ)) ^ p) * (K : ℝ) * (1 - γ₀)
          ≤ (1 - (β / (K : ℝ)) ^ p) * (K : ℝ) * (p * Real.log ((K : ℝ) / β) / (K : ℝ)) :=
            mul_le_mul_of_nonneg_left h1_sub_le (mul_nonneg hnum_nn hKpos.le)
        _ = (1 - (β / (K : ℝ)) ^ p) * (p * Real.log ((K : ℝ) / β)) := by
            field_simp [hKpos.ne']
    rw [hsum_eq]
    have hm := mul_le_mul_of_nonneg_left hgeom_ge hα.le
    linarith [show α * ((1 - (β / (K : ℝ)) ^ p) * (K : ℝ) / (p * Real.log ((K : ℝ) / β))) =
      α * (1 - (β / (K : ℝ)) ^ p) * (K : ℝ) / (p * Real.log ((K : ℝ) / β)) by ring]

/-- Harmonic (`p = 1`) polynomial cumulative step-size two-sided estimate: for `1 ≤ K`, `0 < α`,
`0 < γ`,
`α * (log (K + γ) - log γ) ≤ ∑ k ∈ range K, polyStepSize α γ 1 k` and
`∑ k ∈ range K, polyStepSize α γ 1 k ≤ α * γ⁻¹ + α * (log (K + γ) - log γ)`. -/
theorem noise_adaptivity_poly_harmonic_sum_bounds {K : ℕ} (hK : 1 ≤ K) {α γ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) :
    α * (Real.log ((K : ℝ) + γ) - Real.log γ) ≤
        ∑ k ∈ Finset.range K, ProbabilityTheory.polyStepSize α γ 1 k ∧
      ∑ k ∈ Finset.range K, ProbabilityTheory.polyStepSize α γ 1 k ≤
        α * γ⁻¹ + α * (Real.log ((K : ℝ) + γ) - Real.log γ) := by
  let f : ℝ → ℝ := fun z ↦ α * (z + γ)⁻¹
  have hf_cont : ContinuousOn f (Set.Ici 0) :=
    continuousOn_const.mul (ContinuousOn.inv₀ (continuousOn_id.add continuousOn_const)
      fun z hz ↦ (show 0 < z + γ by have : 0 ≤ z := hz; linarith).ne')
  have hf_anti : AntitoneOn f (Set.Ici 0) := fun x hx y _ hxy ↦
    mul_le_mul_of_nonneg_left
      ((inv_le_inv₀ (by have : 0 ≤ x := hx; linarith) (by have : 0 ≤ x := hx; linarith)).mpr
        (by linarith))
      hα.le
  have hint_all := integral_test_range hf_cont hf_anti le_rfl (K - 1)
  have hint := hint_all.1
  have hint_up := hint_all.2
  have hK1 : ((K - 1 : ℕ) : ℝ) + 1 = (K : ℝ) := by
    rw [Nat.cast_sub hK, Nat.cast_one]; ring
  have hKsub : K - 1 + 1 = K := by omega
  rw [hKsub, hK1] at hint
  rw [hKsub] at hint_up
  have hftc_of_nonneg : ∀ b : ℝ, 0 ≤ b →
      ∫ z in (0 : ℝ)..b, f z = α * (Real.log (b + γ) - Real.log γ) := by
    intro b hb
    have hdF : ∀ z ∈ Set.uIcc (0 : ℝ) b,
        HasDerivAt (fun w : ℝ ↦ α * Real.log (w + γ)) (f z) z := by
      intro z hz
      rw [Set.uIcc_of_le hb] at hz
      have hz_pos : 0 < z + γ := by linarith [hz.1]
      have hdl := (((hasDerivAt_id z).add_const γ).log hz_pos.ne').const_mul α
      refine hdl.congr_deriv ?_
      dsimp [f]
      ring
    have hintF : IntervalIntegrable f MeasureTheory.volume (0 : ℝ) b :=
      (hf_cont.mono (by rw [Set.uIcc_of_le hb]; exact fun z hz ↦ hz.1)).intervalIntegrable
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdF hintF]
    simp [mul_sub]
  have hftc := hftc_of_nonneg (K : ℝ) (by positivity)
  have hftc_up := hftc_of_nonneg ((K - 1 : ℕ) : ℝ) (Nat.cast_nonneg _)
  have hKm1_le : ((K - 1 : ℕ) : ℝ) + γ ≤ (K : ℝ) + γ := by
    rw [Nat.cast_sub hK, Nat.cast_one]; linarith
  have hlog_le : Real.log (((K - 1 : ℕ) : ℝ) + γ) ≤ Real.log ((K : ℝ) + γ) :=
    Real.log_le_log (by positivity) hKm1_le
  have hint_up_bd : ∫ z in (0 : ℝ)..((K - 1 : ℕ) : ℝ), f z ≤
      α * (Real.log ((K : ℝ) + γ) - Real.log γ) := by
    rw [hftc_up]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right hlog_le _) hα.le
  have hf0 : f 0 = α * γ⁻¹ := by dsimp [f]; rw [zero_add]
  have hsum_eq : ∑ k ∈ Finset.range K, ProbabilityTheory.polyStepSize α γ 1 k =
      ∑ k ∈ Finset.range K, f (k : ℝ) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [f]
    rw [ProbabilityTheory.polyStepSize_apply, Real.rpow_one, div_eq_mul_inv]
  exact ⟨by linarith [hftc, hsum_eq], by linarith [hint_up, hint_up_bd, hf0, hsum_eq]⟩

end Papers.arxiv_2406_05637

end
