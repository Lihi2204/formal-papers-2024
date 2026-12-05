module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Kucharski, "Dimension-free estimates
   for positivity-preserving Riesz transforms related to Schr\"odinger operators with certain
   potentials", arXiv:2405.01415, https://arxiv.org/abs/2405.01415 (DOI:
   https://doi.org/10.4064/sm250507-8-1, Studia Mathematica). Original paper copyright (c)
   2026 Maciej Kucharski, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2405_01415.Definitions

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Brownian Time-Reversal Symmetry and $L^1$–$L^\infty$ Duality for Riesz Transforms

This module formalizes the $L^1$–$L^\infty$ duality reduction for the positivity-preserving Riesz
transform $R_V^a$ from Section 5 of Maciej Kucharski, *Dimension-free estimates for
positivity-preserving Riesz transforms related to Schrödinger operators with certain potentials*
(`arXiv:2405.01415`), proved entirely under standard Lean axioms:

1. **Brownian time-reversal invariance**: `timeReversedBM` on `Fin 2 → ℕ → C(unitInterval, ℝ)`
   with `piGluedWienerMeasure (Fin 2)` satisfies `IsBrownianReal`, and lifts to an independent
   `d`-dimensional Brownian motion `piTimeReversedBM` on `piTimeReversedMeasure d`.
2. **Extended-nonnegative Feynman–Kac kernel and symmetry**: `schrodingerSemigroupENN` satisfies
   `lintegral_mul_schrodingerSemigroupENN_symm` for all measurable `f g : ℝ^d → ℝ≥0∞` and `0 ≤ t`.
3. **Gaussian density domination and `L¹` / potential integrability**:
   `lintegral_displaced_piGluedWienerProcess_le` dominates displaced Brownian expectations by
   `(2 π t)^{-d/2}` times Lebesgue measure, yielding `integrable_schrodingerSemigroup_of_memLp`,
   `schrodingerSemigroup_eq_mk`, and `integrable_schrodingerSemigroup_totalPotential_rpow`.
4. **Measurability and $L^1$ duality reduction**: `aestronglyMeasurable_rieszTransform`,
   `adjointRieszPotentialENN`, `eLpNorm_rieszTransform_le_of_adjointENN_le`,
   `adjointRieszPotentialENN_eq_ofReal_adjointRieszPotential`, and
   `eLpNorm_rieszTransform_le_of_adjoint_le` (with `MemLp` and Bochner integral bounds).

## Main declarations

* `Papers.«arxiv-2405.01415».timeReversedBM`,
  `Papers.«arxiv-2405.01415».continuous_timeReversedBM`,
  `Papers.«arxiv-2405.01415».isGaussianProcess_timeReversedBM`,
  `Papers.«arxiv-2405.01415».isBrownianReal_timeReversedBM`,
  `Papers.«arxiv-2405.01415».piTimeReversedMeasure`,
  `Papers.«arxiv-2405.01415».piTimeReversedBM`,
  `Papers.«arxiv-2405.01415».isIndepBrownian_piTimeReversedBM`.
* `Papers.«arxiv-2405.01415».schrodingerSemigroupENN`,
  `Papers.«arxiv-2405.01415».schrodingerSemigroupENN_eq_of_isIndepBrownian`,
  `Papers.«arxiv-2405.01415».lintegral_mul_schrodingerSemigroupENN_symm`.
* `Papers.«arxiv-2405.01415».lintegral_displaced_piGluedWienerProcess_le`,
  `Papers.«arxiv-2405.01415».integrable_schrodingerSemigroup_of_memLp`,
  `Papers.«arxiv-2405.01415».integrable_schrodingerSemigroup_abs_of_memLp`,
  `Papers.«arxiv-2405.01415».schrodingerSemigroup_eq_mk`,
  `Papers.«arxiv-2405.01415».integrable_schrodingerSemigroup_totalPotential_rpow`.
* `Papers.«arxiv-2405.01415».adjointRieszPotentialENN`,
  `Papers.«arxiv-2405.01415».aestronglyMeasurable_rieszTransform`,
  `Papers.«arxiv-2405.01415».eLpNorm_rieszTransform_le_of_adjointENN_le`,
  `Papers.«arxiv-2405.01415».memLp_rieszTransform_of_adjointENN_le`,
  `Papers.«arxiv-2405.01415».integral_abs_rieszTransform_le_of_adjointENN_le`,
  `Papers.«arxiv-2405.01415».adjointRieszPotentialENN_eq_ofReal_adjointRieszPotential`,
  `Papers.«arxiv-2405.01415».eLpNorm_rieszTransform_le_of_adjoint_le`,
  `Papers.«arxiv-2405.01415».memLp_rieszTransform_of_adjoint_le`,
  `Papers.«arxiv-2405.01415».integral_abs_rieszTransform_le_of_adjoint_le`.

## Source correspondence

* `schrodinger_dimfree5.tex`: Section 5 (`\label{sec:L1}`,
  `\label{eq:L1def}`), duality reduction between `thm2` and `thm2'`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2405_01415

section TimeReversalBrownian

/-- One-dimensional Brownian motion obtained by reversing coordinate `0` of
`piGluedWienerProcess (Fin 2)` on `[0, t₀]` and continuing with independent coordinate `1` on
`[t₀, ∞)`. -/
def timeReversedBM (t₀ s : ℝ≥0) (ω : Fin 2 → ℕ → C(unitInterval, ℝ)) : ℝ :=
  if s ≤ t₀ then
    piGluedWienerProcess (Fin 2) 0 (t₀ - s) ω - piGluedWienerProcess (Fin 2) 0 t₀ ω
  else
    (piGluedWienerProcess (Fin 2) 0 0 ω - piGluedWienerProcess (Fin 2) 0 t₀ ω) +
      piGluedWienerProcess (Fin 2) 1 (s - t₀) ω

/-- Definitional unfolding of `timeReversedBM`. -/
theorem timeReversedBM_def (t₀ s : ℝ≥0) (ω : Fin 2 → ℕ → C(unitInterval, ℝ)) :
    timeReversedBM t₀ s ω =
      if s ≤ t₀ then
        piGluedWienerProcess (Fin 2) 0 (t₀ - s) ω - piGluedWienerProcess (Fin 2) 0 t₀ ω
      else
        (piGluedWienerProcess (Fin 2) 0 0 ω - piGluedWienerProcess (Fin 2) 0 t₀ ω) +
          piGluedWienerProcess (Fin 2) 1 (s - t₀) ω := rfl

/-- Evaluation of `timeReversedBM` on `[0, t₀]`. -/
theorem timeReversedBM_of_le {t₀ s : ℝ≥0} (hs : s ≤ t₀) (ω : Fin 2 → ℕ → C(unitInterval, ℝ)) :
    timeReversedBM t₀ s ω =
      piGluedWienerProcess (Fin 2) 0 (t₀ - s) ω - piGluedWienerProcess (Fin 2) 0 t₀ ω :=
  ite_eq_left_iff.mpr fun h ↦ absurd hs h

/-- Evaluation of `timeReversedBM` on `(t₀, ∞)`. -/
theorem timeReversedBM_of_gt {t₀ s : ℝ≥0} (hs : t₀ < s) (ω : Fin 2 → ℕ → C(unitInterval, ℝ)) :
    timeReversedBM t₀ s ω =
      (piGluedWienerProcess (Fin 2) 0 0 ω - piGluedWienerProcess (Fin 2) 0 t₀ ω) +
        piGluedWienerProcess (Fin 2) 1 (s - t₀) ω :=
  ite_eq_right_iff.mpr fun h ↦ absurd hs (not_lt.mpr h)

private lemma continuous_nnreal_const_sub (t₀ : ℝ≥0) : Continuous (fun s : ℝ≥0 ↦ t₀ - s) := by
  have hfun : (fun s : ℝ≥0 ↦ t₀ - s) =
      fun (s : ℝ≥0) ↦ Real.toNNReal ((t₀ : ℝ) - (s : ℝ)) := by
    ext s
    rcases le_total s t₀ with h | h
    · rw [NNReal.coe_sub h, Real.coe_toNNReal _ (sub_nonneg.mpr (NNReal.coe_le_coe.mpr h))]
    · rw [tsub_eq_zero_of_le h,
        Real.toNNReal_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr h))]
  exact hfun ▸ continuous_real_toNNReal.comp (continuous_const.sub NNReal.continuous_coe)

private lemma continuous_nnreal_sub_const (t₀ : ℝ≥0) : Continuous (fun s : ℝ≥0 ↦ s - t₀) := by
  have hfun : (fun s : ℝ≥0 ↦ s - t₀) =
      fun (s : ℝ≥0) ↦ Real.toNNReal ((s : ℝ) - (t₀ : ℝ)) := by
    ext s
    rcases le_total t₀ s with h | h
    · rw [NNReal.coe_sub h, Real.coe_toNNReal _ (sub_nonneg.mpr (NNReal.coe_le_coe.mpr h))]
    · rw [tsub_eq_zero_of_le h,
        Real.toNNReal_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr h))]
  exact hfun ▸ continuous_real_toNNReal.comp (NNReal.continuous_coe.sub continuous_const)

/-- Everywhere path continuity of `timeReversedBM t₀`. -/
theorem continuous_timeReversedBM (t₀ : ℝ≥0) (ω : Fin 2 → ℕ → C(unitInterval, ℝ)) :
    Continuous (fun s : ℝ≥0 ↦ timeReversedBM t₀ s ω) := by
  have hf_cont : Continuous (fun s : ℝ≥0 ↦
      piGluedWienerProcess (Fin 2) 0 (t₀ - s) ω - piGluedWienerProcess (Fin 2) 0 t₀ ω) := by
    simp_rw [piGluedWienerProcess_apply]
    exact ((continuous_gluedWienerProcess (ω 0)).comp
      (continuous_nnreal_const_sub t₀)).sub continuous_const
  have hg_cont : Continuous (fun s : ℝ≥0 ↦
      (piGluedWienerProcess (Fin 2) 0 0 ω - piGluedWienerProcess (Fin 2) 0 t₀ ω) +
        piGluedWienerProcess (Fin 2) 1 (s - t₀) ω) := by
    simp_rw [piGluedWienerProcess_apply]
    exact continuous_const.add
      ((continuous_gluedWienerProcess (ω 1)).comp (continuous_nnreal_sub_const t₀))
  refine Continuous.if_le hf_cont hg_cont continuous_id continuous_const fun s hs ↦ ?_
  subst hs; simp [piGluedWienerProcess_apply, gluedWienerProcess_zero]

/-- Marginal measurability of `timeReversedBM t₀ s`. -/
theorem measurable_timeReversedBM (t₀ s : ℝ≥0) : Measurable (timeReversedBM t₀ s) := by
  have hm (i : Fin 2) (u : ℝ≥0) : Measurable (piGluedWienerProcess (Fin 2) i u) := by
    change Measurable fun ω : Fin 2 → ℕ → C(unitInterval, ℝ) ↦ gluedWienerProcess u (ω i)
    exact (measurable_gluedWienerProcess u).comp (measurable_pi_apply i)
  by_cases hs : s ≤ t₀
  · rw [show timeReversedBM t₀ s = fun ω ↦
        piGluedWienerProcess (Fin 2) 0 (t₀ - s) ω - piGluedWienerProcess (Fin 2) 0 t₀ ω from
        funext (timeReversedBM_of_le hs)]
    exact (hm 0 (t₀ - s)).sub (hm 0 t₀)
  · rw [show timeReversedBM t₀ s = fun ω ↦
        (piGluedWienerProcess (Fin 2) 0 0 ω - piGluedWienerProcess (Fin 2) 0 t₀ ω) +
          piGluedWienerProcess (Fin 2) 1 (s - t₀) ω from
        funext (timeReversedBM_of_gt (lt_of_not_ge hs))]
    exact ((hm 0 0).sub (hm 0 t₀)).add (hm 1 (s - t₀))

/-- `timeReversedBM t₀` is a Gaussian process under `piGluedWienerMeasure (Fin 2)`. -/
theorem isGaussianProcess_timeReversedBM (t₀ : ℝ≥0) :
    IsGaussianProcess (timeReversedBM t₀) (piGluedWienerMeasure (Fin 2)) := by
  classical
  refine (isIndepPreBrownian_piGluedWienerProcess
    (Fin 2)).isGaussianProcess_uncurry.of_isGaussianProcess fun s ↦ ?_
  by_cases hs : s ≤ t₀
  · exact ⟨{(0, t₀ - s), (0, t₀)},
      { toFun x := x ⟨(0, t₀ - s), by simp⟩ - x ⟨(0, t₀), by simp⟩
        map_add' _ _ := by simp; ring
        map_smul' _ _ := by simp; ring },
      fun ω ↦ by simp [timeReversedBM_of_le hs]⟩
  · exact ⟨{(0, 0), (0, t₀), (1, s - t₀)},
      { toFun x := (x ⟨(0, 0), by simp⟩ - x ⟨(0, t₀), by simp⟩) + x ⟨(1, s - t₀), by simp⟩
        map_add' _ _ := by simp; ring
        map_smul' _ _ := by simp; ring },
      fun ω ↦ by simp [timeReversedBM_of_gt (lt_of_not_ge hs)]⟩

/-- `timeReversedBM t₀ s` has zero expectation under `piGluedWienerMeasure (Fin 2)`. -/
@[simp]
theorem integral_timeReversedBM (t₀ s : ℝ≥0) :
    (piGluedWienerMeasure (Fin 2))[timeReversedBM t₀ s] = 0 := by
  have hW := isIndepPreBrownian_piGluedWienerProcess (Fin 2)
  have hint (i : Fin 2) (u : ℝ≥0) :
      Integrable (piGluedWienerProcess (Fin 2) i u) (piGluedWienerMeasure (Fin 2)) :=
    (hW.coord i).integrable_eval u
  have h0 (i : Fin 2) (u : ℝ≥0) :
      (piGluedWienerMeasure (Fin 2))[piGluedWienerProcess (Fin 2) i u] = 0 :=
    (hW.coord i).integral_eval u
  by_cases hs : s ≤ t₀
  · simp_rw [timeReversedBM_of_le hs]
    rw [integral_sub (hint 0 (t₀ - s)) (hint 0 t₀), h0, h0, sub_zero]
  · simp_rw [timeReversedBM_of_gt (lt_of_not_ge hs)]
    have h0sub : Integrable (fun ω ↦ piGluedWienerProcess (Fin 2) 0 0 ω -
        piGluedWienerProcess (Fin 2) 0 t₀ ω) (piGluedWienerMeasure (Fin 2)) :=
      (hint 0 0).sub (hint 0 t₀)
    rw [integral_add h0sub (hint 1 (s - t₀)), integral_sub (hint 0 0) (hint 0 t₀), h0, h0, h0]
    ring

/-- Covariance kernel of `timeReversedBM t₀`: for `s₁ ≤ s₂`, `cov = s₁`. -/
theorem covariance_timeReversedBM_of_le (t₀ : ℝ≥0) {s₁ s₂ : ℝ≥0} (hs₁₂ : s₁ ≤ s₂) :
    cov[timeReversedBM t₀ s₁, timeReversedBM t₀ s₂; piGluedWienerMeasure (Fin 2)] = (s₁ : ℝ) := by
  have hW := isIndepPreBrownian_piGluedWienerProcess (Fin 2)
  have := hW.isProbabilityMeasure
  have hL2 (i : Fin 2) (u : ℝ≥0) :
      MemLp (piGluedWienerProcess (Fin 2) i u) 2 (piGluedWienerMeasure (Fin 2)) :=
    ((hW.coord i).isGaussianProcess.hasGaussianLaw_eval u).memLp (by simp)
  have hcov (i : Fin 2) (u v : ℝ≥0) :
      cov[piGluedWienerProcess (Fin 2) i u, piGluedWienerProcess (Fin 2) i v;
        piGluedWienerMeasure (Fin 2)] = min (u : ℝ) (v : ℝ) :=
    (hW.coord i).covariance_eval u v
  have hcov01 (u v : ℝ≥0) :
      cov[piGluedWienerProcess (Fin 2) 0 u, piGluedWienerProcess (Fin 2) 1 v;
        piGluedWienerMeasure (Fin 2)] = 0 := hW.covariance_eval_of_ne (by decide) u v
  have hcov10 (u v : ℝ≥0) :
      cov[piGluedWienerProcess (Fin 2) 1 u, piGluedWienerProcess (Fin 2) 0 v;
        piGluedWienerMeasure (Fin 2)] = 0 := hW.covariance_eval_of_ne (by decide) u v
  have h0_eq : ∀ ω, piGluedWienerProcess (Fin 2) 0 0 ω = 0 := fun ω ↦ by
    rw [piGluedWienerProcess_apply, gluedWienerProcess_zero]
  by_cases hs₂ : s₂ ≤ t₀
  · have hs₁ : s₁ ≤ t₀ := hs₁₂.trans hs₂
    rw [show timeReversedBM t₀ s₁ = fun ω ↦
        piGluedWienerProcess (Fin 2) 0 (t₀ - s₁) ω - piGluedWienerProcess (Fin 2) 0 t₀ ω from
        funext (timeReversedBM_of_le hs₁),
      show timeReversedBM t₀ s₂ = fun ω ↦
        piGluedWienerProcess (Fin 2) 0 (t₀ - s₂) ω - piGluedWienerProcess (Fin 2) 0 t₀ ω from
        funext (timeReversedBM_of_le hs₂)]
    rw [covariance_fun_sub_fun_sub (hL2 0 (t₀ - s₁)) (hL2 0 t₀) (hL2 0 (t₀ - s₂)) (hL2 0 t₀),
      hcov, hcov, hcov, hcov, NNReal.coe_sub hs₁, NNReal.coe_sub hs₂,
      min_eq_right (sub_le_sub_left (NNReal.coe_le_coe.mpr hs₁₂) _),
      min_eq_left (sub_le_self _ s₁.coe_nonneg),
      min_eq_right (sub_le_self _ s₂.coe_nonneg), min_self]
    ring
  · have hs₂_gt : t₀ < s₂ := lt_of_not_ge hs₂
    by_cases hs₁ : s₁ ≤ t₀
    · rw [show timeReversedBM t₀ s₁ = fun ω ↦
          piGluedWienerProcess (Fin 2) 0 (t₀ - s₁) ω - piGluedWienerProcess (Fin 2) 0 t₀ ω from
          funext (timeReversedBM_of_le hs₁),
        show timeReversedBM t₀ s₂ = fun ω ↦
          (piGluedWienerProcess (Fin 2) 0 0 ω - piGluedWienerProcess (Fin 2) 0 t₀ ω) +
            piGluedWienerProcess (Fin 2) 1 (s₂ - t₀) ω from
          funext (timeReversedBM_of_gt hs₂_gt)]
      simp_rw [h0_eq, zero_sub]
      rw [show (fun ω ↦ -piGluedWienerProcess (Fin 2) 0 t₀ ω +
            piGluedWienerProcess (Fin 2) 1 (s₂ - t₀) ω) =
          -(piGluedWienerProcess (Fin 2) 0 t₀) + piGluedWienerProcess (Fin 2) 1 (s₂ - t₀) from rfl,
        covariance_fun_sub_left (hL2 0 (t₀ - s₁)) (hL2 0 t₀)
          ((hL2 0 t₀).neg.add (hL2 1 (s₂ - t₀))),
        covariance_add_right (hL2 0 (t₀ - s₁)) (hL2 0 t₀).neg (hL2 1 (s₂ - t₀)),
        covariance_add_right (hL2 0 t₀) (hL2 0 t₀).neg (hL2 1 (s₂ - t₀)),
        covariance_neg_right, covariance_neg_right,
        hcov, hcov, hcov01, hcov01, NNReal.coe_sub hs₁,
        min_eq_left (sub_le_self _ s₁.coe_nonneg), min_self]
      ring
    · have hs₁_gt : t₀ < s₁ := lt_of_not_ge hs₁
      rw [show timeReversedBM t₀ s₁ = fun ω ↦
          (piGluedWienerProcess (Fin 2) 0 0 ω - piGluedWienerProcess (Fin 2) 0 t₀ ω) +
            piGluedWienerProcess (Fin 2) 1 (s₁ - t₀) ω from
          funext (timeReversedBM_of_gt hs₁_gt),
        show timeReversedBM t₀ s₂ = fun ω ↦
          (piGluedWienerProcess (Fin 2) 0 0 ω - piGluedWienerProcess (Fin 2) 0 t₀ ω) +
            piGluedWienerProcess (Fin 2) 1 (s₂ - t₀) ω from
          funext (timeReversedBM_of_gt hs₂_gt)]
      simp_rw [h0_eq, zero_sub]
      rw [show (fun ω ↦ -piGluedWienerProcess (Fin 2) 0 t₀ ω +
            piGluedWienerProcess (Fin 2) 1 (s₁ - t₀) ω) =
          -(piGluedWienerProcess (Fin 2) 0 t₀) + piGluedWienerProcess (Fin 2) 1 (s₁ - t₀) from rfl,
        show (fun ω ↦ -piGluedWienerProcess (Fin 2) 0 t₀ ω +
            piGluedWienerProcess (Fin 2) 1 (s₂ - t₀) ω) =
          -(piGluedWienerProcess (Fin 2) 0 t₀) + piGluedWienerProcess (Fin 2) 1 (s₂ - t₀) from rfl,
        covariance_add_left (hL2 0 t₀).neg (hL2 1 (s₁ - t₀))
          ((hL2 0 t₀).neg.add (hL2 1 (s₂ - t₀))),
        covariance_add_right (hL2 0 t₀).neg (hL2 0 t₀).neg (hL2 1 (s₂ - t₀)),
        covariance_add_right (hL2 1 (s₁ - t₀)) (hL2 0 t₀).neg (hL2 1 (s₂ - t₀)),
        covariance_neg_left, covariance_neg_left, covariance_neg_right, covariance_neg_right,
        hcov, hcov01, hcov10, hcov, NNReal.coe_sub hs₁_gt.le, NNReal.coe_sub hs₂_gt.le,
        min_self, min_eq_left (sub_le_sub_right (NNReal.coe_le_coe.mpr hs₁₂) _)]
      ring

/-- `timeReversedBM t₀` is a pre-Brownian motion under `piGluedWienerMeasure (Fin 2)`. -/
theorem isPreBrownianReal_timeReversedBM (t₀ : ℝ≥0) :
    IsPreBrownianReal (timeReversedBM t₀) (piGluedWienerMeasure (Fin 2)) :=
  (isGaussianProcess_timeReversedBM t₀).isPreBrownianReal_of_covariance
    (integral_timeReversedBM t₀) (fun _ _ h ↦ covariance_timeReversedBM_of_le t₀ h)

/-- `timeReversedBM t₀` is a 1D Brownian motion under `piGluedWienerMeasure (Fin 2)`. -/
theorem isBrownianReal_timeReversedBM (t₀ : ℝ≥0) :
    IsBrownianReal (timeReversedBM t₀) (piGluedWienerMeasure (Fin 2)) where
  toIsPreBrownianReal := isPreBrownianReal_timeReversedBM t₀
  cont := Eventually.of_forall (continuous_timeReversedBM t₀)

/-- Product measure of `piGluedWienerMeasure (Fin 2)` over `Fin d` coordinates, carrying both
the forward and time-reversed `d`-dimensional Brownian motions. -/
def piTimeReversedMeasure (d : ℕ) : Measure (Fin d → Fin 2 → ℕ → C(unitInterval, ℝ)) :=
  Measure.pi fun _ : Fin d ↦ piGluedWienerMeasure (Fin 2)

/-- Definitional unfolding of `piTimeReversedMeasure`. -/
theorem piTimeReversedMeasure_def (d : ℕ) :
    piTimeReversedMeasure d = Measure.pi fun _ : Fin d ↦ piGluedWienerMeasure (Fin 2) := rfl

/-- `d`-dimensional time-reversed Brownian motion on `Fin d → Fin 2 → ℕ → C(unitInterval, ℝ)`. -/
def piTimeReversedBM (d : ℕ) (t₀ : ℝ≥0) (i : Fin d) (s : ℝ≥0)
    (η : Fin d → Fin 2 → ℕ → C(unitInterval, ℝ)) : ℝ :=
  timeReversedBM t₀ s (η i)

/-- Definitional unfolding of `piTimeReversedBM`. -/
theorem piTimeReversedBM_def (d : ℕ) (t₀ : ℝ≥0) (i : Fin d) (s : ℝ≥0)
    (η : Fin d → Fin 2 → ℕ → C(unitInterval, ℝ)) :
    piTimeReversedBM d t₀ i s η = timeReversedBM t₀ s (η i) := rfl

private lemma isIndepBrownian_piLift {d : ℕ} {B : ℝ≥0 → (Fin 2 → ℕ → C(unitInterval, ℝ)) → ℝ}
    (hB : IsPreBrownianReal B (piGluedWienerMeasure (Fin 2)))
    (hcont : ∀ ω, Continuous (B · ω)) (hmB : ∀ s, Measurable (B s)) :
    IsIndepBrownian (fun i s (η : Fin d → Fin 2 → ℕ → C(unitInterval, ℝ)) ↦ B s (η i))
      (piTimeReversedMeasure d) := by
  have hprob : IsProbabilityMeasure (piTimeReversedMeasure d) := by
    rw [piTimeReversedMeasure_def]; infer_instance
  refine ⟨⟨hprob, fun i ↦ ?_, ?_⟩, fun i ↦ Eventually.of_forall fun η ↦ hcont (η i)⟩
  · have hmp : MeasurePreserving (Function.eval i)
        (piTimeReversedMeasure d) (piGluedWienerMeasure (Fin 2)) := by
      rw [piTimeReversedMeasure_def]; exact measurePreserving_eval _ i
    exact ⟨fun I ↦ (hB.hasLaw I).comp hmp.hasLaw⟩
  · rw [piTimeReversedMeasure_def]
    exact (iIndepFun_pi fun _ ↦ aemeasurable_id).comp (fun _ ω s ↦ B s ω)
      (fun _ ↦ Measurable.of_eval hmB)

/-- `piTimeReversedBM d t₀` is an independent `d`-dimensional Brownian motion under
`piTimeReversedMeasure d`. -/
theorem isIndepBrownian_piTimeReversedBM (d : ℕ) (t₀ : ℝ≥0) :
    IsIndepBrownian (piTimeReversedBM d t₀) (piTimeReversedMeasure d) :=
  isIndepBrownian_piLift (isPreBrownianReal_timeReversedBM t₀) (continuous_timeReversedBM t₀)
    (measurable_timeReversedBM t₀)

private def piForwardBM (d : ℕ) (i : Fin d) (s : ℝ≥0)
    (η : Fin d → Fin 2 → ℕ → C(unitInterval, ℝ)) : ℝ :=
  piGluedWienerProcess (Fin 2) 0 s (η i)

private lemma isIndepBrownian_piForwardBM (d : ℕ) :
    IsIndepBrownian (piForwardBM d) (piTimeReversedMeasure d) :=
  isIndepBrownian_piLift ((isIndepPreBrownian_piGluedWienerProcess (Fin 2)).coord 0)
    (fun ω ↦ by
      simp_rw [piGluedWienerProcess_apply]
      exact continuous_gluedWienerProcess (ω 0))
    (fun s ↦ by
      change Measurable fun ω : Fin 2 → ℕ → C(unitInterval, ℝ) ↦ gluedWienerProcess s (ω 0)
      exact (measurable_gluedWienerProcess s).comp (measurable_pi_apply 0))

end TimeReversalBrownian

section ENNRealSemigroupAndSymmetry

variable {d : ℕ}

/-- Extended-nonnegative Feynman–Kac Schrödinger semigroup `e^{-tL} f(x)` for
`f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞`. -/
def schrodingerSemigroupENN (Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (x : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (Real.exp (-(∫ s in (0 : ℝ)..t,
    totalPotential Vᵢ
      (WithLp.toLp 2 fun i : Fin d ↦ x i + piGluedWienerProcess (Fin d) i s.toNNReal ω)))) *
    f (WithLp.toLp 2 fun i : Fin d ↦ x i + piGluedWienerProcess (Fin d) i t.toNNReal ω)
      ∂piGluedWienerMeasure (Fin d)

/-- Definitional unfolding of `schrodingerSemigroupENN`. -/
theorem schrodingerSemigroupENN_def (Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (x : EuclideanSpace ℝ (Fin d)) :
    schrodingerSemigroupENN Vᵢ t f x =
      ∫⁻ ω, ENNReal.ofReal (Real.exp (-(∫ s in (0 : ℝ)..t,
        totalPotential Vᵢ
          (WithLp.toLp 2 fun i : Fin d ↦ x i + piGluedWienerProcess (Fin d) i s.toNNReal ω)))) *
        f (WithLp.toLp 2 fun i : Fin d ↦ x i + piGluedWienerProcess (Fin d) i t.toNNReal ω)
          ∂piGluedWienerMeasure (Fin d) := rfl

private lemma measurable_totalPathIntegral_joint {Ω : Type*} [MeasurableSpace Ω]
    {W : Fin d → ℝ≥0 → Ω → ℝ} (hmW : ∀ i, Measurable (Function.uncurry (W i)))
    {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ} (hV : Measurable (totalPotential Vᵢ)) :
    Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) × Ω ↦
      ∫ s : ℝ, (if 0 < s ∧ s ≤ q.1 then
        totalPotential Vᵢ (WithLp.toLp 2 fun i : Fin d ↦ q.2.1 i + W i s.toNNReal q.2.2)
      else 0) ∂volume) := by
  have hm_val : Measurable (fun r : ℝ × (ℝ × EuclideanSpace ℝ (Fin d) × Ω) ↦
      totalPotential Vᵢ (WithLp.toLp 2 fun i : Fin d ↦
        r.2.2.1 i + W i r.1.toNNReal r.2.2.2)) :=
    hV.comp ((PiLp.continuous_toLp 2 fun _ : Fin d ↦ ℝ).measurable.comp (Measurable.of_eval fun i ↦
      ((EuclideanSpace.proj i).continuous.measurable.comp
        (measurable_fst.comp (measurable_snd.comp measurable_snd))).add
        ((hmW i).comp ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk
          (measurable_snd.comp (measurable_snd.comp measurable_snd))))))
  have hm_set : MeasurableSet {r : ℝ × (ℝ × EuclideanSpace ℝ (Fin d) × Ω) |
      0 < r.1 ∧ r.1 ≤ r.2.1} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst (measurable_fst.comp measurable_snd))
  exact ((Measurable.ite hm_set hm_val measurable_const).stronglyMeasurable.integral_prod_left
    (μ := volume)).measurable

private lemma intervalIntegral_eq_integral_ite {g : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, g s) = ∫ s : ℝ, (if 0 < s ∧ s ≤ t then g s else 0) ∂volume := by
  rw [intervalIntegral.integral_of_le ht, ← integral_indicator measurableSet_Ioc]
  congr 1; ext s
  by_cases hs : s ∈ Set.Ioc (0 : ℝ) t
  · rw [Set.indicator_of_mem hs]; exact (ite_eq_left_iff.mpr fun h ↦ absurd hs h).symm
  · rw [Set.indicator_of_notMem hs]; exact (ite_eq_right_iff.mpr fun h ↦ absurd h hs).symm

private lemma measurable_piGluedWienerProcess_uncurry (d : ℕ) (i : Fin d) :
    Measurable (Function.uncurry (piGluedWienerProcess (Fin d) i)) :=
  measurable_uncurry_of_continuous_of_measurable
    (fun ω ↦ by
      simp_rw [piGluedWienerProcess_apply]
      exact continuous_gluedWienerProcess (ω i))
    (fun s ↦ by
      change Measurable fun ω : Fin d → ℕ → C(unitInterval, ℝ) ↦ gluedWienerProcess s (ω i)
      exact (measurable_gluedWienerProcess s).comp (measurable_pi_apply i))

private lemma measurable_exp_pathIntegral_joint {Ω : Type*} [MeasurableSpace Ω]
    {W : Fin d → ℝ≥0 → Ω → ℝ} (hmW : ∀ i, Measurable (Function.uncurry (W i)))
    {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ} (hV : Measurable (totalPotential Vᵢ)) :
    Measurable (fun p : (ℝ × EuclideanSpace ℝ (Fin d)) × Ω ↦
      Real.exp (-(∫ s : ℝ, (if 0 < s ∧ s ≤ p.1.1 then
        totalPotential Vᵢ (WithLp.toLp 2 fun i : Fin d ↦ p.1.2 i + W i s.toNNReal p.2)
      else 0) ∂volume))) :=
  Real.continuous_exp.measurable.comp
    ((measurable_totalPathIntegral_joint hmW hV).comp (Measurable.prodMk
      (measurable_fst.comp measurable_fst)
      (Measurable.prodMk (measurable_snd.comp measurable_fst) measurable_snd))).neg

private lemma measurable_schrodingerSemigroupENN_joint
    {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ} (hV : Measurable (totalPotential Vᵢ))
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : Measurable f) :
    ∃ K : ℝ × EuclideanSpace ℝ (Fin d) → ℝ≥0∞, Measurable K ∧
      ∀ t : ℝ, 0 ≤ t → ∀ x : EuclideanSpace ℝ (Fin d),
        K (t, x) = schrodingerSemigroupENN Vᵢ t f x := by
  let integrand : (ℝ × EuclideanSpace ℝ (Fin d)) × (Fin d → ℕ → C(unitInterval, ℝ)) → ℝ≥0∞ :=
    fun p ↦ ENNReal.ofReal (Real.exp (-(∫ s : ℝ, (if 0 < s ∧ s ≤ p.1.1 then
      totalPotential Vᵢ (WithLp.toLp 2 fun i : Fin d ↦
        p.1.2 i + piGluedWienerProcess (Fin d) i s.toNNReal p.2) else 0) ∂volume))) *
      f (WithLp.toLp 2 fun i : Fin d ↦
        p.1.2 i + piGluedWienerProcess (Fin d) i p.1.1.toNNReal p.2)
  have hm_int : Measurable integrand :=
    (measurable_exp_pathIntegral_joint
      (measurable_piGluedWienerProcess_uncurry d) hV).ennreal_ofReal.mul
      (hf.comp ((PiLp.continuous_toLp 2 fun _ : Fin d ↦ ℝ).measurable.comp
        (Measurable.of_eval fun i ↦
          ((EuclideanSpace.proj i).continuous.measurable.comp
            (measurable_snd.comp measurable_fst)).add
            ((measurable_piGluedWienerProcess_uncurry d i).comp
              ((continuous_real_toNNReal.measurable.comp
                (measurable_fst.comp measurable_fst)).prodMk measurable_snd)))))
  refine ⟨fun q ↦ ∫⁻ ω, integrand (q, ω) ∂piGluedWienerMeasure (Fin d),
    hm_int.lintegral_prod_right', fun t ht x ↦ ?_⟩
  rw [schrodingerSemigroupENN_def]
  exact lintegral_congr fun ω ↦ by simp [integrand, ← intervalIntegral_eq_integral_ite ht]

private lemma iIndepFun_continuousRestrict' {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsIndepPreBrownian W P)
    (hcont : ∀ i ω, Continuous (W i · ω)) (T : ℝ) :
    let K := Set.Icc (0 : ℝ) T
    let R : Ω → Fin d → C(K, ℝ) := fun ω i ↦
      ⟨fun s ↦ W i s.1.toNNReal ω,
        (hcont i ω).comp (continuous_real_toNNReal.comp continuous_subtype_val)⟩
    iIndepFun (fun i ω ↦ R ω i) P := by
  classical
  intro K R
  let U : Set K := Set.univ
  have hBorel : (ContinuousMap.measurableSpace : MeasurableSpace C(K, ℝ)) =
      MeasurableSpace.comap (fun γ : C(K, ℝ) ↦ U.domRestrict γ) MeasurableSpace.pi :=
    ContinuousMap.measurableSpace_eq_comap_domRestrict_of_dense dense_univ
  have hind := hW.iIndepFun.comp
    (fun (_ : Fin d) (path : ℝ≥0 → ℝ) (s : U) ↦ path s.1.1.toNNReal)
    (fun _ ↦ Measurable.of_eval fun s ↦ measurable_pi_apply s.1.1.toNNReal)
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hind ⊢
  intro S sets hsets
  have hex : ∀ i : Fin d, ∃ t : Set (U → ℝ),
      (i ∈ S → MeasurableSet t ∧
        sets i = (fun γ : C(K, ℝ) ↦ U.domRestrict γ) ⁻¹' t) := fun i ↦ by
    by_cases hi : i ∈ S
    · have hsi : MeasurableSet[MeasurableSpace.comap
          (fun γ : C(K, ℝ) ↦ U.domRestrict γ) MeasurableSpace.pi] (sets i) := by
        rw [← hBorel]; exact hsets i hi
      obtain ⟨t, ht1, ht2⟩ := MeasurableSpace.measurableSet_comap.mp hsi
      exact ⟨t, fun _ ↦ ⟨ht1, ht2.symm⟩⟩
    · exact ⟨∅, fun h ↦ (hi h).elim⟩
  choose t ht using hex
  have hpre (i : Fin d) (hi : i ∈ S) :
      (fun ω ↦ R ω i) ⁻¹' sets i = (fun ω (s : U) ↦ W i s.1.1.toNNReal ω) ⁻¹' t i := by
    rw [(ht i hi).2]; ext ω; rfl
  rw [Set.iInter₂_congr hpre]
  calc P (⋂ i ∈ S, (fun ω s ↦ W i s.1.1.toNNReal ω) ⁻¹' t i)
      = ∏ i ∈ S, P ((fun ω s ↦ W i s.1.1.toNNReal ω) ⁻¹' t i) :=
          hind S (fun i hi ↦ (ht i hi).1)
    _ = ∏ i ∈ S, P ((fun ω ↦ R ω i) ⁻¹' sets i) :=
        Finset.prod_congr rfl fun i hi ↦ congrArg P (hpre i hi).symm

private lemma map_continuousRestrict1D_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (hcont : ∀ ω, Continuous (B · ω))
    (hmB : ∀ t, Measurable (B t)) (T : ℝ) :
    let R₁ : Ω → C(Set.Icc (0 : ℝ) T, ℝ) := fun ω ↦
      ⟨fun s ↦ B s.1.toNNReal ω,
        (hcont ω).comp (continuous_real_toNNReal.comp continuous_subtype_val)⟩
    let R₂ : (ℕ → C(unitInterval, ℝ)) → C(Set.Icc (0 : ℝ) T, ℝ) := fun ω ↦
      ⟨fun s ↦ gluedWienerProcess s.1.toNNReal ω,
        (continuous_gluedWienerProcess ω).comp
          (continuous_real_toNNReal.comp continuous_subtype_val)⟩
    P.map R₁ = stdWienerInfinitePi.map R₂ := by
  classical
  intro R₁ R₂
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hmR₁ : Measurable R₁ := (ContinuousMap.measurable_iff_eval_of_dense dense_univ).mpr
    fun s _ ↦ hmB s.1.toNNReal
  have hmR₂ : Measurable R₂ := (ContinuousMap.measurable_iff_eval_of_dense dense_univ).mpr
    fun s _ ↦ measurable_gluedWienerProcess s.1.toNNReal
  have : IsProbabilityMeasure (P.map R₁) :=
    ⟨by rw [Measure.map_apply hmR₁ MeasurableSet.univ, preimage_univ, measure_univ]⟩
  refine Measure.eq_iff_forall_finset_map_evalFinset_eq.mpr fun J ↦ ?_
  rw [Measure.map_map (ContinuousMap.measurable_evalFinset J) hmR₁,
    Measure.map_map (ContinuousMap.measurable_evalFinset J) hmR₂]
  let I : Finset ℝ≥0 := J.image (fun s : Set.Icc (0 : ℝ) T ↦ s.1.toNNReal)
  let ψ : (I → ℝ) → (J → ℝ) := fun y s ↦ y ⟨s.1.1.toNNReal, Finset.mem_image_of_mem _ s.2⟩
  have hψ : Measurable ψ := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  rw [show ContinuousMap.evalFinset J ∘ R₁ = ψ ∘ (I.restrict ∘ fun ω u ↦ B u ω) by
      ext ω s; simp [ContinuousMap.evalFinset_apply, ψ, R₁],
    show ContinuousMap.evalFinset J ∘ R₂ =
      ψ ∘ (I.restrict ∘ fun ω u ↦ gluedWienerProcess u ω) by
      ext ω s; simp [ContinuousMap.evalFinset_apply, ψ, R₂],
    ← Measure.map_map hψ ((Finset.measurable_restrict I).comp (Measurable.of_eval hmB)),
    ← Measure.map_map hψ ((Finset.measurable_restrict I).comp
      (Measurable.of_eval fun u ↦ measurable_gluedWienerProcess u))]
  exact congrArg (Measure.map ψ)
    ((hB.hasLaw I).map_eq.trans (isPreBrownianReal_gluedWienerProcess.hasLaw I).map_eq.symm)

private lemma measurable_continuousRestrictPi {Ω : Type*} [MeasurableSpace Ω]
    {W : Fin d → ℝ≥0 → Ω → ℝ} (hcont : ∀ i ω, Continuous (W i · ω))
    (hmW : ∀ i t, Measurable (W i t)) (T : ℝ) (i : Fin d) :
    Measurable (fun ω : Ω ↦ (⟨fun s : Set.Icc (0 : ℝ) T ↦ W i s.1.toNNReal ω,
      (hcont i ω).comp (continuous_real_toNNReal.comp continuous_subtype_val)⟩ :
      C(Set.Icc (0 : ℝ) T, ℝ))) :=
  (ContinuousMap.measurable_iff_eval_of_dense
    (dense_univ : Dense (Set.univ : Set (Set.Icc (0 : ℝ) T)))).mpr fun s _ ↦ hmW i s.1.toNNReal

private lemma map_piContinuousRestrict_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsIndepBrownian W P)
    (hcont : ∀ i ω, Continuous (W i · ω)) (hmW : ∀ i t, Measurable (W i t)) (T : ℝ) :
    let R₁ : Ω → Fin d → C(Set.Icc (0 : ℝ) T, ℝ) := fun ω i ↦
      ⟨fun s ↦ W i s.1.toNNReal ω,
        (hcont i ω).comp (continuous_real_toNNReal.comp continuous_subtype_val)⟩
    let R₂ : (Fin d → ℕ → C(unitInterval, ℝ)) → Fin d → C(Set.Icc (0 : ℝ) T, ℝ) := fun ω i ↦
      ⟨fun s ↦ piGluedWienerProcess (Fin d) i s.1.toNNReal ω, by
        simp_rw [piGluedWienerProcess_apply]
        exact (continuous_gluedWienerProcess (ω i)).comp
          (continuous_real_toNNReal.comp continuous_subtype_val)⟩
    P.map R₁ = (piGluedWienerMeasure (Fin d)).map R₂ := by
  classical
  intro R₁ R₂
  have := hW.toIsIndepPreBrownian.isProbabilityMeasure
  have hG := isIndepBrownian_piGluedWienerProcess (Fin d)
  have hGcont : ∀ i ω, Continuous (piGluedWienerProcess (Fin d) i · ω) := fun i ω ↦ by
    simp_rw [piGluedWienerProcess_apply]; exact continuous_gluedWienerProcess (ω i)
  have hGm : ∀ i s, Measurable (piGluedWienerProcess (Fin d) i s) := fun i s ↦ by
    change Measurable fun z : Fin d → ℕ → C(unitInterval, ℝ) ↦ gluedWienerProcess s (z i)
    exact (measurable_gluedWienerProcess s).comp (measurable_pi_apply i)
  have hlaw₁ := iIndepFun.hasLaw_pi
    (fun i ↦ ⟨(measurable_continuousRestrictPi hcont hmW T i).aemeasurable, rfl⟩)
    (iIndepFun_continuousRestrict' hW.toIsIndepPreBrownian hcont T)
  have hlaw₂ := iIndepFun.hasLaw_pi
    (fun i ↦ ⟨(measurable_continuousRestrictPi hGcont hGm T i).aemeasurable, rfl⟩)
    (iIndepFun_continuousRestrict' hG.toIsIndepPreBrownian hGcont T)
  rw [hlaw₁.map_eq, hlaw₂.map_eq]
  congr 1; funext i
  rw [map_continuousRestrict1D_eq (hW.toIsIndepPreBrownian.coord i) (hcont i) (hmW i) T]
  let R₀ : (ℕ → C(unitInterval, ℝ)) → C(Set.Icc (0 : ℝ) T, ℝ) := fun ω ↦
    ⟨fun s ↦ gluedWienerProcess s.1.toNNReal ω,
      (continuous_gluedWienerProcess ω).comp
        (continuous_real_toNNReal.comp continuous_subtype_val)⟩
  have hmR₀ : Measurable R₀ := (ContinuousMap.measurable_iff_eval_of_dense dense_univ).mpr
    fun s _ ↦ measurable_gluedWienerProcess s.1.toNNReal
  have hmp : MeasurePreserving (Function.eval i)
      (piGluedWienerMeasure (Fin d)) stdWienerInfinitePi := by
    rw [piGluedWienerMeasure_def]; exact measurePreserving_eval _ i
  rw [show (fun ω ↦ R₂ ω i) = R₀ ∘ Function.eval i by
      ext ω s; exact piGluedWienerProcess_apply _ _ _ _,
    ← Measure.map_map hmR₀ (measurable_pi_apply i), hmp.map_eq]

/-- Law invariance of `schrodingerSemigroupENN` across any independent `d`-dimensional
continuous Brownian motion `(Ω, P, W)` with measurable marginals. -/
theorem schrodingerSemigroupENN_eq_of_isIndepBrownian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsIndepBrownian W P)
    (hcont : ∀ i ω, Continuous (W i · ω)) (hmW : ∀ i t, Measurable (W i t))
    {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ} (hV : Measurable (totalPotential Vᵢ))
    {t : ℝ} (ht : 0 ≤ t) {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : Measurable f)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (-(∫ s in (0 : ℝ)..t,
        totalPotential Vᵢ (WithLp.toLp 2 fun i : Fin d ↦ x i + W i s.toNNReal ω)))) *
      f (WithLp.toLp 2 fun i : Fin d ↦ x i + W i t.toNNReal ω) ∂P =
      schrodingerSemigroupENN Vᵢ t f x := by
  classical
  let T : ℝ := max t 1
  have h0T : (0 : ℝ) ≤ T := le_trans zero_le_one (le_max_right _ _)
  have htT : t ≤ T := le_max_left _ _
  let K := Set.Icc (0 : ℝ) T
  let R₁ : Ω → Fin d → C(K, ℝ) := fun ω i ↦
    ⟨fun s ↦ W i s.1.toNNReal ω,
      (hcont i ω).comp (continuous_real_toNNReal.comp continuous_subtype_val)⟩
  let R₂ : (Fin d → ℕ → C(unitInterval, ℝ)) → Fin d → C(K, ℝ) := fun ω i ↦
    ⟨fun s ↦ piGluedWienerProcess (Fin d) i s.1.toNNReal ω, by
      simp_rw [piGluedWienerProcess_apply]
      exact (continuous_gluedWienerProcess (ω i)).comp
        (continuous_real_toNNReal.comp continuous_subtype_val)⟩
  have hGcont : ∀ i ω, Continuous (piGluedWienerProcess (Fin d) i · ω) := fun i ω ↦ by
    simp_rw [piGluedWienerProcess_apply]; exact continuous_gluedWienerProcess (ω i)
  have hGm : ∀ i s, Measurable (piGluedWienerProcess (Fin d) i s) := fun i s ↦ by
    change Measurable fun z : Fin d → ℕ → C(unitInterval, ℝ) ↦ gluedWienerProcess s (z i)
    exact (measurable_gluedWienerProcess s).comp (measurable_pi_apply i)
  have hmR₁ : Measurable R₁ := Measurable.of_eval (measurable_continuousRestrictPi hcont hmW T)
  have hmR₂ : Measurable R₂ := Measurable.of_eval (measurable_continuousRestrictPi hGcont hGm T)
  let tPt : K := ⟨t, ht, htT⟩
  let G : (Fin d → C(K, ℝ)) → ℝ≥0∞ := fun γ ↦
    ENNReal.ofReal (Real.exp (-(∫ s in (0 : ℝ)..t, totalPotential Vᵢ
      (WithLp.toLp 2 fun i : Fin d ↦ x i + γ i (Set.projIcc 0 T h0T s))))) *
      f (WithLp.toLp 2 fun i : Fin d ↦ x i + γ i tPt)
  have hcont_ev : Continuous (fun q : ℝ × C(K, ℝ) ↦ q.2 (Set.projIcc 0 T h0T q.1)) :=
    ContinuousEval.continuous_eval.comp (Continuous.prodMk continuous_snd
      ((continuous_projIcc (a := (0 : ℝ)) (b := T) (h := h0T)).comp continuous_fst))
  have hm_ev : Measurable (Function.uncurry fun (s : ℝ) (γ : Fin d → C(K, ℝ)) ↦
      totalPotential Vᵢ (WithLp.toLp 2 fun i : Fin d ↦ x i + γ i (Set.projIcc 0 T h0T s))) :=
    hV.comp ((PiLp.continuous_toLp 2 fun _ : Fin d ↦ ℝ).measurable.comp (Measurable.of_eval fun i ↦
      measurable_const.add (hcont_ev.measurable.comp
        (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))))
  have hmG : Measurable G :=
    (Real.continuous_exp.measurable.comp
      (measurable_intervalIntegral_left hm_ev 0 t).neg).ennreal_ofReal.mul
      (hf.comp ((PiLp.continuous_toLp 2 fun _ : Fin d ↦ ℝ).measurable.comp
        (Measurable.of_eval fun i ↦
          measurable_const.add ((ContinuousMap.measurable_eval tPt).comp (measurable_pi_apply i)))))
  have h1 : (fun ω ↦ ENNReal.ofReal (Real.exp (-(∫ s in (0 : ℝ)..t,
        totalPotential Vᵢ (WithLp.toLp 2 fun i : Fin d ↦ x i + W i s.toNNReal ω)))) *
      f (WithLp.toLp 2 fun i : Fin d ↦ x i + W i t.toNNReal ω)) = fun ω ↦ G (R₁ ω) := by
    ext ω; dsimp only [G]
    have hint_eq : (∫ s in (0 : ℝ)..t, totalPotential Vᵢ
          (WithLp.toLp 2 fun i : Fin d ↦ x i + W i s.toNNReal ω)) =
        ∫ s in (0 : ℝ)..t, totalPotential Vᵢ
          (WithLp.toLp 2 fun i : Fin d ↦ x i + R₁ ω i (Set.projIcc 0 T h0T s)) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht] at hs
      congr 2; ext i; simp [R₁, Set.projIcc_of_mem h0T ⟨hs.1, hs.2.trans htT⟩]
    rw [hint_eq]; rfl
  have h2 : (fun ω ↦ ENNReal.ofReal (Real.exp (-(∫ s in (0 : ℝ)..t,
        totalPotential Vᵢ
          (WithLp.toLp 2 fun i : Fin d ↦ x i + piGluedWienerProcess (Fin d) i s.toNNReal ω)))) *
      f (WithLp.toLp 2 fun i : Fin d ↦ x i + piGluedWienerProcess (Fin d) i t.toNNReal ω)) =
      fun ω ↦ G (R₂ ω) := by
    ext ω; dsimp only [G]
    have hint_eq : (∫ s in (0 : ℝ)..t, totalPotential Vᵢ
          (WithLp.toLp 2 fun i : Fin d ↦
            x i + piGluedWienerProcess (Fin d) i s.toNNReal ω)) =
        ∫ s in (0 : ℝ)..t, totalPotential Vᵢ
          (WithLp.toLp 2 fun i : Fin d ↦ x i + R₂ ω i (Set.projIcc 0 T h0T s)) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht] at hs
      congr 2; ext i; simp [R₂, Set.projIcc_of_mem h0T ⟨hs.1, hs.2.trans htT⟩]
    rw [hint_eq]; rfl
  rw [schrodingerSemigroupENN_def, h1, h2, ← lintegral_map hmG hmR₁,
    ← lintegral_map hmG hmR₂, map_piContinuousRestrict_eq hW hcont hmW T]

/-- **$L^1$–$L^\infty$ Feynman–Kac symmetry (`schrodingerSemigroupENN`)**: for measurable
`f g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞` and `0 ≤ t`,
`∫⁻ x, g x * e^{-tL} f x = ∫⁻ x, f x * e^{-tL} g x`. -/
theorem lintegral_mul_schrodingerSemigroupENN_symm
    {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ} (hV : Measurable (totalPotential Vᵢ))
    {f g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫⁻ x : EuclideanSpace ℝ (Fin d), g x * schrodingerSemigroupENN Vᵢ t f x ∂volume =
      ∫⁻ x : EuclideanSpace ℝ (Fin d), f x * schrodingerSemigroupENN Vᵢ t g x ∂volume := by
  let P := piTimeReversedMeasure d
  let W_rev := piTimeReversedBM d t.toNNReal
  let W₀ := piForwardBM d
  have hprob : IsProbabilityMeasure P := by
    rw [show P = piTimeReversedMeasure d from rfl, piTimeReversedMeasure_def]; infer_instance
  have hcont_rev : ∀ i η, Continuous (W_rev i · η) :=
    fun i η ↦ continuous_timeReversedBM t.toNNReal (η i)
  have hm_rev_t : ∀ i s, Measurable (W_rev i s) := fun i s ↦
    (measurable_timeReversedBM t.toNNReal s).comp (measurable_pi_apply i)
  have hm_rev : ∀ i, Measurable (Function.uncurry (W_rev i)) := fun i ↦
    measurable_uncurry_of_continuous_of_measurable (hcont_rev i) (hm_rev_t i)
  have hcont_0 : ∀ i η, Continuous (W₀ i · η) := fun i η ↦ by
    simp_rw [W₀, piForwardBM, piGluedWienerProcess_apply]
    exact continuous_gluedWienerProcess (η i 0)
  have hm_0_t : ∀ i s, Measurable (W₀ i s) := fun i s ↦ by
    change Measurable fun η : Fin d → Fin 2 → ℕ → C(unitInterval, ℝ) ↦
      gluedWienerProcess s (η i 0)
    exact (measurable_gluedWienerProcess s).comp
      ((measurable_pi_apply 0).comp (measurable_pi_apply i))
  have hm_0 : ∀ i, Measurable (Function.uncurry (W₀ i)) := fun i ↦
    measurable_uncurry_of_continuous_of_measurable (hcont_0 i) (hm_0_t i)
  let mkF : (Fin d → ℝ≥0 → (Fin d → Fin 2 → ℕ → C(unitInterval, ℝ)) → ℝ) →
      (EuclideanSpace ℝ (Fin d) → ℝ≥0∞) →
      EuclideanSpace ℝ (Fin d) × (Fin d → Fin 2 → ℕ → C(unitInterval, ℝ)) → ℝ≥0∞ :=
    fun W φ p ↦ ENNReal.ofReal (Real.exp (-(∫ s in (0 : ℝ)..t, totalPotential Vᵢ
      (WithLp.toLp 2 fun i : Fin d ↦ p.1 i + W i s.toNNReal p.2)))) *
      φ (WithLp.toLp 2 fun i : Fin d ↦ p.1 i + W i t.toNNReal p.2)
  have hm_mkF {W : Fin d → ℝ≥0 → (Fin d → Fin 2 → ℕ → C(unitInterval, ℝ)) → ℝ}
      (hmW : ∀ i, Measurable (Function.uncurry (W i))) (hmWt : ∀ i, Measurable (W i t.toNNReal))
      {φ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hφ : Measurable φ) : Measurable (mkF W φ) := by
    have hm_exp : Measurable (fun p : EuclideanSpace ℝ (Fin d) ×
        (Fin d → Fin 2 → ℕ → C(unitInterval, ℝ)) ↦
        Real.exp (-(∫ s : ℝ, (if 0 < s ∧ s ≤ t then
          totalPotential Vᵢ (WithLp.toLp 2 fun i : Fin d ↦ p.1 i + W i s.toNNReal p.2)
        else 0) ∂volume))) :=
      (measurable_exp_pathIntegral_joint hmW hV).comp
        (((measurable_const : Measurable fun _ ↦ t).prodMk measurable_fst).prodMk measurable_snd)
    have hm_end : Measurable (fun p : EuclideanSpace ℝ (Fin d) ×
        (Fin d → Fin 2 → ℕ → C(unitInterval, ℝ)) ↦
        φ (WithLp.toLp 2 fun i : Fin d ↦ p.1 i + W i t.toNNReal p.2)) :=
      hφ.comp ((PiLp.continuous_toLp 2 fun _ : Fin d ↦ ℝ).measurable.comp
        (Measurable.of_eval fun i ↦
          ((EuclideanSpace.proj i).continuous.measurable.comp measurable_fst).add
            ((hmWt i).comp measurable_snd)))
    rw [show mkF W φ = fun p ↦
        ENNReal.ofReal (Real.exp (-(∫ s : ℝ, (if 0 < s ∧ s ≤ t then
          totalPotential Vᵢ (WithLp.toLp 2 fun i : Fin d ↦ p.1 i + W i s.toNNReal p.2)
        else 0) ∂volume))) *
        φ (WithLp.toLp 2 fun i : Fin d ↦ p.1 i + W i t.toNNReal p.2) from
      funext fun p ↦ by simp [mkF, intervalIntegral_eq_integral_ite ht]]
    exact hm_exp.ennreal_ofReal.mul hm_end
  have hm_F_rev : Measurable (mkF W_rev f) := hm_mkF hm_rev (fun i ↦ hm_rev_t i t.toNNReal) hf
  have hm_F_0 : Measurable (mkF W₀ g) := hm_mkF hm_0 (fun i ↦ hm_0_t i t.toNNReal) hg
  have hm_prod_rev : Measurable (fun p ↦ g p.1 * mkF W_rev f p) :=
    (hg.comp measurable_fst).mul hm_F_rev
  have hm_prod_0 : Measurable (fun p ↦ f p.1 * mkF W₀ g p) :=
    (hf.comp measurable_fst).mul hm_F_0
  calc ∫⁻ x : EuclideanSpace ℝ (Fin d), g x * schrodingerSemigroupENN Vᵢ t f x ∂volume
      = ∫⁻ y : EuclideanSpace ℝ (Fin d), ∫⁻ η, g y * mkF W_rev f (y, η) ∂P ∂volume := by
          refine lintegral_congr fun y ↦ ?_
          rw [← schrodingerSemigroupENN_eq_of_isIndepBrownian
            (isIndepBrownian_piTimeReversedBM d t.toNNReal) hcont_rev hm_rev_t hV ht hf y]
          exact (lintegral_const_mul (g y)
            (hm_F_rev.comp ((measurable_const : Measurable fun _ ↦ y).prodMk measurable_id))).symm
    _ = ∫⁻ η, ∫⁻ y : EuclideanSpace ℝ (Fin d), g y * mkF W_rev f (y, η) ∂volume ∂P :=
          (lintegral_prod _ hm_prod_rev.aemeasurable).symm.trans
            (lintegral_prod_symm' _ hm_prod_rev)
    _ = ∫⁻ η, ∫⁻ x : EuclideanSpace ℝ (Fin d), f x * mkF W₀ g (x, η) ∂volume ∂P := by
          refine lintegral_congr fun η ↦ ?_
          let z : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i : Fin d ↦ W₀ i t.toNNReal η
          have hmp := measurePreserving_add_right
            (volume : Measure (EuclideanSpace ℝ (Fin d))) z
          rw [← hmp.lintegral_comp_emb
            (Homeomorph.addRight z).toMeasurableEquiv.measurableEmbedding]
          refine lintegral_congr fun x ↦ ?_
          have hW_end : (WithLp.toLp 2 fun i : Fin d ↦ (x + z) i + W_rev i t.toNNReal η) = x := by
            ext i
            have h0 : piGluedWienerProcess (Fin 2) 0 0 (η i) = 0 := by
              rw [piGluedWienerProcess_apply, gluedWienerProcess_zero]
            have hrev : W_rev i t.toNNReal η = -W₀ i t.toNNReal η := by
              change timeReversedBM t.toNNReal t.toNNReal (η i) =
                -piGluedWienerProcess (Fin 2) 0 t.toNNReal (η i)
              rw [timeReversedBM_of_le le_rfl, tsub_self, h0, zero_sub]
            simp [z, hrev]
          have hW_int : (∫ s in (0 : ℝ)..t, totalPotential Vᵢ
                (WithLp.toLp 2 fun i : Fin d ↦ (x + z) i + W_rev i s.toNNReal η)) =
              ∫ u in (0 : ℝ)..t, totalPotential Vᵢ
                (WithLp.toLp 2 fun i : Fin d ↦ x i + W₀ i u.toNNReal η) := by
            have hcongr : (∫ s in (0 : ℝ)..t, totalPotential Vᵢ
                  (WithLp.toLp 2 fun i : Fin d ↦ (x + z) i + W_rev i s.toNNReal η)) =
                ∫ s in (0 : ℝ)..t, totalPotential Vᵢ
                  (WithLp.toLp 2 fun i : Fin d ↦ x i + W₀ i (t - s).toNNReal η) := by
              refine intervalIntegral.integral_congr fun s hs ↦ ?_
              rw [uIcc_of_le ht] at hs
              congr 2; ext i
              have hs_nn : s.toNNReal ≤ t.toNNReal := Real.toNNReal_le_toNNReal hs.2
              have hsub : t.toNNReal - s.toNNReal = (t - s).toNNReal :=
                NNReal.coe_injective <| by
                  rw [NNReal.coe_sub hs_nn, Real.coe_toNNReal _ ht, Real.coe_toNNReal _ hs.1,
                    Real.coe_toNNReal _ (sub_nonneg.mpr hs.2)]
              have hrev : W_rev i s.toNNReal η = W₀ i (t - s).toNNReal η - W₀ i t.toNNReal η := by
                change timeReversedBM t.toNNReal s.toNNReal (η i) =
                  piGluedWienerProcess (Fin 2) 0 (t - s).toNNReal (η i) -
                    piGluedWienerProcess (Fin 2) 0 t.toNNReal (η i)
                rw [timeReversedBM_of_le hs_nn, hsub]
              simp only [PiLp.add_apply, z, hrev]; ring
            rw [hcongr, intervalIntegral.integral_comp_sub_left
              (fun u ↦ totalPotential Vᵢ
                (WithLp.toLp 2 fun i : Fin d ↦ x i + W₀ i u.toNNReal η)) t, sub_self, sub_zero]
          have hgz : g (x + z) =
              g (WithLp.toLp 2 fun i : Fin d ↦ x i + W₀ i t.toNNReal η) := by congr 1
          simp only [mkF, hW_end, hW_int, hgz]
          rw [mul_comm (g _), ← mul_assoc, mul_comm (f x)]
    _ = ∫⁻ x : EuclideanSpace ℝ (Fin d), ∫⁻ η, f x * mkF W₀ g (x, η) ∂P ∂volume :=
          (lintegral_prod_symm' _ hm_prod_0).symm.trans (lintegral_prod _ hm_prod_0.aemeasurable)
    _ = ∫⁻ x : EuclideanSpace ℝ (Fin d), f x * schrodingerSemigroupENN Vᵢ t g x ∂volume := by
          refine lintegral_congr fun x ↦ ?_
          rw [← schrodingerSemigroupENN_eq_of_isIndepBrownian
            (isIndepBrownian_piForwardBM d) hcont_0 hm_0_t hV ht hg x]
          exact lintegral_const_mul (f x)
            (hm_F_0.comp ((measurable_const : Measurable fun _ ↦ x).prodMk measurable_id))

end ENNRealSemigroupAndSymmetry

section GaussianDominationAndIntegrability

variable {d : ℕ}

private lemma lintegral_pi_gaussianReal_le (d : ℕ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∀ {g : (Fin d → ℝ) → ℝ≥0∞}, Measurable g →
      ∫⁻ y, g y ∂Measure.pi (fun _ : Fin d ↦ gaussianReal 0 v) ≤
        (ENNReal.ofReal (√(2 * π * (v : ℝ)))⁻¹) ^ d *
          ∫⁻ y, g y ∂Measure.pi (fun _ : Fin d ↦ (volume : Measure ℝ)) := by
  induction d with
  | zero =>
    intro g _
    have h1 : (∫⁻ y : Fin 0 → ℝ, g y ∂Measure.pi (fun _ : Fin 0 ↦ gaussianReal 0 v)) =
        g default := by
      rw [show g = fun _ ↦ g default from funext fun y ↦ congrArg g (Subsingleton.elim y default),
        lintegral_const, Measure.pi_empty_univ, mul_one]
    have h2 : (∫⁻ y : Fin 0 → ℝ, g y ∂Measure.pi (fun _ : Fin 0 ↦ (volume : Measure ℝ))) =
        g default := by
      rw [show g = fun _ ↦ g default from funext fun y ↦ congrArg g (Subsingleton.elim y default),
        lintegral_const, Measure.pi_empty_univ, mul_one]
    rw [h1, h2, pow_zero, one_mul]
  | succ d ih =>
    intro g hg
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0
    have hmp1 := measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ gaussianReal 0 v) 0
    have hmp2 :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ (volume : Measure ℝ)) 0
    let G : ℝ × (Fin d → ℝ) → ℝ≥0∞ := g ∘ e.symm
    have hG : Measurable G := hg.comp e.symm.measurable
    let C : ℝ≥0∞ := ENNReal.ofReal (√(2 * π * (v : ℝ)))⁻¹
    have hpdf_le (r : ℝ) : gaussianPDF 0 v r ≤ C := by
      rw [gaussianPDF_def, gaussianPDFReal_def]
      refine ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (by positivity) ?_)
      rw [Real.exp_le_one_iff, neg_div, neg_nonpos]; positivity
    have hstep1 : (∫⁻ y, g y ∂Measure.pi (fun _ : Fin (d + 1) ↦ gaussianReal 0 v)) =
        ∫⁻ r : ℝ, (∫⁻ z : Fin d → ℝ, G (r, z) ∂Measure.pi (fun _ : Fin d ↦ gaussianReal 0 v))
          ∂gaussianReal 0 v := by
      rw [← (hmp1.symm e).lintegral_comp_emb e.symm.measurableEmbedding]
      exact lintegral_prod G hG.aemeasurable
    have hstep2 : (∫⁻ r : ℝ,
          (∫⁻ z : Fin d → ℝ, G (r, z) ∂Measure.pi (fun _ : Fin d ↦ gaussianReal 0 v))
            ∂gaussianReal 0 v) ≤
        ∫⁻ r : ℝ, C ^ d *
          (∫⁻ z : Fin d → ℝ, G (r, z) ∂Measure.pi (fun _ : Fin d ↦ (volume : Measure ℝ)))
            ∂gaussianReal 0 v :=
      lintegral_mono fun r ↦ ih (hG.comp (measurable_const.prodMk measurable_id))
    have hm_inner : Measurable (fun r : ℝ ↦
        ∫⁻ z : Fin d → ℝ, G (r, z) ∂Measure.pi (fun _ : Fin d ↦ (volume : Measure ℝ))) :=
      hG.lintegral_prod_right'
    have hstep3 : (∫⁻ r : ℝ, C ^ d *
          (∫⁻ z : Fin d → ℝ, G (r, z) ∂Measure.pi (fun _ : Fin d ↦ (volume : Measure ℝ)))
            ∂gaussianReal 0 v) ≤
        C ^ (d + 1) *
          ∫⁻ y, g y ∂Measure.pi (fun _ : Fin (d + 1) ↦ (volume : Measure ℝ)) := by
      rw [lintegral_const_mul _ hm_inner, gaussianReal_of_var_ne_zero 0 hv,
        lintegral_withDensity_eq_lintegral_mul volume (measurable_gaussianPDF 0 v) hm_inner]
      calc C ^ d * ∫⁻ r : ℝ, (gaussianPDF 0 v * fun r ↦ ∫⁻ z : Fin d → ℝ, G (r, z)
              ∂Measure.pi (fun _ : Fin d ↦ (volume : Measure ℝ))) r ∂volume
          ≤ C ^ d * ∫⁻ r : ℝ, C * ∫⁻ z : Fin d → ℝ, G (r, z)
              ∂Measure.pi (fun _ : Fin d ↦ (volume : Measure ℝ)) ∂volume :=
            mul_le_mul' le_rfl (lintegral_mono fun r ↦ mul_le_mul' (hpdf_le r) le_rfl)
        _ = C ^ (d + 1) * ∫⁻ p : ℝ × (Fin d → ℝ), G p
              ∂((volume : Measure ℝ).prod (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ))) := by
            rw [lintegral_const_mul _ hm_inner, ← mul_assoc, ← pow_succ,
              lintegral_prod G hG.aemeasurable]
        _ = C ^ (d + 1) * ∫⁻ y, g y ∂Measure.pi (fun _ : Fin (d + 1) ↦ (volume : Measure ℝ)) := by
            rw [← (hmp2.symm e).lintegral_comp_emb e.symm.measurableEmbedding]; rfl
    exact hstep1.le.trans (hstep2.trans hstep3)

/-- **Gaussian density domination**: for `t > 0`, `x : EuclideanSpace ℝ (Fin d)`, and any
measurable `h : EuclideanSpace ℝ (Fin d) → ℝ≥0∞`, the expectation of `h (x + W_t)` under
`piGluedWienerMeasure (Fin d)` is dominated by `(2 π t)^{-d/2} * ∫⁻ y, h y ∂volume`. -/
theorem lintegral_displaced_piGluedWienerProcess_le
    {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d))
    {h : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ ω, h (WithLp.toLp 2 fun i : Fin d ↦
        x i + piGluedWienerProcess (Fin d) i t.toNNReal ω) ∂piGluedWienerMeasure (Fin d) ≤
      ENNReal.ofReal ((2 * π * t) ^ (-(d : ℝ) / 2)) * ∫⁻ y, h y ∂volume := by
  have ht_nn : t.toNNReal ≠ 0 := fun h0 ↦ by
    have : ((t.toNNReal : ℝ≥0) : ℝ) = 0 := by rw [h0]; rfl
    rw [Real.coe_toNNReal _ ht.le] at this; linarith
  have hpi : (piGluedWienerMeasure (Fin d)).map
      (fun ω i ↦ piGluedWienerProcess (Fin d) i t.toNNReal ω) =
      Measure.pi (fun _ : Fin d ↦ gaussianReal 0 t.toNNReal) := by
    have hW := isIndepPreBrownian_piGluedWienerProcess (Fin d)
    exact (iIndepFun.hasLaw_pi (fun i ↦ (hW.coord i).hasLaw_eval t.toNNReal)
      (hW.iIndepFun_eval t.toNNReal)).map_eq
  have hm_pi : Measurable (fun ω (i : Fin d) ↦ piGluedWienerProcess (Fin d) i t.toNNReal ω) :=
    Measurable.of_eval fun i ↦ by
      change Measurable fun ω : Fin d → ℕ → C(unitInterval, ℝ) ↦
        gluedWienerProcess t.toNNReal (ω i)
      exact (measurable_gluedWienerProcess t.toNNReal).comp (measurable_pi_apply i)
  let Φ : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) :=
    fun y ↦ WithLp.toLp 2 (fun i : Fin d ↦ x i + y i)
  have hm_g : Measurable (h ∘ Φ) := hh.comp
    ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp
      (Measurable.of_eval fun i ↦ measurable_const.add (measurable_pi_apply i)))
  have hrew : (∫⁻ ω, h (WithLp.toLp 2 fun i : Fin d ↦
        x i + piGluedWienerProcess (Fin d) i t.toNNReal ω) ∂piGluedWienerMeasure (Fin d)) =
      ∫⁻ y, (h ∘ Φ) y ∂Measure.pi (fun _ : Fin d ↦ gaussianReal 0 t.toNNReal) := by
    rw [← hpi, lintegral_map hm_g hm_pi]; rfl
  have hvol : (∫⁻ y, (h ∘ Φ) y ∂Measure.pi (fun _ : Fin d ↦ (volume : Measure ℝ))) =
      ∫⁻ y, h y ∂volume := by
    rw [← MeasureTheory.volume_pi]
    have hcomp : (h ∘ Φ) = fun y : Fin d → ℝ ↦ h (x + WithLp.toLp 2 y) := by
      ext y; exact congrArg h (by ext i; simp [Φ])
    rw [hcomp]
    have h1 : (∫⁻ y : Fin d → ℝ, h (x + WithLp.toLp 2 y) ∂volume) =
        ∫⁻ z : EuclideanSpace ℝ (Fin d), h (x + z) ∂volume :=
      (PiLp.volume_preserving_toLp (Fin d)).lintegral_comp_emb
        (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding
        (fun z : EuclideanSpace ℝ (Fin d) ↦ h (x + z))
    have h2 : (∫⁻ z : EuclideanSpace ℝ (Fin d), h (x + z) ∂volume) =
        ∫⁻ y : EuclideanSpace ℝ (Fin d), h y ∂volume :=
      (measurePreserving_add_left
        (volume : Measure (EuclideanSpace ℝ (Fin d))) x).lintegral_comp_emb
        (Homeomorph.addLeft x).toMeasurableEquiv.measurableEmbedding h
    exact h1.trans h2
  have hconst : (ENNReal.ofReal (√(2 * π * (t.toNNReal : ℝ)))⁻¹) ^ d =
      ENNReal.ofReal ((2 * π * t) ^ (-(d : ℝ) / 2)) := by
    rw [Real.coe_toNNReal _ ht.le, ← ENNReal.ofReal_pow (by positivity)]
    congr 1
    have h2πt : 0 < 2 * π * t := by positivity
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h2πt.le, ← Real.rpow_natCast, ← Real.rpow_mul h2πt.le]
    congr 1; ring
  rw [hrew]
  exact (lintegral_pi_gaussianReal_le d ht_nn hm_g).trans_eq (by rw [hconst, hvol])

/-- For `f ∈ L¹(ℝ^d)` (with Borel representative `f₀ := hf.aestronglyMeasurable.mk f`),
`0 ≤ m`, `t > 0`, and `x ∈ ℝ^d`, the Feynman–Kac integrand of `schrodingerSemigroup Vᵢ t f₀ x` is
`Integrable` under `piGluedWienerMeasure (Fin d)`. -/
theorem integrable_schrodingerSemigroup_of_memLp
    {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ} {m M α : ℝ} (hV : IsCoordPotential Vᵢ m M α)
    (hm : 0 ≤ m) {t : ℝ} (ht : 0 < t) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemLp f 1 volume) (x : EuclideanSpace ℝ (Fin d)) :
    let f₀ := hf.aestronglyMeasurable.mk f
    Integrable (fun ω ↦ Real.exp (-(∫ s in (0 : ℝ)..t,
      totalPotential Vᵢ
        (WithLp.toLp 2 fun i : Fin d ↦ x i + piGluedWienerProcess (Fin d) i s.toNNReal ω))) *
      f₀ (WithLp.toLp 2 fun i : Fin d ↦ x i + piGluedWienerProcess (Fin d) i t.toNNReal ω))
      (piGluedWienerMeasure (Fin d)) := by
  intro f₀
  have hf₀_meas : Measurable f₀ := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hm_int := (measurable_schrodingerSemigroup_integrand hV t hf₀_meas).comp
    ((measurable_const : Measurable (fun _ ↦ x)).prodMk measurable_id)
  refine ⟨hm_int.aestronglyMeasurable, ?_⟩
  have hle_exp : ∀ ω, ‖Real.exp (-(∫ s in (0 : ℝ)..t,
      totalPotential Vᵢ
        (WithLp.toLp 2 fun i : Fin d ↦ x i + piGluedWienerProcess (Fin d) i s.toNNReal ω))) *
      f₀ (WithLp.toLp 2 fun i : Fin d ↦ x i + piGluedWienerProcess (Fin d) i t.toNNReal ω)‖ₑ ≤
      ‖f₀ (WithLp.toLp 2 fun i : Fin d ↦ x i + piGluedWienerProcess (Fin d) i t.toNNReal ω)‖ₑ :=
    fun ω ↦ by
      rw [eNorm_mul]
      have hexp1 : Real.exp (-(∫ s in (0 : ℝ)..t, totalPotential Vᵢ (WithLp.toLp 2 fun i : Fin d ↦
          x i + piGluedWienerProcess (Fin d) i s.toNNReal ω))) ≤ 1 := by
        rw [Real.exp_le_one_iff, neg_nonpos]
        exact intervalIntegral.integral_nonneg ht.le fun _ _ ↦ hV.totalPotential_nonneg hm _
      have hexp_le : ‖Real.exp (-(∫ s in (0 : ℝ)..t,
          totalPotential Vᵢ (WithLp.toLp 2 fun i : Fin d ↦
            x i + piGluedWienerProcess (Fin d) i s.toNNReal ω)))‖ₑ ≤ 1 := by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _)]
        exact ENNReal.ofReal_le_one.mpr hexp1
      simpa using mul_le_mul' hexp_le (le_rfl : ‖f₀ _‖ₑ ≤ ‖f₀ _‖ₑ)
  have hvol_lt : (∫⁻ y, ‖f₀ y‖ₑ ∂volume) < ⊤ := by
    have hf₀_mem : MemLp f₀ 1 volume := hf.ae_eq hf.aestronglyMeasurable.ae_eq_mk
    rw [← eLpNorm_one_eq_lintegral_eNorm hf₀_meas.aestronglyMeasurable]
    exact hf₀_mem.eLpNorm_lt_top
  exact (lintegral_mono hle_exp).trans_lt
    ((lintegral_displaced_piGluedWienerProcess_le ht x hf₀_meas.eNorm).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvol_lt))

/-- Integrability of the Feynman–Kac integrand of `|hf.aestronglyMeasurable.mk f|`. -/
theorem integrable_schrodingerSemigroup_abs_of_memLp
    {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ} {m M α : ℝ} (hV : IsCoordPotential Vᵢ m M α)
    (hm : 0 ≤ m) {t : ℝ} (ht : 0 < t) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemLp f 1 volume) (x : EuclideanSpace ℝ (Fin d)) :
    let f₀ := hf.aestronglyMeasurable.mk f
    Integrable (fun ω ↦ Real.exp (-(∫ s in (0 : ℝ)..t,
      totalPotential Vᵢ
        (WithLp.toLp 2 fun i : Fin d ↦ x i + piGluedWienerProcess (Fin d) i s.toNNReal ω))) *
      |f₀ (WithLp.toLp 2 fun i : Fin d ↦ x i + piGluedWienerProcess (Fin d) i t.toNNReal ω)|)
      (piGluedWienerMeasure (Fin d)) := by
  intro f₀
  have hf₀_meas : Measurable f₀ := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hm_int := (measurable_schrodingerSemigroup_integrand hV t
    (continuous_abs.measurable.comp hf₀_meas)).comp
    ((measurable_const : Measurable (fun _ ↦ x)).prodMk measurable_id)
  refine ⟨hm_int.aestronglyMeasurable, ?_⟩
  have hbase := integrable_schrodingerSemigroup_of_memLp hV hm ht hf x
  have hnorm : (∫⁻ ω, ‖Real.exp (-(∫ s in (0 : ℝ)..t,
        totalPotential Vᵢ (WithLp.toLp 2 fun i : Fin d ↦
          x i + piGluedWienerProcess (Fin d) i s.toNNReal ω))) *
      |f₀ (WithLp.toLp 2 fun i : Fin d ↦ x i + piGluedWienerProcess (Fin d) i t.toNNReal ω)|‖ₑ
      ∂piGluedWienerMeasure (Fin d)) =
      ∫⁻ ω, ‖Real.exp (-(∫ s in (0 : ℝ)..t, totalPotential Vᵢ (WithLp.toLp 2 fun i : Fin d ↦
        x i + piGluedWienerProcess (Fin d) i s.toNNReal ω))) *
      f₀ (WithLp.toLp 2 fun i : Fin d ↦ x i + piGluedWienerProcess (Fin d) i t.toNNReal ω)‖ₑ
      ∂piGluedWienerMeasure (Fin d) :=
    lintegral_congr fun ω ↦ by simp [Real.eNorm_eq_ofReal_abs]
  rw [HasFiniteIntegral, hnorm]
  exact hbase.hasFiniteIntegral

/-- For `t > 0` and any `MemLp f 1 volume` on `ℝ^d`, `schrodingerSemigroup Vᵢ t f x` agrees
everywhere with its evaluation on the Borel representative `hf.aestronglyMeasurable.mk f`. -/
theorem schrodingerSemigroup_eq_mk
    (Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) {t : ℝ} (ht : 0 < t)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemLp f 1 volume) (x : EuclideanSpace ℝ (Fin d)) :
    schrodingerSemigroup Vᵢ t f x =
      schrodingerSemigroup Vᵢ t (hf.aestronglyMeasurable.mk f) x := by
  let X : (Fin d → ℕ → C(unitInterval, ℝ)) → EuclideanSpace ℝ (Fin d) :=
    fun ω ↦ WithLp.toLp 2 fun i : Fin d ↦ x i + piGluedWienerProcess (Fin d) i t.toNNReal ω
  have hX_meas : Measurable X :=
    (PiLp.continuous_toLp 2 fun _ : Fin d ↦ ℝ).measurable.comp (Measurable.of_eval fun i ↦
      measurable_const.add
        ((measurable_gluedWienerProcess t.toNNReal).comp (measurable_pi_apply i)))
  have hAC := map_displaced_piGluedWienerProcess_absolutelyContinuous x ht
  have hf_ae := ae_of_ae_map hX_meas.aemeasurable (hAC.ae_le hf.aestronglyMeasurable.ae_eq_mk)
  rw [schrodingerSemigroup_def, schrodingerSemigroup_def]
  exact integral_congr_ae (hf_ae.mono fun _ hω ↦ congrArg _ hω)

/-- Integrability of the Feynman–Kac integrand of `totalPotential Vᵢ ^ a` at any `t ≥ 0` under
`IsCoordPotential Vᵢ m M α` (`0 ≤ m`, `0 ≤ M`, `0 < α`, `0 < a`). -/
theorem integrable_schrodingerSemigroup_totalPotential_rpow
    {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ} {m M α : ℝ} (hV : IsCoordPotential Vᵢ m M α)
    (hm : 0 ≤ m) (hM : 0 ≤ M) (hα : 0 < α) {a : ℝ} (ha : 0 < a) {t : ℝ} (ht : 0 ≤ t)
    (y : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ω ↦ Real.exp (-(∫ s in (0 : ℝ)..t,
      totalPotential Vᵢ
        (WithLp.toLp 2 fun i : Fin d ↦ y i + piGluedWienerProcess (Fin d) i s.toNNReal ω))) *
      totalPotential Vᵢ
        (WithLp.toLp 2 fun i : Fin d ↦ y i + piGluedWienerProcess (Fin d) i t.toNNReal ω) ^ a)
      (piGluedWienerMeasure (Fin d)) := by
  have hm_int := (measurable_schrodingerSemigroup_integrand hV t
    (hV.measurable_totalPotential.pow_const a)).comp
    ((measurable_const : Measurable (fun _ ↦ y)).prodMk measurable_id)
  by_cases hd : d = 0
  · subst hd
    simp_rw [totalPotential_apply, Finset.univ_eq_empty, Finset.sum_empty,
      Real.zero_rpow ha.ne', mul_zero]
    exact integrable_zero _ _ _
  · have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hd)
    have hcoord_int (i : Fin d) : Integrable (fun ω ↦
        |y i + piGluedWienerProcess (Fin d) i t.toNNReal ω| ^ (α * a))
        (piGluedWienerMeasure (Fin d)) := by
      have hW := isIndepPreBrownian_piGluedWienerProcess (Fin d)
      have hlaw := gaussianReal_const_add ((hW.coord i).hasLaw_eval t.toNNReal) (y i)
      have hp_pos : 0 < α * a := mul_pos hα ha
      have hmem : MemLp (id : ℝ → ℝ) (ENNReal.ofReal (α * a))
          (gaussianReal (0 + y i) t.toNNReal) :=
        memLp_id_gaussianReal' (ENNReal.ofReal (α * a)) ENNReal.ofReal_ne_top
      have hint_g : Integrable (fun u : ℝ ↦ |u| ^ (α * a))
          (gaussianReal (0 + y i) t.toNNReal) := by
        have h := hmem.integrable_norm_rpow
          (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top
        simpa [ENNReal.toReal_ofReal hp_pos.le, Real.norm_eq_abs] using h
      exact hlaw.integrable_comp hint_g
    have hsum_int : Integrable (fun ω ↦ (M * (d : ℝ)) ^ a * ∑ i : Fin d,
        |y i + piGluedWienerProcess (Fin d) i t.toNNReal ω| ^ (α * a))
        (piGluedWienerMeasure (Fin d)) :=
      (integrable_finsetSum Finset.univ fun i _ ↦ hcoord_int i).const_mul _
    refine hsum_int.mono' hm_int.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    let z : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 fun i : Fin d ↦ y i + piGluedWienerProcess (Fin d) i t.toNNReal ω
    have hnn : 0 ≤ Real.exp (-(∫ s in (0 : ℝ)..t, totalPotential Vᵢ (WithLp.toLp 2 fun i : Fin d ↦
        y i + piGluedWienerProcess (Fin d) i s.toNNReal ω))) * totalPotential Vᵢ z ^ a :=
      mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (hV.totalPotential_nonneg hm z) a)
    rw [Real.norm_of_nonneg hnn]
    have hexp1 : Real.exp (-(∫ s in (0 : ℝ)..t, totalPotential Vᵢ (WithLp.toLp 2 fun i : Fin d ↦
        y i + piGluedWienerProcess (Fin d) i s.toNNReal ω))) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_nonpos]
      exact intervalIntegral.integral_nonneg ht fun _ _ ↦ hV.totalPotential_nonneg hm _
    refine (mul_le_of_le_one_left (Real.rpow_nonneg (hV.totalPotential_nonneg hm z) a) hexp1).trans
      ?_
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i : Fin d ↦ |z i| ^ α)
    have hpot_le : totalPotential Vᵢ z ≤ (M * (d : ℝ)) * (|z i₀| ^ α) := by
      rw [totalPotential_apply]
      calc ∑ i : Fin d, Vᵢ i z
          ≤ ∑ i : Fin d, M * |z i| ^ α := Finset.sum_le_sum fun i _ ↦ hV.upper_bound i z
        _ = M * ∑ i : Fin d, |z i| ^ α := (Finset.mul_sum _ _ _).symm
        _ ≤ M * ((d : ℝ) * |z i₀| ^ α) := mul_le_mul_of_nonneg_left (by
            calc ∑ i : Fin d, |z i| ^ α
                ≤ ∑ _i : Fin d, |z i₀| ^ α := Finset.sum_le_sum fun i _ ↦ by
                    rw [← hi₀]; exact Finset.le_sup' (fun j : Fin d ↦ |z j| ^ α) (Finset.mem_univ i)
              _ = (d : ℝ) * |z i₀| ^ α := by
                    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]) hM
        _ = (M * (d : ℝ)) * |z i₀| ^ α := by ring
    calc totalPotential Vᵢ z ^ a
        ≤ ((M * (d : ℝ)) * |z i₀| ^ α) ^ a :=
          Real.rpow_le_rpow (hV.totalPotential_nonneg hm z) hpot_le ha.le
      _ = (M * (d : ℝ)) ^ a * |z i₀| ^ (α * a) := by
          rw [Real.mul_rpow (mul_nonneg hM (Nat.cast_nonneg d)) (Real.rpow_nonneg (abs_nonneg _) _),
            ← Real.rpow_mul (abs_nonneg _)]
      _ ≤ (M * (d : ℝ)) ^ a * ∑ i : Fin d, |z i| ^ (α * a) := mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun i _ ↦ Real.rpow_nonneg (abs_nonneg (z i)) (α * a))
            (Finset.mem_univ i₀))
          (Real.rpow_nonneg (mul_nonneg hM (Nat.cast_nonneg d)) _)

end GaussianDominationAndIntegrability

section AdjointAndDuality

variable {d : ℕ}

/-- Extended-nonnegative adjoint Riesz potential `L^{-a}(V^a)(y) : ℝ≥0∞` integrating over
`t ∈ (0, ∞)` against `t^{a - 1} / Γ(a)`. -/
def adjointRieszPotentialENN (Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (a : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ∫⁻ t in Set.Ioi (0 : ℝ),
    ENNReal.ofReal (t ^ (a - 1) / Real.Gamma a) *
      schrodingerSemigroupENN Vᵢ t (fun z ↦ ENNReal.ofReal (totalPotential Vᵢ z ^ a)) y

/-- Definitional unfolding of `adjointRieszPotentialENN`. -/
theorem adjointRieszPotentialENN_def (Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (a : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    adjointRieszPotentialENN Vᵢ a y =
      ∫⁻ t in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (t ^ (a - 1) / Real.Gamma a) *
          schrodingerSemigroupENN Vᵢ t (fun z ↦ ENNReal.ofReal (totalPotential Vᵢ z ^ a)) y :=
  rfl

/-- `AEStronglyMeasurable` of `rieszTransform Vᵢ a f` on `ℝ^d` whenever `Vᵢ` satisfies
`IsCoordPotential` and `f ∈ L¹(ℝ^d)`. -/
theorem aestronglyMeasurable_rieszTransform
    {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ} {m M α : ℝ} (hV : IsCoordPotential Vᵢ m M α)
    {a : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemLp f 1 volume) :
    AEStronglyMeasurable (rieszTransform Vᵢ a f) volume := by
  let f₀ := hf.aestronglyMeasurable.mk f
  have hf₀_meas : Measurable f₀ := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  let integrand : (ℝ × EuclideanSpace ℝ (Fin d)) × (Fin d → ℕ → C(unitInterval, ℝ)) → ℝ :=
    fun p ↦ Real.exp (-(∫ s : ℝ, (if 0 < s ∧ s ≤ p.1.1 then
      totalPotential Vᵢ (WithLp.toLp 2 fun i : Fin d ↦
        p.1.2 i + piGluedWienerProcess (Fin d) i s.toNNReal p.2) else 0) ∂volume)) *
      f₀ (WithLp.toLp 2 fun i : Fin d ↦
        p.1.2 i + piGluedWienerProcess (Fin d) i p.1.1.toNNReal p.2)
  have hm_int : Measurable integrand :=
    (measurable_exp_pathIntegral_joint (measurable_piGluedWienerProcess_uncurry d)
      hV.measurable_totalPotential).mul
      (hf₀_meas.comp ((PiLp.continuous_toLp 2 fun _ : Fin d ↦ ℝ).measurable.comp
        (Measurable.of_eval fun i ↦
          ((EuclideanSpace.proj i).continuous.measurable.comp
            (measurable_snd.comp measurable_fst)).add
            ((measurable_piGluedWienerProcess_uncurry d i).comp
              ((continuous_real_toNNReal.measurable.comp
                (measurable_fst.comp measurable_fst)).prodMk measurable_snd)))))
  have hsm_semi : StronglyMeasurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      ∫ ω, integrand (q, ω) ∂piGluedWienerMeasure (Fin d)) :=
    hm_int.stronglyMeasurable.integral_prod_right
  let K : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
    (∫ ω, integrand ((t, x), ω) ∂piGluedWienerMeasure (Fin d)) * t ^ (a - 1)
  have hsm_int : StronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ∫ t in Set.Ioi (0 : ℝ), K t x) :=
    ((hsm_semi.measurable.mul
      (measurable_fst.pow_const (a - 1))).stronglyMeasurable.integral_prod_left
      (μ := volume.restrict (Set.Ioi (0 : ℝ))))
  have heq : rieszTransform Vᵢ a f =
      fun x ↦ (totalPotential Vᵢ x ^ a / Real.Gamma a) * ∫ t in Set.Ioi (0 : ℝ), K t x := by
    ext x; rw [rieszTransform_def]; congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    rw [schrodingerSemigroup_eq_mk Vᵢ ht hf x, schrodingerSemigroup_def]
    dsimp only [K, integrand]; congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
      simp [intervalIntegral_eq_integral_ite ht.le, f₀])
  rw [heq]
  exact (((hV.measurable_totalPotential.pow_const a).div_const
    (Real.Gamma a)).stronglyMeasurable.mul hsm_int).aestronglyMeasurable

/-- **$L^1$ duality estimate via `adjointRieszPotentialENN`**:
if `0 ≤ m`, `0 < a`, `adjointRieszPotentialENN Vᵢ a ≤ ENNReal.ofReal C` a.e., and `f ∈ L¹(ℝ^d)`,
then `eLpNorm (rieszTransform Vᵢ a f) 1 volume ≤ ENNReal.ofReal C * eLpNorm f 1 volume`. -/
theorem eLpNorm_rieszTransform_le_of_adjointENN_le
    {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ} {m M α : ℝ} (hV : IsCoordPotential Vᵢ m M α)
    (hm : 0 ≤ m) {a C : ℝ} (ha : 0 < a)
    (hAdj : ∀ᵐ y ∂volume, adjointRieszPotentialENN Vᵢ a y ≤ ENNReal.ofReal C)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemLp f 1 volume) :
    eLpNorm (rieszTransform Vᵢ a f) 1 volume ≤ ENNReal.ofReal C * eLpNorm f 1 volume := by
  let f₀ := hf.aestronglyMeasurable.mk f
  have hf₀_meas : Measurable f₀ := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  let g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun y ↦ ‖f₀ y‖ₑ
  have hg_meas : Measurable g := hf₀_meas.eNorm
  let va : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (totalPotential Vᵢ z ^ a)
  have hva_meas : Measurable va := (hV.measurable_totalPotential.pow_const a).ennreal_ofReal
  obtain ⟨S_g, hm_Sg, hSg_eq⟩ :=
    measurable_schrodingerSemigroupENN_joint hV.measurable_totalPotential hg_meas
  obtain ⟨S_va, hm_Sva, hSva_eq⟩ :=
    measurable_schrodingerSemigroupENN_joint hV.measurable_totalPotential hva_meas
  have hGamma : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
  have hpt (x : EuclideanSpace ℝ (Fin d)) :
      ‖rieszTransform Vᵢ a f x‖ₑ ≤ ∫⁻ t in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (t ^ (a - 1) / Real.Gamma a) * (va x * S_g (t, x)) := by
    rw [rieszTransform_def, eNorm_mul, Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (div_nonneg (Real.rpow_nonneg (hV.totalPotential_nonneg hm x) a) hGamma.le)]
    have hle_t : ‖∫ t in Set.Ioi (0 : ℝ), schrodingerSemigroup Vᵢ t f x * t ^ (a - 1)‖ₑ ≤
        ∫⁻ t in Set.Ioi (0 : ℝ), S_g (t, x) * ENNReal.ofReal (t ^ (a - 1)) := by
      refine (eNorm_integral_le_lintegral_eNorm _).trans
        (setLIntegral_mono' measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_)
      rw [eNorm_mul, Real.eNorm_eq_ofReal_abs (t ^ (a - 1)),
        abs_of_nonneg (Real.rpow_nonneg ht.le (a - 1)), hSg_eq t ht.le x,
        schrodingerSemigroup_eq_mk Vᵢ ht hf x, schrodingerSemigroup_def,
        schrodingerSemigroupENN_def]
      refine mul_le_mul' ((eNorm_integral_le_lintegral_eNorm _).trans
        (lintegral_mono fun ω ↦ ?_)) le_rfl
      rw [eNorm_mul]
      refine mul_le_mul' ?_ le_rfl
      rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _)]
    have hm_t : Measurable (fun t : ℝ ↦ S_g (t, x) * ENNReal.ofReal (t ^ (a - 1))) :=
      (hm_Sg.comp (measurable_id.prodMk measurable_const)).mul
        ((measurable_id.pow_const (a - 1)).ennreal_ofReal)
    calc ENNReal.ofReal (totalPotential Vᵢ x ^ a / Real.Gamma a) *
          ‖∫ t in Set.Ioi (0 : ℝ), schrodingerSemigroup Vᵢ t f x * t ^ (a - 1)‖ₑ
        ≤ ENNReal.ofReal (totalPotential Vᵢ x ^ a / Real.Gamma a) *
            ∫⁻ t in Set.Ioi (0 : ℝ), S_g (t, x) * ENNReal.ofReal (t ^ (a - 1)) :=
          mul_le_mul' le_rfl hle_t
      _ = ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (totalPotential Vᵢ x ^ a / Real.Gamma a) *
            (S_g (t, x) * ENNReal.ofReal (t ^ (a - 1))) :=
          (lintegral_const_mul _ hm_t).symm
      _ = ∫⁻ t in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (t ^ (a - 1) / Real.Gamma a) * (va x * S_g (t, x)) := by
          refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
          rw [div_eq_mul_inv,
            ENNReal.ofReal_mul (Real.rpow_nonneg (hV.totalPotential_nonneg hm x) a),
            div_eq_mul_inv, ENNReal.ofReal_mul (Real.rpow_nonneg ht.le (a - 1))]
          change (va x * ENNReal.ofReal (Real.Gamma a)⁻¹) *
              (S_g (t, x) * ENNReal.ofReal (t ^ (a - 1))) =
            (ENNReal.ofReal (t ^ (a - 1)) * ENNReal.ofReal (Real.Gamma a)⁻¹) * (va x * S_g (t, x))
          ring
  have hm_F1 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      ENNReal.ofReal (p.2 ^ (a - 1) / Real.Gamma a) * (va p.1 * S_g (p.2, p.1))) :=
    (((measurable_snd.pow_const (a - 1)).div_const _).ennreal_ofReal).mul
      ((hva_meas.comp measurable_fst).mul (hm_Sg.comp (measurable_snd.prodMk measurable_fst)))
  have hm_F2 : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (p.1 ^ (a - 1) / Real.Gamma a) * (g p.2 * S_va (p.1, p.2))) :=
    (((measurable_fst.pow_const (a - 1)).div_const _).ennreal_ofReal).mul
      ((hg_meas.comp measurable_snd).mul hm_Sva)
  have heLp_f : eLpNorm f 1 volume = ∫⁻ y, g y ∂volume := by
    rw [eLpNorm_congr_ae hf.aestronglyMeasurable.ae_eq_mk,
      eLpNorm_one_eq_lintegral_eNorm hf₀_meas.aestronglyMeasurable]
  rw [eLpNorm_one_eq_lintegral_eNorm (aestronglyMeasurable_rieszTransform hV hf), heLp_f]
  calc ∫⁻ x : EuclideanSpace ℝ (Fin d), ‖rieszTransform Vᵢ a f x‖ₑ ∂volume
      ≤ ∫⁻ x : EuclideanSpace ℝ (Fin d), ∫⁻ t in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (t ^ (a - 1) / Real.Gamma a) * (va x * S_g (t, x)) ∂volume :=
        lintegral_mono hpt
    _ = ∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ x : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal (t ^ (a - 1) / Real.Gamma a) * (va x * S_g (t, x)) ∂volume :=
        (lintegral_prod _ hm_F1.aemeasurable).symm.trans (lintegral_prod_symm' _ hm_F1)
    _ = ∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ y : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal (t ^ (a - 1) / Real.Gamma a) * (g y * S_va (t, y)) ∂volume := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
        have hm1 : Measurable (fun x ↦ va x * S_g (t, x)) :=
          hva_meas.mul (hm_Sg.comp ((measurable_const : Measurable fun _ ↦ t).prodMk measurable_id))
        have hm2 : Measurable (fun y ↦ g y * S_va (t, y)) :=
          hg_meas.mul (hm_Sva.comp ((measurable_const : Measurable fun _ ↦ t).prodMk measurable_id))
        rw [lintegral_const_mul _ hm1, lintegral_const_mul _ hm2]
        congr 1
        calc ∫⁻ x, va x * S_g (t, x) ∂volume
            = ∫⁻ x, va x * schrodingerSemigroupENN Vᵢ t g x ∂volume :=
              lintegral_congr fun x ↦ by rw [hSg_eq t ht.le x]
          _ = ∫⁻ y, g y * schrodingerSemigroupENN Vᵢ t va y ∂volume :=
              lintegral_mul_schrodingerSemigroupENN_symm hV.measurable_totalPotential
                hg_meas hva_meas ht.le
          _ = ∫⁻ y, g y * S_va (t, y) ∂volume :=
              lintegral_congr fun y ↦ by rw [hSva_eq t ht.le y]
    _ = ∫⁻ y : EuclideanSpace ℝ (Fin d), ∫⁻ t in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (t ^ (a - 1) / Real.Gamma a) * (g y * S_va (t, y)) ∂volume :=
        (lintegral_prod _ hm_F2.aemeasurable).symm.trans (lintegral_prod_symm' _ hm_F2)
    _ = ∫⁻ y : EuclideanSpace ℝ (Fin d), g y * adjointRieszPotentialENN Vᵢ a y ∂volume := by
        refine lintegral_congr fun y ↦ ?_
        have hm_y : Measurable (fun t : ℝ ↦
            ENNReal.ofReal (t ^ (a - 1) / Real.Gamma a) * S_va (t, y)) :=
          (((measurable_id.pow_const (a - 1)).div_const _).ennreal_ofReal).mul
            (hm_Sva.comp (measurable_id.prodMk measurable_const))
        rw [adjointRieszPotentialENN_def]
        trans ∫⁻ t in Set.Ioi (0 : ℝ),
            g y * (ENNReal.ofReal (t ^ (a - 1) / Real.Gamma a) * S_va (t, y))
        · refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_; ring
        rw [lintegral_const_mul _ hm_y]
        congr 1
        refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
        rw [hSva_eq t ht.le y]
    _ ≤ ∫⁻ y : EuclideanSpace ℝ (Fin d), g y * ENNReal.ofReal C ∂volume :=
        lintegral_mono_ae (hAdj.mono fun y hy ↦ mul_le_mul' le_rfl hy)
    _ = ENNReal.ofReal C * ∫⁻ y, g y ∂volume := by
        simp_rw [mul_comm (g _)]; exact lintegral_const_mul _ hg_meas

/-- Membership of `rieszTransform Vᵢ a f` in `L¹(ℝ^d)` under `adjointRieszPotentialENN`
domination. -/
theorem memLp_rieszTransform_of_adjointENN_le
    {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ} {m M α : ℝ} (hV : IsCoordPotential Vᵢ m M α)
    (hm : 0 ≤ m) {a C : ℝ} (ha : 0 < a)
    (hAdj : ∀ᵐ y ∂volume, adjointRieszPotentialENN Vᵢ a y ≤ ENNReal.ofReal C)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemLp f 1 volume) :
    MemLp (rieszTransform Vᵢ a f) 1 volume :=
  (eLpNorm_rieszTransform_le_of_adjointENN_le hV hm ha hAdj hf).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)

/-- Bochner $L^1$ norm bound `∫ x, |R_V^a f x| ≤ C * ∫ x, |f x|` under `adjointRieszPotentialENN`
domination. -/
theorem integral_abs_rieszTransform_le_of_adjointENN_le
    {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ} {m M α : ℝ} (hV : IsCoordPotential Vᵢ m M α)
    (hm : 0 ≤ m) {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (hAdj : ∀ᵐ y ∂volume, adjointRieszPotentialENN Vᵢ a y ≤ ENNReal.ofReal C)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemLp f 1 volume) :
    ∫ x : EuclideanSpace ℝ (Fin d), |rieszTransform Vᵢ a f x| ∂volume ≤
      C * ∫ x : EuclideanSpace ℝ (Fin d), |f x| ∂volume := by
  have hmem := memLp_rieszTransform_of_adjointENN_le hV hm ha hAdj hf
  have htoReal : (eLpNorm (rieszTransform Vᵢ a f) 1 volume).toReal ≤
      (ENNReal.ofReal C * eLpNorm f 1 volume).toReal :=
    ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eLpNorm_lt_top.ne)
      (eLpNorm_rieszTransform_le_of_adjointENN_le hV hm ha hAdj hf)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] at htoReal
  have heq_abs (u : EuclideanSpace ℝ (Fin d) → ℝ) (hu : AEStronglyMeasurable u volume) :
      (eLpNorm u 1 volume).toReal = ∫ x : EuclideanSpace ℝ (Fin d), |u x| ∂volume := by
    rw [eLpNorm_one_eq_lintegral_eNorm hu, integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ abs_nonneg _) (continuous_abs.comp_aestronglyMeasurable hu)]
    simp_rw [Real.eNorm_eq_ofReal_abs]
  rwa [heq_abs _ hmem.aestronglyMeasurable, heq_abs _ hf.aestronglyMeasurable] at htoReal

/-- Identification of `adjointRieszPotentialENN` with
`ENNReal.ofReal (adjointRieszPotential Vᵢ a 1 y)` whenever the outer `t`-integral is
`IntegrableOn (Set.Ioi 0)`. -/
theorem adjointRieszPotentialENN_eq_ofReal_adjointRieszPotential
    {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ} {m M α : ℝ} (hV : IsCoordPotential Vᵢ m M α)
    (hm : 0 ≤ m) (hM : 0 ≤ M) (hα : 0 < α) {a : ℝ} (ha : 0 < a)
    (y : EuclideanSpace ℝ (Fin d))
    (hInt : IntegrableOn (fun t : ℝ ↦
      schrodingerSemigroup Vᵢ t (fun z ↦ totalPotential Vᵢ z ^ a) y * t ^ (a - 1))
      (Set.Ioi (0 : ℝ))) :
    adjointRieszPotentialENN Vᵢ a y =
      ENNReal.ofReal (adjointRieszPotential Vᵢ a (fun _ ↦ 1) y) := by
  have hGamma : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
  have hinner : ∀ t ∈ Set.Ioi (0 : ℝ),
      schrodingerSemigroupENN Vᵢ t (fun z ↦ ENNReal.ofReal (totalPotential Vᵢ z ^ a)) y =
        ENNReal.ofReal (schrodingerSemigroup Vᵢ t (fun z ↦ totalPotential Vᵢ z ^ a) y) := by
    intro t (ht : 0 < t)
    rw [schrodingerSemigroupENN_def, schrodingerSemigroup_def]
    have hint := integrable_schrodingerSemigroup_totalPotential_rpow hV hm hM hα ha ht.le y
    have hnn : 0 ≤ᵐ[piGluedWienerMeasure (Fin d)] fun ω ↦
        Real.exp (-(∫ s in (0 : ℝ)..t, totalPotential Vᵢ
          (WithLp.toLp 2 fun i : Fin d ↦ y i + piGluedWienerProcess (Fin d) i s.toNNReal ω))) *
        totalPotential Vᵢ
          (WithLp.toLp 2 fun i : Fin d ↦ y i + piGluedWienerProcess (Fin d) i t.toNNReal ω) ^ a :=
      Eventually.of_forall fun _ ↦
        mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (hV.totalPotential_nonneg hm _) a)
    rw [ofReal_integral_eq_lintegral_ofReal hint hnn]
    exact lintegral_congr fun ω ↦ (ENNReal.ofReal_mul (Real.exp_pos _).le).symm
  rw [adjointRieszPotentialENN_def, adjointRieszPotential_one_eq]
  have hcongr : (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ (a - 1) / Real.Gamma a) *
        schrodingerSemigroupENN Vᵢ t (fun z ↦ ENNReal.ofReal (totalPotential Vᵢ z ^ a)) y) =
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal ((Real.Gamma a)⁻¹ *
        (schrodingerSemigroup Vᵢ t (fun z ↦ totalPotential Vᵢ z ^ a) y * t ^ (a - 1))) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    rw [hinner t ht, ← ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg ht.le (a - 1)) hGamma.le)]
    congr 1; ring
  have hnn_t : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), 0 ≤ (Real.Gamma a)⁻¹ *
      (schrodingerSemigroup Vᵢ t (fun z ↦ totalPotential Vᵢ z ^ a) y * t ^ (a - 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    refine mul_nonneg (inv_nonneg.mpr hGamma.le) (mul_nonneg ?_ (Real.rpow_nonneg ht.le (a - 1)))
    exact schrodingerSemigroup_nonneg Vᵢ t
      (fun z ↦ Real.rpow_nonneg (hV.totalPotential_nonneg hm z) a) y
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal (hInt.const_mul (Real.Gamma a)⁻¹) hnn_t,
    integral_const_mul]

private lemma adjointRieszPotentialENN_ae_le_of_adjoint_le
    {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ} {m M α : ℝ} (hV : IsCoordPotential Vᵢ m M α)
    (hm : 0 ≤ m) (hM : 0 ≤ M) (hα : 0 < α) {a C : ℝ} (ha : 0 < a)
    (hAdj : ∀ y : EuclideanSpace ℝ (Fin d), adjointRieszPotential Vᵢ a (fun _ ↦ 1) y ≤ C)
    (hInt : ∀ᵐ y ∂volume, IntegrableOn (fun t : ℝ ↦
      schrodingerSemigroup Vᵢ t (fun z ↦ totalPotential Vᵢ z ^ a) y * t ^ (a - 1))
      (Set.Ioi (0 : ℝ))) :
    ∀ᵐ y ∂volume, adjointRieszPotentialENN Vᵢ a y ≤ ENNReal.ofReal C := by
  filter_upwards [hInt] with y hy
  rw [adjointRieszPotentialENN_eq_ofReal_adjointRieszPotential hV hm hM hα ha y hy]
  exact ENNReal.ofReal_le_ofReal (hAdj y)

/-- **$L^1$ duality reduction (Bochner adjoint form)**:
if `IsCoordPotential Vᵢ m M α` (`0 ≤ m`, `0 ≤ M`, `0 < α`), `0 < a`,
`adjointRieszPotential Vᵢ a 1 y ≤ C`, and `t ↦ e^{-tL}(V^a)(y) t^{a - 1}` is `IntegrableOn (Ioi 0)`
for a.e. `y`, then
`eLpNorm (rieszTransform Vᵢ a f) 1 volume ≤ ENNReal.ofReal C * eLpNorm f 1 volume`. -/
theorem eLpNorm_rieszTransform_le_of_adjoint_le
    {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ} {m M α : ℝ} (hV : IsCoordPotential Vᵢ m M α)
    (hm : 0 ≤ m) (hM : 0 ≤ M) (hα : 0 < α) {a C : ℝ} (ha : 0 < a)
    (hAdj : ∀ y : EuclideanSpace ℝ (Fin d), adjointRieszPotential Vᵢ a (fun _ ↦ 1) y ≤ C)
    (hInt : ∀ᵐ y ∂volume, IntegrableOn (fun t : ℝ ↦
      schrodingerSemigroup Vᵢ t (fun z ↦ totalPotential Vᵢ z ^ a) y * t ^ (a - 1))
      (Set.Ioi (0 : ℝ)))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemLp f 1 volume) :
    eLpNorm (rieszTransform Vᵢ a f) 1 volume ≤ ENNReal.ofReal C * eLpNorm f 1 volume :=
  eLpNorm_rieszTransform_le_of_adjointENN_le hV hm ha
    (adjointRieszPotentialENN_ae_le_of_adjoint_le hV hm hM hα ha hAdj hInt) hf

/-- `MemLp (rieszTransform Vᵢ a f) 1 volume` under Bochner adjoint domination. -/
theorem memLp_rieszTransform_of_adjoint_le
    {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ} {m M α : ℝ} (hV : IsCoordPotential Vᵢ m M α)
    (hm : 0 ≤ m) (hM : 0 ≤ M) (hα : 0 < α) {a C : ℝ} (ha : 0 < a)
    (hAdj : ∀ y : EuclideanSpace ℝ (Fin d), adjointRieszPotential Vᵢ a (fun _ ↦ 1) y ≤ C)
    (hInt : ∀ᵐ y ∂volume, IntegrableOn (fun t : ℝ ↦
      schrodingerSemigroup Vᵢ t (fun z ↦ totalPotential Vᵢ z ^ a) y * t ^ (a - 1))
      (Set.Ioi (0 : ℝ)))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemLp f 1 volume) :
    MemLp (rieszTransform Vᵢ a f) 1 volume :=
  (eLpNorm_rieszTransform_le_of_adjoint_le hV hm hM hα ha hAdj hInt hf).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)

/-- Bochner $L^1$ norm bound `∫ x, |R_V^a f x| ≤ C * ∫ x, |f x|` under Bochner adjoint
domination. -/
theorem integral_abs_rieszTransform_le_of_adjoint_le
    {Vᵢ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ} {m M α : ℝ} (hV : IsCoordPotential Vᵢ m M α)
    (hm : 0 ≤ m) (hM : 0 ≤ M) (hα : 0 < α) {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (hAdj : ∀ y : EuclideanSpace ℝ (Fin d), adjointRieszPotential Vᵢ a (fun _ ↦ 1) y ≤ C)
    (hInt : ∀ᵐ y ∂volume, IntegrableOn (fun t : ℝ ↦
      schrodingerSemigroup Vᵢ t (fun z ↦ totalPotential Vᵢ z ^ a) y * t ^ (a - 1))
      (Set.Ioi (0 : ℝ)))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemLp f 1 volume) :
    ∫ x : EuclideanSpace ℝ (Fin d), |rieszTransform Vᵢ a f x| ∂volume ≤
      C * ∫ x : EuclideanSpace ℝ (Fin d), |f x| ∂volume :=
  integral_abs_rieszTransform_le_of_adjointENN_le hV hm ha hC
    (adjointRieszPotentialENN_ae_le_of_adjoint_le hV hm hM hα ha hAdj hInt) hf

end AdjointAndDuality

end Papers.arxiv_2405_01415
