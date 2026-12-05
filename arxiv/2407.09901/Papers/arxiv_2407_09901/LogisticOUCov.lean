module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baoquan Zhou, Hao Wang, Tianxu Wang, Daqing
   Jiang, "Stochastic generalized Kolmogorov systems with small diffusion: II. Explicit
   approximations for periodic solutions in distribution", arXiv:2407.09901,
   https://arxiv.org/abs/2407.09901. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2407_09901.Defs
public import Papers.arxiv_2407_09901.Errata
public import Papers.arxiv_2407_09901.LinearPeriodicSDE
public import Papers.arxiv_2407_09901.LogisticOU
public import Papers.arxiv_2407_09901.PNOA
public import Papers.arxiv_2407_09901.PeriodicCovariance
public import Papers.arxiv_2407_09901.StandardEquations

import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 5 (Part 2): Explicit Periodic Covariances, Remark 1, Remark 5, and Example 5.1

Formalizes the remainder of Section 5 (`SPSD_approximation_II.tex` lines 1133--1338) and Remark 1
(, lines 299--301) of `arXiv:2407.09901` under standard Lean axioms:

1. **Harmonic noise and time-varying `\nabla_0(t)` (`L1133`--`L1155`)**:
   `logisticOUHarmonicNoise`, `logisticOUHbar11`, `logisticOUHbar12`, `logisticOUHbar22`,
   `logisticOUNabla0`, `logisticOUNabla0_eq_diffusionGramian`,
   `logisticOUNabla0_period_eq_errataNabla0`, `logisticOUNabla0_period_posDef`, and
   `pnoaGramianAtPeriod_logisticOU_posDef`.
2. **Explicit covariances `(5.5)`--`(5.7)` (`L1157`--`L1189`)**: `logisticOUInitCov`,
   `logisticOUInitCov11_simplified`, `logisticOUInitCov12_simplified`,
   `logisticOUInitCov_solves_lyapunov`, `logisticOUInitCov_eq_pnoaInitCov`,
   `logisticOUInitCov_posDef`, `logisticOUInitCov_posDef_iff_nabla0_posDef`, `logisticOUCov`,
   `logisticOUCov_eq_periodicCovariance`, `logisticOUCov_eq_pnoaCov`,
   `logisticOUCov_periodic`, and `logisticOUCov_posDef`.
3. **Remark 1, realization `(\otimes-1)` (`L1193`), and `m_0 = \overline{r}` note
   (, `L1325`--`L1334`)**: `rem1_logisticOU_degenerate_diffusion`,
   `logisticOU_linearized_sps`, and `logisticOU_equal_rate_posDef`.
4. **Remark 5 (, `L1195`--`L1224`)**: `mcSampleMean`, `mcSampleCovMatrix`,
   `mcMeanAvgRelError`, `mcCovAvgRelError`, `posSemidef_mcSampleCovMatrix`,
   `mcSampleCovMatrix_cauchy_schwarz`, nonnegativity, and zero-error characterizations.
5. **Example 5.1 (, `L1226`--`L1316`)**: `logisticOU_ex51_cases`,
   `logisticOU_ex51_caseI_bounds`, and `logisticOU_ex51_caseII_bounds`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped Matrix NNReal ENNReal Topology

namespace Papers.arxiv_2407_09901

/-! ### 1. Harmonic Noise and Time-Varying Diffusion Gramian `\nabla_0(t)` (`L1133`--`L1155`) -/

section HarmonicNoiseAndNabla0

/-- Constant equilibrium vector `\mathbf{X}^\star(t) = (\overline{r}/b, \overline{r})^\top`
written explicitly as a `Fin 2` vector. -/
theorem logisticOUXStar_eq_vec (rbar b t : ℝ) : logisticOUXStar rbar b t = ![rbar / b, rbar] := by
  ext i; fin_cases i <;> simp

/-- Harmonic periodic perturbation `\sigma(t) = \sigma_0 \sin(2\pi t / \theta)` (`L1133`). -/
def logisticOUHarmonicNoise (σ₀ θ t : ℝ) : ℝ := σ₀ * Real.sin (2 * Real.pi * t / θ)

theorem logisticOUHarmonicNoise_def :
    logisticOUHarmonicNoise = fun σ₀ θ t : ℝ ↦ σ₀ * Real.sin (2 * Real.pi * t / θ) := by rfl

@[simp, grind =]
theorem logisticOUHarmonicNoise_apply (σ₀ θ t : ℝ) :
    logisticOUHarmonicNoise σ₀ θ t = σ₀ * Real.sin (2 * Real.pi * t / θ) := by rfl

theorem continuous_logisticOUHarmonicNoise (σ₀ θ : ℝ) :
    Continuous (logisticOUHarmonicNoise σ₀ θ) := by
  rw [logisticOUHarmonicNoise_def]; fun_prop

theorem periodic_logisticOUHarmonicNoise (σ₀ : ℝ) {θ : ℝ} (hθ : θ ≠ 0) :
    Function.Periodic (logisticOUHarmonicNoise σ₀ θ) θ := fun t ↦ by
  simp only [logisticOUHarmonicNoise_apply]
  rw [show 2 * Real.pi * (t + θ) / θ = 2 * Real.pi * t / θ + 2 * Real.pi by field_simp [hθ],
    Real.sin_add_two_pi]

/-- Explicit time-dependent `(1, 1)` entry `\hbar_{11}(t)` of `\nabla_0(t)` (`L1141`--`L1143`). -/
def logisticOUHbar11 (rbar m₀ b σ₀ θ t : ℝ) : ℝ :=
  σ₀ ^ 2 * rbar ^ 2 / (4 * b ^ 2 * (rbar - m₀) ^ 2) *
    ((Real.exp (2 * m₀ * t) * (1 / m₀ - (m₀ * θ ^ 2 * Real.cos (4 * Real.pi * t / θ) +
        2 * Real.pi * θ * Real.sin (4 * Real.pi * t / θ)) / (m₀ ^ 2 * θ ^ 2 + 4 * Real.pi ^ 2)) -
      4 * Real.pi ^ 2 / (m₀ * (m₀ ^ 2 * θ ^ 2 + 4 * Real.pi ^ 2))) +
    (Real.exp (2 * rbar * t) * (1 / rbar - (rbar * θ ^ 2 * Real.cos (4 * Real.pi * t / θ) +
        2 * Real.pi * θ * Real.sin (4 * Real.pi * t / θ)) /
        (rbar ^ 2 * θ ^ 2 + 4 * Real.pi ^ 2)) -
      4 * Real.pi ^ 2 / (rbar * (rbar ^ 2 * θ ^ 2 + 4 * Real.pi ^ 2))) -
    4 * (Real.exp ((rbar + m₀) * t) * (1 / (rbar + m₀) - ((rbar + m₀) * θ ^ 2 *
        Real.cos (4 * Real.pi * t / θ) + 4 * Real.pi * θ * Real.sin (4 * Real.pi * t / θ)) /
        ((rbar + m₀) ^ 2 * θ ^ 2 + 16 * Real.pi ^ 2)) -
      16 * Real.pi ^ 2 / ((rbar + m₀) * ((rbar + m₀) ^ 2 * θ ^ 2 + 16 * Real.pi ^ 2))))

theorem logisticOUHbar11_def : logisticOUHbar11 = fun rbar m₀ b σ₀ θ t : ℝ ↦
    σ₀ ^ 2 * rbar ^ 2 / (4 * b ^ 2 * (rbar - m₀) ^ 2) *
      ((Real.exp (2 * m₀ * t) * (1 / m₀ - (m₀ * θ ^ 2 * Real.cos (4 * Real.pi * t / θ) +
          2 * Real.pi * θ * Real.sin (4 * Real.pi * t / θ)) /
          (m₀ ^ 2 * θ ^ 2 + 4 * Real.pi ^ 2)) -
        4 * Real.pi ^ 2 / (m₀ * (m₀ ^ 2 * θ ^ 2 + 4 * Real.pi ^ 2))) +
      (Real.exp (2 * rbar * t) * (1 / rbar - (rbar * θ ^ 2 * Real.cos (4 * Real.pi * t / θ) +
          2 * Real.pi * θ * Real.sin (4 * Real.pi * t / θ)) /
          (rbar ^ 2 * θ ^ 2 + 4 * Real.pi ^ 2)) -
        4 * Real.pi ^ 2 / (rbar * (rbar ^ 2 * θ ^ 2 + 4 * Real.pi ^ 2))) -
      4 * (Real.exp ((rbar + m₀) * t) * (1 / (rbar + m₀) - ((rbar + m₀) * θ ^ 2 *
          Real.cos (4 * Real.pi * t / θ) + 4 * Real.pi * θ * Real.sin (4 * Real.pi * t / θ)) /
          ((rbar + m₀) ^ 2 * θ ^ 2 + 16 * Real.pi ^ 2)) -
      16 * Real.pi ^ 2 / ((rbar + m₀) * ((rbar + m₀) ^ 2 * θ ^ 2 + 16 * Real.pi ^ 2)))) := by rfl

@[simp, grind =]
theorem logisticOUHbar11_apply (rbar m₀ b σ₀ θ t : ℝ) : logisticOUHbar11 rbar m₀ b σ₀ θ t =
    σ₀ ^ 2 * rbar ^ 2 / (4 * b ^ 2 * (rbar - m₀) ^ 2) *
      ((Real.exp (2 * m₀ * t) * (1 / m₀ - (m₀ * θ ^ 2 * Real.cos (4 * Real.pi * t / θ) +
          2 * Real.pi * θ * Real.sin (4 * Real.pi * t / θ)) /
          (m₀ ^ 2 * θ ^ 2 + 4 * Real.pi ^ 2)) -
        4 * Real.pi ^ 2 / (m₀ * (m₀ ^ 2 * θ ^ 2 + 4 * Real.pi ^ 2))) +
      (Real.exp (2 * rbar * t) * (1 / rbar - (rbar * θ ^ 2 * Real.cos (4 * Real.pi * t / θ) +
          2 * Real.pi * θ * Real.sin (4 * Real.pi * t / θ)) /
          (rbar ^ 2 * θ ^ 2 + 4 * Real.pi ^ 2)) -
        4 * Real.pi ^ 2 / (rbar * (rbar ^ 2 * θ ^ 2 + 4 * Real.pi ^ 2))) -
      4 * (Real.exp ((rbar + m₀) * t) * (1 / (rbar + m₀) - ((rbar + m₀) * θ ^ 2 *
          Real.cos (4 * Real.pi * t / θ) + 4 * Real.pi * θ * Real.sin (4 * Real.pi * t / θ)) /
          ((rbar + m₀) ^ 2 * θ ^ 2 + 16 * Real.pi ^ 2)) -
      16 * Real.pi ^ 2 / ((rbar + m₀) * ((rbar + m₀) ^ 2 * θ ^ 2 + 16 * Real.pi ^ 2)))) := by rfl

/-- Explicit time-dependent `(1, 2)` entry `\hbar_{12}(t)` of `\nabla_0(t)` (`L1144`--`L1145`). -/
def logisticOUHbar12 (rbar m₀ b σ₀ θ t : ℝ) : ℝ :=
  σ₀ ^ 2 * rbar / (4 * b * (rbar - m₀)) *
    ((Real.exp (2 * m₀ * t) * (1 / m₀ - (m₀ * θ ^ 2 * Real.cos (4 * Real.pi * t / θ) +
        2 * Real.pi * θ * Real.sin (4 * Real.pi * t / θ)) / (m₀ ^ 2 * θ ^ 2 + 4 * Real.pi ^ 2)) -
      4 * Real.pi ^ 2 / (m₀ * (m₀ ^ 2 * θ ^ 2 + 4 * Real.pi ^ 2))) -
    2 * (Real.exp ((rbar + m₀) * t) * (1 / (rbar + m₀) - ((rbar + m₀) * θ ^ 2 *
        Real.cos (4 * Real.pi * t / θ) + 4 * Real.pi * θ * Real.sin (4 * Real.pi * t / θ)) /
        ((rbar + m₀) ^ 2 * θ ^ 2 + 16 * Real.pi ^ 2)) -
      16 * Real.pi ^ 2 / ((rbar + m₀) * ((rbar + m₀) ^ 2 * θ ^ 2 + 16 * Real.pi ^ 2))))

theorem logisticOUHbar12_def : logisticOUHbar12 = fun rbar m₀ b σ₀ θ t : ℝ ↦
    σ₀ ^ 2 * rbar / (4 * b * (rbar - m₀)) *
      ((Real.exp (2 * m₀ * t) * (1 / m₀ - (m₀ * θ ^ 2 * Real.cos (4 * Real.pi * t / θ) +
          2 * Real.pi * θ * Real.sin (4 * Real.pi * t / θ)) /
          (m₀ ^ 2 * θ ^ 2 + 4 * Real.pi ^ 2)) -
        4 * Real.pi ^ 2 / (m₀ * (m₀ ^ 2 * θ ^ 2 + 4 * Real.pi ^ 2))) -
      2 * (Real.exp ((rbar + m₀) * t) * (1 / (rbar + m₀) - ((rbar + m₀) * θ ^ 2 *
          Real.cos (4 * Real.pi * t / θ) + 4 * Real.pi * θ * Real.sin (4 * Real.pi * t / θ)) /
          ((rbar + m₀) ^ 2 * θ ^ 2 + 16 * Real.pi ^ 2)) -
      16 * Real.pi ^ 2 / ((rbar + m₀) * ((rbar + m₀) ^ 2 * θ ^ 2 + 16 * Real.pi ^ 2)))) := by rfl

@[simp, grind =]
theorem logisticOUHbar12_apply (rbar m₀ b σ₀ θ t : ℝ) : logisticOUHbar12 rbar m₀ b σ₀ θ t =
    σ₀ ^ 2 * rbar / (4 * b * (rbar - m₀)) *
      ((Real.exp (2 * m₀ * t) * (1 / m₀ - (m₀ * θ ^ 2 * Real.cos (4 * Real.pi * t / θ) +
          2 * Real.pi * θ * Real.sin (4 * Real.pi * t / θ)) /
          (m₀ ^ 2 * θ ^ 2 + 4 * Real.pi ^ 2)) -
        4 * Real.pi ^ 2 / (m₀ * (m₀ ^ 2 * θ ^ 2 + 4 * Real.pi ^ 2))) -
      2 * (Real.exp ((rbar + m₀) * t) * (1 / (rbar + m₀) - ((rbar + m₀) * θ ^ 2 *
          Real.cos (4 * Real.pi * t / θ) + 4 * Real.pi * θ * Real.sin (4 * Real.pi * t / θ)) /
          ((rbar + m₀) ^ 2 * θ ^ 2 + 16 * Real.pi ^ 2)) -
      16 * Real.pi ^ 2 / ((rbar + m₀) * ((rbar + m₀) ^ 2 * θ ^ 2 + 16 * Real.pi ^ 2)))) := by rfl

/-- Explicit time-dependent `(2, 2)` entry `\hbar_{22}(t)` of `\nabla_0(t)` (`L1146`). -/
def logisticOUHbar22 (m₀ σ₀ θ t : ℝ) : ℝ :=
  σ₀ ^ 2 / 4 * (Real.exp (2 * m₀ * t) * (1 / m₀ - (m₀ * θ ^ 2 * Real.cos (4 * Real.pi * t / θ) +
      2 * Real.pi * θ * Real.sin (4 * Real.pi * t / θ)) / (m₀ ^ 2 * θ ^ 2 + 4 * Real.pi ^ 2)) -
    4 * Real.pi ^ 2 / (m₀ * (m₀ ^ 2 * θ ^ 2 + 4 * Real.pi ^ 2)))

theorem logisticOUHbar22_def : logisticOUHbar22 = fun m₀ σ₀ θ t : ℝ ↦
    σ₀ ^ 2 / 4 * (Real.exp (2 * m₀ * t) * (1 / m₀ -
        (m₀ * θ ^ 2 * Real.cos (4 * Real.pi * t / θ) + 2 * Real.pi * θ *
          Real.sin (4 * Real.pi * t / θ)) / (m₀ ^ 2 * θ ^ 2 + 4 * Real.pi ^ 2)) -
      4 * Real.pi ^ 2 / (m₀ * (m₀ ^ 2 * θ ^ 2 + 4 * Real.pi ^ 2))) := by rfl

@[simp, grind =]
theorem logisticOUHbar22_apply (m₀ σ₀ θ t : ℝ) : logisticOUHbar22 m₀ σ₀ θ t =
    σ₀ ^ 2 / 4 * (Real.exp (2 * m₀ * t) * (1 / m₀ -
        (m₀ * θ ^ 2 * Real.cos (4 * Real.pi * t / θ) + 2 * Real.pi * θ *
          Real.sin (4 * Real.pi * t / θ)) / (m₀ ^ 2 * θ ^ 2 + 4 * Real.pi ^ 2)) -
      4 * Real.pi ^ 2 / (m₀ * (m₀ ^ 2 * θ ^ 2 + 4 * Real.pi ^ 2))) := by rfl

/-- Time-dependent diffusion Gramian matrix `\nabla_0(t)` (`L1134`--`L1147`). -/
def logisticOUNabla0 (rbar m₀ b σ₀ θ t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then logisticOUHbar11 rbar m₀ b σ₀ θ t
    else if i = 1 ∧ j = 1 then logisticOUHbar22 m₀ σ₀ θ t else logisticOUHbar12 rbar m₀ b σ₀ θ t

theorem logisticOUNabla0_def :
    logisticOUNabla0 = fun rbar m₀ b σ₀ θ t : ℝ ↦
      Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then logisticOUHbar11 rbar m₀ b σ₀ θ t
        else if i = 1 ∧ j = 1 then logisticOUHbar22 m₀ σ₀ θ t
        else logisticOUHbar12 rbar m₀ b σ₀ θ t := by rfl

@[simp, grind =]
theorem logisticOUNabla0_apply (rbar m₀ b σ₀ θ t : ℝ) (i j : Fin 2) :
    logisticOUNabla0 rbar m₀ b σ₀ θ t i j =
      if i = 0 ∧ j = 0 then logisticOUHbar11 rbar m₀ b σ₀ θ t
      else if i = 1 ∧ j = 1 then logisticOUHbar22 m₀ σ₀ θ t
      else logisticOUHbar12 rbar m₀ b σ₀ θ t := by rfl

theorem isSymm_logisticOUNabla0 (rbar m₀ b σ₀ θ t : ℝ) :
    (logisticOUNabla0 rbar m₀ b σ₀ θ t).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma integral_exp_sin_sq_any {a θ : ℝ} (ha : a ≠ 0) (hθ : θ ≠ 0) (t : ℝ) :
    ∫ s in (0 : ℝ)..t, Real.exp (a * s) * (Real.sin (2 * Real.pi * s / θ)) ^ 2 =
      (1 / 2) * (Real.exp (a * t) *
        (1 / a - (a * θ ^ 2 * Real.cos (4 * Real.pi * t / θ) +
            4 * Real.pi * θ * Real.sin (4 * Real.pi * t / θ)) /
          (a ^ 2 * θ ^ 2 + 16 * Real.pi ^ 2)) -
        16 * Real.pi ^ 2 / (a * (a ^ 2 * θ ^ 2 + 16 * Real.pi ^ 2))) := by
  let ω := 4 * Real.pi / θ
  let D := a ^ 2 + ω ^ 2
  have hD : D ≠ 0 := by positivity
  let F : ℝ → ℝ := fun s ↦
    (Real.exp (a * s) / 2) * (1 / a - (a * Real.cos (ω * s) + ω * Real.sin (ω * s)) / D)
  have hFd : ∀ s ∈ Set.uIcc 0 t,
      HasDerivAt F (Real.exp (a * s) * (Real.sin (2 * Real.pi * s / θ)) ^ 2) s :=
    fun s _ ↦ by
      have hexp : HasDerivAt (fun x ↦ Real.exp (a * x) / 2) (a * Real.exp (a * s) / 2) s := by
        simpa [mul_comm] using ((hasDerivAt_id s).const_mul a).exp.div_const 2
      have hωs : HasDerivAt (fun x ↦ ω * x) ω s := by
        simpa using (hasDerivAt_id s).const_mul ω
      have hcomb := ((hasDerivAt_const s (1 / a)).sub
        ((((Real.hasDerivAt_cos (ω * s)).comp s hωs).const_mul a).add
          (((Real.hasDerivAt_sin (ω * s)).comp s hωs).const_mul ω) |>.div_const D)).congr_deriv
        (by
          ring :
            0 - (a * (-Real.sin (ω * s) * ω) + ω * (Real.cos (ω * s) * ω)) / D =
              -(a * (-Real.sin (ω * s) * ω) + ω * (Real.cos (ω * s) * ω)) / D)
      refine (hexp.mul hcomb).congr_deriv ?_
      have htrig : 1 - Real.cos (ω * s) = 2 * (Real.sin (2 * Real.pi * s / θ)) ^ 2 := by
        rw [show ω * s = 2 * (2 * Real.pi * s / θ) by dsimp [ω]; ring, Real.cos_two_mul,
          Real.cos_sq']
        ring
      have hcos : Real.cos (ω * s) = 1 - 2 * (Real.sin (2 * Real.pi * s / θ)) ^ 2 := by linarith
      dsimp only [Pi.sub_apply, Pi.add_apply, Function.comp_apply]
      rw [hcos]; field_simp [ha, hD]; dsimp [D]; ring
  have hc : Continuous fun s : ℝ ↦ Real.exp (a * s) * (Real.sin (2 * Real.pi * s / θ)) ^ 2 :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      ((Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const θ)).pow 2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hFd (hc.intervalIntegrable 0 t)]
  have hωt : ω * t = 4 * Real.pi * t / θ := by dsimp [ω]; ring
  dsimp only [F]
  rw [hωt]
  simp only [mul_zero, Real.cos_zero, Real.sin_zero, mul_one, add_zero, Real.exp_zero]
  dsimp only [D, ω]
  have h1 : a * (a ^ 2 * θ ^ 2 + 16 * Real.pi ^ 2) ≠ 0 := mul_ne_zero ha (by positivity)
  have h2 : a ^ 2 + (4 * Real.pi / θ) ^ 2 ≠ 0 := by positivity
  field_simp [ha, hθ, h1, h2]; ring

private lemma continuous_logisticOUHarmonicNoiseMat (σ₀ θ : ℝ) :
    Continuous fun s ↦ logisticOUNoise (logisticOUHarmonicNoise σ₀ θ) s 0 :=
  continuous_pi fun i ↦ continuous_pi fun j ↦ by
    fin_cases i <;> fin_cases j <;> simp only [logisticOUNoise_apply, Fin.zero_eta, Fin.isValue,
      Fin.mk_one, ↓reduceIte, zero_ne_one, one_ne_zero]
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
    · exact continuous_logisticOUHarmonicNoise σ₀ θ

private lemma integral_exp_two_sin_sq {a θ : ℝ} (ha : a ≠ 0) (hθ : θ ≠ 0) (t : ℝ) :
    ∫ s in (0 : ℝ)..t, Real.exp (2 * a * s) * (Real.sin (2 * Real.pi * s / θ)) ^ 2 =
      (1 / 4) * (Real.exp (2 * a * t) * (1 / a - (a * θ ^ 2 * Real.cos (4 * Real.pi * t / θ) +
          2 * Real.pi * θ * Real.sin (4 * Real.pi * t / θ)) / (a ^ 2 * θ ^ 2 + 4 * Real.pi ^ 2)) -
        4 * Real.pi ^ 2 / (a * (a ^ 2 * θ ^ 2 + 4 * Real.pi ^ 2))) := by
  rw [integral_exp_sin_sq_any (mul_ne_zero two_ne_zero ha) hθ t]
  have hd : a ^ 2 * θ ^ 2 + 4 * Real.pi ^ 2 ≠ 0 := by positivity
  have hden : (2 * a) ^ 2 * θ ^ 2 + 16 * Real.pi ^ 2 =
      4 * (a ^ 2 * θ ^ 2 + 4 * Real.pi ^ 2) := by ring
  rw [hden]; field_simp [ha, hd]; ring

/-- Closed-form equivalence `(L1141)`--`(L1147)` between `logisticOUNabla0` and
`diffusionGramian` for all `t : ℝ`. -/
theorem logisticOUNabla0_eq_diffusionGramian {rbar m₀ b : ℝ} (hr : rbar ≠ 0) (hm : m₀ ≠ 0)
    (hrm_add : rbar + m₀ ≠ 0) (hrm : rbar ≠ m₀) (hb : b ≠ 0) (σ₀ : ℝ) {θ : ℝ} (hθ : θ ≠ 0)
    (t : ℝ) :
    logisticOUNabla0 rbar m₀ b σ₀ θ t =
      diffusionGramian (fun _ ↦ logisticOUJac rbar m₀ b)
        (fun s ↦ logisticOUNoise (logisticOUHarmonicNoise σ₀ θ) s 0) t := by
  let C : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ logisticOUJac rbar m₀ b
  let Γ : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun s ↦ logisticOUNoise (logisticOUHarmonicNoise σ₀ θ) s 0
  have hΓ_cont : Continuous Γ := continuous_logisticOUHarmonicNoiseMat σ₀ θ
  have hinv : ∀ s : ℝ, fundamentalMatrixInv C s = logisticOUFundMat rbar m₀ b (-s) :=
    fun s ↦ (logisticOUFundMat_eq rbar m₀ hb hrm.symm s).2
  have d1 : m₀ ^ 2 * θ ^ 2 + 4 * Real.pi ^ 2 ≠ 0 := by positivity
  have d2 : rbar ^ 2 * θ ^ 2 + 4 * Real.pi ^ 2 ≠ 0 := by positivity
  have d3 : (rbar + m₀) ^ 2 * θ ^ 2 + 16 * Real.pi ^ 2 ≠ 0 := by positivity
  have hIm := integral_exp_two_sin_sq hm hθ t
  have hIr := integral_exp_two_sin_sq hr hθ t
  have hIrm := integral_exp_sin_sq_any hrm_add hθ t
  let f2m : ℝ → ℝ := fun s ↦ Real.exp (2 * m₀ * s) * (Real.sin (2 * Real.pi * s / θ)) ^ 2
  let f2r : ℝ → ℝ := fun s ↦ Real.exp (2 * rbar * s) * (Real.sin (2 * Real.pi * s / θ)) ^ 2
  let frm : ℝ → ℝ := fun s ↦ Real.exp ((rbar + m₀) * s) * (Real.sin (2 * Real.pi * s / θ)) ^ 2
  have hc2m : Continuous f2m := by dsimp [f2m]; fun_prop
  have hc2r : Continuous f2r := by dsimp [f2r]; fun_prop
  have hcrm : Continuous frm := by dsimp [frm]; fun_prop
  have hd : rbar - m₀ ≠ 0 := sub_ne_zero.mpr hrm
  have he2m : ∀ s : ℝ, Real.exp (2 * m₀ * s) = Real.exp (m₀ * s) * Real.exp (m₀ * s) := fun s ↦ by
    rw [← Real.exp_add, ← two_mul, mul_assoc]
  have he2r : ∀ s : ℝ, Real.exp (2 * rbar * s) = Real.exp (rbar * s) * Real.exp (rbar * s) :=
    fun s ↦ by rw [← Real.exp_add, ← two_mul, mul_assoc]
  have herm : ∀ s : ℝ, Real.exp ((rbar + m₀) * s) = Real.exp (rbar * s) * Real.exp (m₀ * s) :=
    fun s ↦ by rw [← Real.exp_add, add_mul]
  have h01 : logisticOUNabla0 rbar m₀ b σ₀ θ t 0 1 = diffusionGramian C Γ t 0 1 := by
    rw [diffusionGramian_entry continuous_const hΓ_cont t 0 1]
    simp only [logisticOUNabla0_apply, zero_ne_one, and_false, ↓reduceIte, one_ne_zero, false_and]
    have hcongr : ∀ s : ℝ, ((fundamentalMatrixInv C s * Γ s) *
        (fundamentalMatrixInv C s * Γ s)ᵀ) 0 1 =
        (σ₀ ^ 2 * rbar / (b * (rbar - m₀))) * (f2m s - frm s) := fun s ↦ by
      rw [hinv s]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Fin.isValue,
        logisticOUFundMat_apply, Γ, logisticOUNoise_apply, mul_neg, ↓reduceIte, zero_ne_one,
        one_ne_zero, mul_zero, zero_add, add_zero, logisticOUHarmonicNoise_apply]
      dsimp only [f2m, frm]; rw [he2m s, herm s]; field_simp [hb, hd]
    rw [intervalIntegral.integral_congr fun s _ ↦ hcongr s, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (hc2m.intervalIntegrable 0 t) (hcrm.intervalIntegrable 0 t),
      hIm, hIrm, logisticOUHbar12_apply]
    field_simp [hm, hrm_add, hd, hb, d1, d3]; ring
  have h00 : logisticOUNabla0 rbar m₀ b σ₀ θ t 0 0 = diffusionGramian C Γ t 0 0 := by
    rw [diffusionGramian_entry continuous_const hΓ_cont t 0 0]
    simp only [logisticOUNabla0_apply, and_self, ↓reduceIte]
    have hcongr : ∀ s : ℝ, ((fundamentalMatrixInv C s * Γ s) *
        (fundamentalMatrixInv C s * Γ s)ᵀ) 0 0 =
        (σ₀ ^ 2 * rbar ^ 2 / (b ^ 2 * (rbar - m₀) ^ 2)) *
          (f2m s + f2r s - 2 * frm s) := fun s ↦ by
      rw [hinv s]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Fin.isValue,
        logisticOUFundMat_apply, Γ, logisticOUNoise_apply, mul_neg, ↓reduceIte, zero_ne_one,
        one_ne_zero, mul_zero, zero_add, add_zero, logisticOUHarmonicNoise_apply]
      dsimp only [f2m, f2r, frm]; rw [he2m s, he2r s, herm s]; field_simp [hb, hd]; ring
    have hi12 : IntervalIntegrable (fun s ↦ f2m s + f2r s) volume 0 t :=
      (hc2m.add hc2r).intervalIntegrable 0 t
    have hi2 : IntervalIntegrable (fun s ↦ 2 * frm s) volume 0 t :=
      (continuous_const.mul hcrm).intervalIntegrable 0 t
    rw [intervalIntegral.integral_congr fun s _ ↦ hcongr s, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub hi12 hi2,
      intervalIntegral.integral_add (hc2m.intervalIntegrable 0 t) (hc2r.intervalIntegrable 0 t),
      intervalIntegral.integral_const_mul, hIm, hIr, hIrm, logisticOUHbar11_apply]
    field_simp [hm, hr, hrm_add, hd, hb, d1, d2, d3]
  have h11 : logisticOUNabla0 rbar m₀ b σ₀ θ t 1 1 = diffusionGramian C Γ t 1 1 := by
    rw [diffusionGramian_entry continuous_const hΓ_cont t 1 1]
    simp only [logisticOUNabla0_apply, one_ne_zero, and_self, ↓reduceIte]
    have hcongr : ∀ s : ℝ, ((fundamentalMatrixInv C s * Γ s) *
        (fundamentalMatrixInv C s * Γ s)ᵀ) 1 1 = σ₀ ^ 2 * f2m s := fun s ↦ by
      rw [hinv s]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Fin.isValue,
        logisticOUFundMat_apply, Γ, logisticOUNoise_apply, mul_neg, ↓reduceIte, zero_ne_one,
        one_ne_zero, mul_zero, zero_add, add_zero, logisticOUHarmonicNoise_apply]
      dsimp only [f2m]; rw [he2m s]; ring
    rw [intervalIntegral.integral_congr fun s _ ↦ hcongr s, intervalIntegral.integral_const_mul,
      hIm, logisticOUHbar22_apply]
    field_simp [hm, d1]
  ext i j; fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · have hsymL : logisticOUNabla0 rbar m₀ b σ₀ θ t 1 0 =
        logisticOUNabla0 rbar m₀ b σ₀ θ t 0 1 := by simp [logisticOUNabla0_apply]
    have hsymR : diffusionGramian C Γ t 1 0 = diffusionGramian C Γ t 0 1 :=
      congrFun (congrFun (isSymm_diffusionGramian continuous_const hΓ_cont t).eq 0) 1
    exact hsymL.trans (h01.trans hsymR.symm)
  · exact h11

/-- At `t = 0`, `logisticOUNabla0` vanishes identically. -/
theorem logisticOUNabla0_zero {rbar m₀ b : ℝ} (hr : rbar ≠ 0) (hm : m₀ ≠ 0)
    (hrm_add : rbar + m₀ ≠ 0) (hrm : rbar ≠ m₀) (hb : b ≠ 0) (σ₀ : ℝ) {θ : ℝ} (hθ : θ ≠ 0) :
    logisticOUNabla0 rbar m₀ b σ₀ θ 0 = 0 := by
  rw [logisticOUNabla0_eq_diffusionGramian hr hm hrm_add hrm hb σ₀ hθ 0, diffusionGramian_zero]

/-- Specialization of `logisticOUNabla0` at `t = \theta` (`L1152`--`L1155`) equals
`errataNabla0`. -/
theorem logisticOUNabla0_period_eq_errataNabla0 {rbar m₀ b : ℝ} (hr : rbar ≠ 0) (hm : m₀ ≠ 0)
    (hrm_add : rbar + m₀ ≠ 0) (hrm : rbar ≠ m₀) (hb : b ≠ 0) (σ₀ : ℝ) {θ : ℝ} (hθ : θ ≠ 0) :
    logisticOUNabla0 rbar m₀ b σ₀ θ θ = errataNabla0 rbar m₀ b σ₀ θ := by
  have hangle : 4 * Real.pi * θ / θ = 4 * Real.pi := by field_simp [hθ]
  have hcos : Real.cos (4 * Real.pi * θ / θ) = 1 := by
    rw [hangle, show (4 : ℝ) * Real.pi = (2 : ℕ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_nat_mul_two_pi]
  have hsin : Real.sin (4 * Real.pi * θ / θ) = 0 := by
    rw [hangle, show (4 : ℝ) * Real.pi = (4 : ℕ) * Real.pi by push_cast; ring,
      Real.sin_nat_mul_pi]
  have hbkt : ∀ a : ℝ, a ≠ 0 →
      Real.exp (2 * a * θ) *
          (1 / a - (a * θ ^ 2 * 1 + 2 * Real.pi * θ * 0) / (a ^ 2 * θ ^ 2 + 4 * Real.pi ^ 2)) -
        4 * Real.pi ^ 2 / (a * (a ^ 2 * θ ^ 2 + 4 * Real.pi ^ 2)) =
      4 * Real.pi ^ 2 * (Real.exp (2 * a * θ) - 1) / (a * (a ^ 2 * θ ^ 2 + 4 * Real.pi ^ 2)) :=
    fun a ha ↦ by
      have hd : a ^ 2 * θ ^ 2 + 4 * Real.pi ^ 2 ≠ 0 := by positivity
      field_simp [ha, hd]; ring
  have hbk_rm :
      Real.exp ((rbar + m₀) * θ) *
          (1 / (rbar + m₀) - ((rbar + m₀) * θ ^ 2 * 1 + 4 * Real.pi * θ * 0) /
            ((rbar + m₀) ^ 2 * θ ^ 2 + 16 * Real.pi ^ 2)) -
        16 * Real.pi ^ 2 / ((rbar + m₀) * ((rbar + m₀) ^ 2 * θ ^ 2 + 16 * Real.pi ^ 2)) =
      16 * Real.pi ^ 2 * (Real.exp ((rbar + m₀) * θ) - 1) /
        ((rbar + m₀) * ((rbar + m₀) ^ 2 * θ ^ 2 + 16 * Real.pi ^ 2)) := by
    have hd : (rbar + m₀) ^ 2 * θ ^ 2 + 16 * Real.pi ^ 2 ≠ 0 := by positivity
    field_simp [hrm_add, hd]; ring
  have d1 : m₀ ^ 2 * θ ^ 2 + 4 * Real.pi ^ 2 ≠ 0 := by positivity
  have d2 : rbar ^ 2 * θ ^ 2 + 4 * Real.pi ^ 2 ≠ 0 := by positivity
  have d3 : (rbar + m₀) ^ 2 * θ ^ 2 + 16 * Real.pi ^ 2 ≠ 0 := by positivity
  have h11 : logisticOUHbar11 rbar m₀ b σ₀ θ θ = errataHbar11 rbar m₀ b σ₀ θ := by
    rw [logisticOUHbar11_apply, errataHbar11_def, hcos, hsin, hbkt m₀ hm, hbkt rbar hr, hbk_rm]
    field_simp [hm, hr, hrm_add, sub_ne_zero.mpr hrm, hb, d1, d2, d3]
  have h12 : logisticOUHbar12 rbar m₀ b σ₀ θ θ = errataHbar12 rbar m₀ b σ₀ θ := by
    rw [logisticOUHbar12_apply, errataHbar12_def, hcos, hsin, hbkt m₀ hm, hbk_rm]
    field_simp [hm, hrm_add, sub_ne_zero.mpr hrm, hb, d1, d3]; ring
  have h22 : logisticOUHbar22 m₀ σ₀ θ θ = errataHbar22 m₀ σ₀ θ := by
    rw [logisticOUHbar22_apply, errataHbar22_def, hcos, hsin, hbkt m₀ hm]
    field_simp [hm, d1]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [logisticOUNabla0_apply, errataNabla0_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      zero_ne_one, one_ne_zero, and_self, and_false, false_and, ↓reduceIte]
  exacts [h11, h12, h12, h22]

/-- Positive determinant and strict positive definiteness of `\nabla_0(\theta)` for
`rbar ≠ m₀`. -/
theorem logisticOUNabla0_period_posDef {rbar m₀ b σ₀ θ : ℝ} (hr : 0 < rbar) (hm : 0 < m₀)
    (hrm : rbar ≠ m₀) (hb : b ≠ 0) (hσ : 0 < σ₀) (hθ : 0 < θ) :
    0 < (logisticOUNabla0 rbar m₀ b σ₀ θ θ).det ∧
      (logisticOUNabla0 rbar m₀ b σ₀ θ θ).PosDef := by
  rw [logisticOUNabla0_period_eq_errataNabla0 hr.ne' hm.ne' (add_pos hr hm).ne' hrm hb σ₀ hθ.ne']
  exact (errata_sec5_nabla0_det_sharp_repair hr hm hrm hb hσ hθ).2

private lemma xi_eq_two_and_posDef_of_pnoaGramian_posDef {N : ℕ} {U : Set (Fin 2 → ℝ)}
    {f : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ)} {Gc : ℝ → (Fin 2 → ℝ) → Matrix (Fin 2) (Fin N) ℝ}
    {θ : ℝ} {XStar : ℝ → (Fin 2 → ℝ)} (hA : PNOAAssumptionOn U f Gc θ XStar)
    (hM_pd : (pnoaGramianAtPeriod hA).PosDef) :
    (∀ sd : PNOASpectralData hA, sd.ξ = 2) ∧
      ∀ (sd : PNOASpectralData hA) {η : Fin sd.ξ → ℕ} {ν : Fin sd.ξ → ℕ → Fin 2}
        (hval : ∀ k : Fin sd.ξ, IsElimPivotChain (pnoaRotMonodromy sd) (sd.φ k) (η k) (ν k))
        {ε : ℝ}, 0 < ε → (pnoaInitCov sd hval ε).PosDef ∧
          ∀ t : ℝ, 0 ≤ t → (pnoaCov sd hval ε t).PosDef := by
  have hξ_all : ∀ sd : PNOASpectralData hA, sd.ξ = 2 := fun sd ↦ by
    have hD_pd : (∑ k : Fin sd.ξ, sd.lam k • diagUnit 2 (sd.φ k)).PosDef := by
      rw [← sd.diag_eq]
      simpa only [Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.IsUnit.posDef_star_right_conjugate_iff sd.isUnit_G0
          (x := pnoaGramianAtPeriod hA)).mpr hM_pd
    have hsurj : Function.Surjective sd.φ := fun i ↦ by
      by_contra hnot
      let ei : Fin 2 → ℝ := Pi.single i 1
      have hei_ne : ei ≠ 0 := fun h0 ↦ by simpa [ei] using congrFun h0 i
      have hpos := hD_pd.dotProduct_mulVec_pos hei_ne
      have hzero : ei ⬝ᵥ ((∑ k : Fin sd.ξ, sd.lam k • diagUnit 2 (sd.φ k)) *ᵥ ei) = 0 := by
        rw [Matrix.sum_mulVec, dotProduct_sum]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hne : sd.φ k ≠ i := fun hk ↦ hnot ⟨k, hk⟩
        have hcol : diagUnit 2 (sd.φ k) *ᵥ ei = 0 := by
          ext r; simp [ei, Matrix.mulVec, dotProduct, Pi.single_apply, hne.symm]
        rw [Matrix.smul_mulVec, hcol, smul_zero, dotProduct_zero]
      rw [star_trivial, hzero] at hpos; exact lt_irrefl 0 hpos
    simpa using Fintype.card_of_bijective ⟨sd.φ_strictMono.injective, hsurj⟩
  refine ⟨hξ_all, fun sd η ν hval ε hε ↦ ?_⟩
  exact cor3_1_posDef_of_conditions hA sd hval hε (Or.inl (hξ_all sd))

/-- For `(5.4)` with harmonic noise `\sigma_0 \sin(2\pi t/\theta)`, `pnoaGramianAtPeriod` is
strictly positive definite and every spectral decomposition has full rank `\xi = 2`. -/
theorem pnoaGramianAtPeriod_logisticOU_posDef {rbar m₀ b σ₀ θ : ℝ} (hr : 0 < rbar)
    (hm : 0 < m₀) (hrm : rbar ≠ m₀) (hb : 0 < b) (hσ : 0 < σ₀) (hθ : 0 < θ) :
    let hA := logisticOU_pnoaAssumptionOn hr hm hb hθ (continuous_logisticOUHarmonicNoise σ₀ θ)
      (periodic_logisticOUHarmonicNoise σ₀ hθ.ne');
    pnoaGramianAtPeriod hA =
        logisticOUFundMat rbar m₀ b θ * logisticOUNabla0 rbar m₀ b σ₀ θ θ *
          (logisticOUFundMat rbar m₀ b θ)ᵀ ∧
      (pnoaGramianAtPeriod hA).PosDef ∧ ∀ sd : PNOASpectralData hA, sd.ξ = 2 := by
  dsimp only
  let σ := logisticOUHarmonicNoise σ₀ θ
  let hA := logisticOU_pnoaAssumptionOn hr hm hb hθ
    (continuous_logisticOUHarmonicNoise σ₀ θ) (periodic_logisticOUHarmonicNoise σ₀ hθ.ne')
  have hC : pnoaDriftJacobian (logisticOUDrift rbar m₀ b) (logisticOUXStar rbar b) =
      fun _ ↦ logisticOUJac rbar m₀ b := funext (pnoaDriftJacobian_logisticOU rbar m₀ hb.ne')
  have hΓ : pnoaNoiseMatrix (logisticOUNoise σ) (logisticOUXStar rbar b) =
      fun s ↦ logisticOUNoise σ s 0 := funext (pnoaNoiseMatrix_logisticOU σ rbar b)
  have hΦ : fundamentalMatrix (pnoaDriftJacobian (logisticOUDrift rbar m₀ b)
      (logisticOUXStar rbar b)) θ = logisticOUFundMat rbar m₀ b θ := by
    rw [hC]; exact (logisticOUFundMat_eq rbar m₀ hb.ne' hrm.symm θ).1
  have hG : diffusionGramian (pnoaDriftJacobian (logisticOUDrift rbar m₀ b)
        (logisticOUXStar rbar b))
      (pnoaNoiseMatrix (logisticOUNoise σ) (logisticOUXStar rbar b)) θ =
      logisticOUNabla0 rbar m₀ b σ₀ θ θ := by
    rw [hC, hΓ]
    exact (logisticOUNabla0_eq_diffusionGramian hr.ne' hm.ne' (add_pos hr hm).ne' hrm hb.ne' σ₀
      hθ.ne' θ).symm
  have hgram : pnoaGramianAtPeriod hA =
      logisticOUFundMat rbar m₀ b θ * logisticOUNabla0 rbar m₀ b σ₀ θ θ *
        (logisticOUFundMat rbar m₀ b θ)ᵀ := by
    rw [pnoaGramianAtPeriod_def, hΦ, hG]
  have hΦ_unit : IsUnit (logisticOUFundMat rbar m₀ b θ) := by
    rw [← hΦ]; exact isUnit_fundamentalMatrix hA.continuous_jacobian θ
  have hM_pd : (pnoaGramianAtPeriod hA).PosDef := by
    rw [hgram]
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.IsUnit.posDef_star_right_conjugate_iff hΦ_unit
        (x := logisticOUNabla0 rbar m₀ b σ₀ θ θ)).mpr
        (logisticOUNabla0_period_posDef hr hm hrm hb.ne' hσ hθ).2
  exact ⟨hgram, hM_pd, (xi_eq_two_and_posDef_of_pnoaGramian_posDef hA hM_pd).1⟩

end HarmonicNoiseAndNabla0

/-! ### 2. Explicit Periodic Covariances `(5.5)`--`(5.7)` (`L1157`--`L1189`) -/

section ExplicitCovariances

/-- Explicit `(1, 1)` entry `\Sigma^c_\epsilon(0)_{(1,1)}` from Eq. `(5.6)` (`L1176`--`L1177`). -/
def logisticOUInitCov11 (rbar m₀ b σ₀ θ ε : ℝ) : ℝ :=
  (ε / ((1 - Real.exp (-2 * rbar * θ)) * (1 - Real.exp (-(rbar + m₀) * θ)))) *
    (Real.exp (2 * m₀ * θ) * (σ₀ * rbar * Real.pi) ^ 2 * (1 + Real.exp (-(rbar + m₀) * θ)) *
        (Real.exp (-m₀ * θ) - Real.exp (-rbar * θ)) ^ 2 /
      (m₀ * b ^ 2 * (rbar - m₀) ^ 2 * (m₀ ^ 2 * θ ^ 2 + 4 * Real.pi ^ 2)) +
    Real.exp (-rbar * θ) * (Real.exp (-rbar * θ) * (1 - Real.exp (-(rbar + m₀) * θ)) *
      logisticOUHbar11 rbar m₀ b σ₀ θ θ + 2 * rbar * (Real.exp (-m₀ * θ) - Real.exp (-rbar * θ)) *
      logisticOUHbar12 rbar m₀ b σ₀ θ θ / (b * (rbar - m₀))))

theorem logisticOUInitCov11_def : logisticOUInitCov11 = fun rbar m₀ b σ₀ θ ε : ℝ ↦
    (ε / ((1 - Real.exp (-2 * rbar * θ)) * (1 - Real.exp (-(rbar + m₀) * θ)))) *
      (Real.exp (2 * m₀ * θ) * (σ₀ * rbar * Real.pi) ^ 2 * (1 + Real.exp (-(rbar + m₀) * θ)) *
          (Real.exp (-m₀ * θ) - Real.exp (-rbar * θ)) ^ 2 /
        (m₀ * b ^ 2 * (rbar - m₀) ^ 2 * (m₀ ^ 2 * θ ^ 2 + 4 * Real.pi ^ 2)) +
      Real.exp (-rbar * θ) * (Real.exp (-rbar * θ) * (1 - Real.exp (-(rbar + m₀) * θ)) *
        logisticOUHbar11 rbar m₀ b σ₀ θ θ + 2 * rbar *
        (Real.exp (-m₀ * θ) - Real.exp (-rbar * θ)) * logisticOUHbar12 rbar m₀ b σ₀ θ θ /
        (b * (rbar - m₀)))) := by rfl

@[simp, grind =]
theorem logisticOUInitCov11_apply (rbar m₀ b σ₀ θ ε : ℝ) : logisticOUInitCov11 rbar m₀ b σ₀ θ ε =
    (ε / ((1 - Real.exp (-2 * rbar * θ)) * (1 - Real.exp (-(rbar + m₀) * θ)))) *
      (Real.exp (2 * m₀ * θ) * (σ₀ * rbar * Real.pi) ^ 2 * (1 + Real.exp (-(rbar + m₀) * θ)) *
          (Real.exp (-m₀ * θ) - Real.exp (-rbar * θ)) ^ 2 /
        (m₀ * b ^ 2 * (rbar - m₀) ^ 2 * (m₀ ^ 2 * θ ^ 2 + 4 * Real.pi ^ 2)) +
      Real.exp (-rbar * θ) * (Real.exp (-rbar * θ) * (1 - Real.exp (-(rbar + m₀) * θ)) *
        logisticOUHbar11 rbar m₀ b σ₀ θ θ + 2 * rbar *
        (Real.exp (-m₀ * θ) - Real.exp (-rbar * θ)) * logisticOUHbar12 rbar m₀ b σ₀ θ θ /
        (b * (rbar - m₀)))) := by rfl

/-- Explicit `(1, 2)` entry `\Sigma^c_\epsilon(0)_{(1,2)}` from Eq. `(5.6)` (`L1178`). -/
def logisticOUInitCov12 (rbar m₀ b σ₀ θ ε : ℝ) : ℝ :=
  (ε / (1 - Real.exp (-(rbar + m₀) * θ))) * (Real.exp (-(rbar + m₀) * θ) *
      logisticOUHbar12 rbar m₀ b σ₀ θ θ + rbar * σ₀ ^ 2 * Real.pi ^ 2 * Real.exp (m₀ * θ) *
      (Real.exp (-m₀ * θ) - Real.exp (-rbar * θ)) /
      (b * m₀ * (rbar - m₀) * (m₀ ^ 2 * θ ^ 2 + 4 * Real.pi ^ 2)))

theorem logisticOUInitCov12_def : logisticOUInitCov12 = fun rbar m₀ b σ₀ θ ε : ℝ ↦
    (ε / (1 - Real.exp (-(rbar + m₀) * θ))) * (Real.exp (-(rbar + m₀) * θ) *
        logisticOUHbar12 rbar m₀ b σ₀ θ θ + rbar * σ₀ ^ 2 * Real.pi ^ 2 * Real.exp (m₀ * θ) *
        (Real.exp (-m₀ * θ) - Real.exp (-rbar * θ)) /
        (b * m₀ * (rbar - m₀) * (m₀ ^ 2 * θ ^ 2 + 4 * Real.pi ^ 2))) := by rfl

@[simp, grind =]
theorem logisticOUInitCov12_apply (rbar m₀ b σ₀ θ ε : ℝ) : logisticOUInitCov12 rbar m₀ b σ₀ θ ε =
    (ε / (1 - Real.exp (-(rbar + m₀) * θ))) * (Real.exp (-(rbar + m₀) * θ) *
        logisticOUHbar12 rbar m₀ b σ₀ θ θ + rbar * σ₀ ^ 2 * Real.pi ^ 2 * Real.exp (m₀ * θ) *
        (Real.exp (-m₀ * θ) - Real.exp (-rbar * θ)) /
        (b * m₀ * (rbar - m₀) * (m₀ ^ 2 * θ ^ 2 + 4 * Real.pi ^ 2))) := by rfl

/-- Explicit `(2, 2)` entry `\Sigma^c_\epsilon(0)_{(2,2)}` from Eq. `(5.6)` (`L1179`). -/
def logisticOUInitCov22 (m₀ σ₀ θ ε : ℝ) : ℝ :=
  ε * σ₀ ^ 2 * Real.pi ^ 2 / (m₀ * (m₀ ^ 2 * θ ^ 2 + 4 * Real.pi ^ 2))

theorem logisticOUInitCov22_def : logisticOUInitCov22 = fun m₀ σ₀ θ ε : ℝ ↦
    ε * σ₀ ^ 2 * Real.pi ^ 2 / (m₀ * (m₀ ^ 2 * θ ^ 2 + 4 * Real.pi ^ 2)) := by rfl

@[simp, grind =]
theorem logisticOUInitCov22_apply (m₀ σ₀ θ ε : ℝ) : logisticOUInitCov22 m₀ σ₀ θ ε =
    ε * σ₀ ^ 2 * Real.pi ^ 2 / (m₀ * (m₀ ^ 2 * θ ^ 2 + 4 * Real.pi ^ 2)) := by rfl

/-- Explicit initial covariance matrix `\Sigma^c_\epsilon(0)` from Eq. `(5.6)`
(`L1176`--`L1179`). -/
def logisticOUInitCov (rbar m₀ b σ₀ θ ε : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then logisticOUInitCov11 rbar m₀ b σ₀ θ ε
    else if i = 1 ∧ j = 1 then logisticOUInitCov22 m₀ σ₀ θ ε
    else logisticOUInitCov12 rbar m₀ b σ₀ θ ε

theorem logisticOUInitCov_def :
    logisticOUInitCov = fun rbar m₀ b σ₀ θ ε : ℝ ↦
      Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then logisticOUInitCov11 rbar m₀ b σ₀ θ ε
        else if i = 1 ∧ j = 1 then logisticOUInitCov22 m₀ σ₀ θ ε
        else logisticOUInitCov12 rbar m₀ b σ₀ θ ε := by rfl

@[simp, grind =]
theorem logisticOUInitCov_apply (rbar m₀ b σ₀ θ ε : ℝ) (i j : Fin 2) :
    logisticOUInitCov rbar m₀ b σ₀ θ ε i j =
      if i = 0 ∧ j = 0 then logisticOUInitCov11 rbar m₀ b σ₀ θ ε
      else if i = 1 ∧ j = 1 then logisticOUInitCov22 m₀ σ₀ θ ε
      else logisticOUInitCov12 rbar m₀ b σ₀ θ ε := by rfl

theorem isSymm_logisticOUInitCov (rbar m₀ b σ₀ θ ε : ℝ) :
    (logisticOUInitCov rbar m₀ b σ₀ θ ε).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma period_exps_rewrite (rbar m₀ θ : ℝ) :
    Real.exp (-rbar * θ) = (Real.exp (rbar * θ))⁻¹ ∧
      Real.exp (-m₀ * θ) = (Real.exp (m₀ * θ))⁻¹ ∧
      Real.exp (-2 * rbar * θ) = (Real.exp (rbar * θ) ^ 2)⁻¹ ∧
      Real.exp (2 * rbar * θ) = Real.exp (rbar * θ) ^ 2 ∧
      Real.exp (2 * m₀ * θ) = Real.exp (m₀ * θ) ^ 2 ∧
      Real.exp ((rbar + m₀) * θ) = Real.exp (rbar * θ) * Real.exp (m₀ * θ) ∧
      Real.exp (-(rbar + m₀) * θ) = (Real.exp (rbar * θ) * Real.exp (m₀ * θ))⁻¹ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Real.exp_neg, neg_mul]
  · rw [← Real.exp_neg, neg_mul]
  · rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; push_cast; ring
  · rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  · rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  · rw [← Real.exp_add, add_mul]
  · rw [← Real.exp_add, ← Real.exp_neg]; congr 1; ring

/-- Exact exponential-free algebraic form of `\Sigma^c_\epsilon(0)_{(1,1)}`: all `exp(±\cdot)`
factors in `(5.6)` cancel identically. -/
theorem logisticOUInitCov11_simplified {rbar m₀ b : ℝ} (hr : rbar ≠ 0) (hm : m₀ ≠ 0)
    (hrm_add : rbar + m₀ ≠ 0) (hrm : rbar ≠ m₀) (hb : b ≠ 0) (σ₀ : ℝ) {θ : ℝ} (hθ : θ ≠ 0)
    (ε : ℝ) :
    logisticOUInitCov11 rbar m₀ b σ₀ θ ε =
      ε * (σ₀ * rbar * Real.pi) ^ 2 / (b ^ 2 * (rbar - m₀) ^ 2) *
        (1 / (m₀ * (m₀ ^ 2 * θ ^ 2 + 4 * Real.pi ^ 2)) +
          1 / (rbar * (rbar ^ 2 * θ ^ 2 + 4 * Real.pi ^ 2)) -
          16 / ((rbar + m₀) * ((rbar + m₀) ^ 2 * θ ^ 2 + 16 * Real.pi ^ 2))) := by
  have hnabla := logisticOUNabla0_period_eq_errataNabla0 hr hm hrm_add hrm hb σ₀ hθ
  have h11 : logisticOUHbar11 rbar m₀ b σ₀ θ θ = errataHbar11 rbar m₀ b σ₀ θ := by
    simpa using congrFun (congrFun hnabla 0) 0
  have h12 : logisticOUHbar12 rbar m₀ b σ₀ θ θ = errataHbar12 rbar m₀ b σ₀ θ := by
    simpa using congrFun (congrFun hnabla 0) 1
  rw [logisticOUInitCov11_apply, h11, h12, errataHbar11_def, errataHbar12_def]
  have ⟨e1, e2, e3, e4, e5, e6, e7⟩ := period_exps_rewrite rbar m₀ θ
  simp only [e1, e2, e3, e4, e5, e6, e7]
  set Er := Real.exp (rbar * θ); set Em := Real.exp (m₀ * θ)
  have hEr : Er ≠ 0 := (Real.exp_pos _).ne'; have hEm : Em ≠ 0 := (Real.exp_pos _).ne'
  have h1m1 : 1 - (Er ^ 2)⁻¹ = (Er ^ 2 - 1) / Er ^ 2 := by field_simp
  have h1m2 : 1 - (Er * Em)⁻¹ = (Er * Em - 1) / (Er * Em) := by field_simp
  have hne1 : Er ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr <| by
    rw [← e4]; exact mt (Real.exp_eq_one_iff _).mp (mul_ne_zero (mul_ne_zero two_ne_zero hr) hθ)
  have hne2 : Er * Em - 1 ≠ 0 := sub_ne_zero.mpr <| by
    rw [← e6]; exact mt (Real.exp_eq_one_iff _).mp (mul_ne_zero hrm_add hθ)
  rw [h1m1, h1m2]
  have d1 : m₀ ^ 2 * θ ^ 2 + 4 * Real.pi ^ 2 ≠ 0 := by positivity
  have d2 : rbar ^ 2 * θ ^ 2 + 4 * Real.pi ^ 2 ≠ 0 := by positivity
  have d3 : (rbar + m₀) ^ 2 * θ ^ 2 + 16 * Real.pi ^ 2 ≠ 0 := by positivity
  field_simp [hr, hm, hrm_add, sub_ne_zero.mpr hrm, hb, hEr, hEm, hne1, hne2, d1, d2, d3]; ring

/-- Exact exponential-free algebraic form of `\Sigma^c_\epsilon(0)_{(1,2)}`: all `exp(±\cdot)`
factors in `(5.6)` cancel identically. -/
theorem logisticOUInitCov12_simplified {rbar m₀ b : ℝ} (hr : rbar ≠ 0) (hm : m₀ ≠ 0)
    (hrm_add : rbar + m₀ ≠ 0) (hrm : rbar ≠ m₀) (hb : b ≠ 0) (σ₀ : ℝ) {θ : ℝ} (hθ : θ ≠ 0)
    (ε : ℝ) :
    logisticOUInitCov12 rbar m₀ b σ₀ θ ε =
      ε * σ₀ ^ 2 * Real.pi ^ 2 * rbar / (b * (rbar - m₀)) *
        (1 / (m₀ * (m₀ ^ 2 * θ ^ 2 + 4 * Real.pi ^ 2)) -
          8 / ((rbar + m₀) * ((rbar + m₀) ^ 2 * θ ^ 2 + 16 * Real.pi ^ 2))) := by
  have hnabla := logisticOUNabla0_period_eq_errataNabla0 hr hm hrm_add hrm hb σ₀ hθ
  have h12 : logisticOUHbar12 rbar m₀ b σ₀ θ θ = errataHbar12 rbar m₀ b σ₀ θ := by
    simpa using congrFun (congrFun hnabla 0) 1
  rw [logisticOUInitCov12_apply, h12, errataHbar12_def]
  have ⟨e1, e2, _, _, e5, e6, e7⟩ := period_exps_rewrite rbar m₀ θ
  simp only [e1, e2, e5, e6, e7]
  set Er := Real.exp (rbar * θ); set Em := Real.exp (m₀ * θ)
  have hEr : Er ≠ 0 := (Real.exp_pos _).ne'; have hEm : Em ≠ 0 := (Real.exp_pos _).ne'
  have h1m2 : 1 - (Er * Em)⁻¹ = (Er * Em - 1) / (Er * Em) := by field_simp
  have hne2 : Er * Em - 1 ≠ 0 := sub_ne_zero.mpr <| by
    rw [← e6]; exact mt (Real.exp_eq_one_iff _).mp (mul_ne_zero hrm_add hθ)
  rw [h1m2]
  have d1 : m₀ ^ 2 * θ ^ 2 + 4 * Real.pi ^ 2 ≠ 0 := by positivity
  have d3 : (rbar + m₀) ^ 2 * θ ^ 2 + 16 * Real.pi ^ 2 ≠ 0 := by positivity
  field_simp [hm, hrm_add, sub_ne_zero.mpr hrm, hb, hEr, hEm, hne2, d1, d3]; ring

/-- Verification of Eq. `(5.5)`: `logisticOUInitCov` solves the periodic discrete Lyapunov
equation `\Im_d(\Sigma^c_\epsilon(0), \Phi_{C^\star}(\theta), \epsilon \Phi_{C^\star}(\theta)
\nabla_0(\theta) \Phi_{C^\star}(\theta)^\top) = \mathbb{O}`. -/
theorem logisticOUInitCov_solves_lyapunov {rbar m₀ b : ℝ} (hr : rbar ≠ 0) (hm : m₀ ≠ 0)
    (hrm_add : rbar + m₀ ≠ 0) (hrm : rbar ≠ m₀) (hb : b ≠ 0) (σ₀ : ℝ) {θ : ℝ} (hθ : θ ≠ 0)
    (ε : ℝ) :
    discreteLyapunovOp (logisticOUInitCov rbar m₀ b σ₀ θ ε) (logisticOUFundMat rbar m₀ b θ)
        (ε • (logisticOUFundMat rbar m₀ b θ * logisticOUNabla0 rbar m₀ b σ₀ θ θ *
          (logisticOUFundMat rbar m₀ b θ)ᵀ)) = 0 := by
  have hs11 := logisticOUInitCov11_simplified hr hm hrm_add hrm hb σ₀ hθ ε
  have hs12 := logisticOUInitCov12_simplified hr hm hrm_add hrm hb σ₀ hθ ε
  have hnabla := logisticOUNabla0_period_eq_errataNabla0 hr hm hrm_add hrm hb σ₀ hθ
  have h11 : logisticOUHbar11 rbar m₀ b σ₀ θ θ = errataHbar11 rbar m₀ b σ₀ θ := by
    simpa using congrFun (congrFun hnabla 0) 0
  have h12 : logisticOUHbar12 rbar m₀ b σ₀ θ θ = errataHbar12 rbar m₀ b σ₀ θ := by
    simpa using congrFun (congrFun hnabla 0) 1
  have h22 : logisticOUHbar22 m₀ σ₀ θ θ = errataHbar22 m₀ σ₀ θ := by
    simpa using congrFun (congrFun hnabla 1) 1
  have ⟨e1, e2, _, e4, e5, e6, _⟩ := period_exps_rewrite rbar m₀ θ
  have hd : rbar - m₀ ≠ 0 := sub_ne_zero.mpr hrm
  have d1 : m₀ ^ 2 * θ ^ 2 + 4 * Real.pi ^ 2 ≠ 0 := by positivity
  have d2 : rbar ^ 2 * θ ^ 2 + 4 * Real.pi ^ 2 ≠ 0 := by positivity
  have d3 : (rbar + m₀) ^ 2 * θ ^ 2 + 16 * Real.pi ^ 2 ≠ 0 := by positivity
  set Er := Real.exp (rbar * θ); set Em := Real.exp (m₀ * θ)
  have hEr : Er ≠ 0 := (Real.exp_pos _).ne'; have hEm : Em ≠ 0 := (Real.exp_pos _).ne'
  ext i j; rw [discreteLyapunovOp_apply, Matrix.zero_apply]; fin_cases i <;> fin_cases j
  · simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two, Fin.zero_eta, Fin.isValue,
      logisticOUFundMat_apply, logisticOUInitCov_apply, logisticOUNabla0_apply, ↓reduceIte,
      zero_ne_one, one_ne_zero, and_self, and_false, false_and, hs11, hs12, h11, h12, h22,
      logisticOUInitCov22_apply, errataHbar11_def, errataHbar12_def, errataHbar22_def,
      e1, e2, e4, e5, e6]
    field_simp [hr, hm, hrm_add, hd, hb, hEr, hEm, d1, d2, d3]; ring
  · simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      logisticOUFundMat_apply, logisticOUInitCov_apply, logisticOUNabla0_apply, ↓reduceIte,
      zero_ne_one, one_ne_zero, and_self, and_false, false_and, mul_zero, zero_add,
      hs12, h12, h22, logisticOUInitCov22_apply, errataHbar12_def, errataHbar22_def,
      e1, e2, e5, e6]
    field_simp [hm, hrm_add, hd, hb, hEr, hEm, d1, d3]; ring
  · simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      logisticOUFundMat_apply, logisticOUInitCov_apply, logisticOUNabla0_apply, ↓reduceIte,
      zero_ne_one, one_ne_zero, and_self, and_false, false_and, zero_mul, zero_add,
      hs12, h12, h22, logisticOUInitCov22_apply, errataHbar12_def, errataHbar22_def,
      e1, e2, e5, e6]
    field_simp [hm, hrm_add, hd, hb, hEr, hEm, d1, d3]; ring
  · simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two, Fin.mk_one, Fin.isValue,
      logisticOUFundMat_apply, logisticOUInitCov_apply, logisticOUNabla0_apply, ↓reduceIte,
      zero_ne_one, one_ne_zero, and_self, and_false, false_and, zero_mul, mul_zero, zero_add,
      h22, logisticOUInitCov22_apply, errataHbar22_def, e2, e5]
    field_simp [hm, hEm, d1]; ring

/-- Exact identification of the explicit formula `(5.6)` with the abstract PNOA initial
covariance `pnoaInitCov` from Theorem 3.1. -/
theorem logisticOUInitCov_eq_pnoaInitCov {rbar m₀ b θ : ℝ} (hr : 0 < rbar) (hm : 0 < m₀)
    (hb : 0 < b) (hθ : 0 < θ) (hrm : rbar ≠ m₀) (σ₀ : ℝ)
    (sd : PNOASpectralData (logisticOU_pnoaAssumptionOn hr hm hb hθ
      (continuous_logisticOUHarmonicNoise σ₀ θ) (periodic_logisticOUHarmonicNoise σ₀ hθ.ne')))
    {η : Fin sd.ξ → ℕ} {ν : Fin sd.ξ → ℕ → Fin 2}
    (hval : ∀ k : Fin sd.ξ, IsElimPivotChain (pnoaRotMonodromy sd) (sd.φ k) (η k) (ν k))
    (ε : ℝ) :
    logisticOUInitCov rbar m₀ b σ₀ θ ε = pnoaInitCov sd hval ε := by
  let σ := logisticOUHarmonicNoise σ₀ θ
  let hA := logisticOU_pnoaAssumptionOn hr hm hb hθ
    (continuous_logisticOUHarmonicNoise σ₀ θ) (periodic_logisticOUHarmonicNoise σ₀ hθ.ne')
  have hC : pnoaDriftJacobian (logisticOUDrift rbar m₀ b) (logisticOUXStar rbar b) =
      fun _ ↦ logisticOUJac rbar m₀ b := funext (pnoaDriftJacobian_logisticOU rbar m₀ hb.ne')
  have hΓ : pnoaNoiseMatrix (logisticOUNoise σ) (logisticOUXStar rbar b) =
      fun s ↦ logisticOUNoise σ s 0 := funext (pnoaNoiseMatrix_logisticOU σ rbar b)
  have hΦ : fundamentalMatrix (pnoaDriftJacobian (logisticOUDrift rbar m₀ b)
      (logisticOUXStar rbar b)) θ = logisticOUFundMat rbar m₀ b θ := by
    rw [hC]; exact (logisticOUFundMat_eq rbar m₀ hb.ne' hrm.symm θ).1
  have hG : diffusionGramian (pnoaDriftJacobian (logisticOUDrift rbar m₀ b)
        (logisticOUXStar rbar b))
      (pnoaNoiseMatrix (logisticOUNoise σ) (logisticOUXStar rbar b)) θ =
      logisticOUNabla0 rbar m₀ b σ₀ θ θ := by
    rw [hC, hΓ]
    exact (logisticOUNabla0_eq_diffusionGramian hr.ne' hm.ne' (add_pos hr hm).ne' hrm hb.ne' σ₀
      hθ.ne' θ).symm
  have hlyap : discreteLyapunovOp (logisticOUInitCov rbar m₀ b σ₀ θ ε)
      (fundamentalMatrix (pnoaDriftJacobian (logisticOUDrift rbar m₀ b)
        (logisticOUXStar rbar b)) θ) (ε • pnoaGramianAtPeriod hA) = 0 := by
    rw [pnoaGramianAtPeriod_def, hΦ, hG]
    exact logisticOUInitCov_solves_lyapunov hr.ne' hm.ne' (add_pos hr hm).ne' hrm hb.ne' σ₀
      hθ.ne' ε
  exact (thm3_1_initCov_solves_lyapunov hA sd hval ε).2.1 _ hlyap

/-- Strict positive definiteness of `\Sigma^c_\epsilon(0)` (`L1161`). -/
theorem logisticOUInitCov_posDef {rbar m₀ b σ₀ θ ε : ℝ} (hr : 0 < rbar) (hm : 0 < m₀)
    (hrm : rbar ≠ m₀) (hb : b ≠ 0) (hσ : 0 < σ₀) (hθ : 0 < θ) (hε : 0 < ε) :
    (logisticOUInitCov rbar m₀ b σ₀ θ ε).PosDef := by
  let Φθ := logisticOUFundMat rbar m₀ b θ
  let Q := ε • (Φθ * logisticOUNabla0 rbar m₀ b σ₀ θ θ * Φθᵀ)
  have hΦ_eq : fundamentalMatrix (fun _ ↦ logisticOUJac rbar m₀ b) θ = Φθ :=
    (logisticOUFundMat_eq rbar m₀ hb hrm.symm θ).1
  have hstab : IsContractingInvertible Φθ :=
    hΦ_eq ▸ isContractingInvertible_logisticOUJac hr hm b hθ
  have hschurT : Φθᵀ.IsSchurStable := hstab.isSchurStable.transpose
  have hstein : Matrix.steinLinearMap Φθᵀ (logisticOUInitCov rbar m₀ b σ₀ θ ε) = Q :=
    (discreteLyapunovOp_eq_zero_iff _ _ _).mp
      (logisticOUInitCov_solves_lyapunov hr.ne' hm.ne' (add_pos hr hm).ne' hrm hb σ₀ hθ.ne' ε)
  have hS_eq : logisticOUInitCov rbar m₀ b σ₀ θ ε = Matrix.steinSeries Φθᵀ Q :=
    hschurT.eq_steinSeries_of_steinLinearMap_eq hstein
  have hQ_conj : (Φθ * logisticOUNabla0 rbar m₀ b σ₀ θ θ * Φθᵀ).PosDef := by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.IsUnit.posDef_star_right_conjugate_iff hstab.isUnit
        (x := logisticOUNabla0 rbar m₀ b σ₀ θ θ)).mpr
        (logisticOUNabla0_period_posDef hr hm hrm hb hσ hθ).2
  have hQ_pd : Q.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      ((Matrix.conjTranspose_eq_transpose_of_trivial _).trans ?_) fun v hv ↦ ?_
    · rw [Matrix.transpose_smul, (Matrix.isHermitian_iff_isSymm.mp hQ_conj.isHermitian).eq]
    · rw [star_trivial, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      simpa only [star_trivial] using mul_pos hε (hQ_conj.dotProduct_mulVec_pos hv)
  rw [hS_eq]
  exact hschurT.posDef_steinSeries hQ_pd

/-- Equivalence `\Sigma^c_\epsilon(0) \succ \mathbb{O} \iff \nabla_0(\theta) \succ \mathbb{O}`
from `L1161`, holding uniformly over all `\sigma_0 : \mathbb{R}` (including `\sigma_0 = 0`). -/
theorem logisticOUInitCov_posDef_iff_nabla0_posDef {rbar m₀ b : ℝ} (hr : 0 < rbar) (hm : 0 < m₀)
    (hrm : rbar ≠ m₀) (hb : b ≠ 0) (σ₀ : ℝ) {θ ε : ℝ} (hθ : 0 < θ) (hε : 0 < ε) :
    (logisticOUInitCov rbar m₀ b σ₀ θ ε).PosDef ↔
      (logisticOUNabla0 rbar m₀ b σ₀ θ θ).PosDef := by
  by_cases hσ0 : σ₀ = 0
  · subst hσ0
    have hS0 : logisticOUInitCov rbar m₀ b 0 θ ε = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have hN0 : logisticOUNabla0 rbar m₀ b 0 θ θ = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [hS0, hN0]
  · have hsq1 : (σ₀ * rbar * Real.pi) ^ 2 = (|σ₀| * rbar * Real.pi) ^ 2 := by
      simp only [mul_pow, sq_abs]
    have hsq2 : σ₀ ^ 2 = |σ₀| ^ 2 := (sq_abs σ₀).symm
    have hS_abs : logisticOUInitCov rbar m₀ b σ₀ θ ε =
        logisticOUInitCov rbar m₀ b |σ₀| θ ε := by
      ext i j; fin_cases i <;> fin_cases j <;> simp only [logisticOUInitCov_apply,
        logisticOUInitCov11_apply, logisticOUInitCov12_apply, logisticOUInitCov22_apply,
        logisticOUHbar11_apply, logisticOUHbar12_apply, hsq1, hsq2]
    have hN_abs : logisticOUNabla0 rbar m₀ b σ₀ θ θ = logisticOUNabla0 rbar m₀ b |σ₀| θ θ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp only [logisticOUNabla0_apply,
        logisticOUHbar11_apply, logisticOUHbar12_apply, logisticOUHbar22_apply, hsq2]
    have hσ_abs : 0 < |σ₀| := abs_pos.mpr hσ0
    rw [hS_abs, hN_abs]
    exact ⟨fun _ ↦ (logisticOUNabla0_period_posDef hr hm hrm hb hσ_abs hθ).2,
      fun _ ↦ logisticOUInitCov_posDef hr hm hrm hb hσ_abs hθ hε⟩

/-- Algorithm 1 / Corollary 3.1 positive definiteness bridge for `(5.4)`: full rank `sd.ξ = 2`
gives `(pnoaInitCov sd hval ε).PosDef` and `(pnoaCov sd hval ε t).PosDef` for all `t ≥ 0`. -/
theorem logisticOU_cor3_1_posDef_of_xi_two {rbar m₀ b σ₀ θ ε : ℝ} (hr : 0 < rbar) (hm : 0 < m₀)
    (hrm : rbar ≠ m₀) (hb : 0 < b) (hσ : 0 < σ₀) (hθ : 0 < θ) (hε : 0 < ε)
    (sd : PNOASpectralData (logisticOU_pnoaAssumptionOn hr hm hb hθ
      (continuous_logisticOUHarmonicNoise σ₀ θ) (periodic_logisticOUHarmonicNoise σ₀ hθ.ne')))
    {η : Fin sd.ξ → ℕ} {ν : Fin sd.ξ → ℕ → Fin 2}
    (hval : ∀ k : Fin sd.ξ, IsElimPivotChain (pnoaRotMonodromy sd) (sd.φ k) (η k) (ν k)) :
    sd.ξ = 2 ∧ (pnoaInitCov sd hval ε).PosDef ∧
      ∀ t : ℝ, 0 ≤ t → (pnoaCov sd hval ε t).PosDef := by
  let hA := logisticOU_pnoaAssumptionOn hr hm hb hθ
    (continuous_logisticOUHarmonicNoise σ₀ θ) (periodic_logisticOUHarmonicNoise σ₀ hθ.ne')
  have hM_pd := (pnoaGramianAtPeriod_logisticOU_posDef hr hm hrm hb hσ hθ).2.1
  have hbridge := xi_eq_two_and_posDef_of_pnoaGramian_posDef hA hM_pd
  exact ⟨hbridge.1 sd, hbridge.2 sd hval hε⟩

/-- Explicit `(1, 1)` entry `\Sigma^c_\epsilon(t)_{(1,1)}` from Eq. `(5.7)` (`L1185`--`L1186`). -/
def logisticOUCov11 (rbar m₀ b σ₀ θ ε t : ℝ) : ℝ :=
  Real.exp (-2 * rbar * t) *
      (logisticOUInitCov11 rbar m₀ b σ₀ θ ε + ε * logisticOUHbar11 rbar m₀ b σ₀ θ t) +
    2 * rbar * Real.exp (-rbar * t) * (Real.exp (-m₀ * t) - Real.exp (-rbar * t)) /
      (b * (rbar - m₀)) *
      (logisticOUInitCov12 rbar m₀ b σ₀ θ ε + ε * logisticOUHbar12 rbar m₀ b σ₀ θ t) +
    rbar ^ 2 * (Real.exp (-m₀ * t) - Real.exp (-rbar * t)) ^ 2 / (b ^ 2 * (rbar - m₀) ^ 2) *
      (logisticOUInitCov22 m₀ σ₀ θ ε + ε * logisticOUHbar22 m₀ σ₀ θ t)

theorem logisticOUCov11_def : logisticOUCov11 = fun rbar m₀ b σ₀ θ ε t : ℝ ↦
    Real.exp (-2 * rbar * t) *
        (logisticOUInitCov11 rbar m₀ b σ₀ θ ε + ε * logisticOUHbar11 rbar m₀ b σ₀ θ t) +
      2 * rbar * Real.exp (-rbar * t) * (Real.exp (-m₀ * t) - Real.exp (-rbar * t)) /
        (b * (rbar - m₀)) *
        (logisticOUInitCov12 rbar m₀ b σ₀ θ ε + ε * logisticOUHbar12 rbar m₀ b σ₀ θ t) +
      rbar ^ 2 * (Real.exp (-m₀ * t) - Real.exp (-rbar * t)) ^ 2 / (b ^ 2 * (rbar - m₀) ^ 2) *
        (logisticOUInitCov22 m₀ σ₀ θ ε + ε * logisticOUHbar22 m₀ σ₀ θ t) := by rfl

@[simp, grind =]
theorem logisticOUCov11_apply (rbar m₀ b σ₀ θ ε t : ℝ) : logisticOUCov11 rbar m₀ b σ₀ θ ε t =
    Real.exp (-2 * rbar * t) *
        (logisticOUInitCov11 rbar m₀ b σ₀ θ ε + ε * logisticOUHbar11 rbar m₀ b σ₀ θ t) +
      2 * rbar * Real.exp (-rbar * t) * (Real.exp (-m₀ * t) - Real.exp (-rbar * t)) /
        (b * (rbar - m₀)) *
        (logisticOUInitCov12 rbar m₀ b σ₀ θ ε + ε * logisticOUHbar12 rbar m₀ b σ₀ θ t) +
      rbar ^ 2 * (Real.exp (-m₀ * t) - Real.exp (-rbar * t)) ^ 2 / (b ^ 2 * (rbar - m₀) ^ 2) *
        (logisticOUInitCov22 m₀ σ₀ θ ε + ε * logisticOUHbar22 m₀ σ₀ θ t) := by rfl

/-- Explicit `(1, 2)` entry `\Sigma^c_\epsilon(t)_{(1,2)}` from Eq. `(5.7)` (`L1187`). -/
def logisticOUCov12 (rbar m₀ b σ₀ θ ε t : ℝ) : ℝ :=
  Real.exp (-m₀ * t) * (Real.exp (-rbar * t) *
      (logisticOUInitCov12 rbar m₀ b σ₀ θ ε + ε * logisticOUHbar12 rbar m₀ b σ₀ θ t) +
    rbar * (Real.exp (-m₀ * t) - Real.exp (-rbar * t)) / (b * (rbar - m₀)) *
      (logisticOUInitCov22 m₀ σ₀ θ ε + ε * logisticOUHbar22 m₀ σ₀ θ t))

theorem logisticOUCov12_def : logisticOUCov12 = fun rbar m₀ b σ₀ θ ε t : ℝ ↦
    Real.exp (-m₀ * t) * (Real.exp (-rbar * t) *
        (logisticOUInitCov12 rbar m₀ b σ₀ θ ε + ε * logisticOUHbar12 rbar m₀ b σ₀ θ t) +
      rbar * (Real.exp (-m₀ * t) - Real.exp (-rbar * t)) / (b * (rbar - m₀)) *
        (logisticOUInitCov22 m₀ σ₀ θ ε + ε * logisticOUHbar22 m₀ σ₀ θ t)) := by rfl

@[simp, grind =]
theorem logisticOUCov12_apply (rbar m₀ b σ₀ θ ε t : ℝ) : logisticOUCov12 rbar m₀ b σ₀ θ ε t =
    Real.exp (-m₀ * t) * (Real.exp (-rbar * t) *
        (logisticOUInitCov12 rbar m₀ b σ₀ θ ε + ε * logisticOUHbar12 rbar m₀ b σ₀ θ t) +
      rbar * (Real.exp (-m₀ * t) - Real.exp (-rbar * t)) / (b * (rbar - m₀)) *
        (logisticOUInitCov22 m₀ σ₀ θ ε + ε * logisticOUHbar22 m₀ σ₀ θ t)) := by rfl

/-- Explicit `(2, 2)` entry `\Sigma^c_\epsilon(t)_{(2,2)}` from Eq. `(5.7)` (`L1188`). -/
def logisticOUCov22 (m₀ σ₀ θ ε t : ℝ) : ℝ :=
  Real.exp (-2 * m₀ * t) * (logisticOUInitCov22 m₀ σ₀ θ ε + ε * logisticOUHbar22 m₀ σ₀ θ t)

theorem logisticOUCov22_def : logisticOUCov22 = fun m₀ σ₀ θ ε t : ℝ ↦
    Real.exp (-2 * m₀ * t) *
      (logisticOUInitCov22 m₀ σ₀ θ ε + ε * logisticOUHbar22 m₀ σ₀ θ t) := by rfl

@[simp, grind =]
theorem logisticOUCov22_apply (m₀ σ₀ θ ε t : ℝ) : logisticOUCov22 m₀ σ₀ θ ε t =
    Real.exp (-2 * m₀ * t) *
      (logisticOUInitCov22 m₀ σ₀ θ ε + ε * logisticOUHbar22 m₀ σ₀ θ t) := by rfl

/-- Explicit periodic covariance matrix `\Sigma^c_\epsilon(t)` from Eq. `(5.7)`
(`L1185`--`L1188`). -/
def logisticOUCov (rbar m₀ b σ₀ θ ε t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then logisticOUCov11 rbar m₀ b σ₀ θ ε t
    else if i = 1 ∧ j = 1 then logisticOUCov22 m₀ σ₀ θ ε t
    else logisticOUCov12 rbar m₀ b σ₀ θ ε t

theorem logisticOUCov_def : logisticOUCov = fun rbar m₀ b σ₀ θ ε t : ℝ ↦
    Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then logisticOUCov11 rbar m₀ b σ₀ θ ε t
      else if i = 1 ∧ j = 1 then logisticOUCov22 m₀ σ₀ θ ε t
      else logisticOUCov12 rbar m₀ b σ₀ θ ε t := by rfl

@[simp, grind =]
theorem logisticOUCov_apply (rbar m₀ b σ₀ θ ε t : ℝ) (i j : Fin 2) :
    logisticOUCov rbar m₀ b σ₀ θ ε t i j =
      if i = 0 ∧ j = 0 then logisticOUCov11 rbar m₀ b σ₀ θ ε t
      else if i = 1 ∧ j = 1 then logisticOUCov22 m₀ σ₀ θ ε t
      else logisticOUCov12 rbar m₀ b σ₀ θ ε t := by rfl

theorem isSymm_logisticOUCov (rbar m₀ b σ₀ θ ε t : ℝ) :
    (logisticOUCov rbar m₀ b σ₀ θ ε t).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Congruence formula `\Sigma^c_\epsilon(t) = \Phi_{C^\star}(t)(\Sigma^c_\epsilon(0) +
\epsilon \nabla_0(t))\Phi_{C^\star}(t)^\top` (`L1182`--`L1188`). -/
theorem logisticOUCov_eq_formula (rbar m₀ b σ₀ θ ε t : ℝ) :
    logisticOUCov rbar m₀ b σ₀ θ ε t =
      logisticOUFundMat rbar m₀ b t *
        (logisticOUInitCov rbar m₀ b σ₀ θ ε + ε • logisticOUNabla0 rbar m₀ b σ₀ θ t) *
        (logisticOUFundMat rbar m₀ b t)ᵀ := by
  have h2r : Real.exp (-2 * rbar * t) = Real.exp (-rbar * t) * Real.exp (-rbar * t) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2m : Real.exp (-2 * m₀ * t) = Real.exp (-m₀ * t) * Real.exp (-m₀ * t) := by
    rw [← Real.exp_add]; congr 1; ring
  have hinv_sq : (b ^ 2 * (rbar - m₀) ^ 2)⁻¹ = (b * (rbar - m₀))⁻¹ ^ 2 := by
    rw [show b ^ 2 * (rbar - m₀) ^ 2 = (b * (rbar - m₀)) ^ 2 by ring, inv_pow]
  ext i j; fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one,
    Fin.isValue, logisticOUCov_apply, logisticOUCov11_apply, logisticOUCov12_apply,
    logisticOUCov22_apply, logisticOUFundMat_apply, logisticOUInitCov_apply,
    logisticOUNabla0_apply, ↓reduceIte, zero_ne_one, one_ne_zero, and_self, and_false, false_and,
    h2r, h2m, div_eq_mul_inv, hinv_sq] <;> ring

theorem logisticOUCov_eq_periodicCovariance {rbar m₀ b : ℝ} (hr : rbar ≠ 0) (hm : m₀ ≠ 0)
    (hrm_add : rbar + m₀ ≠ 0) (hrm : rbar ≠ m₀) (hb : b ≠ 0) (σ₀ : ℝ) {θ : ℝ} (hθ : θ ≠ 0)
    (ε t : ℝ) :
    logisticOUCov rbar m₀ b σ₀ θ ε t =
      periodicCovariance (fun _ ↦ logisticOUJac rbar m₀ b)
        (fun s ↦ logisticOUNoise (logisticOUHarmonicNoise σ₀ θ) s 0)
        (logisticOUInitCov rbar m₀ b σ₀ θ ε) ε t := by
  rw [logisticOUCov_eq_formula, periodicCovariance_def,
    (logisticOUFundMat_eq rbar m₀ hb hrm.symm t).1,
    logisticOUNabla0_eq_diffusionGramian hr hm hrm_add hrm hb σ₀ hθ t]

theorem logisticOUCov_eq_pnoaCov {rbar m₀ b θ : ℝ} (hr : 0 < rbar) (hm : 0 < m₀)
    (hb : 0 < b) (hθ : 0 < θ) (hrm : rbar ≠ m₀) (σ₀ : ℝ)
    (sd : PNOASpectralData (logisticOU_pnoaAssumptionOn hr hm hb hθ
      (continuous_logisticOUHarmonicNoise σ₀ θ) (periodic_logisticOUHarmonicNoise σ₀ hθ.ne')))
    {η : Fin sd.ξ → ℕ} {ν : Fin sd.ξ → ℕ → Fin 2}
    (hval : ∀ k : Fin sd.ξ, IsElimPivotChain (pnoaRotMonodromy sd) (sd.φ k) (η k) (ν k))
    (ε t : ℝ) :
    logisticOUCov rbar m₀ b σ₀ θ ε t = pnoaCov sd hval ε t := by
  rw [pnoaCov_def, ← logisticOUInitCov_eq_pnoaInitCov hr hm hb hθ hrm σ₀ sd hval ε,
    funext (pnoaDriftJacobian_logisticOU rbar m₀ hb.ne'),
    funext (pnoaNoiseMatrix_logisticOU (logisticOUHarmonicNoise σ₀ θ) rbar b)]
  exact logisticOUCov_eq_periodicCovariance hr.ne' hm.ne' (add_pos hr hm).ne' hrm hb.ne' σ₀
    hθ.ne' ε t

theorem logisticOUCov_zero {rbar m₀ b : ℝ} (hr : rbar ≠ 0) (hm : m₀ ≠ 0) (hrm_add : rbar + m₀ ≠ 0)
    (hrm : rbar ≠ m₀) (hb : b ≠ 0) (σ₀ : ℝ) {θ : ℝ} (hθ : θ ≠ 0) (ε : ℝ) :
    logisticOUCov rbar m₀ b σ₀ θ ε 0 = logisticOUInitCov rbar m₀ b σ₀ θ ε := by
  rw [logisticOUCov_eq_periodicCovariance hr hm hrm_add hrm hb σ₀ hθ ε 0, periodicCovariance_zero]

theorem logisticOUCov_periodic {rbar m₀ b : ℝ} (hr : rbar ≠ 0) (hm : m₀ ≠ 0)
    (hrm_add : rbar + m₀ ≠ 0) (hrm : rbar ≠ m₀) (hb : b ≠ 0) (σ₀ : ℝ) {θ : ℝ} (hθ : θ ≠ 0)
    (ε t : ℝ) :
    logisticOUCov rbar m₀ b σ₀ θ ε (t + θ) = logisticOUCov rbar m₀ b σ₀ θ ε t := by
  rw [logisticOUCov_eq_periodicCovariance hr hm hrm_add hrm hb σ₀ hθ ε (t + θ),
    logisticOUCov_eq_periodicCovariance hr hm hrm_add hrm hb σ₀ hθ ε t]
  have hΓ_per : Function.Periodic
      (fun s ↦ logisticOUNoise (logisticOUHarmonicNoise σ₀ θ) s 0) θ := fun s ↦ by
    ext i j; simp only [logisticOUNoise_apply, periodic_logisticOUHarmonicNoise σ₀ hθ s]
  have hlyap := logisticOUInitCov_solves_lyapunov hr hm hrm_add hrm hb σ₀ hθ ε
  rw [← (logisticOUFundMat_eq rbar m₀ hb hrm.symm θ).1,
    logisticOUNabla0_eq_diffusionGramian hr hm hrm_add hrm hb σ₀ hθ θ] at hlyap
  exact periodicCovariance_add_period continuous_const
    (continuous_logisticOUHarmonicNoiseMat σ₀ θ) (fun _ ↦ rfl) hΓ_per hlyap t

/-- Strict positive definiteness of `\Sigma^c_\epsilon(t)` for all `t \ge 0` (`L1170`). -/
theorem logisticOUCov_posDef {rbar m₀ b σ₀ θ ε t : ℝ} (hr : 0 < rbar) (hm : 0 < m₀)
    (hrm : rbar ≠ m₀) (hb : b ≠ 0) (hσ : 0 < σ₀) (hθ : 0 < θ) (hε : 0 < ε) (ht : 0 ≤ t) :
    (logisticOUCov rbar m₀ b σ₀ θ ε t).PosDef := by
  rw [logisticOUCov_eq_periodicCovariance hr.ne' hm.ne' (add_pos hr hm).ne' hrm hb σ₀ hθ.ne' ε t]
  exact periodicCovariance_posDef_of_posDef_zero continuous_const
    (continuous_logisticOUHarmonicNoiseMat σ₀ θ)
    (logisticOUInitCov_posDef hr hm hrm hb hσ hθ hε) hε.le ht

end ExplicitCovariances

/-! ### 3. Remark 1, Realization `(\otimes-1)`, and `m_0 = \overline{r}` -/

section Remark1AndRealization

/-- **Remark 1 (, `L299`--`L301`)**: although the diffusion matrix `\Gamma^\star
(\Gamma^\star)^\top = \mathrm{diag}(0, \sigma(t)^2)` is degenerate (never `PosDef`), the
Logistic--OU system satisfies `PNOAAssumptionOn` and yields a strictly `PosDef` covariance
`\Sigma^c_\epsilon(t)` for all `t \ge 0` and `\epsilon > 0`. -/
theorem rem1_logisticOU_degenerate_diffusion (rbar b : ℝ) :
    (∀ (σ : ℝ → ℝ) (t : ℝ) (x : Fin 2 → ℝ),
      ¬ (logisticOUNoise σ t x * (logisticOUNoise σ t x)ᵀ).PosDef ∧
      ¬ (pnoaNoiseMatrix (logisticOUNoise σ) (logisticOUXStar rbar b) t *
        (pnoaNoiseMatrix (logisticOUNoise σ) (logisticOUXStar rbar b) t)ᵀ).PosDef) ∧
    (∀ {m₀ σ₀ θ : ℝ}, 0 < rbar → 0 < m₀ → rbar ≠ m₀ → 0 < b → 0 < σ₀ → 0 < θ →
      PNOAAssumptionOn logisticOUStateSpace (logisticOUDrift rbar m₀ b)
        (logisticOUNoise (logisticOUHarmonicNoise σ₀ θ)) θ (logisticOUXStar rbar b) ∧
      ∀ {ε t : ℝ}, 0 < ε → 0 ≤ t → (logisticOUCov rbar m₀ b σ₀ θ ε t).PosDef) := by
  refine ⟨fun σ t x ↦ ?_, fun {m₀ σ₀ θ} hr hm hrm hb hσ hθ ↦ ?_⟩
  · have hdeg : ∀ y : Fin 2 → ℝ,
        ¬ (logisticOUNoise σ t y * (logisticOUNoise σ t y)ᵀ).PosDef := fun y hpd ↦ by
      have hp := hpd.dotProduct_mulVec_pos (x := (![1, 0] : Fin 2 → ℝ))
        (fun h0 ↦ by simpa using congrFun h0 0)
      simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.mul_apply,
        Matrix.transpose_apply, Fin.sum_univ_two, Fin.isValue, logisticOUNoise_apply, ↓reduceIte,
        zero_ne_one, one_ne_zero, mul_zero, add_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, mul_one] at hp
      exact lt_irrefl 0 hp
    exact ⟨hdeg x, by simpa only [pnoaNoiseMatrix_def] using hdeg (logisticOUXStar rbar b t)⟩
  · exact ⟨logisticOU_pnoaAssumptionOn hr hm hb hθ (continuous_logisticOUHarmonicNoise σ₀ θ)
        (periodic_logisticOUHarmonicNoise σ₀ hθ.ne'),
      fun hε ht ↦ logisticOUCov_posDef hr hm hrm hb.ne' hσ hθ hε ht⟩

/-- **Realization `(\otimes-1)` (`L1193`)**: for any `rbar, m₀, b, \sigma_0, \theta, \epsilon > 0`
with `rbar ≠ m₀`, there exists a filtered probability space `(ℱ, W, P)` and `ℱ 0`-measurable `Z_0`
such that the linearized periodic SDE solution around `(\overline{r}/b, \overline{r})^\top` is
`\theta`-periodic in distribution with Gaussian law
`\mathbb{N}_2((\overline{r}/b, \overline{r})^\top, \Sigma^c_\epsilon(t))` and smooth Gaussian PDF
for all `t \ge 0`. -/
theorem logisticOU_linearized_sps {rbar m₀ b σ₀ θ ε : ℝ} (hr : 0 < rbar) (hm : 0 < m₀)
    (hrm : rbar ≠ m₀) (hb : 0 < b) (hσ : 0 < σ₀) (hθ : 0 < θ) (hε : 0 < ε) :
    let σ := logisticOUHarmonicNoise σ₀ θ;
    let CStar := pnoaDriftJacobian (logisticOUDrift rbar m₀ b) (logisticOUXStar rbar b);
    let ΓStar := pnoaNoiseMatrix (logisticOUNoise σ) (logisticOUXStar rbar b);
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (W : Fin 2 → ℝ≥0 → Ω → ℝ) (P : Measure Ω) (Z₀ : Ω → Fin 2 → ℝ)
      (hW : IsFilteredIndepPreBrownian ℱ W P),
      (∀ j : Fin 2, ∀ᵐ ω ∂P, Continuous (W j · ω)) ∧
      Measurable[ℱ 0] Z₀ ∧
      HasLaw (fun ω ↦ WithLp.toLp 2 (Z₀ ω))
        (multivariateGaussian 0 (logisticOUInitCov rbar m₀ b σ₀ θ ε)) P ∧
      let Xε := fun t ω ↦ ![rbar / b, rbar] + linearPeriodicSDESol hW CStar ΓStar Z₀ ε t ω;
      (∀ t : ℝ, 0 ≤ t →
        HasLaw (fun ω ↦ WithLp.toLp 2 (Xε t ω))
          (multivariateGaussian (WithLp.toLp 2 ![rbar / b, rbar])
            (logisticOUCov rbar m₀ b σ₀ θ ε t)) P) ∧
      IsPeriodicInDist P (fun t ω ↦ WithLp.toLp 2 (Xε t ω)) θ ∧
      (∀ t : ℝ, 0 ≤ t →
        HasPDF (fun ω ↦ WithLp.toLp 2 (Xε t ω)) P ∧
          pdf (fun ω ↦ WithLp.toLp 2 (Xε t ω)) P =ᵐ[volume]
            multivariateGaussianPDF (WithLp.toLp 2 ![rbar / b, rbar])
              (logisticOUCov rbar m₀ b σ₀ θ ε t)) := by
  dsimp only
  let σ := logisticOUHarmonicNoise σ₀ θ
  let hA := logisticOU_pnoaAssumptionOn hr hm hb hθ
    (continuous_logisticOUHarmonicNoise σ₀ θ) (periodic_logisticOUHarmonicNoise σ₀ hθ.ne')
  obtain ⟨sd⟩ := exists_pnoaSpectralData hA
  let hval := fun k : Fin sd.ξ ↦ canonicalElim_isElimPivotChain (pnoaRotMonodromy sd) (sd.φ k)
  obtain ⟨Ω, mΩ, ℱ, W, P, Z₀, hW, hcW, hZ₀, hZ₀_law, hlaw, hper, hpdf⟩ :=
    thm3_1_exists_linearized_sps hA sd hval hε.le
  have hinit_eq : pnoaInitCov sd hval ε = logisticOUInitCov rbar m₀ b σ₀ θ ε :=
    (logisticOUInitCov_eq_pnoaInitCov hr hm hb hθ hrm σ₀ sd hval ε).symm
  have hcov_eq : ∀ t : ℝ, pnoaCov sd hval ε t = logisticOUCov rbar m₀ b σ₀ θ ε t :=
    fun t ↦ (logisticOUCov_eq_pnoaCov hr hm hb hθ hrm σ₀ sd hval ε t).symm
  have hX_fun : (fun t ω ↦ WithLp.toLp 2 (logisticOUXStar rbar b t +
      linearPeriodicSDESol hW (pnoaDriftJacobian (logisticOUDrift rbar m₀ b)
        (logisticOUXStar rbar b))
        (pnoaNoiseMatrix (logisticOUNoise σ) (logisticOUXStar rbar b)) Z₀ ε t ω)) =
      (fun t ω ↦ WithLp.toLp 2 (![rbar / b, rbar] +
        linearPeriodicSDESol hW (pnoaDriftJacobian (logisticOUDrift rbar m₀ b)
          (logisticOUXStar rbar b))
          (pnoaNoiseMatrix (logisticOUNoise σ) (logisticOUXStar rbar b)) Z₀ ε t ω)) := by
    simp only [logisticOUXStar_eq_vec]
  refine ⟨Ω, mΩ, ℱ, W, P, Z₀, hW, hcW, hZ₀, hinit_eq ▸ hZ₀_law, ?_, ?_, ?_⟩
  · intro t ht; simpa only [logisticOUXStar_eq_vec, hcov_eq] using hlaw t ht
  · rwa [← hX_fun]
  · intro t ht
    have hpd := logisticOUCov_posDef hr hm hrm hb.ne' hσ hθ hε ht
    simpa only [logisticOUXStar_eq_vec, hcov_eq] using hpdf t ht (by rwa [hcov_eq])

/-- **Remark  (`L1325`--`L1334`, equal-rate case `m_0 = \overline{r}`)**:
when `m_0 = \overline{r} > 0`, Assumption 2.1 holds with `logisticOUFundMatEqual`,
`pnoaGramianAtPeriod` is `PosDef`, `\xi = 2`, and `pnoaInitCov` and `pnoaCov` (`t \ge 0`)
are `PosDef`. -/
theorem logisticOU_equal_rate_posDef {rbar b σ₀ θ ε : ℝ} (hr : 0 < rbar) (hb : 0 < b)
    (hσ : 0 < σ₀) (hθ : 0 < θ) (hε : 0 < ε) :
    let hA := logisticOU_pnoaAssumptionOn hr hr hb hθ (continuous_logisticOUHarmonicNoise σ₀ θ)
      (periodic_logisticOUHarmonicNoise σ₀ hθ.ne');
    (∀ t : ℝ, fundamentalMatrix (pnoaDriftJacobian (logisticOUDrift rbar rbar b)
          (logisticOUXStar rbar b)) t = logisticOUFundMatEqual rbar b t ∧
        fundamentalMatrixInv (pnoaDriftJacobian (logisticOUDrift rbar rbar b)
          (logisticOUXStar rbar b)) t = logisticOUFundMatEqual rbar b (-t)) ∧
      (pnoaGramianAtPeriod hA).PosDef ∧ (∀ sd : PNOASpectralData hA, sd.ξ = 2) ∧
      ∀ (sd : PNOASpectralData hA) {η : Fin sd.ξ → ℕ} {ν : Fin sd.ξ → ℕ → Fin 2}
        (hval : ∀ k : Fin sd.ξ, IsElimPivotChain (pnoaRotMonodromy sd) (sd.φ k) (η k) (ν k)),
        (pnoaInitCov sd hval ε).PosDef ∧ ∀ t : ℝ, 0 ≤ t → (pnoaCov sd hval ε t).PosDef := by
  dsimp only
  let σ := logisticOUHarmonicNoise σ₀ θ
  let hA := logisticOU_pnoaAssumptionOn hr hr hb hθ
    (continuous_logisticOUHarmonicNoise σ₀ θ) (periodic_logisticOUHarmonicNoise σ₀ hθ.ne')
  have hC : pnoaDriftJacobian (logisticOUDrift rbar rbar b) (logisticOUXStar rbar b) =
      fun _ ↦ logisticOUJac rbar rbar b := funext (pnoaDriftJacobian_logisticOU rbar rbar hb.ne')
  have hfund : ∀ t : ℝ, fundamentalMatrix (pnoaDriftJacobian (logisticOUDrift rbar rbar b)
          (logisticOUXStar rbar b)) t = logisticOUFundMatEqual rbar b t ∧
        fundamentalMatrixInv (pnoaDriftJacobian (logisticOUDrift rbar rbar b)
          (logisticOUXStar rbar b)) t = logisticOUFundMatEqual rbar b (-t) :=
    fun t ↦ by rw [hC]; exact logisticOUFundMatEqual_eq rbar rbar hb.ne' rfl t
  have hGθ_pd : (diffusionGramian (pnoaDriftJacobian (logisticOUDrift rbar rbar b)
        (logisticOUXStar rbar b))
      (pnoaNoiseMatrix (logisticOUNoise σ) (logisticOUXStar rbar b)) θ).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      ((Matrix.conjTranspose_eq_transpose_of_trivial _).trans
        (isSymm_diffusionGramian hA.continuous_jacobian hA.continuous_noise θ)) fun v hv ↦ ?_
    rw [star_trivial, dotProduct_diffusionGramian_mulVec hA.continuous_jacobian
      hA.continuous_noise v θ]
    let g : ℝ → ℝ := fun s ↦ v ⬝ᵥ (((fundamentalMatrixInv
      (pnoaDriftJacobian (logisticOUDrift rbar rbar b) (logisticOUXStar rbar b)) s *
      pnoaNoiseMatrix (logisticOUNoise σ) (logisticOUXStar rbar b) s) *
      (fundamentalMatrixInv (pnoaDriftJacobian (logisticOUDrift rbar rbar b)
        (logisticOUXStar rbar b)) s *
        pnoaNoiseMatrix (logisticOUNoise σ) (logisticOUXStar rbar b) s)ᵀ) *ᵥ v)
    have hg_cont : Continuous g := Continuous.dotProduct continuous_const
      ((continuous_diffusionIntegrand hA.continuous_jacobian hA.continuous_noise).matrix_mulVec
        continuous_const)
    have hg_eq : ∀ s : ℝ, g s =
        (σ s * Real.exp (rbar * s) * (-(v 0 * rbar * s / b) + v 1)) ^ 2 := fun s ↦ by
      dsimp only [g]; rw [(hfund s).2, pnoaNoiseMatrix_logisticOU]
      simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_two, Fin.isValue, logisticOUFundMatEqual_apply, logisticOUNoise_apply,
        mul_neg, ↓reduceIte, zero_ne_one, one_ne_zero, mul_zero, zero_add, add_zero]; ring
    have hg_nn : ∀ s : ℝ, 0 ≤ g s := fun s ↦ by rw [hg_eq s]; exact sq_nonneg _
    have hsin1 : σ (θ / 4) = σ₀ := by
      simp only [σ, logisticOUHarmonicNoise_apply]
      rw [show 2 * Real.pi * (θ / 4) / θ = Real.pi / 2 by field_simp [hθ.ne']; ring,
        Real.sin_pi_div_two, mul_one]
    have hsin2 : σ (3 * θ / 4) = -σ₀ := by
      simp only [σ, logisticOUHarmonicNoise_apply]
      rw [show 2 * Real.pi * (3 * θ / 4) / θ = Real.pi + Real.pi / 2 by
          field_simp [hθ.ne']; ring,
        Real.sin_add_pi_div_two, Real.cos_pi, mul_neg_one]
    have hex : ∃ s ∈ Set.Icc (0 : ℝ) θ, 0 < g s := by
      by_cases h1 : -(v 0 * rbar * (θ / 4) / b) + v 1 ≠ 0
      · refine ⟨θ / 4, ⟨by linarith, by linarith⟩, ?_⟩
        rw [hg_eq, hsin1]
        exact sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero hσ.ne' (Real.exp_pos _).ne') h1)
      · rw [not_ne_iff] at h1
        have h2 : -(v 0 * rbar * (3 * θ / 4) / b) + v 1 ≠ 0 := fun h2eq ↦ hv <| by
          have hv0 : v 0 = 0 := (mul_eq_zero.mp (by linear_combination h1 - h2eq :
            v 0 * (rbar * (θ / 2) / b) = 0)).resolve_right (by positivity)
          have hv1 : v 1 = 0 := by rw [hv0] at h1; simpa using h1
          ext i; fin_cases i <;> assumption
        refine ⟨3 * θ / 4, ⟨by linarith, by linarith⟩, ?_⟩
        rw [hg_eq, hsin2]
        exact sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hσ.ne')
          (Real.exp_pos _).ne') h2)
    exact intervalIntegral.integral_pos hθ hg_cont.continuousOn (fun s _ ↦ hg_nn s) hex
  have hM_pd : (pnoaGramianAtPeriod hA).PosDef := by
    rw [pnoaGramianAtPeriod_def]
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.IsUnit.posDef_star_right_conjugate_iff
        (isUnit_fundamentalMatrix hA.continuous_jacobian θ)).mpr hGθ_pd
  have hbridge := xi_eq_two_and_posDef_of_pnoaGramian_posDef hA hM_pd
  exact ⟨hfund, hM_pd, hbridge.1, fun sd η ν hval ↦ hbridge.2 sd hval hε⟩

end Remark1AndRealization

/-! ### 4. Remark 5 (, `L1195`--`L1224`): Monte Carlo Estimators -/

section Remark5MonteCarlo

/-- Empirical sample mean `\overline{\mathrm{M}}(j, \mathbf{Num})` at unit time `j` (`L1206`). -/
def mcSampleMean {Num T : ℕ} (samples : Fin Num → Fin T → ℝ) (j : Fin T) : ℝ :=
  (∑ i : Fin Num, samples i j) / (Num : ℝ)

theorem mcSampleMean_def {Num T : ℕ} : (mcSampleMean (Num := Num) (T := T)) =
    fun samples j ↦ (∑ i : Fin Num, samples i j) / (Num : ℝ) := by rfl

@[simp, grind =]
theorem mcSampleMean_apply {Num T : ℕ} (samples : Fin Num → Fin T → ℝ) (j : Fin T) :
    mcSampleMean samples j = (∑ i : Fin Num, samples i j) / (Num : ℝ) := by rfl

/-- Empirical `2 × 2` sample covariance matrix `\overline{\mathrm{Cov}}(j, \mathbf{Num})` at
unit time `j` (`L1206`--`L1208`; note totalized division by `0` when `Num ≤ 1`). -/
def mcSampleCovMatrix {Num T : ℕ} (xEmp rEmp : Fin Num → Fin T → ℝ) (j : Fin T) :
    Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun a b : Fin 2 ↦ (∑ i : Fin Num,
  (if a = 0 then xEmp i j - mcSampleMean xEmp j else rEmp i j - mcSampleMean rEmp j) *
  (if b = 0 then xEmp i j - mcSampleMean xEmp j else rEmp i j - mcSampleMean rEmp j)) /
  ((Num : ℝ) - 1)

theorem mcSampleCovMatrix_def {Num T : ℕ} : (mcSampleCovMatrix (Num := Num) (T := T)) =
    fun xEmp rEmp j ↦ Matrix.of fun a b : Fin 2 ↦ (∑ i : Fin Num,
      (if a = 0 then xEmp i j - mcSampleMean xEmp j else rEmp i j - mcSampleMean rEmp j) *
      (if b = 0 then xEmp i j - mcSampleMean xEmp j else rEmp i j - mcSampleMean rEmp j)) /
      ((Num : ℝ) - 1) := by rfl

@[simp, grind =]
theorem mcSampleCovMatrix_apply {Num T : ℕ} (xEmp rEmp : Fin Num → Fin T → ℝ) (j : Fin T)
    (a b : Fin 2) : mcSampleCovMatrix xEmp rEmp j a b = (∑ i : Fin Num,
      (if a = 0 then xEmp i j - mcSampleMean xEmp j else rEmp i j - mcSampleMean rEmp j) *
      (if b = 0 then xEmp i j - mcSampleMean xEmp j else rEmp i j - mcSampleMean rEmp j)) /
      ((Num : ℝ) - 1) := by rfl

/-- Average relative error `\overline{\mathbb{A}\mathrm{ee}}` for empirical means (`L1213`;
note totalized division by `0` when `T = 0` or `mcSampleMean samples j = 0`). -/
def mcMeanAvgRelError {Num T : ℕ} (samples : Fin Num → Fin T → ℝ) (target : Fin T → ℝ) : ℝ :=
  (∑ j : Fin T, |mcSampleMean samples j - target j| / mcSampleMean samples j) / (T : ℝ)

theorem mcMeanAvgRelError_def {Num T : ℕ} : (mcMeanAvgRelError (Num := Num) (T := T)) =
    fun samples target ↦ (∑ j : Fin T,
      |mcSampleMean samples j - target j| / mcSampleMean samples j) / (T : ℝ) := by rfl

@[simp, grind =]
theorem mcMeanAvgRelError_apply {Num T : ℕ} (samples : Fin Num → Fin T → ℝ) (target : Fin T → ℝ) :
    mcMeanAvgRelError samples target = (∑ j : Fin T,
      |mcSampleMean samples j - target j| / mcSampleMean samples j) / (T : ℝ) := by rfl

/-- Average relative error `\overline{\mathbb{A}\mathrm{ev}}_{ab}` for empirical covariance entry
`(a, b)` (`L1216`--`L1219`; note totalized division by `0` when `T = 0` or empirical entry is
`0`). -/
def mcCovAvgRelError {Num T : ℕ} (xEmp rEmp : Fin Num → Fin T → ℝ) (a b : Fin 2)
    (target : Fin T → Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (∑ j : Fin T, |mcSampleCovMatrix xEmp rEmp j a b - target j a b| /
    mcSampleCovMatrix xEmp rEmp j a b) / (T : ℝ)

theorem mcCovAvgRelError_def {Num T : ℕ} : (mcCovAvgRelError (Num := Num) (T := T)) =
    fun xEmp rEmp a b target ↦ (∑ j : Fin T, |mcSampleCovMatrix xEmp rEmp j a b - target j a b| /
      mcSampleCovMatrix xEmp rEmp j a b) / (T : ℝ) := by rfl

@[simp, grind =]
theorem mcCovAvgRelError_apply {Num T : ℕ} (xEmp rEmp : Fin Num → Fin T → ℝ) (a b : Fin 2)
    (target : Fin T → Matrix (Fin 2) (Fin 2) ℝ) :
    mcCovAvgRelError xEmp rEmp a b target = (∑ j : Fin T,
      |mcSampleCovMatrix xEmp rEmp j a b - target j a b| /
        mcSampleCovMatrix xEmp rEmp j a b) / (T : ℝ) := by rfl

theorem isSymm_mcSampleCovMatrix {Num T : ℕ} (xEmp rEmp : Fin Num → Fin T → ℝ) (j : Fin T) :
    (mcSampleCovMatrix xEmp rEmp j).IsSymm := by
  ext a b; simp [mcSampleCovMatrix_apply, mul_comm]

theorem posSemidef_mcSampleCovMatrix {Num T : ℕ} (hNum : 2 ≤ Num)
    (xEmp rEmp : Fin Num → Fin T → ℝ) (j : Fin T) :
    (mcSampleCovMatrix xEmp rEmp j).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    ((Matrix.conjTranspose_eq_transpose_of_trivial _).trans
      (isSymm_mcSampleCovMatrix xEmp rEmp j).eq) fun v ↦ ?_
  have hden : 0 ≤ (Num : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Num : ℝ) := by exact_mod_cast hNum
    linarith
  let dx : Fin Num → ℝ := fun i ↦ xEmp i j - mcSampleMean xEmp j
  let dr : Fin Num → ℝ := fun i ↦ rEmp i j - mcSampleMean rEmp j
  have hquad : v ⬝ᵥ (mcSampleCovMatrix xEmp rEmp j *ᵥ v) =
      (∑ i : Fin Num, (v 0 * dx i + v 1 * dr i) ^ 2) / ((Num : ℝ) - 1) := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue, mcSampleCovMatrix_apply,
      dx, dr, ↓reduceIte, one_ne_zero]
    simp_rw [div_mul_eq_mul_div]; simp_rw [← add_div]; simp_rw [mul_div_assoc']; rw [← add_div]
    congr 1; simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  rw [star_trivial, hquad]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hden

/-- Cauchy--Schwarz inequality `(\overline{\mathrm{Cov}}_{12})^2 \le
\overline{\mathrm{Cov}}_{11} \overline{\mathrm{Cov}}_{22}` for sample covariances. -/
theorem mcSampleCovMatrix_cauchy_schwarz {Num T : ℕ} (xEmp rEmp : Fin Num → Fin T → ℝ)
    (j : Fin T) :
    (mcSampleCovMatrix xEmp rEmp j 0 1) ^ 2 ≤
      mcSampleCovMatrix xEmp rEmp j 0 0 * mcSampleCovMatrix xEmp rEmp j 1 1 := by
  simp only [mcSampleCovMatrix_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
  rw [div_pow, div_mul_div_comm, ← sq]
  simp only [← sq]
  exact div_le_div_of_nonneg_right
    (Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin Num))
      (fun i ↦ xEmp i j - mcSampleMean xEmp j) (fun i ↦ rEmp i j - mcSampleMean rEmp j))
    (sq_nonneg _)

theorem mcMeanAvgRelError_nonneg {Num T : ℕ} (samples : Fin Num → Fin T → ℝ)
    (target : Fin T → ℝ) (hpos : ∀ j : Fin T, 0 ≤ mcSampleMean samples j) :
    0 ≤ mcMeanAvgRelError samples target := by
  rw [mcMeanAvgRelError_apply]
  exact div_nonneg (Finset.sum_nonneg fun j _ ↦ div_nonneg (abs_nonneg _) (hpos j))
    (Nat.cast_nonneg T)

theorem mcCovAvgRelError_nonneg {Num T : ℕ} (xEmp rEmp : Fin Num → Fin T → ℝ) (a b : Fin 2)
    (target : Fin T → Matrix (Fin 2) (Fin 2) ℝ)
    (hpos : ∀ j : Fin T, 0 ≤ mcSampleCovMatrix xEmp rEmp j a b) :
    0 ≤ mcCovAvgRelError xEmp rEmp a b target := by
  rw [mcCovAvgRelError_apply]
  exact div_nonneg (Finset.sum_nonneg fun j _ ↦ div_nonneg (abs_nonneg _) (hpos j))
    (Nat.cast_nonneg T)

theorem mcMeanAvgRelError_eq_zero_iff {Num T : ℕ} (hT : 0 < T)
    (samples : Fin Num → Fin T → ℝ) (target : Fin T → ℝ)
    (hpos : ∀ j : Fin T, 0 < mcSampleMean samples j) :
    mcMeanAvgRelError samples target = 0 ↔ ∀ j : Fin T, mcSampleMean samples j = target j := by
  rw [mcMeanAvgRelError_apply, div_eq_zero_iff,
    Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ div_nonneg (abs_nonneg _) (hpos j).le]
  have hTne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  simp only [hTne, or_false, Finset.mem_univ, forall_true_left, div_eq_zero_iff, abs_eq_zero,
    sub_eq_zero]
  exact ⟨fun h j ↦ (h j).resolve_right (hpos j).ne', fun h j ↦ Or.inl (h j)⟩

theorem mcCovAvgRelError_eq_zero_iff {Num T : ℕ} (hT : 0 < T)
    (xEmp rEmp : Fin Num → Fin T → ℝ) (a b : Fin 2)
    (target : Fin T → Matrix (Fin 2) (Fin 2) ℝ)
    (hpos : ∀ j : Fin T, 0 < mcSampleCovMatrix xEmp rEmp j a b) :
    mcCovAvgRelError xEmp rEmp a b target = 0 ↔
      ∀ j : Fin T, mcSampleCovMatrix xEmp rEmp j a b = target j a b := by
  rw [mcCovAvgRelError_apply, div_eq_zero_iff,
    Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ div_nonneg (abs_nonneg _) (hpos j).le]
  have hTne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  simp only [hTne, or_false, Finset.mem_univ, forall_true_left, div_eq_zero_iff, abs_eq_zero,
    sub_eq_zero]
  exact ⟨fun h j ↦ (h j).resolve_right (hpos j).ne', fun h j ↦ Or.inl (h j)⟩

end Remark5MonteCarlo

/-! ### 5. Example 5.1 (, `L1226`--`L1316`): Cases `(I)`--`(IV)` & Bounds -/

section Example5_1

/-- Unified theoretical certification of **Example 5.1 (, `L1226`--`L1316`)** for
all four parameter regimes `(I)`: `(0.01, 50)`, `(II)`: `(0.01, 100)`, `(III)`: `(0.05, 100)`,
and `(IV)`: `(0.1, 100)` with `\overline{r} = 0.5`, `m_0 = 0.3`, `b = 0.5`, `\sigma_0 = 0.1`. -/
theorem logisticOU_ex51_cases :
    ∀ p ∈ ({(1 / 100, 50), (1 / 100, 100), (1 / 20, 100), (1 / 10, 100)} : Finset (ℝ × ℝ)),
      let ε := p.1; let θ := p.2;
      PNOAAssumptionOn logisticOUStateSpace (logisticOUDrift (1 / 2) (3 / 10) (1 / 2))
        (logisticOUNoise (logisticOUHarmonicNoise (1 / 10) θ)) θ
        (logisticOUXStar (1 / 2) (1 / 2)) ∧
      (logisticOUNabla0 (1 / 2) (3 / 10) (1 / 2) (1 / 10) θ θ).PosDef ∧
      (logisticOUInitCov (1 / 2) (3 / 10) (1 / 2) (1 / 10) θ ε).PosDef ∧
      (∀ t : ℝ, 0 ≤ t → (logisticOUCov (1 / 2) (3 / 10) (1 / 2) (1 / 10) θ ε t).PosDef) ∧
      ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ)
        (W : Fin 2 → ℝ≥0 → Ω → ℝ) (P : Measure Ω) (Z₀ : Ω → Fin 2 → ℝ)
        (hW : IsFilteredIndepPreBrownian ℱ W P),
        let CStar := pnoaDriftJacobian (logisticOUDrift (1 / 2) (3 / 10) (1 / 2))
          (logisticOUXStar (1 / 2) (1 / 2));
        let ΓStar := pnoaNoiseMatrix
          (logisticOUNoise (logisticOUHarmonicNoise (1 / 10) θ))
          (logisticOUXStar (1 / 2) (1 / 2));
        let Xε := fun t ω ↦ ![1, 1 / 2] + linearPeriodicSDESol hW CStar ΓStar Z₀ ε t ω;
        (∀ t : ℝ, 0 ≤ t →
          HasLaw (fun ω ↦ WithLp.toLp 2 (Xε t ω))
            (multivariateGaussian (WithLp.toLp 2 ![1, 1 / 2])
              (logisticOUCov (1 / 2) (3 / 10) (1 / 2) (1 / 10) θ ε t)) P) ∧
        IsPeriodicInDist P (fun t ω ↦ WithLp.toLp 2 (Xε t ω)) θ ∧
        (∀ t : ℝ, 0 ≤ t →
          HasPDF (fun ω ↦ WithLp.toLp 2 (Xε t ω)) P ∧
            pdf (fun ω ↦ WithLp.toLp 2 (Xε t ω)) P =ᵐ[volume]
              multivariateGaussianPDF (WithLp.toLp 2 ![1, 1 / 2])
                (logisticOUCov (1 / 2) (3 / 10) (1 / 2) (1 / 10) θ ε t)) := by
  intro p hp
  have hpos : 0 < p.1 ∧ 0 < p.2 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> norm_num
  have hr : (0 : ℝ) < 1 / 2 := by norm_num
  have hm : (0 : ℝ) < 3 / 10 := by norm_num
  have hrm : (1 / 2 : ℝ) ≠ 3 / 10 := by norm_num
  have hb : (0 : ℝ) < 1 / 2 := by norm_num
  have hσ : (0 : ℝ) < 1 / 10 := by norm_num
  refine ⟨logisticOU_pnoaAssumptionOn hr hm hb hpos.2
      (continuous_logisticOUHarmonicNoise (1 / 10) p.2)
      (periodic_logisticOUHarmonicNoise (1 / 10) hpos.2.ne'),
    (logisticOUNabla0_period_posDef hr hm hrm hb.ne' hσ hpos.2).2,
    logisticOUInitCov_posDef hr hm hrm hb.ne' hσ hpos.2 hpos.1,
    fun t ht ↦ logisticOUCov_posDef hr hm hrm hb.ne' hσ hpos.2 hpos.1 ht, ?_⟩
  obtain ⟨Ω, mΩ, ℱ, W, P, Z₀, hW, _, _, _, hlaw, hper, hpdf⟩ :=
    logisticOU_linearized_sps hr hm hrm hb hσ hpos.2 hpos.1
  rw [show (1 / 2 : ℝ) / (1 / 2 : ℝ) = 1 by norm_num] at hlaw hper hpdf
  exact ⟨Ω, mΩ, ℱ, W, P, Z₀, hW, hlaw, hper, hpdf⟩

private lemma pi_sq_bounds :
    (986960437 / 100000000 : ℝ) < Real.pi ^ 2 ∧ Real.pi ^ 2 < (986960445 / 100000000 : ℝ) := by
  have hlo : (3.14159265 : ℝ) < Real.pi := by linarith [Real.pi_gt_d20]
  have hhi : Real.pi < (3.14159266 : ℝ) := by linarith [Real.pi_lt_d20]
  constructor <;> nlinarith

private lemma pi_sq_div_bounds {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (986960437 / 100000000 : ℝ) / (a + b * (986960437 / 100000000)) <
        Real.pi ^ 2 / (a + b * Real.pi ^ 2) ∧
      Real.pi ^ 2 / (a + b * Real.pi ^ 2) <
        (986960445 / 100000000 : ℝ) / (a + b * (986960445 / 100000000)) := by
  have ⟨h1, h2⟩ := pi_sq_bounds
  have hp1 : (0 : ℝ) < a + b * (986960437 / 100000000) := by positivity
  have hp2 : (0 : ℝ) < a + b * Real.pi ^ 2 := by positivity
  have hp3 : (0 : ℝ) < a + b * (986960445 / 100000000) := by positivity
  refine ⟨sub_pos.mp ?_, sub_pos.mp ?_⟩
  · rw [div_sub_div _ _ hp2.ne' hp1.ne']; exact div_pos (by nlinarith) (mul_pos hp2 hp1)
  · rw [div_sub_div _ _ hp3.ne' hp2.ne']; exact div_pos (by nlinarith) (mul_pos hp3 hp2)

/-- Verified 5-decimal-place bounds for **Example 5.1 Case (I)** (`(\epsilon, \theta) =
(0.01, 50)`, `L1233`--`L1236`), proving `|10^4 \Sigma^c_\epsilon(0)_{ij} - \mathrm{printed}|
< 5 \times 10^{-6}` against `[[1.04524, 0.34123], [0.34123, 0.12439]]`. -/
theorem logisticOU_ex51_caseI_bounds :
    let S₁ := logisticOUInitCov (1 / 2) (3 / 10) (1 / 2) (1 / 10) 50 (1 / 100);
    |10 ^ 4 * S₁ 0 0 - 1.04524| < 5e-6 ∧
      |10 ^ 4 * S₁ 0 1 - 0.34123| < 5e-6 ∧ |10 ^ 4 * S₁ 1 1 - 0.12439| < 5e-6 := by
  dsimp only
  set S₁ := logisticOUInitCov (1 / 2) (3 / 10) (1 / 2) (1 / 10) 50 (1 / 100)
  have hs00 := logisticOUInitCov11_simplified (rbar := 1 / 2) (m₀ := 3 / 10) (b := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (1 / 10)
    (θ := 50) (by norm_num) (1 / 100)
  have hs01 := logisticOUInitCov12_simplified (rbar := 1 / 2) (m₀ := 3 / 10) (b := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (1 / 10)
    (θ := 50) (by norm_num) (1 / 100)
  have hAm := pi_sq_div_bounds (a := 675 / 10) (b := 12 / 10) (by norm_num) (by norm_num)
  have hAr := pi_sq_div_bounds (a := 625 / 2) (b := 2) (by norm_num) (by norm_num)
  have hArm := pi_sq_div_bounds (a := 1280) (b := 64 / 5) (by norm_num) (by norm_num)
  have hS00 : 10 ^ 4 * S₁ 0 0 =
      25 * (Real.pi ^ 2 / (675 / 10 + 12 / 10 * Real.pi ^ 2)) +
        25 * (Real.pi ^ 2 / (625 / 2 + 2 * Real.pi ^ 2)) -
        400 * (Real.pi ^ 2 / (1280 + 64 / 5 * Real.pi ^ 2)) := by
    simp only [S₁, logisticOUInitCov_apply, and_self, ↓reduceIte, hs00]; ring
  have hS01 : 10 ^ 4 * S₁ 0 1 =
      5 * (Real.pi ^ 2 / (675 / 10 + 12 / 10 * Real.pi ^ 2)) -
        40 * (Real.pi ^ 2 / (1280 + 64 / 5 * Real.pi ^ 2)) := by
    simp only [S₁, logisticOUInitCov_apply, zero_ne_one, and_false, ↓reduceIte, one_ne_zero,
      false_and, hs01]; ring
  have hS11 : 10 ^ 4 * S₁ 1 1 = Real.pi ^ 2 / (675 / 10 + 12 / 10 * Real.pi ^ 2) := by
    simp only [S₁, logisticOUInitCov_apply, one_ne_zero, ↓reduceIte, and_self,
      logisticOUInitCov22_apply]; ring
  rw [hS00, hS01, hS11]
  exact ⟨abs_lt.mpr ⟨by linarith [hAm.1, hAr.1, hArm.2], by linarith [hAm.2, hAr.2, hArm.1]⟩,
    abs_lt.mpr ⟨by linarith [hAm.1, hArm.2], by linarith [hAm.2, hArm.1]⟩,
    abs_lt.mpr ⟨by linarith [hAm.1], by linarith [hAm.2]⟩⟩

/-- Verified 5-decimal-place bounds for **Example 5.1 Case (II)** (`(\epsilon, \theta) =
(0.01, 100)`, `L1268`--`L1271`), proving `|10^5 \Sigma^c_\epsilon(0)_{ij} - \mathrm{printed}|
< 5 \times 10^{-6}` against `[[3.17278, 0.99841], [0.99841, 0.35018]]`. -/
theorem logisticOU_ex51_caseII_bounds :
    let S₂ := logisticOUInitCov (1 / 2) (3 / 10) (1 / 2) (1 / 10) 100 (1 / 100);
    |10 ^ 5 * S₂ 0 0 - 3.17278| < 5e-6 ∧
      |10 ^ 5 * S₂ 0 1 - 0.99841| < 5e-6 ∧ |10 ^ 5 * S₂ 1 1 - 0.35018| < 5e-6 := by
  dsimp only
  set S₂ := logisticOUInitCov (1 / 2) (3 / 10) (1 / 2) (1 / 10) 100 (1 / 100)
  have hs00 := logisticOUInitCov11_simplified (rbar := 1 / 2) (m₀ := 3 / 10) (b := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (1 / 10)
    (θ := 100) (by norm_num) (1 / 100)
  have hs01 := logisticOUInitCov12_simplified (rbar := 1 / 2) (m₀ := 3 / 10) (b := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (1 / 10)
    (θ := 100) (by norm_num) (1 / 100)
  have hAm := pi_sq_div_bounds (a := 270) (b := 12 / 10) (by norm_num) (by norm_num)
  have hAr := pi_sq_div_bounds (a := 1250) (b := 2) (by norm_num) (by norm_num)
  have hArm := pi_sq_div_bounds (a := 5120) (b := 64 / 5) (by norm_num) (by norm_num)
  have hS00 : 10 ^ 5 * S₂ 0 0 =
      250 * (Real.pi ^ 2 / (270 + 12 / 10 * Real.pi ^ 2)) +
        250 * (Real.pi ^ 2 / (1250 + 2 * Real.pi ^ 2)) -
        4000 * (Real.pi ^ 2 / (5120 + 64 / 5 * Real.pi ^ 2)) := by
    simp only [S₂, logisticOUInitCov_apply, and_self, ↓reduceIte, hs00]; ring
  have hS01 : 10 ^ 5 * S₂ 0 1 =
      50 * (Real.pi ^ 2 / (270 + 12 / 10 * Real.pi ^ 2)) -
        400 * (Real.pi ^ 2 / (5120 + 64 / 5 * Real.pi ^ 2)) := by
    simp only [S₂, logisticOUInitCov_apply, zero_ne_one, and_false, ↓reduceIte, one_ne_zero,
      false_and, hs01]; ring
  have hS11 : 10 ^ 5 * S₂ 1 1 = 10 * (Real.pi ^ 2 / (270 + 12 / 10 * Real.pi ^ 2)) := by
    simp only [S₂, logisticOUInitCov_apply, one_ne_zero, ↓reduceIte, and_self,
      logisticOUInitCov22_apply]; ring
  rw [hS00, hS01, hS11]
  exact ⟨abs_lt.mpr ⟨by linarith [hAm.1, hAr.1, hArm.2], by linarith [hAm.2, hAr.2, hArm.1]⟩,
    abs_lt.mpr ⟨by linarith [hAm.1, hArm.2], by linarith [hAm.2, hArm.1]⟩,
    abs_lt.mpr ⟨by linarith [hAm.1], by linarith [hAm.2]⟩⟩

end Example5_1

end Papers.arxiv_2407_09901
