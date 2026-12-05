module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xia Huang, Dong Ye, "On Sharp Anisotropic
   Hardy Inequalities", arXiv:2411.12322, https://arxiv.org/abs/2411.12322, DOI:
   https://doi.org/10.1093/imrn/rnaf110. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.Asymptotics.LogCutoff
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Optimal Parameter Constants, Algebraic Optimization, and Logarithmic Cutoff Asymptotics

This module formalizes the explicit sharp constants, constrained algebraic optimization,
sharpness parameter identities, exponent-reduction algebra, special-case evaluations, and
one-dimensional logarithmic cutoff asymptotic estimates used throughout the formalization of
Xia Huang and Dong Ye, *On sharp anisotropic Hardy inequalities* (`arXiv:2411.12322`, IMRN 2025,
DOI `10.1093/imrn/rnaf110`).

## Main declarations

* $L^2$ parameter constants and exact constrained maximization (`\max_{H_2 \ge 0} G_1`):
  `hardyParamK`, `hardyParamK_def`, `hardyParamK_eq_sq_sub_sq`, `sharpConstL2`,
  `sharpConstL2Prime`, `sharpConstL2_sub_one_eq`, `quadH`, `quadH2`, `quadG1`,
  `sharpConstL2_eq_of_le`, `sharpConstL2_eq_of_gt`, `sharpConstL2_pos`,
  `theta0`, `theta1`, `lambda1`, `lambda0`, `quadH2_theta0_lambda0`, `quadH2_theta1_lambda1`,
  `quadG1_theta0_lambda0`, `quadG1_theta1_lambda1`, `exists_theta_lambda_eq_sharpConstL2`,
  `quadG1_le_sharpConstL2_of_quadH2_nonneg`.
* Sharpness parameter identities across all three $L^2$ regimes:
  `theta0_neg`, `theta1_neg`, `lambda1_sq_eq`, `two_beta_add_sqrt_K_pos`,
  `sharpness_coeff_eq_sharpConstL2_of_gt`, `estK_general`, `two_beta_gt_neg_codim_of_K_le`,
  `quad_cross_identity_eq`.
* General $L^p$ ($p \ge 1$) parameter constants, optimization, and perturbation estimate:
  `sharpConstLp`, `gamma0Lp`, `tildeGamma0Lp`, `Hbar1`, `Hbar2`, `Htilde1`, `Htilde2`,
  `Hbar1_at_gamma0`, `Hbar1_le_sharpConstLp`, `Hbar2_at_gamma0_nonneg`,
  `Htilde1_at_tildeGamma0`, `Htilde1_le_sharpConstLp`, `Htilde2_at_tildeGamma0_nonneg`,
  `rpow_half_add_sub_le`.
* Anisotropic $L^p$-Caffarelli–Kohn–Nirenberg exponent reduction:
  `ckn_exponent_reduction`.
* Special-case evaluations and comparison against the printed general-$k$ formula:
  `sharpConstL2Prime_neg_half`, `sharpConstL2Prime_three_neg_half`, `mn2PrintedConst`,
  `sharpConstL2_three_one_zero_zero`, `mn2PrintedConst_three_one_zero_zero_gt`,
  `mn2PrintedConst_three_two_neg_half_lt`.
* Logarithmic cutoff asymptotic lemma and its rational-power application:
  `lemma_log_cutoff_asymp`, `lemma_log_cutoff_asymp_rpow_denom`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2411.12322`):
* `\label{thm1.1}`,
  and `\label{mn2}`.

## Formalization Notes

In `main.tex`, equation `\label{mn2}` prints
`((k + 2 * α) ^ 2 - (Real.sqrt (max K (n - k)) - (n - k) ^ 2)) / 4` (`mn2PrintedConst`)
instead of `((k + 2 * α) ^ 2 - (Real.sqrt (max K ((n - k) ^ 2)) - (n - k)) ^ 2) / 4`
(`sharpConstL2`). Here `mn2PrintedConst_three_one_zero_zero_gt` and
`mn2PrintedConst_three_two_neg_half_lt` compare the two formulas at `(3, 1, 0, 0)` and
`(3, 2, -1/2, -1/2)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace Papers.arxiv_2411_12322

/-! ### 1. $L^2$ Parameter Constants and Exact Constrained Optimization -/

section L2Parameters

/-- Auxiliary discriminant parameter `K = -4 * β * (n + 2 * α + β)` governing the regime split
in the sharp $L^2$ anisotropic Hardy constant. -/
def hardyParamK (n : ℕ) (α β : ℝ) : ℝ :=
  -4 * β * (n + 2 * α + β)

/-- Definitional unfolding of `hardyParamK`. -/
theorem hardyParamK_def (n : ℕ) (α β : ℝ) :
    hardyParamK n α β = -4 * β * (n + 2 * α + β) :=
  rfl

/-- Difference-of-squares form of the discriminant parameter `hardyParamK`. -/
theorem hardyParamK_eq_sq_sub_sq (n : ℕ) (α β : ℝ) :
    hardyParamK n α β = (n + 2 * α) ^ 2 - (n + 2 * α + 2 * β) ^ 2 := by
  rw [hardyParamK_def]
  ring

/-- Sharp $L^2$ anisotropic Hardy constant for the splitting `ℝ^n ≃ ℝ^k × ℝ^{n - k}` with
weights `|y|^{2α} |x|^{2β}` and `|y|^{2α + 2} |x|^{2β}`. -/
def sharpConstL2 (n k : ℕ) (α β : ℝ) : ℝ :=
  ((k + 2 * α) ^ 2 -
    (Real.sqrt (max (hardyParamK n α β) ((n - k : ℝ) ^ 2)) - (n - k : ℝ)) ^ 2) / 4

/-- Definitional unfolding of `sharpConstL2`. -/
theorem sharpConstL2_def (n k : ℕ) (α β : ℝ) :
    sharpConstL2 n k α β =
      ((k + 2 * α) ^ 2 -
        (Real.sqrt (max (hardyParamK n α β) ((n - k : ℝ) ^ 2)) - (n - k : ℝ)) ^ 2) / 4 :=
  rfl

/-- Sharp $L^2$ anisotropic Hardy constant in the codimension-one case `k = n - 1`. -/
def sharpConstL2Prime (n : ℕ) (α β : ℝ) : ℝ :=
  ((n - 1 + 2 * α) ^ 2 - (Real.sqrt (max (hardyParamK n α β) 1) - 1) ^ 2) / 4

/-- Definitional unfolding of `sharpConstL2Prime`. -/
theorem sharpConstL2Prime_def (n : ℕ) (α β : ℝ) :
    sharpConstL2Prime n α β =
      ((n - 1 + 2 * α) ^ 2 - (Real.sqrt (max (hardyParamK n α β) 1) - 1) ^ 2) / 4 :=
  rfl

/-- Specialization of `sharpConstL2` to `k = n - 1` agrees with `sharpConstL2Prime` for `2 ≤ n`. -/
theorem sharpConstL2_sub_one_eq {n : ℕ} (hn : 2 ≤ n) (α β : ℝ) :
    sharpConstL2 n (n - 1) α β = sharpConstL2Prime n α β := by
  have h1 : 1 ≤ n := by omega
  have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub h1, Nat.cast_one]
  rw [sharpConstL2_def, sharpConstL2Prime_def, hsub]
  have hd : (n : ℝ) - ((n : ℝ) - 1) = 1 := by ring
  rw [hd, one_pow]

/-- Quadratic objective `H(θ) = -θ * (k + 2 * α + θ)` arising from the cylindrical component. -/
def quadH (k : ℕ) (α θ : ℝ) : ℝ :=
  -θ * (k + 2 * α + θ)

/-- Definitional unfolding of `quadH`. -/
theorem quadH_def (k : ℕ) (α θ : ℝ) :
    quadH k α θ = -θ * (k + 2 * α + θ) :=
  rfl

/-- Quadratic constraint function `H₂(θ, λ) = λ * (n + 2 * α + 2 * β + 2 * θ + λ) + 2 * β * θ`
multiplying the nonnegative angular remainder `|x''|² / (|y|² |x|²)`. -/
def quadH2 (n : ℕ) (α β θ lam : ℝ) : ℝ :=
  lam * (n + 2 * α + 2 * β + 2 * θ + lam) + 2 * β * θ

/-- Definitional unfolding of `quadH2`. -/
theorem quadH2_def (n : ℕ) (α β θ lam : ℝ) :
    quadH2 n α β θ lam = lam * (n + 2 * α + 2 * β + 2 * θ + lam) + 2 * β * θ :=
  rfl

/-- Effective $L^2$ Hardy weight coefficient `G₁(θ, λ) = H(θ) - H₂(θ, λ)`. -/
def quadG1 (n k : ℕ) (α β θ lam : ℝ) : ℝ :=
  quadH k α θ - quadH2 n α β θ lam

/-- Definitional unfolding of `quadG1`. -/
theorem quadG1_def (n k : ℕ) (α β θ lam : ℝ) :
    quadG1 n k α β θ lam = quadH k α θ - quadH2 n α β θ lam :=
  rfl

/-- In the subcritical regime `K ≤ (n - k)²` with `k ≤ n`, `sharpConstL2` simplifies to
`(k + 2 * α)² / 4`. -/
theorem sharpConstL2_eq_of_le {n k : ℕ} {α β : ℝ} (hk : k ≤ n)
    (hK : hardyParamK n α β ≤ (n - k : ℝ) ^ 2) :
    sharpConstL2 n k α β = (k + 2 * α) ^ 2 / 4 := by
  have hd : 0 ≤ (n - k : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hk)
  rw [sharpConstL2_def, max_eq_right hK, Real.sqrt_sq hd, sub_self, zero_pow two_ne_zero, sub_zero]

/-- In the supercritical regime `(n - k)² < K`, `sharpConstL2` equals
`((k + 2 * α)² - (√K - (n - k))²) / 4`. -/
theorem sharpConstL2_eq_of_gt {n k : ℕ} {α β : ℝ}
    (hK : (n - k : ℝ) ^ 2 < hardyParamK n α β) :
    sharpConstL2 n k α β =
      ((k + 2 * α) ^ 2 - (Real.sqrt (hardyParamK n α β) - (n - k : ℝ)) ^ 2) / 4 := by
  rw [sharpConstL2_def, max_eq_left hK.le]

/-- Strict positivity of `sharpConstL2 n k α β` under `k ≤ n`, `0 < k + 2 * α`, and
`-n < 2 * (α + β)`. -/
theorem sharpConstL2_pos {n k : ℕ} {α β : ℝ} (hk : k ≤ n)
    (hα : 0 < (k : ℝ) + 2 * α) (hαβ : -(n : ℝ) < 2 * (α + β)) :
    0 < sharpConstL2 n k α β := by
  by_cases hK : hardyParamK n α β ≤ (n - k : ℝ) ^ 2
  · rw [sharpConstL2_eq_of_le hk hK]
    positivity
  · push Not at hK
    rw [sharpConstL2_eq_of_gt hK]
    have hd : 0 ≤ (n - k : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hk)
    have hK_pos : 0 < hardyParamK n α β := lt_of_le_of_lt (sq_nonneg _) hK
    have hsqrt_gt : (n - k : ℝ) < Real.sqrt (hardyParamK n α β) := by
      rw [← Real.sqrt_sq hd]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hK
    have hnα_pos : 0 < (n : ℝ) + 2 * α := by linarith
    have hsum_pos : 0 < (n : ℝ) + 2 * α + 2 * β := by linarith
    have hK_lt : hardyParamK n α β < ((n : ℝ) + 2 * α) ^ 2 := by
      rw [hardyParamK_eq_sq_sub_sq]
      nlinarith
    have hsqrt_lt : Real.sqrt (hardyParamK n α β) < (n : ℝ) + 2 * α := by
      rw [← Real.sqrt_sq hnα_pos.le]
      exact Real.sqrt_lt_sqrt hK_pos.le hK_lt
    have hf1 : 0 < (k : ℝ) + 2 * α - (Real.sqrt (hardyParamK n α β) - (n - k : ℝ)) := by
      linarith
    have hf2 : 0 < (k : ℝ) + 2 * α + (Real.sqrt (hardyParamK n α β) - (n - k : ℝ)) := by
      linarith
    nlinarith

/-- Optimal cylindrical exponent `θ₀ = -(k + 2 * α) / 2` in the regime `K ≤ (n - k)²`. -/
def theta0 (k : ℕ) (α : ℝ) : ℝ :=
  -(k + 2 * α) / 2

/-- Definitional unfolding of `theta0`. -/
theorem theta0_def (k : ℕ) (α : ℝ) :
    theta0 k α = -(k + 2 * α) / 2 :=
  rfl

/-- Optimal cylindrical exponent `θ₁ = (-(n + 2 * α) + √K) / 2` in the regime `K > (n - k)²`. -/
def theta1 (n : ℕ) (α β : ℝ) : ℝ :=
  (-(n + 2 * α) + Real.sqrt (hardyParamK n α β)) / 2

/-- Definitional unfolding of `theta1`. -/
theorem theta1_def (n : ℕ) (α β : ℝ) :
    theta1 n α β = (-(n + 2 * α) + Real.sqrt (hardyParamK n α β)) / 2 :=
  rfl

/-- Optimal radial exponent `λ₁ = -β - √K / 2` in the regime `K > (n - k)²`. -/
def lambda1 (n : ℕ) (α β : ℝ) : ℝ :=
  -β - Real.sqrt (hardyParamK n α β) / 2

/-- Definitional unfolding of `lambda1`. -/
theorem lambda1_def (n : ℕ) (α β : ℝ) :
    lambda1 n α β = -β - Real.sqrt (hardyParamK n α β) / 2 :=
  rfl

/-- Optimal radial exponent `λ₀ = -β - ((n - k) + √((n - k)² - K)) / 2` in the regime
`K ≤ (n - k)²`. -/
def lambda0 (n k : ℕ) (α β : ℝ) : ℝ :=
  -β - ((n - k : ℝ) + Real.sqrt ((n - k : ℝ) ^ 2 - hardyParamK n α β)) / 2

/-- Definitional unfolding of `lambda0`. -/
theorem lambda0_def (n k : ℕ) (α β : ℝ) :
    lambda0 n k α β =
      -β - ((n - k : ℝ) + Real.sqrt ((n - k : ℝ) ^ 2 - hardyParamK n α β)) / 2 :=
  rfl

/-- The subcritical optimizer `(θ₀, λ₀)` lies on the constraint curve `H₂ = 0`. -/
theorem quadH2_theta0_lambda0 {n k : ℕ} {α β : ℝ}
    (hK : hardyParamK n α β ≤ (n - k : ℝ) ^ 2) :
    quadH2 n α β (theta0 k α) (lambda0 n k α β) = 0 := by
  have hsq : Real.sqrt ((n - k : ℝ) ^ 2 - hardyParamK n α β) ^ 2 =
      (n - k : ℝ) ^ 2 - hardyParamK n α β :=
    Real.sq_sqrt (sub_nonneg.mpr hK)
  rw [quadH2_def, theta0_def, lambda0_def]
  have hKdef := hardyParamK_def n α β
  nlinarith [hsq, hKdef]

/-- The supercritical optimizer `(θ₁, λ₁)` lies on the constraint curve `H₂ = 0`. -/
theorem quadH2_theta1_lambda1 {n : ℕ} {α β : ℝ} (hK : 0 ≤ hardyParamK n α β) :
    quadH2 n α β (theta1 n α β) (lambda1 n α β) = 0 := by
  have hsq : Real.sqrt (hardyParamK n α β) ^ 2 = hardyParamK n α β := Real.sq_sqrt hK
  rw [quadH2_def, theta1_def, lambda1_def]
  have hKdef := hardyParamK_def n α β
  nlinarith [hsq, hKdef]

/-- In the subcritical regime `K ≤ (n - k)²` with `k ≤ n`, `G₁(θ₀, λ₀) = sharpConstL2 n k α β`. -/
theorem quadG1_theta0_lambda0 {n k : ℕ} {α β : ℝ} (hk : k ≤ n)
    (hK : hardyParamK n α β ≤ (n - k : ℝ) ^ 2) :
    quadG1 n k α β (theta0 k α) (lambda0 n k α β) = sharpConstL2 n k α β := by
  rw [quadG1_def, quadH2_theta0_lambda0 hK, sub_zero, sharpConstL2_eq_of_le hk hK,
    quadH_def, theta0_def]
  ring

/-- In the supercritical regime `(n - k)² < K`, `G₁(θ₁, λ₁) = sharpConstL2 n k α β`. -/
theorem quadG1_theta1_lambda1 {n k : ℕ} {α β : ℝ}
    (hK : (n - k : ℝ) ^ 2 < hardyParamK n α β) :
    quadG1 n k α β (theta1 n α β) (lambda1 n α β) = sharpConstL2 n k α β := by
  have hK0 : 0 ≤ hardyParamK n α β := le_trans (sq_nonneg _) hK.le
  rw [quadG1_def, quadH2_theta1_lambda1 hK0, sub_zero, sharpConstL2_eq_of_gt hK,
    quadH_def, theta1_def]
  ring

/-- Existence of an explicit pair `(θ, λ)` satisfying `H₂(θ, λ) = 0` and
`G₁(θ, λ) = sharpConstL2 n k α β` for all `k ≤ n`. -/
theorem exists_theta_lambda_eq_sharpConstL2 {n k : ℕ} {α β : ℝ} (hk : k ≤ n) :
    ∃ θ lam : ℝ, quadH2 n α β θ lam = 0 ∧ quadG1 n k α β θ lam = sharpConstL2 n k α β := by
  by_cases hK : hardyParamK n α β ≤ (n - k : ℝ) ^ 2
  · exact ⟨theta0 k α, lambda0 n k α β, quadH2_theta0_lambda0 hK, quadG1_theta0_lambda0 hk hK⟩
  · push Not at hK
    have hK0 : 0 ≤ hardyParamK n α β := le_trans (sq_nonneg _) hK.le
    exact ⟨theta1 n α β, lambda1 n α β, quadH2_theta1_lambda1 hK0, quadG1_theta1_lambda1 hK⟩

/-- Global upper bound for the constrained optimization problem: whenever `k ≤ n` and
`0 ≤ H₂(θ, λ)`, the objective satisfies `G₁(θ, λ) ≤ sharpConstL2 n k α β`. -/
theorem quadG1_le_sharpConstL2_of_quadH2_nonneg {n k : ℕ} {α β : ℝ} (hk : k ≤ n)
    (θ lam : ℝ) (hH2 : 0 ≤ quadH2 n α β θ lam) :
    quadG1 n k α β θ lam ≤ sharpConstL2 n k α β := by
  by_cases hK : hardyParamK n α β ≤ (n - k : ℝ) ^ 2
  · rw [sharpConstL2_eq_of_le hk hK, quadG1_def, quadH_def]
    have hsq : 0 ≤ (θ + ((k : ℝ) + 2 * α) / 2) ^ 2 := sq_nonneg _
    nlinarith
  · push Not at hK
    rw [sharpConstL2_eq_of_gt hK]
    set d : ℝ := (n - k : ℝ)
    set K : ℝ := hardyParamK n α β
    set r : ℝ := Real.sqrt K
    set t : ℝ := 2 * θ + n + 2 * α
    set s : ℝ := 2 * lam + n + 2 * α + 2 * β + 2 * θ
    have hd : 0 ≤ d := sub_nonneg.mpr (Nat.cast_le.mpr hk)
    have hK0 : 0 ≤ K := le_trans (sq_nonneg d) hK.le
    have hr_sq : r ^ 2 = K := Real.sq_sqrt hK0
    have hr_ge : d ≤ r := by
      rw [← Real.sqrt_sq hd]
      exact Real.sqrt_le_sqrt hK.le
    have h4H2 : 4 * quadH2 n α β θ lam = s ^ 2 + K - t ^ 2 := by
      dsimp only [K, t, s]
      rw [quadH2_def, hardyParamK_def]
      ring
    have h4G1 : 4 * quadG1 n k α β θ lam =
        ((k : ℝ) + 2 * α) ^ 2 - d ^ 2 + 2 * d * t - K - s ^ 2 := by
      dsimp only [d, K, t, s]
      rw [quadG1_def, quadH_def, quadH2_def, hardyParamK_def]
      ring
    have hts : 0 ≤ s ^ 2 + K - t ^ 2 := by linarith
    have hdiff_sq :
        (2 * d * r + s ^ 2) ^ 2 - (2 * d * t) ^ 2 =
          4 * d ^ 2 * (s ^ 2 + K - t ^ 2) + 4 * d * (r - d) * s ^ 2 + s ^ 4 := by
      calc (2 * d * r + s ^ 2) ^ 2 - (2 * d * t) ^ 2
          = 4 * d ^ 2 * r ^ 2 + 4 * d * r * s ^ 2 + s ^ 4 - 4 * d ^ 2 * t ^ 2 := by ring
        _ = 4 * d ^ 2 * K + 4 * d * r * s ^ 2 + s ^ 4 - 4 * d ^ 2 * t ^ 2 := by rw [hr_sq]
        _ = 4 * d ^ 2 * (s ^ 2 + K - t ^ 2) + 4 * d * (r - d) * s ^ 2 + s ^ 4 := by ring
    have hnonneg : 0 ≤ (2 * d * r + s ^ 2) ^ 2 - (2 * d * t) ^ 2 := by
      rw [hdiff_sq]
      have h1 : 0 ≤ 4 * d ^ 2 * (s ^ 2 + K - t ^ 2) := by positivity
      have h2 : 0 ≤ 4 * d * (r - d) * s ^ 2 := by
        have hrd : 0 ≤ r - d := sub_nonneg.mpr hr_ge
        positivity
      have h3 : 0 ≤ s ^ 4 := by positivity
      linarith
    have hrhs_nonneg : 0 ≤ 2 * d * r + s ^ 2 := by
      have hr0 : 0 ≤ r := Real.sqrt_nonneg K
      positivity
    have hdt_le : 2 * d * t ≤ 2 * d * r + s ^ 2 := by
      by_contra hlt
      push Not at hlt
      have hpos : 0 < (2 * d * t - (2 * d * r + s ^ 2)) * (2 * d * t + (2 * d * r + s ^ 2)) :=
        mul_pos (by linarith) (by linarith)
      have hident : (2 * d * t - (2 * d * r + s ^ 2)) * (2 * d * t + (2 * d * r + s ^ 2)) =
          -((2 * d * r + s ^ 2) ^ 2 - (2 * d * t) ^ 2) := by ring
      linarith
    have hsq_exp : (r - d) ^ 2 = K - 2 * d * r + d ^ 2 := by
      calc (r - d) ^ 2 = r ^ 2 - 2 * d * r + d ^ 2 := by ring
        _ = K - 2 * d * r + d ^ 2 := by rw [hr_sq]
    linarith

end L2Parameters

/-! ### 2. Sharpness Parameter Identities for All Three $L^2$ Regimes -/

section L2SharpnessIdentities

/-- The subcritical optimal cylindrical exponent `theta0 k α` is strictly negative when
`0 < k + 2 * α`. -/
theorem theta0_neg {k : ℕ} {α : ℝ} (hα : 0 < (k : ℝ) + 2 * α) :
    theta0 k α < 0 := by
  rw [theta0_def]
  linarith

/-- The supercritical optimal cylindrical exponent `theta1 n α β` is strictly negative when
`0 < n + 2 * α` and `-n < 2 * (α + β)`. -/
theorem theta1_neg {n : ℕ} {α β : ℝ} (hnα : 0 < (n : ℝ) + 2 * α)
    (hαβ : -(n : ℝ) < 2 * (α + β)) :
    theta1 n α β < 0 := by
  rw [theta1_def]
  have hsum : 0 < (n : ℝ) + 2 * α + 2 * β := by linarith
  have hK_lt : hardyParamK n α β < ((n : ℝ) + 2 * α) ^ 2 := by
    rw [hardyParamK_eq_sq_sub_sq]
    nlinarith
  have hsqrt_lt : Real.sqrt (hardyParamK n α β) < (n : ℝ) + 2 * α := by
    by_cases hK : 0 ≤ hardyParamK n α β
    · rw [← Real.sqrt_sq hnα.le]
      exact Real.sqrt_lt_sqrt hK hK_lt
    · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hK)]
      exact hnα
  linarith

/-- Key quadratic relation `λ₁² = 2 * β * θ₁` whenever `0 ≤ K`. -/
theorem lambda1_sq_eq {n : ℕ} {α β : ℝ} (hK : 0 ≤ hardyParamK n α β) :
    lambda1 n α β ^ 2 = 2 * β * theta1 n α β := by
  have hsq : Real.sqrt (hardyParamK n α β) ^ 2 = hardyParamK n α β := Real.sq_sqrt hK
  rw [lambda1_def, theta1_def]
  have hKdef := hardyParamK_def n α β
  nlinarith [hsq, hKdef]

/-- Positivity of `2 * β + √K` under `0 < n + 2 * α`, `-n < 2 * (α + β)`, and `0 < K`,
ensuring local integrability of the supercritical radial test profile at the origin. -/
theorem two_beta_add_sqrt_K_pos {n : ℕ} {α β : ℝ} (hnα : 0 < (n : ℝ) + 2 * α)
    (hαβ : -(n : ℝ) < 2 * (α + β)) (hK : 0 < hardyParamK n α β) :
    0 < 2 * β + Real.sqrt (hardyParamK n α β) := by
  have hsum : 0 < (n : ℝ) + 2 * α + 2 * β := by linarith
  have hmid : 0 < (n : ℝ) + 2 * α + β := by linarith
  have hβ_neg : β < 0 := by
    rw [hardyParamK_def] at hK
    nlinarith
  have hsq_lt : (-2 * β) ^ 2 < hardyParamK n α β := by
    rw [hardyParamK_def]
    nlinarith
  have hlt : -2 * β < Real.sqrt (hardyParamK n α β) := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ -2 * β)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
  linarith

/-- Supercritical Rayleigh-quotient coefficient identity showing that the leading logarithmic
energy coefficient equals `sharpConstL2 n k α β`. -/
theorem sharpness_coeff_eq_sharpConstL2_of_gt {n k : ℕ} {α β : ℝ}
    (hK : (n - k : ℝ) ^ 2 < hardyParamK n α β) :
    theta1 n α β ^ 2 +
      (lambda1 n α β ^ 2 + 2 * theta1 n α β * lambda1 n α β) *
        ((Real.sqrt (hardyParamK n α β) - (n - k : ℝ)) / Real.sqrt (hardyParamK n α β)) =
      sharpConstL2 n k α β := by
  have hK_pos : 0 < hardyParamK n α β := lt_of_le_of_lt (sq_nonneg _) hK
  have hr_pos : 0 < Real.sqrt (hardyParamK n α β) := Real.sqrt_pos.mpr hK_pos
  have hr_ne : Real.sqrt (hardyParamK n α β) ≠ 0 := hr_pos.ne'
  rw [lambda1_sq_eq hK_pos.le, sharpConstL2_eq_of_gt hK]
  have hfact :
      2 * β * theta1 n α β + 2 * theta1 n α β * lambda1 n α β =
        -(theta1 n α β * Real.sqrt (hardyParamK n α β)) := by
    rw [lambda1_def]
    ring
  rw [hfact]
  have hcancel :
      -(theta1 n α β * Real.sqrt (hardyParamK n α β)) *
        ((Real.sqrt (hardyParamK n α β) - (n - k : ℝ)) / Real.sqrt (hardyParamK n α β)) =
        theta1 n α β * ((n - k : ℝ) - Real.sqrt (hardyParamK n α β)) := by
    field_simp [hr_ne]
    ring
  rw [hcancel, theta1_def]
  ring

/-- Lower bound `(n - k) / 2 < n + 2 * α + β` from the local-integrability conditions
`0 < k + 2 * α` and `-n < 2 * (α + β)`. -/
theorem estK_general {n k : ℕ} {α β : ℝ} (hα : 0 < (k : ℝ) + 2 * α)
    (hαβ : -(n : ℝ) < 2 * (α + β)) :
    (n - k : ℝ) / 2 < (n : ℝ) + 2 * α + β := by
  linarith

/-- In the subcritical and critical regimes `K ≤ (n - k)²` with `k < n`, the spherical weight
exponent satisfies `-(n - k) < 2 * β`. -/
theorem two_beta_gt_neg_codim_of_K_le {n k : ℕ} {α β : ℝ} (hk : k < n)
    (hα : 0 < (k : ℝ) + 2 * α) (hαβ : -(n : ℝ) < 2 * (α + β))
    (hK : hardyParamK n α β ≤ (n - k : ℝ) ^ 2) :
    -(n - k : ℝ) < 2 * β := by
  have hd : 0 < (n - k : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hk)
  have hest := estK_general (n := n) (k := k) hα hαβ
  by_contra hle
  push Not at hle
  have hK_gt : (n - k : ℝ) ^ 2 < hardyParamK n α β := by
    rw [hardyParamK_def]
    nlinarith
  linarith

/-- Quadratic cross-term expansion used in the critical-regime sharpness calculation. -/
theorem quad_cross_identity_eq (θ₀ lam₀ σ : ℝ) :
    (lam₀ - σ) ^ 2 + 2 * (θ₀ + σ) * (lam₀ - σ) =
      lam₀ ^ 2 + 2 * lam₀ * θ₀ - 2 * θ₀ * σ - σ ^ 2 := by
  ring

end L2SharpnessIdentities

/-! ### 3. General $L^p$ ($p \ge 1$) Parameter Constants and Optimization -/

section LpParameters

/-- Sharp $L^p$ anisotropic Hardy constant `((k + p * α) / p)^p` for `β ≥ 0` (and lower bound
with `α` replaced by `α + β` when `β < 0`). -/
def sharpConstLp (k : ℕ) (p α : ℝ) : ℝ :=
  ((k + p * α) / p) ^ p

/-- Definitional unfolding of `sharpConstLp`. -/
theorem sharpConstLp_def (k : ℕ) (p α : ℝ) :
    sharpConstLp k p α = ((k + p * α) / p) ^ p :=
  rfl

/-- Optimal cylindrical test exponent `γ₀ = -(k + p * α) / p` for `β ≥ 0`. -/
def gamma0Lp (k : ℕ) (p α : ℝ) : ℝ :=
  -((k + p * α) / p)

/-- Definitional unfolding of `gamma0Lp`. -/
theorem gamma0Lp_def (k : ℕ) (p α : ℝ) :
    gamma0Lp k p α = -((k + p * α) / p) :=
  rfl

/-- Cylindrical test exponent `γ̃₀ = -(k + p * (α + β)) / p` for `β < 0`. -/
def tildeGamma0Lp (k : ℕ) (p α β : ℝ) : ℝ :=
  -((k + p * (α + β)) / p)

/-- Definitional unfolding of `tildeGamma0Lp`. -/
theorem tildeGamma0Lp_def (k : ℕ) (p α β : ℝ) :
    tildeGamma0Lp k p α β = -((k + p * (α + β)) / p) :=
  rfl

/-- Primary $L^p$ weight coefficient `\bar{H}_1(γ) = -|γ|^{p - 2} γ ((p - 1) γ + k + p α)`
for `β ≥ 0`. -/
def Hbar1 (k : ℕ) (p α γ : ℝ) : ℝ :=
  -|γ| ^ (p - 2) * γ * ((p - 1) * γ + k + p * α)

/-- Definitional unfolding of `Hbar1`. -/
theorem Hbar1_def (k : ℕ) (p α γ : ℝ) :
    Hbar1 k p α γ = -|γ| ^ (p - 2) * γ * ((p - 1) * γ + k + p * α) :=
  rfl

/-- Secondary $L^p$ remainder coefficient `\bar{H}_2(γ) = -|γ|^{p - 2} γ β p` for `β ≥ 0`. -/
def Hbar2 (p β γ : ℝ) : ℝ :=
  -|γ| ^ (p - 2) * γ * β * p

/-- Definitional unfolding of `Hbar2`. -/
theorem Hbar2_def (p β γ : ℝ) :
    Hbar2 p β γ = -|γ| ^ (p - 2) * γ * β * p :=
  rfl

/-- Primary $L^p$ weight coefficient `\tilde{H}_1(γ) = -|γ|^{p - 2} γ (k + p (α + β) + (p - 1) γ)`
for `β < 0`. -/
def Htilde1 (k : ℕ) (p α β γ : ℝ) : ℝ :=
  -|γ| ^ (p - 2) * γ * (k + p * (α + β) + (p - 1) * γ)

/-- Definitional unfolding of `Htilde1`. -/
theorem Htilde1_def (k : ℕ) (p α β γ : ℝ) :
    Htilde1 k p α β γ = -|γ| ^ (p - 2) * γ * (k + p * (α + β) + (p - 1) * γ) :=
  rfl

/-- Secondary $L^p$ remainder coefficient `\tilde{H}_2(γ) = |γ|^{p - 2} γ β p` for `β < 0`. -/
def Htilde2 (p β γ : ℝ) : ℝ :=
  |γ| ^ (p - 2) * γ * β * p

/-- Definitional unfolding of `Htilde2`. -/
theorem Htilde2_def (p β γ : ℝ) :
    Htilde2 p β γ = |γ| ^ (p - 2) * γ * β * p :=
  rfl

/-- Evaluation of `Hbar1` at the optimal exponent `gamma0Lp k p α` equals `sharpConstLp k p α`. -/
theorem Hbar1_at_gamma0 {k : ℕ} {p α : ℝ} (hp : 0 < p) (hα : 0 < (k : ℝ) + p * α) :
    Hbar1 k p α (gamma0Lp k p α) = sharpConstLp k p α := by
  set c : ℝ := ((k : ℝ) + p * α) / p
  have hc : 0 < c := div_pos hα hp
  have hpc : (k : ℝ) + p * α = p * c := by
    dsimp only [c]
    field_simp [hp.ne']
  rw [Hbar1_def, gamma0Lp_def, sharpConstLp_def]
  change -|-c| ^ (p - 2) * -c * ((p - 1) * -c + (k : ℝ) + p * α) = c ^ p
  rw [abs_neg, abs_of_pos hc, add_assoc, hpc]
  have hlin : (p - 1) * -c + p * c = c := by ring
  rw [hlin]
  calc -(c ^ (p - 2)) * -c * c
      = c ^ (p - 2) * (c ^ (1 : ℝ) * c ^ (1 : ℝ)) := by
        rw [Real.rpow_one]
        ring
    _ = c ^ (p - 2) * c ^ (1 + 1 : ℝ) := by rw [← Real.rpow_add hc]
    _ = c ^ ((p - 2) + (1 + 1)) := by rw [← Real.rpow_add hc]
    _ = c ^ p := by congr 1; ring

/-- Global maximality of `gamma0Lp`: for all `1 ≤ p`, `0 < k + p * α`, and `γ : ℝ`,
`Hbar1 k p α γ ≤ sharpConstLp k p α`. -/
theorem Hbar1_le_sharpConstLp {k : ℕ} {p α : ℝ} (hp : 1 ≤ p) (hα : 0 < (k : ℝ) + p * α)
    (γ : ℝ) : Hbar1 k p α γ ≤ sharpConstLp k p α := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  set c : ℝ := ((k : ℝ) + p * α) / p
  have hc : 0 < c := div_pos hα hp_pos
  have hpc : (k : ℝ) + p * α = p * c := by
    dsimp only [c]
    field_simp [hp_pos.ne']
  rw [Hbar1_def, sharpConstLp_def]
  change -|γ| ^ (p - 2) * γ * ((p - 1) * γ + (k : ℝ) + p * α) ≤ c ^ p
  rw [add_assoc, hpc]
  rcases lt_trichotomy γ 0 with hγ_neg | rfl | hγ_pos
  · set t : ℝ := -γ
    have ht : 0 < t := neg_pos.mpr hγ_neg
    have hγ_eq : γ = -t := by dsimp only [t]; ring
    rw [hγ_eq, abs_neg, abs_of_pos ht]
    have hrewrite :
        -(t ^ (p - 2)) * -t * ((p - 1) * -t + p * c) =
          p * c * t ^ (p - 1) - (p - 1) * t ^ p := by
      have ht1 : t ^ (p - 2) * t = t ^ (p - 1) := by
        rw [← Real.rpow_add_one ht.ne']
        congr 1; ring
      have ht2 : t ^ (p - 1) * t = t ^ p := by
        rw [← Real.rpow_add_one ht.ne']
        congr 1; ring
      calc -(t ^ (p - 2)) * -t * ((p - 1) * -t + p * c)
          = (t ^ (p - 2) * t) * (p * c - (p - 1) * t) := by ring
        _ = t ^ (p - 1) * (p * c - (p - 1) * t) := by rw [ht1]
        _ = p * c * t ^ (p - 1) - (p - 1) * (t ^ (p - 1) * t) := by ring
        _ = p * c * t ^ (p - 1) - (p - 1) * t ^ p := by rw [ht2]
    rw [hrewrite]
    rcases eq_or_lt_of_le hp with rfl | hp1
    · norm_num
    · have hpq : p.HolderConjugate (Real.conjExponent p) :=
        Real.HolderConjugate.conjExponent hp1
      have hq_def : Real.conjExponent p = p / (p - 1) := rfl
      have hyoung := Real.young_inequality_of_nonneg hc.le (Real.rpow_nonneg ht.le (p - 1)) hpq
      have hpow : (t ^ (p - 1)) ^ (Real.conjExponent p) = t ^ p := by
        rw [← Real.rpow_mul ht.le, hq_def]
        congr 1
        have hp1_ne : p - 1 ≠ 0 := sub_ne_zero.mpr hp1.ne'
        field_simp [hp1_ne]
      rw [hpow, hq_def] at hyoung
      have hdiv : t ^ p / (p / (p - 1)) = (p - 1) * t ^ p / p := by
        have hp1_ne : p - 1 ≠ 0 := sub_ne_zero.mpr hp1.ne'
        field_simp [hp_pos.ne', hp1_ne]
      rw [hdiv] at hyoung
      have hmul := mul_le_mul_of_nonneg_left hyoung hp_pos.le
      have hcancel :
          p * (c ^ p / p + (p - 1) * t ^ p / p) = c ^ p + (p - 1) * t ^ p := by
        field_simp [hp_pos.ne']
      linarith
  · simp only [mul_zero, zero_mul]
    exact Real.rpow_nonneg hc.le p
  · rw [abs_of_pos hγ_pos]
    have h1 : 0 ≤ γ ^ (p - 2) := Real.rpow_nonneg hγ_pos.le _
    have h2 : 0 ≤ (p - 1) * γ + p * c := by nlinarith
    have h3 : 0 ≤ γ ^ (p - 2) * γ * ((p - 1) * γ + p * c) := by positivity
    have h4 : 0 ≤ c ^ p := Real.rpow_nonneg hc.le p
    linarith

/-- Nonnegativity of `Hbar2` at `gamma0Lp k p α` when `0 ≤ β`. -/
theorem Hbar2_at_gamma0_nonneg {k : ℕ} {p α β : ℝ} (hp : 0 < p) (hα : 0 < (k : ℝ) + p * α)
    (hβ : 0 ≤ β) : 0 ≤ Hbar2 p β (gamma0Lp k p α) := by
  set c : ℝ := ((k : ℝ) + p * α) / p
  have hc : 0 < c := div_pos hα hp
  rw [Hbar2_def, gamma0Lp_def]
  change 0 ≤ -|-c| ^ (p - 2) * -c * β * p
  rw [abs_neg, abs_of_pos hc]
  have h1 : 0 ≤ c ^ (p - 2) := Real.rpow_nonneg hc.le _
  have h2 : -(c ^ (p - 2)) * -c * β * p = c ^ (p - 2) * c * β * p := by ring
  rw [h2]
  positivity

/-- Evaluation of `Htilde1` at `tildeGamma0Lp k p α β` equals `sharpConstLp k p (α + β)`. -/
theorem Htilde1_at_tildeGamma0 {k : ℕ} {p α β : ℝ} (hp : 0 < p)
    (hαβ : 0 < (k : ℝ) + p * (α + β)) :
    Htilde1 k p α β (tildeGamma0Lp k p α β) = sharpConstLp k p (α + β) := by
  have heq : Htilde1 k p α β (tildeGamma0Lp k p α β) =
      Hbar1 k p (α + β) (gamma0Lp k p (α + β)) := by
    rw [Htilde1_def, Hbar1_def, tildeGamma0Lp_def, gamma0Lp_def]
    ring
  rw [heq]
  exact Hbar1_at_gamma0 hp hαβ

/-- Global maximality of `tildeGamma0Lp`: for all `1 ≤ p`, `0 < k + p * (α + β)`, and `γ : ℝ`,
`Htilde1 k p α β γ ≤ sharpConstLp k p (α + β)`. -/
theorem Htilde1_le_sharpConstLp {k : ℕ} {p α β : ℝ} (hp : 1 ≤ p)
    (hαβ : 0 < (k : ℝ) + p * (α + β)) (γ : ℝ) :
    Htilde1 k p α β γ ≤ sharpConstLp k p (α + β) := by
  have heq : Htilde1 k p α β γ = Hbar1 k p (α + β) γ := by
    rw [Htilde1_def, Hbar1_def]
    ring
  rw [heq]
  exact Hbar1_le_sharpConstLp hp hαβ γ

/-- Nonnegativity of `Htilde2` at `tildeGamma0Lp k p α β` when `β ≤ 0`. -/
theorem Htilde2_at_tildeGamma0_nonneg {k : ℕ} {p α β : ℝ} (hp : 0 < p)
    (hαβ : 0 < (k : ℝ) + p * (α + β)) (hβ : β ≤ 0) :
    0 ≤ Htilde2 p β (tildeGamma0Lp k p α β) := by
  set c : ℝ := ((k : ℝ) + p * (α + β)) / p
  have hc : 0 < c := div_pos hαβ hp
  rw [Htilde2_def, tildeGamma0Lp_def]
  change 0 ≤ |-c| ^ (p - 2) * -c * β * p
  rw [abs_neg, abs_of_pos hc]
  have h1 : 0 ≤ c ^ (p - 2) := Real.rpow_nonneg hc.le _
  have h2 : c ^ (p - 2) * -c * β * p = c ^ (p - 2) * c * (-β) * p := by ring
  rw [h2]
  have hnegβ : 0 ≤ -β := neg_nonneg.mpr hβ
  positivity

/-- Mean-value perturbation estimate for `(a + e)^(p / 2) - a^(p / 2)` valid for all `0 < p`,
`0 < a`, and `0 ≤ e ≤ M`. -/
theorem rpow_half_add_sub_le {p a e M : ℝ} (hp : 0 < p) (ha : 0 < a) (he : 0 ≤ e) (heM : e ≤ M) :
    0 ≤ (a + e) ^ (p / 2) - a ^ (p / 2) ∧
      (a + e) ^ (p / 2) - a ^ (p / 2) ≤
        (p / 2) * max (a ^ (p / 2 - 1)) ((a + M) ^ (p / 2 - 1)) * e := by
  constructor
  · exact sub_nonneg.mpr (Real.rpow_le_rpow ha.le (by linarith) (by positivity))
  · rcases eq_or_lt_of_le he with rfl | he_pos
    · simp
    · have hab : a < a + e := by linarith
      have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (p / 2)) (Icc a (a + e)) :=
        continuousOn_id.rpow_const fun t ht ↦ Or.inl (lt_of_lt_of_le ha ht.1).ne'
      have hderiv : ∀ t ∈ Ioo a (a + e),
          HasDerivAt (fun x : ℝ ↦ x ^ (p / 2)) ((p / 2) * t ^ (p / 2 - 1)) t :=
        fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (ha.trans ht.1).ne')
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ (p / 2))
        (fun t ↦ (p / 2) * t ^ (p / 2 - 1)) hab hcont hderiv
      have heq : (a + e) ^ (p / 2) - a ^ (p / 2) = (p / 2) * c ^ (p / 2 - 1) * e := by
        have hsub : a + e - a = e := by ring
        rw [hsub, eq_div_iff he_pos.ne'] at hslope
        linarith
      rw [heq]
      have hc_bound : c ^ (p / 2 - 1) ≤ max (a ^ (p / 2 - 1)) ((a + M) ^ (p / 2 - 1)) := by
        by_cases hexp : 0 ≤ p / 2 - 1
        · exact (Real.rpow_le_rpow (ha.trans hc.1).le (by linarith [hc.2]) hexp).trans
            (le_max_right _ _)
        · exact (Real.rpow_le_rpow_of_nonpos ha hc.1.le (le_of_not_ge hexp)).trans
            (le_max_left _ _)
      have hp2 : 0 ≤ p / 2 := by positivity
      calc (p / 2) * c ^ (p / 2 - 1) * e
          ≤ (p / 2) * max (a ^ (p / 2 - 1)) ((a + M) ^ (p / 2 - 1)) * e :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_bound hp2) he

end LpParameters

/-! ### 4. Anisotropic $L^p$-Caffarelli–Kohn–Nirenberg Exponent Reduction -/

section CKNReduction

/-- Algebraic exponent reduction reducing the general anisotropic Caffarelli–Kohn–Nirenberg
scaling and inequality hypotheses to the equality case `α' * p = β * (p - 1) + μ` and
`γ₁' * p = γ₃ * (p - 1) + γ₂ - 1` via a nonnegative shift `δ = γ₁' - γ₁ = α - α'`. -/
theorem ckn_exponent_reduction {p α β μ γ₁ γ₂ γ₃ : ℝ} (hp : 1 < p)
    (hscale : α + γ₁ = (μ + γ₂ - 1) / p + (p - 1) * (β + γ₃) / p)
    (hineq : γ₁ ≤ (γ₂ - 1) / p + (p - 1) * γ₃ / p) :
    ∃ δ α' γ₁' : ℝ,
      0 ≤ δ ∧
      α' = α - δ ∧
      γ₁' = γ₁ + δ ∧
      α' * p = β * (p - 1) + μ ∧
      γ₁' * p = γ₃ * (p - 1) + γ₂ - 1 ∧
      α' + γ₁' = α + γ₁ ∧
      ∀ k : ℕ, 0 < (k : ℝ) + p * μ → 0 < (k : ℝ) + p * β → 0 < (k : ℝ) + p * α' := by
  have hp_pos : 0 < p := lt_trans zero_lt_one hp
  have hp_ne : p ≠ 0 := hp_pos.ne'
  set δ : ℝ := (γ₂ - 1) / p + (p - 1) * γ₃ / p - γ₁
  set α' : ℝ := α - δ
  set γ₁' : ℝ := γ₁ + δ
  have hsum_p : (α + γ₁) * p = μ + γ₂ - 1 + (p - 1) * (β + γ₃) := by
    rw [hscale]
    field_simp [hp_ne]
  have hγ₁'_p : γ₁' * p = γ₃ * (p - 1) + γ₂ - 1 := by
    dsimp only [γ₁', δ]
    field_simp [hp_ne]
    ring
  have hsum_eq : α' + γ₁' = α + γ₁ := by
    dsimp only [α', γ₁']
    ring
  have hα'p : α' * p = β * (p - 1) + μ := by nlinarith
  refine ⟨δ, α', γ₁', sub_nonneg.mpr hineq, rfl, rfl, hα'p, hγ₁'_p, hsum_eq, ?_⟩
  intro k hμ hβ
  have hcomb : p * ((k : ℝ) + p * α') = ((k : ℝ) + p * μ) + (p - 1) * ((k : ℝ) + p * β) := by
    nlinarith
  have hrhs : 0 < ((k : ℝ) + p * μ) + (p - 1) * ((k : ℝ) + p * β) := by
    have hp1 : 0 < p - 1 := sub_pos.mpr hp
    nlinarith
  nlinarith

end CKNReduction

/-! ### 5. Special-Case Evaluations and Printed General-$k$ Formula Comparisons -/

section SpecialEvaluations

/-- Closed-form sharp constant at `α = β = -1 / 2` for `3 ≤ n`. -/
theorem sharpConstL2Prime_neg_half {n : ℕ} (hn : 3 ≤ n) :
    sharpConstL2Prime n (-1 / 2) (-1 / 2) =
      ((n : ℝ) ^ 2 - 6 * n + 6) / 4 + Real.sqrt (2 * n - 3) / 2 := by
  have hnR : (3 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hK : hardyParamK n (-1 / 2) (-1 / 2) = 2 * (n : ℝ) - 3 := by
    rw [hardyParamK_def]
    ring
  have hK_ge : (1 : ℝ) ≤ 2 * (n : ℝ) - 3 := by linarith
  have hsq : Real.sqrt (2 * (n : ℝ) - 3) ^ 2 = 2 * (n : ℝ) - 3 :=
    Real.sq_sqrt (by linarith)
  rw [sharpConstL2Prime_def, hK, max_eq_left hK_ge]
  nlinarith [hsq]

/-- Exact sharp constant `(2 * √3 - 3) / 4` at `n = 3`, `α = β = -1 / 2`. -/
theorem sharpConstL2Prime_three_neg_half :
    sharpConstL2Prime 3 (-1 / 2) (-1 / 2) = (2 * Real.sqrt 3 - 3) / 4 := by
  rw [sharpConstL2Prime_neg_half (le_refl 3)]
  norm_num
  ring

/-- The expression printed in the general-codimension remark of the source paper, where the
square sits inside the bracket rather than outside `(√(max K (n - k)²) - (n - k))²`. -/
def mn2PrintedConst (n k : ℕ) (α β : ℝ) : ℝ :=
  ((k + 2 * α) ^ 2 -
    (Real.sqrt (max (hardyParamK n α β) (n - k : ℝ)) - (n - k : ℝ) ^ 2)) / 4

/-- Definitional unfolding of `mn2PrintedConst`. -/
theorem mn2PrintedConst_def (n k : ℕ) (α β : ℝ) :
    mn2PrintedConst n k α β =
      ((k + 2 * α) ^ 2 -
        (Real.sqrt (max (hardyParamK n α β) (n - k : ℝ)) - (n - k : ℝ) ^ 2)) / 4 :=
  rfl

/-- Exact sharp constant `1 / 4` at `n = 3`, `k = 1`, `α = 0`, `β = 0`. -/
theorem sharpConstL2_three_one_zero_zero :
    sharpConstL2 3 1 0 0 = 1 / 4 := by
  have hK : hardyParamK 3 0 0 ≤ ((3 : ℕ) - (1 : ℕ) : ℝ) ^ 2 := by
    rw [hardyParamK_def]
    norm_num
  rw [sharpConstL2_eq_of_le (by omega : 1 ≤ 3) hK]
  norm_num

/-- At `(n, k, α, β) = (3, 1, 0, 0)`, the printed expression `mn2PrintedConst` strictly exceeds
the sharp constant `sharpConstL2 3 1 0 0 = 1 / 4`. -/
theorem mn2PrintedConst_three_one_zero_zero_gt :
    sharpConstL2 3 1 0 0 < mn2PrintedConst 3 1 0 0 := by
  rw [sharpConstL2_three_one_zero_zero, mn2PrintedConst_def]
  have hK : hardyParamK 3 0 0 = 0 := by
    rw [hardyParamK_def]
    norm_num
  rw [hK]
  have hmax : max (0 : ℝ) ((3 : ℕ) - (1 : ℕ) : ℝ) = 2 := by norm_num
  rw [hmax]
  have hsqrt2 : Real.sqrt 2 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  norm_num
  linarith

/-- At `(n, k, α, β) = (3, 2, -1/2, -1/2)`, the printed expression `mn2PrintedConst` is strictly
smaller than the sharp constant `sharpConstL2 3 2 (-1/2) (-1/2) = (2 * √3 - 3) / 4`. -/
theorem mn2PrintedConst_three_two_neg_half_lt :
    mn2PrintedConst 3 2 (-1 / 2) (-1 / 2) < sharpConstL2 3 2 (-1 / 2) (-1 / 2) := by
  have hsharp : sharpConstL2 3 2 (-1 / 2) (-1 / 2) = (2 * Real.sqrt 3 - 3) / 4 := by
    simpa only [Nat.reduceSub] using
      (sharpConstL2_sub_one_eq (n := 3) (by omega) (-1 / 2) (-1 / 2)).trans
        sharpConstL2Prime_three_neg_half
  rw [hsharp, mn2PrintedConst_def]
  have hK : hardyParamK 3 (-1 / 2) (-1 / 2) = 3 := by
    rw [hardyParamK_def]
    norm_num
  rw [hK]
  have hmax : max (3 : ℝ) ((3 : ℕ) - (2 : ℕ) : ℝ) = 3 := by norm_num
  rw [hmax]
  have hsqrt3 : (5 : ℝ) < 3 * Real.sqrt 3 := by
    have hsq : (25 : ℝ) < (3 * Real.sqrt 3) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [Real.sqrt_nonneg 3]
  norm_num
  linarith

end SpecialEvaluations

/-! ### 6. Logarithmic Cutoff Asymptotics and Rational-Power Application -/

section LogCutoffAsymptotics

/-- Principal-part integral estimate for `t⁻¹ * ζ (ε * t)` on `(1, ∞)`. -/
private lemma inv_mul_cutoff_Ioi_one_bound {ζ : ℝ → ℝ} {M R ε : ℝ}
    (hζ_cont : Continuous ζ) (hζ_one : ∀ t ∈ Icc (0 : ℝ) 1, ζ t = 1)
    (hζ_bound : ∀ t : ℝ, |ζ t| ≤ M) (hζ_zero : ∀ t : ℝ, R < t → ζ t = 0)
    (hR1 : 1 ≤ R) (hε : ε ∈ Ioo (0 : ℝ) 1) :
    IntegrableOn (fun t : ℝ ↦ t⁻¹ * ζ (ε * t)) (Ioi 1) ∧
      |(∫ t in Ioi (1 : ℝ), t⁻¹ * ζ (ε * t)) + Real.log ε| ≤ M * Real.log R := by
  have hε_pos : 0 < ε := hε.1
  have h1_le_invε : (1 : ℝ) ≤ 1 / ε := (one_le_div hε_pos).mpr hε.2.le
  have hinvε_pos : 0 < 1 / ε := div_pos zero_lt_one hε_pos
  have hinvε_le_Rε : 1 / ε ≤ R / ε := div_le_div_of_nonneg_right hR1 hε_pos.le
  have hζ_scaled_cont : Continuous (fun t : ℝ ↦ ζ (ε * t)) :=
    hζ_cont.comp (continuous_const.mul continuous_id)
  have hint_inv_1 : IntegrableOn (fun t : ℝ ↦ t⁻¹ * ζ (ε * t)) (Ioc 1 (1 / ε)) := by
    refine (ContinuousOn.integrableOn_compact isCompact_Icc ?_).mono_set Ioc_subset_Icc_self
    exact (continuousOn_inv₀.mono fun t (ht : t ∈ Icc (1 : ℝ) (1 / ε)) ↦
      (lt_of_lt_of_le zero_lt_one ht.1).ne').mul hζ_scaled_cont.continuousOn
  have hint_inv_2 : IntegrableOn (fun t : ℝ ↦ t⁻¹ * ζ (ε * t)) (Ioc (1 / ε) (R / ε)) := by
    refine (ContinuousOn.integrableOn_compact isCompact_Icc ?_).mono_set Ioc_subset_Icc_self
    exact (continuousOn_inv₀.mono fun t (ht : t ∈ Icc (1 / ε) (R / ε)) ↦
      (lt_of_lt_of_le hinvε_pos ht.1).ne').mul hζ_scaled_cont.continuousOn
  have hvanish_3 : EqOn (fun t : ℝ ↦ t⁻¹ * ζ (ε * t)) (fun _ ↦ 0) (Ioi (R / ε)) := fun t ht ↦ by
    have hRt : R < ε * t := by
      have := (div_lt_iff₀ hε_pos).mp ht
      linarith
    simp [hζ_zero (ε * t) hRt]
  have hint_inv_3 : IntegrableOn (fun t : ℝ ↦ t⁻¹ * ζ (ε * t)) (Ioi (R / ε)) :=
    (integrableOn_zero (s := Ioi (R / ε))).congr_fun hvanish_3.symm measurableSet_Ioi
  have hint_inv_tail : IntegrableOn (fun t : ℝ ↦ t⁻¹ * ζ (ε * t)) (Ioi (1 / ε)) := by
    rw [show Ioi (1 / ε) = Ioc (1 / ε) (R / ε) ∪ Ioi (R / ε) from
      (Ioc_union_Ioi_eq_Ioi hinvε_le_Rε).symm]
    exact integrableOn_union.mpr ⟨hint_inv_2, hint_inv_3⟩
  have hint_inv_Ioi1 : IntegrableOn (fun t : ℝ ↦ t⁻¹ * ζ (ε * t)) (Ioi 1) := by
    rw [show Ioi (1 : ℝ) = Ioc 1 (1 / ε) ∪ Ioi (1 / ε) from
      (Ioc_union_Ioi_eq_Ioi h1_le_invε).symm]
    exact integrableOn_union.mpr ⟨hint_inv_1, hint_inv_tail⟩
  have hInt_inv_1 : ∫ t in Ioc 1 (1 / ε), t⁻¹ * ζ (ε * t) = -Real.log ε := by
    have heq : EqOn (fun t : ℝ ↦ t⁻¹ * ζ (ε * t)) (fun t : ℝ ↦ t⁻¹) (Ioc 1 (1 / ε)) :=
      fun t ht ↦ by
        have ht_pos : 0 < t := lt_trans zero_lt_one ht.1
        have hεt_le : ε * t ≤ 1 := by
          have := (le_div_iff₀' hε_pos).mp ht.2
          linarith
        simp [hζ_one (ε * t) ⟨mul_nonneg hε_pos.le ht_pos.le, hεt_le⟩]
    rw [setIntegral_congr_fun measurableSet_Ioc heq,
      MeasureTheory.setIntegral_Ioc_inv zero_lt_one h1_le_invε, div_one, one_div, Real.log_inv]
  have hInt_inv_3 : ∫ t in Ioi (R / ε), t⁻¹ * ζ (ε * t) = 0 :=
    (setIntegral_congr_fun measurableSet_Ioi hvanish_3).trans (integral_zero _ _)
  have hInt_inv_Ioi1 :
      ∫ t in Ioi (1 : ℝ), t⁻¹ * ζ (ε * t) =
        -Real.log ε + ∫ t in Ioc (1 / ε) (R / ε), t⁻¹ * ζ (ε * t) := by
    rw [show Ioi (1 : ℝ) = Ioc 1 (1 / ε) ∪ Ioi (1 / ε) from
      (Ioc_union_Ioi_eq_Ioi h1_le_invε).symm,
      setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hint_inv_1 hint_inv_tail,
      hInt_inv_1,
      show Ioi (1 / ε) = Ioc (1 / ε) (R / ε) ∪ Ioi (R / ε) from
        (Ioc_union_Ioi_eq_Ioi hinvε_le_Rε).symm,
      setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hint_inv_2 hint_inv_3,
      hInt_inv_3, add_zero]
  refine ⟨hint_inv_Ioi1, ?_⟩
  rw [hInt_inv_Ioi1, neg_add_eq_sub, sub_add_cancel]
  have hinv_int : IntegrableOn (fun t : ℝ ↦ M * t⁻¹) (Ioc (1 / ε) (R / ε)) := by
    refine (ContinuousOn.integrableOn_compact isCompact_Icc ?_).mono_set Ioc_subset_Icc_self
    exact continuousOn_const.mul (continuousOn_inv₀.mono fun t (ht : t ∈ Icc (1 / ε) (R / ε)) ↦
      (lt_of_lt_of_le hinvε_pos ht.1).ne')
  calc |∫ t in Ioc (1 / ε) (R / ε), t⁻¹ * ζ (ε * t)|
      = ‖∫ t in Ioc (1 / ε) (R / ε), t⁻¹ * ζ (ε * t)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ t in Ioc (1 / ε) (R / ε), ‖t⁻¹ * ζ (ε * t)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioc (1 / ε) (R / ε), M * t⁻¹ := by
        refine setIntegral_mono_on hint_inv_2.norm hinv_int measurableSet_Ioc fun t ht ↦ ?_
        have ht_pos : 0 < t := lt_trans hinvε_pos ht.1
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht_pos),
          mul_comm M]
        exact mul_le_mul_of_nonneg_left (hζ_bound (ε * t)) (inv_pos.mpr ht_pos).le
    _ = M * ∫ t in Ioc (1 / ε) (R / ε), t⁻¹ := integral_const_mul M _
    _ = M * Real.log R := by
        rw [MeasureTheory.setIntegral_Ioc_inv hinvε_pos hinvε_le_Rε,
          div_div_div_cancel_right₀ hε_pos.ne', div_one]

/-- One-dimensional logarithmic cutoff asymptotic estimate: if `ξ` is locally integrable on
`[0, ∞)` with `ξ s - s⁻¹ ∈ L¹([1, ∞))`, and `ζ : ℝ → ℝ` is continuous, compactly supported, and
identically `1` on `[0, 1]`, then `∫ t in Ioi 0, ξ t * ζ (ε * t) = -Real.log ε + O(1)` uniformly
for `ε ∈ (0, 1)`. -/
theorem lemma_log_cutoff_asymp {ξ ζ : ℝ → ℝ}
    (hξ_loc : LocallyIntegrableOn ξ (Ici 0))
    (hξ_tail : IntegrableOn (fun s : ℝ ↦ ξ s - s⁻¹) (Ici 1))
    (hζ_cont : Continuous ζ) (hζ_supp : HasCompactSupport ζ)
    (hζ_one : ∀ t ∈ Icc (0 : ℝ) 1, ζ t = 1) :
    ∃ C > 0, ∀ ε ∈ Ioo (0 : ℝ) 1,
      |(∫ t in Ioi (0 : ℝ), ξ t * ζ (ε * t)) + Real.log ε| ≤ C := by
  obtain ⟨M₀, hM₀⟩ := hζ_supp.exists_bound_of_continuous hζ_cont
  set M : ℝ := max 0 M₀
  have hM0 : 0 ≤ M := le_max_left 0 M₀
  have hζ_bound : ∀ t : ℝ, |ζ t| ≤ M := fun t ↦
    (Real.norm_eq_abs _).symm.trans_le ((hM₀ t).trans (le_max_right 0 M₀))
  obtain ⟨R₀, hR₀⟩ := hζ_supp.isBounded.subset_closedBall (0 : ℝ)
  set R : ℝ := max 1 (R₀ + 1)
  have hR1 : 1 ≤ R := le_max_left 1 (R₀ + 1)
  have hζ_zero : ∀ t : ℝ, R < t → ζ t = 0 := fun t ht ↦ by
    by_contra hne
    have hmem : t ∈ Metric.closedBall (0 : ℝ) R₀ := hR₀ (subset_tsupport ζ hne)
    rw [Metric.mem_closedBall, Real.dist_0_eq_abs] at hmem
    have hR0_lt : R₀ < t := lt_of_le_of_lt (by linarith [le_max_right 1 (R₀ + 1)]) ht
    linarith [le_abs_self t]
  have hξ_Ioc01 : IntegrableOn ξ (Ioc 0 1) :=
    (hξ_loc.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc).mono_set
      Ioc_subset_Icc_self
  have htail_Ioi1 : IntegrableOn (fun s : ℝ ↦ ξ s - s⁻¹) (Ioi 1) :=
    hξ_tail.mono_set Ioi_subset_Ici_self
  set I₀ : ℝ := ∫ t in Ioc (0 : ℝ) 1, ξ t
  set I_tail : ℝ := ∫ t in Ioi (1 : ℝ), ‖ξ t - t⁻¹‖
  have hI_tail_nn : 0 ≤ I_tail := integral_nonneg fun _ ↦ norm_nonneg _
  have hlogR_nn : 0 ≤ Real.log R := Real.log_nonneg hR1
  refine ⟨|I₀| + M * I_tail + M * Real.log R + 1, by positivity, fun ε hε ↦ ?_⟩
  have hζ_scaled_cont : Continuous (fun t : ℝ ↦ ζ (ε * t)) :=
    hζ_cont.comp (continuous_const.mul continuous_id)
  have hEq01 : EqOn (fun t : ℝ ↦ ξ t * ζ (ε * t)) ξ (Ioc 0 1) := fun t ht ↦ by
    have hmem : ε * t ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg hε.1.le ht.1.le, by nlinarith [hε.1, hε.2, ht.1, ht.2]⟩
    simp [hζ_one (ε * t) hmem]
  have hint_01 : IntegrableOn (fun t : ℝ ↦ ξ t * ζ (ε * t)) (Ioc 0 1) :=
    hξ_Ioc01.congr_fun hEq01.symm measurableSet_Ioc
  have hInt01 : ∫ t in Ioc (0 : ℝ) 1, ξ t * ζ (ε * t) = I₀ :=
    setIntegral_congr_fun measurableSet_Ioc hEq01
  have hint_diff : IntegrableOn (fun t : ℝ ↦ (ξ t - t⁻¹) * ζ (ε * t)) (Ioi 1) := by
    refine (htail_Ioi1.norm.const_mul M).mono'
      (htail_Ioi1.aestronglyMeasurable.mul hζ_scaled_cont.aestronglyMeasurable) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun t _ ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs (ζ (ε * t)), mul_comm M]
    exact mul_le_mul_of_nonneg_left (hζ_bound (ε * t)) (norm_nonneg _)
  have hbound_diff :
      |∫ t in Ioi (1 : ℝ), (ξ t - t⁻¹) * ζ (ε * t)| ≤ M * I_tail := by
    calc |∫ t in Ioi (1 : ℝ), (ξ t - t⁻¹) * ζ (ε * t)|
        = ‖∫ t in Ioi (1 : ℝ), (ξ t - t⁻¹) * ζ (ε * t)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ t in Ioi (1 : ℝ), ‖(ξ t - t⁻¹) * ζ (ε * t)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ioi (1 : ℝ), M * ‖ξ t - t⁻¹‖ := by
          refine setIntegral_mono_on hint_diff.norm (htail_Ioi1.norm.const_mul M)
            measurableSet_Ioi fun t _ ↦ ?_
          rw [norm_mul, Real.norm_eq_abs (ζ (ε * t)), mul_comm M]
          exact mul_le_mul_of_nonneg_left (hζ_bound (ε * t)) (norm_nonneg _)
      _ = M * I_tail := integral_const_mul M _
  obtain ⟨hint_inv_Ioi1, hbound_inv⟩ :=
    inv_mul_cutoff_Ioi_one_bound hζ_cont hζ_one hζ_bound hζ_zero hR1 hε
  have hint_Ioi1 : IntegrableOn (fun t : ℝ ↦ ξ t * ζ (ε * t)) (Ioi 1) := by
    refine (hint_diff.add hint_inv_Ioi1).congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    rw [Pi.add_apply]
    ring
  have hInt_Ioi1 :
      ∫ t in Ioi (1 : ℝ), ξ t * ζ (ε * t) =
        (∫ t in Ioi (1 : ℝ), (ξ t - t⁻¹) * ζ (ε * t)) +
          ∫ t in Ioi (1 : ℝ), t⁻¹ * ζ (ε * t) := by
    rw [← integral_add hint_diff hint_inv_Ioi1]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    ring
  have hInt_total :
      (∫ t in Ioi (0 : ℝ), ξ t * ζ (ε * t)) + Real.log ε =
        (I₀ + ∫ t in Ioi (1 : ℝ), (ξ t - t⁻¹) * ζ (ε * t)) +
          ((∫ t in Ioi (1 : ℝ), t⁻¹ * ζ (ε * t)) + Real.log ε) := by
    rw [show Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 from (Ioc_union_Ioi_eq_Ioi zero_le_one).symm,
      setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hint_01 hint_Ioi1,
      hInt01, hInt_Ioi1]
    ring
  rw [hInt_total]
  have htri1 := abs_add_le (I₀ + ∫ t in Ioi (1 : ℝ), (ξ t - t⁻¹) * ζ (ε * t))
    ((∫ t in Ioi (1 : ℝ), t⁻¹ * ζ (ε * t)) + Real.log ε)
  have htri2 := abs_add_le I₀ (∫ t in Ioi (1 : ℝ), (ξ t - t⁻¹) * ζ (ε * t))
  linarith

/-- Mean-value linear bound `|(1 + u)^a - 1| ≤ |a| * max 1 (2^(a - 1)) * u` for `u ∈ [0, 1]`. -/
private lemma abs_one_add_rpow_sub_one_le (a : ℝ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    |(1 + u) ^ a - 1| ≤ |a| * max 1 ((2 : ℝ) ^ (a - 1)) * u := by
  rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
  · simp
  · have hcont : ContinuousOn (fun t : ℝ ↦ (1 + t) ^ a) (Icc 0 u) :=
      (continuousOn_const.add continuousOn_id).rpow_const fun t ht ↦
        Or.inl (by linarith [ht.1] : (1 + t : ℝ) ≠ 0)
    have hderiv : ∀ t ∈ Ioo 0 u,
        HasDerivAt (fun x : ℝ ↦ (1 + x) ^ a) (a * (1 + t) ^ (a - 1)) t := fun t ht ↦ by
      have hd1 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 t := (hasDerivAt_id t).const_add 1
      have hd2 : HasDerivAt (fun y : ℝ ↦ y ^ a) (a * (1 + t) ^ (a - 1)) (1 + t) :=
        Real.hasDerivAt_rpow_const (Or.inl (by linarith [ht.1]))
      simpa [Function.comp_def] using hd2.comp t hd1
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ (1 + x) ^ a)
      (fun t ↦ a * (1 + t) ^ (a - 1)) hu_pos hcont hderiv
    have heq : (1 + u) ^ a - 1 = a * (1 + c) ^ (a - 1) * u := by
      simp only [add_zero, Real.one_rpow, sub_zero] at hslope
      rw [eq_div_iff hu_pos.ne'] at hslope
      linarith
    rw [heq, abs_mul, abs_mul, abs_of_pos hu_pos,
      abs_of_pos (Real.rpow_pos_of_pos (by linarith [hc.1]) _)]
    have hc_bound : (1 + c) ^ (a - 1) ≤ max 1 ((2 : ℝ) ^ (a - 1)) := by
      by_cases hexp : 0 ≤ a - 1
      · exact (Real.rpow_le_rpow (by linarith [hc.1]) (by linarith [hc.2, hu.2]) hexp).trans
          (le_max_right _ _)
      · have hle := Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith [hc.1] : (1 : ℝ) ≤ 1 + c)
          (le_of_not_ge hexp)
        rw [Real.one_rpow] at hle
        exact hle.trans (le_max_left _ _)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_bound (abs_nonneg a)) hu_pos.le

/-- Reusable rational-power application of `lemma_log_cutoff_asymp`: for `-1 < b` and
`2 * a + b = -1`, `∫ t in Ioi 0, (t² + 1)^a * t^b * ζ (ε * t) = -Real.log ε + O(1)` uniformly
for `ε ∈ (0, 1)`. -/
theorem lemma_log_cutoff_asymp_rpow_denom {a b : ℝ} {ζ : ℝ → ℝ}
    (hb : -1 < b) (hab : 2 * a + b = -1)
    (hζ_cont : Continuous ζ) (hζ_supp : HasCompactSupport ζ)
    (hζ_one : ∀ t ∈ Icc (0 : ℝ) 1, ζ t = 1) :
    ∃ C > 0, ∀ ε ∈ Ioo (0 : ℝ) 1,
      |(∫ t in Ioi (0 : ℝ), (t ^ 2 + 1) ^ a * t ^ b * ζ (ε * t)) + Real.log ε| ≤ C := by
  let ξ : ℝ → ℝ := fun t ↦ (t ^ 2 + 1) ^ a * t ^ b
  have hξ_loc : LocallyIntegrableOn ξ (Ici 0) := by
    intro x hx
    have hM_pos : 0 < x + 1 := by linarith [show (0 : ℝ) ≤ x from hx]
    have hmem : Icc (0 : ℝ) (x + 1) ∈ nhdsWithin x (Ici 0) := by
      rw [mem_nhdsWithin]
      refine ⟨Iio (x + 1), isOpen_Iio, mem_Iio.mpr (by linarith), ?_⟩
      intro y hy
      exact ⟨hy.2, hy.1.le⟩
    have hint_tb : IntegrableOn (fun t : ℝ ↦ t ^ b) (Icc 0 (x + 1)) := by
      have hiv : IntervalIntegrable (fun t : ℝ ↦ t ^ b) volume 0 (x + 1) :=
        intervalIntegral.intervalIntegrable_rpow' hb
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hM_pos.le).mp hiv).congr_set_ae
        Ioc_ae_eq_Icc.symm
    have hcont_fac : ContinuousOn (fun t : ℝ ↦ (t ^ 2 + 1) ^ a) (Icc 0 (x + 1)) :=
      ((continuousOn_id.pow 2).add continuousOn_const).rpow_const fun t _ ↦
        Or.inl (by positivity : t ^ 2 + 1 ≠ 0)
    have hint_ξ : IntegrableOn ξ (Icc 0 (x + 1)) :=
      hint_tb.continuousOn_mul hcont_fac isCompact_Icc
    exact ⟨Icc 0 (x + 1), hmem, hint_ξ⟩
  have hξ_tail : IntegrableOn (fun s : ℝ ↦ ξ s - s⁻¹) (Ici 1) := by
    set K : ℝ := |a| * max 1 ((2 : ℝ) ^ (a - 1))
    have hmaj : IntegrableOn (fun s : ℝ ↦ K * s ^ (-3 : ℝ)) (Ici 1) :=
      ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) zero_lt_one).congr_set_ae
        Ioi_ae_eq_Ici.symm).const_mul K
    have hcont_tail : ContinuousOn (fun s : ℝ ↦ ξ s - s⁻¹) (Ici 1) := by
      have h1 : ContinuousOn (fun s : ℝ ↦ (s ^ 2 + 1) ^ a) (Ici 1) :=
        ((continuousOn_id.pow 2).add continuousOn_const).rpow_const fun s _ ↦
          Or.inl (by positivity : s ^ 2 + 1 ≠ 0)
      have h2 : ContinuousOn (fun s : ℝ ↦ s ^ b) (Ici 1) :=
        continuousOn_id.rpow_const fun s hs ↦ Or.inl (lt_of_lt_of_le zero_lt_one hs).ne'
      have h3 : ContinuousOn (fun s : ℝ ↦ s⁻¹) (Ici 1) :=
        continuousOn_inv₀.mono fun s hs ↦ (lt_of_lt_of_le zero_lt_one hs).ne'
      exact (h1.mul h2).sub h3
    refine hmaj.mono' (hcont_tail.aestronglyMeasurable measurableSet_Ici) ?_
    refine (ae_restrict_iff' measurableSet_Ici).mpr (Filter.Eventually.of_forall fun s hs ↦ ?_)
    have hs1 : (1 : ℝ) ≤ s := hs
    have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs1
    have hrewrite : ξ s - s⁻¹ = s⁻¹ * ((1 + (s ^ 2)⁻¹) ^ a - 1) := by
      dsimp only [ξ]
      have hs2_pos : 0 < s ^ 2 := by positivity
      have hfac : s ^ 2 + 1 = s ^ 2 * (1 + (s ^ 2)⁻¹) := by
        field_simp [hs2_pos.ne']
      rw [hfac, Real.mul_rpow hs2_pos.le (by positivity : 0 ≤ 1 + (s ^ 2)⁻¹)]
      have hs2a : (s ^ 2) ^ a = s ^ (2 * a) := by
        rw [show s ^ 2 = s ^ (2 : ℝ) from (Real.rpow_two s).symm, ← Real.rpow_mul hs_pos.le]
      rw [hs2a]
      have hcomb : s ^ (2 * a) * (1 + (s ^ 2)⁻¹) ^ a * s ^ b =
          (s ^ (2 * a) * s ^ b) * (1 + (s ^ 2)⁻¹) ^ a := by ring
      rw [hcomb, ← Real.rpow_add hs_pos, hab, Real.rpow_neg_one]
      ring
    rw [Real.norm_eq_abs, hrewrite, abs_mul, abs_of_pos (inv_pos.mpr hs_pos)]
    have hu_mem : (s ^ 2)⁻¹ ∈ Icc (0 : ℝ) 1 := by
      refine ⟨by positivity, ?_⟩
      exact inv_le_one_of_one_le₀ (by nlinarith)
    have hbd := abs_one_add_rpow_sub_one_le a hu_mem
    have hpow3 : s⁻¹ * (s ^ 2)⁻¹ = s ^ (-3 : ℝ) := by
      rw [show (-3 : ℝ) = -(3 : ℕ) by norm_num, Real.rpow_neg hs_pos.le, Real.rpow_natCast]
      field_simp [hs_pos.ne']
    calc s⁻¹ * |(1 + (s ^ 2)⁻¹) ^ a - 1|
        ≤ s⁻¹ * (K * (s ^ 2)⁻¹) := mul_le_mul_of_nonneg_left hbd (inv_pos.mpr hs_pos).le
      _ = K * (s⁻¹ * (s ^ 2)⁻¹) := by ring
      _ = K * s ^ (-3 : ℝ) := by rw [hpow3]
  exact lemma_log_cutoff_asymp hξ_loc hξ_tail hζ_cont hζ_supp hζ_one

end LogCutoffAsymptotics

end Papers.arxiv_2411_12322
