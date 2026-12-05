module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Graham L. Giller, "An Analytic Solution for
   Asset Allocation with a Multivariate Laplace Distribution", arXiv:2411.08967 (v1),
   https://arxiv.org/abs/2411.08967. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Analysis.SpecialFunctions.BesselI
public import TauCeti.Probability.Distributions.Laplace.Basic
public import PaperLib.Statistics.Asymptotic.WaldWilks.Basic

/-!
# Definitions for Asset Allocation with a Multivariate Laplace Distribution

Core definitions for the formalization of Graham L. Giller, *An Analytic Solution for Asset
Allocation with a Multivariate Laplace Distribution* (`arXiv:2411.08967v1`), built on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

- `mahalanobisDistSq`, `mahalanobisDist`: squared and unsquared Mahalanobis distances
  `\eqnlab{mahanalobis}` and `\eqnlab{mananalobisv}` via `ProbabilityTheory.mahalanobisForm`.
- `scalingFunction`, `IsCriticalRoot`, `ellipsoidalHolding`: general elliptically symmetric
  scaling function `\eqnlab{psifun}`, critical root `\eqnlab{xsolve}`, and optimal holding
  function `\eqnlab{ellipsoidal}` for negative exponential utility maximizers.
- `gedPDF`, `gedCovScale`, `multivariateLaplacePDF`: multivariate Generalized Error Distribution
  density `\eqnlab{multipdf}`, covariance-to-scale ratio `\eqnlab{vsigma}`, and multivariate
  Laplace density `\eqnlab{multilaplace}`.
- `univariateLaplacePDF`, `univariateLaplaceOmega`, `univariateLaplaceHolding`: univariate Laplace
  density `\eqnlab{laplacepdf}` (via `TauCeti.Probability.laplacePDFReal`), expected negative
  exponential disutility `\eqnlab{laplaceutility}`, and optimal holding `\eqnlab{laplaceholding}`.
- `conjecturedOmega`, `conjecturedMultivariateHolding`: prior conjectured modulation factor
  `\eqnlab{laplaceconj}` and holding function `\eqnlab{conjecture}` / `\eqnlab{mvlconj}`.
- `gedScalingFunction`, `laplaceScalingFunction`, `laplaceCriticalRoot`,
  `multivariateLaplaceHoldingSigma`, `exactOmega`, `multivariateLaplaceHoldingCov`,
  `fullInvestmentHolding`: multivariate Laplace scaling function `\eqnlab{gedpsi1}`, exact
  holding functions `\eqnlab{mvlexact}` and `\eqnlab{mvlexact2}`, modulation factor
  `\eqnlab{omegaexact}`, and budget-constrained portfolio `\eqnlab{markowitz1}`.

## Source correspondence

- Section 1 (`\eqnlab{ellipsoidal}`–`\eqnlab{multilaplace}`): `mahalanobisDistSq`,
  `scalingFunction`, `IsCriticalRoot`, `ellipsoidalHolding`, `gedPDF`, `gedCovScale`,
  `multivariateLaplacePDF`.
- Section 2 (`\eqnlab{laplacepdf}`–`\eqnlab{laplacelimit}`): `univariateLaplacePDF`,
  `univariateLaplaceOmega`, `univariateLaplaceHolding`.
- Section 3 (`\eqnlab{conjecture}`–`\eqnlab{mvlconj}`): `conjecturedOmega`,
  `conjecturedMultivariateHolding`.
- Section 4 (`\eqnlab{gedpsi}`–`\eqnlab{markowitz1}`): `gedScalingFunction`,
  `laplaceScalingFunction`, `laplaceCriticalRoot`, `multivariateLaplaceHoldingSigma`,
  `exactOmega`, `multivariateLaplaceHoldingCov`, `fullInvestmentHolding`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2411_08967

section Section1

variable {n : ℕ}

/-- Squared Mahalanobis distance `g^2 = (r - α)^T S^{-1} (r - α)` (`\eqnlab{mahanalobis}`). -/
def mahalanobisDistSq (S : Matrix (Fin n) (Fin n) ℝ)
    (r α : EuclideanSpace ℝ (Fin n)) : ℝ :=
  mahalanobisForm S (r - α)

/-- Unfolding lemma for `mahalanobisDistSq`. -/
theorem mahalanobisDistSq_def (S : Matrix (Fin n) (Fin n) ℝ)
    (r α : EuclideanSpace ℝ (Fin n)) :
    mahalanobisDistSq S r α = mahalanobisForm S (r - α) := rfl

/-- Evaluation lemma for `mahalanobisDistSq`. -/
@[simp]
theorem mahalanobisDistSq_apply (S : Matrix (Fin n) (Fin n) ℝ)
    (r α : EuclideanSpace ℝ (Fin n)) :
    mahalanobisDistSq S r α = ⟪r - α, S⁻¹.toEuclideanLin (r - α)⟫ := rfl

/-- Unsquared Mahalanobis distance `g = √((r - α)^T S^{-1} (r - α))`. -/
def mahalanobisDist (S : Matrix (Fin n) (Fin n) ℝ)
    (r α : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sqrt (mahalanobisDistSq S r α)

/-- Unfolding lemma for `mahalanobisDist`. -/
theorem mahalanobisDist_def (S : Matrix (Fin n) (Fin n) ℝ)
    (r α : EuclideanSpace ℝ (Fin n)) :
    mahalanobisDist S r α = Real.sqrt (mahalanobisDistSq S r α) := rfl

/-- Evaluation lemma for `mahalanobisDist`. -/
@[simp]
theorem mahalanobisDist_apply (S : Matrix (Fin n) (Fin n) ℝ)
    (r α : EuclideanSpace ℝ (Fin n)) :
    mahalanobisDist S r α = Real.sqrt (mahalanobisForm S (r - α)) := rfl

/-- Scaling function `\Psi_\nu(x)` for an elliptically symmetric return generator `f`
(`\eqnlab{psifun}`). -/
def scalingFunction (f : ℝ → ℝ) (ν x : ℝ) : ℝ :=
  x⁻¹ * ((∫ g in Ioi (0 : ℝ), f (g ^ 2) * Real.besselI ν (g * x) * g ^ (ν + 1)) /
    (∫ g in Ioi (0 : ℝ), f (g ^ 2) * Real.besselI (ν - 1) (g * x) * g ^ ν))

/-- Unfolding lemma for `scalingFunction`. -/
theorem scalingFunction_def (f : ℝ → ℝ) (ν x : ℝ) :
    scalingFunction f ν x =
      x⁻¹ * ((∫ g in Ioi (0 : ℝ), f (g ^ 2) * Real.besselI ν (g * x) * g ^ (ν + 1)) /
        (∫ g in Ioi (0 : ℝ), f (g ^ 2) * Real.besselI (ν - 1) (g * x) * g ^ ν)) := rfl

/-- Critical root predicate `0 < x` and `x * \Psi_{n/2}(x) = √(α^T S^{-1} α)`
(`\eqnlab{xsolve}`). -/
def IsCriticalRoot (f : ℝ → ℝ) (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ)
    (α : EuclideanSpace ℝ (Fin n)) (x : ℝ) : Prop :=
  0 < x ∧ x * scalingFunction f ((n : ℝ) / 2) x = mahalanobisDist S α 0

/-- Characterization lemma for `IsCriticalRoot`. -/
theorem isCriticalRoot_iff (f : ℝ → ℝ) (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ)
    (α : EuclideanSpace ℝ (Fin n)) (x : ℝ) :
    IsCriticalRoot f n S α x ↔
      0 < x ∧ x * scalingFunction f ((n : ℝ) / 2) x = mahalanobisDist S α 0 := Iff.rfl

/-- Optimal holding function `\hat{h}(\alpha, S) = (\lambda \Psi_{n/2}(\hat{x}))^{-1}
S^{-1} \alpha` for an elliptically symmetric return distribution (`\eqnlab{ellipsoidal}`). -/
def ellipsoidalHolding (f : ℝ → ℝ) (lam : ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (α : EuclideanSpace ℝ (Fin n)) (xHat : ℝ) : EuclideanSpace ℝ (Fin n) :=
  (lam * scalingFunction f ((n : ℝ) / 2) xHat)⁻¹ • S⁻¹.toEuclideanLin α

/-- Unfolding lemma for `ellipsoidalHolding`. -/
theorem ellipsoidalHolding_def (f : ℝ → ℝ) (lam : ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (α : EuclideanSpace ℝ (Fin n)) (xHat : ℝ) :
    ellipsoidalHolding f lam S α xHat =
      (lam * scalingFunction f ((n : ℝ) / 2) xHat)⁻¹ • S⁻¹.toEuclideanLin α := rfl

/-- Multivariate Generalized Error Distribution density `f(r \mid \alpha, S, \kappa)` on
`\mathbb{R}^n` (`\eqnlab{multipdf}`). -/
def gedPDF (S : Matrix (Fin n) (Fin n) ℝ) (α : EuclideanSpace ℝ (Fin n))
    (κ : ℝ) (r : EuclideanSpace ℝ (Fin n)) : ℝ :=
  let c := Real.Gamma (3 * κ) / Real.Gamma κ
  (Real.sqrt (Real.pi ^ n * S.det))⁻¹ *
    (Real.Gamma (1 + (n : ℝ) / 2) / Real.Gamma (1 + (n : ℝ) * κ)) *
    c ^ ((n : ℝ) / 2) *
    Real.exp (-((c * mahalanobisDistSq S r α) ^ (1 / (2 * κ))))

/-- Unfolding lemma for `gedPDF`. -/
theorem gedPDF_def (S : Matrix (Fin n) (Fin n) ℝ) (α : EuclideanSpace ℝ (Fin n))
    (κ : ℝ) (r : EuclideanSpace ℝ (Fin n)) :
    gedPDF S α κ r =
      let c := Real.Gamma (3 * κ) / Real.Gamma κ
      (Real.sqrt (Real.pi ^ n * S.det))⁻¹ *
        (Real.Gamma (1 + (n : ℝ) / 2) / Real.Gamma (1 + (n : ℝ) * κ)) *
        c ^ ((n : ℝ) / 2) *
        Real.exp (-((c * mahalanobisDistSq S r α) ^ (1 / (2 * κ)))) := rfl

/-- Scalar proportionality factor relating the covariance matrix `V_t` to the scaling matrix
`\Sigma_t` under the multivariate Generalized Error Distribution (`\eqnlab{vsigma}`). -/
def gedCovScale (n : ℕ) (κ : ℝ) : ℝ :=
  Real.Gamma (((n : ℝ) + 2) * κ) * Real.Gamma (1 + κ) /
    (Real.Gamma (3 * κ) * Real.Gamma (1 + (n : ℝ) * κ))

/-- Unfolding lemma for `gedCovScale`. -/
theorem gedCovScale_def (n : ℕ) (κ : ℝ) :
    gedCovScale n κ =
      Real.Gamma (((n : ℝ) + 2) * κ) * Real.Gamma (1 + κ) /
        (Real.Gamma (3 * κ) * Real.Gamma (1 + (n : ℝ) * κ)) := rfl

/-- Multivariate Laplace density `f(r \mid \alpha, S)` on `\mathbb{R}^n`
(`\eqnlab{multilaplace}`). -/
def multivariateLaplacePDF (S : Matrix (Fin n) (Fin n) ℝ)
    (α r : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sqrt ((2 : ℝ) ^ n / (Real.pi ^ n * S.det)) *
    (Real.Gamma (1 + (n : ℝ) / 2) / Real.Gamma (1 + (n : ℝ))) *
    Real.exp (-Real.sqrt (2 * mahalanobisDistSq S r α))

/-- Unfolding lemma for `multivariateLaplacePDF`. -/
theorem multivariateLaplacePDF_def (S : Matrix (Fin n) (Fin n) ℝ)
    (α r : EuclideanSpace ℝ (Fin n)) :
    multivariateLaplacePDF S α r =
      Real.sqrt ((2 : ℝ) ^ n / (Real.pi ^ n * S.det)) *
        (Real.Gamma (1 + (n : ℝ) / 2) / Real.Gamma (1 + (n : ℝ))) *
        Real.exp (-Real.sqrt (2 * mahalanobisDistSq S r α)) := rfl

end Section1

section Section2And3

/-- Univariate Laplace probability density `f(r \mid \alpha, \sigma)` (`\eqnlab{laplacepdf}`). -/
def univariateLaplacePDF (α σ r : ℝ) : ℝ :=
  TauCeti.Probability.laplacePDFReal α σ r

/-- Unfolding lemma for `univariateLaplacePDF`. -/
theorem univariateLaplacePDF_def (α σ r : ℝ) :
    univariateLaplacePDF α σ r = TauCeti.Probability.laplacePDFReal α σ r := rfl

/-- Expected negative exponential disutility `\omega(h)` for univariate Laplace returns
(`\eqnlab{laplaceutility}`). -/
def univariateLaplaceOmega (lam α σ h : ℝ) : ℝ :=
  ∫ r, Real.exp (-lam * h * r) * univariateLaplacePDF α σ r

/-- Unfolding lemma for `univariateLaplaceOmega`. -/
theorem univariateLaplaceOmega_def (lam α σ h : ℝ) :
    univariateLaplaceOmega lam α σ h =
      ∫ r, Real.exp (-lam * h * r) * univariateLaplacePDF α σ r := rfl

/-- Optimal holding function `h(\alpha, \sigma) = (\sqrt{1 + \alpha^2 / \sigma^2} - 1) /
(\lambda \alpha)` for univariate Laplace returns (`\eqnlab{laplaceholding}`). -/
def univariateLaplaceHolding (lam α σ : ℝ) : ℝ :=
  (Real.sqrt (1 + α ^ 2 / σ ^ 2) - 1) / (lam * α)

/-- Unfolding lemma for `univariateLaplaceHolding`. -/
theorem univariateLaplaceHolding_def (lam α σ : ℝ) :
    univariateLaplaceHolding lam α σ = (Real.sqrt (1 + α ^ 2 / σ ^ 2) - 1) / (lam * α) := rfl

/-- Prior conjectured modulation function `\Omega(Z) = 2 (\sqrt{1 + Z^2} - 1) / Z^2`
(`\eqnlab{laplaceconj}`). -/
def conjecturedOmega (Z : ℝ) : ℝ :=
  2 * (Real.sqrt (1 + Z ^ 2) - 1) / Z ^ 2

/-- Unfolding lemma for `conjecturedOmega`. -/
theorem conjecturedOmega_def (Z : ℝ) :
    conjecturedOmega Z = 2 * (Real.sqrt (1 + Z ^ 2) - 1) / Z ^ 2 := rfl

/-- Prior conjectured multivariate Laplace holding function (`\eqnlab{conjecture}`,
`\eqnlab{mvlconj}`). -/
def conjecturedMultivariateHolding {n : ℕ} (lam : ℝ) (V : Matrix (Fin n) (Fin n) ℝ)
    (α : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  let Z := mahalanobisDist V α 0
  ((2 * lam)⁻¹ * conjecturedOmega Z) • V⁻¹.toEuclideanLin α

/-- Unfolding lemma for `conjecturedMultivariateHolding`. -/
theorem conjecturedMultivariateHolding_def {n : ℕ} (lam : ℝ) (V : Matrix (Fin n) (Fin n) ℝ)
    (α : EuclideanSpace ℝ (Fin n)) :
    conjecturedMultivariateHolding lam V α =
      let Z := mahalanobisDist V α 0
      ((2 * lam)⁻¹ * conjecturedOmega Z) • V⁻¹.toEuclideanLin α := rfl

end Section2And3

section Section4

/-- Scaling function `\Psi_\nu(x)` specialized to the Generalized Error Distribution
(`\eqnlab{gedpsi}`). -/
def gedScalingFunction (ν κ x : ℝ) : ℝ :=
  let eta := (Real.Gamma (3 * κ) / Real.Gamma κ) ^ (1 / (2 * κ))
  x⁻¹ * ((∫ g in Ioi (0 : ℝ), Real.exp (-eta * g ^ (1 / κ)) *
      Real.besselI ν (g * x) * g ^ (ν + 1)) /
    (∫ g in Ioi (0 : ℝ), Real.exp (-eta * g ^ (1 / κ)) *
      Real.besselI (ν - 1) (g * x) * g ^ ν))

/-- Unfolding lemma for `gedScalingFunction`. -/
theorem gedScalingFunction_def (ν κ x : ℝ) :
    gedScalingFunction ν κ x =
      let eta := (Real.Gamma (3 * κ) / Real.Gamma κ) ^ (1 / (2 * κ))
      x⁻¹ * ((∫ g in Ioi (0 : ℝ), Real.exp (-eta * g ^ (1 / κ)) *
          Real.besselI ν (g * x) * g ^ (ν + 1)) /
        (∫ g in Ioi (0 : ℝ), Real.exp (-eta * g ^ (1 / κ)) *
          Real.besselI (ν - 1) (g * x) * g ^ ν)) := rfl

/-- Scaling function `\Psi_\nu(x)` for the multivariate Laplace distribution (`\kappa = 1`,
`\eta = \sqrt{2}`; `\eqnlab{gedpsi1}`). -/
def laplaceScalingFunction (ν x : ℝ) : ℝ :=
  x⁻¹ * ((∫ g in Ioi (0 : ℝ), Real.exp (-Real.sqrt 2 * g) *
      Real.besselI ν (g * x) * g ^ (ν + 1)) /
    (∫ g in Ioi (0 : ℝ), Real.exp (-Real.sqrt 2 * g) *
      Real.besselI (ν - 1) (g * x) * g ^ ν))

/-- Unfolding lemma for `laplaceScalingFunction`. -/
theorem laplaceScalingFunction_def (ν x : ℝ) :
    laplaceScalingFunction ν x =
      x⁻¹ * ((∫ g in Ioi (0 : ℝ), Real.exp (-Real.sqrt 2 * g) *
          Real.besselI ν (g * x) * g ^ (ν + 1)) /
        (∫ g in Ioi (0 : ℝ), Real.exp (-Real.sqrt 2 * g) *
          Real.besselI (ν - 1) (g * x) * g ^ ν)) := rfl

/-- Closed-form critical root `\hat{x}_t = (\sqrt{(n + 1)^2 + 8 Z'^2} - (n + 1)) / (2 Z')`
for the multivariate Laplace scaling equation. -/
def laplaceCriticalRoot (n : ℕ) (Z' : ℝ) : ℝ :=
  (Real.sqrt (((n : ℝ) + 1) ^ 2 + 8 * Z' ^ 2) - ((n : ℝ) + 1)) / (2 * Z')

/-- Unfolding lemma for `laplaceCriticalRoot`. -/
theorem laplaceCriticalRoot_def (n : ℕ) (Z' : ℝ) :
    laplaceCriticalRoot n Z' =
      (Real.sqrt (((n : ℝ) + 1) ^ 2 + 8 * Z' ^ 2) - ((n : ℝ) + 1)) / (2 * Z') := rfl

/-- Exact multivariate Laplace holding function parameterized by the scaling matrix `S`
(`\eqnlab{mvlexact}`). -/
def multivariateLaplaceHoldingSigma {n : ℕ} (lam : ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (α : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  let Z'Sq := mahalanobisDistSq S α 0
  let m := ((n : ℝ) + 1) / 2
  (lam⁻¹ * ((Real.sqrt (m ^ 2 + 2 * Z'Sq) - m) / Z'Sq)) • S⁻¹.toEuclideanLin α

/-- Unfolding lemma for `multivariateLaplaceHoldingSigma`. -/
theorem multivariateLaplaceHoldingSigma_def {n : ℕ} (lam : ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (α : EuclideanSpace ℝ (Fin n)) :
    multivariateLaplaceHoldingSigma lam S α =
      let Z'Sq := mahalanobisDistSq S α 0
      let m := ((n : ℝ) + 1) / 2
      (lam⁻¹ * ((Real.sqrt (m ^ 2 + 2 * Z'Sq) - m) / Z'Sq)) • S⁻¹.toEuclideanLin α := rfl

/-- Exact dimension-dependent modulation factor `\Omega_n(Z)` (`\eqnlab{omegaexact}`). -/
def exactOmega (n : ℕ) (Z : ℝ) : ℝ :=
  2 * (Real.sqrt (1 + 4 * Z ^ 2 / ((n : ℝ) + 1)) - 1) / (2 * Z ^ 2 / ((n : ℝ) + 1))

/-- Unfolding lemma for `exactOmega`. -/
theorem exactOmega_def (n : ℕ) (Z : ℝ) :
    exactOmega n Z =
      2 * (Real.sqrt (1 + 4 * Z ^ 2 / ((n : ℝ) + 1)) - 1) / (2 * Z ^ 2 / ((n : ℝ) + 1)) := rfl

/-- Exact multivariate Laplace holding function parameterized by the covariance matrix `V`
(`\eqnlab{mvlexact2}`). -/
def multivariateLaplaceHoldingCov {n : ℕ} (lam : ℝ) (V : Matrix (Fin n) (Fin n) ℝ)
    (α : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  let Z := mahalanobisDist V α 0
  ((2 * lam)⁻¹ * exactOmega n Z) • V⁻¹.toEuclideanLin α

/-- Unfolding lemma for `multivariateLaplaceHoldingCov`. -/
theorem multivariateLaplaceHoldingCov_def {n : ℕ} (lam : ℝ) (V : Matrix (Fin n) (Fin n) ℝ)
    (α : EuclideanSpace ℝ (Fin n)) :
    multivariateLaplaceHoldingCov lam V α =
      let Z := mahalanobisDist V α 0
      ((2 * lam)⁻¹ * exactOmega n Z) • V⁻¹.toEuclideanLin α := rfl

/-- Budget-constrained portfolio `\hat{h} = V^{-1} \alpha / (1^T V^{-1} \alpha)` obtained by
eliminating the Lagrange multiplier `\lambda` (`\eqnlab{markowitz1}`). -/
def fullInvestmentHolding {n : ℕ} (V : Matrix (Fin n) (Fin n) ℝ)
    (α : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  let oneVec : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  (⟪oneVec, V⁻¹.toEuclideanLin α⟫)⁻¹ • V⁻¹.toEuclideanLin α

/-- Unfolding lemma for `fullInvestmentHolding`. -/
theorem fullInvestmentHolding_def {n : ℕ} (V : Matrix (Fin n) (Fin n) ℝ)
    (α : EuclideanSpace ℝ (Fin n)) :
    fullInvestmentHolding V α =
      let oneVec : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
      (⟪oneVec, V⁻¹.toEuclideanLin α⟫)⁻¹ • V⁻¹.toEuclideanLin α := rfl

end Section4

end Papers.arxiv_2411_08967
