module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Baradaran, L. M. Nieto, S. Zarrinkamar,
   "Dirac Equation with Space Contributions Embedded in a Quantum-Corrected Gravitational
   Field", arXiv:2408.10598 (v1), https://arxiv.org/abs/2408.10598v1, DOI:
   https://doi.org/10.1016/j.aop.2025.170033. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Riccati
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2408_10598.RadialReduction

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Bethe-Ansatz Gauge Reduction for the Quantum-Corrected Dirac Equation

This module formalizes the first part of Section 3 of Baradaran, Nieto, and Zarrinkamar
(`arXiv:2408.10598v1`, Ann. Phys. 478, 170033 (2025)): the substitution of the quantum-corrected
gravitational potential $z(r) = u/r + v/r^2 + w/r^3$ into the reduced radial Dirac ODE and the
exponential gauge ansatz solving the resulting Riccati equation via `ODE.IsRiccatiSolOn`. The
polynomial Bethe-ansatz reduction in $\mathbb{R}[X]$ is developed in `ZhangPolynomial.lean`.

## Main declarations

* `diracLambda2`, `diracLambda3`, `diracLambda4`, `diracEffectiveCoeff`, `IsQuantumDiracEq`:
  Eqs. (3.2)–(3.3), together with `isQuantumDiracEq_iff_isReducedDiracEq` linking Eq. (3.2) to
  Eq. (2.10) (`IsReducedDiracEq`) on any nonzero radial domain.
* `ansatzSigma`, `ansatzDelta`, `ansatzLam`, `ansatzGamma`, `ansatzBeta`, `ansatzExponent`:
  Eqs. (3.4)–(3.6), together with sign characterizations `ansatzSigma_pos`, `ansatzLam_neg`,
  `ansatzGamma_neg`, `ansatzBeta_neg`, and `ansatzDelta_pos`.
* `ansatzExponentDeriv_isRiccatiSolOn`, `zhangXi0`, `zhangXi1`, `zhangXi2`,
  `IsZhangPolynomialEq`, `gaugeReduction_iff_isZhangPolynomialEq`: Riccati equation verification
  for $\Delta'(r)$ and exact equivalence between Eq. (3.2) and Zhang's Eq. (3.7).

## Source correspondence

* `main.tex` (`arXiv:2408.10598v1`):
  - Section `\label{sect:BAEZhang}`: Eqs. `\label{eqDirac}` (3.2), `\label{lambdas}` (3.3),
    `\label{WavAns}` (3.4), `\label{parameters}` (3.5), `\label{sigma}` (3.6),
    `\label{eq332}` (3.7), and Eq. (3.8).

## Formalization Notes

None in the reductions formalized in this module. (See `ZhangPolynomial.lean` and `Errata.lean`
for Eqs. (3.10b)–(3.10c).)
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2408_10598

open Filter Real Set
open scoped Topology

/-! ### 1. Quantum-Corrected Radial Dirac Equation (Eqs. 3.2–3.3) -/

/-- Coefficient $\Lambda_2$ in Eq. (3.3). -/
def diracLambda2 (α C S ε a b u v : ℝ) : ℝ :=
  -b * (2 * S ^ 2 * v - 2 * a * α ^ 2 * C * u ^ 2 - α * S * u) -
    a * α * C * u * (a * α * C * u + S) - 2 * a * S ^ 2 * v * ε - α ^ 2 * b ^ 2 * u ^ 2

theorem diracLambda2_def (α C S ε a b u v : ℝ) :
    diracLambda2 α C S ε a b u v =
      -b * (2 * S ^ 2 * v - 2 * a * α ^ 2 * C * u ^ 2 - α * S * u) -
        a * α * C * u * (a * α * C * u + S) - 2 * a * S ^ 2 * v * ε -
        α ^ 2 * b ^ 2 * u ^ 2 := rfl

@[simp]
theorem diracLambda2_apply (α C S ε a b u v : ℝ) :
    diracLambda2 α C S ε a b u v =
      -b * (2 * S ^ 2 * v - 2 * a * α ^ 2 * C * u ^ 2 - α * S * u) -
        a * α * C * u * (a * α * C * u + S) - 2 * a * S ^ 2 * v * ε -
        α ^ 2 * b ^ 2 * u ^ 2 := rfl

/-- Coefficient $\Lambda_3$ in Eq. (3.3). -/
def diracLambda3 (α C S ε a b u v w : ℝ) : ℝ :=
  -2 * (b * (-2 * a * α ^ 2 * C * u * v + S ^ 2 * w - α * S * v) +
    a * α * C * v * (a * α * C * u + S) + a * S ^ 2 * w * ε + α ^ 2 * b ^ 2 * u * v)

theorem diracLambda3_def (α C S ε a b u v w : ℝ) :
    diracLambda3 α C S ε a b u v w =
      -2 * (b * (-2 * a * α ^ 2 * C * u * v + S ^ 2 * w - α * S * v) +
        a * α * C * v * (a * α * C * u + S) + a * S ^ 2 * w * ε + α ^ 2 * b ^ 2 * u * v) := rfl

@[simp]
theorem diracLambda3_apply (α C S ε a b u v w : ℝ) :
    diracLambda3 α C S ε a b u v w =
      -2 * (b * (-2 * a * α ^ 2 * C * u * v + S ^ 2 * w - α * S * v) +
        a * α * C * v * (a * α * C * u + S) + a * S ^ 2 * w * ε + α ^ 2 * b ^ 2 * u * v) := rfl

/-- Coefficient $\Lambda_4$ in Eq. (3.3). -/
def diracLambda4 (α C S a b u v w : ℝ) : ℝ :=
  α * (b - a * C) * (3 * S * w - α * (b - a * C) * (2 * u * w + v ^ 2))

theorem diracLambda4_def (α C S a b u v w : ℝ) :
    diracLambda4 α C S a b u v w =
      α * (b - a * C) * (3 * S * w - α * (b - a * C) * (2 * u * w + v ^ 2)) := rfl

@[simp]
theorem diracLambda4_apply (α C S a b u v w : ℝ) :
    diracLambda4 α C S a b u v w =
      α * (b - a * C) * (3 * S * w - α * (b - a * C) * (2 * u * w + v ^ 2)) := rfl

/-- Radial effective potential $Q(r)$ multiplying $\rho_{1,n}(r)$ in Eq. (3.2). -/
def diracEffectiveCoeff (α C S ε a b u v w r : ℝ) : ℝ :=
  (ε ^ 2 - 1) / α ^ 2 - 2 * u * (a * ε + b) / r +
    (diracLambda2 α C S ε a b u v / r ^ 2 +
      diracLambda3 α C S ε a b u v w / r ^ 3 +
      diracLambda4 α C S a b u v w / r ^ 4) / S ^ 2 -
    α ^ 2 * (b - a * C) ^ 2 / S ^ 2 * (w ^ 2 / r ^ 6 + 2 * v * w / r ^ 5)

theorem diracEffectiveCoeff_def (α C S ε a b u v w r : ℝ) :
    diracEffectiveCoeff α C S ε a b u v w r =
      (ε ^ 2 - 1) / α ^ 2 - 2 * u * (a * ε + b) / r +
        (diracLambda2 α C S ε a b u v / r ^ 2 +
          diracLambda3 α C S ε a b u v w / r ^ 3 +
          diracLambda4 α C S a b u v w / r ^ 4) / S ^ 2 -
        α ^ 2 * (b - a * C) ^ 2 / S ^ 2 * (w ^ 2 / r ^ 6 + 2 * v * w / r ^ 5) := rfl

@[simp]
theorem diracEffectiveCoeff_apply (α C S ε a b u v w r : ℝ) :
    diracEffectiveCoeff α C S ε a b u v w r =
      (ε ^ 2 - 1) / α ^ 2 - 2 * u * (a * ε + b) / r +
        (diracLambda2 α C S ε a b u v / r ^ 2 +
          diracLambda3 α C S ε a b u v w / r ^ 3 +
          diracLambda4 α C S a b u v w / r ^ 4) / S ^ 2 -
        α ^ 2 * (b - a * C) ^ 2 / S ^ 2 * (w ^ 2 / r ^ 6 + 2 * v * w / r ^ 5) := rfl

/-- Schrödinger-like radial Dirac equation (Eq. 3.2) for the quantum-corrected
gravitational potential $z(r) = u/r + v/r^2 + w/r^3$ on `I`. -/
def IsQuantumDiracEq (α C S ε a b u v w : ℝ) (ρ₁ : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ r ∈ I, DifferentiableAt ℝ ρ₁ r ∧ DifferentiableAt ℝ (deriv ρ₁) r ∧
    deriv (deriv ρ₁) r + diracEffectiveCoeff α C S ε a b u v w r * ρ₁ r = 0

theorem isQuantumDiracEq_def (α C S ε a b u v w : ℝ) (ρ₁ : ℝ → ℝ) (I : Set ℝ) :
    IsQuantumDiracEq α C S ε a b u v w ρ₁ I =
      (∀ r ∈ I, DifferentiableAt ℝ ρ₁ r ∧ DifferentiableAt ℝ (deriv ρ₁) r ∧
        deriv (deriv ρ₁) r + diracEffectiveCoeff α C S ε a b u v w r * ρ₁ r = 0) := rfl

theorem isQuantumDiracEq_iff {α C S ε a b u v w : ℝ} {ρ₁ : ℝ → ℝ} {I : Set ℝ} :
    IsQuantumDiracEq α C S ε a b u v w ρ₁ I ↔
      ∀ r ∈ I, DifferentiableAt ℝ ρ₁ r ∧ DifferentiableAt ℝ (deriv ρ₁) r ∧
        deriv (deriv ρ₁) r + diracEffectiveCoeff α C S ε a b u v w r * ρ₁ r = 0 := Iff.rfl

/-- Exact equivalence between the reduced radial Dirac ODE (Eq. 2.10) with
$z(r) = u/r + v/r^2 + w/r^3$ and the Schrödinger-like equation (Eq. 3.2) when
$C = \cos(2\eta)$, $S = \sin(2\eta) \neq 0$, and $0 \notin I$. -/
theorem isQuantumDiracEq_iff_isReducedDiracEq (α η ε a b u v w : ℝ) (ρ₁ : ℝ → ℝ) (I : Set ℝ)
    (hS : Real.sin (2 * η) ≠ 0) (hI : ∀ r ∈ I, r ≠ 0) :
    IsQuantumDiracEq α (Real.cos (2 * η)) (Real.sin (2 * η)) ε a b u v w ρ₁ I ↔
      IsReducedDiracEq α η ε a b (quantumCorrectedPotential u v w) ρ₁ I := by
  have hpoint : ∀ r : ℝ, r ≠ 0 →
      diracEffectiveCoeff α (Real.cos (2 * η)) (Real.sin (2 * η)) ε a b u v w r * ρ₁ r =
        α / Real.sin (2 * η) * (a * Real.cos (2 * η) - b) *
          deriv (quantumCorrectedPotential u v w) r * ρ₁ r -
        2 * (b + ε * a) * quantumCorrectedPotential u v w r * ρ₁ r -
        α ^ 2 / Real.sin (2 * η) ^ 2 * (a * Real.cos (2 * η) - b) ^ 2 *
          quantumCorrectedPotential u v w r ^ 2 * ρ₁ r +
        (ε ^ 2 - 1) / α ^ 2 * ρ₁ r := by
    intro r hr0
    rw [deriv_quantumCorrectedPotential u v w hr0]
    simp only [diracEffectiveCoeff_apply, diracLambda2_apply, diracLambda3_apply,
      diracLambda4_apply, quantumCorrectedPotential_apply]
    field_simp [hS, hr0]
    ring
  simp only [isQuantumDiracEq_iff, isReducedDiracEq_iff]
  constructor
  · intro h r hr
    rcases h r hr with ⟨h1, hd1, heq⟩
    have hr0 := hI r hr
    have hz : DifferentiableAt ℝ (quantumCorrectedPotential u v w) r :=
      (hasDerivAt_quantumCorrectedPotential u v w hr0).differentiableAt
    refine ⟨h1, hd1, hz, ?_⟩
    linarith [hpoint r hr0]
  · intro h r hr
    rcases h r hr with ⟨h1, hd1, _, heq⟩
    refine ⟨h1, hd1, ?_⟩
    linarith [hpoint r (hI r hr)]

/-! ### 2. Exponential Gauge Ansatz, Parameters, and Riccati ODE (Eqs. 3.4–3.8) -/

/-- Auxiliary parameter $\sigma = \sqrt{\alpha^2 w^2 (b - a C)^2 / S^2}$ in Eq. (3.6). -/
def ansatzSigma (α C S a b w : ℝ) : ℝ :=
  Real.sqrt (α ^ 2 * w ^ 2 * (b - a * C) ^ 2 / S ^ 2)

theorem ansatzSigma_def (α C S a b w : ℝ) :
    ansatzSigma α C S a b w = Real.sqrt (α ^ 2 * w ^ 2 * (b - a * C) ^ 2 / S ^ 2) := rfl

@[simp]
theorem ansatzSigma_apply (α C S a b w : ℝ) :
    ansatzSigma α C S a b w = Real.sqrt (α ^ 2 * w ^ 2 * (b - a * C) ^ 2 / S ^ 2) := rfl

/-- Indicial exponent $\delta$ in Eq. (3.5a). -/
def ansatzDelta (α C S a b u w : ℝ) : ℝ :=
  3 / 2 + α * w * (b - a * C) * (2 * α * u * (b - a * C) - 3 * S) /
    (2 * ansatzSigma α C S a b w * S ^ 2)

theorem ansatzDelta_def (α C S a b u w : ℝ) :
    ansatzDelta α C S a b u w =
      3 / 2 + α * w * (b - a * C) * (2 * α * u * (b - a * C) - 3 * S) /
        (2 * ansatzSigma α C S a b w * S ^ 2) := rfl

@[simp]
theorem ansatzDelta_apply (α C S a b u w : ℝ) :
    ansatzDelta α C S a b u w =
      3 / 2 + α * w * (b - a * C) * (2 * α * u * (b - a * C) - 3 * S) /
        (2 * ansatzSigma α C S a b w * S ^ 2) := rfl

/-- Decay exponent $\lambda = -\sqrt{(1 - \epsilon_n^2)/\alpha^2}$ in Eq. (3.5b). -/
def ansatzLam (α ε : ℝ) : ℝ :=
  -Real.sqrt ((1 - ε ^ 2) / α ^ 2)

theorem ansatzLam_def (α ε : ℝ) :
    ansatzLam α ε = -Real.sqrt ((1 - ε ^ 2) / α ^ 2) := rfl

@[simp]
theorem ansatzLam_apply (α ε : ℝ) :
    ansatzLam α ε = -Real.sqrt ((1 - ε ^ 2) / α ^ 2) := rfl

/-- Short-range exponent $\gamma = -\sigma / 2$ in Eq. (3.5b). -/
def ansatzGamma (α C S a b w : ℝ) : ℝ :=
  -(ansatzSigma α C S a b w) / 2

theorem ansatzGamma_def (α C S a b w : ℝ) :
    ansatzGamma α C S a b w = -(ansatzSigma α C S a b w) / 2 := rfl

@[simp]
theorem ansatzGamma_apply (α C S a b w : ℝ) :
    ansatzGamma α C S a b w = -(ansatzSigma α C S a b w) / 2 := rfl

/-- Subleading short-range exponent $\beta = -(v / w)\sigma$ in Eq. (3.5b). -/
def ansatzBeta (α C S a b v w : ℝ) : ℝ :=
  -(v / w) * ansatzSigma α C S a b w

theorem ansatzBeta_def (α C S a b v w : ℝ) :
    ansatzBeta α C S a b v w = -(v / w) * ansatzSigma α C S a b w := rfl

@[simp]
theorem ansatzBeta_apply (α C S a b v w : ℝ) :
    ansatzBeta α C S a b v w = -(v / w) * ansatzSigma α C S a b w := rfl

/-- Exponential factor $\Delta(r) = \delta \ln r + \gamma / r^2 + \beta / r + \lambda r$
in Eq. (3.4). -/
def ansatzExponent (δ lam γ β r : ℝ) : ℝ :=
  δ * Real.log r + γ / r ^ 2 + β / r + lam * r

theorem ansatzExponent_def (δ lam γ β r : ℝ) :
    ansatzExponent δ lam γ β r = δ * Real.log r + γ / r ^ 2 + β / r + lam * r := rfl

@[simp]
theorem ansatzExponent_apply (δ lam γ β r : ℝ) :
    ansatzExponent δ lam γ β r = δ * Real.log r + γ / r ^ 2 + β / r + lam * r := rfl

/-- Algebraic square of `ansatzSigma`. -/
theorem ansatzSigma_sq (α C S a b w : ℝ) :
    ansatzSigma α C S a b w ^ 2 = α ^ 2 * w ^ 2 * (b - a * C) ^ 2 / S ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- `ansatzSigma` as an absolute value. -/
theorem ansatzSigma_eq_abs (α C S a b w : ℝ) :
    ansatzSigma α C S a b w = |α * w * (b - a * C) / S| := by
  rw [ansatzSigma_apply, ← Real.sqrt_sq_eq_abs]
  congr 1
  ring

/-- Positivity of `ansatzSigma` under nonvanishing structural parameters. -/
theorem ansatzSigma_pos {α C S a b w : ℝ} (hα : α ≠ 0) (hS : S ≠ 0) (hw : w ≠ 0)
    (hbaC : b - a * C ≠ 0) : 0 < ansatzSigma α C S a b w := by
  rw [ansatzSigma_apply, Real.sqrt_pos]
  positivity

/-- Algebraic square of `ansatzLam` when $\epsilon^2 \le 1$. -/
theorem ansatzLam_sq {α ε : ℝ} (hε : ε ^ 2 ≤ 1) :
    ansatzLam α ε ^ 2 = (1 - ε ^ 2) / α ^ 2 := by
  rw [ansatzLam_apply, neg_sq, Real.sq_sqrt]
  exact div_nonneg (sub_nonneg.mpr hε) (sq_nonneg α)

/-- Negativity of $\lambda$ for bound states $|\epsilon| < 1$ and $\alpha \neq 0$. -/
theorem ansatzLam_neg {α ε : ℝ} (hα : α ≠ 0) (hε : |ε| < 1) : ansatzLam α ε < 0 := by
  have hε2 : ε ^ 2 < 1 := by nlinarith [abs_lt.mp hε]
  rw [ansatzLam_apply, neg_lt_zero, Real.sqrt_pos]
  exact div_pos (sub_pos.mpr hε2) (sq_pos_iff.mpr hα)

/-- Negativity of $\gamma = -\sigma / 2$. -/
theorem ansatzGamma_neg {α C S a b w : ℝ} (hα : α ≠ 0) (hS : S ≠ 0) (hw : w ≠ 0)
    (hbaC : b - a * C ≠ 0) : ansatzGamma α C S a b w < 0 := by
  rw [ansatzGamma_apply]
  linarith [ansatzSigma_pos hα hS hw hbaC]

/-- Negativity of $\beta = -(v/w)\sigma$ when $v < 0$ and $w < 0$. -/
theorem ansatzBeta_neg {α C S a b v w : ℝ} (hv : v < 0) (hw : w < 0)
    (hσ : 0 < ansatzSigma α C S a b w) : ansatzBeta α C S a b v w < 0 := by
  rw [ansatzBeta_apply]
  have hvw : 0 < v / w := div_pos_of_neg_of_neg hv hw
  nlinarith

/-- Positivity of $\delta$ for all $u < 0, w < 0$ and nonvanishing $\alpha, S, b - a C$. -/
theorem ansatzDelta_pos {α C S a b u w : ℝ} (hα : α ≠ 0) (hS : S ≠ 0) (hw : w < 0)
    (hu : u < 0) (hbaC : b - a * C ≠ 0) : 0 < ansatzDelta α C S a b u w := by
  set k : ℝ := α * (b - a * C) / S
  have hk0 : k ≠ 0 := div_ne_zero (mul_ne_zero hα hbaC) hS
  have hσ_eq : ansatzSigma α C S a b w = |w| * |k| := by
    rw [ansatzSigma_eq_abs]
    have hprod : α * w * (b - a * C) / S = w * k := by
      dsimp only [k]; ring
    rw [hprod, abs_mul]
  have hwabs : |w| = -w := abs_of_neg hw
  have hδ_eq : ansatzDelta α C S a b u w =
      3 / 2 - k / |k| * (2 * u * k - 3) / 2 := by
    rw [ansatzDelta_apply, hσ_eq, hwabs]
    have hk_id : α * (b - a * C) = k * S := by
      dsimp only [k]
      field_simp [hS]
    have habs_k0 : |k| ≠ 0 := abs_ne_zero.mpr hk0
    have hw0 : w ≠ 0 := hw.ne
    rw [show α * w * (b - a * C) * (2 * α * u * (b - a * C) - 3 * S) =
        w * (k * S) * (2 * u * (k * S) - 3 * S) by rw [← hk_id]; ring]
    field_simp [hw0, hS, habs_k0]
    ring
  rw [hδ_eq]
  rcases lt_or_gt_of_ne hk0 with hk_neg | hk_pos
  · rw [abs_of_neg hk_neg]
    have hdiv : k / -k = -1 := by field_simp [hk_neg.ne]
    rw [hdiv]
    have huk : 0 < u * k := mul_pos_of_neg_of_neg hu hk_neg
    linarith
  · rw [abs_of_pos hk_pos]
    have hdiv : k / k = 1 := div_self hk_pos.ne'
    rw [hdiv]
    have huk : u * k < 0 := mul_neg_of_neg_of_pos hu hk_pos
    linarith

/-- Rewriting $\exp(\Delta(r)) = r^\delta \exp(\gamma/r^2 + \beta/r + \lambda r)$ for $r > 0$. -/
theorem exp_ansatzExponent_eq {δ lam γ β r : ℝ} (hr : 0 < r) :
    Real.exp (ansatzExponent δ lam γ β r) =
      r ^ δ * Real.exp (γ / r ^ 2 + β / r + lam * r) := by
  rw [ansatzExponent_apply, add_assoc, add_assoc, Real.exp_add, ← add_assoc,
    Real.rpow_def_of_pos hr, mul_comm (Real.log r) δ]

/-- First derivative $\Delta'(r) = \delta/r - 2\gamma/r^3 - \beta/r^2 + \lambda$ of Eq. (3.4). -/
def ansatzExponentDeriv (δ lam γ β r : ℝ) : ℝ :=
  δ / r - 2 * γ / r ^ 3 - β / r ^ 2 + lam

theorem ansatzExponentDeriv_def (δ lam γ β r : ℝ) :
    ansatzExponentDeriv δ lam γ β r = δ / r - 2 * γ / r ^ 3 - β / r ^ 2 + lam := rfl

@[simp]
theorem ansatzExponentDeriv_apply (δ lam γ β r : ℝ) :
    ansatzExponentDeriv δ lam γ β r = δ / r - 2 * γ / r ^ 3 - β / r ^ 2 + lam := rfl

/-- Analytic derivative of `ansatzExponent` on $(0, \infty)$. -/
theorem hasDerivAt_ansatzExponent (δ lam γ β : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (ansatzExponent δ lam γ β) (ansatzExponentDeriv δ lam γ β r) r := by
  have hr0 : r ≠ 0 := hr.ne'
  have h1 : HasDerivAt (fun x : ℝ ↦ δ * Real.log x) (δ * r⁻¹) r :=
    (Real.hasDerivAt_log hr0).const_mul δ
  have h2 : HasDerivAt (fun x : ℝ ↦ γ / x ^ 2) (-2 * γ / r ^ 3) r := by
    have hpow := ((hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr0)).const_mul γ
    have hfn : (fun x : ℝ ↦ γ * (x ^ 2)⁻¹) = fun x : ℝ ↦ γ / x ^ 2 := by
      funext x; simp [div_eq_mul_inv]
    rw [← hfn]
    refine hpow.congr_deriv ?_
    norm_num
    field_simp [hr0]
  have h3 : HasDerivAt (fun x : ℝ ↦ β / x) (-β / r ^ 2) r := by
    have hinv := (hasDerivAt_inv hr0).const_mul β
    have hfn : (fun x : ℝ ↦ β * x⁻¹) = fun x : ℝ ↦ β / x := by
      funext x; simp [div_eq_mul_inv]
    rw [← hfn]
    refine hinv.congr_deriv ?_
    field_simp [hr0]
  have h4 : HasDerivAt (fun x : ℝ ↦ lam * x) lam r := by
    simpa using (hasDerivAt_id r).const_mul lam
  have hsum := ((h1.fun_add h2).fun_add h3).fun_add h4
  refine hsum.congr_deriv ?_
  dsimp only [ansatzExponentDeriv]
  field_simp [hr0]
  ring

/-- Analytic derivative of `ansatzExponentDeriv` for $r \neq 0$. -/
theorem hasDerivAt_ansatzExponentDeriv (δ lam γ β : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (ansatzExponentDeriv δ lam γ β)
      (-δ / r ^ 2 + 6 * γ / r ^ 4 + 2 * β / r ^ 3) r := by
  have h1 : HasDerivAt (fun x : ℝ ↦ δ / x) (-δ / r ^ 2) r := by
    have hinv := (hasDerivAt_inv hr).const_mul δ
    have hfn : (fun x : ℝ ↦ δ * x⁻¹) = fun x : ℝ ↦ δ / x := by
      funext x; simp [div_eq_mul_inv]
    rw [← hfn]
    refine hinv.congr_deriv ?_
    field_simp [hr]
  have h2 : HasDerivAt (fun x : ℝ ↦ 2 * γ / x ^ 3) (-6 * γ / r ^ 4) r := by
    have hpow := ((hasDerivAt_pow 3 r).inv (pow_ne_zero 3 hr)).const_mul (2 * γ)
    have hfn : (fun x : ℝ ↦ 2 * γ * (x ^ 3)⁻¹) = fun x : ℝ ↦ 2 * γ / x ^ 3 := by
      funext x; simp [div_eq_mul_inv]
    rw [← hfn]
    refine hpow.congr_deriv ?_
    norm_num
    field_simp [hr]
    ring
  have h3 : HasDerivAt (fun x : ℝ ↦ β / x ^ 2) (-2 * β / r ^ 3) r := by
    have hpow := ((hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr)).const_mul β
    have hfn : (fun x : ℝ ↦ β * (x ^ 2)⁻¹) = fun x : ℝ ↦ β / x ^ 2 := by
      funext x; simp [div_eq_mul_inv]
    rw [← hfn]
    refine hpow.congr_deriv ?_
    norm_num
    field_simp [hr]
  have hsum := ((h1.fun_sub h2).fun_sub h3).fun_add (hasDerivAt_const r lam)
  refine hsum.congr_deriv ?_
  ring

/-- Polynomial coefficient $\xi_0$ in Eq. (3.8). -/
def zhangXi0 (α C S ε a b u v w δ lam γ β : ℝ) : ℝ :=
  -2 * a ^ 2 * α ^ 2 * C ^ 2 * u * v -
    2 * b * (S ^ 2 * w - 2 * a * α ^ 2 * C * u * v - α * S * v) -
    2 * a * S * (α * C * v + S * w * ε) - 2 * α ^ 2 * b ^ 2 * u * v -
    2 * S ^ 2 * (β * (δ - 1) + 2 * γ * lam)

theorem zhangXi0_def (α C S ε a b u v w δ lam γ β : ℝ) :
    zhangXi0 α C S ε a b u v w δ lam γ β =
      -2 * a ^ 2 * α ^ 2 * C ^ 2 * u * v -
        2 * b * (S ^ 2 * w - 2 * a * α ^ 2 * C * u * v - α * S * v) -
        2 * a * S * (α * C * v + S * w * ε) - 2 * α ^ 2 * b ^ 2 * u * v -
        2 * S ^ 2 * (β * (δ - 1) + 2 * γ * lam) := rfl

@[simp]
theorem zhangXi0_apply (α C S ε a b u v w δ lam γ β : ℝ) :
    zhangXi0 α C S ε a b u v w δ lam γ β =
      -2 * a ^ 2 * α ^ 2 * C ^ 2 * u * v -
        2 * b * (S ^ 2 * w - 2 * a * α ^ 2 * C * u * v - α * S * v) -
        2 * a * S * (α * C * v + S * w * ε) - 2 * α ^ 2 * b ^ 2 * u * v -
        2 * S ^ 2 * (β * (δ - 1) + 2 * γ * lam) := rfl

/-- Polynomial coefficient $\xi_1$ in Eq. (3.8). -/
def zhangXi1 (α C S ε a b u v δ lam β : ℝ) : ℝ :=
  -a ^ 2 * α ^ 2 * C ^ 2 * u ^ 2 +
    b * (2 * a * α ^ 2 * C * u ^ 2 - 2 * S ^ 2 * v + α * S * u) -
    a * S * (α * C * u + 2 * S * v * ε) - α ^ 2 * b ^ 2 * u ^ 2 +
    S ^ 2 * ((δ - 1) * δ - 2 * β * lam)

theorem zhangXi1_def (α C S ε a b u v δ lam β : ℝ) :
    zhangXi1 α C S ε a b u v δ lam β =
      -a ^ 2 * α ^ 2 * C ^ 2 * u ^ 2 +
        b * (2 * a * α ^ 2 * C * u ^ 2 - 2 * S ^ 2 * v + α * S * u) -
        a * S * (α * C * u + 2 * S * v * ε) - α ^ 2 * b ^ 2 * u ^ 2 +
        S ^ 2 * ((δ - 1) * δ - 2 * β * lam) := rfl

@[simp]
theorem zhangXi1_apply (α C S ε a b u v δ lam β : ℝ) :
    zhangXi1 α C S ε a b u v δ lam β =
      -a ^ 2 * α ^ 2 * C ^ 2 * u ^ 2 +
        b * (2 * a * α ^ 2 * C * u ^ 2 - 2 * S ^ 2 * v + α * S * u) -
        a * S * (α * C * u + 2 * S * v * ε) - α ^ 2 * b ^ 2 * u ^ 2 +
        S ^ 2 * ((δ - 1) * δ - 2 * β * lam) := rfl

/-- Polynomial coefficient $\xi_2 = 2\delta\lambda - 2 u (a \epsilon_n + b)$ in Eq. (3.8). -/
def zhangXi2 (ε a b u δ lam : ℝ) : ℝ :=
  2 * δ * lam - 2 * u * (a * ε + b)

theorem zhangXi2_def (ε a b u δ lam : ℝ) :
    zhangXi2 ε a b u δ lam = 2 * δ * lam - 2 * u * (a * ε + b) := rfl

@[simp]
theorem zhangXi2_apply (ε a b u δ lam : ℝ) :
    zhangXi2 ε a b u δ lam = 2 * δ * lam - 2 * u * (a * ε + b) := rfl

/-- Evaluated coefficient $\xi_0$ with ansatz exponents Eqs. (3.5a–b) substituted. -/
abbrev ansatzXi0 (α C S ε a b u v w : ℝ) : ℝ :=
  zhangXi0 α C S ε a b u v w (ansatzDelta α C S a b u w) (ansatzLam α ε)
    (ansatzGamma α C S a b w) (ansatzBeta α C S a b v w)

theorem ansatzXi0_def (α C S ε a b u v w : ℝ) :
    ansatzXi0 α C S ε a b u v w =
      zhangXi0 α C S ε a b u v w (ansatzDelta α C S a b u w) (ansatzLam α ε)
        (ansatzGamma α C S a b w) (ansatzBeta α C S a b v w) := rfl

/-- Evaluated coefficient $\xi_1$ with ansatz exponents Eqs. (3.5a–b) substituted. -/
abbrev ansatzXi1 (α C S ε a b u v w : ℝ) : ℝ :=
  zhangXi1 α C S ε a b u v (ansatzDelta α C S a b u w) (ansatzLam α ε)
    (ansatzBeta α C S a b v w)

theorem ansatzXi1_def (α C S ε a b u v w : ℝ) :
    ansatzXi1 α C S ε a b u v w =
      zhangXi1 α C S ε a b u v (ansatzDelta α C S a b u w) (ansatzLam α ε)
        (ansatzBeta α C S a b v w) := rfl

/-- Evaluated coefficient $\xi_2$ with ansatz exponents Eqs. (3.5a–b) substituted. -/
abbrev ansatzXi2 (α C S ε a b u w : ℝ) : ℝ :=
  zhangXi2 ε a b u (ansatzDelta α C S a b u w) (ansatzLam α ε)

theorem ansatzXi2_def (α C S ε a b u w : ℝ) :
    ansatzXi2 α C S ε a b u w =
      zhangXi2 ε a b u (ansatzDelta α C S a b u w) (ansatzLam α ε) := rfl

/-- Relationship between $\xi_0$ and $\Lambda_3$. -/
theorem zhangXi0_eq_diracLambda3 (α C S ε a b u v w δ lam γ β : ℝ) :
    zhangXi0 α C S ε a b u v w δ lam γ β =
      diracLambda3 α C S ε a b u v w - 2 * S ^ 2 * (β * (δ - 1) + 2 * γ * lam) := by
  simp only [zhangXi0_apply, diracLambda3_apply]
  ring

/-- Relationship between $\xi_1$ and $\Lambda_2$. -/
theorem zhangXi1_eq_diracLambda2 (α C S ε a b u v δ lam β : ℝ) :
    zhangXi1 α C S ε a b u v δ lam β =
      diracLambda2 α C S ε a b u v + S ^ 2 * ((δ - 1) * δ - 2 * β * lam) := by
  simp only [zhangXi1_apply, diracLambda2_apply]
  ring

/-- Pointwise Riccati cancellation identity for the ansatz parameters Eqs. (3.5)–(3.6):
$\Delta''(r) + (\Delta'(r))^2 + Q(r) = (\xi_2 r^2 + (\xi_1/S^2) r + \xi_0/S^2) / r^3$. -/
theorem ansatzExponent_riccati_identity (α C S ε a b u v w r : ℝ)
    (hα : α ≠ 0) (hS : S ≠ 0) (hw : w ≠ 0) (hbaC : b - a * C ≠ 0) (hε : ε ^ 2 ≤ 1)
    (hr : r ≠ 0) :
    (-ansatzDelta α C S a b u w / r ^ 2 + 6 * ansatzGamma α C S a b w / r ^ 4 +
        2 * ansatzBeta α C S a b v w / r ^ 3) +
      ansatzExponentDeriv (ansatzDelta α C S a b u w) (ansatzLam α ε)
        (ansatzGamma α C S a b w) (ansatzBeta α C S a b v w) r ^ 2 +
      diracEffectiveCoeff α C S ε a b u v w r =
      (ansatzXi2 α C S ε a b u w * r ^ 2 + ansatzXi1 α C S ε a b u v w / S ^ 2 * r +
        ansatzXi0 α C S ε a b u v w / S ^ 2) / r ^ 3 := by
  set δ := ansatzDelta α C S a b u w
  set lam := ansatzLam α ε
  set γ := ansatzGamma α C S a b w
  set β := ansatzBeta α C S a b v w
  have hσ_pos : 0 < ansatzSigma α C S a b w := ansatzSigma_pos hα hS hw hbaC
  have hσ_sq : ansatzSigma α C S a b w ^ 2 = α ^ 2 * w ^ 2 * (b - a * C) ^ 2 / S ^ 2 :=
    ansatzSigma_sq α C S a b w
  have hlam_sq : lam ^ 2 = (1 - ε ^ 2) / α ^ 2 := ansatzLam_sq hε
  have hγ_def : γ = -(ansatzSigma α C S a b w) / 2 := rfl
  have hβ_def : β = -(v / w) * ansatzSigma α C S a b w := rfl
  have hδ_def : δ = 3 / 2 + α * w * (b - a * C) * (2 * α * u * (b - a * C) - 3 * S) /
      (2 * ansatzSigma α C S a b w * S ^ 2) := rfl
  have h_inv4 : 6 * γ + β ^ 2 - 4 * γ * δ + diracLambda4 α C S a b u v w / S ^ 2 = 0 := by
    rw [hγ_def, hβ_def, hδ_def, diracLambda4_apply]
    have hnum : (v / w) ^ 2 * ansatzSigma α C S a b w ^ 2 * S ^ 2 =
        α ^ 2 * v ^ 2 * (b - a * C) ^ 2 := by
      rw [hσ_sq]
      field_simp [hS, hw]
    calc 6 * (-ansatzSigma α C S a b w / 2) +
          (-(v / w) * ansatzSigma α C S a b w) ^ 2 -
          4 * (-ansatzSigma α C S a b w / 2) *
            (3 / 2 + α * w * (b - a * C) * (2 * α * u * (b - a * C) - 3 * S) /
              (2 * ansatzSigma α C S a b w * S ^ 2)) +
          α * (b - a * C) * (3 * S * w - α * (b - a * C) * (2 * u * w + v ^ 2)) / S ^ 2
        = ((v / w) ^ 2 * ansatzSigma α C S a b w ^ 2 * S ^ 2 +
            α * w * (b - a * C) * (2 * α * u * (b - a * C) - 3 * S) +
            α * (b - a * C) *
              (3 * S * w - α * (b - a * C) * (2 * u * w + v ^ 2))) / S ^ 2 := by
          field_simp [hS, hσ_pos.ne']
          ring
      _ = 0 := by rw [hnum]; ring
  have h_inv5 : 4 * β * γ - 2 * α ^ 2 * (b - a * C) ^ 2 / S ^ 2 * v * w = 0 := by
    rw [hγ_def, hβ_def]
    calc 4 * (-(v / w) * ansatzSigma α C S a b w) * (-ansatzSigma α C S a b w / 2) -
          2 * α ^ 2 * (b - a * C) ^ 2 / S ^ 2 * v * w
        = 2 * v / w * ansatzSigma α C S a b w ^ 2 -
            2 * α ^ 2 * (b - a * C) ^ 2 / S ^ 2 * v * w := by ring
      _ = 0 := by rw [hσ_sq]; field_simp [hS, hw]; ring
  have h_inv6 : 4 * γ ^ 2 - α ^ 2 * (b - a * C) ^ 2 / S ^ 2 * w ^ 2 = 0 := by
    rw [hγ_def]
    calc 4 * (-ansatzSigma α C S a b w / 2) ^ 2 -
          α ^ 2 * (b - a * C) ^ 2 / S ^ 2 * w ^ 2
        = ansatzSigma α C S a b w ^ 2 - α ^ 2 * (b - a * C) ^ 2 / S ^ 2 * w ^ 2 := by ring
      _ = 0 := by rw [hσ_sq]; ring
  have h_inv0 : lam ^ 2 + (ε ^ 2 - 1) / α ^ 2 = 0 := by
    rw [hlam_sq]; ring
  dsimp only [ansatzXi0, ansatzXi1, ansatzXi2]
  rw [zhangXi0_eq_diracLambda3, zhangXi1_eq_diracLambda2]
  simp only [ansatzExponentDeriv_apply, diracEffectiveCoeff_apply, zhangXi2_apply]
  calc (-δ / r ^ 2 + 6 * γ / r ^ 4 + 2 * β / r ^ 3) +
        (δ / r - 2 * γ / r ^ 3 - β / r ^ 2 + lam) ^ 2 +
        ((ε ^ 2 - 1) / α ^ 2 - 2 * u * (a * ε + b) / r +
          (diracLambda2 α C S ε a b u v / r ^ 2 +
            diracLambda3 α C S ε a b u v w / r ^ 3 +
            diracLambda4 α C S a b u v w / r ^ 4) / S ^ 2 -
          α ^ 2 * (b - a * C) ^ 2 / S ^ 2 * (w ^ 2 / r ^ 6 + 2 * v * w / r ^ 5))
      = (lam ^ 2 + (ε ^ 2 - 1) / α ^ 2) +
        (2 * δ * lam - 2 * u * (a * ε + b)) / r +
        (diracLambda2 α C S ε a b u v + S ^ 2 * ((δ - 1) * δ - 2 * β * lam)) / (S ^ 2 * r ^ 2) +
        (diracLambda3 α C S ε a b u v w - 2 * S ^ 2 * (β * (δ - 1) + 2 * γ * lam)) /
          (S ^ 2 * r ^ 3) +
        (6 * γ + β ^ 2 - 4 * γ * δ + diracLambda4 α C S a b u v w / S ^ 2) / r ^ 4 +
        (4 * β * γ - 2 * α ^ 2 * (b - a * C) ^ 2 / S ^ 2 * v * w) / r ^ 5 +
        (4 * γ ^ 2 - α ^ 2 * (b - a * C) ^ 2 / S ^ 2 * w ^ 2) / r ^ 6 := by
        field_simp [hS, hr]
        ring
    _ = ((2 * δ * lam - 2 * u * (a * ε + b)) * r ^ 2 +
          (diracLambda2 α C S ε a b u v + S ^ 2 * ((δ - 1) * δ - 2 * β * lam)) / S ^ 2 * r +
          (diracLambda3 α C S ε a b u v w - 2 * S ^ 2 * (β * (δ - 1) + 2 * γ * lam)) / S ^ 2) /
          r ^ 3 := by
        rw [h_inv0, h_inv4, h_inv5, h_inv6]
        field_simp [hS, hr]
        ring

private lemma ansatzXi_mul_r_cube (α C S ε a b u v w r : ℝ)
    (hα : α ≠ 0) (hS : S ≠ 0) (hw : w ≠ 0) (hbaC : b - a * C ≠ 0) (hε : ε ^ 2 ≤ 1)
    (hr : r ≠ 0) :
    ansatzXi2 α C S ε a b u w * r ^ 2 + ansatzXi1 α C S ε a b u v w / S ^ 2 * r +
        ansatzXi0 α C S ε a b u v w / S ^ 2 =
      r ^ 3 * ((-ansatzDelta α C S a b u w / r ^ 2 + 6 * ansatzGamma α C S a b w / r ^ 4 +
          2 * ansatzBeta α C S a b v w / r ^ 3) +
        ansatzExponentDeriv (ansatzDelta α C S a b u w) (ansatzLam α ε)
          (ansatzGamma α C S a b w) (ansatzBeta α C S a b v w) r ^ 2 +
        diracEffectiveCoeff α C S ε a b u v w r) := by
  have hric := ansatzExponent_riccati_identity α C S ε a b u v w r hα hS hw hbaC hε hr
  rw [hric, mul_div_cancel₀ _ (pow_ne_zero 3 hr)]

/-- The derivative $\Delta'(r)$ of Eq. (3.4) solves the scalar Riccati ODE on $(0, \infty)$ via
`ODE.IsRiccatiSolOn`. -/
theorem ansatzExponentDeriv_isRiccatiSolOn (α C S ε a b u v w : ℝ)
    (hα : α ≠ 0) (hS : S ≠ 0) (hw : w ≠ 0) (hbaC : b - a * C ≠ 0) (hε : ε ^ 2 ≤ 1) :
    ODE.IsRiccatiSolOn
      (fun r ↦ -diracEffectiveCoeff α C S ε a b u v w r +
        (ansatzXi2 α C S ε a b u w * r ^ 2 + ansatzXi1 α C S ε a b u v w / S ^ 2 * r +
          ansatzXi0 α C S ε a b u v w / S ^ 2) / r ^ 3)
      (fun _ ↦ 0) (fun _ ↦ -1)
      (ansatzExponentDeriv (ansatzDelta α C S a b u w) (ansatzLam α ε)
        (ansatzGamma α C S a b w) (ansatzBeta α C S a b v w))
      (Set.Ioi 0) := by
  rw [ODE.isRiccatiSolOn_iff]
  intro r hr
  have hr0 : r ≠ 0 := hr.ne'
  have hid := ansatzExponent_riccati_identity α C S ε a b u v w r hα hS hw hbaC hε hr0
  have hd := hasDerivAt_ansatzExponentDeriv (ansatzDelta α C S a b u w) (ansatzLam α ε)
    (ansatzGamma α C S a b w) (ansatzBeta α C S a b v w) hr0
  refine (hd.hasDerivWithinAt).congr_deriv ?_
  linear_combination hid

/-! ### 3. Gauge Reduction to Zhang's Polynomial Differential Equation (Eq. 3.7) -/

/-- Zhang's quasi-exact polynomial differential equation (Eq. 3.7) on `I`. -/
def IsZhangPolynomialEq (S ξ₀ ξ₁ ξ₂ δ lam γ β : ℝ) (R : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ r ∈ I, DifferentiableAt ℝ R r ∧ DifferentiableAt ℝ (deriv R) r ∧
    r ^ 3 * deriv (deriv R) r +
      (2 * lam * r ^ 3 + 2 * δ * r ^ 2 - 2 * β * r - 4 * γ) * deriv R r +
      (ξ₂ * r ^ 2 + ξ₁ / S ^ 2 * r + ξ₀ / S ^ 2) * R r = 0

theorem isZhangPolynomialEq_def (S ξ₀ ξ₁ ξ₂ δ lam γ β : ℝ) (R : ℝ → ℝ) (I : Set ℝ) :
    IsZhangPolynomialEq S ξ₀ ξ₁ ξ₂ δ lam γ β R I =
      (∀ r ∈ I, DifferentiableAt ℝ R r ∧ DifferentiableAt ℝ (deriv R) r ∧
        r ^ 3 * deriv (deriv R) r +
          (2 * lam * r ^ 3 + 2 * δ * r ^ 2 - 2 * β * r - 4 * γ) * deriv R r +
          (ξ₂ * r ^ 2 + ξ₁ / S ^ 2 * r + ξ₀ / S ^ 2) * R r = 0) := rfl

theorem isZhangPolynomialEq_iff {S ξ₀ ξ₁ ξ₂ δ lam γ β : ℝ} {R : ℝ → ℝ} {I : Set ℝ} :
    IsZhangPolynomialEq S ξ₀ ξ₁ ξ₂ δ lam γ β R I ↔
      ∀ r ∈ I, DifferentiableAt ℝ R r ∧ DifferentiableAt ℝ (deriv R) r ∧
        r ^ 3 * deriv (deriv R) r +
          (2 * lam * r ^ 3 + 2 * δ * r ^ 2 - 2 * β * r - 4 * γ) * deriv R r +
          (ξ₂ * r ^ 2 + ξ₁ / S ^ 2 * r + ξ₀ / S ^ 2) * R r = 0 := Iff.rfl

/-- Exact gauge-reduction equivalence: $\rho_1(r) = e^{\Delta(r)} R(r)$ solves the Dirac
equation (Eq. 3.2) on an open subset $I \subseteq (0, \infty)$ if and only if $R(r)$ solves
Zhang's polynomial differential equation (Eq. 3.7) on $I$. -/
theorem gaugeReduction_iff_isZhangPolynomialEq (α C S ε a b u v w : ℝ) (R : ℝ → ℝ)
    {I : Set ℝ} (hI : IsOpen I) (hIpos : I ⊆ Set.Ioi 0)
    (hα : α ≠ 0) (hS : S ≠ 0) (hw : w ≠ 0) (hbaC : b - a * C ≠ 0) (hε : ε ^ 2 ≤ 1) :
    IsQuantumDiracEq α C S ε a b u v w
        (fun r ↦ Real.exp (ansatzExponent (ansatzDelta α C S a b u w) (ansatzLam α ε)
          (ansatzGamma α C S a b w) (ansatzBeta α C S a b v w) r) * R r) I ↔
      IsZhangPolynomialEq S (ansatzXi0 α C S ε a b u v w) (ansatzXi1 α C S ε a b u v w)
        (ansatzXi2 α C S ε a b u w) (ansatzDelta α C S a b u w) (ansatzLam α ε)
        (ansatzGamma α C S a b w) (ansatzBeta α C S a b v w) R I := by
  set δ := ansatzDelta α C S a b u w
  set lam := ansatzLam α ε
  set γ := ansatzGamma α C S a b w
  set β := ansatzBeta α C S a b v w
  let E : ℝ → ℝ := fun r ↦ Real.exp (ansatzExponent δ lam γ β r)
  let E_inv : ℝ → ℝ := fun r ↦ Real.exp (-ansatzExponent δ lam γ β r)
  let dΔ : ℝ → ℝ := ansatzExponentDeriv δ lam γ β
  let ddΔ : ℝ → ℝ := fun r ↦ -δ / r ^ 2 + 6 * γ / r ^ 4 + 2 * β / r ^ 3
  let ρ₁ : ℝ → ℝ := fun r ↦ E r * R r
  have hE_deriv : ∀ r > 0, HasDerivAt E (dΔ r * E r) r := fun r hr ↦
    ((hasDerivAt_ansatzExponent δ lam γ β hr).exp).congr_deriv (mul_comm _ _)
  have hE_inv_deriv : ∀ r > 0, HasDerivAt E_inv (-dΔ r * E_inv r) r := fun r hr ↦
    ((hasDerivAt_ansatzExponent δ lam γ β hr).neg.exp).congr_deriv (mul_comm _ _)
  have h2d : ∀ r : ℝ, r ≠ 0 →
      2 * r ^ 3 * dΔ r = 2 * lam * r ^ 3 + 2 * δ * r ^ 2 - 2 * β * r - 4 * γ := by
    intro r hr
    dsimp only [dΔ]
    rw [ansatzExponentDeriv_apply]
    field_simp [hr]
    ring
  simp only [isQuantumDiracEq_iff, isZhangPolynomialEq_iff]
  constructor
  · intro h r hrI
    have hr_pos : 0 < r := hIpos hrI
    have hr0 : r ≠ 0 := hr_pos.ne'
    have hR_eq : R = fun x ↦ E_inv x * ρ₁ x := by
      funext x
      dsimp only [E_inv, E, ρ₁]
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    rcases h r hrI with ⟨hρ, hdρ, heq⟩
    have hdEinv : HasDerivAt E_inv (-dΔ r * E_inv r) r := hE_inv_deriv r hr_pos
    have hR_deriv : HasDerivAt R (E_inv r * (deriv ρ₁ r - dΔ r * ρ₁ r)) r := by
      rw [hR_eq]
      exact (hdEinv.fun_mul hρ.hasDerivAt).congr_deriv (by ring)
    have hdR_ev : deriv R =ᶠ[𝓝 r] fun x ↦ E_inv x * (deriv ρ₁ x - dΔ x * ρ₁ x) := by
      filter_upwards [hI.mem_nhds hrI] with x hxI
      have hx_pos : 0 < x := hIpos hxI
      have hxρ := (h x hxI).1
      rw [hR_eq]
      exact ((hE_inv_deriv x hx_pos).fun_mul hxρ.hasDerivAt).congr_deriv (by ring) |>.deriv
    have hddΔ : HasDerivAt dΔ (ddΔ r) r := hasDerivAt_ansatzExponentDeriv δ lam γ β hr0
    have hinner : HasDerivAt (fun x ↦ deriv ρ₁ x - dΔ x * ρ₁ x)
        (deriv (deriv ρ₁) r - (ddΔ r * ρ₁ r + dΔ r * deriv ρ₁ r)) r :=
      hdρ.hasDerivAt.fun_sub (hddΔ.fun_mul hρ.hasDerivAt)
    have hddR : HasDerivAt (fun x ↦ E_inv x * (deriv ρ₁ x - dΔ x * ρ₁ x))
        (E_inv r * (deriv (deriv ρ₁) r - 2 * dΔ r * deriv ρ₁ r +
          (dΔ r ^ 2 - ddΔ r) * ρ₁ r)) r :=
      (hdEinv.fun_mul hinner).congr_deriv (by ring)
    have hdR_diff : DifferentiableAt ℝ (deriv R) r :=
      hddR.differentiableAt.congr_of_eventuallyEq hdR_ev
    refine ⟨hR_deriv.differentiableAt, hdR_diff, ?_⟩
    rw [hdR_ev.deriv_eq, hddR.deriv, hR_deriv.deriv, ← h2d r hr0]
    have hxi := ansatzXi_mul_r_cube α C S ε a b u v w r hα hS hw hbaC hε hr0
    rw [hxi, hR_eq]
    dsimp only [ρ₁, ddΔ, dΔ, δ, lam, γ, β]
    calc r ^ 3 * (E_inv r * (deriv (deriv ρ₁) r -
            2 * ansatzExponentDeriv (ansatzDelta α C S a b u w) (ansatzLam α ε)
              (ansatzGamma α C S a b w) (ansatzBeta α C S a b v w) r * deriv ρ₁ r +
            (ansatzExponentDeriv (ansatzDelta α C S a b u w) (ansatzLam α ε)
                (ansatzGamma α C S a b w) (ansatzBeta α C S a b v w) r ^ 2 -
              (-ansatzDelta α C S a b u w / r ^ 2 + 6 * ansatzGamma α C S a b w / r ^ 4 +
                2 * ansatzBeta α C S a b v w / r ^ 3)) * (E r * R r))) +
          2 * r ^ 3 * ansatzExponentDeriv (ansatzDelta α C S a b u w) (ansatzLam α ε)
              (ansatzGamma α C S a b w) (ansatzBeta α C S a b v w) r *
            (E_inv r * (deriv ρ₁ r -
              ansatzExponentDeriv (ansatzDelta α C S a b u w) (ansatzLam α ε)
                (ansatzGamma α C S a b w) (ansatzBeta α C S a b v w) r * (E r * R r))) +
          r ^ 3 * ((-ansatzDelta α C S a b u w / r ^ 2 + 6 * ansatzGamma α C S a b w / r ^ 4 +
              2 * ansatzBeta α C S a b v w / r ^ 3) +
            ansatzExponentDeriv (ansatzDelta α C S a b u w) (ansatzLam α ε)
              (ansatzGamma α C S a b w) (ansatzBeta α C S a b v w) r ^ 2 +
            diracEffectiveCoeff α C S ε a b u v w r) * (E_inv r * (E r * R r))
        = r ^ 3 * E_inv r *
            (deriv (deriv ρ₁) r + diracEffectiveCoeff α C S ε a b u v w r * (E r * R r)) := by
          ring
      _ = 0 := by rw [show E r * R r = ρ₁ r from rfl, heq, mul_zero]
  · intro h r hrI
    have hr_pos : 0 < r := hIpos hrI
    have hr0 : r ≠ 0 := hr_pos.ne'
    rcases h r hrI with ⟨hR, hdR, heq⟩
    have hdE : HasDerivAt E (dΔ r * E r) r := hE_deriv r hr_pos
    have hρ_deriv : HasDerivAt ρ₁ (E r * (deriv R r + dΔ r * R r)) r := by
      dsimp only [ρ₁]
      exact (hdE.fun_mul hR.hasDerivAt).congr_deriv (by ring)
    have hdρ_ev : deriv ρ₁ =ᶠ[𝓝 r] fun x ↦ E x * (deriv R x + dΔ x * R x) := by
      filter_upwards [hI.mem_nhds hrI] with x hxI
      have hx_pos : 0 < x := hIpos hxI
      have hxR := (h x hxI).1
      dsimp only [ρ₁]
      exact ((hE_deriv x hx_pos).fun_mul hxR.hasDerivAt).congr_deriv (by ring) |>.deriv
    have hddΔ : HasDerivAt dΔ (ddΔ r) r := hasDerivAt_ansatzExponentDeriv δ lam γ β hr0
    have hinner : HasDerivAt (fun x ↦ deriv R x + dΔ x * R x)
        (deriv (deriv R) r + (ddΔ r * R r + dΔ r * deriv R r)) r :=
      hdR.hasDerivAt.fun_add (hddΔ.fun_mul hR.hasDerivAt)
    have hddρ : HasDerivAt (fun x ↦ E x * (deriv R x + dΔ x * R x))
        (E r * (deriv (deriv R) r + 2 * dΔ r * deriv R r + (ddΔ r + dΔ r ^ 2) * R r)) r :=
      (hdE.fun_mul hinner).congr_deriv (by ring)
    have hdρ_diff : DifferentiableAt ℝ (deriv ρ₁) r :=
      hddρ.differentiableAt.congr_of_eventuallyEq hdρ_ev
    refine ⟨hρ_deriv.differentiableAt, hdρ_diff, ?_⟩
    rw [hdρ_ev.deriv_eq, hddρ.deriv]
    have hxi := ansatzXi_mul_r_cube α C S ε a b u v w r hα hS hw hbaC hε hr0
    have hcomb_eq : r ^ 3 * (E r * (deriv (deriv R) r + 2 * dΔ r * deriv R r +
          (ddΔ r + dΔ r ^ 2) * R r) + diracEffectiveCoeff α C S ε a b u v w r * (E r * R r)) =
        E r * (r ^ 3 * deriv (deriv R) r +
          (2 * lam * r ^ 3 + 2 * δ * r ^ 2 - 2 * β * r - 4 * γ) * deriv R r +
          (ansatzXi2 α C S ε a b u w * r ^ 2 + ansatzXi1 α C S ε a b u v w / S ^ 2 * r +
            ansatzXi0 α C S ε a b u v w / S ^ 2) * R r) := by
      rw [← h2d r hr0, hxi]
      dsimp only [ddΔ, dΔ, δ, lam, γ, β]
      ring
    have hscaled : r ^ 3 * (E r * (deriv (deriv R) r + 2 * dΔ r * deriv R r +
        (ddΔ r + dΔ r ^ 2) * R r) + diracEffectiveCoeff α C S ε a b u v w r * (E r * R r)) = 0 := by
      rw [hcomb_eq, heq, mul_zero]
    exact (mul_eq_zero.mp hscaled).resolve_left (pow_ne_zero 3 hr0)

end Papers.arxiv_2408_10598
